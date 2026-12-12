import Aegis.IsGood.Code.Funs

/-
Proof of `spec_4` (check-if-array-is-good).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsGood.is_good`

LeetCode problem `check-if-array-is-good`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.IsGood

  def vals (nums : Slice I64) : List Int := nums.val.map (fun v => v.val)

  def countIn (l : List Int) (x : Int) : Nat :=
    (l.filter (fun v => decide (v = x))).length

  def IsMaxOf (l : List Int) (m : Int) : Prop := m ∈ l ∧ ∀ x ∈ l, x ≤ m

  theorem slice_len_eq (nums : Slice I64) :
      ((Slice.len nums : Usize) : Nat) = nums.val.length := by
    rfl

  theorem loop_eq {α β : Type*} (body : α → Result (ControlFlow α β)) (x : α) :
      Aeneas.Std.loop body x =
        (do let r ← body x
            match r with
            | ControlFlow.cont x' => Aeneas.Std.loop body x'
            | ControlFlow.done x' => Result.ok x') := by
    conv_lhs => rw [Aeneas.Std.loop]
    rfl

  -- The successor value `i + 1#usize` does modular-free addition: it is `tryMk (i.val + 1)`,
  -- i.e. the value `i.val + 1` whenever that fits in a `Usize` (always for our bounded inputs).
  theorem tryMk_eq_of_bounds (x : ℕ) (h : x < 2 ^ UScalarTy.Usize.numBits) :
      UScalar.tryMk UScalarTy.Usize x = ok ⟨x, h⟩ := by
    have hb : UScalar.check_bounds UScalarTy.Usize x = true := by
      show decide (x < 2 ^ UScalarTy.Usize.numBits) = true
      exact decide_eq_true_iff.mpr h
    unfold UScalar.tryMk UScalar.tryMkOpt
    simp only [hb]
    rfl

  theorem add_succ_eq (i : Usize) (h : (i.val + 1) < 2 ^ UScalarTy.Usize.numBits) :
      (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok ⟨i.val + 1, h⟩ := by
    unfold HAdd.hAdd instHAddUScalarResult UScalar.add
    exact tryMk_eq_of_bounds (i.val + 1) h

  -- For inputs with length ≤ 100, any index value `i.val < length` gives `i.val + 1 ≤ 100 < 2^numBits`.
  theorem succ_lt_top (i : Usize) (hlen : (i : Nat) + 1 ≤ 100) :
      (i.val + 1) < 2 ^ UScalarTy.Usize.numBits := by
    have hnum : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    have h32 : (32 : ℕ) ≤ System.Platform.numBits := System.Platform.le_numBits
    rw [hnum]
    calc i.val + 1 ≤ 100 := hlen
      _ < 2 ^ 32 := by norm_num
      _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32

  theorem index_usize_eq (nums : Slice I64) (i : Usize) (h : i < nums.val.length) :
      Slice.index_usize nums i = ok (nums.val[i]'h) := by
    unfold Slice.index_usize
    cases hcases : nums[i]? with
    | none => exact absurd hcases (by simp; omega)
    | some x =>
      show ok x = ok (nums.val[i]'h)
      have h4 : (nums.val[i]'h) = x := by
        have h2 : nums.val[(i:Nat)]? = some (nums.val[(i:Nat)]'h) :=
          List.getElem?_eq_getElem h
        have h3 : nums.val[(i:Nat)]? = some x := hcases
        have h5 : x = nums.val[(i:Nat)]'h := (Option.some.inj (h2.symm.trans h3)).symm
        show nums.val[i]'h = x
        exact h5.symm
      rw [h4]

  -- Characterization of `is_good_loop0`: it returns the maximum of `n` and the
  -- values `nums[j]` for `i ≤ j < len`.
  set_option maxHeartbeats 1000000 in
  theorem loop0_spec (nums : Slice I64) (hlen_hi : nums.val.length ≤ 100) :
      ∀ (k : Nat) (n : I64) (i : Usize),
        ((nums.val.length : Nat) - (i : Nat)) ≤ k →
        ∃ N : I64, Aegis.IsGood.is_good_loop0 nums (Slice.len nums) n i = ok N ∧
          (∀ (j : Usize) (hj : j < nums.val.length), i ≤ j → (nums.val[j]'hj).val ≤ N) ∧
          n ≤ N ∧
          (N = n ∨ ∃ (j : Usize) (hj : j < nums.val.length), i ≤ j ∧ (nums.val[j]'hj).val = N) := by
    intro k
    induction k with
    | zero =>
      intro n i hk
      -- measure ≤ 0 means len ≤ i
      have hilen : (nums.val.length : Nat) ≤ (i : Nat) := by omega
      have hlen : ¬ (i < Slice.len nums) := by
        intro h
        have h1 := slice_len_eq nums
        have h2 : (i : Nat) < (nums.val.length : Nat) := by
          simpa [Slice.len] using h
        omega
      refine ⟨n, ?_, ?_, le_refl n, Or.inl rfl⟩
      · -- loop0 with i ≥ len returns done n
        show Aeneas.Std.loop _ _ = ok n
        rw [loop_eq]
        unfold Aegis.IsGood.is_good_loop0.body
        dsimp only
        rw [if_neg hlen]
        simp
      · intro j hj hij
        have : (i : Nat) ≤ (j : Nat) := hij
        omega
    | succ k ih =>
      intro n i hk
      by_cases hlen : i < Slice.len nums
      · -- in bounds: take one step
        have hival : (i : Nat) < (nums.val.length : Nat) := by
          have h1 := slice_len_eq nums
          simpa [Slice.len] using hlen
        set n1 : I64 := if (nums.val[i]'hival) > n then (nums.val[i]'hival) else n
          with hn1def
        -- the successor index value
        have hsval : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits :=
          succ_lt_top i (by omega)
        set i2 : Usize := ⟨(i : Nat) + 1, hsval⟩ with hi2def
        have hi2nat : (i2 : Nat) = (i : Nat) + 1 := rfl
        have hi2le : (i : Nat) ≤ (i2 : Nat) := by rw [hi2nat]; omega
        have hn1val : n1 = (nums.val[i]'hival) ∨ n1 = n := by
          rw [hn1def]
          split
          · left; rfl
          · right; rfl
        -- the body one-step reduces to continue at (n1, i2)
        have heq : Aegis.IsGood.is_good_loop0 nums (Slice.len nums) n i
            = Aeneas.Std.loop
                (fun (n1, i1) => Aegis.IsGood.is_good_loop0.body nums (Slice.len nums) n1 i1)
                (n1, i2) := by
          show Aeneas.Std.loop _ _ = _
          rw [loop_eq]
          unfold Aegis.IsGood.is_good_loop0.body
          dsimp only
          rw [if_pos hlen]
          rw [index_usize_eq nums i hival]
          rw [add_succ_eq i hsval]
          simp only [bind_ok]
          rcases lt_or_ge n (nums.val[i]'hival) with hgt | hle
          · rw [if_pos (show (nums.val[i]'hival) > n from hgt)]
            simp only [bind_ok]
            have hn1eq : n1 = (nums.val[i]'hival) := by rw [hn1def, if_pos hgt]
            rw [hn1eq]
          · rw [if_neg (show ¬ ((nums.val[i]'hival) > n) from not_lt.mpr hle)]
            simp only [bind_ok]
            have hn1eq : n1 = n := by rw [hn1def, if_neg (not_lt.mpr hle)]
            rw [hn1eq]
        have hn1ge : n ≤ n1 := by
          rw [hn1def]
          by_cases hgt : (nums.val[i]'hival) > n
          · rw [if_pos hgt]; exact le_of_lt hgt
          · rw [if_neg hgt]
        -- bounds on n1 values
        have hn1_att : n1 = (nums.val[i]'hival) ∨ n1 = n := by
          rw [hn1def]
          split
          · left; rfl
          · right; rfl
        refine ?_
        by_cases hi2len : i2 < Slice.len nums
        · -- i2 in bounds: apply ih
          have hi2lt : (i2 : Nat) < nums.val.length := by
            have h1 := slice_len_eq nums
            simpa [Slice.len] using hi2len
          have hmeasure : ((nums.val.length : Nat) - (i2 : Nat)) ≤ k := by
            rw [hi2nat]; omega
          obtain ⟨N, hNeq, hNbound, hNge, hNatt⟩ := ih n1 i2 hmeasure
          have hloop_eq : Aegis.IsGood.is_good_loop0 nums (Slice.len nums) n i = ok N := by
            rw [heq]; exact hNeq
          refine ⟨N, hloop_eq, ?_, ?_, ?_⟩
          · -- upper bound for all j ≥ i; split j = i and j > i
            intro j hj hij
            rcases eq_or_lt_of_le hij with hji | hji
            · -- j = i
              have hle_n1 : (nums.val[i]'hival).val ≤ (n1 : Int) := by
                rw [hn1def]
                by_cases hgt : (nums.val[i]'hival) > n
                · rw [if_pos hgt]
                · rw [if_neg hgt]; exact_mod_cast not_lt.mp hgt
              have heqj : (nums.val[j]'hj).val ≤ (n1 : Int) := by
                have heqj2 : (nums.val[j]'hj) = (nums.val[i]'hival) := by
                  subst hji; rfl
                rw [heqj2]
                exact hle_n1
              exact le_trans heqj hNge
            · -- i < j, so i2 ≤ j; use ih's bound
              have hi2j : i2 ≤ j := by
                have : (i2 : Nat) ≤ (j : Nat) := by
                  have hijlt : (i : Nat) < (j : Nat) := hji
                  omega
                exact_mod_cast this
              exact hNbound j hj hi2j
          · -- n ≤ N
            exact le_trans hn1ge hNge
          · -- attainment
            rcases hNatt with hNeq | ⟨j, hj, hij, hjeq⟩
            · rcases hn1_att with hval_eq | hval_eq
              · -- n1 = nums[i], attained by index i
                right
                refine ⟨i, hival, le_refl i, ?_⟩
                have hNval : (nums.val[i]'hival) = N := by rw [hNeq, hval_eq]
                exact congrArg (fun x : I64 => (x : Int)) hNval
              · -- n1 = n, so N = n
                left
                have hNval : N = n := by rw [hNeq, hval_eq]
                exact hNval
            · right
              exact ⟨j, hj, le_trans hi2le hij, hjeq⟩
        · -- i2 out of bounds: loop0 n1 i2 returns done n1
          have hloop_eq : Aegis.IsGood.is_good_loop0 nums (Slice.len nums) n i = ok n1 := by
            rw [heq]
            show Aeneas.Std.loop _ _ = ok n1
            rw [loop_eq]
            unfold Aegis.IsGood.is_good_loop0.body
            dsimp only
            rw [if_neg hi2len]
            simp only [bind_ok]
          refine ⟨n1, hloop_eq, ?_, hn1ge, ?_⟩
          -- upper bound for all j ≥ i
          intro j hj hij
          rcases eq_or_lt_of_le hij with hji | hji
          · -- j = i
            have hle_n1 : (nums.val[i]'hival).val ≤ (n1 : Int) := by
              rw [hn1def]
              by_cases hgt : (nums.val[i]'hival) > n
              · simp only [if_pos hgt]; exact le_refl _
              · simp only [if_neg hgt]; exact_mod_cast not_lt.mp hgt
            have heqj : (nums.val[j]'hj).val ≤ (n1 : Int) := by
              have heqj2 : (nums.val[j]'hj) = (nums.val[i]'hival) := by
                subst hji; rfl
              rw [heqj2]
              exact hle_n1
            exact heqj
          · -- i < j, contradiction with i2 ≥ length
            exfalso
            have hijlt : (i : Nat) < (j : Nat) := hji
            have hjlen : (j : Nat) < nums.val.length := hj
            have hi2len' : (i2 : Nat) < nums.val.length := by rw [hi2nat]; omega
            exact hi2len (by simpa [Slice.len] using hi2len')
          -- attainment: n1 = max(nums[i], n); attained at index i if n1 = nums[i],
          -- otherwise n1 = n and we return N = n via Or.inl.
          rcases hn1_att with hval_eq | hval_eq
          · -- n1 = nums[i], attained at index i
            right
            refine ⟨i, hival, le_refl i, ?_⟩
            have hNval : (nums.val[i]'hival) = n1 := hval_eq.symm
            exact congrArg (fun x : I64 => (x : Int)) hNval
          · -- n1 = n
            left
            exact hval_eq
      · -- out of bounds: returns done n (same as zero case)
        have hilen : (nums.val.length : Nat) ≤ (i : Nat) := by
          have h1 := slice_len_eq nums
          have h2 : ¬ ((i : Nat) < (nums.val.length : Nat)) := by
            intro h
            exact hlen (by simpa [Slice.len] using h)
          omega
        refine ⟨n, ?_, ?_, le_refl n, Or.inl rfl⟩
        · show Aeneas.Std.loop _ _ = ok n
          rw [loop_eq]
          unfold Aegis.IsGood.is_good_loop0.body
          dsimp only
          rw [if_neg hlen]
          simp
        · intro j hj hij
          have : (i : Nat) ≤ (j : Nat) := hij
          omega

  /-- Whenever the function returns a result r, r is true if and only if len(nums) >= 2 and, with n = len(nums) - 1, for every integer x, the number of indices i with 0 <= i < len(nums) and nums[i] = x is: 2 if x = n; 1 if 1 <= x < n; and 0 otherwise. Equivalently, r is true exactly when nums is a permutation of base[n] = [1, 2, ..., n-1, n, n] for n = len(nums) - 1.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_1 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r →
        (r = true ↔ 2 ≤ nums.val.length ∧
          ∀ x : Int, countIn (vals nums) x =
            (if x = (nums.val.length : Int) - 1 then 2
             else if 1 ≤ x ∧ x < (nums.val.length : Int) - 1 then 1 else 0)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r →
          (r = true ↔ 2 ≤ nums.val.length ∧
            ∀ x : Int, countIn (vals nums) x =
              (if x = (nums.val.length : Int) - 1 then 2
               else if 1 ≤ x ∧ x < (nums.val.length : Int) - 1 then 1 else 0))) := by
    sorry

  /-- The function returns a result (some Bool) and does not fail: no panic, out-of-bounds access, or arithmetic overflow occurs on this input.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_2 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∃ r : Bool, Aegis.IsGood.is_good nums = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∃ r : Bool, Aegis.IsGood.is_good nums = ok r) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then len(nums) >= 2.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_3 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true → 2 ≤ nums.val.length := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true → 2 ≤ nums.val.length) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then, letting n = len(nums) - 1, the maximum element of nums (the greatest value among nums[0], ..., nums[len(nums)-1]) is exactly n.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  -- The integer value of the `UScalar.hcast` of a `Usize` whose value is small
  -- (less than half the width) is just that value.
  theorem hcast_val_eq (x : Usize)
      (hlt : x.val < 2 ^ (IScalarTy.I64.numBits - 1)) :
      (UScalar.hcast IScalarTy.I64 x : IScalar IScalarTy.I64).val
        = ((x : Usize) : Int) := by
    unfold UScalar.hcast IScalar.val
    simp only [BitVec.zeroExtend]
    rw [BitVec.toInt_setWidth, UScalar.bv_toNat, IScalarTy.I64_numBits_eq]
    rw [Int.bmod_def]
    have hlt63 : x.val < 2 ^ 63 := by
      have hle : (2 : Nat) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 := by
        rw [IScalarTy.I64_numBits_eq]
      rw [hle] at hlt; exact hlt
    have hm : (0 : Int) ≤ (x.val : Int) := by positivity
    have hlt' : (x.val : Int) < ((2 ^ 64 : Nat) : Int) := by exact_mod_cast hlt63.trans (by norm_num)
    have hmod : (x.val : Int) % ((2 ^ 64 : Nat) : Int) = (x.val : Int) :=
      Int.emod_eq_of_lt hm hlt'
    rw [hmod]
    have hhalf : (x.val : Int) < (((2 ^ 64 : Nat) : Int) + 1) / 2 := by
      have h63 : (x.val : Int) < (2 ^ 63 : Nat) := by exact_mod_cast hlt63
      have hge : ((2 ^ 63 : Nat) : Int) ≤ (((2 ^ 64 : Nat) : Int) + 1) / 2 := by norm_num
      omega
    rw [if_pos hhalf]

  -- `IScalar.tryMk` on a value in bounds returns `ok` with that value.
  theorem iScalar_tryMk_eq_of_bounds (x : Int)
      (hlo : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x) (hhi : x < 2 ^ (IScalarTy.I64.numBits - 1)) :
      IScalar.tryMk IScalarTy.I64 x = ok (IScalar.ofIntCore x ⟨hlo, hhi⟩) := by
    unfold IScalar.tryMk IScalar.tryMkOpt
    have hb : IScalar.check_bounds IScalarTy.I64 x = true := by
      show decide _ = true
      have hnum : IScalarTy.I64.numBits = 64 := IScalarTy.I64_numBits_eq
      rw [hnum]
      exact decide_eq_true_iff.mpr ⟨hlo, hhi⟩
    simp only [hb]
    rfl

  -- Monadic addition in the Result monad on `I64`, when the sum is in range,
  -- is just the ordinary sum wrapped in `ok`.
  theorem iScalar_add_eq (N y : I64)
      (hhi : N.val + y.val < 2 ^ (IScalarTy.I64.numBits - 1))
      (hlo : -(2 : ℤ) ^ (IScalarTy.I64.numBits - 1) ≤ N.val + y.val) :
      (N + y : Result (IScalar IScalarTy.I64)) =
        ok (IScalar.ofIntCore (N.val + y.val) (show _ from ⟨hlo, hhi⟩)) := by
    unfold instHAddIScalarResult HAdd.hAdd IScalar.add
    show IScalar.tryMk IScalarTy.I64
        ((N : IScalar IScalarTy.I64).val + (y : IScalar IScalarTy.I64).val) = _
    exact iScalar_tryMk_eq_of_bounds _ hlo hhi

  theorem spec_4 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
        IsMaxOf (vals nums) ((nums.val.length : Int) - 1) := by
    intro r hrg hrtrue
    -- The loop0 output N, characterised by loop0_spec.
    obtain ⟨N, heq0, hbound0, hge0, hatt0⟩ :=
      loop0_spec nums hlen_hi nums.val.length 0#i64 0#usize (by simp)
    -- Extract from `is_good nums = ok r` with r = true the facts `1 ≤ N` and
    -- `(len : I64) = N + 1`.
    have hkey : (1#i64) ≤ N ∧
        ((UScalar.hcast IScalarTy.I64 (Slice.len nums) : IScalar IScalarTy.I64).val
          = N + 1#i64) := by
      subst hrtrue
      unfold Aegis.IsGood.is_good at hrg
      dsimp only [bind_ok] at hrg
      rw [heq0] at hrg
      have hlen0 : ¬ (Slice.len nums = 0#usize) := by
        intro hc
        have hh : ((Slice.len nums : Usize) : Nat) = nums.val.length := slice_len_eq nums
        rw [hc] at hh
        have hz : ((0#usize : Usize) : Nat) = 0 := rfl
        rw [hz] at hh
        omega
      rw [if_neg hlen0] at hrg
      simp only [bind_ok] at hrg
      -- `N ≥ 0` as an integer (from `hge0`).
      have hNge00 : (0 : Int) ≤ (N : Int) := by
        have h0 : (0#i64).val ≤ N.val := hge0
        simpa using h0
      -- Bounds on `N` (as an integer) so the monadic `N + 1#i64` reduces.
      have hNle200 : (N : Int) ≤ 200 := by
        rcases hatt0 with hNeq | ⟨j, hj, _, hjeq⟩
        · have h0 : (N : Int) = 0 := by rw [hNeq]; rfl
          omega
        · -- bound on the SAME Usize-indexed element as `hb0`/`hjeq`
          have hb0 : (nums.val[j]'hj).val ≤ N := hbound0 j hj (by simp)
          have hb2 : (nums.val[j]'hj).val ≤ 200 := by
            have hbj := hbound (j.val) hj
            exact hbj.2
          have hje : (N : Int) = (nums.val[j]'hj).val := hjeq.symm
          omega
      -- Reduce the monadic `N + 1#i64` to `ok (N + 1)` (valid since `0 ≤ N ≤ 200`).
      have hone : (1#i64 : IScalar IScalarTy.I64).val = 1 := rfl
      have hhi : (N : IScalar IScalarTy.I64).val + (1#i64 : IScalar IScalarTy.I64).val
            < 2 ^ (IScalarTy.I64.numBits - 1) := by
        rw [IScalarTy.I64_numBits_eq, hone]; norm_num; omega
      have hlo : -(2 : ℤ) ^ (IScalarTy.I64.numBits - 1)
            ≤ (N : IScalar IScalarTy.I64).val + (1#i64 : IScalar IScalarTy.I64).val := by
        rw [IScalarTy.I64_numBits_eq, hone]; norm_num; omega
      have hadd : (N + 1#i64 : Result (IScalar IScalarTy.I64)) =
          ok (IScalar.ofIntCore ((N : IScalar IScalarTy.I64).val + (1#i64 : IScalar IScalarTy.I64).val)
            (show _ from ⟨hlo, hhi⟩)) :=
        iScalar_add_eq N (1#i64) hhi hlo
      rw [hadd] at hrg
      simp only [bind_ok] at hrg
      -- `N ≥ 1` (from the `r = true` hypothesis we must be in this branch).
      by_cases hN1 : N < 1#i64
      · -- then ok2 = false, result reduces to ok false, contradiction
        rw [if_pos hN1] at hrg
        simp only [lift, ite_self, bind_ok, Bool.false_eq_true, reduceIte] at hrg
        simp at hrg
      · -- N ≥ 1
        rw [if_neg hN1] at hrg
        simp only [lift, bind_ok] at hrg
        have hNge1 : (1#i64) ≤ N := not_lt.mp hN1
        -- Extract the condition `(hcast len) = N + 1` from the remaining equation.
        refine ⟨hNge1, ?_⟩
        -- Case on whether `hcast len = N + 1`.
        by_cases hcond : (UScalar.hcast IScalarTy.I64 (Slice.len nums) : IScalar IScalarTy.I64)
            = IScalar.ofIntCore ((N : IScalar IScalarTy.I64).val + (1#i64 : IScalar IScalarTy.I64).val)
              (show _ from ⟨hlo, hhi⟩)
        · -- equal: inner if takes else branch, ok3 = true, outer else gives the result.
          -- rewrite hrg using the condition
          have hoval : (IScalar.ofIntCore ((N : IScalar IScalarTy.I64).val +
              (1#i64 : IScalar IScalarTy.I64).val) (show _ from ⟨hlo, hhi⟩) :
              IScalar IScalarTy.I64).val
              = (N : IScalar IScalarTy.I64).val + (1#i64 : IScalar IScalarTy.I64).val :=
            IScalar.ofInt_val_eq _
          have heqval : (UScalar.hcast IScalarTy.I64 (Slice.len nums) : IScalar IScalarTy.I64).val
              = N + 1#i64 := by
            rw [hcond, hoval]
          exact heqval
        · -- not equal: inner if takes then branch, ok3 = ok false, contradiction.
          exfalso
          -- Replace the inner ite: condition `(hcast != ofIntCore)` is true.
          rw [if_pos (show ((UScalar.hcast IScalarTy.I64 (Slice.len nums) : IScalar IScalarTy.I64)
              != IScalar.ofIntCore ((N : IScalar IScalarTy.I64).val +
                (1#i64 : IScalar IScalarTy.I64).val) (show _ from ⟨hlo, hhi⟩)) = true by
            simpa using hcond)] at hrg
          simp only [bind_ok] at hrg
          -- now hrg : (if ok3 = true then loops else ok ok3) = ok true with ok3 = ok false
          simp only [Bool.false_eq_true, reduceIte] at hrg
          simp at hrg
    -- Now use `hkey` to prove `IsMaxOf (vals nums) (len - 1)`.
    obtain ⟨hNge1, hNlen⟩ := hkey
    -- The integer length of the slice.
    have hlenint : (UScalar.hcast IScalarTy.I64 (Slice.len nums) : IScalar IScalarTy.I64).val
        = (nums.val.length : Int) := by
      have hlt : (Slice.len nums).val < 2 ^ (IScalarTy.I64.numBits - 1) := by
        rw [IScalarTy.I64_numBits_eq]
        have h1 : (Slice.len nums).val = nums.val.length := slice_len_eq nums
        rw [h1]; norm_num; omega
      rw [hcast_val_eq (Slice.len nums) hlt]
      congr 1
    -- Hence `N = len - 1`.
    have hone : (1#i64 : IScalar IScalarTy.I64).val = 1 := rfl
    have hNeq : (N : Int) = (nums.val.length : Int) - 1 := by
      have heq : (UScalar.hcast IScalarTy.I64 (Slice.len nums) : IScalar IScalarTy.I64).val
          = (N : Int) + (1#i64 : IScalar IScalarTy.I64).val := hNlen
      rw [hlenint, hone] at heq
      omega
    refine ⟨?_, ?_⟩
    · -- `(len - 1) ∈ vals nums`: from attainment (right branch of hatt0, since N ≥ 1).
      rw [show ((nums.val.length : Int) - 1) = (N : Int) from hNeq.symm]
      rcases hatt0 with hNeq0 | ⟨j, hj, _, hjeq⟩
      · -- N = 0 contradicts N ≥ 1
        have hN0 : (N : Int) = 0 := by rw [hNeq0]; rfl
        have h2 : ((1#i64 : I64) : Int) ≤ (N : Int) := by exact_mod_cast hNge1
        have h1 : ((1#i64 : I64) : Int) = 1 := rfl
        rw [h1] at h2
        omega
      · -- nums.val[j] has value N
        simp only [vals, List.mem_map]
        exact ⟨nums.val[j]'hj, List.getElem_mem hj, hjeq⟩
    · -- every element of `vals nums` is ≤ N = len - 1
      intro x hx
      simp only [vals, List.mem_map] at hx
      obtain ⟨v, hv, hveq⟩ := hx
      -- v = nums.val[j] for some j < length
      rw [List.mem_iff_getElem] at hv
      obtain ⟨j, hj, rfl⟩ := hv
      -- bound on the same element via the Usize index `⟨j, hj⟩`
      have hjb : j < 2 ^ UScalarTy.Usize.numBits := by
        have h32 : (32 : ℕ) ≤ System.Platform.numBits := System.Platform.le_numBits
        have hnum : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
        rw [hnum]
        calc j < nums.val.length := hj
          _ ≤ 100 := hlen_hi
          _ < 2 ^ 32 := by norm_num
          _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32
      have hb : (nums.val[j]'hj).val ≤ (N : Int) :=
        hbound0 ⟨j, hjb⟩ (show ((⟨j, hjb⟩ : Usize) : Nat) < nums.val.length from hj)
          (by simp)
      rw [← hveq, ← hNeq]
      exact hb

  theorem spec_4_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
          IsMaxOf (vals nums) ((nums.val.length : Int) - 1)) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then for every index i with 0 <= i < len(nums), 1 <= nums[i] <= len(nums) - 1.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_5 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
        ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ (nums.val.length : Int) - 1 := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
          ∀ (i : Nat) (hi : i < nums.val.length),
            1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ (nums.val.length : Int) - 1) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then, letting n = len(nums) - 1, exactly two indices i satisfy 0 <= i < len(nums) and nums[i] = n.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_6 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
        countIn (vals nums) ((nums.val.length : Int) - 1) = 2 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
          countIn (vals nums) ((nums.val.length : Int) - 1) = 2) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then, letting n = len(nums) - 1, for every integer x with 1 <= x < n, exactly one index i satisfies 0 <= i < len(nums) and nums[i] = x.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_7 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
        ∀ x : Int, 1 ≤ x → x < (nums.val.length : Int) - 1 → countIn (vals nums) x = 1 := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
          ∀ x : Int, 1 ≤ x → x < (nums.val.length : Int) - 1 → countIn (vals nums) x = 1) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then the sum of all elements of nums equals (len(nums) - 1) * (len(nums) + 2) / 2.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_8 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
        (vals nums).sum = ((nums.val.length : Int) - 1) * ((nums.val.length : Int) + 2) / 2 := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
          (vals nums).sum = ((nums.val.length : Int) - 1) * ((nums.val.length : Int) + 2) / 2) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then the cardinality of the set {nums[i] | 0 <= i < len(nums)} is exactly len(nums) - 1.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_9 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
        (vals nums).toFinset.card = nums.val.length - 1 := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
          (vals nums).toFinset.card = nums.val.length - 1) := by
    sorry

  /-- For any two slices nums and nums' satisfying the constraints, if for every integer x the number of indices i with 0 <= i < len(nums) and nums[i] = x equals the number of indices i with 0 <= i < len(nums') and nums'[i] = x, then whenever is_good(nums) returns r and is_good(nums') returns r', we have r = r'.
    Preconditions: 1 <= len(nums) <= 100, 1 <= len(nums') <= 100, for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200, and for every i with 0 <= i < len(nums'), 1 <= nums'[i] <= 200. -/
  theorem spec_10 (nums nums' : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hlen_lo' : 1 ≤ nums'.val.length) (hlen_hi' : nums'.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200)
      (hbound' : ∀ (i : Nat) (hi : i < nums'.val.length),
        1 ≤ (nums'.val[i]'hi).val ∧ (nums'.val[i]'hi).val ≤ 200)
      (hsame : ∀ x : Int, countIn (vals nums) x = countIn (vals nums') x) :
      ∀ (r r' : Bool), Aegis.IsGood.is_good nums = ok r →
        Aegis.IsGood.is_good nums' = ok r' → r = r' := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums nums' : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hlen_lo' : 1 ≤ nums'.val.length) (hlen_hi' : nums'.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200)
        (hbound' : ∀ (i : Nat) (hi : i < nums'.val.length),
          1 ≤ (nums'.val[i]'hi).val ∧ (nums'.val[i]'hi).val ≤ 200)
        (hsame : ∀ x : Int, countIn (vals nums) x = countIn (vals nums') x), ∀ (r r' : Bool), Aegis.IsGood.is_good nums = ok r →
          Aegis.IsGood.is_good nums' = ok r' → r = r') := by
    sorry

  end AegisSpec.IsGood
