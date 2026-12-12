import Aegis.IsGoodArray.Code.Funs
import Aeneas

/-
Proof of `spec_2` (check-if-it-is-a-good-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.Dev.IsGoodArray

/-!
Helper lemmas for the `is_good_array` specification proofs.
-/

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.IsGoodArray


namespace Dev.IsGoodArray

/-- The `Usize` address space has at least 32 bits, so its size exceeds one hundred
    thousand. -/
theorem hundred_thousand_lt_two_pow_numBits :
    (100000 : ℕ) < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize := by
  have hpb : Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize = System.Platform.numBits := rfl
  rw [hpb]
  have h32 : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  calc (100000 : ℕ) < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32

/-- Unfolding equation for the Aeneas `loop` as used in the generated code. -/
theorem loop_unfold {α : Type} {β : Type}
    (f : α → Result (ControlFlow α β)) (x : α) :
    loop f x = Aeneas.Std.bind (f x) (fun (r : ControlFlow α β) =>
      match r with
      | ControlFlow.cont (y : α) => loop f y
      | ControlFlow.done (v : β) => ok v) := by
  rw [loop]
  rfl

/-- `index_usize` succeeds (returns `ok`) when the index is in bounds. -/
theorem index_usize_ok {α : Type} (v : Aeneas.Std.Slice α) (i : Aeneas.Std.Usize)
    (h : i.val < (v.val).length) :
    Aeneas.Std.Slice.index_usize v i = ok (v.val[i.val]) := by
  have hq : v[i]? = some (v[i]) := by
    simp only [Aeneas.Std.Slice.getElem?_Usize_eq, Aeneas.Std.Slice.getElem_Usize_eq]
    rw [List.getElem?_eq_getElem h]
  unfold Aeneas.Std.Slice.index_usize
  rw [hq]
  rfl

/-- `gcd_i64_loop` always returns `ok`. -/
theorem gcd_i64_loop_ok (a b : Std.I64) :
    ∃ r : Std.I64, gcd_i64_loop a b = ok r := by
  -- strong induction on the natAbs of b
  generalize hn : (b.val).natAbs = n
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    rw [show gcd_i64_loop a b = loop (fun (p : Std.I64 × Std.I64) => gcd_i64_loop.body p.1 p.2) (a, b) from rfl]
    rw [loop_unfold]
    unfold gcd_i64_loop.body
    by_cases hb : (b != 0#i64) = true
    · -- b ≠ 0: recurse on (b, a % b)
      rw [if_pos hb]
      -- the inner bind on a % b is error-free: a % b = ok s for some s
      have hbv : ((b.val : ℤ) != 0) = true := by
        have hne : b != 0#i64 := of_decide_eq_true hb
        have key : ((b.val : ℤ) = 0) ↔ (b = 0#i64) := by
          have h0 : ((0#i64 : Std.I64).val : ℤ) = 0 :=
            IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 0 (of_decide_eq_true (id (Eq.refl true))))
          constructor
          · intro h
            exact IScalar.val_eq_imp b 0#i64 (by rw [h, h0])
          · intro h
            subst h; exact h0
        have hne' : b ≠ 0#i64 := by
          intro h; rw [h] at hne; exact absurd hne (by decide)
        by_cases hv : ((b.val : ℤ) = 0)
        · exact absurd (key.mp hv) hne'
        · simpa [hv]
      set s : Std.I64 := (a.bv.srem b.bv#iscalar) with hs_def
      have hs : a % b = ok s := by
        unfold HMod.hMod
        show Aeneas.Std.IScalar.rem a b = _
        rw [Aeneas.Std.IScalar.rem, if_pos hbv]
      -- now the do-block reduces
      have hkey : (do let r ← a % b; ok (cont (b, r)) :
          Result (ControlFlow (Std.I64 × Std.I64) Std.I64)) = ok (cont (b, s)) := by
        rw [hs, Std.pure_bind]
      rw [hkey]
      -- match cont → loop f (b, s); recurse via ih on measure (s.val).natAbs < n
      have hlt : (s.val).natAbs < n := by
        -- s.val as an integer equals the truncated mod of a.val by b.val
        have hval : ((s.val : ℤ)) = (a.val : ℤ).tmod (b.val : ℤ) := by
          have e1 : (s.val : ℤ) = (a.bv.srem b.bv).toInt := by
            rw [hs_def]; rfl
          rw [e1, BitVec.toInt_srem]
          congr 1
        -- bound: natAbs (tmod) = natAbs a % natAbs b < natAbs b = n
        have hbne : (b.val : ℤ) ≠ 0 := by
          have := hbv
          simpa using this
        have hbound : ((s.val : ℤ)).natAbs < (b.val : ℤ).natAbs := by
          rw [hval, Int.natAbs_tmod]
          exact Nat.mod_lt _ (by
            simpa using hbne)
        simpa [hn] using hbound
      obtain ⟨r, hr⟩ := ih (s.val).natAbs hlt b s rfl
      refine ⟨r, ?_⟩
      rw [Std.pure_bind]
      show loop (fun (p : Std.I64 × Std.I64) => gcd_i64_loop.body p.1 p.2) (b, s) = ok r
      exact hr
    · -- b = 0: done
      rw [if_neg hb]
      refine ⟨a, ?_⟩
      simp

/-- `gcd_i64` always returns `ok`. -/
theorem gcd_i64_ok (a b : Std.I64) :
    ∃ r : Std.I64, gcd_i64 a b = ok r := by
  exact gcd_i64_loop_ok a b

/-- The addition of two `Std.Usize` values succeeds (returns `ok`) when the sum fits. -/
theorem uscalar_add_ok {ty : Aeneas.Std.UScalarTy} (x y : Aeneas.Std.UScalar ty)
    (h : x.val + y.val < 2 ^ Aeneas.Std.UScalarTy.numBits ty) :
    (x + y : Result (UScalar ty)) = ok ⟨x.val + y.val, h⟩ := by
  have hb : Aeneas.Std.UScalar.check_bounds ty (x.val + y.val) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    simp only [decide_eq_true_eq]
    exact h
  unfold HAdd.hAdd Aeneas.Std.instHAddUScalarResult Aeneas.Std.UScalar.add
    Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  dsimp only
  rw [dif_pos hb]
  rfl

/-- Positive branch of the loop body when `i < len`. -/
theorem is_good_array_loop_body_lt (nums : Slice Std.I64) (g : Std.I64) (i : Std.Usize)
    (hi : i < Slice.len nums) :
    (is_good_array_loop.body nums g i :
      Result (ControlFlow (Std.I64 × Std.Usize) Bool))
      = Aeneas.Std.bind (Slice.index_usize nums i) (fun i2 =>
          Aeneas.Std.bind (gcd_i64 g i2) (fun g1 =>
            if g1 = 1#i64 then ok (done true)
            else Aeneas.Std.bind (i + 1#usize) (fun i3 => ok (cont (g1, i3))))) := by
  conv_lhs => unfold is_good_array_loop.body
  rw [if_pos hi]

/-- `is_good_array_loop` always returns `ok`, under bounds ensuring the index
    increment never overflows. -/
theorem is_good_array_loop_ok (nums : Slice Std.I64) (g : Std.I64) (i : Std.Usize)
    (N : ℕ) (hiN : i.val < N) (hlenN : (Slice.len nums).val ≤ N)
    (hNbound : N < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) :
    ∃ r : Bool, is_good_array_loop nums g i = ok r := by
  -- strong induction on the measure (len nums) - i
  suffices H : ∀ k : ℕ, ∀ (g : Std.I64) (i : Std.Usize),
      i.val < N → (Slice.len nums).val ≤ N → ((Slice.len nums).val - i.val = k) →
      ∃ r : Bool, is_good_array_loop nums g i = ok r by
    exact H ((Slice.len nums).val - i.val) g i hiN hlenN rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro g i hiN hlenN hk
    rw [show is_good_array_loop nums g i
        = loop (fun (p : Std.I64 × Std.Usize) => is_good_array_loop.body nums p.1 p.2) (g, i) from rfl]
    rw [loop_unfold]
    by_cases hi : (i < Slice.len nums) = true
    · -- i < len: one step, increment i
      simp only []
      have hi' : i < Slice.len nums := by simpa using hi
      rw [is_good_array_loop_body_lt nums g i hi']
      -- index_usize succeeds (in bounds)
      have hib : i.val < (nums.val).length := by
        have hlen : (Slice.len nums).val = (nums.val).length := rfl
        have hlt : i.val < (Slice.len nums).val := hi'
        omega
      have hidx : Slice.index_usize nums i = ok (nums.val[i.val]) :=
        index_usize_ok nums i hib
      -- gcd_i64 succeeds
      have hgcd : ∃ g1 : Std.I64, gcd_i64 g (nums.val[i.val]) = ok g1 :=
        gcd_i64_ok g (nums.val[i.val])
      obtain ⟨g1, hg1⟩ := hgcd
      -- i + 1 succeeds (Usize add never fails)
      have hbit : (1#usize).val = 1 := rfl
      have hbound : i.val + (1#usize).val < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize := by
        rw [hbit]
        have hlt : i.val < (Slice.len nums).val := hi'
        omega
      have hadd := uscalar_add_ok i (1#usize) hbound
      set i3 : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize :=
        (⟨i.val + (1#usize).val, hbound⟩ : UScalar Aeneas.Std.UScalarTy.Usize) with hi3def
      have hi3 : (i + 1#usize : Result (UScalar Aeneas.Std.UScalarTy.Usize)) = ok i3 := hadd
      -- the value of i3
      have hi3val : i3.val = i.val + 1 := by
        show i.val + (1#usize).val = i.val + 1
        rw [hbit]
      by_cases hg1one : g1 = 1#i64
      · -- g1 = 1: body returns done true, loop terminates
        have hkey : (Aeneas.Std.bind (Slice.index_usize nums i) (fun i2 =>
            Aeneas.Std.bind (gcd_i64 g i2) (fun g1 =>
              if g1 = 1#i64 then ok (done true)
              else Aeneas.Std.bind (i + 1#usize) (fun i3 => ok (cont (g1, i3)))))
          : Result (ControlFlow (Std.I64 × Std.Usize) Bool))
          = ok (done true) := by
          rw [hidx, Std.pure_bind, hg1, Std.pure_bind, if_pos hg1one]
        rw [hkey, Std.pure_bind]
        exact ⟨true, rfl⟩
      · -- g1 ≠ 1: body returns cont (g1, i3), continue looping
        have hkey : (Aeneas.Std.bind (Slice.index_usize nums i) (fun i2 =>
            Aeneas.Std.bind (gcd_i64 g i2) (fun g1 =>
              if g1 = 1#i64 then ok (done true)
              else Aeneas.Std.bind (i + 1#usize) (fun i3 => ok (cont (g1, i3)))))
          : Result (ControlFlow (Std.I64 × Std.Usize) Bool))
          = ok (cont (g1, i3)) := by
          rw [hidx, Std.pure_bind, hg1, Std.pure_bind, hi3, if_neg hg1one, Std.pure_bind]
        rw [hkey]
        by_cases hi3lt : i3 < Slice.len nums
        · -- recurse: measure decreases
          have hi3N : i3.val < N := by
            have hlt : i3.val < (Slice.len nums).val := hi3lt
            omega
          have hmeasure : ((Slice.len nums).val - i3.val) < k := by
            have hlt : i3.val < (Slice.len nums).val := hi3lt
            omega
          obtain ⟨r, hr⟩ := ih ((Slice.len nums).val - i3.val) hmeasure g1 i3 hi3N hlenN rfl
          refine ⟨r, ?_⟩
          rw [Std.pure_bind]
          show loop (fun (p : Std.I64 × Std.Usize) => is_good_array_loop.body nums p.1 p.2) (g1, i3) = ok r
          exact hr
        · -- i3 ≥ len: this iteration terminates with done
          have hbody : (is_good_array_loop.body nums g1 i3 :
              Result (ControlFlow (Std.I64 × Std.Usize) Bool))
              = ok (done (decide ((g1 = 1#i64)))) := by
            conv_lhs => unfold is_good_array_loop.body
            have hi3' : ¬ (i3 < Slice.len nums) := by simpa using hi3lt
            rw [if_neg hi3']
          refine ⟨decide ((g1 = 1#i64)), ?_⟩
          rw [Std.pure_bind]
          show loop (fun (p : Std.I64 × Std.Usize) => is_good_array_loop.body nums p.1 p.2) (g1, i3)
            = ok (decide ((g1 = 1#i64)))
          conv_lhs => rw [loop_unfold (fun (p : Std.I64 × Std.Usize) => is_good_array_loop.body nums p.1 p.2) (g1, i3)]
          rw [show is_good_array_loop.body nums (g1, i3).1 (g1, i3).2
              = is_good_array_loop.body nums g1 i3 from rfl, hbody, Std.pure_bind]
    · -- i ≥ len: terminates with done (g = 1)
      simp only []
      have hbody : (is_good_array_loop.body nums g i :
          Result (ControlFlow (Std.I64 × Std.Usize) Bool))
          = ok (done (decide ((g = 1#i64)))) := by
        conv_lhs => unfold is_good_array_loop.body
        have hi' : ¬ (i < Slice.len nums) := by simpa using hi
        rw [if_neg hi']
      rw [hbody]
      refine ⟨decide ((g = 1#i64)), ?_⟩
      simp

end Dev.IsGoodArray

end -- Aegis.Dev.IsGoodArray

/-!
# Specifications of `Aegis.IsGoodArray.is_good_array`

LeetCode problem `check-if-it-is-a-good-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
  open Aegis.IsGoodArray (is_good_array)

  namespace AegisSpec.IsGoodArray

  def contents (nums : Slice Std.I64) : List Int := nums.val.map (fun x => x.val)

  def DvdAll (d : Int) (l : List Int) : Prop := ∀ x ∈ l, d ∣ x

  def IsGCDAll (g : Int) (l : List Int) : Prop :=
    0 < g ∧ DvdAll g l ∧ ∀ d : Int, 0 < d → DvdAll d l → d ∣ g

  def IsGCD2 (g : Int) (x y : Int) : Prop := IsGCDAll g [x, y]

  def IsPrimeInt (p : Int) : Prop := 1 < p ∧ ∀ d : Int, 0 < d → d ∣ p → d = 1 ∨ d = p

  def nth (l : List Int) (i : Nat) : Int := l.getD i 0

  def dot : List Int → List Int → Int
    | [], _ => 0
    | _ :: _, [] => 0
    | x :: xs, y :: ys => x * y + dot xs ys

  /-- Let g be the greatest positive integer that divides nums[i] for every i with 0 <= i < len(nums). For every nums satisfying the preconditions, the function returns a result r and r = true if and only if g = 1.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_1 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∃ r : Bool, is_good_array nums = ok r ∧ (r = true ↔ IsGCDAll 1 (contents nums)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∃ r : Bool, is_good_array nums = ok r ∧ (r = true ↔ IsGCDAll 1 (contents nums))) := by
    sorry

  /-- For every nums satisfying the preconditions, the function returns a result r; it does not fail, panic, or overflow.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_2 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∃ r : Bool, is_good_array nums = ok r := by
    -- translate the length hypotheses
    have hlen_eq : (contents nums).length = (Slice.len nums).val := by
      show (nums.val.map (fun x => x.val)).length = (nums.val).length
      rw [List.length_map]
    have hlen_pos : 1 ≤ (Slice.len nums).val := by rw [← hlen_eq]; exact hlen
    have hlen_max' : (Slice.len nums).val ≤ 100000 := by rw [← hlen_eq]; exact hlen_max
    -- the array length is positive, so the top-level `if` is false
    have hne : ¬ (Slice.len nums = 0#usize) := by
      intro h
      have hz := congrArg UScalar.val h
      rw [hz] at hlen_pos
      exact absurd hlen_pos (by norm_num)
    unfold is_good_array
    rw [if_neg hne]
    -- `index_usize nums 0` succeeds since `0 < len`
    have hzero : (0#usize : Std.Usize).val < (nums.val).length := by
      have h0 : (0#usize : Std.Usize).val = 0 := rfl
      have hlen : (Slice.len nums).val = (nums.val).length := rfl
      omega
    have hidx : Slice.index_usize nums (0#usize) = ok (nums.val[0]) :=
      Dev.IsGoodArray.index_usize_ok nums (0#usize) hzero
    rw [hidx, Std.pure_bind]
    -- apply the loop termination lemma
    obtain ⟨r, hr⟩ :=
      Dev.IsGoodArray.is_good_array_loop_ok nums (nums.val[0]) (1#usize) 100000
        (by have : (1#usize).val = 1 := rfl; omega) hlen_max'
        Dev.IsGoodArray.hundred_thousand_lt_two_pow_numBits
    exact ⟨r, hr⟩

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∃ r : Bool, is_good_array nums = ok r) := by
    sorry

  /-- For every nums satisfying the preconditions, whenever the function returns true, there exist integers c_0, c_1, ..., c_{len(nums)-1} such that sum_{i=0}^{len(nums)-1} c_i * nums[i] = 1.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_3 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∀ r : Bool, is_good_array nums = ok r → r = true →
        ∃ cs : List Int, cs.length = (contents nums).length ∧
          dot cs (contents nums) = 1 := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∀ r : Bool, is_good_array nums = ok r → r = true →
          ∃ cs : List Int, cs.length = (contents nums).length ∧
            dot cs (contents nums) = 1) := by
    sorry

  /-- For every nums satisfying the preconditions, if there exists an integer d with d > 1 such that d divides nums[i] for every i with 0 <= i < len(nums), then the function returns false.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_4 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hd : ∃ d : Int, 1 < d ∧ DvdAll d (contents nums)) :
      ∃ r : Bool, is_good_array nums = ok r ∧ r = false := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hd : ∃ d : Int, 1 < d ∧ DvdAll d (contents nums)), ∃ r : Bool, is_good_array nums = ok r ∧ r = false) := by
    sorry

  /-- For every nums satisfying the preconditions and every i with 0 <= i < len(nums), if nums[i] = 1, then the function returns true.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_5 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (i : Nat) (hi : i < (contents nums).length) (h1 : nth (contents nums) i = 1) :
      ∃ r : Bool, is_good_array nums = ok r ∧ r = true := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (i : Nat) (hi : i < (contents nums).length) (h1 : nth (contents nums) i = 1), ∃ r : Bool, is_good_array nums = ok r ∧ r = true) := by
    sorry

  /-- For every nums satisfying the preconditions and every i, j with 0 <= i < len(nums), 0 <= j < len(nums), and i != j, if gcd(nums[i], nums[j]) = 1, where gcd(x, y) is the greatest positive integer dividing both x and y, then the function returns true.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_6 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (i j : Nat)
      (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
      (hgcd : IsGCD2 1 (nth (contents nums) i) (nth (contents nums) j)) :
      ∃ r : Bool, is_good_array nums = ok r ∧ r = true := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (i j : Nat)
        (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
        (hgcd : IsGCD2 1 (nth (contents nums) i) (nth (contents nums) j)), ∃ r : Bool, is_good_array nums = ok r ∧ r = true) := by
    sorry

  /-- For every nums satisfying the preconditions and every bijection p from {0, ..., len(nums)-1} to itself, let ys be the array with len(ys) = len(nums) and ys[k] = nums[p(k)] for every k with 0 <= k < len(nums). Then whenever the function returns results r on nums and r' on ys, r = r'.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_7 (nums ys : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hys_len : (contents ys).length = (contents nums).length)
      (p : Nat → Nat)
      (hp_lt : ∀ a, a < (contents nums).length → p a < (contents nums).length)
      (hp_inj : ∀ a b, a < (contents nums).length → b < (contents nums).length → p a = p b → a = b)
      (hys : ∀ k, k < (contents nums).length → nth (contents ys) k = nth (contents nums) (p k)) :
      ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r' := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums ys : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hys_len : (contents ys).length = (contents nums).length)
        (p : Nat → Nat)
        (hp_lt : ∀ a, a < (contents nums).length → p a < (contents nums).length)
        (hp_inj : ∀ a b, a < (contents nums).length → b < (contents nums).length → p a = p b → a = b)
        (hys : ∀ k, k < (contents nums).length → nth (contents ys) k = nth (contents nums) (p k)), ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r') := by
    sorry

  /-- For every nums satisfying the preconditions, every value v, and every pair of distinct indices i, j with nums[i] = v and nums[j] = v, let xs be the array obtained from nums by deleting the element at index j: len(xs) = len(nums)-1, xs[k] = nums[k] for 0 <= k < j, and xs[k] = nums[k+1] for j <= k < len(xs). Then whenever the function returns results r on nums and r' on xs, r = r'.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_8 (nums xs : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (v : Int) (i j : Nat)
      (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
      (hvi : nth (contents nums) i = v) (hvj : nth (contents nums) j = v)
      (hxs_len : (contents xs).length = (contents nums).length - 1)
      (hxs_left : ∀ k, k < j → nth (contents xs) k = nth (contents nums) k)
      (hxs_right : ∀ k, j ≤ k → k < (contents xs).length →
        nth (contents xs) k = nth (contents nums) (k + 1)) :
      ∀ r r' : Bool, is_good_array nums = ok r → is_good_array xs = ok r' → r = r' := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums xs : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (v : Int) (i j : Nat)
        (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
        (hvi : nth (contents nums) i = v) (hvj : nth (contents nums) j = v)
        (hxs_len : (contents xs).length = (contents nums).length - 1)
        (hxs_left : ∀ k, k < j → nth (contents xs) k = nth (contents nums) k)
        (hxs_right : ∀ k, j ≤ k → k < (contents xs).length →
          nth (contents xs) k = nth (contents nums) (k + 1)), ∀ r r' : Bool, is_good_array nums = ok r → is_good_array xs = ok r' → r = r') := by
    sorry

  /-- For every nums satisfying the preconditions with len(nums) < 100000, and every integer k with 1 <= k <= 1000000000, if the function returns true on nums, then the function returns true on the array nums' of length len(nums)+1 with nums'[i] = nums[i] for 0 <= i < len(nums) and nums'[len(nums)] = k.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_9 (nums nums' : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hlen_lt : (contents nums).length < 100000)
      (k : Int) (hk_low : 1 ≤ k) (hk_high : k ≤ 1000000000)
      (h'len : (contents nums').length = (contents nums).length + 1)
      (h'prefix : ∀ i, i < (contents nums).length →
        nth (contents nums') i = nth (contents nums) i)
      (h'last : nth (contents nums') (contents nums).length = k) :
      ∀ r : Bool, is_good_array nums = ok r → r = true →
        ∃ r' : Bool, is_good_array nums' = ok r' ∧ r' = true := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums nums' : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hlen_lt : (contents nums).length < 100000)
        (k : Int) (hk_low : 1 ≤ k) (hk_high : k ≤ 1000000000)
        (h'len : (contents nums').length = (contents nums).length + 1)
        (h'prefix : ∀ i, i < (contents nums).length →
          nth (contents nums') i = nth (contents nums) i)
        (h'last : nth (contents nums') (contents nums).length = k), ∀ r : Bool, is_good_array nums = ok r → r = true →
          ∃ r' : Bool, is_good_array nums' = ok r' ∧ r' = true) := by
    sorry

  /-- For every nums satisfying the preconditions, if the function returns false on nums, then for every nonempty subsequence xs of nums, the function returns false on xs. Here a nonempty subsequence is defined by indices i_0 < i_1 < ... < i_{m-1} with m >= 1 and 0 <= i_0 <= i_{m-1} < len(nums), and xs[k] = nums[i_k] for 0 <= k < m.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_10 (nums xs : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (m : Nat) (hm : 1 ≤ m) (idx : Nat → Nat)
      (hidx_mono : ∀ a b, a < m → b < m → a < b → idx a < idx b)
      (hidx_bound : ∀ a, a < m → idx a < (contents nums).length)
      (hxs_len : (contents xs).length = m)
      (hxs : ∀ a, a < m → nth (contents xs) a = nth (contents nums) (idx a)) :
      ∀ r : Bool, is_good_array nums = ok r → r = false →
        ∃ r' : Bool, is_good_array xs = ok r' ∧ r' = false := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums xs : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (m : Nat) (hm : 1 ≤ m) (idx : Nat → Nat)
        (hidx_mono : ∀ a b, a < m → b < m → a < b → idx a < idx b)
        (hidx_bound : ∀ a, a < m → idx a < (contents nums).length)
        (hxs_len : (contents xs).length = m)
        (hxs : ∀ a, a < m → nth (contents xs) a = nth (contents nums) (idx a)), ∀ r : Bool, is_good_array nums = ok r → r = false →
          ∃ r' : Bool, is_good_array xs = ok r' ∧ r' = false) := by
    sorry

  /-- For every two arrays nums and ys satisfying the preconditions, let g be the greatest positive integer dividing every element of nums, and let h be the greatest positive integer dividing every element of ys. If g = h, then whenever the function returns results r on nums and r' on ys, r = r'.
    Preconditions: nums and ys are slices of 64-bit integers with 1 <= len(nums) <= 100000 and 1 <= len(ys) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000, and for every i with 0 <= i < len(ys), 1 <= ys[i] <= 1000000000. -/
  theorem spec_11 (nums ys : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hys_len : 1 ≤ (contents ys).length)
      (hys_len_max : (contents ys).length ≤ 100000)
      (hys_range : ∀ y ∈ contents ys, 1 ≤ y ∧ y ≤ 1000000000)
      (g h : Int) (hg : IsGCDAll g (contents nums)) (hh : IsGCDAll h (contents ys))
      (hgh : g = h) :
      ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r' := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (nums ys : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hys_len : 1 ≤ (contents ys).length)
        (hys_len_max : (contents ys).length ≤ 100000)
        (hys_range : ∀ y ∈ contents ys, 1 ≤ y ∧ y ≤ 1000000000)
        (g h : Int) (hg : IsGCDAll g (contents nums)) (hh : IsGCDAll h (contents ys))
        (hgh : g = h), ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r') := by
    sorry

  /-- For every nums satisfying the preconditions, if the function returns false on nums, then there exists a prime p, meaning an integer p > 1 whose only positive divisors are 1 and p, such that p divides nums[i] for every i with 0 <= i < len(nums).
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_12 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∀ r : Bool, is_good_array nums = ok r → r = false →
        ∃ p : Int, IsPrimeInt p ∧ DvdAll p (contents nums) := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∀ r : Bool, is_good_array nums = ok r → r = false →
          ∃ p : Int, IsPrimeInt p ∧ DvdAll p (contents nums)) := by
    sorry

  end AegisSpec.IsGoodArray
