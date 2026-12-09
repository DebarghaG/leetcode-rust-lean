import Aegis.HasTrailingZeros.Code.Funs

/-
Proof of `spec_3` (check-if-bitwise-or-has-trailing-zeros).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.HasTrailingZeros.has_trailing_zeros`

LeetCode problem `check-if-bitwise-or-has-trailing-zeros`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.HasTrailingZeros

  def item (nums : Slice Std.I64) (i : Nat) : Int :=
    match nums.val[i]? with
    | some x => x.val
    | none => 0

  def EvenInt (v : Int) : Prop := ∃ k : Int, v = 2 * k

  def OddInt (v : Int) : Prop := ∃ k : Int, v = 2 * k + 1

  def bor (a b : Int) : Int := ((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).toInt

  def orOver (f : Nat → Int) : List Nat → Int
    | [] => 0
    | i :: is => bor (f i) (orOver f is)

  def swapList (l : List Std.I64) (i j : Nat) : List Std.I64 :=
    (l.set i (l[j]!)).set j (l[i]!)

  /-- The function returns a result r, and r = true if and only if there exists a set S of indices such that S is a subset of {0, 1, ..., len(nums)-1}, |S| >= 2, and the bitwise OR of nums[k] over all k in S is even (equivalently, has at least one trailing zero in binary).
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_1 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100) :
      ∃ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r ∧
        (r = true ↔ ∃ S : List Nat, (∀ k ∈ S, k < nums.val.length) ∧ S.Nodup ∧
          2 ≤ S.length ∧ EvenInt (orOver (item nums) S)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100), ∃ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r ∧
          (r = true ↔ ∃ S : List Nat, (∀ k ∈ S, k < nums.val.length) ∧ S.Nodup ∧
            2 ≤ S.length ∧ EvenInt (orOver (item nums) S))) := by
    sorry

  /-- For every valid nums, the function returns a result r and does not fail (no panic, no out-of-bounds access, and no arithmetic or bitwise-operation overflow).
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_2 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100) :
      ∃ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100), ∃ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r) := by
    sorry

  namespace Spec3Helpers

  open Aegis.HasTrailingZeros

  /-- Parity predicate matching exactly the loop body's even-check. -/
  def pe (x : Std.I64) : Bool :=
    decide (x.val.tmod 2 = 0)

  /-- Number of even entries in `nums.val` at indices `≥ i`. -/
  def countEven (nums : Aeneas.Std.Slice Aeneas.Std.I64) (i : Nat) : Nat :=
    (nums.val.drop i).countP pe

  /-- One-step unfolding of the generic Aeneas loop. -/
  theorem loop_step {α β : Type} (body : α → Result (Aeneas.Std.ControlFlow α β))
      (x : α) :
      Aeneas.Std.loop body x =
        (do let r ← body x;
            match r with
              | Aeneas.Std.ControlFlow.cont z => Aeneas.Std.loop body z
              | Aeneas.Std.ControlFlow.done z => ok z) := by
    conv_lhs => rw [Aeneas.Std.loop]
    rfl

  /-- `index_usize` in terms of the slice's own getElem?. -/
  theorem index_usize_eq (v : Aeneas.Std.Slice Std.I64) (i : Std.Usize) :
      Aeneas.Std.Slice.index_usize v i =
        (match v[i]? with | none => fail Error.arrayOutOfBounds | some x => ok x) := by
    unfold Aeneas.Std.Slice.index_usize
    rcases h : v[i]? with _ | x <;> rfl

  /-- When `i < len`, `index_usize` returns the element. -/
  theorem index_usize_ok (v : Aeneas.Std.Slice Std.I64) (i : Std.Usize)
      (h : (i : Nat) < v.val.length) :
      Aeneas.Std.Slice.index_usize v i = ok (v.val[(i : Nat)]!) := by
    rw [index_usize_eq]
    have hev : v.val[(i : Nat)]? = some (v.val[(i : Nat)]!) := by
      rw [List.getElem?_eq_getElem h, getElem!_pos v.val _ h]
    show (match v.val[(i : Nat)]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok (v.val[(i : Nat)]!)
    rw [hev]

  /-- Bridge: if `v` is even then the body's even-check is true. -/
  theorem mod_two_eq_zero_of_even (v : Std.I64) (k : Int) (hk : v.val = 2 * k) :
      (v % 2#i64 : Result Std.I64) = ok 0#i64 := by
    show Aeneas.Std.IScalar.rem v (2#i64) = ok (0#i64)
    unfold Aeneas.Std.IScalar.rem
    rw [if_pos]
    · apply congrArg ok
      apply I64.bv_eq_imp_eq_iff.mpr
      show v.bv.srem ((2#i64 : Std.I64).bv) = (0#i64 : Std.I64).bv
      apply BitVec.toInt_inj.mp
      rw [BitVec.toInt_srem]
      have hw : ((2#i64 : Std.I64).bv).toInt = 2 := by decide
      rw [hw]
      show v.val.tmod 2 = 0
      rw [hk]
      exact Int.tmod_eq_zero_of_dvd ⟨k, rfl⟩
    · decide

  /-- The modular result can be computed explicitly. -/
  theorem mod_two_exists (v : Std.I64) :
      ∃ m : Std.I64, (v % 2#i64 : Result Std.I64) = ok m ∧ m.val = v.val.tmod 2 := by
    have h : (v % 2#i64 : Result Std.I64) = Aeneas.Std.IScalar.rem v (2#i64) := rfl
    rw [h]
    unfold Aeneas.Std.IScalar.rem
    rw [if_pos (by decide : (2#i64 : Std.I64).val != 0)]
    refine ⟨_, rfl, ?_⟩
    show (v.bv.srem ((2#i64 : Std.I64).bv)).toInt = v.val.tmod 2
    rw [BitVec.toInt_srem]
    have hw : ((2#i64 : Std.I64).bv).toInt = 2 := by decide
    rw [hw]
    rfl

  /-- Injectivity of the `ok` constructor of the Aeneas result monad. -/
  theorem result_ok_inj {β : Type} {a b : β}
      (h : (@Aeneas.Std.Result.ok.{0} β a) = (@Aeneas.Std.Result.ok.{0} β b)) : a = b := by
    unfold Aeneas.Std.Result at h
    exact Data.Coinductive.ret_inj.mp h

  /-- The body's even-check on the unwrapped modular value agrees with `pe`. -/
  theorem eq_zero_iff_pe (v : Std.I64) (i3 : Std.I64)
      (h : (v % 2#i64 : Result Std.I64) = ok i3) :
      (i3 = 0#i64) ↔ pe v = true := by
    obtain ⟨m, hm, hmval⟩ := mod_two_exists v
    rw [hm] at h
    have hmi : m = i3 := result_ok_inj h
    subst hmi
    unfold pe
    have hval0 : (0#i64 : Std.I64).val = 0 := rfl
    constructor
    · intro hi
      apply decide_eq_true_eq.mpr
      rw [← hmval, hi, hval0]
    · intro hpe
      apply IScalar.val_eq_imp
      rw [hmval]
      simpa using hpe

  /-- Monadic add on `Std.I64` respects unwrapped arithmetic when in bounds. -/
  theorem add_val_eq (a b : Std.I64)
      (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val + b.val ∧ a.val + b.val < 2 ^ (IScalarTy.I64.numBits - 1)) :
      ∃ y : Std.I64, (a + b : Result Std.I64) = ok y ∧ y.val = a.val + b.val := by
    have hab : (a + b : Result Std.I64) = IScalar.tryMk IScalarTy.I64 (a.val + b.val) := rfl
    rw [hab]
    unfold IScalar.tryMk IScalar.tryMkOpt
    have hcb : IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true := by
      unfold IScalar.check_bounds; rw [decide_eq_true_eq]; exact h
    rw [dif_pos hcb]
    exact ⟨_, rfl, IScalar.ofInt_val_eq h⟩

  /-- Monadic add on `Std.Usize` respects unwrapped arithmetic when in bounds. -/
  theorem usize_add_val (u : Std.Usize)
      (h : u.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
      ∃ w : Std.Usize, (u + (1#usize) : Result Std.Usize) = ok w ∧ w.val = u.val + 1 := by
    have hab : (u + (1#usize) : Result Std.Usize)
        = UScalar.tryMk UScalarTy.Usize (u.val + ((1#usize : Std.Usize)).val) := rfl
    rw [hab]
    unfold UScalar.tryMk UScalar.tryMkOpt
    have hcb : UScalar.check_bounds UScalarTy.Usize (u.val + ((1#usize : Std.Usize)).val) = true := by
      unfold UScalar.check_bounds
      rw [decide_eq_true_eq]
      show u.val + 1 < 2 ^ UScalarTy.Usize.numBits
      exact h
    rw [dif_pos hcb]
    refine ⟨_, rfl, ?_⟩
    rfl

  /-- One-step reduction of the loop body at index `i < len`. -/
  theorem body_step (nums : Aeneas.Std.Slice Std.I64) (c : Std.I64) (i : Std.Usize)
      (h : (i : Nat) < nums.val.length)
      (hbd : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits)
      (hc0 : 0 ≤ c.val)
      (hcb : c.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1)) :
      ∃ (v : Std.I64) (w : Std.Usize),
        has_trailing_zeros_loop.body nums c i = ok (Aeneas.Std.ControlFlow.cont (v, w)) ∧
        v.val = c.val + (if pe (nums.val[(i : Nat)]!) then 1 else 0) ∧
        w.val = i.val + 1 := by
    unfold has_trailing_zeros_loop.body
    rw [index_usize_ok nums i h]
    rw [if_pos (show i < Aeneas.Std.Slice.len nums by simpa using h)]
    simp only [bind_ok]
    obtain ⟨m, hm, hmval⟩ := mod_two_exists (nums.val[(i : Nat)]!)
    rw [hm]
    simp only [bind_ok]
    by_cases hm0 : m = 0#i64
    · rw [if_pos hm0]
      have hpe : pe (nums.val[(i : Nat)]!) = true :=
        ((eq_zero_iff_pe _ _ hm).mp hm0)
      have hb1 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ c.val + (1#i64).val ∧ c.val + (1#i64).val < 2 ^ (IScalarTy.I64.numBits - 1) := by
        have : ((1#i64 : Std.I64)).val = 1 := rfl
        rw [this]; constructor <;> omega
      obtain ⟨v, hv, hvval⟩ := add_val_eq c (1#i64) hb1
      obtain ⟨w, hw, hwval⟩ := usize_add_val i hbd
      refine ⟨v, w, ?_, ?_, ?_⟩
      · rw [hv, hw]; simp only [bind_ok]
      · rw [hvval]; simp only [hpe, if_true]; rfl
      · rw [hwval]
    · rw [if_neg hm0]
      have hpe : pe (nums.val[(i : Nat)]!) = false :=
        Bool.eq_false_iff.mpr (fun hc => hm0 ((eq_zero_iff_pe _ _ hm).mpr hc))
      obtain ⟨w, hw, hwval⟩ := usize_add_val i hbd
      refine ⟨c, w, ?_, ?_, ?_⟩
      · rw [hw]; simp only [bind_ok]
      · simp only [hpe, Bool.false_eq_true, if_false, add_zero]
      · rw [hwval]

  /-- Characterization of the loop by strong induction on the remaining length. -/
  theorem loop_char (nums : Aeneas.Std.Slice Std.I64) (c : Std.I64) (i : Std.Usize)
      (hlen : nums.val.length ≤ 100)
      (hc0 : 0 ≤ c.val)
      (hcle : c.val + countEven nums i.val ≤ nums.val.length) :
      ∃ ec : Std.I64, has_trailing_zeros_loop nums c i = ok ec ∧
        ec.val = c.val + countEven nums i.val := by
    have key : ∀ n : Nat, ∀ (c : Std.I64) (i : Std.Usize),
        nums.val.length - i.val = n →
        0 ≤ c.val → c.val + countEven nums i.val ≤ nums.val.length →
        ∃ ec : Std.I64, has_trailing_zeros_loop nums c i = ok ec ∧
          ec.val = c.val + countEven nums i.val := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro c i hn hc0 hcle
        unfold has_trailing_zeros_loop
        rw [loop_step]
        dsimp only
        by_cases hi : (i : Nat) < nums.val.length
        · have hbd : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
            have h32 : (32 : ℕ) ≤ UScalarTy.Usize.numBits := by
              rcases System.Platform.numBits_eq with h32 | h64
              · rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl, h32]
              · rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl, h64]
                norm_num
            have hle : nums.val.length ≤ 100 := hlen
            calc (i : Nat) + 1 ≤ nums.val.length := by omega
              _ ≤ 100 := hle
              _ < 2 ^ 32 := by norm_num
              _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32
          have hc63 : c.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1) := by
            have hle : nums.val.length ≤ 100 := hlen
            have hb : c.val + countEven nums i.val ≤ nums.val.length := hcle
            have hnumbits : (63 : ℕ) ≤ IScalarTy.I64.numBits - 1 := by decide
            have hcc : c.val ≤ 100 := by
              have : countEven nums i.val ≥ 0 := Nat.zero_le _
              omega
            have h2 : (2 : ℤ) ^ 63 ≤ (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) :=
              pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hnumbits
            have hge : (101 : ℤ) < (2 : ℤ) ^ 63 := by norm_num
            omega
          obtain ⟨v, w, hbodystep, hvval, hwval⟩ := body_step nums c i hi hbd hc0 hc63
          rw [hbodystep]
          simp only [bind_ok]
          have hmeasure : nums.val.length - (w.val) < n := by
            rw [hwval]
            omega
          -- countEven decomposition
          have hcount : countEven nums i.val =
              (if pe (nums.val[(i : Nat)]!) then 1 else 0) + countEven nums ((i : Nat) + 1) := by
            unfold countEven
            have hdrop : nums.val.drop (i : Nat) =
                (nums.val[(i : Nat)]!) :: nums.val.drop ((i : Nat) + 1) := by
              have := List.drop_eq_getElem_cons hi
              rw [show nums.val[(i : Nat)] = nums.val[(i : Nat)]! from
                (getElem!_pos nums.val _ hi).symm] at this
              exact this
            rw [hdrop, List.countP_cons, Nat.add_comm]
          have hv0 : (0 : ℤ) ≤ v.val := by rw [hvval]; split <;> positivity
          have hcw : countEven nums w.val = countEven nums ((i : Nat) + 1) := by
            rw [hwval]
          have hvinv : v.val + countEven nums w.val ≤ nums.val.length := by
            rw [hvval, hcw]
            have hc := hcount
            rcases Bool.eq_false_or_eq_true (pe (nums.val[(i : Nat)]!)) with hpe | hpe <;>
              simp only [hpe, Bool.false_eq_true, reduceIte, if_true, if_false] at hc ⊢ <;>
                omega
          obtain ⟨ec, hec, hecval⟩ := ih (nums.val.length - w.val) hmeasure v w rfl hv0 hvinv
          refine ⟨ec, hec, ?_⟩
          have goal_eq : ec.val = c.val + countEven nums i.val := by
            rw [hecval, hvval, hcw, hcount]; push_cast; ring
          exact goal_eq
        · have hbody : has_trailing_zeros_loop.body nums c i = ok (Aeneas.Std.ControlFlow.done c) := by
            unfold has_trailing_zeros_loop.body
            have : ¬ (i < Aeneas.Std.Slice.len nums) := by
              intro hc
              exact hi (by simpa using hc)
            rw [if_neg this]
          rw [hbody]
          simp only [bind_ok]
          refine ⟨c, rfl, ?_⟩
          have hz : countEven nums i.val = 0 := by
            unfold countEven
            rw [List.drop_eq_nil_of_le (by omega)]
            simp
          rw [hz]
          simp
    exact key (nums.val.length - i.val) c i rfl hc0 hcle

  /-- If two distinct indices both point to even entries, at least two entries are even. -/
  theorem countEven_ge_two (nums : Aeneas.Std.Slice Std.I64) (i j : Nat)
      (hij : i < j) (hj : j < nums.val.length)
      (hei : pe (nums.val[i]!) = true) (hej : pe (nums.val[j]!) = true) :
      2 ≤ countEven nums 0 := by
    have hi : i < nums.val.length := lt_trans hij hj
    -- countEven nums 0 = full count
    have hfull : countEven nums 0 = nums.val.countP pe := by
      unfold countEven; rw [List.drop_zero]
    -- split at i
    have hsplit : nums.val = nums.val.take i ++ nums.val.drop i :=
      (List.take_append_drop i nums.val).symm
    -- decompose drop i
    have hdropi : nums.val.drop i = (nums.val[i]!) :: nums.val.drop (i + 1) := by
      have := List.drop_eq_getElem_cons hi
      rw [show nums.val[(i : Nat)] = nums.val[(i : Nat)]! from
        (getElem!_pos nums.val _ hi).symm] at this
      exact this
    -- countP of drop i
    have hcp_dropi : (nums.val.drop i).countP pe =
        1 + (nums.val.drop (i + 1)).countP pe := by
      rw [hdropi, List.countP_cons, if_pos hei, Nat.add_comm]
    -- index of j inside drop (i+1)
    have hjlt : j - (i + 1) < (nums.val.drop (i + 1)).length := by
      rw [List.length_drop]
      omega
    have hgetj : (nums.val.drop (i + 1))[j - (i + 1)] = nums.val[j] := by
      rw [List.getElem_drop]
      congr 1
      omega
    have hcp_dropi_ge : 1 ≤ (nums.val.drop (i + 1)).countP pe := by
      have hble := List.boole_getElem_le_countP (p := pe)
        (l := nums.val.drop (i + 1)) hjlt
      have hpej : pe (nums.val.drop (i + 1))[j - (i + 1)] = true := by
        rw [hgetj]
        rw [show (nums.val[j] : Std.I64) = nums.val[j]! from
          (getElem!_pos nums.val _ hj).symm]; exact hej
      rw [hpej] at hble
      simpa using hble
    rw [hfull, hsplit, List.countP_append, hcp_dropi]
    omega

  /-- For an in-range index, `item` is the value of the element. -/
  theorem item_eq_val (nums : Slice Std.I64) (i : Nat) (hi : i < nums.val.length) :
      item nums i = ((nums.val[i]!).val : Int) := by
    unfold item
    have hev : nums.val[i]? = some (nums.val[i]!) := by
      rw [List.getElem?_eq_getElem hi, getElem!_pos nums.val _ hi]
    rw [hev]

  /-- Parity bridge: `EvenInt (item nums i)` iff the loop's even-check `pe` fires. -/
  theorem evenInt_item_iff_pe (nums : Slice Std.I64) (i : Nat)
      (hi : i < nums.val.length) :
      EvenInt (item nums i) ↔ pe (nums.val[i]!) = true := by
    rw [item_eq_val nums i hi]
    unfold pe
    -- EvenInt v ↔ Even v (on ℤ), and tmod v 2 = 0 ↔ Even v
    constructor
    · rintro ⟨k, hk⟩
      apply decide_eq_true_eq.mpr
      have hdvd : (2 : ℤ) ∣ (nums.val[i]!).val := ⟨k, hk⟩
      have := Int.dvd_iff_tmod_eq_zero.mp hdvd
      simpa using this
    · intro hpe
      have htmod : ((nums.val[i]!).val.tmod 2) = 0 := decide_eq_true_eq.mp hpe
      have hdvd : (2 : ℤ) ∣ (nums.val[i]!).val :=
        Int.dvd_iff_tmod_eq_zero.mpr (by simpa using htmod)
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨k, hk⟩

  end Spec3Helpers

  /-- Whenever the function returns a result r, if there exist distinct indices i and j with 0 <= i < j < len(nums) such that nums[i] is even and nums[j] is even, then r = true.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_3 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100) :
      ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
        (∃ i j, i < j ∧ j < nums.val.length ∧ EvenInt (item nums i) ∧
          EvenInt (item nums j)) →
        r = true := by
    intro r htr ⟨i, j, hij, hj, hei_even, hej_even⟩
    have hi : i < nums.val.length := lt_trans hij hj
    have hpi : Spec3Helpers.pe (nums.val[i]!) = true :=
      (Spec3Helpers.evenInt_item_iff_pe nums i hi).mp hei_even
    have hpj : Spec3Helpers.pe (nums.val[j]!) = true :=
      (Spec3Helpers.evenInt_item_iff_pe nums j hj).mp hej_even
    have hle : Spec3Helpers.countEven nums 0 ≤ nums.val.length := by
      unfold Spec3Helpers.countEven; rw [List.drop_zero]; exact List.countP_le_length
    obtain ⟨ec, hec, hecval⟩ :=
      Spec3Helpers.loop_char nums 0#i64 0#usize hlen' (by norm_num) (by simp [hle])
    have hge : 2 ≤ ec.val := by
      have h2 := Spec3Helpers.countEven_ge_two nums i j hij hj hpi hpj
      have hz0 : (0#i64 : Std.I64).val = 0 := rfl
      have hz1 : (0#usize : Std.Usize).val = 0 := rfl
      rw [hz0, hz1] at hecval
      omega
    unfold Aegis.HasTrailingZeros.has_trailing_zeros at htr
    rw [hec] at htr
    simp only [bind_ok] at htr
    have heq := Spec3Helpers.result_ok_inj htr
    have hge' : (2#i64 : Std.I64) ≤ ec := by
      have hv2 : (2#i64 : Std.I64).val = 2 := rfl
      show (2#i64 : Std.I64).val ≤ ec.val
      omega
    have hb : (decide (ec ≥ 2#i64) : Bool) = true := by
      apply decide_eq_true_eq.mpr
      exact hge'
    rw [hb] at heq
    exact heq.symm

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100), ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
          (∃ i j, i < j ∧ j < nums.val.length ∧ EvenInt (item nums i) ∧
            EvenInt (item nums j)) →
          r = true) := by
    sorry

  /-- Whenever the function returns a result r, if r = true, then there exist distinct indices i and j with 0 <= i < j < len(nums) such that nums[i] is even and nums[j] is even.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_4 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100) :
      ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r → r = true →
        ∃ i j, i < j ∧ j < nums.val.length ∧ EvenInt (item nums i) ∧
          EvenInt (item nums j) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100), ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r → r = true →
          ∃ i j, i < j ∧ j < nums.val.length ∧ EvenInt (item nums i) ∧
            EvenInt (item nums j)) := by
    sorry

  /-- For every valid nums with len(nums) = 2, whenever the function returns a result r, r = true if and only if both nums[0] and nums[1] are even.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_5 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100)
      (hlen2 : nums.val.length = 2) :
      ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
        (r = true ↔ EvenInt (item nums 0) ∧ EvenInt (item nums 1)) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100)
        (hlen2 : nums.val.length = 2), ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
          (r = true ↔ EvenInt (item nums 0) ∧ EvenInt (item nums 1))) := by
    sorry

  /-- For every valid nums such that nums[i] is odd for every i with 0 <= i < len(nums), whenever the function returns a result r, r = false.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_6 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100)
      (hodd : ∀ i, i < nums.val.length → OddInt (item nums i)) :
      ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r → r = false := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100)
        (hodd : ∀ i, i < nums.val.length → OddInt (item nums i)), ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r → r = false) := by
    sorry

  /-- For every such nums and nums2 satisfying, for every i with 0 <= i < len(nums), nums[i] is even if and only if nums2[i] is even, whenever has_trailing_zeros(nums) returns r and has_trailing_zeros(nums2) returns r2, we have r = r2.
    Preconditions: nums and nums2 are slices of 64-bit signed integers, each has length between 2 and 100 inclusive, each entry of each is between 1 and 100 inclusive, and len(nums) = len(nums2). -/
  theorem spec_7 (nums nums2 : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100)
      (hlen2 : 2 ≤ nums2.val.length) (hlen2' : nums2.val.length ≤ 100)
      (hrange2 : ∀ i, i < nums2.val.length → 1 ≤ item nums2 i ∧ item nums2 i ≤ 100)
      (hlen_eq : nums.val.length = nums2.val.length)
      (heven : ∀ i, i < nums.val.length → (EvenInt (item nums i) ↔ EvenInt (item nums2 i))) :
      ∀ r r2, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
        Aegis.HasTrailingZeros.has_trailing_zeros nums2 = ok r2 → r = r2 := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums nums2 : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100)
        (hlen2 : 2 ≤ nums2.val.length) (hlen2' : nums2.val.length ≤ 100)
        (hrange2 : ∀ i, i < nums2.val.length → 1 ≤ item nums2 i ∧ item nums2 i ≤ 100)
        (hlen_eq : nums.val.length = nums2.val.length)
        (heven : ∀ i, i < nums.val.length → (EvenInt (item nums i) ↔ EvenInt (item nums2 i))), ∀ r r2, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
          Aegis.HasTrailingZeros.has_trailing_zeros nums2 = ok r2 → r = r2) := by
    sorry

  /-- For every valid nums and every pair of indices i and j with 0 <= i < j < len(nums), let nums_swapped be the slice obtained from nums by exchanging the entries at positions i and j. Whenever has_trailing_zeros(nums) returns r and has_trailing_zeros(nums_swapped) returns r_swapped, we have r = r_swapped.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_8 (nums nums_swapped : Slice Std.I64) (i j : Nat)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
      (hij : i < j) (hj : j < nums.val.length)
      (hswap : nums_swapped.val = swapList nums.val i j) :
      ∀ r r_swapped, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
        Aegis.HasTrailingZeros.has_trailing_zeros nums_swapped = ok r_swapped →
        r = r_swapped := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums nums_swapped : Slice Std.I64) (i j : Nat)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
        (hij : i < j) (hj : j < nums.val.length)
        (hswap : nums_swapped.val = swapList nums.val i j), ∀ r r_swapped, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
          Aegis.HasTrailingZeros.has_trailing_zeros nums_swapped = ok r_swapped →
          r = r_swapped) := by
    sorry

  /-- Let nums_appended be the slice obtained by appending x to nums, so len(nums_appended) = len(nums)+1, nums_appended[k] = nums[k] for 0 <= k < len(nums), and nums_appended[len(nums)] = x. Whenever has_trailing_zeros(nums) returns r and has_trailing_zeros(nums_appended) returns r_appended, we have r = r_appended.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 99, for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100, and x is an odd integer with 1 <= x <= 100. -/
  theorem spec_9 (nums nums_appended : Slice Std.I64) (x : Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 99)
      (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
      (hx_odd : OddInt x.val) (hx1 : 1 ≤ x.val) (hx100 : x.val ≤ 100)
      (happ : nums_appended.val = nums.val ++ [x]) :
      ∀ r r_appended, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
        Aegis.HasTrailingZeros.has_trailing_zeros nums_appended = ok r_appended →
        r = r_appended := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums nums_appended : Slice Std.I64) (x : Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 99)
        (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
        (hx_odd : OddInt x.val) (hx1 : 1 ≤ x.val) (hx100 : x.val ≤ 100)
        (happ : nums_appended.val = nums.val ++ [x]), ∀ r r_appended, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
          Aegis.HasTrailingZeros.has_trailing_zeros nums_appended = ok r_appended →
          r = r_appended) := by
    sorry

  /-- Let nums_appended be the slice obtained by appending x to nums. Whenever has_trailing_zeros(nums) returns true and has_trailing_zeros(nums_appended) returns r_appended, we have r_appended = true.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 99, for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100, and x is an integer with 1 <= x <= 100. -/
  theorem spec_10 (nums nums_appended : Slice Std.I64) (x : Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 99)
      (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
      (hx1 : 1 ≤ x.val) (hx100 : x.val ≤ 100)
      (happ : nums_appended.val = nums.val ++ [x]) :
      ∀ r_appended, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok true →
        Aegis.HasTrailingZeros.has_trailing_zeros nums_appended = ok r_appended →
        r_appended = true := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums nums_appended : Slice Std.I64) (x : Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 99)
        (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
        (hx1 : 1 ≤ x.val) (hx100 : x.val ≤ 100)
        (happ : nums_appended.val = nums.val ++ [x]), ∀ r_appended, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok true →
          Aegis.HasTrailingZeros.has_trailing_zeros nums_appended = ok r_appended →
          r_appended = true) := by
    sorry

  /-- Let nums_appended be the slice obtained by appending x to nums. Whenever has_trailing_zeros(nums_appended) returns r_appended, we have r_appended = true.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 99, for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100, exactly one index i has nums[i] even, and x is an even integer with 1 <= x <= 100. -/
  theorem spec_11 (nums nums_appended : Slice Std.I64) (x : Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 99)
      (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
      (hexactly : ∃ i, i < nums.val.length ∧ EvenInt (item nums i) ∧
        ∀ k, k < nums.val.length → EvenInt (item nums k) → k = i)
      (hx_even : EvenInt x.val) (hx1 : 1 ≤ x.val) (hx100 : x.val ≤ 100)
      (happ : nums_appended.val = nums.val ++ [x]) :
      ∀ r_appended, Aegis.HasTrailingZeros.has_trailing_zeros nums_appended = ok r_appended →
        r_appended = true := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (nums nums_appended : Slice Std.I64) (x : Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 99)
        (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
        (hexactly : ∃ i, i < nums.val.length ∧ EvenInt (item nums i) ∧
          ∀ k, k < nums.val.length → EvenInt (item nums k) → k = i)
        (hx_even : EvenInt x.val) (hx1 : 1 ≤ x.val) (hx100 : x.val ≤ 100)
        (happ : nums_appended.val = nums.val ++ [x]), ∀ r_appended, Aegis.HasTrailingZeros.has_trailing_zeros nums_appended = ok r_appended →
          r_appended = true) := by
    sorry

  /-- Whenever has_trailing_zeros(nums) returns false, for every pair of distinct indices i and j with 0 <= i < j < len(nums), the bitwise OR of nums[i] and nums[j] is odd (equivalently, has no trailing zero).
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_12 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100) :
      ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r → r = false →
        ∀ i j, i < j → j < nums.val.length →
          OddInt (bor (item nums i) (item nums j)) := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100), ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r → r = false →
          ∀ i j, i < j → j < nums.val.length →
            OddInt (bor (item nums i) (item nums j))) := by
    sorry

  end AegisSpec.HasTrailingZeros
