import Aegis.HasTrailingZeros.Code.Funs

/-
Proof of `spec_5` (check-if-bitwise-or-has-trailing-zeros).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.HasTrailingZeros.Spec5Helpers

/-!
# Helper lemmas for `spec_5` of `Aegis.HasTrailingZeros`

These develop the computation of the trailing-zeros loop over a two-element slice.
-/

open Aeneas Aeneas.Std Result
open Aegis.HasTrailingZeros

namespace Aegis.HasTrailingZeros.Spec5

/-- For an integer `x` in the 64-bit signed range, `tryMk` succeeds. -/
theorem tryMk_opt_in_range (x : Int) (h1 : -(2 ^ 63) ≤ x) (h2 : x < 2 ^ 63) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x =
      ok ⟨(x : BitVec 64)⟩ := by
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    show decide (_ ∧ _) = true
    simp only [decide_eq_true_eq]
    have hnum : Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 := rfl
    rw [hnum]
    constructor <;> [skip; skip] <;> norm_num <;> omega
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  simp only [hb, dif_pos]
  rfl

/-- Monadic addition on `I64` succeeds when the sum is in range. -/
theorem add_ok (a b : Std.I64)
    (h1 : -(2 ^ 63) ≤ a.val + b.val) (h2 : a.val + b.val < 2 ^ 63) :
    a + b = ok ⟨((a.val + b.val : Int) : BitVec 64)⟩ := by
  show Aeneas.Std.IScalar.add a b = _
  unfold Aeneas.Std.IScalar.add
  exact tryMk_opt_in_range _ h1 h2

/-- Monadic mod on `I64` with nonzero divisor succeeds. -/
theorem mod_ok (a b : Std.I64) (hb : b.val ≠ 0) :
    a % b = ok (IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
      (BitVec.srem a.bv b.bv)) := by
  show Aeneas.Std.IScalar.rem a b = _
  unfold Aeneas.Std.IScalar.rem
  rw [if_pos]
  simpa using hb

/-- For a 64-bit integer `a`, the bit-vector signed remainder by 2, as an integer,
    equals the truncated modulus `a.val.tmod 2`. -/
theorem srem_two_toInt (a : Std.I64) :
    (BitVec.srem a.bv (2#i64).bv).toInt = a.val.tmod 2 := by
  rw [BitVec.toInt_srem]
  rfl

/-- `a.val = 2*k` for some k iff the truncated remainder of `a.val` by 2 is zero. -/
theorem even_iff_tmod_two (a : Std.I64) :
    (∃ k : Int, a.val = 2 * k) ↔ a.val.tmod 2 = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    exact Int.tmod_eq_zero_of_dvd ⟨k, hk⟩
  · intro h0
    have hd : a.val.tmod 2 = a.val - 2 * a.val.tdiv 2 := Int.tmod_def a.val 2
    have hdvd : (2 : Int) ∣ a.val := by
      refine ⟨a.val.tdiv 2, ?_⟩
      omega
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨k, hk⟩

/-- One iteration of the loop body, for an index `i` in range reading value `a`,
    assuming the increment `ec + 1` and `i + 1` succeed. -/
theorem body_eq (nums : Slice Std.I64) (ec : Std.I64) (i : Std.Usize)
    (w : Std.UScalar Std.UScalarTy.Usize)
    (hi : i < Slice.len nums) (a : Std.I64) (ha : nums[i]? = some a)
    (hadd : ec + 1#i64 = ok ⟨((ec.val + 1 : Int) : BitVec 64)⟩)
    (hinc : i + 1#usize = ok w) :
    has_trailing_zeros_loop.body nums ec i =
      ok (ControlFlow.cont
        ((if (IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
              (BitVec.srem a.bv (2#i64).bv) = 0#i64)
            then (⟨((ec.val + 1 : Int) : BitVec 64)⟩ : Std.I64) else ec,
          w))) := by
  unfold has_trailing_zeros_loop.body
  rw [if_pos hi]
  simp only [Slice.index_usize, ha]
  simp only [bind_ok]
  rw [mod_ok a (2#i64) (by norm_num)]
  simp only [bind_ok]
  rw [hinc]
  simp only [bind_ok]
  by_cases hc : IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
      (BitVec.srem a.bv (2#i64).bv) = 0#i64
  · simp only [if_pos hc]
    rw [hadd]
    simp only [bind_ok]
  · simp only [if_neg hc]
    simp only [bind_ok]

/-- The step function the loop recurses into. -/
def tzStep (nums : Slice Std.I64) :
    ControlFlow (Std.I64 × Std.Usize) Std.I64 → Aeneas.Std.Result Std.I64
  | ControlFlow.cont x => has_trailing_zeros_loop nums x.1 x.2
  | ControlFlow.done x => ok x

/-- One unfolding of the loop as a bind with `tzStep`. -/
theorem loop_step (nums : Slice Std.I64) (ec : Std.I64) (i : Std.Usize) :
    has_trailing_zeros_loop nums ec i =
      (has_trailing_zeros_loop.body nums ec i) >>= tzStep nums := by
  conv_lhs => rw [has_trailing_zeros_loop]
  unfold Aeneas.Std.loop
  congr 1
  funext r
  cases r <;> rfl

/-- Slice indexing (by `Usize`) agrees with the underlying vector's `getElem?`. -/
theorem slice_index_eq_val (nums : Slice Std.I64) (i : Std.Usize) :
    nums[i]? = nums.val[i.val]? := rfl

/-- When the value at index `i` is `some a`, `index_usize` succeeds with `a`. -/
theorem index_usize_eq (nums : Slice Std.I64) (i : Std.Usize) (a : Std.I64)
    (ha : nums.val[i.val]? = some a) :
    Slice.index_usize nums i = ok a := by
  unfold Slice.index_usize
  rw [slice_index_eq_val, ha]

/-- The value read from the slice at a valid index, as used by the loop body. -/
theorem value_at (nums : Slice Std.I64) (i : Nat) (h : i < nums.val.length) :
    nums.val[i]? = some (nums.val[i]!) := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- The per-index indicator condition: the signed remainder by 2 is zero. -/
def condAt (nums : Slice Std.I64) (j : Nat) : Prop :=
  (IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
      (bv := (BitVec.srem (nums.val[j]!).bv) (2#i64).bv)) = 0#i64

instance (nums : Slice Std.I64) (j : Nat) : Decidable (condAt nums j) := by
  unfold condAt; infer_instance

/-- The "two-step" result value: the even-count after processing two elements. -/
def twoStepValue (nums : Slice Std.I64) : Std.I64 :=
  if condAt nums 0 then (if condAt nums 1 then (2#i64) else (1#i64))
  else (if condAt nums 1 then (1#i64) else (0#i64))

/-- Monadic addition on `Usize` succeeds when the sum is below the word bound. -/
theorem usize_add_ok (a b : Std.Usize) (n : Nat)
    (hn : (a.val + b.val : Nat) = n)
    (hlt : n < 2 ^ UScalarTy.Usize.numBits) :
    a + b = ok (UScalar.ofNatCore n hlt) := by
  show Aeneas.Std.UScalar.add a b = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hb : Aeneas.Std.UScalar.check_bounds Std.UScalarTy.Usize (a.val + b.val) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [hn, decide_eq_true_eq]
    exact hlt
  simp only [hb, dif_pos]
  show ok _ = ok _
  congr 1
  simp only [hn]

/-- The body at an out-of-range index just returns `done`. -/
theorem body_done (nums : Slice Std.I64) (ec : Std.I64) (i : Std.Usize)
    (hi : ¬ i < Slice.len nums) :
    has_trailing_zeros_loop.body nums ec i = ok (ControlFlow.done ec) := by
  unfold has_trailing_zeros_loop.body
  rw [if_neg hi]

/-- One is below the Usize word bound. -/
theorem one_lt_two_pow_numBits :
    1 < 2 ^ UScalarTy.Usize.numBits := by
  have h : (1 : Nat) ≤ UScalarTy.Usize.numBits := by
    show (1 : Nat) ≤ System.Platform.numBits
    exact le_trans (by norm_num) System.Platform.le_numBits
  calc (1 : Nat) < 2 ^ 1 := by norm_num
    _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h

/-- Two is below the Usize word bound. -/
theorem two_lt_two_pow_numBits :
    2 < 2 ^ UScalarTy.Usize.numBits := by
  have h : (2 : Nat) ≤ UScalarTy.Usize.numBits := by
    show (2 : Nat) ≤ System.Platform.numBits
    exact le_trans (by norm_num) System.Platform.le_numBits
  calc (2 : Nat) < 2 ^ 2 := by norm_num
    _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h

/-- The `.val` of the `I64` literal `0`. -/
theorem val_zero_i64 : (0#i64).val = 0 := by decide

/-- The `.val` of the `I64` literal `1`. -/
theorem val_one_i64 : (1#i64).val = 1 := by decide

/-- The `.val` of the `I64` literal `2`. -/
theorem val_two_i64 : (2#i64).val = 2 := by decide

/-- Monadic increment of `I64` by one, matching the shape the loop body expects. -/
theorem add_one_ok (a : Std.I64)
    (h1 : -(2 ^ 63) ≤ a.val + 1) (h2 : a.val + 1 < 2 ^ 63) :
    a + 1#i64 = ok ⟨((a.val + 1 : Int) : BitVec 64)⟩ := by
  show Aeneas.Std.IScalar.add a (1#i64) = _
  unfold Aeneas.Std.IScalar.add
  have heq : (a.val + (1#i64).val : Int) = (a.val + 1 : Int) := by
    rw [val_one_i64]
  rw [heq]
  exact tryMk_opt_in_range _ h1 h2

/-- Two-step computation of the loop over a length-2 slice.  Here `a = nums[0]`
    and `b = nums[1]`. -/
theorem loop_two_step (nums : Slice Std.I64) (hlen2 : nums.val.length = 2) :
    has_trailing_zeros_loop nums 0#i64 0#usize = ok (twoStepValue nums) := by
  -- index facts
  have idx0 : Slice.index_usize nums (0#usize) =
      ok (nums.val[0]!) := by
    apply index_usize_eq
    exact value_at nums 0 (by omega)
  have idx1 : Slice.index_usize nums (1#usize) =
      ok (nums.val[1]!) := by
    apply index_usize_eq
    exact value_at nums 1 (by omega)
  -- bounds
  have hlen : Slice.len nums = (2#usize) := by
    unfold Slice.len
    simp only [hlen2]
    rfl
  have hlen0 : (0#usize) < Slice.len nums := by
    rw [hlen]; decide
  have hlen1 : (1#usize) < Slice.len nums := by
    rw [hlen]; decide
  have hlen2' : ¬ (2#usize) < Slice.len nums := by
    rw [hlen]; decide
  -- increment facts
  have hinc0 : (0#usize) + 1#usize =
      ok (UScalar.ofNatCore 1 one_lt_two_pow_numBits) :=
    usize_add_ok _ _ 1 (by decide) one_lt_two_pow_numBits
  have hinc1 : (1#usize) + 1#usize =
      ok (UScalar.ofNatCore 2 two_lt_two_pow_numBits) :=
    usize_add_ok _ _ 2 (by decide) two_lt_two_pow_numBits
  -- indexing predicates in the form the body expects
  have ha0 : nums[(0#usize)]? = some (nums.val[0]!) := by
    rw [slice_index_eq_val]
    exact value_at nums 0 (by omega)
  have ha1 : nums[(1#usize)]? = some (nums.val[1]!) := by
    rw [slice_index_eq_val]
    exact value_at nums 1 (by omega)
  -- step 0
  have hadd0 : (0#i64) + 1#i64 = ok ⟨(((0#i64).val + (1#i64).val : Int) : BitVec 64)⟩ := by
    apply add_ok <;> norm_num
  rw [loop_step, body_eq nums (0#i64) (0#usize)
        (UScalar.ofNatCore 1 one_lt_two_pow_numBits) hlen0
        (nums.val[0]!) ha0 hadd0 hinc0]
  rw [show (ok (ControlFlow.cont _) >>= tzStep nums)
        = tzStep nums (ControlFlow.cont _) from bind_ok _ _]
  show has_trailing_zeros_loop nums _ _ = ok (twoStepValue nums)
  simp only [twoStepValue, condAt]
  -- split on the first indicator
  by_cases h0 : (IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
      (BitVec.srem (nums.val[0]!).bv (2#i64).bv) = 0#i64)
  · -- index 0 even: count becomes ⟨1⟩
    rw [if_pos h0, if_pos h0]
    -- step 1, ec = ⟨1⟩
    rw [loop_step, body_eq nums _ (1#usize)
          (UScalar.ofNatCore 2 two_lt_two_pow_numBits) hlen1
          (nums.val[1]!) ha1 (add_one_ok _ (by decide) (by decide)) hinc1]
    rw [show (ok (ControlFlow.cont _) >>= tzStep nums)
          = tzStep nums (ControlFlow.cont _) from bind_ok _ _]
    rw [tzStep]
    by_cases h1 : (IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
        (BitVec.srem (nums.val[1]!).bv (2#i64).bv) = 0#i64)
    · dsimp only
      rw [if_pos h1, loop_step, body_done nums _ (2#usize) hlen2']
      rw [show (ok (ControlFlow.done _) >>= tzStep nums)
            = tzStep nums (ControlFlow.done _) from bind_ok _ _]
      simp only [tzStep]
      congr 1
      simp only [twoStepValue, condAt, if_pos h0, if_pos h1]
      decide
    · dsimp only
      rw [if_neg h1, loop_step, body_done nums _ (2#usize) hlen2']
      rw [show (ok (ControlFlow.done _) >>= tzStep nums)
            = tzStep nums (ControlFlow.done _) from bind_ok _ _]
      simp only [tzStep]
      congr 1
      simp only [twoStepValue, condAt, if_pos h0, if_neg h1]
      decide
  · -- index 0 odd: count stays 0
    rw [if_neg h0, if_neg h0]
    have hb0 : -(2 ^ 63) ≤ (0#i64).val + 1 := by rw [val_zero_i64]; norm_num
    have hb0' : (0#i64).val + 1 < 2 ^ 63 := by rw [val_zero_i64]; norm_num
    rw [loop_step, body_eq nums _ (1#usize)
          (UScalar.ofNatCore 2 two_lt_two_pow_numBits) hlen1
          (nums.val[1]!) ha1 (add_one_ok _ hb0 hb0') hinc1]
    rw [show (ok (ControlFlow.cont _) >>= tzStep nums)
          = tzStep nums (ControlFlow.cont _) from bind_ok _ _]
    rw [tzStep]
    by_cases h1 : (IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
        (BitVec.srem (nums.val[1]!).bv (2#i64).bv) = 0#i64)
    · dsimp only
      rw [if_pos h1, loop_step, body_done nums _ (2#usize) hlen2']
      rw [show (ok (ControlFlow.done _) >>= tzStep nums)
            = tzStep nums (ControlFlow.done _) from bind_ok _ _]
      simp only [tzStep]
      congr 1
      simp only [twoStepValue, condAt, if_neg h0, if_pos h1]
      decide
    · dsimp only
      rw [if_neg h1, loop_step, body_done nums _ (2#usize) hlen2']
      rw [show (ok (ControlFlow.done _) >>= tzStep nums)
            = tzStep nums (ControlFlow.done _) from bind_ok _ _]
      simp only [tzStep]
      congr 1
      simp only [twoStepValue, condAt, if_neg h0, if_neg h1]

/-- Equality of `I64` scalars is equality of their bit-vectors. -/
theorem i64_eq_iff_bv (x y : Std.I64) : (x = y) ↔ x.bv = y.bv := by
  constructor
  · intro h; rw [h]
  · intro h; exact congrArg IScalar.mk h

/-- The per-index condition is equivalent to the signed remainder by two being
    zero as a bit-vector. -/
theorem condAt_iff_srem_zero (nums : Slice Std.I64) (j : Nat) :
    condAt nums j ↔ BitVec.srem (nums.val[j]!).bv (2#i64).bv = 0 := by
  have h0 : (0#i64).bv = 0 := by decide
  unfold condAt
  rw [i64_eq_iff_bv]
  show BitVec.srem (nums.val[j]!).bv (2#i64).bv = (0#i64).bv ↔ _
  rw [h0]

/-- The per-index condition is equivalent to the truncated remainder of the
    value by two being zero. -/
theorem condAt_iff_tmod_zero (nums : Slice Std.I64) (j : Nat) :
    condAt nums j ↔ (nums.val[j]!).val.tmod 2 = 0 := by
  rw [condAt_iff_srem_zero]
  have heq := srem_two_toInt (nums.val[j]!)
  constructor
  · intro h
    have hz : (BitVec.srem (nums.val[j]!).bv (2#i64).bv).toInt = 0 := by
      rw [h]; rfl
    rw [heq] at hz
    exact hz
  · intro h
    have hto : (BitVec.srem (nums.val[j]!).bv (2#i64).bv).toInt = 0 := by
      rw [heq]; exact h
    exact BitVec.eq_of_toInt_eq hto

/-- The two-step count reaches `2` exactly when both indices are even. -/
theorem twoStepValue_ge_two_iff (nums : Slice Std.I64) :
    twoStepValue nums ≥ 2#i64 ↔ condAt nums 0 ∧ condAt nums 1 := by
  unfold twoStepValue
  by_cases h0 : condAt nums 0 <;> by_cases h1 : condAt nums 1 <;>
    simp only [h0, h1, if_true, if_false] <;> decide

end Aegis.HasTrailingZeros.Spec5

end -- Aegis.HasTrailingZeros.Spec5Helpers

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

  /-- Whenever the function returns a result r, if there exist distinct indices i and j with 0 <= i < j < len(nums) such that nums[i] is even and nums[j] is even, then r = true.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_3 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100) :
      ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
        (∃ i j, i < j ∧ j < nums.val.length ∧ EvenInt (item nums i) ∧
          EvenInt (item nums j)) →
        r = true := by
    sorry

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
    intro r hr
    -- length facts
    have h0lt : 0 < nums.val.length := by omega
    have h1lt : 1 < nums.val.length := by omega
    -- compute the loop over the two-element slice
    have hloop : Aegis.HasTrailingZeros.has_trailing_zeros nums
        = ok (decide (Aegis.HasTrailingZeros.Spec5.twoStepValue nums ≥ (2#i64 : Std.I64))) := by
      unfold Aegis.HasTrailingZeros.has_trailing_zeros
      rw [Aegis.HasTrailingZeros.Spec5.loop_two_step nums hlen2, Aeneas.Std.bind_ok]
    -- extract the value of r
    have hrval : r = decide (Aegis.HasTrailingZeros.Spec5.twoStepValue nums ≥ 2#i64) := by
      rw [hloop] at hr
      exact (ok.injEq .. ▸ hr).symm
    -- item values agree with the slice entries
    have hitem0 : item nums 0 = (nums.val[0]!).val := by
      unfold item
      rw [Aegis.HasTrailingZeros.Spec5.value_at nums 0 h0lt]
    have hitem1 : item nums 1 = (nums.val[1]!).val := by
      unfold item
      rw [Aegis.HasTrailingZeros.Spec5.value_at nums 1 h1lt]
    -- evenness iff condition
    have heven0 : (∃ k : Int, item nums 0 = 2 * k) ↔ Aegis.HasTrailingZeros.Spec5.condAt nums 0 := by
      rw [hitem0, Aegis.HasTrailingZeros.Spec5.condAt_iff_tmod_zero,
        Aegis.HasTrailingZeros.Spec5.even_iff_tmod_two]
    have heven1 : (∃ k : Int, item nums 1 = 2 * k) ↔ Aegis.HasTrailingZeros.Spec5.condAt nums 1 := by
      rw [hitem1, Aegis.HasTrailingZeros.Spec5.condAt_iff_tmod_zero,
        Aegis.HasTrailingZeros.Spec5.even_iff_tmod_two]
    rw [hrval, decide_eq_true_eq]
    unfold EvenInt
    rw [Aegis.HasTrailingZeros.Spec5.twoStepValue_ge_two_iff, heven0, heven1]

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
