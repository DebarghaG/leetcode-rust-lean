import Aegis.HasTrailingZeros.Code.Funs

/-
Proof of `spec_6` (check-if-bitwise-or-has-trailing-zeros).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.HasTrailingZeros.TrailingZerosHelper

/-!
# Helper lemmas for `has_trailing_zeros`

Reusable facts about the trailing-zeros loop used to prove `spec_6`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.HasTrailingZeros.Helpers

/-- In-bounds element access via `index_usize` returns the element. -/
theorem iu_eq (nums : Slice Std.I64) (i : Std.Usize) (hi : i < nums.len) :
    nums.index_usize i = ok (nums.val[i]!) := by
  have hib : i.val < nums.val.length := hi
  unfold Aeneas.Std.Slice.index_usize
  rw [show nums[i]? = nums.val[i.val]? from rfl,
      List.getElem?_eq_getElem hib]
  have key : nums.val[i.val] = nums.val[i]! := by
    have h2 : nums.val[i.val]? = some (nums.val[i.val]) := List.getElem?_eq_getElem hib
    show nums.val[i.val] = (nums.val[i]?).getD default
    rw [show nums.val[i]? = nums.val[i.val]? from rfl, h2]
    rfl
  rw [key]

/-- A `Usize`-indexed element of a list equals the `Nat`-indexed one. -/
theorem list_getElem!_usize (n : List Std.I64) (i : Std.Usize) :
    n[i]! = n[i.val]! := by
  have h1 : n[i]! = (n[i]?).getD default := rfl
  rw [h1]
  show (n[i.val]?).getD default = n[i.val]!
  rw [List.getElem!_eq_getElem?_getD]

/-- Adding one to a `Usize` index does not wrap when the result is below the
word size. -/
theorem usize_add_one (i : Std.Usize) (hwrap : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result (Std.Usize)) = ok (⟨i.val + 1, hwrap⟩ : Std.Usize) := by
  have h1 : (1#usize : Std.Usize).val = 1 := by decide
  show Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize (i.val + (1#usize).val) = _
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize (i.val + (1#usize).val) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [h1]
    simp only [decide_eq_true_iff]
    exact hwrap
  rw [dif_pos hb]
  show ok (UScalar.ofNatCore (i.val + (1#usize).val) _) = _
  unfold Aeneas.Std.UScalar.ofNatCore
  have : i.val + (1#usize).val = i.val + 1 := by rw [h1]
  congr 1

/-- Body reduction in the odd case: when the current element is odd, the
counter is unchanged and the index advances by one. -/
theorem body_odd (nums : Slice Std.I64) (even_count : Std.I64) (i : Std.Usize)
    (hi : i < nums.len)
    (hodd : ((nums.val[i]! : Std.I64).bv.srem (2#i64).bv#iscalar : Std.I64) ≠ (0#i64))
    (hwrap : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    Aegis.HasTrailingZeros.has_trailing_zeros_loop.body nums even_count i
      = ok (cont (even_count, (⟨i.val + 1, hwrap⟩ : Std.Usize))) := by
  rw [Aegis.HasTrailingZeros.has_trailing_zeros_loop.body.eq_def, if_pos hi]
  rw [iu_eq nums i hi]
  simp only [bind_ok]
  simp only [HMod.hMod, Aeneas.Std.instHModIScalarResult, Aeneas.Std.IScalar.rem]
  have h2 : ((2#i64 : Std.I64).val != 0) = true := by decide
  rw [if_pos h2]
  simp only [bind_ok]
  rw [if_neg]
  · -- index advance
    have hadd : (i + 1#usize : Result (Std.Usize)) = ok (⟨i.val + 1, hwrap⟩ : Std.Usize) :=
      usize_add_one i hwrap
    simp only [bind_ok, hadd]
  · -- condition is false because element is odd
    intro heq
    exact hodd heq

/-- The loop, started at index `0`, returns the initial counter unchanged when
every entry is odd. -/
theorem loop_odd (nums : Slice Std.I64)
    (hsmall : (Slice.len nums : Nat) < 2 ^ UScalarTy.Usize.numBits) :
    ∀ (even_count : Std.I64) (i : Std.Usize) (fuel : Nat),
      (i : Nat) + fuel ≥ (Slice.len nums : Nat) →
      (∀ k, (i : Nat) ≤ k → k < (Slice.len nums : Nat) →
        Odd ((nums.val[k]! : Std.I64).bv.toInt)) →
      Aegis.HasTrailingZeros.has_trailing_zeros_loop nums even_count i = ok even_count := by
  intro even_count i fuel hfuel hodd
  induction fuel generalizing i with
  | zero =>
    -- i ≥ len, so loop terminates immediately
    have hge : (i : Nat) ≥ (Slice.len nums : Nat) := by omega
    have hlen_eq : (Slice.len nums : Nat) = nums.val.length := Slice.len_val nums
    have hcond : ¬ (i < nums.len) := by
      intro hlt
      have hlt2 := (UScalar.lt_equiv i nums.len).mp hlt
      have heq : (Slice.len nums : Nat) = nums.len.val := rfl
      omega
    have hb : Aegis.HasTrailingZeros.has_trailing_zeros_loop.body nums even_count i
        = ok (done even_count) := by
      rw [Aegis.HasTrailingZeros.has_trailing_zeros_loop.body.eq_def, if_neg hcond]
    rw [Aegis.HasTrailingZeros.has_trailing_zeros_loop.eq_def, Aeneas.Std.loop]
    simp only [hb, bind_ok]
  | succ n ih =>
    by_cases hcond : i < nums.len
    · -- in bounds: element is odd, count unchanged, advance index
      have hib : i.val < (Slice.len nums : Nat) := by
        have := (UScalar.lt_equiv i nums.len).mp hcond
        simpa only [Slice.len] using this
      -- odd hypothesis at index i (Usize index)
      have hodd_i : Odd ((nums.val[i]! : Std.I64).bv.toInt) := by
        rw [list_getElem!_usize nums i]
        exact hodd i.val (le_refl _) hib
      -- parity: srem ≠ 0
      have hodd_s : ((nums.val[i]! : Std.I64).bv.srem (2#i64).bv#iscalar : Std.I64) ≠ (0#i64) := by
        intro heq
        have h := congrArg (fun x : Std.I64 => x.val) heq
        simp only [IScalar.val] at h
        have heq2 : (2#i64 : Std.I64).bv = (2 : BitVec 64) := by decide
        rw [heq2] at h
        have key := BitVec.toInt_srem (nums.val[i]! : Std.I64).bv (2 : BitVec 64)
        have h2 : BitVec.toInt (2 : BitVec 64) = 2 := by decide
        have h0 : BitVec.toInt (0#i64 : Std.I64).bv = 0 := by decide
        rw [h2, Int.tmod_def] at key
        obtain ⟨m, hm⟩ := hodd_i
        rw [key] at h
        rw [h0] at h
        omega
      have hwrap : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        omega
      have hbody := body_odd nums even_count i hcond hodd_s hwrap
      rw [Aegis.HasTrailingZeros.has_trailing_zeros_loop.eq_def, Aeneas.Std.loop]
      simp only [hbody, bind_ok]
      apply ih
      · have hval : (⟨i.val + 1, hwrap⟩ : Std.Usize).val = i.val + 1 := rfl
        show (⟨i.val + 1, hwrap⟩ : Std.Usize).val + n ≥ (Slice.len nums : Nat)
        rw [hval]
        omega
      · intro k hk1 hk2
        have hval : (⟨i.val + 1, hwrap⟩ : Std.Usize).val = i.val + 1 := rfl
        rw [hval] at hk1
        exact hodd k (by omega) hk2
    · -- out of bounds: same as base case
      have hb : Aegis.HasTrailingZeros.has_trailing_zeros_loop.body nums even_count i
          = ok (done even_count) := by
        rw [Aegis.HasTrailingZeros.has_trailing_zeros_loop.body.eq_def, if_neg hcond]
      rw [Aegis.HasTrailingZeros.has_trailing_zeros_loop.eq_def, Aeneas.Std.loop]
      simp only [hb, bind_ok]

end Aegis.HasTrailingZeros.Helpers

end -- Aegis.HasTrailingZeros.TrailingZerosHelper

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
    intro r hr
    -- word size bound: len(nums) ≤ 100 < 2^32 ≤ numBits
    have hsmall : (Slice.len nums : Nat) < 2 ^ UScalarTy.Usize.numBits := by
      have h32 : 32 ≤ UScalarTy.Usize.numBits := System.Platform.le_numBits
      have hlen : (Slice.len nums : Nat) ≤ 100 := by rw [Slice.len_val]; exact hlen'
      calc (Slice.len nums : Nat) ≤ 100 := hlen
        _ < 2 ^ 32 := by norm_num
        _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32
    -- odd hypothesis in the form expected by `loop_odd`
    have hodd' : ∀ k, (0 : Nat) ≤ k → k < (Slice.len nums : Nat) →
        Odd ((nums.val[k]! : Std.I64).bv.toInt) := by
      intro k _ hk
      have hklen : k < nums.val.length := by rw [Slice.len_val] at hk; exact hk
      have hitem : item nums k = (nums.val[k]! : Std.I64).bv.toInt := by
        unfold item
        rw [List.getElem!_eq_getElem?_getD]
        show (match nums.val[k]? with | some x => x.val | none => 0)
            = (nums.val[k]?.getD default).bv.toInt
        rw [List.getElem?_eq_getElem hklen]
        rfl
      obtain ⟨m, hm⟩ := hodd k hklen
      refine ⟨m, ?_⟩
      rw [hitem] at hm
      exact hm
    -- the loop returns the initial counter `0`
    have hloop : Aegis.HasTrailingZeros.has_trailing_zeros_loop nums 0#i64 0#usize
        = ok 0#i64 := by
      refine Aegis.HasTrailingZeros.Helpers.loop_odd nums hsmall 0#i64 0#usize
        (Slice.len nums : Nat) ?_ hodd'
      simp
    -- unfold the top-level function
    rw [Aegis.HasTrailingZeros.has_trailing_zeros.eq_def] at hr
    simp only [hloop, bind_ok] at hr
    -- now hr : ok (decide (0#i64 ≥ 2#i64)) = ok r
    have hbool : (decide (0#i64 ≥ 2#i64 : Bool)) = r := by
      simpa using hr
    have hfalse : (decide (0#i64 ≥ 2#i64 : Bool) : Bool) = false := by decide
    rw [hfalse] at hbool
    exact hbool.symm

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
