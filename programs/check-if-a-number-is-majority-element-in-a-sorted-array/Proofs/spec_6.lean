import Aegis.IsMajorityElement.Code.Funs
import Mathlib.Data.List.Intervals

/-
Proof of `spec_6` (check-if-a-number-is-majority-element-in-a-sorted-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsMajorityElement.is_majority_element`

LeetCode problem `check-if-a-number-is-majority-element-in-a-sorted-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  open Aegis.IsMajorityElement

  namespace AegisSpec.IsMajorityElement

  def elems (nums : Slice Std.I64) : List ℤ := nums.val.map (fun x => x.val)

  def SortedUp (nums : Slice Std.I64) : Prop :=
    ∀ (i j : ℕ) (a b : ℤ), i ≤ j → (elems nums)[i]? = some a → (elems nums)[j]? = some b → a ≤ b

  def ElemsInRange (nums : Slice Std.I64) : Prop :=
    ∀ (i : ℕ) (a : ℤ), (elems nums)[i]? = some a → 1 ≤ a ∧ a ≤ 10 ^ 9

  def Occurs (nums : Slice Std.I64) (t : ℤ) : Prop :=
    ∃ i : ℕ, (elems nums)[i]? = some t

  def occCount (nums : Slice Std.I64) (t : ℤ) : ℕ :=
    (elems nums).countP (fun v => decide (v = t))

  def countBelow (nums : Slice Std.I64) (t : ℤ) : ℕ :=
    (elems nums).countP (fun v => decide (v < t))

  def countAbove (nums : Slice Std.I64) (t : ℤ) : ℕ :=
    (elems nums).countP (fun v => decide (t < v))

  def firstOcc? (nums : Slice Std.I64) (t : ℤ) : Option ℕ :=
    (List.range (elems nums).length).find? (fun i => decide ((elems nums)[i]? = some t))

  def lastOcc? (nums : Slice Std.I64) (t : ℤ) : Option ℕ :=
    (List.range (elems nums).length).reverse.find?
      (fun i => decide ((elems nums)[i]? = some t))

  /-- The function returns a result r (it does not fail) and r = true if and only if 2 * cnt > len(nums), where cnt is the number of indices i with 0 <= i < len(nums) such that nums[i] = target.
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order (for all i, j with 0 <= i <= j < len(nums), nums[i] <= nums[j]); for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_1 (nums : Slice Std.I64) (target : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9) :
      ∃ r : Bool,
        Aegis.IsMajorityElement.is_majority_element nums target = ok r ∧
          (r = true ↔ 2 * occCount nums target.val > (elems nums).length) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice Std.I64) (target : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9), ∃ r : Bool,
          Aegis.IsMajorityElement.is_majority_element nums target = ok r ∧
            (r = true ↔ 2 * occCount nums target.val > (elems nums).length)) := by
    sorry

  /-- Whenever the function returns a result r, if r = true, then nums[len(nums)/2] = target, where len(nums)/2 denotes integer division (floor).
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_2 (nums : Slice Std.I64) (target : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9) :
      ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
        (elems nums)[(elems nums).length / 2]? = some target.val := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice Std.I64) (target : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9), ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
          (elems nums)[(elems nums).length / 2]? = some target.val) := by
    sorry

  /-- Whenever the function returns a result r, if r = true, then there exists an index i with 0 <= i < len(nums) such that nums[i] = target.
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_3 (nums : Slice Std.I64) (target : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9) :
      ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
        Occurs nums target.val := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice Std.I64) (target : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9), ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
          Occurs nums target.val) := by
    sorry

  /-- For any two inputs (nums1, target) and (nums2, target) satisfying the preconditions, if len(nums1) = len(nums2) and the number of occurrences of target in nums1 equals the number of occurrences of target in nums2, then whenever the function returns results r1 for the first input and r2 for the second, r1 = r2.
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_4 (nums1 nums2 : Slice Std.I64) (target : Std.I64)
      (hlen1_pos : 1 ≤ (elems nums1).length) (hlen1_le : (elems nums1).length ≤ 1000)
      (hsorted1 : SortedUp nums1) (hrange1 : ElemsInRange nums1)
      (hlen2_pos : 1 ≤ (elems nums2).length) (hlen2_le : (elems nums2).length ≤ 1000)
      (hsorted2 : SortedUp nums2) (hrange2 : ElemsInRange nums2)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9)
      (hlen_eq : (elems nums1).length = (elems nums2).length)
      (hcount_eq : occCount nums1 target.val = occCount nums2 target.val) :
      ∀ r1 r2 : Bool,
        Aegis.IsMajorityElement.is_majority_element nums1 target = ok r1 →
          Aegis.IsMajorityElement.is_majority_element nums2 target = ok r2 → r1 = r2 := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums1 nums2 : Slice Std.I64) (target : Std.I64)
        (hlen1_pos : 1 ≤ (elems nums1).length) (hlen1_le : (elems nums1).length ≤ 1000)
        (hsorted1 : SortedUp nums1) (hrange1 : ElemsInRange nums1)
        (hlen2_pos : 1 ≤ (elems nums2).length) (hlen2_le : (elems nums2).length ≤ 1000)
        (hsorted2 : SortedUp nums2) (hrange2 : ElemsInRange nums2)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9)
        (hlen_eq : (elems nums1).length = (elems nums2).length)
        (hcount_eq : occCount nums1 target.val = occCount nums2 target.val), ∀ r1 r2 : Bool,
          Aegis.IsMajorityElement.is_majority_element nums1 target = ok r1 →
            Aegis.IsMajorityElement.is_majority_element nums2 target = ok r2 → r1 = r2) := by
    sorry

  /-- For any two inputs (nums1, target) and (nums2, target) satisfying the preconditions with len(nums1) = len(nums2), if the number of occurrences of target in nums1 is less than or equal to the number of occurrences of target in nums2, then whenever the function returns r1 for the first and r2 for the second, r1 = true implies r2 = true.
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_5 (nums1 nums2 : Slice Std.I64) (target : Std.I64)
      (hlen1_pos : 1 ≤ (elems nums1).length) (hlen1_le : (elems nums1).length ≤ 1000)
      (hsorted1 : SortedUp nums1) (hrange1 : ElemsInRange nums1)
      (hlen2_pos : 1 ≤ (elems nums2).length) (hlen2_le : (elems nums2).length ≤ 1000)
      (hsorted2 : SortedUp nums2) (hrange2 : ElemsInRange nums2)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9)
      (hlen_eq : (elems nums1).length = (elems nums2).length)
      (hcount_le : occCount nums1 target.val ≤ occCount nums2 target.val) :
      ∀ r1 r2 : Bool,
        Aegis.IsMajorityElement.is_majority_element nums1 target = ok r1 →
          Aegis.IsMajorityElement.is_majority_element nums2 target = ok r2 → r1 = true →
            r2 = true := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (nums1 nums2 : Slice Std.I64) (target : Std.I64)
        (hlen1_pos : 1 ≤ (elems nums1).length) (hlen1_le : (elems nums1).length ≤ 1000)
        (hsorted1 : SortedUp nums1) (hrange1 : ElemsInRange nums1)
        (hlen2_pos : 1 ≤ (elems nums2).length) (hlen2_le : (elems nums2).length ≤ 1000)
        (hsorted2 : SortedUp nums2) (hrange2 : ElemsInRange nums2)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9)
        (hlen_eq : (elems nums1).length = (elems nums2).length)
        (hcount_le : occCount nums1 target.val ≤ occCount nums2 target.val), ∀ r1 r2 : Bool,
          Aegis.IsMajorityElement.is_majority_element nums1 target = ok r1 →
            Aegis.IsMajorityElement.is_majority_element nums2 target = ok r2 → r1 = true →
              r2 = true) := by
    sorry

  theorem elems_length (nums : Slice Std.I64) : (elems nums).length = Slice.length nums := by
    simp [elems]

  namespace Aegis.IsMajorityElement

 /-- Accessing an in-bounds index of a slice via `index_usize` yields the element. -/
  theorem index_usize_eq_ok (nums : Slice Std.I64) (i : Std.Usize)
      (h : (i:ℕ) < Slice.length nums) :
      Slice.index_usize nums i = Result.ok (nums.val[(i:ℕ)]) := by
    unfold Aeneas.Std.Slice.index_usize
    rw [Slice.getElem?_Usize_eq]
    rw [List.getElem?_eq_getElem (by exact h)]

 /-- Number of occurrences of `t` in the window of length `k` starting at index `i`. -/
  def suffixCount (nums : Slice Std.I64) (t : ℤ) (i k : ℕ) : ℕ :=
    ((elems nums).drop i).take k |>.countP (fun v => decide (v = t))

 /-- One-step recurrence for the window count. -/
  theorem suffixCount_succ (nums : Slice Std.I64) (t : ℤ) {i k : ℕ}
      (h : i < (elems nums).length) :
      suffixCount nums t i (k + 1) =
        (if (elems nums)[i] = t then 1 else 0) + suffixCount nums t (i + 1) k := by
    unfold suffixCount
    rw [List.drop_eq_getElem_cons h, List.take_succ_cons]
    simp [List.countP_cons, Nat.add_comm]

 /-- `(elems nums)[i]` is the value of the `i`-th slice element. -/
  theorem index_usize_eq_elems (nums : Slice Std.I64) (i : Std.Usize)
      (h : (i:ℕ) < (elems nums).length) :
      Slice.index_usize nums i = Result.ok (nums.val[(i:ℕ)]'(by
        have hl : (elems nums).length = (↑nums : List Std.I64).length := by simp [elems]
        rw [hl] at h; exact h)) := by
    exact index_usize_eq_ok nums i (by
      have hl : (elems nums).length = (↑nums : List Std.I64).length := by simp [elems]
      rw [hl] at h; exact h)

 /-- Adding `1#usize` to a `Usize` in the monad, when the value stays in range,
  yields `ok` with successor value. -/
  theorem add_one_ok (c : Std.UScalar Std.UScalarTy.Usize)
      (h : (c : ℕ) + 1 < 2 ^ Std.UScalarTy.Usize.numBits) :
      (c + 1#usize : Result (Std.UScalar Std.UScalarTy.Usize)) =
        Result.ok ⟨(c : ℕ) + 1, by simpa using h⟩ := by
    simp only [HAdd.hAdd, UScalar.add]
    unfold UScalar.tryMk UScalar.tryMkOpt
    have h1 : ((1#usize : Std.UScalar Std.UScalarTy.Usize) : ℕ) = 1 :=
      UScalar.ofNatCore_val_eq
        (UScalar.bound_suffices Std.UScalarTy.Usize 1 (of_decide_eq_true (id (Eq.refl true))))
    have hb : UScalar.check_bounds Std.UScalarTy.Usize ((c : ℕ) + 1) = true := by
      unfold UScalar.check_bounds
      rw [decide_eq_true_eq]; exact h
    have heq : (Add.add (↑c) ((1#usize : Std.UScalar Std.UScalarTy.Usize) : ℕ)) = (c : ℕ) + 1 := by
      rw [h1]
    rw [heq, dite_eq_left hb]
    rfl

 /-- The loop computes the total count of `target` occurrences. -/
  theorem is_majority_element_loop_count (nums : Slice Std.I64) (target : Std.I64)
      (n : Std.Usize) (hle : (n : ℕ) ≤ (elems nums).length) :
      ∀ (k : ℕ) (c i : Std.Usize), (i:ℕ) + k = (n : ℕ) → (c : ℕ) ≤ (i : ℕ) →
        ∃ v : Std.Usize, is_majority_element_loop nums target n c i = Result.ok v ∧
          (v : ℕ) = (c : ℕ) + suffixCount nums target.val i k := by
    intro k
    induction k with
    | zero =>
      intro c i hi hccount
      have hinot : ¬ (i < n) := by
        intro hlt
        have : (i:ℕ) < (n:ℕ) := (UScalar.lt_equiv i n).mp hlt
        omega
      rw [is_majority_element_loop.eq_1, Aeneas.Std.loop.eq_1]
      dsimp only
      have hb : is_majority_element_loop.body nums target n c i =
          Result.ok (ControlFlow.done c) := by
        rw [is_majority_element_loop.body]
        simp only [hinot, ite_false]
      rw [hb]
      refine ⟨c, ?_, by simp [suffixCount]⟩
      simp
    | succ k ih =>
      intro c i hi hccount
      have hi_lt : (i:ℕ) < (n:ℕ) := by omega
      have hi_lt_u : i < n := (Bvify.Usize.lt_bv i n).mpr hi_lt
      have hi_lt_elems : (i:ℕ) < (elems nums).length :=
        lt_of_lt_of_le hi_lt hle
      rw [is_majority_element_loop.eq_1, Aeneas.Std.loop.eq_1]
      dsimp only
      rw [is_majority_element_loop.body]
      simp only [hi_lt_u, ite_true]
      have hidx : (Slice.index_usize nums i : Result Std.I64) =
          Result.ok (nums.val[(i:ℕ)]'(by
            have hl : (elems nums).length = (↑nums : List Std.I64).length := by simp [elems]
            rw [hl] at hi_lt_elems; exact hi_lt_elems)) :=
        index_usize_eq_elems nums i hi_lt_elems
      rw [hidx]
      have hn_lt : (n : ℕ) < 2 ^ Std.UScalarTy.Usize.numBits := Std.UScalar.hmax n
      have hc_bound : (c : ℕ) + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
        omega
      have hi_bound : (i : ℕ) + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
        omega
      set c' : Std.UScalar Std.UScalarTy.Usize := ⟨(c : ℕ) + 1, hc_bound⟩ with hc'def
      set i' : Std.UScalar Std.UScalarTy.Usize := ⟨(i : ℕ) + 1, hi_bound⟩ with hi'def
      have hc'val : (c' : ℕ) = (c : ℕ) + 1 := rfl
      have hi'val : (i' : ℕ) = (i : ℕ) + 1 := rfl
      by_cases hcase : ((↑nums : List Std.I64)[(i:ℕ)]'(by
            have hl : (elems nums).length = (↑nums : List Std.I64).length := by simp [elems]
            rw [hl] at hi_lt_elems; exact hi_lt_elems) = target)
      · simp only [hcase, ite_true, bind_ok]
        rw [add_one_ok c hc_bound, add_one_ok i hi_bound]
        simp only [bind_ok]
        have hstep : (i' : ℕ) + k = (n : ℕ) := by rw [hi'val]; omega
        have hc'c : (c' : ℕ) ≤ (i' : ℕ) := by rw [hc'val, hi'val]; omega
        obtain ⟨v, hv1, hv2⟩ := ih c' i' hstep hc'c
        refine ⟨v, hv1, ?_⟩
        have hsc : suffixCount nums target.val (i : ℕ) (k + 1) =
            (if (elems nums)[(i:ℕ)] = target.val then 1 else 0) +
              suffixCount nums target.val ((i:ℕ) + 1) k :=
          suffixCount_succ nums target.val hi_lt_elems
        have helem : (elems nums)[(i:ℕ)] = target.val := by
          have hl : (elems nums)[(i:ℕ)] = ((↑nums : List Std.I64)[(i:ℕ)]'(by
              have hl2 : (elems nums).length = (↑nums : List Std.I64).length := by simp [elems]
              rw [hl2] at hi_lt_elems; exact hi_lt_elems)).val := by
            simp [elems]
          rw [hl, hcase]
        rw [hsc, helem, if_pos rfl, hv2, hc'val, hi'val]
        omega
      · simp only [hcase, ite_false, bind_ok]
        rw [add_one_ok i hi_bound]
        simp only [bind_ok]
        have hstep : (i' : ℕ) + k = (n : ℕ) := by rw [hi'val]; omega
        have hc'c : (c : ℕ) ≤ (i' : ℕ) := by rw [hi'val]; omega
        obtain ⟨v, hv1, hv2⟩ := ih c i' hstep hc'c
        rw [hi'val] at hv2
        refine ⟨v, hv1, ?_⟩
        have hsc : suffixCount nums target.val (i : ℕ) (k + 1) =
            (if (elems nums)[(i:ℕ)] = target.val then 1 else 0) +
              suffixCount nums target.val ((i:ℕ) + 1) k :=
          suffixCount_succ nums target.val hi_lt_elems
        have helem : ¬ ((elems nums)[(i:ℕ)] = target.val) := by
          intro hEq
          apply hcase
          have hl : (elems nums)[(i:ℕ)] = ((↑nums : List Std.I64)[(i:ℕ)]'(by
              have hl2 : (elems nums).length = (↑nums : List Std.I64).length := by simp [elems]
              rw [hl2] at hi_lt_elems; exact hi_lt_elems)).val := by
            simp [elems]
          rw [hl] at hEq
          exact IScalar.val_eq_imp _ _ hEq
        rw [hsc]
        rw [if_neg helem]
        omega

 /-- The full loop count starting at index 0 with count 0 equals the total
  occurrence count of the target. -/
  theorem is_majority_element_loop_count_zero (nums : Slice Std.I64) (target : Std.I64)
      (n : Std.Usize) (hle : (n : ℕ) = (elems nums).length) :
      ∃ w : Std.UScalar Std.UScalarTy.Usize,
        is_majority_element_loop nums target n 0#usize 0#usize = Result.ok w ∧
          (w : ℕ) = occCount nums target.val := by
    obtain ⟨v, hv1, hv2⟩ := is_majority_element_loop_count nums target n (le_of_eq hle)
      (n : ℕ) 0#usize 0#usize (by simp) (by simp)
    refine ⟨v, hv1, ?_⟩
    have hsc : suffixCount nums target.val 0 (n : ℕ) = occCount nums target.val := by
      unfold suffixCount occCount
      rw [List.drop_zero, hle, List.take_length]
    have hval : (v : ℕ) = (0 : ℕ) + suffixCount nums target.val 0 (n : ℕ) := hv2
    rw [hsc] at hval
    simpa using hval

 /-- Dividing a `Usize` by `2#usize` in the monad yields `ok` with half the value. -/
  theorem div_two_ok (n : Std.UScalar Std.UScalarTy.Usize) :
      (n / 2#usize : Result (Std.UScalar Std.UScalarTy.Usize)) =
        Result.ok ⟨(n : ℕ) / 2, by
          have h1 := Std.UScalar.hmax n
          have h2 := Nat.div_le_self (n : ℕ) 2
          omega⟩ := by
    have hcond : ((2#usize : Std.UScalar Std.UScalarTy.Usize).bv != 0) = true := by
      decide
    rw [show (n / 2#usize : Result (Std.UScalar Std.UScalarTy.Usize)) =
        UScalar.div n (2#usize) from rfl, UScalar.div, if_pos hcond]
    congr 1

 /-- The result computed by the function. -/
  theorem is_majority_element_eq (nums : Slice Std.I64) (target : Std.I64) :
    is_majority_element nums target =
      Result.ok (decide (occCount nums target.val > (elems nums).length / 2)) := by
    unfold is_majority_element
    obtain ⟨w, hw1, hw2⟩ := is_majority_element_loop_count_zero nums target
      (Slice.len nums) (by simp [elems_length])
    simp only [bind_ok]
    rw [hw1, div_two_ok]
    simp only [bind_ok]
    congr 1
    have hwval : (w : ℕ) = occCount nums target.val := hw2
    have hlen : (Slice.len nums : ℕ) = (elems nums).length := by simp [elems_length]
    set q : Std.UScalar Std.UScalarTy.Usize :=
      ⟨(Slice.len nums : ℕ) / 2, by
        have h1 := Std.UScalar.hmax (Slice.len nums)
        have h2 := Nat.div_le_self (Slice.len nums : ℕ) 2
        omega⟩ with hqdef
    have hqval : (q : ℕ) = (elems nums).length / 2 := by
      show (Slice.len nums : ℕ) / 2 = (elems nums).length / 2
      rw [hlen]
    have key : (w > q : Bool) = decide ((w : ℕ) > ((elems nums).length / 2)) := by
      rw [← hqval]
      simp only [gt_iff_lt, ← UScalar.lt_equiv]
    rw [key, hwval]

  /-- If the target does not occur in `nums`, its occurrence count is zero. -/
  theorem occCount_eq_zero_of_not_occurs (nums : Slice Std.I64) (t : ℤ)
      (h : ¬ Occurs nums t) : occCount nums t = 0 := by
    unfold occCount
    rw [List.countP_eq_zero]
    intro a ha heq
    apply h
    obtain ⟨i, hlt, hi⟩ := List.getElem_of_mem (l := elems nums) ha
    refine ⟨i, ?_⟩
    rw [List.getElem?_eq_getElem hlt, hi]
    have : a = t := decide_eq_true_eq.mp heq
    rw [this]

  /-- Bridge for lists: counting occurrences via indices. -/
  theorem countP_eq_range_countP_cons (t : ℤ) (L : List ℤ) :
    L.countP (fun v => decide (v = t)) =
      (List.range L.length).countP (fun i => decide (L[i]? = some t)) := by
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.countP_cons]
      have hlen : (x :: xs).length = xs.length + 1 := by simp
      rw [hlen, List.range_succ_eq_map, List.countP_cons]
      have hhead : decide ((x :: xs)[0]? = some t) = decide (x = t) := by
        have h0 : (x :: xs)[0]? = some x := by
          rw [List.getElem?_eq_getElem (by simp), List.getElem_cons_zero]
        rw [h0]; congr 1; simp
      rw [hhead]
      have hmap : (List.map Nat.succ (List.range xs.length)).countP
          (fun i => decide ((x :: xs)[i]? = some t)) =
          (List.range xs.length).countP (fun i => decide (xs[i]? = some t)) := by
        rw [List.countP_map]
        apply List.countP_congr
        intro i hi
        rw [List.mem_range] at hi
        simp only [Function.comp_apply]
        congr 1
        have hbsucc : i + 1 < (x :: xs).length := by simp only [hlen]; omega
        have heq : (x :: xs)[i + 1]? = xs[i]? := by
          rw [List.getElem?_eq_getElem hbsucc, List.getElem?_eq_getElem (by omega)]
          exact congrArg _ (List.getElem_cons_succ x xs i hbsucc)
        rw [heq]
      rw [hmap, ih]

  /-- Bridge: the occurrence count equals the count over indices. -/
  theorem occCount_eq_range_countP (nums : Slice Std.I64) (t : ℤ) :
    occCount nums t =
      (List.range (elems nums).length).countP
        (fun i => decide ((elems nums)[i]? = some t)) := by
    unfold occCount
    exact countP_eq_range_countP_cons t (elems nums)

  /-- First occurrence properties. -/
  theorem firstOcc_eq_some (nums : Slice Std.I64) (t : ℤ) (lo : ℕ)
      (h : firstOcc? nums t = some lo) :
      lo < (elems nums).length ∧ (elems nums)[lo]? = some t ∧
        ∀ j, j < lo → (elems nums)[j]? ≠ some t := by
    unfold firstOcc? at h
    rw [List.find?_range_eq_some] at h
    obtain ⟨hp, hmem, hmin⟩ := h
    rw [List.mem_range] at hmem
    refine ⟨hmem, decide_eq_true_eq.mp hp, ?_⟩
    intro j hj
    have := hmin j hj
    simpa using this

  /-- Last occurrence properties. -/
  theorem lastOcc_eq_some (nums : Slice Std.I64) (t : ℤ) (hi : ℕ)
      (h : lastOcc? nums t = some hi) :
      hi < (elems nums).length ∧ (elems nums)[hi]? = some t ∧
        ∀ j, hi < j → j < (elems nums).length → (elems nums)[j]? ≠ some t := by
    unfold lastOcc? at h
    rw [List.find?_eq_some_iff_getElem] at h
    obtain ⟨hp, k, hk, hxs, hmin⟩ := h
    set L := elems nums with hL
    set n := (elems nums).length with hn
    have hxslength : (List.range n).reverse.length = n := by simp
    rw [hxslength] at hk
    have hk_lt_n : k < n := hk
    have hval : (List.range n).reverse[k] = n - 1 - k := by
      rw [List.getElem_reverse (by simpa using hk)]
      simp [List.getElem_range]
    have hki : n - 1 - k = hi := by rw [← hval]; exact hxs
    have hhi_lt : hi < n := by omega
    refine ⟨hhi_lt, ?_, ?_⟩
    · exact decide_eq_true_eq.mp hp
    · intro j hjh hjlt
      have hm_lt_k : n - 1 - j < k := by omega
      have hval2 : (List.range n).reverse[n - 1 - j] = j := by
        rw [List.getElem_reverse (by simp; omega)]
        simp only [List.getElem_range, List.length_range]
        omega
      have := hmin (n - 1 - j) hm_lt_k
      rw [hval2] at this
      simpa using this

  /-- Squeeze for sorted lists: values between two occurrences of `t` are also `t`. -/
  theorem sorted_getElem_eq (nums : Slice Std.I64) (t : ℤ) (lo hi j : ℕ)
      (hsorted : SortedUp nums)
      (hlj : lo ≤ j) (hjh : j ≤ hi) (hjlt : j < (elems nums).length)
      (hlo : (elems nums)[lo]? = some t) (hhi : (elems nums)[hi]? = some t) :
      (elems nums)[j]? = some t := by
    set aj := (elems nums)[j] with hajdef
    have haj : (elems nums)[j]? = some aj := List.getElem?_eq_getElem hjlt
    have h1 : t ≤ aj := hsorted lo j t aj hlj hlo haj
    have h2 : aj ≤ t := hsorted j hi aj t hjh haj hhi
    have : aj = t := le_antisymm h2 h1
    rw [haj, this]

  /-- **Contiguity**: for a sorted `nums` whose first/last occurrences of `t` are
  `lo`/`hi`, the occurrence count is exactly `hi - lo + 1`. -/
  theorem occCount_eq_runLength (nums : Slice Std.I64) (t : ℤ)
      (hsorted : SortedUp nums)
      (hfirst : firstOcc? nums t = some lo) (hlast : lastOcc? nums t = some hi) :
      occCount nums t = hi - lo + 1 := by
    obtain ⟨hlo_lt, hlo_eq, hlo_min⟩ := firstOcc_eq_some nums t lo hfirst
    obtain ⟨hhi_lt, hhi_eq, hhi_max⟩ := lastOcc_eq_some nums t hi hlast
    rw [occCount_eq_range_countP, List.countP_eq_length_filter]
    have hfilter : (List.range (elems nums).length).filter
        (fun i => decide ((elems nums)[i]? = some t)) = List.Ico lo (hi + 1) := by
      apply List.Subset.antisymm_of_sortedLT
      · intro i hi
        rw [List.mem_filter, List.mem_range] at hi
        rw [List.Ico.mem]
        obtain ⟨i_lt, hp⟩ := hi
        have hpi : (elems nums)[i]? = some t := decide_eq_true_eq.mp hp
        refine ⟨?_, ?_⟩
        · by_contra hlt
          push_neg at hlt
          exact hlo_min i hlt hpi
        · have hile : i ≤ hi := by
            by_contra hgt
            push_neg at hgt
            exact hhi_max i hgt i_lt hpi
          omega
      · intro i hi
        rw [List.Ico.mem] at hi
        rw [List.mem_filter, List.mem_range]
        obtain ⟨hlo_le, hlt_hi⟩ := hi
        have hi_lt : i < (elems nums).length := by omega
        have hpi : (elems nums)[i]? = some t :=
          sorted_getElem_eq nums t lo hi i hsorted hlo_le (by omega) hi_lt hlo_eq hhi_eq
        exact ⟨hi_lt, decide_eq_true_eq.mpr hpi⟩
      · rw [List.sortedLT_iff_pairwise]
        refine List.Pairwise.sublist (List.filter_sublist) ?_
        rw [← List.sortedLT_iff_pairwise]
        exact List.sortedLT_range _
      · rw [List.sortedLT_iff_pairwise]
        exact List.Ico.pairwise_lt lo (hi + 1)
    have hlo_le_hi : lo ≤ hi := by
      by_contra hgt
      push_neg at hgt
      exact hhi_max lo hgt hlo_lt hlo_eq
    rw [hfilter, List.Ico.length]
    omega

  end Aegis.IsMajorityElement

  /-- Whenever the function returns a result r, if target occurs in nums, let f be the smallest index with 0 <= f < len(nums) and nums[f] = target, and let l be the largest index with 0 <= l < len(nums) and nums[l] = target. Then r = true if and only if 2 * (l - f + 1) > len(nums). If target does not occur in nums, then r = false.
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_6 (nums : Slice Std.I64) (target : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9) :
      ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r →
        (∀ (lo hi : ℕ), firstOcc? nums target.val = some lo →
            lastOcc? nums target.val = some hi →
              (r = true ↔ 2 * (hi - lo + 1) > (elems nums).length)) ∧
          (¬ Occurs nums target.val → r = false) := by
    intro r hr
    rw [Aegis.IsMajorityElement.is_majority_element_eq] at hr
    obtain rfl : r = decide (occCount nums target.val >
        (elems nums).length / 2) := by
      rw [Result.ok.injEq] at hr
      exact hr.symm
    refine ⟨?_, ?_⟩
    · intro lo hi hfirst hlast
      have hcount := Aegis.IsMajorityElement.occCount_eq_runLength nums target.val
        hsorted hfirst hlast
      simp only [decide_eq_true_eq]
      rw [hcount]
      omega
    · intro hnotocc
      have hzero := Aegis.IsMajorityElement.occCount_eq_zero_of_not_occurs
        nums target.val hnotocc
      rw [hzero]
      simp only [decide_eq_false_iff_not]
      omega

  theorem spec_6_neg :
      ¬ (∀ (nums : Slice Std.I64) (target : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9), ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r →
          (∀ (lo hi : ℕ), firstOcc? nums target.val = some lo →
              lastOcc? nums target.val = some hi →
                (r = true ↔ 2 * (hi - lo + 1) > (elems nums).length)) ∧
            (¬ Occurs nums target.val → r = false)) := by
    sorry

  /-- Whenever the function returns a result r, if r = true, then for every value v with v != target, the number of occurrences of v in nums is strictly less than the number of occurrences of target in nums.
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_7 (nums : Slice Std.I64) (target : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9) :
      ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
        ∀ v : ℤ, v ≠ target.val → occCount nums v < occCount nums target.val := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums : Slice Std.I64) (target : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9), ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
          ∀ v : ℤ, v ≠ target.val → occCount nums v < occCount nums target.val) := by
    sorry

  /-- Whenever the function returns a result r, if r = true, then if f is the smallest index with 0 <= f < len(nums) and nums[f] = target, and l is the largest index with 0 <= l < len(nums) and nums[l] = target, we have f <= len(nums)/2 <= l, where len(nums)/2 denotes integer division (floor).
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_8 (nums : Slice Std.I64) (target : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9) :
      ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
        ∀ (lo hi : ℕ), firstOcc? nums target.val = some lo →
          lastOcc? nums target.val = some hi →
            lo ≤ (elems nums).length / 2 ∧ (elems nums).length / 2 ≤ hi := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums : Slice Std.I64) (target : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9), ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
          ∀ (lo hi : ℕ), firstOcc? nums target.val = some lo →
            lastOcc? nums target.val = some hi →
              lo ≤ (elems nums).length / 2 ∧ (elems nums).length / 2 ≤ hi) := by
    sorry

  /-- For any nums satisfying the preconditions, and any two distinct values target1 and target2 in [1, 10^9], whenever the function returns r1 for (nums, target1) and r2 for (nums, target2), if r1 = true then r2 = false.
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target1, target2 <= 10^9; target1 != target2. -/
  theorem spec_9 (nums : Slice Std.I64) (target1 target2 : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget1_pos : 1 ≤ target1.val) (htarget1_le : target1.val ≤ 10 ^ 9)
      (htarget2_pos : 1 ≤ target2.val) (htarget2_le : target2.val ≤ 10 ^ 9)
      (hne : target1.val ≠ target2.val) :
      ∀ r1 r2 : Bool,
        Aegis.IsMajorityElement.is_majority_element nums target1 = ok r1 →
          Aegis.IsMajorityElement.is_majority_element nums target2 = ok r2 → r1 = true →
            r2 = false := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums : Slice Std.I64) (target1 target2 : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget1_pos : 1 ≤ target1.val) (htarget1_le : target1.val ≤ 10 ^ 9)
        (htarget2_pos : 1 ≤ target2.val) (htarget2_le : target2.val ≤ 10 ^ 9)
        (hne : target1.val ≠ target2.val), ∀ r1 r2 : Bool,
          Aegis.IsMajorityElement.is_majority_element nums target1 = ok r1 →
            Aegis.IsMajorityElement.is_majority_element nums target2 = ok r2 → r1 = true →
              r2 = false) := by
    sorry

  /-- Whenever the function returns a result r, if r = true, then the number of indices i with 0 <= i < len(nums) and nums[i] < target is strictly less than len(nums)/2, and the number of indices i with 0 <= i < len(nums) and nums[i] > target is strictly less than len(nums)/2. Equivalently, twice each of these counts is strictly less than len(nums).
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_10 (nums : Slice Std.I64) (target : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9) :
      ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
        2 * countBelow nums target.val < (elems nums).length ∧
          2 * countAbove nums target.val < (elems nums).length := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums : Slice Std.I64) (target : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9), ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
          2 * countBelow nums target.val < (elems nums).length ∧
            2 * countAbove nums target.val < (elems nums).length) := by
    sorry

  end AegisSpec.IsMajorityElement
