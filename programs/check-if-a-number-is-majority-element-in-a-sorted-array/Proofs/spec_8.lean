import Aegis.IsMajorityElement.Code.Funs

/-
Proof of `spec_8` (check-if-a-number-is-majority-element-in-a-sorted-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsMajorityElement.is_majority_element`

LeetCode problem `check-if-a-number-is-majority-element-in-a-sorted-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow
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
    sorry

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

  -- ===================================================================
  -- Supporting development for spec_8
  -- ===================================================================

  namespace Spec8

  noncomputable def step (nums : Slice Std.I64) (target : Std.I64) (n : Std.Usize) :
      (Usize × Usize → Result Usize) → (Usize × Usize → Result Usize) :=
    fun g x =>
      do
        let r ← is_majority_element_loop.body nums target n x.1 x.2
        match r with
        | ControlFlow.cont x' => g x'
        | ControlFlow.done x => ok x

  theorem step_mono (nums : Slice Std.I64) (target : Std.I64) (n : Std.Usize) :
      Lean.Order.monotone (step nums target n) := by
    intro g₁ g₂ hle
    intro x
    show Lean.Order.PartialOrder.rel
      (do
        let r ← is_majority_element_loop.body nums target n x.1 x.2
        match r with
        | ControlFlow.cont x' => g₁ x'
        | ControlFlow.done x => ok x)
      (do
        let r ← is_majority_element_loop.body nums target n x.1 x.2
        match r with
        | ControlFlow.cont x' => g₂ x'
        | ControlFlow.done x => ok x)
    refine Lean.Order.MonoBind.bind_mono_right
      (a := is_majority_element_loop.body nums target n x.1 x.2)
      (f₁ := fun r => match r with
          | ControlFlow.cont x' => g₁ x'
          | ControlFlow.done x => ok x)
      (f₂ := fun r => match r with
          | ControlFlow.cont x' => g₂ x'
          | ControlFlow.done x => ok x) ?_
    intro y
    cases y with
    | cont x' => exact hle x'
    | done x => exact Lean.Order.PartialOrder.rel_refl

  theorem loop_fixpoint_fun (nums : Slice Std.I64) (target : Std.I64) (n : Std.Usize) :
      loop (fun x =>
          match x with
          | (count1, i1) => is_majority_element_loop.body nums target n count1 i1)
        = step nums target n
            (loop (fun x =>
          match x with
          | (count1, i1) => is_majority_element_loop.body nums target n count1 i1)) := by
    funext p
    obtain ⟨c, i⟩ := p
    rw [loop.eq_def]
    unfold step
    dsimp only
    congr 1
    funext r
    cases r
    · rfl
    · rfl

  theorem loop_fixpoint (nums : Slice Std.I64) (target : Std.I64) (n c i : Std.Usize) :
      is_majority_element_loop nums target n c i =
        step nums target n (fun y => is_majority_element_loop nums target n y.1 y.2) (c, i) := by
    have := loop_fixpoint_fun nums target n
    exact congrFun (congrArg (fun g : Usize × Usize → Result Usize => g) this) (c, i)

  theorem loop_eq (nums : Slice Std.I64) (target : Std.I64) (n c i : Std.Usize) :
      is_majority_element_loop nums target n c i =
        (is_majority_element_loop.body nums target n c i) >>= fun r =>
          match r with
          | cont x => is_majority_element_loop nums target n x.1 x.2
          | done x => ok x := by
    have h := is_majority_element_loop.eq_def nums target n c i
    rw [h, loop.eq_def]
    dsimp only [is_majority_element_loop]
    congr 1
    funext r
    cases r with
    | cont x => rfl
    | done x => rfl

  def occRange (nums : Slice Std.I64) (target : Std.I64) : ℕ → ℕ → ℕ
    | start, fin =>
      if start ≥ fin then 0
      else (if decide (nums.val.getD start target = target) then 1 else 0) +
        occRange nums target (start + 1) fin

  theorem occRange_split (nums : Slice Std.I64) (target : Std.I64) (start fin : ℕ)
      (h : start < fin) :
      occRange nums target start fin =
        (if decide (nums.val.getD start target = target) then 1 else 0) +
          occRange nums target (start + 1) fin := by
    conv_lhs => unfold occRange
    rw [if_neg (show ¬ (start ≥ fin) by omega)]

  theorem occRange_zero_of_ge (nums : Slice Std.I64) (target : Std.I64) (start fin : ℕ)
      (h : fin ≤ start) : occRange nums target start fin = 0 := by
    unfold occRange; rw [if_pos h]

  theorem occRange_le (nums : Slice Std.I64) (target : Std.I64) (start fin : ℕ) :
      occRange nums target start fin ≤ fin - start := by
    induction hmeas : fin - start using Nat.strong_induction_on generalizing start fin with
    | _ d ih =>
      subst hmeas
      rcases lt_or_ge start fin with h | h
      · rw [occRange_split nums target start fin h]
        have hrec : occRange nums target (start + 1) fin ≤ fin - (start + 1) :=
          ih (fin - (start + 1)) (by omega) (start + 1) fin rfl
        have hpos : 1 ≤ fin - start := by omega
        have hif : (if decide (nums.val.getD start target = target) then 1 else 0 : ℕ) ≤ 1 := by
          split <;> omega
        omega
      · unfold occRange; rw [if_pos h]; omega

  theorem slice_getElemUsize (nums : Slice Std.I64) (i : Std.Usize) :
      nums[i]? = nums.val[i.val]? := rfl

  theorem index_usize_val (nums : Slice Std.I64) (i : Std.Usize)
      (h : i.val < nums.val.length) :
      Slice.index_usize nums i = ok (nums.val[i.val]) := by
    unfold Slice.index_usize
    rw [slice_getElemUsize, List.getElem?_eq_getElem h]

  theorem add_one_eq (c : Std.Usize) (h : c.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
      c + 1#usize = ok ⟨c.val + 1, h⟩ := by
    show UScalar.add c _ = _
    show UScalar.tryMk UScalarTy.Usize (c.val + _) = _
    unfold UScalar.tryMk UScalar.tryMkOpt
    have hv : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
    rw [hv]
    have hb : UScalar.check_bounds UScalarTy.Usize (c.val + 1) = true := by
      show decide (c.val + 1 < 2 ^ UScalarTy.Usize.numBits) = true
      rw [decide_eq_true_iff]; exact h
    rw [dif_pos hb]
    rfl

  theorem body_eq_hit (nums : Slice Std.I64) (target : Std.I64) (n c i : Std.Usize)
      (hlt : i < n) (hi : i.val < nums.val.length) (hval : nums.val[i.val] = target)
      (hc : c.val + 1 < 2 ^ UScalarTy.Usize.numBits)
      (hi1 : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
      is_majority_element_loop.body nums target n c i =
        ok (cont (⟨c.val + 1, hc⟩, ⟨i.val + 1, hi1⟩)) := by
    unfold is_majority_element_loop.body
    rw [if_pos hlt]
    rw [index_usize_val nums i hi]
    simp only [bind_ok]
    rw [hval]
    rw [if_pos (rfl : (target : Std.I64) = target)]
    rw [add_one_eq c hc, add_one_eq i hi1]
    simp only [bind_ok]

  theorem body_eq_miss (nums : Slice Std.I64) (target : Std.I64) (n c i : Std.Usize)
      (hlt : i < n) (hi : i.val < nums.val.length) (hval : nums.val[i.val] ≠ target)
      (hi1 : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
      is_majority_element_loop.body nums target n c i =
        ok (cont (c, ⟨i.val + 1, hi1⟩)) := by
    unfold is_majority_element_loop.body
    rw [if_pos hlt]
    rw [index_usize_val nums i hi]
    simp only [bind_ok]
    rw [if_neg (by simpa using hval)]
    rw [add_one_eq i hi1]
    simp only [bind_ok]

  theorem body_eq_done (nums : Slice Std.I64) (target : Std.I64) (n c i : Std.Usize)
      (hge : ¬ (i < n)) :
      is_majority_element_loop.body nums target n c i = ok (done c) := by
    unfold is_majority_element_loop.body
    rw [if_neg hge]

  theorem loop_char (nums : Slice Std.I64) (target : Std.I64) (n : Std.Usize)
      (hn : n.val ≤ nums.val.length) :
      ∀ (m : ℕ) (c i : Std.Usize), n.val - i.val ≤ m →
        c.val + occRange nums target i.val n.val ≤ n.val →
        c.val + occRange nums target i.val n.val < 2 ^ UScalarTy.Usize.numBits →
        ∃ s : Std.Usize, is_majority_element_loop nums target n c i = ok s ∧
          s.val = c.val + occRange nums target i.val n.val := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro c i hmeas hcb hbound
      have hnlt : n.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax n
      rcases lt_or_ge i.val n.val with hlt | hge
      · have hi : i.val < nums.val.length := lt_of_lt_of_le hlt hn
        have hi1 : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have hi2 := UScalar.hmax i
          have hnlt := UScalar.hmax n
          omega
        rcases eq_or_ne (nums.val[i.val]) target with hval | hval
        · have hocc1 : 1 ≤ occRange nums target i.val n.val := by
            rw [occRange_split nums target i.val n.val (by omega)]
            have : decide (nums.val.getD i.val target = target) = true := by
              rw [List.getD_eq_getElem _ _ hi]; simp [hval]
            rw [this]; norm_num
          have hc : c.val + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
          have hv1 : (⟨c.val + 1, hc⟩ : Std.Usize).val = c.val + 1 := rfl
          have hv2 : (⟨i.val + 1, hi1⟩ : Std.Usize).val = i.val + 1 := rfl
          obtain ⟨s, hs, hsv⟩ := ih (n.val - (i.val + 1)) (by omega)
            (⟨c.val + 1, hc⟩) (⟨i.val + 1, hi1⟩)
            (by omega) (by
              rw [hv1, hv2]
              have hsplit := occRange_split nums target i.val n.val (by omega)
              have hiff : (if decide (nums.val.getD i.val target = target) then 1 else 0 : ℕ) = 1 := by
                have : decide (nums.val.getD i.val target = target) = true := by
                  rw [List.getD_eq_getElem _ _ hi]; simp [hval]
                rw [this]; rfl
              rw [hiff] at hsplit
              omega)
            (by
              rw [hv1, hv2]
              have hsplit := occRange_split nums target i.val n.val (by omega)
              have hle := occRange_le nums target (i.val + 1) n.val
              have hiff : (if decide (nums.val.getD i.val target = target) then 1 else 0 : ℕ) = 1 := by
                have : decide (nums.val.getD i.val target = target) = true := by
                  rw [List.getD_eq_getElem _ _ hi]; simp [hval]
                rw [this]; rfl
              rw [hiff] at hsplit
              omega)
          refine ⟨s, ?_, ?_⟩
          · rw [loop_eq, body_eq_hit nums target n c i hlt hi hval hc hi1, bind_tc_ok]
            exact hs
          · have hthis : decide (nums.val.getD i.val target = target) = true := by
              rw [List.getD_eq_getElem _ _ hi]; simp [hval]
            rw [occRange_split nums target i.val n.val (by omega), hsv, hv1, hv2, hthis]
            simp only [if_true]
            omega
        · have hbound' : (⟨c.val, by omega⟩ : Std.Usize).val +
              occRange nums target (i.val + 1) n.val < 2 ^ UScalarTy.Usize.numBits := by
            show c.val + occRange nums target (i.val + 1) n.val < _
            have hcur := occRange_split nums target i.val n.val (by omega)
            have hle := occRange_le nums target (i.val + 1) n.val
            have hiff : (if decide (nums.val.getD i.val target = target) then 1 else 0 : ℕ) = 0 := by
              have : decide (nums.val.getD i.val target = target) = false := by
                rw [List.getD_eq_getElem _ _ hi]; simp [hval]
              rw [this]; rfl
            omega
          have hv2 : (⟨i.val + 1, hi1⟩ : Std.Usize).val = i.val + 1 := rfl
          obtain ⟨s, hs, hsv⟩ := ih (n.val - (i.val + 1)) (by omega)
            (⟨c.val, by omega⟩) (⟨i.val + 1, hi1⟩)
            (by omega) (by
              show c.val + occRange nums target (i.val + 1) n.val ≤ n.val
              have hsplit := occRange_split nums target i.val n.val (by omega)
              have hiff : (if decide (nums.val.getD i.val target = target) then 1 else 0 : ℕ) = 0 := by
                have : decide (nums.val.getD i.val target = target) = false := by
                  rw [List.getD_eq_getElem _ _ hi]; simp [hval]
                rw [this]; rfl
              rw [hiff] at hsplit
              omega) hbound'
          refine ⟨s, ?_, ?_⟩
          · rw [loop_eq, body_eq_miss nums target n c i hlt hi hval hi1, bind_tc_ok]
            exact hs
          · have hthis : decide (nums.val.getD i.val target = target) = false := by
              rw [List.getD_eq_getElem _ _ hi]; simp [hval]
            rw [occRange_split nums target i.val n.val (by omega), hsv]
            show c.val + occRange nums target (i.val + 1) n.val
              = c.val + ((if decide (nums.val.getD i.val target = target) then 1 else 0)
                  + occRange nums target (i.val + 1) n.val)
            rw [hthis]
            simp
      · have hzero : occRange nums target i.val n.val = 0 :=
          occRange_zero_of_ge nums target i.val n.val hge
        have hnotlt : ¬ (i < n) := by
          rw [UScalar.lt_equiv]; omega
        refine ⟨c, ?_, by simp [hzero]⟩
        rw [loop_eq, body_eq_done nums target n c i hnotlt]
        rw [bind_tc_ok]

  theorem firstOcc_char (nums : Slice Std.I64) (t : ℤ) (lo : ℕ)
      (hfirst : firstOcc? nums t = some lo) :
      lo < (elems nums).length ∧ (elems nums)[lo]? = some t ∧
        ∀ j, j < lo → (elems nums)[j]? ≠ some t := by
    unfold firstOcc? at hfirst
    rw [List.find?_eq_some_iff_getElem] at hfirst
    obtain ⟨hp, i, hi, hget, hbefore⟩ := hfirst
    rw [List.getElem_range] at hget
    subst hget
    refine ⟨?_, ?_, ?_⟩
    · by_contra hge
      push_neg at hge
      rw [List.getElem?_eq_none (by omega)] at hp
      simp at hp
    · simpa using hp
    · intro j hj
      have := hbefore j hj
      simp only [List.getElem_range] at this
      simpa using this

  theorem countP_range (l : List ℤ) (t : ℤ) :
      l.countP (fun v => decide (v = t)) =
        (List.range l.length).countP (fun j => decide (l[j]? = some t)) := by
    induction l with
    | nil => simp
    | cons a t' ih =>
      rw [List.countP_cons]
      simp only [List.length_cons]
      rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
      have hcomp : (List.range t'.length).countP
          ((fun j => decide ((a :: t')[j]? = some t)) ∘ Nat.succ) =
          List.countP (fun j => decide (t'[j]? = some t)) (List.range t'.length) := by
        apply List.countP_congr
        intro j hj
        simp only [Function.comp_apply, Nat.succ_eq_add_one, List.getElem?_cons_succ]
      rw [hcomp, ← ih]
      simp only [List.getElem?_cons_zero, Option.some.injEq]

  theorem lastOcc_char (nums : Slice Std.I64) (t : ℤ) (hi : ℕ)
      (hlast : lastOcc? nums t = some hi) :
      hi < (elems nums).length ∧ (elems nums)[hi]? = some t ∧
        ∀ k, hi < k → k < (elems nums).length → (elems nums)[k]? ≠ some t := by
    unfold lastOcc? at hlast
    rw [List.find?_eq_some_iff_getElem] at hlast
    obtain ⟨hp, idx, hidx, hget, hbefore⟩ := hlast
    have hlen : (List.range ((elems nums).length)).length = (elems nums).length := by simp
    rw [List.getElem_reverse, List.getElem_range, hlen] at hget
    have hidx_lt : idx < (elems nums).length := by
      have := hidx; rw [List.length_reverse, hlen] at this; exact this
    refine ⟨?_, ?_, ?_⟩
    · omega
    · simpa using hp
    · intro k hk hkn
      set n := (elems nums).length with hn
      have hj_lt : n - 1 - k < idx := by omega
      have := hbefore (n - 1 - k) hj_lt
      simp only [List.getElem_reverse, List.getElem_range] at this
      rw [hlen] at this
      have hidx2 : n - 1 - (n - 1 - k) = k := by omega
      rw [hidx2] at this
      simpa using this

  theorem occCount_eq (nums : Slice Std.I64) (t : ℤ) (lo hi : ℕ)
      (hsorted : ∀ (i j : ℕ) (a b : ℤ), i ≤ j → (elems nums)[i]? = some a → (elems nums)[j]? = some b → a ≤ b)
      (hfirst : firstOcc? nums t = some lo)
      (hlast : lastOcc? nums t = some hi) :
      occCount nums t = hi - lo + 1 := by
    obtain ⟨hlo_lt, hlo_val, hlo_before⟩ := firstOcc_char nums t lo hfirst
    obtain ⟨hhi_lt, hhi_val, hhi_after⟩ := lastOcc_char nums t hi hlast
    set n := (elems nums).length with hn
    have hlohi : lo ≤ hi := by
      by_contra h
      push_neg at h
      exact absurd hhi_val (by simpa using hlo_before hi h)
    have claimB : ∀ j, lo ≤ j → j ≤ hi → (elems nums)[j]? = some t := by
      intro j hjl hjh
      have h1 : t ≤ (elems nums)[j] :=
        hsorted lo j t (elems nums)[j] hjl (by simpa using hlo_val) (by simpa using hlo_val)
      have h2 : (elems nums)[j] ≤ t :=
        hsorted j hi (elems nums)[j] t hjh (by simpa using hhi_val) (by simpa using hhi_val)
      have : (elems nums)[j] = t := le_antisymm h2 h1
      rw [List.getElem?_eq_getElem (by omega), this]
    have claimC : ∀ k, hi < k → k < n → (elems nums)[k]? ≠ some t := hhi_after
    have claimA : ∀ j, j < lo → (elems nums)[j]? ≠ some t := hlo_before
    rw [occCount, ← List.take_append_drop (l := elems nums) (i := lo)]
    rw [List.countP_append]
    have part1 : List.countP (fun v => decide (v = t)) ((elems nums).take lo) = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      rw [List.mem_take_iff_getElem] at ha
      obtain ⟨j, hj, hja⟩ := ha
      rw [min_eq_left (by omega)] at hj
      rw [← hja]
      have := claimA j hj
      rw [List.getElem?_eq_getElem (show j < (elems nums).length by omega)] at this
      simpa using this
    have hdlo_len : ((elems nums).drop lo).length = n - lo := by
      simp [hn]
    rw [← List.take_append_drop (l := (elems nums).drop lo) (i := hi - lo + 1)]
    rw [List.countP_append]
    have hlen_take : List.length (((elems nums).drop lo).take (hi - lo + 1)) = hi - lo + 1 := by
      rw [List.length_take]
      have := hdlo_len
      omega
    have part2 : List.countP (fun v => decide (v = t)) (((elems nums).drop lo).take (hi - lo + 1))
        = hi - lo + 1 := by
      conv_rhs => rw [← hlen_take]
      rw [List.countP_eq_length]
      intro a ha
      rw [List.mem_take_iff_getElem] at ha
      obtain ⟨j, hj, hja⟩ := ha
      rw [min_eq_left (by rw [hdlo_len]; omega)] at hj
      have hval : ((elems nums).drop lo)[j] = (elems nums)[lo + j] := by
        rw [List.getElem_drop]
      rw [← hja, hval]
      have hb := claimB (lo + j) (by omega) (by omega)
      rw [List.getElem?_eq_getElem (show lo + j < (elems nums).length by omega)] at hb
      simpa using hb
    have part3 : List.countP (fun v => decide (v = t)) (((elems nums).drop lo).drop (hi - lo + 1)) = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      rw [List.mem_drop_iff_getElem] at ha
      obtain ⟨j, hj, hja⟩ := ha
      simp only [List.getElem_drop] at hja
      have hk : hi < lo + (hi - lo + 1 + j) := by omega
      have hklt : lo + (hi - lo + 1 + j) < n := by
        have hle := List.length_drop (l := elems nums) (i := lo)
        have hle2 := List.length_drop (l := (elems nums).drop lo) (i := hi - lo + 1)
        omega
      have hc := claimC (lo + (hi - lo + 1 + j)) hk hklt
      rw [List.getElem?_eq_getElem (show lo + (hi - lo + 1 + j) < (elems nums).length by omega)] at hc
      rw [← hja]
      simpa using hc
    rw [part1, part2, part3]
    omega

  theorem occRange_bridge (nums : Slice Std.I64) (target : Std.I64) :
      ∀ (d start fin : ℕ), fin - start ≤ d → fin ≤ (elems nums).length →
        occRange nums target start fin =
          (((elems nums).drop start).take (fin - start)).countP (fun v => decide (v = target.val)) := by
    intro d
    induction d with
    | zero =>
      intro start fin hle hlen
      have : fin ≤ start := by omega
      unfold occRange; rw [if_pos this]
      have h0 : fin - start = 0 := by omega
      rw [h0]; simp
    | succ d ih =>
      intro start fin hle hlen
      rcases lt_or_ge start fin with hlt | hge
      · have hlen0 : start < (elems nums).length := lt_of_lt_of_le hlt hlen
        have hlen0' : start < nums.val.length := by
          have : (elems nums).length = nums.val.length := by simp [elems]
          omega
        have hsplit : occRange nums target start fin =
            (if decide (nums.val.getD start target = target) then 1 else 0) +
              occRange nums target (start + 1) fin := by
          conv_lhs => unfold occRange
          rw [if_neg (by omega)]
        have hcons : (elems nums).drop start =
            (elems nums)[start] :: (elems nums).drop (start + 1) := by
          have := List.drop_eq_getElem_cons (l := elems nums) (i := start) hlen0
          simpa using this
        have hfs : fin - start = (fin - (start + 1)) + 1 := by omega
        rw [hfs, hcons]
        rw [show fin - (start + 1) + 1 = (fin - (start + 1)) + 1 from rfl]
        rw [List.take_succ_cons, List.countP_cons]
        have hih := ih (start + 1) fin (by omega) hlen
        rw [hsplit, hih]
        have hgetD : nums.val.getD start target = nums.val[start] :=
          List.getD_eq_getElem _ _ hlen0'
        have helems : (elems nums)[start] = (nums.val[start]).val := by
          simp only [elems, List.getElem_map]
        have hprop : (nums.val.getD start target = target) ↔ ((elems nums)[start] = target.val) := by
          rw [hgetD, helems]
          constructor
          · intro h; rw [h]
          · intro h
            apply IScalar.val_eq_imp
            simpa using h
        have hdecide : decide (nums.val.getD start target = target) =
            decide ((elems nums)[start] = target.val) := by simp only [hprop]
        rw [hdecide]; ring
      · have : fin ≤ start := by omega
        unfold occRange; rw [if_pos this]
        have h0 : fin - start = 0 := by omega
        rw [h0]; simp

  theorem occRange_zero_eq_occCount (nums : Slice Std.I64) (target : Std.I64) :
      occRange nums target 0 (elems nums).length = occCount nums target.val := by
    have h := occRange_bridge nums target (elems nums).length 0 (elems nums).length (le_refl _) (le_refl _)
    rw [h]
    rw [Nat.sub_zero, List.drop_zero, List.take_length]
    rfl

  theorem me_eq (nums : Slice Std.I64) (target : Std.I64) (s : Std.Usize)
      (hloop : is_majority_element_loop nums target (Slice.len nums) 0#usize 0#usize = ok s) :
      Aegis.IsMajorityElement.is_majority_element nums target =
        ok (decide (s.val > (Slice.len nums).val / 2)) := by
    unfold Aegis.IsMajorityElement.is_majority_element
    dsimp only
    rw [hloop]
    simp only [bind_ok]
    have hb : (Slice.len nums / 2#usize : Result Std.Usize) =
        ok ⟨(Slice.len nums).val / 2, by have := UScalar.hmax (Slice.len nums); omega⟩ := by
      rfl
    rw [hb]
    simp only [bind_ok]
    rfl

  end Spec8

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
    intro r hr htrue lo hi hlo hhi
    -- bounds on lo and hi
    obtain ⟨hlo_lt, _, _⟩ := Spec8.firstOcc_char nums target.val lo hlo
    obtain ⟨hhi_lt, _, _⟩ := Spec8.lastOcc_char nums target.val hi hhi
    -- the loop runs to completion starting from count = 0, i = 0
    have hn : (Slice.len nums).val ≤ nums.val.length := by
      have : (Slice.len nums).val = Slice.length nums := rfl
      rw [this]
    obtain ⟨s, hs, hsv⟩ := Spec8.loop_char nums target (Slice.len nums) hn
      (Slice.len nums).val 0#usize 0#usize (by simp)
      (by
        have hle := Spec8.occRange_le nums target 0 (Slice.len nums).val
        have := UScalar.hmax (Slice.len nums)
        have h0 : (0#usize : Std.Usize).val = 0 := rfl
        rw [h0]; omega)
      (by
        have hle := Spec8.occRange_le nums target 0 (Slice.len nums).val
        have := UScalar.hmax (Slice.len nums)
        have h0 : (0#usize : Std.Usize).val = 0 := rfl
        rw [h0]; omega)
    -- relate the loop result to the function output
    have hme := Spec8.me_eq nums target s hs
    have hror : ok r = ok (decide (s.val > (Slice.len nums).val / 2)) := hr.symm.trans hme
    have hdecide : r = decide (s.val > (Slice.len nums).val / 2) := by
      have := hror
      simp only [Result.ok.injEq] at this
      exact this
    have hlenval : (Slice.len nums).val = (elems nums).length := by
      simp [elems]
    have hcount : s.val = occCount nums target.val := by
      have h0 : (0#usize : Std.Usize).val = 0 := rfl
      have hsv2 : s.val = Spec8.occRange nums target 0 (elems nums).length := by
        rw [h0, hlenval] at hsv
        rw [Nat.zero_add] at hsv
        exact hsv
      rw [hsv2, Spec8.occRange_zero_eq_occCount]
    have hocc : occCount nums target.val = hi - lo + 1 :=
      Spec8.occCount_eq nums target.val lo hi hsorted hlo hhi
    have hlen : (Slice.len nums).val = (elems nums).length := by
      simp [elems]
    rw [hdecide] at htrue
    rw [decide_eq_true_iff] at htrue
    rw [hocc] at hcount
    rw [hlen] at htrue
    refine ⟨?_, ?_⟩ <;> omega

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

  theorem elems_length (nums : Slice Std.I64) : (elems nums).length = Slice.length nums := by
    simp [elems]

  end AegisSpec.IsMajorityElement
