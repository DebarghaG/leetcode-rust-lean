import Aegis.IsMajorityElement.Code.Funs

/-
Proof of `spec_10` (check-if-a-number-is-majority-element-in-a-sorted-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsMajorityElement.Code.MajorityCount

/-!
Helper lemmas for reasoning about the majority-element loop.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.IsMajorityCount

/-- Small Usize additions do not overflow and return `ok`. -/
theorem UScalar.add_eq_ok {a b : Usize}
    (h : a.val + b.val < 2 ^ UScalarTy.numBits UScalarTy.Usize) :
    a + b = ok (⟨a.val + b.val, h⟩ : Usize) := by
  show UScalar.add a b = _
  unfold UScalar.add
  simp only [UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds_eq_inBounds, h, dif_pos]
  rfl

/-- The matching predicate: index `j` holds the target value. -/
def matchP (nums : Slice Std.I64) (target : Std.I64) (j : ℕ) : Bool :=
  decide (nums.val[j]? = some target)

/-- Number of target occurrences in indices `[i, n)`. -/
def occRemNat (nums : Slice Std.I64) (target : Std.I64) (n i : Usize) : ℕ :=
  (List.range' i.val (n.val - i.val)).countP (matchP nums target)

/-- The count of matches in `[i, n)` is at most `n.val`. -/
theorem occRemNat_le (nums : Slice Std.I64) (target : Std.I64) (n i : Usize) :
    occRemNat nums target n i ≤ n.val := by
  unfold occRemNat
  calc (List.range' i.val (n.val - i.val)).countP (matchP nums target)
      ≤ (List.range' i.val (n.val - i.val)).length := List.countP_le_length
    _ = n.val - i.val := by rw [List.length_range']
    _ ≤ n.val := Nat.sub_le _ _

/-- Slice indexing agrees with the underlying array indexing when in bounds. -/
theorem slice_getElem?_eq (nums : Slice Std.I64) (i : Usize)
    (h : i.val < nums.val.length) :
    nums[i]? = some (nums.val[i.val]) := by
  have h1 : nums[i]? = nums.val[i.val]? := rfl
  rw [h1]
  exact List.getElem?_eq_getElem h

/-- `Slice.len` in nat equals the underlying array length. -/
theorem slice_len_toNat (nums : Slice Std.I64) :
    (Slice.len nums).val = nums.val.length := rfl

/-- Recurrence for `occRemNat` when the index `i` is in bounds of `n`. -/
theorem occRemNat_cons (nums : Slice Std.I64) (target : Std.I64) (n i j : Usize)
    (hin : i.val < n.val) (hj : j.val = i.val + 1) :
    occRemNat nums target n i
      = occRemNat nums target n j
        + (if matchP nums target i.val then 1 else 0) := by
  unfold occRemNat
  have hm : n.val - i.val = (n.val - i.val - 1) + 1 := by omega
  rw [hm, List.range'_succ, List.countP_cons]
  have hjlen : n.val - j.val = n.val - i.val - 1 := by omega
  rw [hjlen, hj]

/-- Main loop equation: the loop returns `ok` of the count of occurrences. -/
theorem loop_eq (nums : Slice Std.I64) (target : Std.I64) (n c i : Usize)
    (hn : n.val ≤ nums.val.length)
    (hb : c.val + occRemNat nums target n i < 2 ^ UScalarTy.numBits UScalarTy.Usize) :
    Aegis.IsMajorityElement.is_majority_element_loop nums target n c i
      = ok (⟨c.val + occRemNat nums target n i, hb⟩ : Usize) := by
  -- strong induction on the remaining length
  induction hni : n.val - i.val using Nat.strong_induction_on generalizing c i with
  | _ k IH =>
    by_cases hin : i.val < n.val
    · -- in bounds: one iteration
      have hinU : i < n := UScalar.lt_equiv i n |>.2 hin
      have hbnd : n.val < 2 ^ UScalarTy.numBits UScalarTy.Usize := UScalar.hmax n
      have hidx : nums[i]? = some (nums.val[i.val]) := slice_getElem?_eq nums i (by omega)
      -- index_usize reduces to ok (nums.val[i.val])
      have hindex : Slice.index_usize nums i = ok (nums.val[i.val]) := by
        unfold Slice.index_usize
        rw [hidx]
      -- the successor index as a Usize
      have h1val : (1#usize : Usize).val = 1 := rfl
      set i2 : Usize := ⟨i.val + 1, by have := UScalar.hmax n; omega⟩ with hi2def
      have hi2val : i2.val = i.val + 1 := rfl
      have hi2 : i + 1#usize = ok i2 :=
        UScalar.add_eq_ok (by have := UScalar.hmax n; show i.val + (1#usize).val < _; omega)
      -- occRemNat recurrence relating i and i2
      have hcons : occRemNat nums target n i
          = occRemNat nums target n i2 + (if matchP nums target i.val then 1 else 0) :=
        occRemNat_cons nums target n i i2 hin hi2val
      -- unfold one iteration of the loop
      rw [Aegis.IsMajorityElement.is_majority_element_loop.eq_1, Aeneas.Std.loop.eq_1]
      simp only [Aegis.IsMajorityElement.is_majority_element_loop.body.eq_1, hinU, ite_true]
      -- reduce the index_usize bind
      simp only [hindex]
      -- the successor bind
      rw [hi2]
      -- reduce the inner binds and the match
      by_cases ht : nums.val[i.val] = target
      · -- target found: count increments by one
        simp only [ht]
        norm_num
        -- matchP is true in this case
        have hmatchP : matchP nums target i.val = true := by
          unfold matchP
          rw [List.getElem?_eq_getElem (show i.val < nums.val.length by omega), ht]; simp
        have hbndc : c.val + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
          have := UScalar.hmax c
          rw [hcons, hmatchP] at hb
          simp only [if_true] at hb
          omega
        -- reduce the bind on the incremented count
        have hadd : c + 1#usize = ok (⟨c.val + 1, hbndc⟩ : Usize) :=
          UScalar.add_eq_ok hbndc
        rw [hadd]
        norm_num
        -- apply the induction hypothesis to (c+1, i2)
        have hb' : (⟨c.val + 1, hbndc⟩ : Usize).val + occRemNat nums target n i2
            < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
          have hb'' := hb
          rw [hcons, hmatchP] at hb''
          simp only [if_true] at hb''
          show c.val + 1 + occRemNat nums target n i2 < _
          omega
        have hmk : n.val - i2.val < k := by
          rw [hi2val]; omega
        have key := IH (n.val - i2.val) hmk (⟨c.val + 1, hbndc⟩ : Usize) i2 hb' rfl
        show Aegis.IsMajorityElement.is_majority_element_loop nums target n
            (⟨c.val + 1, hbndc⟩ : Usize) i2 = _
        have heq : (⟨c.val + 1, hbndc⟩ : Usize).val + occRemNat nums target n i2
            = c.val + occRemNat nums target n i := by
          show c.val + 1 + occRemNat nums target n i2 = c.val + occRemNat nums target n i
          rw [hcons, hmatchP]; simp; omega
        have hval : (⟨c.val + occRemNat nums target n i, hb⟩ : Usize)
              = ⟨(⟨c.val + 1, hbndc⟩ : Usize).val + occRemNat nums target n i2, hb'⟩ :=
          UScalar.val_eq_imp_iff.mpr heq.symm
        rw [hval]
        exact key
      · -- not found: count stays the same
        norm_num [ht]
        -- matchP is false in this case
        have hmatchP : matchP nums target i.val = false := by
          unfold matchP
          rw [List.getElem?_eq_getElem (show i.val < nums.val.length by omega)]
          simp [ht]
        have hle : occRemNat nums target n i2 ≤ occRemNat nums target n i := by
          rw [hcons]; split <;> omega
        have hbndc : (c : Usize).val + occRemNat nums target n i2
            < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
          omega
        have hmk : n.val - i2.val < k := by rw [hi2val]; omega
        have key := IH (n.val - i2.val) hmk c i2 hbndc rfl
        show Aegis.IsMajorityElement.is_majority_element_loop nums target n c i2 = _
        rw [key]
        have heq : (c : Usize).val + occRemNat nums target n i2
            = c.val + occRemNat nums target n i := by
          rw [hcons, hmatchP]; simp
        have hval : (⟨c.val + occRemNat nums target n i, hb⟩ : Usize)
              = ⟨(c : Usize).val + occRemNat nums target n i2, hbndc⟩ :=
          UScalar.val_eq_imp_iff.mpr heq.symm
        rw [hval]
    · -- out of bounds: loop terminates
      have hge : n.val ≤ i.val := Nat.not_lt.mp hin
      have hzero : occRemNat nums target n i = 0 := by
        unfold occRemNat
        rw [List.range'_eq_nil_iff.2 (by omega)]
        simp
      have hinU : ¬ (i < n) := by
        intro h; exact hin (by exact_mod_cast h)
      -- unfold the loop: i < n is false
      rw [Aegis.IsMajorityElement.is_majority_element_loop.eq_1, Aeneas.Std.loop.eq_1]
      simp only [Aegis.IsMajorityElement.is_majority_element_loop.body.eq_1, hinU, ite_false]
      norm_num
      simp only [hzero, Nat.add_zero]
      rfl

/-- Counting matches over `range m` equals counting matches in the first `m` elements. -/
theorem range_countP_eq_take (nums : Slice Std.I64) (target : Std.I64) (m : ℕ) :
    (List.range m).countP (matchP nums target)
      = (nums.val.take m).countP (fun v => decide (v = target)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, ih, List.take_succ, List.countP_append]
    congr 1
    -- the contribution of index k
    by_cases hk : k < nums.val.length
    · have hget : nums.val[k]? = some (nums.val[k]) := List.getElem?_eq_getElem hk
      simp only [List.countP_singleton, matchP, hget, Option.some.injEq, Option.toList_some,
        List.countP_singleton]
    · have hget : nums.val[k]? = none := by
        rw [List.getElem?_eq_none]; omega
      simp only [List.countP_singleton, matchP, hget, Option.toList_none, List.countP_nil]
      norm_num

/-- `occRemNat` from index `0` equals the count of `target` in the whole array. -/
theorem occRemNat_zero_eq (nums : Slice Std.I64) (target : Std.I64) (n i : Usize)
    (hi : i.val = 0) (hn : n.val = nums.val.length) :
    occRemNat nums target n i = nums.val.countP (fun v => decide (v = target)) := by
  unfold occRemNat
  rw [hi, Nat.sub_zero]
  rw [show (List.range' 0 n.val) = List.range n.val from (List.range_eq_range'.symm)]
  rw [range_countP_eq_take, hn, List.take_length]

/-- The nat count of `target` in the array, written via the integer value comparison. -/
def occCountInt (nums : Slice Std.I64) (target : Std.I64) : ℕ :=
  nums.val.countP (fun v => decide (v.val = target.val))

/-- The loop count from index `0` equals `occCountInt`. -/
theorem loop_count_eq_occCountInt (nums : Slice Std.I64) (target : Std.I64) (n i : Usize)
    (hi : i.val = 0) (hn : n.val = nums.val.length) :
    occRemNat nums target n i = occCountInt nums target := by
  rw [occRemNat_zero_eq nums target n i hi hn]
  unfold occCountInt
  apply List.countP_congr
  intro v _
  show (decide (v = target) = true) ↔ (decide (v.val = target.val) = true)
  rw [decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨fun h => congrArg (·.val) h, fun h => IScalar.val_eq_imp v target h⟩

/-- The result of the loop starting at count with val `0` and index with val `0`. -/
theorem loop_val_eq_occCountInt (nums : Slice Std.I64) (target : Std.I64) (n c i : Usize)
    (hc : c.val = 0) (hi : i.val = 0) (hn : n.val = nums.val.length)
    (hb : c.val + occRemNat nums target n i < 2 ^ UScalarTy.numBits UScalarTy.Usize) :
    Aegis.IsMajorityElement.is_majority_element_loop nums target n c i
      = ok (⟨occCountInt nums target, by
            have := loop_count_eq_occCountInt nums target n i hi hn
            rw [hc, this] at hb; simpa using hb⟩ : Usize) := by
  have key := loop_eq nums target n c i (le_of_eq hn) hb
  rw [key]
  congr 1
  apply UScalar.val_eq_imp_iff.mpr
  have hocc := loop_count_eq_occCountInt nums target n i hi hn
  show c.val + occRemNat nums target n i = occCountInt nums target
  rw [hc, hocc]; omega

/-- Trichotomy partition of counts over a list of integers. -/
theorem countP_trichotomy (l : List ℤ) (t : ℤ) :
    l.countP (fun v => decide (v < t)) + l.countP (fun v => decide (v = t))
      + l.countP (fun v => decide (t < v)) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, List.length_cons]
    rcases lt_trichotomy a t with h | h | h
    · have h1 : decide (a < t) = true := by rw [decide_eq_true_eq]; exact h
      have h2 : decide (a = t) = false := by rw [decide_eq_false_iff_not]; omega
      have h3 : decide (t < a) = false := by rw [decide_eq_false_iff_not]; omega
      rw [h1, h2, h3]; simp; omega
    · have h1 : decide (a < t) = false := by rw [decide_eq_false_iff_not]; omega
      have h2 : decide (a = t) = true := by rw [decide_eq_true_eq]; exact h
      have h3 : decide (t < a) = false := by rw [decide_eq_false_iff_not]; omega
      rw [h1, h2, h3]; simp; omega
    · have h1 : decide (a < t) = false := by rw [decide_eq_false_iff_not]; omega
      have h2 : decide (a = t) = false := by rw [decide_eq_false_iff_not]; omega
      have h3 : decide (t < a) = true := by rw [decide_eq_true_eq]; exact h
      rw [h1, h2, h3]; simp; omega

end AegisSpec.IsMajorityCount

end -- Aegis.IsMajorityElement.Code.MajorityCount

/-!
# Specifications of `Aegis.IsMajorityElement.is_majority_element`

LeetCode problem `check-if-a-number-is-majority-element-in-a-sorted-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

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
    intro r hr hrt
    -- unfold the function to expose the loop
    have hval0 : (0#usize : Usize).val = 0 := rfl
    unfold Aegis.IsMajorityElement.is_majority_element at hr
    -- the loop returns the occurrence count
    set n := Slice.len nums with hn_def
    have hn_len : n.val = nums.val.length := AegisSpec.IsMajorityCount.slice_len_toNat nums
    have hbnd : (0#usize : Usize).val
        + AegisSpec.IsMajorityCount.occRemNat nums target n (0#usize)
          < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
      have := AegisSpec.IsMajorityCount.occRemNat_le nums target n (0#usize)
      have hmax := UScalar.hmax (n : Usize)
      simp only [hval0]; omega
    have hloop := AegisSpec.IsMajorityCount.loop_val_eq_occCountInt nums target n (0#usize)
      (0#usize) hval0 hval0 hn_len hbnd
    simp only [hloop] at hr
    -- the do-block reduces: count = occCountInt, comparison with n/2
    norm_num at hr
    have hmax := UScalar.hmax (n : Usize)
    have hdiv : (n / 2#usize : Result Usize)
        = ok (⟨n.val / 2, by omega⟩ : Usize) := rfl
    rw [hdiv] at hr
    simp only [bind_ok] at hr
    -- extract the comparison `n/2 < occCountInt`
    have hcmp : decide ((n.val / 2 : ℕ)
        < AegisSpec.IsMajorityCount.occCountInt nums target) = r := by
      have := hr
      simp only [Result.ok.injEq] at this
      exact this
    have hgt : (n.val / 2 : ℕ)
        < AegisSpec.IsMajorityCount.occCountInt nums target := by
      have := hcmp.trans hrt
      rwa [decide_eq_true_eq] at this
    -- relate occCountInt to the spec's occCount via `countP_map`
    have hocc : (elems nums).countP (fun v => decide (v = target.val))
        = AegisSpec.IsMajorityCount.occCountInt nums target := by
      unfold AegisSpec.IsMajorityCount.occCountInt elems
      rw [List.countP_map]
      rfl
    -- partition: countBelow + occCount + countAbove = length
    have hpart := AegisSpec.IsMajorityCount.countP_trichotomy (elems nums) target.val
    have hnval : n.val = (elems nums).length := by
      rw [hn_len, elems, List.length_map]
    -- unfold the spec counts to match the partition identity
    show 2 * (elems nums).countP (fun v => decide (v < target.val)) < (elems nums).length ∧
          2 * (elems nums).countP (fun v => decide (target.val < v)) < (elems nums).length
    rw [hocc] at hpart
    omega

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
