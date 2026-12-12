import Aegis.IsMajorityElement.Code.Funs
import Aeneas

/-
Proof of `spec_9` (check-if-a-number-is-majority-element-in-a-sorted-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsMajorityElement.Count

/-!
# Characterization of `is_majority_element`

We prove that the imperative loop counting occurrences of `target` in `nums`
computes the same count as the structural recursive count over the underlying
list `nums.val`.
-/

open Aeneas Aeneas.Std Result
open Aegis.IsMajorityElement

namespace Dev.Count

lemma uscalar_val_inj {a b : ℕ} (ha : a < 2 ^ UScalarTy.Usize.numBits)
    (hb : b < 2 ^ UScalarTy.Usize.numBits) (h : a = b) :
    (⟨a, ha⟩ : Usize) = ⟨b, hb⟩ := by
  subst h
  rfl

/-- index_usize for an in-bounds index. -/
lemma index_usize_eq_ok (nums : Slice Std.I64) (i : Usize) (h : i.val < Slice.len nums) :
    Slice.index_usize nums i = Result.ok (nums.val[i.val]?.getD default) := by
  unfold Slice.index_usize
  have hlen : i.val < nums.val.length := by
    simpa [Slice.len_val] using h
  have hb : nums[i]? = some (nums.val[i.val]?.getD default) := by
    rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlen]; rfl
  rw [hb]

/-- Incrementing a `Usize` in the Result monad, when the bound holds. -/
lemma inc_eq_ok (x : Usize) (h : (↑x : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (x + 1#usize : Result Usize) = Result.ok ⟨↑x + 1, h⟩ := by
  show UScalar.tryMk UScalarTy.Usize ((↑x : ℕ) + 1) = Result.ok ⟨↑x + 1, h⟩
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dif_pos (by simp only [UScalar.check_bounds]; exact decide_eq_true_eq.mpr h)]
  rfl

/-- The numeric value added by the increment literal. -/
lemma one_uscalar_val : ((↑(1#usize) : ℕ) : ℕ) = 1 := rfl

/-- The match condition in the body uses the underlying list value. The increment
requires the bound so that `c + 1#usize` does not overflow. -/
lemma body_step (nums : Slice Std.I64) (target : Std.I64) (n c i : Usize)
    (hn : n = Slice.len nums) (hi : i < n)
    (hc : (↑c : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hi1 : (↑i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    Aegis.IsMajorityElement.is_majority_element_loop.body nums target n c i =
      Result.ok (ControlFlow.cont
        ((if nums.val[i.val]?.getD default = target
            then (⟨c.val + 1, hc⟩ : Usize) else c),
          (⟨i.val + 1, hi1⟩ : Usize))) := by
  unfold Aegis.IsMajorityElement.is_majority_element_loop.body
  rw [if_pos hi]
  have hib : i.val < Slice.len nums := by
    have : i.val < n.val := hi
    rw [hn] at this; exact this
  rw [index_usize_eq_ok nums i hib]
  simp only [bind_ok]
  split
  · -- match case: count1 from c + 1#usize
    rw [inc_eq_ok c hc]
    simp only [bind_ok]
    rw [inc_eq_ok i hi1]
    simp only [bind_ok]
  · -- no-match case: count1 = c
    simp only [bind_ok]
    rw [inc_eq_ok i hi1]
    simp only [bind_ok]

/-- Number of occurrences of `t` in the suffix of `L` starting at index `s`. -/
def suffixCount (L : List Std.I64) (t : Std.I64) (s : ℕ) : ℕ :=
  (L.drop s).countP (· = t)

lemma suffixCount_zero (L : List Std.I64) (t : Std.I64) :
    suffixCount L t 0 = L.countP (· = t) := by
  unfold suffixCount
  rw [List.drop_zero]

/-- Recurrence: counting at `s` counts the element at `s` plus counting at `s+1`. -/
lemma suffixCount_succ (L : List Std.I64) (t : Std.I64) (s : ℕ) (h : s < L.length) :
    suffixCount L t s = (if L.getD s default = t then 1 else 0) + suffixCount L t (s + 1) := by
  unfold suffixCount
  have hdrop : L.drop s = L[s] :: L.drop (s + 1) := List.drop_eq_getElem_cons h
  have hgetD : L.getD s default = L[s]'h := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  rw [hdrop, List.countP_cons, hgetD]
  simp only [decide_eq_true_eq]
  omega

/-- `suffixCount` is bounded by the length of the suffix. -/
lemma suffixCount_drop_le (L : List Std.I64) (t : Std.I64) (s : ℕ) :
    suffixCount L t s ≤ L.length - s := by
  unfold suffixCount
  calc (L.drop s).countP (· = t) ≤ (L.drop s).length := List.countP_le_length
    _ = L.length - s := List.length_drop

/-- Characterization of the loop: starting from index `i` with count `c`, the loop
returns `c` plus the number of occurrences of `target` in `nums.val` from index `i`
onwards, provided `i ≤ n`. -/
lemma loop_char (nums : Slice Std.I64) (target : Std.I64) (n : Usize)
    (hn : n = Slice.len nums) :
    ∀ (c i : Usize), i.val ≤ n.val → c.val + (n.val - i.val) < 2 ^ UScalarTy.Usize.numBits →
      ∃ h : (c.val + suffixCount nums.val target i.val) < 2 ^ UScalarTy.Usize.numBits,
        Aegis.IsMajorityElement.is_majority_element_loop nums target n c i =
          Result.ok (⟨c.val + suffixCount nums.val target i.val, h⟩ : Usize) := by
  intro c i
  have hnlt : n.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax n
  induction m : n.val - i.val using Nat.strong_induction_on generalizing c i with
  | _ m ih =>
    intro hle hb
    by_cases hi : i.val < n.val
    · -- in bounds: one step
      have hin : i < n := by
        show i.val < n.val; exact hi
      have hib : i.val < Slice.len nums := by rw [← hn]; exact hi
      have hc : (↑c : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
      have hi1 : (↑i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
      have hbody := body_step nums target n c i hn hin hc hi1
      set c1 : Usize := if nums.val[i.val]?.getD default = target then (⟨c.val + 1, hc⟩ : Usize) else c
      set i1 : Usize := (⟨i.val + 1, hi1⟩ : Usize)
      -- value bound
      have hbound : c.val + suffixCount nums.val target i.val < 2 ^ UScalarTy.Usize.numBits := by
        have hle := suffixCount_drop_le nums.val target i.val
        have hsn : suffixCount nums.val target i.val ≤ n.val - i.val := by
          have hlen : n.val = nums.val.length := by rw [hn, Slice.len_val]
          omega
        omega
      refine ⟨hbound, ?_⟩
      -- one loop step reduces to the recursive call
      have hstep : Aegis.IsMajorityElement.is_majority_element_loop nums target n c i =
          Aegis.IsMajorityElement.is_majority_element_loop nums target n c1 i1 := by
        conv_lhs => unfold Aegis.IsMajorityElement.is_majority_element_loop Aeneas.Std.loop
        simp only [hbody, bind_ok]
        rfl
      rw [hstep]
      -- recursive application
      have hi1v : i1.val = i.val + 1 := rfl
      have hi1le : i1.val ≤ n.val := by rw [hi1v]; omega
      have hrec := ih (n.val - i1.val) (by rw [hi1v]; omega) c1 i1 rfl hi1le (by
        have hc1 : c1.val = if nums.val[i.val]?.getD default = target then c.val + 1 else c.val := by
          simp only [c1]; split_ifs <;> rfl
        rw [hc1, hi1v]
        split_ifs <;> omega)
      obtain ⟨hh, heq⟩ := hrec
      rw [heq]
      -- nat-value equality of the two counts
      have hsucc : suffixCount nums.val target i.val =
          (if nums.val[i.val]?.getD default = target then 1 else 0) +
            suffixCount nums.val target (i.val + 1) := by
        have hlen : i.val < nums.val.length := by
          have : i.val < n.val := hi
          rw [hn, Slice.len_val] at this; exact this
        have := suffixCount_succ nums.val target i.val hlen
        have hgetD : nums.val.getD i.val default = nums.val[i.val]?.getD default := by
          have h1 : nums.val[i.val]? = some (nums.val[i.val]'hlen) :=
            List.getElem?_eq_getElem hlen
          rw [List.getD_eq_getElem?_getD, h1]
        rw [hgetD] at this
        exact this
      have hc1 : c1.val = if nums.val[i.val]?.getD default = target then c.val + 1 else c.val := by
        simp only [c1]; split_ifs <;> rfl
      have hi1v2 : i1.val = i.val + 1 := rfl
      have heqval : c1.val + suffixCount nums.val target i1.val =
          c.val + suffixCount nums.val target i.val := by
        rw [hi1v2, hsucc, hc1]
        split_ifs <;> omega
      -- conclude Usize equality
      rw [uscalar_val_inj hh hbound heqval]
    · -- at or past the end: returns c
      push_neg at hi
      -- body else-branch: ok (done c), loop returns ok c
      have hbody : Aegis.IsMajorityElement.is_majority_element_loop.body nums target n c i =
          Result.ok (ControlFlow.done c) := by
        unfold Aegis.IsMajorityElement.is_majority_element_loop.body
        rw [if_neg (by show ¬ (i.val < n.val); omega)]
      have hzero : suffixCount nums.val target i.val = 0 := by
        unfold suffixCount
        have hnil : nums.val.drop i.val = [] := by
          apply List.drop_eq_nil_iff.mpr
          have hlen : n.val = nums.val.length := by rw [hn, Slice.len_val]
          omega
        rw [hnil]; simp
      have hbound : c.val + suffixCount nums.val target i.val < 2 ^ UScalarTy.Usize.numBits := by
        have hle := suffixCount_drop_le nums.val target i.val
        have hlen : n.val = nums.val.length := by rw [hn, Slice.len_val]
        omega
      refine ⟨hbound, ?_⟩
      -- one loop step: since i ≥ n, body returns done c, so loop returns ok c
      have hstep : Aegis.IsMajorityElement.is_majority_element_loop nums target n c i =
          Result.ok c := by
        conv_lhs => unfold Aegis.IsMajorityElement.is_majority_element_loop Aeneas.Std.loop
        simp only [hbody, bind_ok]
      rw [hstep]
      have hvalzero : c.val + suffixCount nums.val target i.val = c.val := by
        simp only [hzero, Nat.add_zero]
      have hclt : c.val < 2 ^ UScalarTy.Usize.numBits := by omega
      rw [uscalar_val_inj hbound hclt hvalzero]
      rfl

/-- Numeric facts about the `Usize` zero literal. -/
lemma zero_uscalar_val : ((0#usize : Usize)).val = 0 := rfl

/-- For a list and two distinct values, the two occurrence-counts together cover
at most the whole list. -/
lemma countP_two_le_length {L : List Std.I64} {t1 t2 : Std.I64} (h : t1 ≠ t2) :
    L.countP (· = t1) + L.countP (· = t2) ≤ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    by_cases h1 : x = t1
    · have h2 : ¬ (x = t2) := by rw [h1]; exact h
      rw [if_pos (by simp [h1]), if_neg (by simp [h2])]
      omega
    · by_cases h2 : x = t2
      · rw [if_neg (by simp [h1]), if_pos (by simp [h2])]; omega
      · rw [if_neg (by simp [h1]), if_neg (by simp [h2])]; omega

lemma probe_div (n : Usize) (h : n.val / 2 < 2 ^ UScalarTy.Usize.numBits) :
    (n / 2#usize : Result Usize) = Result.ok ⟨n.val / 2, h⟩ := by
  rfl

/-- The full characterization of `is_majority_element`: it computes whether the
number of occurrences of `target` in `nums.val` exceeds half the length. -/
lemma majority_char (nums : Slice Std.I64) (target : Std.I64) :
    Aegis.IsMajorityElement.is_majority_element nums target =
      Result.ok (decide ((nums.val.countP (· = target)) >
        (Slice.len nums).val / 2)) := by
  unfold Aegis.IsMajorityElement.is_majority_element
  have hnlt : (Slice.len nums).val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax _
  obtain ⟨hbound, heq⟩ := loop_char nums target (Slice.len nums) rfl 0#usize 0#usize
    (by simp) (by simpa using hnlt)
  -- simplify the loop result value
  have hzero : suffixCount nums.val target 0 = nums.val.countP (· = target) := by
    rw [suffixCount_zero]
  have hval : ((0#usize : Usize)).val + suffixCount nums.val target ((0#usize : Usize)).val =
      nums.val.countP (· = target) := by
    rw [zero_uscalar_val, Nat.zero_add, hzero]
  have hdiv : (Slice.len nums / 2#usize : Result Usize) =
      Result.ok ⟨(Slice.len nums).val / 2, by
        have := UScalar.hmax (Slice.len nums); omega⟩ := by
    exact probe_div (Slice.len nums) (by have := UScalar.hmax (Slice.len nums); omega)
  simp only []
  rw [heq, hdiv]
  simp only [bind_ok]
  congr 1
  -- reduce decide equality: Usize `>` is val comparison
  apply decide_eq_decide.mpr
  show (((0#usize : Usize)).val + suffixCount nums.val target ((0#usize : Usize)).val >
      (⟨(Slice.len nums).val / 2, by
        have := UScalar.hmax (Slice.len nums); omega⟩ : Usize).val) ↔
      (nums.val.countP (· = target) > (Slice.len nums).val / 2)
  rw [hval]
  rfl
end Dev.Count

end -- Aegis.IsMajorityElement.Count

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
    intro r1 r2 hyp1 hyp2 hr1
    -- Characterize both results via `majority_char`.
    have hc1 := Dev.Count.majority_char nums target1
    have hc2 := Dev.Count.majority_char nums target2
    rw [hyp1, hr1] at hc1
    -- hc1 : ok true = ok (decide (countP1 > len/2))
    have hgt1 : nums.val.countP (· = target1) > (Slice.len nums).val / 2 := by
      have := hc1.symm
      simpa using this
    -- Assume for contradiction r2 = true.
    by_contra hr2
    have hr2true : r2 = true := by
      cases r2 with
      | false => exact absurd hr2 (by decide)
      | true => rfl
    have hgt2 : nums.val.countP (· = target2) > (Slice.len nums).val / 2 := by
      have hc2' := Dev.Count.majority_char nums target2
      rw [hyp2, hr2true] at hc2'
      have := hc2'.symm
      simpa using this
    -- Disjoint counts bound the length.
    have hne' : target1 ≠ target2 := fun h => hne (by rw [h])
    have hdisj := Dev.Count.countP_two_le_length (L := nums.val) (t1 := target1)
      (t2 := target2) hne'
    have hlen : nums.val.length = (Slice.len nums).val := Slice.len_val nums
    omega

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
