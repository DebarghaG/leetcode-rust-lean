import Aegis.IsMajorityElement.Code.Funs

/-
Proof of `spec_3` (check-if-a-number-is-majority-element-in-a-sorted-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsMajorityElement.MajorityHelper

/-!
Helper lemmas for proving specifications of `Aegis.IsMajorityElement.is_majority_element`.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.IsMajorityElement

namespace MajorityHelper

/-- Elements of the slice as a list of integers. -/
def elems (nums : Slice Std.I64) : List ℤ := nums.val.map (fun x => x.val)

/-- Reading a slice index that is in bounds returns the element. -/
theorem index_usize_eq {nums : Slice Std.I64} {i : Std.Usize} (h : i < Slice.len nums) :
    Slice.index_usize nums i = ok nums[i] := by
  have hb : nums.val[(↑i : ℕ)]? = some (nums[i]) := by
    rw [getElem?_pos _ _ (by simpa using h)]
    rfl
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hb]

/-- The "done" case of the loop body. -/
theorem body_done {nums : Slice Std.I64} {target : Std.I64} {n c i : Std.Usize}
    (hge : ¬ i < n) :
    is_majority_element_loop.body nums target n c i = ok (ControlFlow.done c) := by
  unfold is_majority_element_loop.body
  rw [if_neg hge]

/-- The UScalar successor of an index, as a Result. -/
theorem uscalar_add_one_eq (i : Std.Usize)
    (h : (i.val + 1 : ℕ) ≤ Std.UScalar.cMax Std.UScalarTy.Usize) :
    (i + 1#usize) =
      ok (Std.UScalar.ofNat (i.val + 1) (by simpa using h)) := by
  show Std.UScalar.tryMk Std.UScalarTy.Usize (i.val + 1) = _
  unfold Std.UScalar.tryMk Std.UScalar.tryMkOpt Std.UScalar.ofNat Std.UScalar.ofNatCore
  rw [dif_pos]
  · rfl
  · show decide (_ < 2 ^ Std.UScalarTy.Usize.numBits) = true
    rw [decide_eq_true_eq]
    have hcmax : Std.UScalar.cMax Std.UScalarTy.Usize = 4294967295 := rfl
    rw [hcmax] at h
    have hbits : (32 : ℕ) ≤ Std.UScalarTy.Usize.numBits := System.Platform.le_numBits
    have h2 : (4294967296 : ℕ) ≤ 2 ^ Std.UScalarTy.Usize.numBits := by
      calc (4294967296 : ℕ) = 2 ^ 32 := by norm_num
        _ ≤ 2 ^ Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hbits
    omega

/-- The "cont" case of the loop body when the current element is not the target. -/
theorem body_cont {nums : Slice Std.I64} {target : Std.I64} {n c i : Std.Usize}
    (hlt : i < n) {v : Std.I64} (hv : Slice.index_usize nums i = ok v) (hne : v ≠ target)
    (hbound : i.val + 1 ≤ Std.UScalar.cMax Std.UScalarTy.Usize) :
    is_majority_element_loop.body nums target n c i =
      ok (ControlFlow.cont
        (c, (Std.UScalar.ofNat (i.val + 1) (by simpa using hbound)))) := by
  unfold is_majority_element_loop.body
  rw [if_pos hlt, hv]
  simp only [bind_ok, hne, if_false]
  rw [uscalar_add_one_eq i hbound]
  simp only [bind_ok]

/-- Unfolding of the loop when the body yields a `cont`. -/
theorem loop_cont (nums : Slice Std.I64) (target : Std.I64) (n c i : Std.Usize)
    (c' i' : Std.Usize)
    (hbody : is_majority_element_loop.body nums target n c i = ok (ControlFlow.cont (c', i'))) :
    is_majority_element_loop nums target n c i =
      is_majority_element_loop nums target n c' i' := by
  rw [is_majority_element_loop.eq_def, Aeneas.Std.loop]
  simp only [hbody, bind_ok]
  rfl

/-- Unfolding of the loop when the body yields a `done`. -/
theorem loop_done (nums : Slice Std.I64) (target : Std.I64) (n c i : Std.Usize)
    (hbody : is_majority_element_loop.body nums target n c i = ok (ControlFlow.done c)) :
    is_majority_element_loop nums target n c i = ok c := by
  rw [is_majority_element_loop.eq_def, Aeneas.Std.loop]
  simp only [hbody, bind_ok]

/-- If no index in `[i, n)` reads the target value, the loop returns the count unchanged. -/
theorem key (nums : Slice Std.I64) (target : Std.I64) (n : Std.Usize) (hn : n.val ≤ 1000)
    (hnlen : n ≤ Slice.len nums) :
    ∀ (k : ℕ) (c i : Std.Usize),
      i.val + k = n.val →
      (∀ i' : Std.Usize, i ≤ i' → i' < n → ∀ v, Slice.index_usize nums i' = ok v → v ≠ target) →
      is_majority_element_loop nums target n c i = ok c := by
  intro k
  induction k with
  | zero =>
    intro c i hmatch _
    -- i.val = n.val, so i ≥ n
    have hge : ¬ i < n := by
      intro hlt
      have : i.val < n.val := hlt
      omega
    exact loop_done nums target n c i (body_done hge)
  | succ k ih =>
    intro c i hmatch hno
    -- i.val < n.val
    have hlt_val : i.val < n.val := by omega
    have hlt : i < n := by exact hlt_val
    have hilt : i < Slice.len nums := lt_of_lt_of_le hlt hnlen
    -- read index i
    have hread : Slice.index_usize nums i = ok nums[i] := index_usize_eq hilt
    have hne : nums[i] ≠ target := hno i le_rfl hlt _ hread
    -- bound
    have hbound : i.val + 1 ≤ Std.UScalar.cMax Std.UScalarTy.Usize := by
      have : i.val < 1000 := by omega
      have hcmax : Std.UScalar.cMax Std.UScalarTy.Usize = 4294967295 := rfl
      omega
    rw [loop_cont nums target n c i _ _ (body_cont hlt hread hne hbound)]
    -- now goal: loop ... c (ofNat (i.val+1)) = ok c
    apply ih c (Std.UScalar.ofNat (i.val + 1) (by simpa using hbound))
    · show (i.val + 1) + k = n.val
      omega
    · intro i' hi' hin v hv
      refine hno i' ?_ hin v hv
      show i.val ≤ i'.val
      have hval : (Std.UScalar.ofNat (i.val + 1) (by simpa using hbound)).val = i.val + 1 := rfl
      have hle : (Std.UScalar.ofNat (i.val + 1) (by simpa using hbound)).val ≤ i'.val := hi'
      rw [hval] at hle
      omega

/-- The element read at an in-bounds Usize index appears in `elems nums` at the
corresponding natural index. -/
theorem elems_getElem? {nums : Slice Std.I64} {i : Std.Usize} (h : i < Slice.len nums) :
    (elems nums)[i.val]? = some (nums[i]) := by
  have hlen : i.val < (elems nums).length := by
    simpa [elems] using h
  have hval : nums.val[(↑i : ℕ)]? = some (nums[i]) := by
    rw [getElem?_pos _ _ (by simpa using h)]
    rfl
  show (nums.val.map (fun x => x.val))[i.val]? = some (nums[i])
  rw [List.getElem?_map]
  rw [show (nums.val)[(↑i : ℕ)]? = some (nums[i]) from hval]
  rfl

/-- Injectivity of the `ok` constructor for the (coinductive) `Result` type used by
the compiled function. -/
theorem ok_inj {α : Type} (a b : α) (h : (ok a : Result α) = ok b) : a = b := by
  have h1 : (ok a : Result α).match = (ok b : Result α).match := congrArg (·.match) h
  injection h1

end MajorityHelper

end Aegis.IsMajorityElement

end -- Aegis.IsMajorityElement.MajorityHelper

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
    intro r hr hrt
    by_contra hno
    -- No index reads the target value.
    have hnomatch : ∀ i' : Std.Usize, (0#usize) ≤ i' →
        i' < Slice.len nums → ∀ v, Slice.index_usize nums i' = ok v → v ≠ target := by
      intro i' _ hlt v hv
      intro hvtgt
      -- then nums[i'] = target, giving an occurrence
      have heq : nums[i'] = target := by
        have hread : Slice.index_usize nums i' = ok nums[i'] :=
          Aegis.IsMajorityElement.MajorityHelper.index_usize_eq hlt
        rw [hv] at hread
        have : v = nums[i'] :=
          Aegis.IsMajorityElement.MajorityHelper.ok_inj _ _ hread
        rw [← this, hvtgt]
      have hocc : Occurs nums target.val := by
        refine ⟨i'.val, ?_⟩
        have hlen : i'.val < (elems nums).length := by
          simpa [elems] using hlt
        have hval : nums.val[(↑i' : ℕ)]? = some (nums[i']) := by
          rw [getElem?_pos _ _ (by simpa using hlt)]; rfl
        show (elems nums)[i'.val]? = some target.val
        have helems : (elems nums)[i'.val]? = (nums.val.map (fun x => x.val))[i'.val]? := rfl
        rw [helems, List.getElem?_map, hval, heq]
        rfl
      exact hno hocc
    -- length facts
    have hnlen_le : Slice.len nums ≤ Slice.len nums := le_refl _
    have hn1000 : (Slice.len nums).val ≤ 1000 := by
      have hlen : (Slice.len nums).val = Slice.length nums := rfl
      have helems : (elems nums).length = Slice.length nums := by simp [elems]
      omega
    -- the loop returns 0
    have hloop : Aegis.IsMajorityElement.is_majority_element_loop nums target
        (Slice.len nums) (0#usize) (0#usize) = ok (0#usize) := by
      apply Aegis.IsMajorityElement.MajorityHelper.key nums target (Slice.len nums) hn1000
        hnlen_le (Slice.len nums).val (0#usize) (0#usize)
      · show (0#usize).val + (Slice.len nums).val = (Slice.len nums).val
        simp
      · exact hnomatch
    -- unfold the top-level function
    unfold Aegis.IsMajorityElement.is_majority_element at hr
    simp only [] at hr
    rw [hloop] at hr
    simp only [bind_ok] at hr
    -- n / 2 = ok v for some v
    obtain ⟨v, hv2⟩ : ∃ v : Std.Usize, (Slice.len nums) / 2#usize = ok v := by
      rw [show ((Slice.len nums) / 2#usize) =
        Std.UScalar.div (Slice.len nums) (2#usize) from rfl]
      unfold Std.UScalar.div
      rw [if_pos (by decide)]
      exact ⟨_, rfl⟩
    rw [hv2] at hr
    simp only [bind_ok] at hr
    -- hr : ok (decide (0#usize > v)) = ok r
    have hdec : decide ((0#usize) > v) = r :=
      Aegis.IsMajorityElement.MajorityHelper.ok_inj _ _ hr
    have hfalse : decide ((0#usize) > v) = false := by
      rw [decide_eq_false_iff_not]
      intro hlt
      exact absurd hlt (by simp)
    rw [hfalse] at hdec
    exact absurd hdec.symm (by simp [hrt])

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
