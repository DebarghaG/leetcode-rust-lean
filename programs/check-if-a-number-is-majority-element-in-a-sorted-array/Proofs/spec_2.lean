import Aegis.IsMajorityElement.Code.Funs

/-
Proof of `spec_2` (check-if-a-number-is-majority-element-in-a-sorted-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsMajorityElement.Loop

open Aeneas Aeneas.Std Result

namespace Aegis.IsMajorityElement

/-- Injectivity of `ok` on the (coinductive) `Result` type. -/
theorem ok_val_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  have key : ((ok a : Result α) >>= fun x => (ok x : Result α))
      = ((ok b : Result α) >>= fun x => (ok x : Result α)) := by rw [h]
  simpa using key

/-- Number of occurrences of `target` in `nums.val` at indices `[i, n)`. -/
def countSegment (nums : Slice Std.I64) (target : Std.I64) (i n : ℕ) : ℕ :=
  ((nums.val.drop i).take (n - i)).countP (fun v => decide (v = target))

/-- The `numBits` of the Usize type equals the platform word size, which is at least 32. -/
theorem usize_numBits_ge : 32 ≤ UScalarTy.Usize.numBits := by
  show 32 ≤ System.Platform.numBits
  exact System.Platform.le_numBits

/-- `2 ^ numBits` is larger than 1000, so small natural numbers never overflow. -/
theorem thousand_lt_two_pow : (2000 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
  have h := usize_numBits_ge
  calc (2000 : ℕ) < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h

/-- Index lookup in range returns the value. -/
theorem index_usize_eq (nums : Slice Std.I64) (i : Std.Usize) (hlt : i.val < nums.val.length) :
    Slice.index_usize nums i = ok (nums.val[i.val]!) := by
  unfold Aeneas.Std.Slice.index_usize
  have hge : (↑nums : List Std.I64)[i.val]? = some (nums.val[i.val]!) := by
    rw [List.getElem?_eq_getElem hlt, ← List.Inhabited_getElem_eq_getElem! _ _ hlt]
  generalize ho : (↑nums : List Std.I64)[i.val]? = o at *
  subst hge
  rfl

/-- The successor operation on `Std.Usize` in the Result monad, when there is no overflow. -/
theorem succ_eq (c : Std.Usize) (h : c.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    c + 1#usize = ok (UScalar.ofNatCore (c.val + 1) h) := by
  show UScalar.tryMk UScalarTy.Usize (c.val + 1) = _
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hb : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize (c.val + 1) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    simp only [decide_eq_true_eq]
    exact h
  simp only [hb, dif_pos]
  rfl

/-- The value of the successor. -/
theorem succ_val (c : Std.Usize) (h : c.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (UScalar.ofNatCore (c.val + 1) h).val = c.val + 1 := by
  rfl

/-- The comparison on `Std.Usize` reduces to value comparison. -/
theorem usize_lt_iff (a b : Std.Usize) : (a < b) ↔ a.val < b.val := Iff.rfl

/-- The loop unfolds one step. -/
theorem loop_unfold (nums : Slice Std.I64) (target : Std.I64) (n c i : Std.Usize) :
    is_majority_element_loop nums target n c i =
      is_majority_element_loop.body nums target n c i >>= fun r =>
        match r with
          | ControlFlow.cont x => is_majority_element_loop nums target n x.1 x.2
          | ControlFlow.done x => ok x := by
  rw [is_majority_element_loop.eq_def, Aeneas.Std.loop.eq_def]
  congr 1
  funext r
  cases r <;> rfl

/-- The successor index value as a Usize. -/
def succIdx (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) : Std.Usize :=
  UScalar.ofNatCore (i.val + 1) h

theorem succIdx_val (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (succIdx i h).val = i.val + 1 := rfl

/-- The successor count value as a Usize (when target matches). -/
def succC (c : Std.Usize) (h : c.val + 1 < 2 ^ UScalarTy.Usize.numBits) : Std.Usize :=
  UScalar.ofNatCore (c.val + 1) h

theorem succC_val (c : Std.Usize) (h : c.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (succC c h).val = c.val + 1 := rfl

/-- One iteration of the loop body when the index is in range. -/
theorem body_lt (nums : Slice Std.I64) (target : Std.I64) (n c i : Std.Usize)
    (hin : i.val < n.val) (hlt : i.val < nums.val.length)
    (hi : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) (hc : c.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    is_majority_element_loop.body nums target n c i =
      (if ((↑nums : List Std.I64)[i.val]! = target) then ok (ControlFlow.cont (succC c hc, succIdx i hi))
        else ok (ControlFlow.cont (c, succIdx i hi))) := by
  unfold Aegis.IsMajorityElement.is_majority_element_loop.body
  simp only [show (i < n) = True from by simp [usize_lt_iff, hin], if_true]
  rw [index_usize_eq nums i hlt]
  rw [succ_eq i hi]
  by_cases ht : (↑nums : List Std.I64)[i.val]! = target
  · simp only [ht, if_true, bind_ok]
    rw [succ_eq c hc]
    unfold succC succIdx
    rw [bind_ok]
  · simp only [ht, if_false, bind_ok]
    unfold succIdx
    rfl

/-- When `n ≤ i`, the segment is empty. -/
theorem countSegment_zero (nums : Slice Std.I64) (target : Std.I64) (i n : ℕ)
    (hn : n ≤ i) : countSegment nums target i n = 0 := by
  unfold countSegment
  have : n - i = 0 := by omega
  rw [this]
  simp

/-- Recurrence for the segment count. -/
theorem countSegment_succ (nums : Slice Std.I64) (target : Std.I64) (i n : ℕ)
    (hi : i < n) (hlt : i < nums.val.length) :
    countSegment nums target i n =
      (if ((↑nums : List Std.I64)[i] = target) then 1 else 0) + countSegment nums target (i + 1) n := by
  unfold countSegment
  have hd : (↑nums : List Std.I64).drop i = (↑nums : List Std.I64)[i] :: (↑nums : List Std.I64).drop (i + 1) :=
    (List.cons_getElem_drop_succ (h := hlt)).symm
  rw [hd]
  rw [List.take_cons (by omega)]
  rw [List.countP_cons]
  have he : n - i - 1 = n - (i + 1) := by omega
  rw [he]
  by_cases ht : (↑nums : List Std.I64)[i] = target <;> simp [ht] <;> ring

/-- The loop computes the total count of `target` over the whole list, starting
    from index `i`. The result Usize has value `c.val + countSegment i n`. -/
theorem loop_eq_count (nums : Slice Std.I64) (target : Std.I64) (n : Std.Usize)
    (hnlen : n.val = nums.val.length) (hlen : n.val ≤ 1000) :
    ∀ (k : ℕ) (c i : Std.Usize), (n.val - i.val = k) →
      c.val + countSegment nums target i.val n.val ≤ 1000 →
      ∃ r : Std.Usize, is_majority_element_loop nums target n c i = ok r ∧
        r.val = c.val + countSegment nums target i.val n.val := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro c i hk hbound
    by_cases hcase : i.val < n.val
    · -- in range: one step then recurse
      have hlt : i.val < nums.val.length := by omega
      have hi : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have := thousand_lt_two_pow; omega
      have hc : c.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have := thousand_lt_two_pow; omega
      have hcsucc := countSegment_succ nums target i.val n.val hcase hlt
      have hk' : n.val - (succIdx i hi).val = k - 1 := by rw [succIdx_val]; omega
      by_cases ht : (↑nums : List Std.I64)[i.val]! = target
      · -- target found: count increments, recurse with succC
        have hteq : (↑nums : List Std.I64)[i.val] = target := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at ht
          simpa using ht
        have hcs : countSegment nums target i.val n.val
            = 1 + countSegment nums target (i.val + 1) n.val := by
          rw [hcsucc]; simp [hteq]
        obtain ⟨r, hr, hrval⟩ := ih (k - 1) (by omega) (succC c hc) (succIdx i hi) hk'
          (by rw [succC_val, succIdx_val]; omega)
        refine ⟨r, ?_, ?_⟩
        · rw [loop_unfold, body_lt nums target n c i hcase hlt hi hc, if_pos ht,
            bind_tc_ok]; exact hr
        · rw [succIdx_val] at hrval; rw [hrval, succC_val, hcs]; ring
      · -- target not found: count stays c, recurse with c
        have hteq : ¬ (↑nums : List Std.I64)[i.val] = target := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at ht
          simpa using ht
        have hcs : countSegment nums target i.val n.val
            = 0 + countSegment nums target (i.val + 1) n.val := by
          rw [hcsucc]; simp [hteq]
        obtain ⟨r, hr, hrval⟩ := ih (k - 1) (by omega) c (succIdx i hi) hk' (by
          rw [succIdx_val]; omega)
        refine ⟨r, ?_, ?_⟩
        · rw [loop_unfold, body_lt nums target n c i hcase hlt hi hc, if_neg ht,
            bind_tc_ok]; exact hr
        · rw [succIdx_val] at hrval; rw [hrval, hcs]; omega
    · -- base case: i.val ≥ n.val, segment empty
      have hge : n.val ≤ i.val := by omega
      have hloop : is_majority_element_loop nums target n c i = ok c := by
        rw [loop_unfold]
        have hcond : ¬ (i < n) := by
          simp only [usize_lt_iff]; omega
        unfold Aegis.IsMajorityElement.is_majority_element_loop.body
        simp only [hcond, if_false]
        rw [bind_tc_ok]
      refine ⟨c, hloop, ?_⟩
      rw [countSegment_zero nums target i.val n.val hge]
      omega

/-- The segment count from index 0 over the whole list equals the count over
    the mapped list of values (used to connect to `occCount`). -/
theorem countSegment_zero_eq_map (nums : Slice Std.I64) (target : Std.I64) :
    countSegment nums target 0 (nums.val.length)
      = (nums.val.map (fun x => x.val)).countP (fun v => decide (v = target.val)) := by
  unfold countSegment
  simp only [Nat.sub_zero, List.drop_zero]
  rw [List.take_length, List.countP_map]
  congr 1
  funext v
  simp only [Function.comp_apply, decide_eq_decide]
  exact IScalar.val_eq_imp_iff

/-- Division of a `Std.Usize` by a literal, when there is no overflow. -/
theorem usize_div_val (n : Std.Usize) (hn : n.val < 2 ^ UScalarTy.Usize.numBits) :
    n / 2#usize = ok (UScalar.ofNatCore (n.val / 2)
      (by have h := usize_numBits_ge;
          calc n.val / 2 ≤ n.val := Nat.div_le_self _ _
            _ < 2 ^ UScalarTy.Usize.numBits := hn)) := by
  rfl

/-- Once the loop returns `ok count`, the full function returns
    `ok (decide (count > len / 2))`. -/
theorem is_majority_reduce (nums : Slice Std.I64) (target : Std.I64) (count : Std.Usize)
    (hlen : (Slice.len nums).val ≤ 1000)
    (hloop : is_majority_element_loop nums target (Slice.len nums) 0#usize 0#usize = ok count) :
    is_majority_element nums target =
      ok (decide (count.val > (Slice.len nums).val / 2)) := by
  unfold is_majority_element
  simp only []
  rw [hloop]
  simp only [bind_ok]
  have hlenbits : (Slice.len nums).val < 2 ^ UScalarTy.Usize.numBits := by
    have h := thousand_lt_two_pow; omega
  rw [usize_div_val (Slice.len nums) hlenbits]
  simp only [bind_ok]
  congr 1

end Aegis.IsMajorityElement

end -- Aegis.IsMajorityElement.Loop

/-!
# Specifications of `Aegis.IsMajorityElement.is_majority_element`

LeetCode problem `check-if-a-number-is-majority-element-in-a-sorted-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result Aegis.IsMajorityElement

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

  /-- The loop's segment count from index 0 over the whole list equals the total
    number of occurrences of `target` in `elems nums`. -/
  theorem countSegment_zero_eq_occCount (nums : Slice Std.I64) (target : Std.I64) :
      countSegment nums target 0 (nums.val.length) = occCount nums target.val := by
    unfold occCount elems
    rw [← Aegis.IsMajorityElement.countSegment_zero_eq_map]

  /-- The function returns `ok (decide (count > len/2))` once the loop returns a
    count, where `len` is the length of the list. -/
  theorem is_majority_reduce' (nums : Slice Std.I64) (target : Std.I64) (count : Std.Usize)
      (hlen : (Slice.len nums).val ≤ 1000)
      (hloop : is_majority_element_loop nums target (Slice.len nums) 0#usize 0#usize = ok count) :
      is_majority_element nums target = ok (decide (count.val > (Slice.len nums).val / 2)) :=
    Aegis.IsMajorityElement.is_majority_reduce nums target count hlen hloop

  /-- Whenever the function returns a result r, if r = true, then nums[len(nums)/2] = target, where len(nums)/2 denotes integer division (floor).
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_2 (nums : Slice Std.I64) (target : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9) :
      ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
        (elems nums)[(elems nums).length / 2]? = some target.val := by
    intro r heq hr_true
    -- abbreviations
    set L := (elems nums).length with hL
    set m := L / 2 with hm
    have hLlen : L = nums.val.length := by simp [hL, elems]
    have hnval : (Slice.len nums).val = nums.val.length := rfl
    have hLle1000 : L ≤ 1000 := hlen_le
    have hnle : (Slice.len nums).val ≤ 1000 := by rw [hnval, ← hLlen]; exact hLle1000
    -- occCount ≤ L
    have hocc_le : occCount nums target.val ≤ L := by
      have := List.countP_le_length (l := elems nums) (p := fun v => decide (v = target.val))
      unfold occCount; rw [hL]; exact this
    -- the loop returns a count
    have hcs_le : countSegment nums target 0 (Slice.len nums).val ≤ 1000 := by
      rw [hnval]
      have heq0 : countSegment nums target 0 nums.val.length = occCount nums target.val :=
        countSegment_zero_eq_occCount nums target
      rw [heq0]; omega
    obtain ⟨count, hcount_eq, hcount_val⟩ :=
      Aegis.IsMajorityElement.loop_eq_count nums target (Slice.len nums) hnval hnle
        L 0#usize 0#usize (by simp [hLlen]) (by simpa using hcs_le)
    -- function reduction
    have hred := is_majority_reduce' nums target count hnle hcount_eq
    -- combine with heq
    rw [hred] at heq
    -- r = decide (count.val > n/2)
    have hrval : r = decide (count.val > (Slice.len nums).val / 2) :=
      ok_val_inj heq.symm
    -- count.val = occCount
    have hcount_occ : count.val = occCount nums target.val := by
      rw [hcount_val, hnval]
      have h0 : ((0#usize : Std.Usize).val) = 0 := by simp
      rw [h0]
      have heq0 : countSegment nums target 0 nums.val.length = occCount nums target.val :=
        countSegment_zero_eq_occCount nums target
      rw [heq0, Nat.zero_add]
    -- n.val / 2 = m
    have hnm : (Slice.len nums).val / 2 = m := by rw [hnval, ← hLlen]
    -- from r = true: count.val > m
    have hgt : count.val > m := by
      rw [hnm] at hrval
      rw [hr_true] at hrval
      simpa using hrval
    -- now count.val > m = L/2.  Suppose middle element ≠ target; derive contradiction
    by_contra hcon
    -- m < (elems nums).length
    have hmidxE : m < (elems nums).length := by
      rw [← hL]; omega
    -- middle value
    have hmid : (elems nums)[m]? = some ((elems nums)[m]) :=
      List.getElem?_eq_getElem hmidxE
    set vm := (elems nums)[m] with hvm
    have hvmne : vm ≠ target.val := by
      intro h; apply hcon; rw [hmid, h]
    -- occCount splits over take(m+1) and drop(m+1)
    have hsplit : occCount nums target.val =
        ((elems nums).take (m + 1)).countP (fun v => decide (v = target.val)) +
        ((elems nums).drop (m + 1)).countP (fun v => decide (v = target.val)) := by
      unfold occCount
      conv_lhs => rw [← List.take_append_drop (m + 1) (elems nums)]
      rw [List.countP_append]
    rcases lt_or_gt_of_ne hvmne with hlt | hgt
    · -- middle value < target: no occurrence in take(m+1)
      have hzero : ((elems nums).take (m + 1)).countP (fun v => decide (v = target.val)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        rw [List.mem_take_iff_getElem] at hx
        obtain ⟨i, hi, hxi⟩ := hx
        have him : i ≤ m := by omega
        have hilt : i < (elems nums).length := by omega
        have hval : (elems nums)[i]? = some ((elems nums)[i]) :=
          List.getElem?_eq_getElem hilt
        have hle : (elems nums)[i] ≤ vm := by
          have := hsorted i m ((elems nums)[i]) vm him hval hmid
          simpa [hvm] using this
        have hxlt : x < target.val := by
          have hh : (elems nums)[i] < target.val := lt_of_le_of_lt hle hlt
          rw [hxi] at hh; simpa using hh
        simp only [decide_eq_true_eq]
        intro hxe; rw [hxe] at hxlt; exact lt_irrefl _ hxlt
      have hbound : occCount nums target.val ≤ ((elems nums).drop (m + 1)).length := by
        rw [hsplit, hzero, Nat.zero_add]
        exact List.countP_le_length
      have hlen : ((elems nums).drop (m + 1)).length = L - (m + 1) := by
        rw [List.length_drop]
      rw [hlen] at hbound
      have : count.val ≤ m := by rw [hcount_occ]; omega
      omega
    · -- middle value > target: no occurrence in drop m = indices ≥ m
      have hzero2 : ((elems nums).drop m).countP (fun v => decide (v = target.val)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        rw [List.mem_drop_iff_getElem] at hx
        obtain ⟨i, hi, hxi⟩ := hx
        have hmi : m ≤ m + i := by omega
        have hilt : m + i < (elems nums).length := by omega
        have hval : (elems nums)[m + i]? = some ((elems nums)[m + i]) :=
          List.getElem?_eq_getElem hilt
        have hle : vm ≤ (elems nums)[m + i] := by
          have := hsorted m (m + i) vm ((elems nums)[m + i]) hmi hmid hval
          simpa [hvm] using this
        have hxgt : target.val < x := by
          have hh : target.val < (elems nums)[m + i] := lt_of_lt_of_le hgt hle
          rw [hxi] at hh; simpa using hh
        simp only [decide_eq_true_eq]
        intro hxe; rw [hxe] at hxgt; exact lt_irrefl _ hxgt
      have hsplit2 : occCount nums target.val =
          ((elems nums).take m).countP (fun v => decide (v = target.val)) +
          ((elems nums).drop m).countP (fun v => decide (v = target.val)) := by
        unfold occCount
        conv_lhs => rw [← List.take_append_drop m (elems nums)]
        rw [List.countP_append]
      have hbound : occCount nums target.val ≤ ((elems nums).take m).length := by
        rw [hsplit2, hzero2, Nat.add_zero]
        exact List.countP_le_length
      have hlen : ((elems nums).take m).length = m := by
        rw [List.length_take, min_eq_left (by omega)]
      rw [hlen] at hbound
      have : count.val ≤ m := by rw [hcount_occ]; omega
      omega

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
