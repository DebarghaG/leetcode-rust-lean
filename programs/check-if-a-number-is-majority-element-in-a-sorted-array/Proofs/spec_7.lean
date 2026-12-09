import Aegis.IsMajorityElement.Code.Funs
import Aeneas

/-
Proof of `spec_7` (check-if-a-number-is-majority-element-in-a-sorted-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsMajorityElement.MajorityLoop

/-!
# Loop semantics for `is_majority_element_loop`

We establish a one-step unfolding equation for the Aeneas `loop` used in
`is_majority_element_loop`, characterise its result as a count of the number of
indices `j` with `i ≤ j < n` and `nums[j] = target`, and provide a bridge
relating `Slice.index_usize` to the value at an index.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.IsMajorityElement

namespace Aegis.IsMajorityElement

set_option maxRecDepth 4000

/-- `tryMk` on `UScalar` produces `ok` when the value is in range. -/
theorem uscalar_mk_val (x : ℕ) (hb : x < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.tryMk UScalarTy.Usize x = ok ⟨x, hb⟩ := by
  unfold UScalar.tryMk UScalar.tryMkOpt
  have hcond : UScalar.check_bounds UScalarTy.Usize x = true := by
    simp only [UScalar.check_bounds, decide_eq_true_eq]; exact hb
  rw [dif_pos hcond]
  rfl

/-- Value of adding two in-range `UScalar`s. -/
theorem uscalar_add_val (a b : Std.Usize)
    (hb : (a:ℕ) + (b:ℕ) < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.add a b = ok ⟨(a:ℕ) + (b:ℕ), hb⟩ := by
  unfold UScalar.add
  exact uscalar_mk_val _ hb

/-- Numbers up to `1000` are in range for a `UScalar`. -/
theorem small_lt (x : ℕ) (hx : x ≤ 1000) :
    x < 2 ^ UScalarTy.Usize.numBits := by
  have h16 : 16 ≤ System.Platform.numBits := System.Platform.sixteen_le_numBits
  have : (2:ℕ)^16 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h16
  calc x ≤ 1000 := hx
    _ < 2^16 := by norm_num
    _ ≤ _ := this

/-- Value of `i + 1#usize` for an in-range `UScalar`. -/
theorem uscalar_one_add (i : Std.Usize) (h : (i:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    i + 1#usize = ok ⟨(i:ℕ) + 1, h⟩ := by
  exact uscalar_add_val i (1#usize) (by simpa using h)

/-- One-step unfolding of the majority-element loop. -/
theorem is_majority_element_loop_step (nums : Slice Std.I64) (target : Std.I64)
    (n count i : Std.Usize) :
    is_majority_element_loop nums target n count i =
      (is_majority_element_loop.body nums target n count i >>= fun r =>
          match r with
          | cont x => is_majority_element_loop nums target n x.1 x.2
          | done x => ok x) := by
  conv_lhs => unfold is_majority_element_loop Aeneas.Std.loop
  simp only []
  congr 1
  funext r
  cases r <;> rfl

/-- Bridge: `index_usize nums i` returns the value `nums.val[i]!` when the index
is in bounds. -/
theorem index_usize_eq (nums : Slice Std.I64) (i : Std.Usize) (h : (i : ℕ) < nums.leng) :
    Slice.index_usize nums i = ok (nums.val[(i : ℕ)]!) := by
  have hlen : (↑nums : List Std.I64).length = nums.leng :=
    Data.ListN.ListN_length nums.list
  unfold Aeneas.Std.Slice.index_usize
  cases h2 : nums[(i : ℕ)]? with
  | none =>
      rw [Slice.getElem?_Nat_eq, List.getElem?_eq_getElem (by rw [hlen]; exact h)] at h2
      exact absurd h2 (by simp)
  | some x =>
      rw [Slice.getElem?_Nat_eq, List.getElem?_eq_getElem (by rw [hlen]; exact h)] at h2
      simp only [Option.some.injEq] at h2
      show ok x = ok (nums.val[(i : ℕ)]!)
      congr 1
      rw [getElem!_pos _ _ (by rw [hlen]; exact h)]
      exact h2.symm

/-- The count function the loop computes: number of indices `j` with
`i ≤ j < i + m` and `nums.val[j]! = target`. -/
def loopCount (nums : Slice Std.I64) (target : Std.I64) (i m : ℕ) : ℕ :=
  match m with
  | 0 => 0
  | m + 1 =>
      (if decide ((i < nums.leng) ∧ nums.val[i]! = target) then 1 else 0) +
        loopCount nums target (i + 1) m

/-- `loopCount` is bounded by the number of iterations. -/
theorem loopCount_le (nums : Slice Std.I64) (target : Std.I64) (i m : ℕ) :
    loopCount nums target i m ≤ m := by
  induction m generalizing i with
  | zero => simp [loopCount]
  | succ m ih =>
      show (if decide ((i < nums.leng) ∧ nums.val[i]! = target) then 1 else 0) +
          loopCount nums target (i + 1) m ≤ m + 1
      have := ih (i+1)
      split <;> omega

/-- Characterization of the loop result by induction on the remaining number of
iterations `m`.  The loop starting at index `i` with accumulator `count`, running
for `m` steps until it reaches index `n` (where `(i:ℕ) + m = (n:ℕ)`), returns
`count + loopCount nums target i m`. -/
theorem loop_char (nums : Slice Std.I64) (target : Std.I64)
    (n count i : Std.Usize) (m : ℕ) (hni : (i:ℕ) + m = (n:ℕ))
    (hbnd : (count:ℕ) + m ≤ nums.leng) (hlen : nums.leng ≤ 1000)
    (hnlen : (n:ℕ) = nums.leng) :
    is_majority_element_loop nums target n count i =
      ok ⟨(count:ℕ) + loopCount nums target (i:ℕ) m, by
        have h1 := loopCount_le nums target (i:ℕ) m
        have h2 : (count:ℕ) + loopCount nums target (i:ℕ) m ≤ 1000 := by omega
        exact small_lt _ h2⟩ := by
  induction m generalizing count i with
  | zero =>
      -- i = n, loop terminates immediately
      have hin : ¬ (i < n) := by
        rw [UScalar.lt_equiv]; simp only [Nat.add_zero] at hni ⊢
        omega
      have hstep := is_majority_element_loop_step nums target n count i
      have hbody : is_majority_element_loop.body nums target n count i = ok (done count) := by
        unfold is_majority_element_loop.body
        rw [if_neg hin]
      rw [hstep, hbody]
      rw [bind_tc_ok]
      simp only [loopCount]
      congr 1
  | succ m ih =>
      -- i < n
      have hin : (i : Std.Usize) < n := by
        rw [UScalar.lt_equiv]
        omega
      -- index in bounds
      have hib : (i:ℕ) < nums.leng := by omega
      have hstep := is_majority_element_loop_step nums target n count i
      have hi1 : (i:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have := small_lt ((i:ℕ) + 1) (by omega); exact this
      have hc1 : (count:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have := small_lt ((count:ℕ) + 1) (by omega); exact this
      have hiadd : UScalar.add i (1#usize) = ok ⟨(i:ℕ) + 1, hi1⟩ := by
        simpa using uscalar_add_val i (1#usize) hi1
      have hcadd : UScalar.add count (1#usize) = ok ⟨(count:ℕ) + 1, hc1⟩ := by
        simpa using uscalar_add_val count (1#usize) hc1
      -- compute the body, splitting on the condition
      by_cases htarget : nums.val[(i:ℕ)]! = target
      · -- count increments
        have hbody : is_majority_element_loop.body nums target n count i =
            ok (cont ((⟨(count:ℕ) + 1, hc1⟩ : Std.Usize), (⟨(i:ℕ) + 1, hi1⟩ : Std.Usize))) := by
          unfold is_majority_element_loop.body
          rw [if_pos hin, index_usize_eq nums i hib, bind_ok]
          rw [if_pos htarget, uscalar_one_add count hc1, bind_ok, uscalar_one_add i hi1, bind_ok]
        rw [hstep, hbody, bind_tc_ok]
        show is_majority_element_loop nums target n _ _ = _
        have hih := ih (⟨(count:ℕ) + 1, hc1⟩ : Std.Usize)
          (⟨(i:ℕ) + 1, hi1⟩ : Std.Usize) (by show (i:ℕ)+1+m = (n:ℕ); omega) (by
            show (count:ℕ)+1+m ≤ nums.leng; omega)
        rw [hih]
        congr 1
        apply UScalar.val_eq_imp_iff.mpr
        show (count:ℕ) + 1 + loopCount nums target ((i:ℕ)+1) m =
          (count:ℕ) + loopCount nums target (i:ℕ) (m+1)
        simp only [loopCount, decide_eq_true_eq]
        rw [if_pos ⟨hib, htarget⟩]
        omega
      · -- count stays
        have hbody : is_majority_element_loop.body nums target n count i =
            ok (cont (count, (⟨(i:ℕ) + 1, hi1⟩ : Std.Usize))) := by
          unfold is_majority_element_loop.body
          rw [if_pos hin, index_usize_eq nums i hib]
          rw [bind_ok, if_neg htarget, bind_ok, uscalar_one_add i hi1, bind_ok]
        rw [hstep, hbody, bind_tc_ok]
        show is_majority_element_loop nums target n _ _ = _
        have hih := ih count (⟨(i:ℕ) + 1, hi1⟩ : Std.Usize) (by show (i:ℕ)+1+m = (n:ℕ); omega) (by
          show (count:ℕ)+m ≤ nums.leng; omega)
        rw [hih]
        congr 1
        apply UScalar.val_eq_imp_iff.mpr
        show (count:ℕ) + loopCount nums target ((i:ℕ)+1) m =
          (count:ℕ) + loopCount nums target (i:ℕ) (m+1)
        simp only [loopCount, decide_eq_true_eq]
        rw [if_neg (fun h => htarget h.2)]
        omega

/-- `loopCount` as a count over a range of indices. -/
theorem loopCount_eq_range_countP (nums : Slice Std.I64) (target : Std.I64) (i m : ℕ)
    (hbnd : i + m ≤ nums.leng) :
    loopCount nums target i m =
      (List.range m).countP (fun j => decide (nums.val[i + j]! = target)) := by
  induction m generalizing i with
  | zero => simp [loopCount]
  | succ m ih =>
      have hib : i < nums.leng := by omega
      show (if decide ((i < nums.leng) ∧ nums.val[i]! = target) then 1 else 0) +
          loopCount nums target (i + 1) m = _
      rw [ih (i + 1) (by omega)]
      rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
      have hbody : List.countP (fun j => decide (nums.val[i + 1 + j]! = target)) (List.range m) =
          List.countP ((fun j => decide (nums.val[i + j]! = target)) ∘ Nat.succ) (List.range m) := by
        congr 1
        funext j
        simp only [Function.comp_apply]
        have hidx : i + 1 + j = i + Nat.succ j := by omega
        rw [hidx]
      have hhead : decide ((i < nums.leng) ∧ nums.val[i]! = target) =
          decide (nums.val[i + 0]! = target) := by
        apply Bool.decide_congr
        rw [Nat.add_zero]
        exact ⟨fun h => h.2, fun h => ⟨hib, h⟩⟩
      rw [hbody, hhead]
      ring

/-- A list's `countP` equals the count over its index range. -/
theorem countP_eq_range_countP {α : Type*} [Inhabited α] (l : List α) (p : α → Bool) :
    l.countP p = (List.range l.length).countP (fun i => p l[i]!) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.countP_cons]
      rw [List.length_cons, List.range_succ_eq_map, List.countP_cons]
      rw [List.countP_map]
      have hfun : ((fun i => p (a :: t)[i]!) ∘ Nat.succ) = (fun i => p t[i]!) := by
        funext j
        simp only [Function.comp_apply, List.getElem!_cons_succ]
      have hbody : List.countP ((fun i => p (a :: t)[i]!) ∘ Nat.succ) (List.range t.length) =
          List.countP p t := by
        rw [hfun, ih]
      have hhead : p (a :: t)[0]! = p a := by
        rw [List.getElem!_cons_zero]
      rw [hbody, hhead]

/-- The loop count at offset `0` with `m = nums.leng` equals the occurrence count of
`target` among the slice's underlying list. -/
theorem loopCount_zero_eq_valCountP (nums : Slice Std.I64) (target : Std.I64) :
    loopCount nums target 0 nums.leng =
      nums.val.countP (fun x => decide (x.val = target.val)) := by
  rw [loopCount_eq_range_countP nums target 0 nums.leng (by omega)]
  have hlen : (↑nums : List Std.I64).length = nums.leng :=
    Data.ListN.ListN_length nums.list
  show (List.range nums.leng).countP (fun j => decide (nums.val[0 + j]! = target)) = _
  have key := countP_eq_range_countP nums.val
    (fun x => decide (x.val = target.val))
  rw [hlen] at key
  rw [key]
  congr 1
  funext j
  simp only [Nat.zero_add]
  apply Bool.decide_congr
  exact IScalar.val_eq_imp_iff

/-- Division on `Std.Usize` in the Result monad always succeeds, yielding the
quotient of the underlying naturals. -/
theorem usize_div_eval (a : Std.Usize) (hb : a.val / 2 < 2 ^ UScalarTy.Usize.numBits) :
    a / 2#usize = ok ⟨a.val / 2, hb⟩ := rfl

/-- Full evaluation of `is_majority_element` under the length bound.  When
`nums.leng ≤ 1000`, the function returns `ok (b > n/2)` where `b` is the number
of indices equal to `target`, i.e. `loopCount nums target 0 nums.leng`. -/
theorem is_majority_element_eval (nums : Slice Std.I64) (target : Std.I64)
    (hlen : nums.leng ≤ 1000) :
    is_majority_element nums target =
      ok (decide (loopCount nums target 0 nums.leng > (Slice.len nums).val / 2)) := by
  have hlenNat : (Slice.len nums : ℕ) = nums.leng := by
    simp only [Slice.len]
    exact Data.ListN.ListN_length nums.list
  have hloop := loop_char nums target (Slice.len nums) (0#usize : Std.Usize) (0#usize : Std.Usize) nums.leng
    (by show ((0#usize : Std.Usize):ℕ) + nums.leng = (Slice.len nums : ℕ); simp [hlenNat])
    (by show ((0#usize : Std.Usize):ℕ) + nums.leng ≤ nums.leng; simp [hlenNat])
    hlen hlenNat
  simp only [is_majority_element]
  rw [hloop]
  rw [bind_ok]
  rw [usize_div_eval (Slice.len nums) (small_lt _ (by omega))]
  rw [bind_ok]
  congr 1
  apply Bool.decide_congr
  refine UScalar.lt_equiv _ _ |>.trans ?_
  show (Slice.len nums).val / 2 < 0 + loopCount nums target 0 nums.leng ↔
    loopCount nums target 0 nums.leng > (Slice.len nums).val / 2
  rw [Nat.zero_add, gt_iff_lt]

/-- If two boolean predicates never both hold on a list element, the sum of the
numbers of elements satisfying each is bounded by the length. -/
theorem countP_add_countP_le_length {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ w, p w = true → q w = false) :
    l.countP p + l.countP q ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.countP_cons, List.countP_cons, List.length_cons]
      have hsub := ih
      by_cases hp : p a = true
      · have hq : q a = false := h a hp
        simp only [hp, hq, if_true, if_false, Bool.false_eq_true]
        omega
      · simp only [Bool.not_eq_true] at hp
        by_cases hq : q a = true
        · simp only [hp, Bool.false_eq_true, ite_false, hq, if_true]
          omega
        · simp only [Bool.not_eq_true] at hq
          simp only [hp, Bool.false_eq_true, ite_false, hq, if_false]
          omega

end Aegis.IsMajorityElement

end -- Aegis.IsMajorityElement.MajorityLoop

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
    intro r hrr hrtrue v hv
    -- length relation: (elems nums).length = nums.leng
    have hlenEq : (elems nums).length = nums.leng := by
      have h1 : (elems nums).length = Slice.length nums := by simp [elems]
      rw [h1]
      exact Data.ListN.ListN_length nums.list
    have hlen : nums.leng ≤ 1000 := by omega
    -- evaluation of the function
    have heval := Aegis.IsMajorityElement.is_majority_element_eval nums target hlen
    rw [heval] at hrr
    -- extract the boolean decision
    have hdec : decide (Aegis.IsMajorityElement.loopCount nums target 0 nums.leng >
        (Slice.len nums).val / 2) = r := by
      have h := hrr
      simp only [Result.ok.injEq] at h
      exact h
    have hgt : Aegis.IsMajorityElement.loopCount nums target 0 nums.leng >
        (Slice.len nums).val / 2 := by
      have hd : decide (Aegis.IsMajorityElement.loopCount nums target 0 nums.leng >
          (Slice.len nums).val / 2) = true := by rw [hdec]; exact hrtrue
      simpa using hd
    have hlenNat : (Slice.len nums : ℕ) = nums.leng := by
      simp only [Slice.len]
      exact Data.ListN.ListN_length nums.list
    -- connect occCount target to loopCount
    have hocc_target : occCount nums target.val =
        Aegis.IsMajorityElement.loopCount nums target 0 nums.leng := by
      rw [Aegis.IsMajorityElement.loopCount_zero_eq_valCountP]
      show (nums.val.map (fun x => x.val)).countP (fun w => decide (w = target.val)) = _
      rw [List.countP_map]; rfl
    -- connect occCount v to countP on elems
    have hocc_v : occCount nums v = (elems nums).countP (fun w => decide (w = v)) := rfl
    have hocc_t : occCount nums target.val =
        (elems nums).countP (fun w => decide (w = target.val)) := rfl
    -- disjointness of the two predicates
    have hdisj : ∀ w : ℤ, (decide (w = v) = true) → (decide (w = target.val) = false) := by
      intro w hw
      have hwv : w = v := by simpa using hw
      subst hwv
      rw [decide_eq_false_iff_not]
      exact hv
    have hbound := Aegis.IsMajorityElement.countP_add_countP_le_length (elems nums)
      (fun w => decide (w = v)) (fun w => decide (w = target.val)) hdisj
    -- combine everything with omega
    show (elems nums).countP (fun w => decide (w = v)) <
      (elems nums).countP (fun w => decide (w = target.val))
    have hlen2 : 2 * Aegis.IsMajorityElement.loopCount nums target 0 nums.leng >
        (elems nums).length := by
      omega
    omega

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
