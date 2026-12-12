import Aegis.IsMajorityElement.Code.Funs

/-
Proof of `spec_4` (check-if-a-number-is-majority-element-in-a-sorted-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsMajorityElement.Code.MajorityLoop

/-!
Helper lemmas for reasoning about the Aeneas `is_majority_element` loop.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.MajorityLoop

/-- Natural-number value of a `Std.Usize` built without a bounds check. -/
def Uv (n : ℕ) : Std.Usize := UScalar.mk (BitVec.ofNat _ n)

theorem Uv_val_lt (n : ℕ) (h : n < 2 ^ System.Platform.numBits) :
    (Uv n).val = n := by
  show (BitVec.ofNat System.Platform.numBits n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Addition in the Result monad succeeds when there is no overflow. -/
theorem uscalar_add_eq_ok (a b : Std.Usize)
    (h : a.val + b.val < 2 ^ System.Platform.numBits) :
    UScalar.add a b
      = ok (UScalar.ofNatCore (a.val + b.val) (by simpa using h)) := by
  rw [Aeneas.Std.UScalar.add, Aeneas.Std.UScalar.tryMk]
  unfold Aeneas.Std.UScalar.tryMkOpt Aeneas.Std.UScalar.check_bounds
  have hcond : decide ((↑a : ℕ) + (↑b : ℕ) < 2 ^ UScalarTy.Usize.numBits) = true := by
    rw [decide_eq_true_eq]; exact h
  rw [dif_pos hcond]
  rfl

theorem lt_iff_val (a b : Std.Usize) : a < b ↔ a.val < b.val := by
  rw [UScalar.lt_equiv]

theorem eq_iff_val (a b : Std.Usize) : a = b ↔ a.val = b.val := by
  rw [UScalar.val_eq_imp_iff]

/-- Counting indices `j < l.length` whose entry equals `a` gives the number of occurrences of `a`. -/
theorem countP_range_getElem? {α : Type*} [DecidableEq α] (l : List α) (a : α) :
      (List.range l.length).countP (fun j => decide (l[j]? = some a)) = l.countP (· = a) := by
  induction l with
  | nil => simp
  | @cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map,
      List.countP_cons]
    have h0 : (x :: xs)[0]? = some x := by simp
    rw [h0]
    have hsucc : ∀ j, (x :: xs)[Nat.succ j]? = xs[j]? := fun j => List.getElem?_cons_succ
    simp only [Function.comp_def, hsucc]
    rw [ih]
    congr 1
    by_cases hx : x = a <;> simp [hx]

/-- Auxiliary count of indices `j` in `[i, n)` whose entry equals `target`. -/
def idxCount (nums : Slice Std.I64) (target : Std.I64) (n i : ℕ) : ℕ :=
  ((List.range n).drop i).countP (fun j => decide (nums[j]? = some target))

theorem idxCount_succ (nums : Slice Std.I64) (target : Std.I64) (n i : ℕ)
      (hi : i < n) :
      idxCount nums target n i
        = (if decide (nums[i]? = some target) = true then 1 else 0)
            + idxCount nums target n (i + 1) := by
  unfold idxCount
  have hcons : (List.range n).drop i = i :: (List.range n).drop (i + 1) := by
    have h1 : (List.range n).take i ++ (List.range n).drop i = List.range n :=
      List.take_append_drop _ _
    have h2 : (List.range n).take (i + 1) ++ (List.range n).drop (i + 1) = List.range n :=
      List.take_append_drop _ _
    have hti : (List.range n).take i = List.range i := by
      rw [List.take_range, Nat.min_eq_left (le_of_lt hi)]
    have hti1 : (List.range n).take (i + 1) = List.range (i + 1) := by
      rw [List.take_range, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
    have hrange : List.range (i + 1) = List.range i ++ [i] := by
      rw [List.range_succ]
    rw [hti1, hrange] at h2
    rw [hti] at h1
    have hcancel : List.range i ++ (List.range n).drop i
         = List.range i ++ ([i] ++ (List.range n).drop (i + 1)) := by
      rw [← List.append_assoc]; exact h1.trans h2.symm
    exact List.append_cancel_left hcancel
  rw [hcons, List.countP_cons, Nat.add_comm]

theorem idxCount_self (nums : Slice Std.I64) (target : Std.I64) (n : ℕ) :
      idxCount nums target n n = 0 := by
  unfold idxCount
  rw [List.drop_eq_nil_of_le (by simp)]
  simp

theorem elems_length_eq (nums : Slice Std.I64) :
    (nums.val : List Std.I64).length = nums.leng := by
  unfold Aeneas.Std.Slice.val
  exact Data.ListN.ListN_length nums.list

/-- When `i < length`, the `Usize` index lookup succeeds and returns the element. -/
theorem index_usize_eq_ok (nums : Slice Std.I64) (i : ℕ) (hi : i < 2 ^ System.Platform.numBits)
    (h : i < nums.leng) :
    Slice.index_usize nums (Uv i)
      = ok ((nums.val : List Std.I64)[i]'(by rw [elems_length_eq]; exact h)) := by
  unfold Aeneas.Std.Slice.index_usize
  have hval : (Uv i).val = i := Uv_val_lt i hi
  have hget : nums[(Uv i)]? = some ((nums.val : List Std.I64)[i]'(by rw [elems_length_eq]; exact h)) := by
    have hbase : nums[(Uv i)]? = (nums.val : List Std.I64)[(Uv i).val]? := rfl
    rw [hbase, hval]
    exact List.getElem?_eq_getElem (by rw [elems_length_eq]; exact h)
  rw [hget]

/-- Relate the slice index-lookup to the underlying mapped list. -/
theorem getElem_some_iff' (nums : Slice Std.I64) (j : ℕ) (t : Std.I64) :
      nums[j]? = some t
        ↔ ((nums.val : List Std.I64).map (fun x => x.val))[j]? = some t.val := by
  rw [List.getElem?_map]
  cases o : (nums.val : List Std.I64)[j]? with
  | none => simp
  | some x =>
    simp only [Option.map_some]
    constructor
    · intro h; injection h with h; rw [h]
    · intro h
      have hv : x.val = t.val := Option.some.inj h
      have : x = t := IScalar.val_eq_imp x t hv ▸ rfl
      rw [this]

/-- The loop computes the count of indices in `[i, n)` equal to `target`, added to `c`. -/
theorem loop_spec (nums : Slice Std.I64) (target : Std.I64) (n : ℕ)
    (hn : n < 2 ^ System.Platform.numBits - 1) (hn_len : n = nums.leng) :
    ∀ (c i : ℕ), i ≤ n → c ≤ n → c + idxCount nums target n i ≤ n →
      Aegis.IsMajorityElement.is_majority_element_loop nums target (Uv n) (Uv c) (Uv i)
        = ok (Uv (c + idxCount nums target n i)) := by
  intro c i
  induction h : n - i using Nat.strong_induction_on generalizing c i with
  | _ d IH =>
    intro hin hcn hbound
    rcases eq_or_lt_of_le hin with heq | hlt
    · -- base case i = n
      subst heq
      rw [Aegis.IsMajorityElement.is_majority_element_loop, Aeneas.Std.loop.eq_1]
      have hfalse : ¬ (Uv i < Uv i) := fun h => lt_irrefl _ h
      rw [idxCount_self, Nat.add_zero]
      unfold Aegis.IsMajorityElement.is_majority_element_loop.body
      simp only [if_neg hfalse, bind_ok]
    · -- step case i < n
      rw [Aegis.IsMajorityElement.is_majority_element_loop, Aeneas.Std.loop.eq_1]
      unfold Aegis.IsMajorityElement.is_majority_element_loop.body
      have hcond : Uv i < Uv n := by
        rw [lt_iff_val, Uv_val_lt (n := n) (by omega), Uv_val_lt (n := i) (by omega)]; exact hlt
      simp only [if_pos hcond]
      rw [index_usize_eq_ok nums i (by omega) (hn_len ▸ hlt)]
      simp only [bind_ok]
      have hc : (Uv c).val = c := Uv_val_lt c (by omega)
      have hi : (Uv i).val = i := Uv_val_lt i (by omega)
      have hi1 : (1#usize).val = 1 := by decide
      have hcc : (Uv (c + 1)).val = c + 1 := Uv_val_lt (c + 1) (by omega)
      have hci : (Uv (i + 1)).val = i + 1 := Uv_val_lt (i + 1) (by omega)
      have hadd1 : (Uv c + 1#usize : Result Std.Usize) = ok (Uv (c + 1)) := by
        show UScalar.add (Uv c) (1#usize) = ok (Uv (c + 1))
        rw [uscalar_add_eq_ok (Uv c) (1#usize) (by rw [hc, hi1]; omega), Result.ok.injEq,
          eq_iff_val, UScalar.ofNatCore_val_eq, hc, hi1, hcc]
      have hadd2 : (Uv i + 1#usize : Result Std.Usize) = ok (Uv (i + 1)) := by
        show UScalar.add (Uv i) (1#usize) = ok (Uv (i + 1))
        rw [uscalar_add_eq_ok (Uv i) (1#usize) (by rw [hi, hi1]; omega), Result.ok.injEq,
          eq_iff_val, UScalar.ofNatCore_val_eq, hi, hi1, hci]
      by_cases ht : ((nums.val : List Std.I64)[i]'(by rw [elems_length_eq]; exact hn_len ▸ hlt)) = target
      · -- target found at index i
        simp only [if_pos ht]
        rw [hadd1, hadd2]
        simp only [bind_ok]
        -- the index-lookup condition is true
        have hget : nums[i]? = some target := by
          rw [getElem_some_iff', List.getElem?_eq_getElem (by rw [List.length_map, elems_length_eq]; exact hn_len ▸ hlt),
            Option.some.injEq, List.getElem_map]
          show ((nums.val : List Std.I64)[i]'(by rw [elems_length_eq]; exact hn_len ▸ hlt)).val = target.val
          rw [show ((nums.val : List Std.I64)[i]'(by rw [elems_length_eq]; exact hn_len ▸ hlt)) = target from ht]
        have hcondtrue : decide (nums[i]? = some target) = true := by
          rw [decide_eq_true_eq]; exact hget
        have hidxv : idxCount nums target n i = 1 + idxCount nums target n (i + 1) := by
          rw [idxCount_succ nums target n i hlt, if_pos hcondtrue]
        have hbound2 : c + 1 + idxCount nums target n (i + 1) ≤ n := by omega
        have hloop := IH (n - (i + 1)) (by omega) (c + 1) (i + 1) rfl (by omega) (by omega) hbound2
        change Aegis.IsMajorityElement.is_majority_element_loop nums target (Uv n) (Uv (c + 1)) (Uv (i + 1)) = _
        rw [hloop]
        rw [idxCount_succ nums target n i hlt, if_pos hcondtrue]
        congr 2
        omega
      · -- not target
        have hget : ¬ (nums[i]? = some target) := by
          rw [getElem_some_iff']
          intro hbad
          rw [List.getElem?_eq_getElem (by rw [List.length_map, elems_length_eq]; exact hn_len ▸ hlt)] at hbad
          rw [Option.some.injEq, List.getElem_map] at hbad
          exact ht (by
            show ((nums.val : List Std.I64)[i]'(by rw [elems_length_eq]; exact hn_len ▸ hlt)) = target
            exact congrArg (fun z : Std.I64 => z) (by
              have := hbad
              exact IScalar.val_eq_imp _ _ this ▸ rfl))
        have hcondfalse : decide (nums[i]? = some target) = false := by
          rw [decide_eq_false_iff_not]; exact hget
        rw [if_neg ht, hadd2]
        simp only [bind_ok]
        have hidxv : idxCount nums target n i = 0 + idxCount nums target n (i + 1) := by
          rw [idxCount_succ nums target n i hlt, if_neg (by rw [hcondfalse]; decide)]
        have hbound2 : c + idxCount nums target n (i + 1) ≤ n := by omega
        have hloop' := IH (n - (i + 1)) (by omega) c (i + 1) rfl (by omega) (by omega) hbound2
        change Aegis.IsMajorityElement.is_majority_element_loop nums target (Uv n) (Uv c) (Uv (i + 1)) = _
        rw [hloop']
        rw [idxCount_succ nums target n i hlt, if_neg (by rw [hcondfalse]; decide)]
        congr 2
        omega

/-- The division of a `Usize` scalar by `2` succeeds and gives the nat division. -/
theorem Uv_div_two (n : ℕ) (hn : n < 2 ^ System.Platform.numBits) :
    (Uv n / (2#usize) : Result Std.Usize) = ok (Uv (n / 2)) := by
  show Aeneas.Std.UScalar.div (Uv n) (2#usize) = _
  rw [Aeneas.Std.UScalar.div]
  have h2 : ((2#usize : Std.Usize).bv != 0) = true := by
    have h32 : 32 ≤ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> omega
    decide +kernel
  rw [if_pos h2]
  congr 1
  rw [eq_iff_val]
  have hb : n / 2 < 2 ^ System.Platform.numBits := by
    have : n / 2 ≤ n := Nat.div_le_self n 2
    omega
  have hr : (Uv (n / 2)).val = n / 2 := Uv_val_lt _ hb
  rw [hr]
  show ((Uv n).bv.udiv (2#usize).bv).toNat = n / 2
  have hbv1 : (Uv n).bv = BitVec.ofNat System.Platform.numBits n := rfl
  rw [hbv1, BitVec.udiv_eq, BitVec.udiv_def, BitVec.toNat_ofNat]
  have hd : ((2#usize : Std.Usize).bv).toNat = 2 := rfl
  rw [hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hb]

end AegisSpec.MajorityLoop

end -- Aegis.IsMajorityElement.Code.MajorityLoop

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



  theorem opt_val_iff (o : Option Std.I64) (t : Std.I64) :
      o = some t ↔ o.map (fun x => x.val) = some t.val := by
    cases o with
    | none => simp
    | some a =>
      simp only [Option.map_some]
      constructor
      · intro h; injection h with h; rw [h]
      · intro h
        have hv : a.val = t.val := Option.some.inj h
        have : a = t := IScalar.val_eq_imp a t hv
        rw [this]

  theorem getElem_some_iff (nums : Slice Std.I64) (j : ℕ) (t : Std.I64) :
      nums[j]? = some t ↔ (elems nums)[j]? = some t.val := by
    simp only [elems]
    rw [List.getElem?_map]
    exact opt_val_iff _ _

  theorem elems_length (nums : Slice Std.I64) : (elems nums).length = Slice.length nums := by
    simp [elems]

  theorem elems_length_leng (nums : Slice Std.I64) :
      (elems nums).length = nums.leng := by
    rw [elems, List.length_map]
    exact AegisSpec.MajorityLoop.elems_length_eq nums

  theorem len_val (nums : Slice Std.I64) :
      (Slice.len nums).val = nums.leng := by
    unfold Aeneas.Std.Slice.len
    rw [Usize.ofNatCore_val_eq]
    exact AegisSpec.MajorityLoop.elems_length_eq nums

  /-- `Slice.len nums` is the `Usize` built from the natural length. -/
  theorem len_eq_Uv (nums : Slice Std.I64) (h : nums.leng < 2 ^ System.Platform.numBits) :
      Slice.len nums = AegisSpec.MajorityLoop.Uv nums.leng := by
    rw [AegisSpec.MajorityLoop.eq_iff_val, AegisSpec.MajorityLoop.Uv_val_lt _ h, len_val]

  /-- Bridge: the loop's initial count equals the occurrence count. -/
  theorem idxCount_zero_eq_occCount (nums : Slice Std.I64) (target : Std.I64) :
      AegisSpec.MajorityLoop.idxCount nums target nums.leng 0 = occCount nums target.val := by
    unfold AegisSpec.MajorityLoop.idxCount occCount
    rw [List.drop_zero]
    have hlen : nums.leng = (elems nums).length := (elems_length_leng nums).symm
    rw [hlen]
    -- rewrite predicate using getElem_some_iff
    have hcongr : (List.range (elems nums).length).countP
        (fun j => decide (nums[j]? = some target))
        = (List.range (elems nums).length).countP
            (fun j => decide ((elems nums)[j]? = some target.val)) := by
      apply List.countP_congr
      intro j _
      simp only [getElem_some_iff]
    rw [hcongr, AegisSpec.MajorityLoop.countP_range_getElem? (elems nums) target.val]

  /-- Evaluating the function to a Boolean decision about the occurrence count. -/
  theorem is_majority_element_eq (nums : Slice Std.I64) (target : Std.I64)
      (hlen_le : (elems nums).length ≤ 1000) :
      Aegis.IsMajorityElement.is_majority_element nums target
        = ok (decide (occCount nums target.val > (elems nums).length / 2)) := by
    set n := nums.leng with hn
    have hnat_len : (elems nums).length = n := elems_length_leng nums
    have hlt : n < 2 ^ System.Platform.numBits - 1 := by
      have hn1000 : n ≤ 1000 := by rw [← hnat_len]; exact hlen_le
      have hpb : 1000 < 2 ^ System.Platform.numBits - 1 := by
        have h32 : 32 ≤ System.Platform.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> omega
        have hgt : (10000 : ℕ) ≤ 2 ^ System.Platform.numBits := by
          calc (10000 : ℕ) ≤ 2 ^ 32 := by norm_num
            _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32
        omega
      omega
    have hn_len : n = nums.leng := hn
    -- unfold the function
    conv_lhs => rw [Aegis.IsMajorityElement.is_majority_element]
    have hlenU : Slice.len nums = AegisSpec.MajorityLoop.Uv n :=
      len_eq_Uv nums (by omega)
    rw [hlenU]
    have hbound : 0 + AegisSpec.MajorityLoop.idxCount nums target n 0 ≤ n := by
      rw [Nat.zero_add]
      unfold AegisSpec.MajorityLoop.idxCount
      have h1 : ((List.range n).drop 0).countP
            (fun j => decide (nums[j]? = some target))
          ≤ ((List.range n).drop 0).length := List.countP_le_length
      have h2 : ((List.range n).drop 0).length = (List.range n).length := by
        rw [List.length_drop, Nat.sub_zero]
      have h3 : (List.range n).length = n := List.length_range
      omega
    have hloop := AegisSpec.MajorityLoop.loop_spec nums target n hlt hn_len 0 0
      (Nat.zero_le _) (Nat.zero_le _) hbound
    have h0 : (0#usize : Std.Usize) = AegisSpec.MajorityLoop.Uv 0 := by
      rw [AegisSpec.MajorityLoop.eq_iff_val]
      have h1 : (0#usize : Std.Usize).val = 0 := by decide
      have h2 : (AegisSpec.MajorityLoop.Uv 0).val = 0 :=
        AegisSpec.MajorityLoop.Uv_val_lt 0 (by positivity)
      rw [h1, h2]
    simp only [zero_add] at hloop
    rw [h0]
    rw [hloop]
    rw [idxCount_zero_eq_occCount]
    have hn2 : n < 2 ^ System.Platform.numBits := by omega
    rw [AegisSpec.MajorityLoop.Uv_div_two n hn2]
    -- now goal: (do let count ← ok (Uv occCount); let i ← ok (Uv (n/2)); ok ...) = ...
    simp only [bind_ok]
    -- now goal: ok (decide (Uv occCount > Uv (n/2))) = ok (decide (occCount > n / 2))
    rw [Result.ok.injEq]
    congr 1
    rw [hnat_len]
    -- compare the Usize values: both sides are `>` propositions
    apply propext
    have hocclt : occCount nums target.val < 2 ^ System.Platform.numBits := by
      have hle : occCount nums target.val ≤ (elems nums).length := by
        unfold occCount; exact List.countP_le_length
      have h32 : 32 ≤ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> omega
      have hgt : (10000 : ℕ) ≤ 2 ^ System.Platform.numBits := by
        calc (10000 : ℕ) ≤ 2 ^ 32 := by norm_num
          _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32
      omega
    rw [gt_iff_lt, gt_iff_lt, AegisSpec.MajorityLoop.lt_iff_val]
    rw [AegisSpec.MajorityLoop.Uv_val_lt (n := n / 2) (by omega),
      AegisSpec.MajorityLoop.Uv_val_lt (n := occCount nums target.val) hocclt]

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
    intro r1 r2 hr1 hr2
    rw [AegisSpec.IsMajorityElement.is_majority_element_eq nums1 target hlen1_le] at hr1
    rw [AegisSpec.IsMajorityElement.is_majority_element_eq nums2 target hlen2_le] at hr2
    rw [Result.ok.injEq] at hr1 hr2
    -- the two decisions agree because lengths and occurrence counts agree
    have hdecide : decide (occCount nums1 target.val > (elems nums1).length / 2)
        = decide (occCount nums2 target.val > (elems nums2).length / 2) := by
      congr 1
      rw [hlen_eq, hcount_eq]
    rw [← hr1, ← hr2, hdecide]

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

  end AegisSpec.IsMajorityElement
