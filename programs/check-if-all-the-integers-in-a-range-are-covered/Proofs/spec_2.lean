import Aegis.IsCovered.Code.Funs

/-
Proof of `spec_2` (check-if-all-the-integers-in-a-range-are-covered).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsCovered.Totality

/-!
# Totality of `is_covered`

This module proves that `is_covered` (and its two loop subroutines) always
returns `ok r` for some Boolean `r`, i.e. never errors, under the well-formedness
preconditions.
-/

open Aeneas Aeneas.Std Result
open Aegis.IsCovered

namespace Aegis.IsCovered

-- Slice indexing always succeeds when in bounds.
theorem sliceIndex_ok {α : Type} (v : Slice α) (i : Usize) (h : (i:ℕ) < v.val.length) :
    v.index_usize i = ok (v.val[i.val]) := by
  unfold Aeneas.Std.Slice.index_usize
  have hv : v[i]? = some (v.val[i.val]) := by
    show (v.val[i.val]? : Option α) = _
    rw [List.getElem?_eq_getElem h]
  rw [hv]

-- Vec indexing always succeeds when in bounds.
theorem vecIndex_ok {α : Type} (row : alloc.vec.Vec α) (j : Usize)
    (h : (j:ℕ) < row.slice.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) row j
      = ok (row.slice.val[j.val]) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
  exact sliceIndex_ok row.slice j h

-- Generic unfolding equation for `loop`.
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (body x) >>= fun r =>
      match r with
      | ControlFlow.cont y => loop body y
      | ControlFlow.done y => ok y := by
  conv_lhs => rw [loop]
  rfl

-- Unfold equation for the inner loop.
theorem loop0_loop0_unfold (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
    (covered : Bool) (i : Std.Usize) :
    is_covered_loop0_loop0 ranges x covered i =
      (is_covered_loop0_loop0.body ranges x covered i) >>= fun r =>
        match r with
        | ControlFlow.cont p => is_covered_loop0_loop0 ranges x p.1 p.2
        | ControlFlow.done p => ok p := by
  conv_lhs => rw [is_covered_loop0_loop0.eq_def]
  rw [loop_unfold]
  congr 1
  funext r
  cases r <;> rfl

-- Unfold equation for the outer loop.
theorem loop0_unfold (ranges : Slice (alloc.vec.Vec Std.I64)) (right x : Std.I64) :
    is_covered_loop0 ranges right x =
      (is_covered_loop0.body ranges right x) >>= fun r =>
        match r with
        | ControlFlow.cont y => is_covered_loop0 ranges right y
        | ControlFlow.done y => ok y := by
  conv_lhs => rw [is_covered_loop0]
  rw [loop_unfold]
  congr 1
  funext r
  cases r <;> rfl

-- Adding `1` to a Usize in the Result monad succeeds (no overflow) when the
-- result stays below the word size.
theorem add_one_usize_result (i : Std.Usize)
    (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize) = ok (⟨i.val + 1, h⟩ : Std.Usize) := by
  have hb : UScalar.check_bounds UScalarTy.Usize (i.val + (1#usize).val) = true := by
    show decide (i.val + (1#usize).val < 2 ^ UScalarTy.Usize.numBits) = true
    have h1 : (1#usize : Std.Usize).val = 1 := rfl
    rw [h1, decide_eq_true_eq]; exact h
  show UScalar.tryMk UScalarTy.Usize (i.val + (1#usize).val) = _
  unfold UScalar.tryMk UScalar.tryMkOpt
  simp only [hb, if_true]
  rfl

-- Totality of the inner loop: it always returns `ok r`, provided every row that
-- is indexed has length exactly 2.
theorem loop0_loop0_total (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
    (hrow : ∀ i : Usize, ∀ h : (i:ℕ) < ranges.val.length,
      (ranges.val[i.val]'h).slice.val.length = 2)
    (hlen : ranges.val.length ≤ 50) :
    ∀ (covered : Bool) (i : Std.Usize),
      ∃ r : Bool, is_covered_loop0_loop0 ranges x covered i = ok r := by
  intro covered i
  -- strong induction on len - i.val
  generalize hk : ranges.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing covered i with
  | _ k ih =>
    by_cases hi : (i:ℕ) < ranges.val.length
    · -- in bounds: the body succeeds and recurses
      have hlen : (ranges.val[i.val]'hi).slice.val.length = 2 := hrow i hi
      set row : alloc.vec.Vec Std.I64 := ranges.val[i.val]'hi with hrowdef
      have hidx : ranges.index_usize i = ok row := by
        rw [sliceIndex_ok ranges i hi]
      have hi0 : (0#usize : Std.Usize).val < row.slice.val.length := by rw [hlen]; norm_num
      have hi1 : (1#usize : Std.Usize).val < row.slice.val.length := by rw [hlen]; norm_num
      have hvec0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) row 0#usize
          = ok (row.slice.val[(0#usize : Std.Usize).val]) := vecIndex_ok row 0#usize hi0
      have hvec1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) row 1#usize
          = ok (row.slice.val[(1#usize : Std.Usize).val]) := vecIndex_ok row 1#usize hi1
      -- the body succeeds, producing a `cont` with some Boolean and `i + 1`
      have hbound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have : (8 : ℕ) ≤ UScalarTy.Usize.numBits := System.Platform.eight_le_numBits
        have h2 : (256 : ℕ) ≤ 2 ^ UScalarTy.Usize.numBits := by
          calc (256 : ℕ) = 2 ^ 8 := by norm_num
          _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) this
        have : i.val < ranges.val.length := hi
        omega
      have hadd : (i + 1#usize : Result Std.Usize)
          = ok (⟨i.val + 1, hbound⟩ : Std.Usize) := add_one_usize_result i hbound
      obtain ⟨c, j, hc⟩ :
          ∃ (c : Bool) (j : Std.Usize),
            is_covered_loop0_loop0.body ranges x covered i
              = ok (ControlFlow.cont (c, j)) ∧ j.val = i.val + 1 := by
        unfold is_covered_loop0_loop0.body
        rw [if_pos (by rw [Slice.len]; exact hi), hidx]
        simp only [bind_ok]
        rw [hvec0]
        simp only [bind_ok]
        rw [hvec1]
        by_cases hx0 : (row.slice.val[(0#usize : Std.Usize).val] : Std.I64) ≤ x
        · rw [if_pos hx0]
          simp only [bind_ok, hadd]
          by_cases hx1 : x ≤ row.slice.val[(1#usize : Std.Usize).val]
          · rw [if_pos hx1]
            simp only [bind_ok, hadd]
            exact ⟨true, ⟨i.val + 1, hbound⟩, rfl, rfl⟩
          · rw [if_neg hx1]
            simp only [bind_ok, hadd]
            exact ⟨covered, ⟨i.val + 1, hbound⟩, rfl, rfl⟩
        · rw [if_neg hx0]
          simp only [bind_ok, hadd]
          exact ⟨covered, ⟨i.val + 1, hbound⟩, rfl, rfl⟩
      rw [loop0_loop0_unfold, hc.1]
      -- recurse via the induction hypothesis
      have hmeasure : ranges.val.length - j.val < k := by
        rw [← hk, hc.2]; omega
      have := ih _ hmeasure c j rfl
      obtain ⟨r, hr⟩ := this
      refine ⟨r, ?_⟩
      rw [bind_tc_ok]
      exact hr
    · -- out of bounds: body returns done
      have hlt : ¬ (i < ranges.len) := by
        intro h
        exact hi (by simpa [Slice.len] using h)
      have hbody : is_covered_loop0_loop0.body ranges x covered i
          = ok (ControlFlow.done covered) := by
        unfold is_covered_loop0_loop0.body
        rw [if_neg hlt]
      rw [loop0_loop0_unfold, hbody]
      exact ⟨covered, by simp⟩

-- Adding `1` to a nonnegative `I64` in the Result monad succeeds (no overflow)
-- when the result stays below `2^63`.
theorem add_one_i64_result (i : Std.I64) (h : i.val + 1 < 2 ^ 63) (hpos : 0 ≤ i.val) :
    ∃ j : Std.I64, (i + 1#i64 : Result Std.I64) = ok j ∧ j.val = i.val + 1 := by
  have e1 : (i + 1#i64 : Result Std.I64) = IScalar.add i (1#i64) := rfl
  rw [e1]
  have e2 : IScalar.add i (1#i64) = IScalar.tryMk IScalarTy.I64 (i.val + (1#i64).val) := rfl
  rw [e2]
  have hval : (1#i64 : Std.I64).val = 1 := rfl
  rw [hval]
  unfold IScalar.tryMk IScalar.tryMkOpt
  have hb : IScalar.check_bounds IScalarTy.I64 (i.val + 1) = true := by
    show decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ i.val + 1 ∧ i.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1)) = true
    have hnb : IScalarTy.I64.numBits = 64 := rfl
    rw [hnb, decide_eq_true_eq]
    norm_num
    constructor
    · nlinarith [hpos]
    · omega
  simp only [hb, dif_pos]
  exact ⟨_, rfl, IScalar.ofInt_val_eq _⟩

-- Totality of the outer loop.
theorem loop0_total (ranges : Slice (alloc.vec.Vec Std.I64)) (right : Std.I64)
    (hrow : ∀ i : Usize, ∀ h : (i:ℕ) < ranges.val.length,
      (ranges.val[i.val]'h).slice.val.length = 2)
    (hlen : ranges.val.length ≤ 50) (hr50 : right.val ≤ 50) :
    ∀ (x : Std.I64), 0 ≤ x.val → ∃ r : Bool, is_covered_loop0 ranges right x = ok r := by
  intro x
  -- strong induction on right.toNat - x.toNat
  generalize hn : right.toNat - x.toNat = n
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hxpos
    by_cases hx : x ≤ right
    · -- the body succeeds: either terminates or recurses with x + 1
      -- facts about values in this branch
      have hxv : x.val ≤ right.val := (IScalar.le_equiv x right).mp hx
      have hright_nn : 0 ≤ right.val := le_trans hxpos hxv
      have hbig : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
      have hxtoNat : (x.toNat : ℤ) = x.val := Int.toNat_of_nonneg hxpos
      have hrtoNat : (right.toNat : ℤ) = right.val := Int.toNat_of_nonneg hright_nn
      -- the inner loop returns some Boolean `c`
      obtain ⟨c, hc⟩ := loop0_loop0_total ranges x hrow hlen false 0#usize
      have hbodyc : is_covered_loop0.body ranges right x
          = (if c = true then
              if x = right then ok (ControlFlow.done true)
              else do let x1 ← x + 1#i64; ok (ControlFlow.cont x1)
            else ok (ControlFlow.done false)) := by
        unfold is_covered_loop0.body
        rw [if_pos hx]
        congr 1
        rw [show (is_covered_loop0_loop0 ranges x false 0#usize) = ok c from hc]
        simp only [bind_ok]
      by_cases hcr : c
      · -- covered
        subst hcr
        simp only [if_true] at hbodyc
        by_cases hxe : x = right
        · -- x = right: terminates with true
          rw [if_pos hxe] at hbodyc
          refine ⟨true, ?_⟩
          rw [loop0_unfold, hbodyc, bind_tc_ok]
        · -- x ≠ right: recurses with x + 1
          rw [if_neg hxe] at hbodyc
          have hxlt : x < right := lt_of_le_of_ne hx hxe
          have hxltv : x.val < right.val := (IScalar.lt_equiv x right).mp hxlt
          obtain ⟨j, hj, hjval⟩ := add_one_i64_result x (by omega) (by omega)
          have hjpos : 0 ≤ j.val := by omega
          have hjtoNat : (j.toNat : ℤ) = j.val := Int.toNat_of_nonneg hjpos
          have hmeasure : right.toNat - j.toNat < n := by omega
          have hbodyj : is_covered_loop0.body ranges right x = ok (ControlFlow.cont j) := by
            rw [hbodyc, hj]; simp only [bind_ok]
          have heq : is_covered_loop0 ranges right x = is_covered_loop0 ranges right j := by
            conv_lhs => rw [loop0_unfold]
            rw [hbodyj]; simp only [bind_tc_ok]
          have := ih _ hmeasure j rfl hjpos
          obtain ⟨r, hr'⟩ := this
          exact ⟨r, heq.trans hr'⟩
      · -- not covered: terminates with false
        have hbodyf : is_covered_loop0.body ranges right x = ok (ControlFlow.done false) := by
          rw [hbodyc, if_neg hcr]
        refine ⟨false, ?_⟩
        rw [loop0_unfold, hbodyf, bind_tc_ok]
    · -- x > right: body terminates immediately
      rw [loop0_unfold]
      have hbody : is_covered_loop0.body ranges right x = ok (ControlFlow.done true) := by
        unfold is_covered_loop0.body
        rw [if_neg hx]
      rw [hbody, bind_tc_ok]
      exact ⟨true, rfl⟩

-- Totality of `is_covered` under the well-formedness preconditions.
theorem is_covered_total (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
    (hR : (1 ≤ ranges.val.length ∧ ranges.val.length ≤ 50 ∧
      ∀ i, i < ranges.val.length → ∃ s e : Int,
        (∃ row : alloc.vec.Vec Std.I64, ranges.val[i]? = some row ∧
          row.val.map (fun v => v.val) = [s, e]) ∧ 1 ≤ s ∧ s ≤ e ∧ e ≤ 50))
    (hB : 1 ≤ left.val ∧ left.val ≤ right.val ∧ right.val ≤ 50) :
    ∃ r : Bool, is_covered ranges left right = ok r := by
  have hlen : ranges.val.length ≤ 50 := hR.2.1
  have hr50 : right.val ≤ 50 := hB.2.2
  have hleft_nn : 0 ≤ left.val := le_trans (by norm_num) hB.1
  -- every row that is indexed has length exactly 2
  have hrow : ∀ i : Usize, ∀ h : (i:ℕ) < ranges.val.length,
      (ranges.val[i.val]'h).slice.val.length = 2 := by
    intro i h
    obtain ⟨s, e, ⟨row, hrow_eq, hrow_ints⟩, _, _, _⟩ := hR.2.2 i.val h
    -- the indexed row equals `row`
    have hval : ranges.val[i.val]'h = row := by
      have hget : ranges.val[i.val]? = some (ranges.val[i.val]'h) := by
        rw [List.getElem?_eq_getElem h]
      rw [hrow_eq] at hget
      exact (Option.some.injEq _ _).mp hget.symm
    -- length 2 from the interval list
    have hlen2 : row.val.length = 2 := by
      have h2 : (row.val.map (fun v => v.val)).length = [s, e].length := by rw [hrow_ints]
      rw [List.length_map] at h2
      simpa using h2
    show (ranges.val[i.val]'h).slice.val.length = 2
    rw [hval]
    show row.val.length = 2
    exact hlen2
  have := loop0_total ranges right hrow hlen hr50 left hleft_nn
  obtain ⟨r, hr⟩ := this
  exact ⟨r, hr⟩

end Aegis.IsCovered

end -- Aegis.IsCovered.Totality

/-!
# Specifications of `Aegis.IsCovered.is_covered`

LeetCode problem `check-if-all-the-integers-in-a-range-are-covered`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
  open Aegis.IsCovered

  namespace AegisSpec.IsCovered

  def rowInts (row : alloc.vec.Vec Std.I64) : List Int := row.val.map (fun v => v.val)

  def IsIntervalAt (ranges : Slice (alloc.vec.Vec Std.I64)) (i : Nat) (s e : Int) : Prop :=
    ∃ row : alloc.vec.Vec Std.I64, ranges.val[i]? = some row ∧ rowInts row = [s, e]

  def RowsWellFormed (ranges : Slice (alloc.vec.Vec Std.I64)) : Prop :=
    1 ≤ ranges.val.length ∧ ranges.val.length ≤ 50 ∧
      ∀ i, i < ranges.val.length → ∃ s e : Int, IsIntervalAt ranges i s e ∧ 1 ≤ s ∧ s ≤ e ∧ e ≤ 50

  def BoundsWellFormed (left right : Std.I64) : Prop :=
    1 ≤ left.val ∧ left.val ≤ right.val ∧ right.val ≤ 50

  def CoversPoint (ranges : Slice (alloc.vec.Vec Std.I64)) (i : Nat) (x : Int) : Prop :=
    ∃ s e : Int, IsIntervalAt ranges i s e ∧ s ≤ x ∧ x ≤ e

  def CoversInterval (ranges : Slice (alloc.vec.Vec Std.I64)) (i : Nat) (l r : Int) : Prop :=
    ∃ s e : Int, IsIntervalAt ranges i s e ∧ s ≤ l ∧ r ≤ e

  def Covered (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64) : Prop :=
    ∀ x : Int, left.val ≤ x → x ≤ right.val →
      ∃ i, i < ranges.val.length ∧ CoversPoint ranges i x

  /-- The function returns a result r, and r is true if and only if for every integer x with left <= x <= right, there exists an index i with 0 <= i < len(ranges) such that start_i <= x <= end_i. Here start_i and end_i are the two entries of ranges[i], and intervals are inclusive.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_1 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right) :
      ∃ r : Bool, is_covered ranges left right = ok r ∧ (r = true ↔ Covered ranges left right) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right), ∃ r : Bool, is_covered ranges left right = ok r ∧ (r = true ↔ Covered ranges left right)) := by
    sorry

  /-- The function returns a result r and does not fail: it does not return an error, panic, or out-of-bounds/overflow failure for any input satisfying the preconditions.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_2 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right) :
      ∃ r : Bool, is_covered ranges left right = ok r := by
    apply Aegis.IsCovered.is_covered_total ranges left right
    · exact hR
    · exact hB

  theorem spec_2_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right), ∃ r : Bool, is_covered ranges left right = ok r) := by
    sorry

  /-- Whenever the function returns false, there exists an integer x with left <= x <= right such that for every index i with 0 <= i < len(ranges), either x < start_i or x > end_i. In other words, a false answer always has a witness x in [left, right] that is not covered by any interval.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_3 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : is_covered ranges left right = ok false) :
      ∃ x : Int, left.val ≤ x ∧ x ≤ right.val ∧
        ∀ i, i < ranges.val.length → ∀ s e : Int, IsIntervalAt ranges i s e → (x < s ∨ e < x) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (h : is_covered ranges left right = ok false), ∃ x : Int, left.val ≤ x ∧ x ≤ right.val ∧
          ∀ i, i < ranges.val.length → ∀ s e : Int, IsIntervalAt ranges i s e → (x < s ∨ e < x)) := by
    sorry

  /-- If there exists an index i with 0 <= i < len(ranges) such that start_i <= left and right <= end_i, then the function returns true.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_4 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : ∃ i, i < ranges.val.length ∧ CoversInterval ranges i left.val right.val) :
      is_covered ranges left right = ok true := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (h : ∃ i, i < ranges.val.length ∧ CoversInterval ranges i left.val right.val), is_covered ranges left right = ok true) := by
    sorry

  /-- If for every index i with 0 <= i < len(ranges), either end_i < left or start_i > right, then the function returns false.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_5 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : ∀ i, i < ranges.val.length → ∀ s e : Int, IsIntervalAt ranges i s e →
        (e < left.val ∨ s > right.val)) :
      is_covered ranges left right = ok false := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (h : ∀ i, i < ranges.val.length → ∀ s e : Int, IsIntervalAt ranges i s e →
          (e < left.val ∨ s > right.val)), is_covered ranges left right = ok false) := by
    sorry

  /-- For any array ranges' that is a permutation of ranges and satisfies the same interval constraints, if the function returns Boolean r on ranges with parameters left, right and returns Boolean r' on ranges' with the same left, right, then r = r'.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_6 (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (hR' : RowsWellFormed ranges')
      (hperm : ranges.val.Perm ranges'.val)
      (r r' : Bool) (h : is_covered ranges left right = ok r)
      (h' : is_covered ranges' left right = ok r') :
      r = r' := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (hR' : RowsWellFormed ranges')
        (hperm : ranges.val.Perm ranges'.val)
        (r r' : Bool) (h : is_covered ranges left right = ok r)
        (h' : is_covered ranges' left right = ok r'), r = r') := by
    sorry

  /-- For any index i with 0 <= i < len(ranges) such that end_i < left or start_i > right, if ranges_without_i is obtained by deleting entry i from ranges and still satisfies 1 <= len(ranges_without_i) <= 50 and all interval constraints, then whenever the function returns Boolean r on ranges and Boolean r' on ranges_without_i with the same left, right, we have r = r'.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_7 (ranges ranges_without_i : Slice (alloc.vec.Vec Std.I64))
      (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (i : Nat) (hi : i < ranges.val.length)
      (hdisj : ∀ s e : Int, IsIntervalAt ranges i s e → (e < left.val ∨ s > right.val))
      (hdel : ranges_without_i.val = ranges.val.eraseIdx i)
      (hRw : RowsWellFormed ranges_without_i)
      (r r' : Bool) (h : is_covered ranges left right = ok r)
      (h' : is_covered ranges_without_i left right = ok r') :
      r = r' := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (ranges ranges_without_i : Slice (alloc.vec.Vec Std.I64))
        (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (i : Nat) (hi : i < ranges.val.length)
        (hdisj : ∀ s e : Int, IsIntervalAt ranges i s e → (e < left.val ∨ s > right.val))
        (hdel : ranges_without_i.val = ranges.val.eraseIdx i)
        (hRw : RowsWellFormed ranges_without_i)
        (r r' : Bool) (h : is_covered ranges left right = ok r)
        (h' : is_covered ranges_without_i left right = ok r'), r = r') := by
    sorry

  /-- If the function returns true on ranges with parameters left, right, then for any array ranges' obtained by appending one or more intervals [s, e] with 1 <= s <= e <= 50 and with len(ranges') <= 50, the function returns true on ranges' with the same left, right.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_8 (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (happend : ∃ extra : List (alloc.vec.Vec Std.I64),
        extra ≠ [] ∧ ranges'.val = ranges.val ++ extra ∧
          ∀ row ∈ extra, ∃ s e : Int, rowInts row = [s, e] ∧ 1 ≤ s ∧ s ≤ e ∧ e ≤ 50)
      (hlen : ranges'.val.length ≤ 50)
      (h : is_covered ranges left right = ok true) :
      is_covered ranges' left right = ok true := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (happend : ∃ extra : List (alloc.vec.Vec Std.I64),
          extra ≠ [] ∧ ranges'.val = ranges.val ++ extra ∧
            ∀ row ∈ extra, ∃ s e : Int, rowInts row = [s, e] ∧ 1 ≤ s ∧ s ≤ e ∧ e ≤ 50)
        (hlen : ranges'.val.length ≤ 50)
        (h : is_covered ranges left right = ok true), is_covered ranges' left right = ok true) := by
    sorry

  /-- If the function returns true on ranges with parameters left, right, then for every right' with left <= right' <= right, the function returns true on ranges with parameters left, right'.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_9 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : is_covered ranges left right = ok true)
      (right' : Std.I64) (h1 : left.val ≤ right'.val) (h2 : right'.val ≤ right.val) :
      is_covered ranges left right' = ok true := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (h : is_covered ranges left right = ok true)
        (right' : Std.I64) (h1 : left.val ≤ right'.val) (h2 : right'.val ≤ right.val), is_covered ranges left right' = ok true) := by
    sorry

  /-- If the function returns true on ranges with parameters left, right, then for every left' with left <= left' <= right, the function returns true on ranges with parameters left', right.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_10 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : is_covered ranges left right = ok true)
      (left' : Std.I64) (h1 : left.val ≤ left'.val) (h2 : left'.val ≤ right.val) :
      is_covered ranges left' right = ok true := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (h : is_covered ranges left right = ok true)
        (left' : Std.I64) (h1 : left.val ≤ left'.val) (h2 : left'.val ≤ right.val), is_covered ranges left' right = ok true) := by
    sorry

  /-- If the function returns true on ranges with parameters left, right, and ranges' is an array of the same length such that each ranges'[i] = [start_i', end_i'] satisfies 1 <= start_i' <= start_i <= end_i <= end_i' <= 50, then the function returns true on ranges' with the same left, right.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_11 (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (hlen : ranges'.val.length = ranges.val.length)
      (hwide : ∀ i, i < ranges.val.length → ∃ s e s' e' : Int,
        IsIntervalAt ranges i s e ∧ IsIntervalAt ranges' i s' e' ∧
          1 ≤ s' ∧ s' ≤ s ∧ e ≤ e' ∧ e' ≤ 50)
      (h : is_covered ranges left right = ok true) :
      is_covered ranges' left right = ok true := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (hlen : ranges'.val.length = ranges.val.length)
        (hwide : ∀ i, i < ranges.val.length → ∃ s e s' e' : Int,
          IsIntervalAt ranges i s e ∧ IsIntervalAt ranges' i s' e' ∧
            1 ≤ s' ∧ s' ≤ s ∧ e ≤ e' ∧ e' ≤ 50)
        (h : is_covered ranges left right = ok true), is_covered ranges' left right = ok true) := by
    sorry

  end AegisSpec.IsCovered
