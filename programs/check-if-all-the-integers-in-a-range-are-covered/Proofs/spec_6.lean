import Aegis.IsCovered.Code.Funs
import Aeneas

/-
Proof of `spec_6` (check-if-all-the-integers-in-a-range-are-covered).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsCovered.ProofHelpers

/-!
# Correctness support for `Aegis.IsCovered.is_covered`

This module develops the semantics of the two loops that make up `is_covered`,
in terms of pure Lean computations over lists of intervals, and proves that
the result is invariant under permutations of the interval list.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.IsCovered

namespace Aegis.IsCoveredProof

/-- The step functional of the inner loop, as a monotone map on functions. -/
noncomputable def innerF (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64) :
    ((Bool × Std.Usize) → Result Bool) → ((Bool × Std.Usize) → Result Bool) :=
  fun g st =>
    (is_covered_loop0_loop0.body ranges x st.1 st.2) >>= fun r =>
      match r with
        | cont y => g y
        | done y => ok y

theorem innerF_mono (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64) :
    Lean.Order.monotone (innerF ranges x) := by
  intro g g' hgg'
  intro st
  -- unfold one step
  show @Lean.Order.PartialOrder.rel (Result Bool) _
      ((is_covered_loop0_loop0.body ranges x st.1 st.2) >>= fun r =>
        match r with
          | cont y => g y
          | done y => ok y)
      ((is_covered_loop0_loop0.body ranges x st.1 st.2) >>= fun r =>
        match r with
          | cont y => g' y
          | done y => ok y)
  apply Lean.Order.MonoBind.bind_mono_right
  intro r
  cases r with
  | cont y => exact hgg' y
  | done y => exact @Lean.Order.PartialOrder.rel_refl (Result Bool) _ (ok y)

/-- Unfolding equation for the inner loop: one fixpoint step. -/
theorem inner_loop_step (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
    (covered : Bool) (i : Std.Usize) :
    is_covered_loop0_loop0 ranges x covered i
      = (is_covered_loop0_loop0.body ranges x covered i) >>= fun r =>
          match r with
            | cont y => is_covered_loop0_loop0 ranges x y.1 y.2
            | done y => ok y := by
  conv_lhs => rw [is_covered_loop0_loop0.eq_1]
  unfold Aeneas.Std.loop
  simp only [is_covered_loop0_loop0.eq_1]
  congr 1
  funext r
  cases r with
  | cont y => rfl
  | done y => rfl

/-- One inner-loop step, computed in pure terms. -/
theorem body_value (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
    (covered : Bool) (i : Std.Usize) :
    is_covered_loop0_loop0.body ranges x covered i =
      (if i < Slice.len ranges then
        (Slice.index_usize ranges i) >>= fun row =>
          (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) row 0#usize) >>=
            fun i2 =>
              (if i2 ≤ x then
                  (alloc.vec.Vec.index
                    (core.slice.index.SliceIndexUsizeSlice Std.I64) row 1#usize) >>= fun i3 =>
                    (if x ≤ i3 then ok true else ok covered)
                else ok covered) >>= fun covered1 =>
            (i + 1#usize) >>= fun i3 =>
              ok (cont (covered1, i3))
      else ok (done covered)) := by
  rfl

/-- Whether interval `row` covers point `x` (in terms of its two entries). -/
def coverRow (x : Std.I64) (row : alloc.vec.Vec Std.I64) : Bool :=
  decide ((row.val.getD 0 default) ≤ x ∧ x ≤ (row.val.getD 1 default))

/-- Whether any row from index `i` onward covers `x`. -/
def innerAny (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64) (i : Std.Usize) : Bool :=
  (ranges.val.drop i.val).any (fun row => coverRow x row)

/-- Local copy of the well-formedness condition (rows have length ≥ 2). -/
def RowsWF (ranges : Slice (alloc.vec.Vec Std.I64)) : Prop :=
  ∀ row ∈ ranges.val, 2 ≤ row.val.length

/-- One covered entry, in terms of getElem, equals the getD-based coverRow value. -/
theorem coverRow_eq (x : Std.I64) (row : alloc.vec.Vec Std.I64)
    (hlen : 2 ≤ row.val.length) :
    coverRow x row = decide (row.val[(0 : Nat)] ≤ x ∧ x ≤ row.val[(1 : Nat)]) := by
  unfold coverRow
  have h0 : row.val.getD 0 default = row.val[(0 : Nat)] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have h1 : row.val.getD 1 default = row.val[(1 : Nat)] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [h0, h1]

/-- Value of a slice index access when in bounds. -/
theorem index_usize_eq_ok (ranges : Slice (alloc.vec.Vec Std.I64)) (i : Std.Usize)
    (h : i.val < ranges.val.length) :
    Slice.index_usize ranges i = ok (ranges.val[i.val]) := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]

/-- Value of a vector entry access when in bounds. -/
theorem vec_index_eq_ok (row : alloc.vec.Vec Std.I64) (j : Std.Usize)
    (h : j.val < row.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) row j
      = ok (row.val[j.val]) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
    core.slice.index.Usize.index Aeneas.Std.Slice.index_usize
  dsimp only
  rw [show row.slice[j]? = some (row.val[j.val]) from by
    show row.val[j.val]? = some (row.val[j.val])
    rw [List.getElem?_eq_getElem h]]

/-- Value of `i + 1#usize` in the Result monad, when the successor index does not
wrap around the address space. -/
theorem add_one_eq (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result (UScalar UScalarTy.Usize))
      = ok (⟨i.val + 1, h⟩ : UScalar UScalarTy.Usize) := by
  show UScalar.add i (1#usize) = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  have hc : (decide ((i.val : ℕ) + ((1#usize : UScalar UScalarTy.Usize) : ℕ)
      < 2 ^ UScalarTy.Usize.numBits) = true) := by
    have h1 : ((1#usize : UScalar UScalarTy.Usize) : ℕ) = 1 := rfl
    rw [h1]
    exact decide_eq_true_eq.mpr (by simpa [Nat.add_comm] using h)
  simp only [hc]
  rfl

/-- A successor index whose value is `i.val + 1`. -/
def succIdx (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) : Std.Usize :=
  ⟨i.val + 1, h⟩

theorem succIdx_val (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (succIdx i h).val = i.val + 1 := rfl

/-- No wrap-around for small indices on the target platform. -/
theorem no_wrap (i : Std.Usize) (hi : i.val < 50) :
    i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
  have h32 : 32 ≤ UScalarTy.Usize.numBits := by
    show 32 ≤ System.Platform.numBits
    exact System.Platform.le_numBits
  calc i.val + 1 ≤ 50 := by omega
    _ < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32

/-- Characterization of the inner loop value in pure terms. -/
theorem inner_char (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
    (hR : RowsWF ranges) (hlen50 : ranges.val.length ≤ 50) :
    ∀ (n : Nat) (i : Std.Usize) (covered : Bool),
      i.val + n = Slice.len ranges →
      is_covered_loop0_loop0 ranges x covered i = ok (covered || innerAny ranges x i) := by
  intro n
  induction n with
  | zero =>
    intro i covered hlen
    rw [Slice.len_val] at hlen
    have hi : i.val = ranges.val.length := by omega
    rw [inner_loop_step, body_value]
    have hlt : ¬ (i < Slice.len ranges) := by
      rw [UScalar.lt_equiv, Slice.len_val]
      omega
    rw [if_neg hlt]
    have hdrop : ranges.val.drop i.val = [] := by
      apply List.drop_eq_nil_of_le
      omega
    have : innerAny ranges x i = false := by
      unfold innerAny
      rw [hdrop]
      simp
    rw [this]
    simp
  | succ m ih =>
    intro i covered hlen
    -- i < len
    have hlen' : i.val + (m + 1) = ranges.val.length := by
      have := hlen; rw [Slice.len_val] at this; omega
    have hiLen : i.val < ranges.val.length := by omega
    have hlt : i < Slice.len ranges := by
      rw [UScalar.lt_equiv, Slice.len_val]; omega

    -- the row at index i, with length ≥ 2
    have hrowLen : 2 ≤ (ranges.val[i.val]).val.length := by
      apply hR
      exact List.getElem_mem hiLen
    -- successor index
    have hwrap : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have := no_wrap i (show i.val < 50 by omega)
      exact this
    have hz : ((0#usize : Std.Usize) : Nat) = 0 := rfl
    rw [inner_loop_step, body_value, if_pos hlt, index_usize_eq_ok ranges i hiLen,
      bind_tc_ok, vec_index_eq_ok (ranges.val[i.val]) 0#usize (by rw [hz]; omega)]
    simp only [bind_tc_ok]
    -- innerAny unfolding: peel row i
    have hinner : innerAny ranges x i
        = (coverRow x (ranges.val[i.val]) || innerAny ranges x (succIdx i hwrap)) := by
      have hdropS : ranges.val.drop (succIdx i hwrap).val = ranges.val.drop (i.val + 1) := by
        rw [succIdx_val]
      show (ranges.val.drop i.val).any (fun row => coverRow x row)
          = (coverRow x (ranges.val[i.val])
            || (ranges.val.drop (succIdx i hwrap).val).any (fun row => coverRow x row))
      conv_lhs => rw [List.drop_eq_getElem_cons hiLen]
      rw [hdropS, List.any_cons]
      rfl
    have hfuel : (succIdx i hwrap).val + m = (Slice.len ranges).val := by
      have hv : (Slice.len ranges).val = ranges.val.length := Slice.len_val ranges
      rw [succIdx_val]; omega
    have hrecC : is_covered_loop0_loop0 ranges x covered (succIdx i hwrap)
        = ok (covered || innerAny ranges x (succIdx i hwrap)) := ih (succIdx i hwrap) covered hfuel
    have hrecT : is_covered_loop0_loop0 ranges x true (succIdx i hwrap)
        = ok (true || innerAny ranges x (succIdx i hwrap)) := ih (succIdx i hwrap) true hfuel
    by_cases hcov : ranges.val[i.val].val[((0#usize : Std.Usize) : Nat)] ≤ x
    · rw [if_pos hcov, vec_index_eq_ok (ranges.val[i.val]) 1#usize (by show 1 < (ranges.val[i.val]).val.length; omega)]
      simp only [bind_tc_ok]
      by_cases hx : x ≤ ranges.val[i.val].val[((1#usize : Std.Usize) : Nat)]
      · have hcvr : coverRow x (ranges.val[i.val]) = true := by
          rw [coverRow_eq _ _ hrowLen, decide_eq_true_iff]
          exact ⟨hcov, hx⟩
        rw [if_pos hx, add_one_eq i hwrap]
        simp only [bind_tc_ok]
        show is_covered_loop0_loop0 ranges x true (succIdx i hwrap)
            = ok (covered || innerAny ranges x i)
        rw [hinner, hrecT, hcvr]
        simp
      · have hcf : coverRow x (ranges.val[i.val]) = false := by
          rw [coverRow_eq _ _ hrowLen, decide_eq_false_iff_not, not_and]
          intro _ hxle
          exact hx hxle
        rw [if_neg hx, add_one_eq i hwrap]
        simp only [bind_tc_ok]
        show is_covered_loop0_loop0 ranges x covered (succIdx i hwrap)
            = ok (covered || innerAny ranges x i)
        rw [hinner, hrecC, hcf]
        simp
    · have hcf : coverRow x (ranges.val[i.val]) = false := by
        rw [coverRow_eq _ _ hrowLen, decide_eq_false_iff_not, not_and]
        intro hle
        exact absurd hle hcov
      rw [if_neg hcov, add_one_eq i hwrap]
      simp only [bind_tc_ok]
      show is_covered_loop0_loop0 ranges x covered (succIdx i hwrap)
          = ok (covered || innerAny ranges x i)
      rw [hinner, hrecC, hcf]
      simp

/-- Whether some row of `ranges` covers point `x`. -/
def anyCovers (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64) : Bool :=
  ranges.val.any (fun row => coverRow x row)

/-- One outer-loop step, computed in pure terms. -/
theorem outer_step (ranges : Slice (alloc.vec.Vec Std.I64)) (right x : Std.I64) :
    is_covered_loop0 ranges right x =
      (is_covered_loop0.body ranges right x) >>= fun r =>
        match r with
          | cont y => is_covered_loop0 ranges right y
          | done y => ok y := by
  conv_lhs => rw [is_covered_loop0.eq_1]
  unfold Aeneas.Std.loop
  simp only [is_covered_loop0.eq_1]
  congr 1
  funext r
  cases r with
  | cont y => rfl
  | done y => rfl

/-- The inner loop, started at index 0 with fuel enough to scan all rows,
    returns whether any row covers `x`. -/
theorem inner_start (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
    (hR : RowsWF ranges) (hlen50 : ranges.val.length ≤ 50) :
    is_covered_loop0_loop0 ranges x false 0#usize = ok (anyCovers ranges x) := by
  have hzero : (0#usize : Std.Usize).val = 0 := rfl
  have key := inner_char ranges x hR hlen50 ranges.val.length (0#usize : Std.Usize) false
    (by rw [hzero, Slice.len_val]; simp)
  rw [key]
  have hdrop0 : ranges.val.drop (0#usize : Std.Usize).val = ranges.val := by
    rw [hzero]; simp
  show ok (false || (ranges.val.drop (0#usize : Std.Usize).val).any
      (fun row => coverRow x row)) = ok (anyCovers ranges x)
  rw [hdrop0]
  unfold anyCovers
  simp

/-- Outer-loop body value in pure terms. -/
theorem outer_body_value (ranges : Slice (alloc.vec.Vec Std.I64)) (right x : Std.I64) :
    is_covered_loop0.body ranges right x =
      (if x ≤ right then
        (is_covered_loop0_loop0 ranges x false 0#usize) >>= fun covered =>
          (if covered then
            (if x = right then ok (done true)
             else (x + 1#i64) >>= fun x1 => ok (cont x1))
          else ok (done false))
      else ok (done true)) := by
  rfl

/-- The predicate "every point from `x` up to `right` is covered". -/
def AllCovered (ranges : Slice (alloc.vec.Vec Std.I64)) (right x : Std.I64) : Prop :=
  ∀ y : Std.I64, x ≤ y → y ≤ right → anyCovers ranges y

/-- Adding one to an `I64` in the Result monad, when the result is in range. -/
theorem i64_add_one (x : Std.I64) (hz : (-2 ^ (64 - 1) : ℤ) ≤ x.val + 1 ∧ x.val + 1 < 2 ^ (64 - 1)) :
    (x + 1#i64 : Result Std.I64)
      = ok (IScalar.ofIntCore (x.val + 1) (by simpa using hz)) := by
  show IScalar.add x (1#i64) = _
  unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt IScalar.check_bounds
  have hb : decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ (↑x + ↑(1#i64) : ℤ) ∧
      (↑x + ↑(1#i64) : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1)) = true := by
    have h64 : IScalarTy.I64.numBits = 64 := rfl
    have hlit : ((1#i64 : Std.I64).val : ℤ) = 1 := by rfl
    have hval : (↑x + ↑(1#i64) : ℤ) = x.val + 1 := by rw [hlit]
    rw [h64, hval]
    exact decide_eq_true_eq.mpr (by simpa using hz)
  rw [dif_pos hb]
  rfl

/-- Lower bound on the value of an `I64`. -/
theorem i64_lo (x : Std.I64) : (-2 ^ (64 - 1) : ℤ) ≤ x.val := by
  show (-2 ^ (64 - 1) : ℤ) ≤ x.bv.toInt
  exact BitVec.le_toInt x.bv

/-- Value of `ofIntCore z` when `z` is in range. -/
theorem i64_ofIntCore_val (z : ℤ) (hz0 : (0 : ℤ) ≤ z) (hz1 : z < 2 ^ (64 - 1)) :
    (IScalar.ofIntCore z (by
      refine ⟨?_, ?_⟩
      · have h64 : IScalarTy.I64.numBits = 64 := rfl
        rw [h64]; linarith
      · have h64 : IScalarTy.I64.numBits = 64 := rfl
        rw [h64]; linarith)).val = z := by
  have hlt : z < 2 ^ 64 := by
    have h2 : (2 : ℤ) ^ (64 - 1) ≤ 2 ^ 64 := by norm_num
    linarith
  have h64 : IScalarTy.I64.numBits = 64 := rfl
  show (IScalar.ofIntCore z _).bv.toInt = z
  unfold IScalar.ofIntCore
  show (BitVec.ofFin ⟨(z % 2 ^ IScalarTy.I64.numBits).toNat, _⟩).toInt = z
  rw [BitVec.toInt_ofFin]
  -- goal: ((z % 2^numBits).toNat : ℤ).bmod (2^numBits) = z
  have key : ∀ (N : Nat), N = 64 → (0 : ℤ) ≤ z → z < 2 ^ 64 →
      (((z % 2 ^ N).toNat : ℤ)).bmod (2 ^ N) = z := by
    intro N hN hz0' hlt'
    subst hN
    rw [Int.emod_eq_of_lt hz0' hlt', Int.toNat_of_nonneg hz0']
    apply Int.bmod_eq_of_le
    · -- goal: -(↑(2^64) / 2) ≤ z, where ↑(2^64)/2 = 2^63 in ℤ
      have he : ((2 ^ 64 : Nat) : ℤ) / 2 = 2 ^ 63 := by norm_num
      have hz63 : (-2 ^ 63 : ℤ) ≤ z := by linarith [hz0']
      rw [he]; exact hz63
    · -- goal: z < (↑(2^64) + 1) / 2 = 2^63
      have he : ((2 ^ 64 : Nat) : ℤ) = 2 ^ 64 := by norm_num
      rw [he]
      have hhalf : ((2 ^ 64 : ℤ) + 1) / 2 = 2 ^ 63 := by norm_num
      rw [hhalf]; exact hz1
  exact key 64 rfl hz0 hlt

/-- Upper bound on the value of an `I64`. -/
theorem i64_hi (x : Std.I64) : x.val < 2 ^ (64 - 1) := by
  show x.bv.toInt < 2 ^ (64 - 1)
  exact BitVec.toInt_lt (x := x.bv)

/-- Characterization of the outer loop: it returns `true` exactly when every
    point from `x` to `right` is covered. -/
theorem outer_char (ranges : Slice (alloc.vec.Vec Std.I64)) (right : Std.I64)
    (hR : RowsWF ranges) (hlen50 : ranges.val.length ≤ 50) (hr50 : right.val ≤ 50) :
    ∀ (n : Nat) (x : Std.I64), x.val + n = right.val + 1 → 0 < x.val →
      (is_covered_loop0 ranges right x = ok true ↔ AllCovered ranges right x) := by
  intro n
  induction n with
  | zero =>
    intro x hlen _
    -- x.val = right.val + 1, so x > right, vacuous
    have hxgt : right < x := by
      have : x.val = right.val + 1 := by omega
      rw [IScalar.lt_equiv]; omega
    rw [outer_step, outer_body_value, if_neg (not_le.mpr hxgt), bind_tc_ok]
    show (ok true = ok true ↔ AllCovered ranges right x)
    constructor
    · intro _
      intro y hx hy
      have hxgt' : right.val < x.val := by rw [← IScalar.lt_equiv]; exact hxgt
      have hxy : x.val ≤ y.val := by rw [← IScalar.le_equiv]; exact hx
      have hyr : y.val ≤ right.val := by rw [← IScalar.le_equiv]; exact hy
      omega
    · intro hAll
      rfl
  | succ m ih =>
    intro x hlen hpos
    have hxle : x ≤ right := by
      rw [IScalar.le_equiv]; omega
    have hxval : x.val + m = right.val := by omega
    have hx50 : x.val ≤ 50 := by omega
    rw [outer_step, outer_body_value, if_pos hxle]
    rw [inner_start ranges x hR hlen50, bind_tc_ok]
    by_cases hcov : anyCovers ranges x = true
    · rw [if_pos hcov]
      by_cases hxr : x = right
      · -- x = right, only point is x itself, covered
        subst hxr
        rw [if_pos rfl, bind_tc_ok]
        show (ok true = ok true ↔ AllCovered ranges x x)
        constructor
        · intro _
          intro y hx hy
          have : y = x := le_antisymm hy hx
          rw [this]; exact hcov
        · intro hAll
          rfl
      · -- x < right, recurse on x+1
        rw [if_neg hxr]
        have hz1 : x.val + 1 < 2 ^ (64 - 1) := by
          have h2 : (51 : ℤ) < 2 ^ (64 - 1) := by norm_num
          omega
        have hz : (-2 ^ (64 - 1) : ℤ) ≤ x.val + 1 ∧ x.val + 1 < 2 ^ (64 - 1) := by
          refine ⟨?_, hz1⟩
          have := i64_lo x; linarith
        have hz0 : (0 : ℤ) ≤ x.val + 1 := by linarith
        set w : Std.I64 := IScalar.ofIntCore (x.val + 1) (by simpa using hz) with hw
        have hwval : w.val = x.val + 1 := by
          rw [hw]; exact i64_ofIntCore_val (x.val + 1) hz0 hz1
        have hwpos : 0 < w.val := by rw [hwval]; linarith
        have hrec := ih w (by rw [hwval]; omega) hwpos
        -- reduce the outer do-block
        rw [i64_add_one x hz]
        simp only [bind_tc_ok]
        show (is_covered_loop0 ranges right w = ok true ↔ AllCovered ranges right x)
        rw [hrec]
        constructor
        · intro hsub
          intro y hy1 hy2
          rcases lt_or_eq_of_le hy1 with hlt | heq
          · refine hsub y ?_ hy2
            have hxy : x.val < y.val := by rw [← IScalar.lt_equiv]; exact hlt
            rw [IScalar.le_equiv, hwval]; omega
          · rw [← heq]; exact hcov
        · intro hAll y hy1 hy2
          rcases lt_or_eq_of_le hy1 with hlt | heq
          · refine hAll y ?_ hy2
            have hwy : w.val ≤ y.val := by rw [← IScalar.le_equiv]; exact hy1
            rw [hwval] at hwy
            rw [IScalar.le_equiv]; omega
          · subst heq
            exact hAll w (by rw [IScalar.le_equiv, hwval]; omega) hy2
    · -- anyCovers x = false, uncovered point x ∈ [x, right]
      rw [if_neg hcov]
      constructor
      · intro h; exact absurd h (by simp)
      · intro hAll
        exfalso
        have := hAll x le_rfl hxle
        exact hcov this

/-- `anyCovers` is invariant under permutations of the interval list. -/
theorem anyCovers_perm (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
    (hperm : ranges.val.Perm ranges'.val) :
    anyCovers ranges x = anyCovers ranges' x := by
  unfold anyCovers
  exact hperm.any_eq

/-- `AllCovered` is invariant under permutations of the interval list. -/
theorem allCovered_perm (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (right x : Std.I64)
    (hperm : ranges.val.Perm ranges'.val) :
    AllCovered ranges right x ↔ AllCovered ranges' right x := by
  unfold AllCovered
  constructor <;> intro h y hy1 hy2
  · have := h y hy1 hy2
    rwa [anyCovers_perm ranges ranges' y hperm] at this
  · have := h y hy1 hy2
    rwa [anyCovers_perm ranges' ranges y hperm.symm] at this

end Aegis.IsCoveredProof

end -- Aegis.IsCovered.ProofHelpers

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
    sorry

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
    -- Build the local well-formedness condition (every row has length ≥ 2).
    have rowsWF : ∀ (R : Slice (alloc.vec.Vec Std.I64)), RowsWellFormed R →
        Aegis.IsCoveredProof.RowsWF R := by
      intro R hR
      have hwf := hR.2.2
      intro row hrow
      -- find the index of this row
      rw [List.mem_iff_getElem] at hrow
      obtain ⟨i, hi, hmem⟩ := hrow
      obtain ⟨s, e, _hroweq, _hs, _hse, _he⟩ := hwf i hi
      -- rowInts R i = [s, e] has length 2
      have hlen : (R.val[i]).val.length = 2 := by
        have : rowInts (R.val[i]) = [s, e] := by
          -- the row at index i equals the one from IsIntervalAt
          have hget : R.val[i]? = some (R.val[i]) := by
            rw [List.getElem?_eq_getElem hi]
          obtain ⟨row', hrow'eq, hrow'int⟩ := _hroweq
          -- both refer to the same row R.val[i]
          have hreq : R.val[i] = row' := by
            have hh := hrow'eq
            rw [hget] at hh
            exact (Option.some.injEq _ _ ▸ hh)
          rw [hreq]; exact hrow'int
        have hlength := congrArg List.length this
        rw [rowInts, List.length_map] at hlength
        simpa using hlength
      rw [← hmem]; omega
    have hWF1 := rowsWF ranges hR
    have hWF2 := rowsWF ranges' hR'
    -- Extract numeric bounds.
    obtain ⟨hL1, hLr, hR50⟩ := hB
    have hlen1 : 1 ≤ ranges.val.length := hR.1
    have hlen2 : ranges.val.length ≤ 50 := hR.2.1
    have hlen2' : ranges'.val.length ≤ 50 := hR'.2.1
    -- Fuel amount so that left.val + n = right.val + 1.
    set n : Nat := (right.val + 1 - left.val).toNat with hn
    have hfn : left.val + (n : ℤ) = right.val + 1 := by
      have hle : left.val ≤ right.val := hLr
      have : (right.val + 1 - left.val) = ((right.val + 1 - left.val).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      omega
    have hpos : 0 < left.val := hL1
    -- Characterize both loops.
    have hc1 := Aegis.IsCoveredProof.outer_char ranges right hWF1 hlen2 hR50 n left hfn hpos
    have hc2 := Aegis.IsCoveredProof.outer_char ranges' right hWF2 hlen2' hR50 n left hfn hpos
    -- Transport the hypotheses through the reducible definition.
    -- hc1 : (is_covered_loop0 ranges right left = ok true) ↔ AllCovered ranges right left
    -- h   : is_covered_loop0 ranges right left = ok r  (definitionally)
    have hval1 : is_covered_loop0 ranges right left = ok r := h
    have hval2 : is_covered_loop0 ranges' right left = ok r' := h'
    have hib1 : (r = true) ↔ Aegis.IsCoveredProof.AllCovered ranges right left := by
      rw [← hc1, hval1]
      simp
    have hib2 : (r' = true) ↔ Aegis.IsCoveredProof.AllCovered ranges' right left := by
      rw [← hc2, hval2]
      simp
    rw [Aegis.IsCoveredProof.allCovered_perm ranges ranges' right left hperm] at hib1
    -- Now r = true ↔ r' = true.
    have hiff : (r = true) ↔ (r' = true) := by
      rw [hib1, hib2]
    cases r <;> cases r' <;> simp_all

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
