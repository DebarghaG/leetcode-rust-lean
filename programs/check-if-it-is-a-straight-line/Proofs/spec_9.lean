import Aegis.CheckStraightLine.Code.Funs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-
Proof of `spec_9` (check-if-it-is-a-straight-line).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.CheckStraightLine.check_straight_line`

LeetCode problem `check-if-it-is-a-straight-line`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.CheckStraightLine

  open Aegis.CheckStraightLine

  def pts (coordinates : Slice (alloc.vec.Vec Std.I64)) : List (List ℤ) :=
    coordinates.val.map (fun v => v.val.map (fun z => z.val))

  def px (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ) : ℤ :=
    ((pts coordinates).getD i []).getD 0 0

  def py (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ) : ℤ :=
    ((pts coordinates).getD i []).getD 1 0

  def D (coordinates : Slice (alloc.vec.Vec Std.I64)) (i j k : ℕ) : ℤ :=
    (px coordinates j - px coordinates i) * (py coordinates k - py coordinates i) -
      (py coordinates j - py coordinates i) * (px coordinates k - px coordinates i)

  def Dshift (coordinates : Slice (alloc.vec.Vec Std.I64)) (u v : ℤ) (i j k : ℕ) : ℤ :=
    ((px coordinates j + u) - (px coordinates i + u)) *
        ((py coordinates k + v) - (py coordinates i + v)) -
      ((py coordinates j + v) - (py coordinates i + v)) *
        ((px coordinates k + u) - (px coordinates i + u))

  def Dswap (coordinates : Slice (alloc.vec.Vec Std.I64)) (i j k : ℕ) : ℤ :=
    (py coordinates j - py coordinates i) * (px coordinates k - px coordinates i) -
      (px coordinates j - px coordinates i) * (py coordinates k - py coordinates i)

  def Collinear (coordinates : Slice (alloc.vec.Vec Std.I64)) : Prop :=
    ∀ i j k : ℕ, i < j → j < k → k < coordinates.val.length → D coordinates i j k = 0

  def CollinearShift (coordinates : Slice (alloc.vec.Vec Std.I64)) (u v : ℤ) : Prop :=
    ∀ i j k : ℕ, i < j → j < k → k < coordinates.val.length →
      Dshift coordinates u v i j k = 0

  def CollinearSwap (coordinates : Slice (alloc.vec.Vec Std.I64)) : Prop :=
    ∀ i j k : ℕ, i < j → j < k → k < coordinates.val.length →
      Dswap coordinates i j k = 0

  structure Pre (coordinates : Slice (alloc.vec.Vec Std.I64)) : Prop where

    len_ge_two : 2 ≤ coordinates.val.length

    len_le_thousand : coordinates.val.length ≤ 1000

    dims : ∀ i, i < coordinates.val.length → ((pts coordinates).getD i []).length = 2

    x_bounds : ∀ i, i < coordinates.val.length →
      -10000 ≤ px coordinates i ∧ px coordinates i ≤ 10000

    y_bounds : ∀ i, i < coordinates.val.length →
      -10000 ≤ py coordinates i ∧ py coordinates i ≤ 10000

    distinct : ∀ i j, i < j → j < coordinates.val.length →
      ¬ (px coordinates i = px coordinates j ∧ py coordinates i = py coordinates j)

  -- Helper lemmas connecting the compiled loop to the abstract definitions.

  open Aeneas Aeneas.Std Result ControlFlow Error in
 /-- Unfolding equation for the `loop` combinator used in the compiled code. -/
  theorem loop_unfold {α : Type} (body : α → Result (ControlFlow α Bool)) (x : α) :
      loop body x = (do let r ← body x; match r with
        | cont x' => loop body x' | done x => ok x) := by
    conv_lhs => rw [loop]
    congr 1
    funext r
    cases r <;> rfl

  open Aeneas Aeneas.Std Result ControlFlow Error in
 /-- The slice index helper returns the element at `i` when in bounds. -/
  theorem index_usize_eq (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : Usize)
      (hi : (i:ℕ) < coordinates.val.length) :
      coordinates.index_usize i = ok (coordinates.val[i.val]) := by
    unfold Slice.index_usize
    have : coordinates[i]? = some (coordinates.val[i.val]) := by
      show coordinates.val[i.val]? = some (coordinates.val[i.val])
      exact List.getElem?_eq_getElem hi
    rw [this]

  open Aeneas Aeneas.Std Result ControlFlow Error in
 /-- Reduction of the loop body when the index is in bounds. -/
  theorem body_step (coordinates : Slice (alloc.vec.Vec Std.I64)) (n : Usize)
      (x0 y0 dx dy : Std.I64) (i : Usize) (hin : i < n)
      (hi : (i:ℕ) < coordinates.val.length) :
      check_straight_line_loop.body coordinates n x0 y0 dx dy i =
        (do let v ← coordinates.index_usize i
            let xi ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v 0#usize
            let yi ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v 1#usize
            let i1 ← xi - x0
            let i2 ← i1 * dy
            let i3 ← yi - y0
            let i4 ← i3 * dx
            let cross ← i2 - i4
            if (cross != 0#i64) = true then ok (done false)
              else do let i5 ← i + 1#usize; ok (cont i5)) := by
    unfold check_straight_line_loop.body
    rw [if_pos hin]

  open Aeneas Aeneas.Std Result ControlFlow Error in
 /-- The value read as the `x`-coordinate from row `i`, when in bounds. -/
  theorem read_x_eq (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : Usize)
      (hi : (i:ℕ) < coordinates.val.length)
      (hd0 : 0 < ((coordinates.val[(i:ℕ)]).slice.val).length) :
      (do let v ← coordinates.index_usize i
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v 0#usize)
        = ok (((coordinates.val[(i:ℕ)]).slice.val)[0]'hd0) := by
    have key : (do let v ← coordinates.index_usize i; alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v 0#usize)
        = (coordinates.val[(i:ℕ)]).slice.index_usize (⟨0⟩ : Usize) := by
      rw [index_usize_eq coordinates i hi]
      simp only [bind_ok]
      rfl
    rw [key]
    unfold Slice.index_usize
    have h : (coordinates.val[(i:ℕ)]).slice[(⟨0⟩:Usize)]?
        = some (((coordinates.val[(i:ℕ)]).slice.val)[0]'hd0) := by
      show (coordinates.val[(i:ℕ)]).slice.val[(⟨0⟩:Usize).val]? = some _
      exact List.getElem?_eq_getElem hd0
    rw [h]

  open Aeneas Aeneas.Std Result ControlFlow Error in
 /-- The value read as the `y`-coordinate from row `i`, when in bounds. -/
  theorem read_y_eq (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : Usize)
      (hi : (i:ℕ) < coordinates.val.length)
      (hd1 : 1 < ((coordinates.val[(i:ℕ)]).slice.val).length) :
      (do let v ← coordinates.index_usize i
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v 1#usize)
        = ok (((coordinates.val[(i:ℕ)]).slice.val)[1]'hd1) := by
    have key : (do let v ← coordinates.index_usize i; alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v 1#usize)
        = (coordinates.val[(i:ℕ)]).slice.index_usize (1#usize) := by
      rw [index_usize_eq coordinates i hi]
      simp only [bind_ok]
      rfl
    rw [key]
    unfold Slice.index_usize
    have h1 : (1 : ℕ) < ((coordinates.val[(i:ℕ)]).slice.val).length := hd1
    have h : (coordinates.val[(i:ℕ)]).slice[(1#usize)]?
        = some (((coordinates.val[(i:ℕ)]).slice.val)[1]'hd1) := by
      show (coordinates.val[(i:ℕ)]).slice.val[(1#usize).val]? = some _
      exact List.getElem?_eq_getElem h1
    rw [h]

  open Aeneas Aeneas.Std Result ControlFlow Error in
 /-- `px` evaluated at an in-bounds index equals the integer value of the first
coordinate of the corresponding row. -/
  theorem px_eq (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ)
      (hi : i < coordinates.val.length)
      (hd0 : 0 < ((coordinates.val[i]).slice.val).length) :
      px coordinates i = (((coordinates.val[i]).slice.val)[0]'hd0).val := by
    unfold px pts
    have hlen : (List.map (fun z : Std.I64 => z.val) (coordinates.val[i])).length
        = ((coordinates.val[i]).slice.val).length := by
      rw [List.length_map]; rfl
    rw [List.getD_eq_getElem _ [] (by simpa using hi)]
    rw [List.getElem_map]
    rw [List.getD_eq_getElem _ (0 : ℤ) (hlen ▸ hd0)]
    rw [List.getElem_map]
    rfl

  open Aeneas Aeneas.Std Result ControlFlow Error in
 /-- `py` evaluated at an in-bounds index equals the integer value of the second
coordinate of the corresponding row. -/
  theorem py_eq (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ)
      (hi : i < coordinates.val.length)
      (hd1 : 1 < ((coordinates.val[i]).slice.val).length) :
      py coordinates i = (((coordinates.val[i]).slice.val)[1]'hd1).val := by
    unfold py pts
    have hlen : (List.map (fun z : Std.I64 => z.val) (coordinates.val[i])).length
        = ((coordinates.val[i]).slice.val).length := by
      rw [List.length_map]; rfl
    rw [List.getD_eq_getElem _ [] (by simpa using hi)]
    rw [List.getElem_map]
    rw [List.getD_eq_getElem _ (0 : ℤ) (hlen ▸ hd1)]
    rw [List.getElem_map]
    rfl

  open Aeneas Aeneas.Std Result ControlFlow Error in
 /-- Integer collinearity lemma. -/
  theorem collinear_int (ax ay bx byy cx cy x0 y0 dx dy : ℤ)
      (hA : (ax - x0) * dy - (ay - y0) * dx = 0)
      (hB : (bx - x0) * dy - (byy - y0) * dx = 0)
      (hC : (cx - x0) * dy - (cy - y0) * dx = 0)
      (hnd : ¬ (dx = 0 ∧ dy = 0)) :
      (bx - ax) * (cy - ay) - (byy - ay) * (cx - ax) = 0 := by
    have hAB : (bx - ax) * dy - (byy - ay) * dx = 0 := by ring_nf; ring_nf at hA hB; linarith
    have hAC : (cx - ax) * dy - (cy - ay) * dx = 0 := by ring_nf; ring_nf at hA hC; linarith
    rcases not_and_or.mp hnd with hd | hy
    · have key : ((bx - ax) * (cy - ay) - (byy - ay) * (cx - ax)) * dx = 0 := by
        linear_combination (cx - ax) * hAB - (bx - ax) * hAC
      rcases mul_eq_zero.mp key with h | h
      · exact h
      · exact absurd h hd
    · have key : ((bx - ax) * (cy - ay) - (byy - ay) * (cx - ax)) * dy = 0 := by
        linear_combination (cy - ay) * hAB - (byy - ay) * hAC
      rcases mul_eq_zero.mp key with h | h
      · exact h
      · exact absurd h hy

  open Aeneas Aeneas.Std Result ControlFlow Error in
  theorem cb_eq (v : ℤ) :
      Aeneas.Std.IScalar.check_bounds IScalarTy.I64 v = true ↔
        (-2 ^ (IScalarTy.I64.numBits - 1) ≤ v ∧ v < 2 ^ (IScalarTy.I64.numBits - 1)) := by
    unfold Aeneas.Std.IScalar.check_bounds
    simp

  open Aeneas Aeneas.Std Result ControlFlow Error in
  theorem bind_tryMk {β : Type} (v : ℤ)
      (hv : -2 ^ (IScalarTy.I64.numBits - 1) ≤ v ∧ v < 2 ^ (IScalarTy.I64.numBits - 1))
      (f : IScalar IScalarTy.I64 → Result β) :
      Std.bind (Aeneas.Std.IScalar.tryMk IScalarTy.I64 v) f
        = f (Aeneas.Std.IScalar.ofIntCore v hv) := by
    show Std.bind (Result.ofOption (Aeneas.Std.IScalar.tryMkOpt IScalarTy.I64 v) Error.integerOverflow) f = _
    rw [show Aeneas.Std.IScalar.tryMkOpt IScalarTy.I64 v
          = some (Aeneas.Std.IScalar.ofIntCore v hv) from by
      unfold Aeneas.Std.IScalar.tryMkOpt
      rw [dif_pos ((cb_eq v).mpr hv)]]
    show Std.bind (Result.ok (Aeneas.Std.IScalar.ofIntCore v hv)) f = _
    exact bind_ok _ f

  open Aeneas Aeneas.Std Result ControlFlow Error in
  theorem mul_eq_tryMk (x y : IScalar IScalarTy.I64) :
      x * y = Aeneas.Std.IScalar.tryMk IScalarTy.I64 (x.val * y.val) := rfl

  open Aeneas Aeneas.Std Result ControlFlow Error in
  theorem sub_eq_tryMk (x y : IScalar IScalarTy.I64) :
      x - y = Aeneas.Std.IScalar.tryMk IScalarTy.I64 (x.val - y.val) := rfl

  open Aeneas Aeneas.Std Result ControlFlow Error in
  def crossInt (coordinates : Slice (alloc.vec.Vec Std.I64)) (m : ℕ)
      (x0 y0 dx dy : Std.I64) : ℤ :=
    (((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 0 (0#i64)).val
        - x0.val) * dy.val
    - (((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 1 (0#i64)).val
        - y0.val) * dx.val

  open Aeneas Aeneas.Std Result ControlFlow Error in
  def crossRow (row : alloc.vec.Vec Std.I64) (x0 y0 dx dy : Std.I64) :
      Result (IScalar IScalarTy.I64) := do
    let d0 := row.slice.val.getD 0 (0#i64)
    let d1 := row.slice.val.getD 1 (0#i64)
    let i1 ← d0 - x0
    let i2 ← i1 * dy
    let i3 ← d1 - y0
    let i4 ← i3 * dx
    let cross ← i2 - i4
    pure cross

  open Aeneas Aeneas.Std Result ControlFlow Error in
  def crossD (coordinates : Slice (alloc.vec.Vec Std.I64)) (m : ℕ)
      (x0 y0 dx dy : Std.I64) : Result (IScalar IScalarTy.I64) :=
    crossRow (coordinates.val.getD m (default : alloc.vec.Vec Std.I64)) x0 y0 dx dy

  open Aeneas Aeneas.Std Result ControlFlow Error in
  theorem crossRow_eq (row : alloc.vec.Vec Std.I64) (x0 y0 dx dy : Std.I64)
      (hb0 : -10000 ≤ (row.slice.val.getD 0 (0#i64)).val ∧ (row.slice.val.getD 0 (0#i64)).val ≤ 10000)
      (hb1 : -10000 ≤ (row.slice.val.getD 1 (0#i64)).val ∧ (row.slice.val.getD 1 (0#i64)).val ≤ 10000)
      (hx0 : -10000 ≤ x0.val ∧ x0.val ≤ 10000)
      (hy0 : -10000 ≤ y0.val ∧ y0.val ≤ 10000)
      (hdy : -20000 ≤ dy.val ∧ dy.val ≤ 20000)
      (hdx : -20000 ≤ dx.val ∧ dx.val ≤ 20000) :
      crossRow row x0 y0 dx dy
        = ok (Aeneas.Std.IScalar.ofIntCore
            ((((row.slice.val.getD 0 (0#i64)).val - x0.val) * dy.val
              - ((row.slice.val.getD 1 (0#i64)).val - y0.val) * dx.val))
            (by
              have h63 : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 2^63 := rfl
              rw [h63]
              constructor <;> nlinarith [hb0.1, hb0.2, hb1.1, hb1.2, hx0.1, hx0.2, hy0.1, hy0.2,
                hdy.1, hdy.2, hdx.1, hdx.2])) := by
    have h63 : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 2^63 := rfl
    have b1 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ ((row.slice.val.getD 0 (0#i64)).val - x0.val)
        ∧ ((row.slice.val.getD 0 (0#i64)).val - x0.val) < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rw [h63]; constructor <;> nlinarith [hb0.1, hb0.2, hx0.1, hx0.2]
    have b2 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (((row.slice.val.getD 0 (0#i64)).val - x0.val) * dy.val)
        ∧ (((row.slice.val.getD 0 (0#i64)).val - x0.val) * dy.val) < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rw [h63]; constructor <;> nlinarith [hb0.1, hb0.2, hx0.1, hx0.2, hdy.1, hdy.2]
    have b3 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ ((row.slice.val.getD 1 (0#i64)).val - y0.val)
        ∧ ((row.slice.val.getD 1 (0#i64)).val - y0.val) < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rw [h63]; constructor <;> nlinarith [hb1.1, hb1.2, hy0.1, hy0.2]
    have b4 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (((row.slice.val.getD 1 (0#i64)).val - y0.val) * dx.val)
        ∧ (((row.slice.val.getD 1 (0#i64)).val - y0.val) * dx.val) < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rw [h63]; constructor <;> nlinarith [hb1.1, hb1.2, hy0.1, hy0.2, hdx.1, hdx.2]
    have v1 : ((Aeneas.Std.IScalar.ofIntCore ((row.slice.val.getD 0 (0#i64)).val - x0.val) b1) : IScalar IScalarTy.I64).val
        = (row.slice.val.getD 0 (0#i64)).val - x0.val := Aeneas.Std.IScalar.ofInt_val_eq b1
    have v3 : ((Aeneas.Std.IScalar.ofIntCore ((row.slice.val.getD 1 (0#i64)).val - y0.val) b3) : IScalar IScalarTy.I64).val
        = (row.slice.val.getD 1 (0#i64)).val - y0.val := Aeneas.Std.IScalar.ofInt_val_eq b3
    unfold crossRow
    dsimp only
    rw [sub_eq_tryMk (row.slice.val.getD 0 (0#i64)) x0]
    rw [bind_tryMk _ b1]
    rw [mul_eq_tryMk (Aeneas.Std.IScalar.ofIntCore ((row.slice.val.getD 0 (0#i64)).val - x0.val) b1) dy]
    rw [v1]
    rw [bind_tryMk _ b2]
    rw [sub_eq_tryMk (row.slice.val.getD 1 (0#i64)) y0]
    rw [bind_tryMk _ b3]
    rw [mul_eq_tryMk (Aeneas.Std.IScalar.ofIntCore ((row.slice.val.getD 1 (0#i64)).val - y0.val) b3) dx]
    rw [v3]
    rw [bind_tryMk _ b4]
    rw [sub_eq_tryMk (Aeneas.Std.IScalar.ofIntCore (((row.slice.val.getD 0 (0#i64)).val - x0.val) * dy.val) b2)
          (Aeneas.Std.IScalar.ofIntCore (((row.slice.val.getD 1 (0#i64)).val - y0.val) * dx.val) b4)]
    rw [IScalar.ofInt_val_eq b2, IScalar.ofInt_val_eq b4]
    rw [bind_tryMk _ (by
      rw [h63]; constructor <;> nlinarith [hb0.1, hb0.2, hb1.1, hb1.2, hx0.1, hx0.2, hy0.1, hy0.2,
        hdy.1, hdy.2, hdx.1, hdx.2])]
    rfl

  open Aeneas Aeneas.Std Result ControlFlow Error in
  theorem vecIndex_eq (v : alloc.vec.Vec Std.I64) (k : Usize)
      (h : (k : ℕ) < v.slice.val.length) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v (k : Usize)
        = ok (v.slice.val[(k:ℕ)]'h) := by
    show v.slice.index_usize (k : Usize) = ok (v.slice.val[(k:ℕ)]'h)
    unfold Slice.index_usize
    have heq : v.slice[(k : Usize)]? = some (v.slice.val[(k:ℕ)]'h) := by
      show v.slice.val[(k:ℕ)]? = some (v.slice.val[(k:ℕ)]'h)
      exact List.getElem?_eq_getElem h
    rw [heq]

  open Aeneas Aeneas.Std Result ControlFlow Error in
  theorem body_reduces (coordinates : Slice (alloc.vec.Vec Std.I64)) (n : Usize)
      (x0 y0 dx dy : Std.I64) (i : Usize) (hin : i < n)
      (hi : (i : ℕ) < coordinates.val.length)
      (hd0 : 0 < ((coordinates.val[(i:ℕ)]).slice.val).length)
      (hd1 : 1 < ((coordinates.val[(i:ℕ)]).slice.val).length)
      (hb0 : -10000 ≤ ((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val ∧
          ((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val ≤ 10000)
      (hb1 : -10000 ≤ ((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val ∧
          ((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val ≤ 10000)
      (hx0 : -10000 ≤ x0.val ∧ x0.val ≤ 10000)
      (hy0 : -10000 ≤ y0.val ∧ y0.val ≤ 10000)
      (hdy : -20000 ≤ dy.val ∧ dy.val ≤ 20000)
      (hdx : -20000 ≤ dx.val ∧ dx.val ≤ 20000) :
      check_straight_line_loop.body coordinates n x0 y0 dx dy i =
        (if (((((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val) * dy.val)
                - (((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val) * dx.val
              != 0#i64)
            then ok (done false)
            else do let i5 ← i + 1#usize; ok (cont i5)) := by
    rw [body_step coordinates n x0 y0 dx dy i hin hi]
    rw [index_usize_eq coordinates i hi]
    simp only [bind_ok]
    rw [vecIndex_eq (coordinates.val[(i:ℕ)]) (0#usize) hd0,
        vecIndex_eq (coordinates.val[(i:ℕ)]) (1#usize) hd1]
    simp only [bind_ok]
    have hr0 : (coordinates.val[(i:ℕ)]).slice.val[((0#usize : Usize) : ℕ)]'hd0
        = (coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hd0)]; rfl
    have hr1 : (coordinates.val[(i:ℕ)]).slice.val[((1#usize : Usize) : ℕ)]'hd1
        = (coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hd1)]; rfl
    rw [hr0, hr1]
    have h63 : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 2^63 := rfl
    have b1 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val)
        ∧ (((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val) < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rw [h63]; constructor <;> nlinarith [hb0.1, hb0.2, hx0.1, hx0.2]
    have b2 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ ((((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val) * dy.val)
        ∧ ((((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val) * dy.val) < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rw [h63]; constructor <;> nlinarith [hb0.1, hb0.2, hx0.1, hx0.2, hdy.1, hdy.2]
    have b3 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val)
        ∧ (((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val) < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rw [h63]; constructor <;> nlinarith [hb1.1, hb1.2, hy0.1, hy0.2]
    have b4 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val) * dx.val
        ∧ (((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val) * dx.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rw [h63]; constructor <;> nlinarith [hb1.1, hb1.2, hy0.1, hy0.2, hdx.1, hdx.2]
    have v1 : ((Aeneas.Std.IScalar.ofIntCore (((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val) b1) : IScalar IScalarTy.I64).val
        = ((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val := Aeneas.Std.IScalar.ofInt_val_eq b1
    have v3 : ((Aeneas.Std.IScalar.ofIntCore (((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val) b3) : IScalar IScalarTy.I64).val
        = ((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val := Aeneas.Std.IScalar.ofInt_val_eq b3
    rw [sub_eq_tryMk ((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)) x0]
    rw [bind_tryMk _ b1]
    rw [mul_eq_tryMk (Aeneas.Std.IScalar.ofIntCore (((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val) b1) dy]
    rw [v1]
    rw [bind_tryMk _ b2]
    rw [sub_eq_tryMk ((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)) y0]
    rw [bind_tryMk _ b3]
    rw [mul_eq_tryMk (Aeneas.Std.IScalar.ofIntCore (((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val) b3) dx]
    rw [v3]
    rw [bind_tryMk _ b4]
    rw [sub_eq_tryMk (Aeneas.Std.IScalar.ofIntCore ((((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val) * dy.val) b2)
          (Aeneas.Std.IScalar.ofIntCore ((((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val) * dx.val) b4)]
    rw [IScalar.ofInt_val_eq b2, IScalar.ofInt_val_eq b4]
    set bigval : ℤ := (((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val) * dy.val
        - (((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val) * dx.val with hbig
    have bbig : -2 ^ (IScalarTy.I64.numBits - 1) ≤ bigval ∧
        bigval < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rw [h63]; constructor <;> nlinarith [hb0.1, hb0.2, hb1.1, hb1.2, hx0.1, hx0.2, hy0.1, hy0.2,
        hdy.1, hdy.2, hdx.1, hdx.2]
    rw [bind_tryMk bigval bbig]
    have hcond : ((Aeneas.Std.IScalar.ofIntCore bigval bbig) != (0#i64 : Std.I64)) = true
        ↔ (bigval != (0#i64 : Std.I64).val) = true := by
      constructor
      · intro h
        by_cases hc : bigval = (0#i64 : Std.I64).val
        · exfalso
          have hab : (Aeneas.Std.IScalar.ofIntCore bigval bbig) = (0#i64 : Std.I64) :=
            Aeneas.Std.IScalar.val_eq_imp _ _ (by rw [Aeneas.Std.IScalar.ofInt_val_eq]; exact hc)
          rw [hab] at h
          simp at h
        · simpa using h
      · intro h
        have hbig_ne : bigval ≠ (0#i64 : Std.I64).val := by
          intro he
          rw [he] at h
          simp at h
        have hab : ¬ ((Aeneas.Std.IScalar.ofIntCore bigval bbig) = (0#i64 : Std.I64)) := fun hab =>
          hbig_ne (by
            have := congrArg (fun z : Std.I64 => z.val) hab
            rw [Aeneas.Std.IScalar.ofInt_val_eq] at this
            exact this)
        show (!( (Aeneas.Std.IScalar.ofIntCore bigval bbig) == (0#i64 : Std.I64)) = true)
        cases hbeq : ((Aeneas.Std.IScalar.ofIntCore bigval bbig) == (0#i64 : Std.I64)) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp hbeq) hab
    have hceq : (((Aeneas.Std.IScalar.ofIntCore bigval bbig) != (0#i64 : Std.I64)) = true)
        = ((bigval != (0#i64 : Std.I64).val) = true) := propext hcond
    simp only [hceq]

  open Aeneas Aeneas.Std Result ControlFlow Error in
  theorem body_step_out (coordinates : Slice (alloc.vec.Vec Std.I64)) (n : Usize)
      (x0 y0 dx dy : Std.I64) (i : Usize) (hout : ¬ (i < n)) :
      check_straight_line_loop.body coordinates n x0 y0 dx dy i = ok (done true) := by
    unfold check_straight_line_loop.body
    rw [if_neg hout]

  open Aeneas Aeneas.Std Result ControlFlow Error in
  theorem uscalar_succ_ok (i : Std.UScalar Std.UScalarTy.Usize)
      (hj : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits) :
      (i + 1#usize : Result (Std.UScalar Std.UScalarTy.Usize))
        = Result.ok (Aeneas.Std.UScalar.ofNatCore (i.val + 1) hj) := by
    have hadd : (i + 1#usize)
        = Aeneas.Std.UScalar.tryMk Std.UScalarTy.Usize (i.val + 1) := rfl
    rw [hadd]
    unfold Aeneas.Std.UScalar.tryMk
    have hcb : Aeneas.Std.UScalar.check_bounds Std.UScalarTy.Usize (i.val + 1) = true :=
      decide_eq_true_eq.mpr hj
    rw [show Aeneas.Std.UScalar.tryMkOpt Std.UScalarTy.Usize (i.val + 1)
          = some (Aeneas.Std.UScalar.ofNatCore (i.val + 1) hj) from by
      unfold Aeneas.Std.UScalar.tryMkOpt
      rw [dif_pos hcb]]
    exact Result.match.isOk.mp rfl

  open Aeneas Aeneas.Std Result ControlFlow Error in
  theorem loop_char (coordinates : Slice (alloc.vec.Vec Std.I64)) (n : Usize)
      (hn : (n : ℕ) ≤ coordinates.val.length)
      (x0 y0 dx dy : Std.I64) (i : Usize)
      (hx0 : -10000 ≤ x0.val ∧ x0.val ≤ 10000)
      (hy0 : -10000 ≤ y0.val ∧ y0.val ≤ 10000)
      (hdy : -20000 ≤ dy.val ∧ dy.val ≤ 20000)
      (hdx : -20000 ≤ dx.val ∧ dx.val ≤ 20000)
      (hval : ∀ m : ℕ, (i : ℕ) ≤ m → m < (n : ℕ) →
          -10000 ≤ ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 0 (0#i64)).val ∧
          ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 0 (0#i64)).val ≤ 10000 ∧
          -10000 ≤ ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 1 (0#i64)).val ∧
          ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 1 (0#i64)).val ≤ 10000)
      (hlen : ∀ m : ℕ, (i : ℕ) ≤ m → m < (n : ℕ) →
        2 ≤ ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val).length) :
      check_straight_line_loop coordinates n x0 y0 dx dy i = ok true ↔
        ∀ m : ℕ, (i : ℕ) ≤ m → m < (n : ℕ) →
          crossD coordinates m x0 y0 dx dy = ok (0#i64) := by
    have key : ∀ k : ℕ, ∀ i : Usize, ((n : ℕ) - (i : ℕ) = k) →
        (∀ m : ℕ, (i : ℕ) ≤ m → m < (n : ℕ) →
          -10000 ≤ ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 0 (0#i64)).val ∧
          ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 0 (0#i64)).val ≤ 10000 ∧
          -10000 ≤ ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 1 (0#i64)).val ∧
          ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 1 (0#i64)).val ≤ 10000) →
        (∀ m : ℕ, (i : ℕ) ≤ m → m < (n : ℕ) →
          2 ≤ ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val).length) →
        (check_straight_line_loop coordinates n x0 y0 dx dy i = ok true ↔
          ∀ m : ℕ, (i : ℕ) ≤ m → m < (n : ℕ) →
            crossD coordinates m x0 y0 dx dy = ok (0#i64)) := by
      intro k
      induction k with
      | zero =>
        intro i hik hval hlen
        have hin : ¬ (i < n) := by
          intro hlt
          have hlt' : (i : ℕ) < (n : ℕ) := by exact_mod_cast hlt
          have : (n : ℕ) - (i : ℕ) = 0 := hik
          omega
        have hnotin : ¬ ((i : ℕ) < (n : ℕ)) := fun hc => hin (by exact_mod_cast hc)
        constructor
        · intro _
          intro m him hm
          exfalso
          exact hnotin (by omega)
        · intro _
          rw [check_straight_line_loop, loop_unfold]
          rw [body_step_out coordinates n x0 y0 dx dy i hin]
          simp only [bind_ok]
      | succ k ih =>
        intro i hik hval hlen
        by_cases hin : i < n
        case pos =>
          have hi : (i : ℕ) < coordinates.val.length := lt_of_lt_of_le hin hn
          have hrow := hlen (i:ℕ) le_rfl hin
          have hrowe : (coordinates.val.getD (i:ℕ) (default : alloc.vec.Vec Std.I64))
              = coordinates.val[(i:ℕ)] := List.getD_eq_getElem _ _ hi
          rw [hrowe] at hrow
          have hd0 : 0 < ((coordinates.val[(i:ℕ)]).slice.val).length := by omega
          have hd1 : 1 < ((coordinates.val[(i:ℕ)]).slice.val).length := by omega
          have hvi := hval (i:ℕ) le_rfl hin
          have hvie : (-10000 ≤ ((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val ∧
              ((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val ≤ 10000 ∧
              -10000 ≤ ((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val ∧
              ((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val ≤ 10000) := by
            have h0 : ((coordinates.val.getD (i:ℕ) (default : alloc.vec.Vec Std.I64)).slice.val.getD 0 (0#i64))
                = ((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)) := by
              rw [hrowe]
            have h1 : ((coordinates.val.getD (i:ℕ) (default : alloc.vec.Vec Std.I64)).slice.val.getD 1 (0#i64))
                = ((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)) := by
              rw [hrowe]
            rw [h0, h1] at hvi
            exact hvi
          have hb0 : -10000 ≤ ((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val ∧
              ((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val ≤ 10000 := ⟨hvie.1, hvie.2.1⟩
          have hb1 : -10000 ≤ ((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val ∧
              ((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val ≤ 10000 := ⟨hvie.2.2.1, hvie.2.2.2⟩
          have hcrossd : crossD coordinates (i:ℕ) x0 y0 dx dy
              = ok (Aeneas.Std.IScalar.ofIntCore
                  ((((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val) * dy.val
                    - (((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val) * dx.val)
                  (by
                    have h63 : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 2^63 := rfl
                    rw [h63]
                    constructor <;> nlinarith [hb0.1, hb0.2, hb1.1, hb1.2, hx0.1, hx0.2, hy0.1, hy0.2,
                      hdy.1, hdy.2, hdx.1, hdx.2])) := by
            unfold crossD
            have hb0g : -10000 ≤ ((coordinates.val.getD (i:ℕ) (default : alloc.vec.Vec Std.I64)).slice.val.getD 0 (0#i64)).val ∧
                ((coordinates.val.getD (i:ℕ) (default : alloc.vec.Vec Std.I64)).slice.val.getD 0 (0#i64)).val ≤ 10000 :=
              ⟨hvi.1, hvi.2.1⟩
            have hb1g : -10000 ≤ ((coordinates.val.getD (i:ℕ) (default : alloc.vec.Vec Std.I64)).slice.val.getD 1 (0#i64)).val ∧
                ((coordinates.val.getD (i:ℕ) (default : alloc.vec.Vec Std.I64)).slice.val.getD 1 (0#i64)).val ≤ 10000 :=
              ⟨hvi.2.2.1, hvi.2.2.2⟩
            have hcr := crossRow_eq ((coordinates.val.getD (i:ℕ) (default : alloc.vec.Vec Std.I64)))
              x0 y0 dx dy hb0g hb1g hx0 hy0 hdy hdx
            simp only [hrowe] at hcr ⊢
            exact hcr
          have hbody := body_reduces coordinates n x0 y0 dx dy i hin hi hd0 hd1 hb0 hb1 hx0 hy0 hdy hdx
          have hiub : (i : ℕ) + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
            have hin' : (i : ℕ) < (n : ℕ) := by exact_mod_cast hin
            have hnub : (n : ℕ) < 2 ^ Std.UScalarTy.Usize.numBits := UScalar.hmax n
            have : (i : ℕ) + 1 ≤ (n : ℕ) := by omega
            exact lt_of_le_of_lt this hnub
          set jn : Usize := Aeneas.Std.UScalar.ofNatCore ((i : ℕ) + 1) hiub with hjndef
          have hjnval : (jn : ℕ) = (i : ℕ) + 1 := rfl
          have hbody' : check_straight_line_loop.body coordinates n x0 y0 dx dy i =
              (if (((((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val) * dy.val)
                      - (((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val) * dx.val
                    != 0#i64)
                  then ok (done false)
                  else ok (cont jn)) := by
            rw [hbody]
            by_cases hc : ((((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val) * dy.val)
                - (((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val) * dx.val = (0#i64 : Std.I64).val
            · have hcond : ¬ (((((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val) * dy.val)
                      - (((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val) * dx.val
                    != (0#i64 : Std.I64).val) = true := by
                rw [hc]
                simp
              rw [if_neg hcond, if_neg hcond]
              have hsucc := uscalar_succ_ok i hiub
              conv_lhs => rw [hsucc]
              simp only [bind_ok]
              rfl
            · have hne : (((((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val) * dy.val)
                  - (((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val) * dx.val
                  != (0#i64 : Std.I64).val) := by simpa using hc
              rw [if_pos hne, if_pos hne]
          have hik' : (n : ℕ) - (jn : ℕ) = k := by rw [hjnval]; omega
          have hval' : ∀ m : ℕ, (jn : ℕ) ≤ m → m < (n : ℕ) →
              -10000 ≤ ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 0 (0#i64)).val ∧
              ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 0 (0#i64)).val ≤ 10000 ∧
              -10000 ≤ ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 1 (0#i64)).val ∧
              ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 1 (0#i64)).val ≤ 10000 := by
            intro m hm hm2
            exact hval m (by rw [hjnval] at hm; omega) hm2
          have hlen' : ∀ m : ℕ, (jn : ℕ) ≤ m → m < (n : ℕ) →
              2 ≤ ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val).length := by
            intro m hm hm2
            exact hlen m (by rw [hjnval] at hm; omega) hm2
          set bigval_i : ℤ := (((coordinates.val[(i:ℕ)]).slice.val.getD 0 (0#i64)).val - x0.val) * dy.val
              - (((coordinates.val[(i:ℕ)]).slice.val.getD 1 (0#i64)).val - y0.val) * dx.val with hbvi
          have bigval_bounds_i : -2 ^ (IScalarTy.I64.numBits - 1) ≤ bigval_i ∧
              bigval_i < 2 ^ (IScalarTy.I64.numBits - 1) := by
            rw [hbvi]
            have h63 : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 2^63 := rfl
            rw [h63]
            constructor <;> nlinarith [hb0.1, hb0.2, hb1.1, hb1.2, hx0.1, hx0.2, hy0.1, hy0.2,
              hdy.1, hdy.2, hdx.1, hdx.2]
          have heq : check_straight_line_loop coordinates n x0 y0 dx dy i
              = (if (bigval_i != (0#i64 : Std.I64).val) = true then
                  (ok false : Result Bool)
                else check_straight_line_loop coordinates n x0 y0 dx dy jn) := by
            rw [check_straight_line_loop, loop_unfold]
            conv_lhs => rw [hbody']
            split
            · simp only [bind_ok]
            · simp only [bind_ok]
              rfl
          have hcrossd_i : crossD coordinates (i:ℕ) x0 y0 dx dy
              = ok (Aeneas.Std.IScalar.ofIntCore bigval_i
                  (by
                    have h63 : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 2^63 := rfl
                    have hbnd := bigval_bounds_i
                    rw [h63]
                    exact hbnd)) := hcrossd
          have hIH := ih jn hik' hval' hlen'
          by_cases hc : bigval_i = (0#i64 : Std.I64).val
          · have hcond_false : (bigval_i != (0#i64 : Std.I64).val) = true ↔ False := by
              rw [hc]; simp
            have hcrossi : crossD coordinates (i:ℕ) x0 y0 dx dy = ok (0#i64) := by
              rw [hcrossd_i]
              have : (Aeneas.Std.IScalar.ofIntCore bigval_i bigval_bounds_i) = (0#i64 : Std.I64) :=
                Aeneas.Std.IScalar.val_eq_imp _ _ (by rw [Aeneas.Std.IScalar.ofInt_val_eq]; exact hc)
              rw [this]
            have hcf : ¬ ((bigval_i != (0#i64 : Std.I64).val) = true) := by
              simp [hc]
            rw [heq, if_neg hcf]
            rw [hIH]
            constructor
            · intro hall m hm hm2
              rcases Nat.lt_or_ge m ((i:ℕ)+1) with hlt | hge
              · have hmeq : m = (i:ℕ) := by omega
                subst hmeq; exact hcrossi
              · exact hall m (by omega) hm2
            · intro hall m hm hm2
              exact hall m (by omega) hm2
          · have hcrossi_ne : crossD coordinates (i:ℕ) x0 y0 dx dy ≠ ok (0#i64) := by
              rw [hcrossd_i]
              intro hz
              apply hc
              rw [Result.ok.injEq] at hz
              have := congrArg (fun z : Std.I64 => z.val) hz
              simpa using this
            have hzero : ((0#i64 : Std.I64)).val = 0 := rfl
            have hcond_true : ((bigval_i != (0#i64 : Std.I64).val) = true) := by
              by_contra hcon
              apply hc
              have hb : (bigval_i != (0#i64 : Std.I64).val) = false := by
                simpa using hcon
              simpa [beq_iff_eq] using hb
            rw [heq, if_pos hcond_true]
            constructor
            · intro hcontra
              exact absurd hcontra (by simp)
            · intro hall
              exact absurd (hall (i:ℕ) le_rfl hin) hcrossi_ne
        case neg =>
        have hin : ¬ (i < n) := hin
        have hnotin : ¬ ((i : ℕ) < (n : ℕ)) := fun hc => hin (by exact_mod_cast hc)
        rw [check_straight_line_loop, loop_unfold, body_step_out coordinates n x0 y0 dx dy i hin]
        constructor
        · intro _
          intro m him hm
          exfalso
          exact hnotin (by omega)
        · intro _
          simp only [bind_ok]
    exact key ((n : ℕ) - (i : ℕ)) i rfl hval hlen

  open Aeneas Aeneas.Std Result ControlFlow Error in
  theorem crossD_zero_imp (coordinates : Slice (alloc.vec.Vec Std.I64)) (m : ℕ)
      (x0 y0 dx dy : Std.I64)
      (hi : m < coordinates.val.length)
      (hb0 : -10000 ≤ ((coordinates.val[m]).slice.val.getD 0 (0#i64)).val ∧
          ((coordinates.val[m]).slice.val.getD 0 (0#i64)).val ≤ 10000)
      (hb1 : -10000 ≤ ((coordinates.val[m]).slice.val.getD 1 (0#i64)).val ∧
          ((coordinates.val[m]).slice.val.getD 1 (0#i64)).val ≤ 10000)
      (hx0 : -10000 ≤ x0.val ∧ x0.val ≤ 10000)
      (hy0 : -10000 ≤ y0.val ∧ y0.val ≤ 10000)
      (hdy : -20000 ≤ dy.val ∧ dy.val ≤ 20000)
      (hdx : -20000 ≤ dx.val ∧ dx.val ≤ 20000) :
      crossD coordinates m x0 y0 dx dy = ok (0#i64) →
      (((coordinates.val[m]).slice.val.getD 0 (0#i64)).val - x0.val) * dy.val
          - (((coordinates.val[m]).slice.val.getD 1 (0#i64)).val - y0.val) * dx.val = 0 := by
    intro hcr
    have hrowe : (coordinates.val.getD m (default : alloc.vec.Vec Std.I64))
        = coordinates.val[m] := List.getD_eq_getElem _ _ hi
    have hcr_eq := crossRow_eq (coordinates.val[m]) x0 y0 dx dy hb0 hb1 hx0 hy0 hdy hdx
    rw [crossD, hrowe, hcr_eq] at hcr
    rw [Result.ok.injEq] at hcr
    have hval := congrArg (fun z : Std.I64 => z.val) hcr
    simp only [Aeneas.Std.IScalar.ofInt_val_eq] at hval
    exact hval

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1], interpreted as mathematical integers. For 0 <= i,j,k < n define D(i,j,k) = (x_j - x_i)*(y_k - y_i) - (y_j - y_i)*(x_k - x_i). Whenever the function returns a result r, r = true if and only if for every i,j,k with 0 <= i < j < k < n, D(i,j,k) = 0. When n = 2 this condition is vacuous and r must be true.
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_1 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r →
        (r = true ↔ Collinear coordinates) ∧ (coordinates.val.length = 2 → r = true) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r →
          (r = true ↔ Collinear coordinates) ∧ (coordinates.val.length = 2 → r = true)) := by
    sorry

  /-- Under the preconditions, the function returns a result r (some Bool); in particular it does not fail by overflow, out-of-bounds indexing, or panic.
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_2 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∃ r : Bool, check_straight_line coordinates = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∃ r : Bool, check_straight_line coordinates = ok r) := by
    sorry

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1]. Define D(i,j,k) = (x_j - x_i)*(y_k - y_i) - (y_j - y_i)*(x_k - x_i). Whenever the function returns a result r, if r = false then there exist indices i,j,k with 0 <= i < j < k < n such that D(i,j,k) != 0.
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_3 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r → r = false →
        ∃ i j k : ℕ, i < j ∧ j < k ∧ k < coordinates.val.length ∧
          D coordinates i j k ≠ 0 := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r → r = false →
          ∃ i j k : ℕ, i < j ∧ j < k ∧ k < coordinates.val.length ∧
            D coordinates i j k ≠ 0) := by
    sorry

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1]. Whenever the function returns a result r, if r = true then for every i with 0 <= i < n, (x_i - x_0)*(y_1 - y_0) = (y_i - y_0)*(x_1 - x_0).
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_4 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r → r = true →
        ∀ i : ℕ, i < coordinates.val.length →
          (px coordinates i - px coordinates 0) * (py coordinates 1 - py coordinates 0) =
            (py coordinates i - py coordinates 0) * (px coordinates 1 - px coordinates 0) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r → r = true →
          ∀ i : ℕ, i < coordinates.val.length →
            (px coordinates i - px coordinates 0) * (py coordinates 1 - py coordinates 0) =
              (py coordinates i - py coordinates 0) * (px coordinates 1 - px coordinates 0)) := by
    sorry

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1]. Whenever the function returns a result r, if r = false then n >= 3 and there exists an index i with 2 <= i < n such that (x_i - x_0)*(y_1 - y_0) != (y_i - y_0)*(x_1 - x_0).
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_5 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r → r = false →
        3 ≤ coordinates.val.length ∧
          ∃ i : ℕ, 2 ≤ i ∧ i < coordinates.val.length ∧
            (px coordinates i - px coordinates 0) * (py coordinates 1 - py coordinates 0) ≠
              (py coordinates i - py coordinates 0) * (px coordinates 1 - px coordinates 0) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r → r = false →
          3 ≤ coordinates.val.length ∧
            ∃ i : ℕ, 2 ≤ i ∧ i < coordinates.val.length ∧
              (px coordinates i - px coordinates 0) * (py coordinates 1 - py coordinates 0) ≠
                (py coordinates i - py coordinates 0) * (px coordinates 1 - px coordinates 0)) := by
    sorry

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1]. Define D(i,j,k) = (x_j - x_i)*(y_k - y_i) - (y_j - y_i)*(x_k - x_i). Whenever the function returns a result r, for every permutation pi of {0,...,n-1}, r = true if and only if for every a,b,c with 0 <= a < b < c < n, D(pi(a), pi(b), pi(c)) = 0.
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_6 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r →
        ∀ π : Equiv.Perm (Fin coordinates.val.length),
          (r = true ↔
            ∀ a b c : Fin coordinates.val.length, a < b → b < c →
              D coordinates (π a) (π b) (π c) = 0) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r →
          ∀ π : Equiv.Perm (Fin coordinates.val.length),
            (r = true ↔
              ∀ a b c : Fin coordinates.val.length, a < b → b < c →
                D coordinates (π a) (π b) (π c) = 0)) := by
    sorry

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1]. Whenever the function returns a result r, for every pair of integers (u,v) such that -10000 <= x_i + u <= 10000 and -10000 <= y_i + v <= 10000 for all i with 0 <= i < n, r = true if and only if the translated points (x_i + u, y_i + v) are collinear, i.e., for every 0 <= i < j < k < n, ((x_j + u) - (x_i + u))*((y_k + v) - (y_i + v)) - ((y_j + v) - (y_i + v))*((x_k + u) - (x_i + u)) = 0.
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_7 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r →
        ∀ u v : ℤ,
          (∀ i : ℕ, i < coordinates.val.length →
            -10000 ≤ px coordinates i + u ∧ px coordinates i + u ≤ 10000) →
          (∀ i : ℕ, i < coordinates.val.length →
            -10000 ≤ py coordinates i + v ∧ py coordinates i + v ≤ 10000) →
          (r = true ↔ CollinearShift coordinates u v) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r →
          ∀ u v : ℤ,
            (∀ i : ℕ, i < coordinates.val.length →
              -10000 ≤ px coordinates i + u ∧ px coordinates i + u ≤ 10000) →
            (∀ i : ℕ, i < coordinates.val.length →
              -10000 ≤ py coordinates i + v ∧ py coordinates i + v ≤ 10000) →
            (r = true ↔ CollinearShift coordinates u v)) := by
    sorry

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1]. Whenever the function returns a result r, r = true if and only if the reflected points (y_i, x_i) are collinear, i.e., for every 0 <= i < j < k < n, (y_j - y_i)*(x_k - x_i) - (x_j - x_i)*(y_k - y_i) = 0.
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_8 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r →
        (r = true ↔ CollinearSwap coordinates) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r →
          (r = true ↔ CollinearSwap coordinates)) := by
    sorry

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1]. Define D(i,j,k) = (x_j - x_i)*(y_k - y_i) - (y_j - y_i)*(x_k - x_i). Whenever the function returns a result r, if there exist indices i,j,k with 0 <= i < j < k < n such that D(i,j,k) != 0, then r = false.
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_9 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r →
        (∃ i j k : ℕ, i < j ∧ j < k ∧ k < coordinates.val.length ∧
            D coordinates i j k ≠ 0) →
          r = false := by
    intro r hr hex
    by_contra hrfalse
    -- so r = true
    have hrtrue : r = true := by
      cases r with
      | false => exact absurd rfl hrfalse
      | true => rfl
    subst hrtrue
    obtain ⟨i, j, k, hij, jkk, kk, hDne⟩ := hex
    -- length ≥ 3
    have hlen3 : 3 ≤ coordinates.val.length := by omega
    -- the slice length equals val length
    have hn : (Slice.len coordinates : ℕ) = coordinates.val.length := rfl
    -- bounds for indices 0, 1, i, j, k
    have h0 : (0 : ℕ) < coordinates.val.length := by omega
    have h1 : (1 : ℕ) < coordinates.val.length := by omega
    -- dimension facts: each row has length exactly 2
    have hdimlen : ∀ m : ℕ, ∀ hm : m < coordinates.val.length,
        ((coordinates.val[m]'hm).slice.val).length = 2 := by
      intro m hm
      have hd := h.dims m hm
      have hpl : m < (pts coordinates).length := by rw [pts, List.length_map]; exact hm
      have hsub : (pts coordinates).getD m [] = (coordinates.val[m]'hm).val.map (fun z => z.val) := by
        rw [List.getD_eq_getElem (pts coordinates) [] hpl]
        simp only [pts, List.getElem_map]
      have hsl : (coordinates.val[m]'hm).slice.val = (coordinates.val[m]'hm).val := rfl
      rw [hsl]
      rw [hsub] at hd
      rw [List.length_map] at hd
      exact hd
    have hd0all : ∀ m : ℕ, ∀ hm : m < coordinates.val.length,
        0 < ((coordinates.val[m]'hm).slice.val).length := by
      intro m hm; rw [hdimlen m hm]; omega
    have hd1all : ∀ m : ℕ, ∀ hm : m < coordinates.val.length,
        1 < ((coordinates.val[m]'hm).slice.val).length := by
      intro m hm; rw [hdimlen m hm]; omega
    -- relate the `getD 0 0` value to `px`
    have hpxval : ∀ m : ℕ, ∀ hm : m < coordinates.val.length,
        ((coordinates.val[m]'hm).slice.val.getD 0 (default : Std.I64)).val = px coordinates m := by
      intro m hm
      have heq : (coordinates.val[m]'hm).slice.val.getD 0 (default : Std.I64)
          = ((coordinates.val[m]'hm).slice.val)[0]'(hd0all m hm) := by
        rw [List.getD_eq_getElem ((coordinates.val[m]'hm).slice.val) (default : Std.I64) (hd0all m hm)]
      rw [heq, px_eq coordinates m hm (hd0all m hm)]
    have hpyval : ∀ m : ℕ, ∀ hm : m < coordinates.val.length,
        ((coordinates.val[m]'hm).slice.val.getD 1 (default : Std.I64)).val = py coordinates m := by
      intro m hm
      have heq : (coordinates.val[m]'hm).slice.val.getD 1 (default : Std.I64)
          = ((coordinates.val[m]'hm).slice.val)[1]'(hd1all m hm) := by
        rw [List.getD_eq_getElem ((coordinates.val[m]'hm).slice.val) (default : Std.I64) (hd1all m hm)]
      rw [heq, py_eq coordinates m hm (hd1all m hm)]
    -- bounds for px/py at every in-range index
    have hpxb : ∀ m : ℕ, m < coordinates.val.length →
        -10000 ≤ px coordinates m ∧ px coordinates m ≤ 10000 := fun m hm => h.x_bounds m hm
    have hpyb : ∀ m : ℕ, m < coordinates.val.length →
        -10000 ≤ py coordinates m ∧ py coordinates m ≤ 10000 := fun m hm => h.y_bounds m hm
    -- the base point values and direction (as integer values)
    set xv0 : Std.I64 := ((coordinates.val[0]'h0).slice.val)[0]'(hd0all 0 h0) with hxv0def
    set yv0 : Std.I64 := ((coordinates.val[0]'h0).slice.val)[1]'(hd1all 0 h0) with hyv0def
    set xv1 : Std.I64 := ((coordinates.val[1]'h1).slice.val)[0]'(hd0all 1 h1) with hxv1def
    set yv1 : Std.I64 := ((coordinates.val[1]'h1).slice.val)[1]'(hd1all 1 h1) with hyv1def
    have h63 : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 2^63 := rfl
    -- connect xv0/xv1/yv0/yv1 values to px/py at indices 0,1
    have hxv0px : xv0.val = px coordinates 0 := by
      rw [← hpxval 0 h0,
        List.getD_eq_getElem ((coordinates.val[0]'h0).slice.val) (default : Std.I64) (hd0all 0 h0)]
    have hxv1px : xv1.val = px coordinates 1 := by
      rw [← hpxval 1 h1,
        List.getD_eq_getElem ((coordinates.val[1]'h1).slice.val) (default : Std.I64) (hd0all 1 h1)]
    have hyv0py : yv0.val = py coordinates 0 := by
      rw [← hpyval 0 h0,
        List.getD_eq_getElem ((coordinates.val[0]'h0).slice.val) (default : Std.I64) (hd1all 0 h0)]
    have hyv1py : yv1.val = py coordinates 1 := by
      rw [← hpyval 1 h1,
        List.getD_eq_getElem ((coordinates.val[1]'h1).slice.val) (default : Std.I64) (hd1all 1 h1)]
    have hbdx : -2 ^ (IScalarTy.I64.numBits - 1) ≤ xv1.val - xv0.val ∧
        xv1.val - xv0.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rw [h63]; constructor <;>
        nlinarith [h.x_bounds 0 h0, h.x_bounds 1 h1, hxv0px, hxv1px]
    have hbdy : -2 ^ (IScalarTy.I64.numBits - 1) ≤ yv1.val - yv0.val ∧
        yv1.val - yv0.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rw [h63]; constructor <;>
        nlinarith [h.y_bounds 0 h0, h.y_bounds 1 h1, hyv0py, hyv1py]
    set dx : Std.I64 := Aeneas.Std.IScalar.ofIntCore (xv1.val - xv0.val) hbdx with hdxdef
    set dy : Std.I64 := Aeneas.Std.IScalar.ofIntCore (yv1.val - yv0.val) hbdy with hdydef
    have hdxval : dx.val = xv1.val - xv0.val := Aeneas.Std.IScalar.ofInt_val_eq hbdx
    have hdyval : dy.val = yv1.val - yv0.val := Aeneas.Std.IScalar.ofInt_val_eq hbdy
    -- the loop start index
    -- unfold check_straight_line
    have hnotle : ¬ (Slice.len coordinates ≤ 2#usize) := by
      intro hc
      have hc2 : (Slice.len coordinates : ℕ) ≤ (2#usize : ℕ) := by exact_mod_cast hc
      have hlen2 : (2 : ℕ) < (Slice.len coordinates : ℕ) := by rw [hn]; omega
      have h2eq : ((2#usize : Std.Usize) : ℕ) = 2 := rfl
      rw [h2eq] at hc2
      omega
    -- the subtractions reduce to `ok dx` / `ok dy`
    have hsubdx : (xv1 - xv0 : Result (IScalar IScalarTy.I64)) = Result.ok dx := by
      rw [sub_eq_tryMk]
      have hopt : Aeneas.Std.IScalar.tryMkOpt IScalarTy.I64 (xv1.val - xv0.val)
          = some (Aeneas.Std.IScalar.ofIntCore (xv1.val - xv0.val) hbdx) := by
        unfold Aeneas.Std.IScalar.tryMkOpt
        rw [dif_pos ((cb_eq (xv1.val - xv0.val)).mpr hbdx)]
      rw [show Aeneas.Std.IScalar.tryMk IScalarTy.I64 (xv1.val - xv0.val)
            = Result.ofOption (Aeneas.Std.IScalar.tryMkOpt IScalarTy.I64 (xv1.val - xv0.val))
                Error.integerOverflow from rfl, hopt]
      rfl
    have hsubdy : (yv1 - yv0 : Result (IScalar IScalarTy.I64)) = Result.ok dy := by
      rw [sub_eq_tryMk]
      have hopt : Aeneas.Std.IScalar.tryMkOpt IScalarTy.I64 (yv1.val - yv0.val)
          = some (Aeneas.Std.IScalar.ofIntCore (yv1.val - yv0.val) hbdy) := by
        unfold Aeneas.Std.IScalar.tryMkOpt
        rw [dif_pos ((cb_eq (yv1.val - yv0.val)).mpr hbdy)]
      rw [show Aeneas.Std.IScalar.tryMk IScalarTy.I64 (yv1.val - yv0.val)
            = Result.ofOption (Aeneas.Std.IScalar.tryMkOpt IScalarTy.I64 (yv1.val - yv0.val))
                Error.integerOverflow from rfl, hopt]
      rfl
    have hunfold : check_straight_line coordinates
        = check_straight_line_loop coordinates (Slice.len coordinates) xv0 yv0 dx dy 2#usize := by
      unfold check_straight_line
      dsimp only
      rw [if_neg hnotle]
      -- compute the reads
      rw [index_usize_eq coordinates 0#usize h0]
      simp only [bind_ok]
      rw [index_usize_eq coordinates 1#usize h1]
      simp only [bind_ok, show ((0#usize : Std.Usize):ℕ) = 0 from rfl,
        show ((1#usize : Std.Usize):ℕ) = 1 from rfl]
      rw [vecIndex_eq (coordinates.val[0]'h0) (0#usize) (hd0all 0 h0),
          vecIndex_eq (coordinates.val[0]'h0) (1#usize) (hd1all 0 h0),
          vecIndex_eq (coordinates.val[1]'h1) (0#usize) (hd0all 1 h1),
          vecIndex_eq (coordinates.val[1]'h1) (1#usize) (hd1all 1 h1)]
      simp only [bind_ok, show ((0#usize : Std.Usize):ℕ) = 0 from rfl,
        show ((1#usize : Std.Usize):ℕ) = 1 from rfl]
      -- now substitute x0=xv0, y0=yv0, x1=xv1, y1=yv1 and the direction subtractions
      have e0x : ((coordinates.val[0]'h0).slice.val)[0]'(hd0all 0 h0) = xv0 := rfl
      have e0y : ((coordinates.val[0]'h0).slice.val)[1]'(hd1all 0 h0) = yv0 := rfl
      have e1x : ((coordinates.val[1]'h1).slice.val)[0]'(hd0all 1 h1) = xv1 := rfl
      have e1y : ((coordinates.val[1]'h1).slice.val)[1]'(hd1all 1 h1) = yv1 := rfl
      rw [e0x, e0y, e1x, e1y, hsubdx, hsubdy]
      simp only [bind_ok]
    -- from hr and hunfold: the loop characterisation gives crossD = 0 for all m in [2, n)
    have hloop : check_straight_line_loop coordinates (Slice.len coordinates) xv0 yv0 dx dy 2#usize
        = ok true := by
      rw [← hunfold]; exact hr
    -- bounds needed for loop_char
    have hx0b : -10000 ≤ xv0.val ∧ xv0.val ≤ 10000 := by
      rw [hxv0px]; exact h.x_bounds 0 h0
    have hy0b : -10000 ≤ yv0.val ∧ yv0.val ≤ 10000 := by
      rw [hyv0py]; exact h.y_bounds 0 h0
    have hdyb : -20000 ≤ dy.val ∧ dy.val ≤ 20000 := by
      rw [hdyval]; constructor <;>
        nlinarith [h.y_bounds 0 h0, h.y_bounds 1 h1, hyv0py, hyv1py]
    have hdxb : -20000 ≤ dx.val ∧ dx.val ≤ 20000 := by
      rw [hdxval]; constructor <;>
        nlinarith [h.x_bounds 0 h0, h.x_bounds 1 h1, hxv0px, hxv1px]
    -- value/bound facts for every in-range index m
    have hval : ∀ m : ℕ, ((2#usize : Std.Usize) : ℕ) ≤ m → m < (Slice.len coordinates : ℕ) →
        -10000 ≤ ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 0 (0#i64)).val ∧
        ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 0 (0#i64)).val ≤ 10000 ∧
        -10000 ≤ ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 1 (0#i64)).val ∧
        ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val.getD 1 (0#i64)).val ≤ 10000 := by
      intro m hm1 hm2
      have hm : m < coordinates.val.length := by
        have : ((2#usize : Std.Usize) : ℕ) = 2 := rfl
        rw [hn] at hm2
        omega
      have hrowe : (coordinates.val.getD m (default : alloc.vec.Vec Std.I64))
          = coordinates.val[m] := List.getD_eq_getElem _ _ hm
      have hd0 : 0 < ((coordinates.val[m]).slice.val).length := by
        have := hdimlen m hm; omega
      have hd1 : 1 < ((coordinates.val[m]).slice.val).length := by
        have := hdimlen m hm; omega
      have hb0 : ((coordinates.val[m]).slice.val.getD 0 (0#i64)).val = px coordinates m := by
        rw [List.getD_eq_getElem ((coordinates.val[m]).slice.val) (0#i64) hd0, ← px_eq coordinates m hm hd0]
      have hb1 : ((coordinates.val[m]).slice.val.getD 1 (0#i64)).val = py coordinates m := by
        rw [List.getD_eq_getElem ((coordinates.val[m]).slice.val) (0#i64) hd1, ← py_eq coordinates m hm hd1]
      rw [hrowe]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hb0]; exact (h.x_bounds m hm).1
      · rw [hb0]; exact (h.x_bounds m hm).2
      · rw [hb1]; exact (h.y_bounds m hm).1
      · rw [hb1]; exact (h.y_bounds m hm).2
    have hlen : ∀ m : ℕ, ((2#usize : Std.Usize) : ℕ) ≤ m → m < (Slice.len coordinates : ℕ) →
        2 ≤ ((coordinates.val.getD m (default : alloc.vec.Vec Std.I64)).slice.val).length := by
      intro m hm1 hm2
      have hm : m < coordinates.val.length := by
        have : ((2#usize : Std.Usize) : ℕ) = 2 := rfl
        rw [hn] at hm2
        omega
      have hrowe : (coordinates.val.getD m (default : alloc.vec.Vec Std.I64))
          = coordinates.val[m] := List.getD_eq_getElem _ _ hm
      rw [hrowe]; have := hdimlen m hm; omega
    -- apply loop characterisation
    have hnle : (Slice.len coordinates : ℕ) ≤ coordinates.val.length := le_of_eq hn
    have hcross := (loop_char coordinates (Slice.len coordinates) hnle xv0 yv0 dx dy (2#usize)
      hx0b hy0b hdyb hdxb hval hlen).mp hloop
    -- The three collinear equations through base point (px 0, py 0).
    -- Note xv0.val = px 0, yv0.val = py 0, dx.val, dy.val.
    have hpx0 : px coordinates 0 = xv0.val := by rw [hxv0px]
    have hpy0 : py coordinates 0 = yv0.val := by rw [hyv0py]
    -- collinearity: for indices p with 2 ≤ p < n, point p lies on the line through base.
    -- Build the three hypotheses needed for collinear_int.
    -- i could be < 2, so we need a constraint valid for all p in [0,n): at p=0,1 it's trivial.
    -- General constraint at any in-range index p.
    have hgen : ∀ p : ℕ, p < coordinates.val.length →
        (px coordinates p - px coordinates 0) * dy.val - (py coordinates p - py coordinates 0) * dx.val = 0 := by
      intro p hp
      have h2eq : ((2#usize : Std.Usize) : ℕ) = 2 := rfl
      rcases Nat.lt_or_ge p 2 with hlt | hge
      · -- p = 0 or p = 1: trivial
        have hp01 : p = 0 ∨ p = 1 := by omega
        rcases hp01 with rfl | rfl
        · ring
        · -- p = 1: (px1 - px0)*dy - (py1 - py0)*dx = dx*dy - dy*dx = 0
          rw [← hxv1px, ← hyv1py, ← hxv0px, ← hyv0py, hdxval, hdyval]; ring
      · -- p ≥ 2: use the crossD condition from the loop
        have hp2 : ((2#usize : Std.Usize) : ℕ) ≤ p := by omega
        have hcr := hcross p hp2 hp
        have hd0 : 0 < ((coordinates.val[p]).slice.val).length := by have := hdimlen p hp; omega
        have hd1 : 1 < ((coordinates.val[p]).slice.val).length := by have := hdimlen p hp; omega
        have hge0 : ((coordinates.val[p]).slice.val.getD 0 (0#i64)).val = px coordinates p := by
          rw [List.getD_eq_getElem ((coordinates.val[p]).slice.val) (0#i64) hd0, ← px_eq coordinates p hp hd0]
        have hge1 : ((coordinates.val[p]).slice.val.getD 1 (0#i64)).val = py coordinates p := by
          rw [List.getD_eq_getElem ((coordinates.val[p]).slice.val) (0#i64) hd1, ← py_eq coordinates p hp hd1]
        have hb0 : -10000 ≤ ((coordinates.val[p]).slice.val.getD 0 (0#i64)).val ∧
            ((coordinates.val[p]).slice.val.getD 0 (0#i64)).val ≤ 10000 := by
          rw [List.getD_eq_getElem ((coordinates.val[p]).slice.val) (0#i64) hd0, ← px_eq coordinates p hp hd0]
          exact h.x_bounds p hp
        have hb1 : -10000 ≤ ((coordinates.val[p]).slice.val.getD 1 (0#i64)).val ∧
            ((coordinates.val[p]).slice.val.getD 1 (0#i64)).val ≤ 10000 := by
          rw [List.getD_eq_getElem ((coordinates.val[p]).slice.val) (0#i64) hd1, ← py_eq coordinates p hp hd1]
          exact h.y_bounds p hp
        have hthis := crossD_zero_imp coordinates p xv0 yv0 dx dy hp hb0 hb1 hx0b hy0b hdyb hdxb hcr
        rw [hge0, hge1] at hthis
        rw [hpx0, hpy0]
        exact hthis
    -- not both direction components vanish
    have hnd : ¬ (dx.val = 0 ∧ dy.val = 0) := by
      rintro ⟨hdxz, hdyz⟩
      have hd01 : (0 : ℕ) < 1 := by omega
      have hd1k : (1 : ℕ) < coordinates.val.length := h1
      have hdist := h.distinct 0 1 hd01 hd1k
      apply hdist
      refine ⟨?_, ?_⟩
      · rw [← hxv0px, ← hxv1px]; omega
      · rw [← hyv0py, ← hyv1py]; omega
    -- the three collinear equations
    have hAi := hgen i (by omega)
    have hAj := hgen j (by omega)
    have hAk := hgen k (by omega)
    -- apply integer collinearity lemma
    have hzero : (px coordinates j - px coordinates i) * (py coordinates k - py coordinates i)
        - (py coordinates j - py coordinates i) * (px coordinates k - px coordinates i) = 0 :=
      collinear_int (px coordinates i) (py coordinates i) (px coordinates j) (py coordinates j)
        (px coordinates k) (py coordinates k) (px coordinates 0) (py coordinates 0) dx.val dy.val
        hAi hAj hAk hnd
    exact hDne hzero

  theorem spec_9_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r →
          (∃ i j k : ℕ, i < j ∧ j < k ∧ k < coordinates.val.length ∧
              D coordinates i j k ≠ 0) →
            r = false) := by
    sorry

  end AegisSpec.CheckStraightLine
