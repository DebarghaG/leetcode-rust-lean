import Aegis.CheckStraightLine.Code.Funs

/-
Proof of `spec_4` (check-if-it-is-a-straight-line).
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

  /-! ### Helper lemmas for `check_straight_line` -/

  namespace Helpers

  open Aeneas Aeneas.Std Result ControlFlow Error

 /-- One step of the loop body, as a clean equation. -/
  theorem loop_body_eq
      (coordinates : Slice (alloc.vec.Vec Std.I64)) (n : Std.Usize) (x0 y0 dx dy : Std.I64)
      (i : Std.Usize) :
      check_straight_line_loop.body coordinates n x0 y0 dx dy i =
        (if i < n then
          do
            let v ← coordinates.index_usize i
            let xi ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v 0#usize
            let yi ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v 1#usize
            let i1 ← xi - x0
            let i2 ← i1 * dy
            let i3 ← yi - y0
            let i4 ← i3 * dx
            let cross ← i2 - i4
            if (cross != 0#i64) = true then ok (done false)
            else do let i5 ← i + 1#usize; ok (cont i5)
          else ok (done true)) := rfl

 /-- Generic unfolding equation for the Aeneas `loop` combinator. -/
  theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (i : α) :
      Aeneas.Std.loop body i = (do let r ← body i; match r with
        | cont x => Aeneas.Std.loop body x
        | done x => ok x) := by
      rw [Aeneas.Std.loop]
      rfl

 /-- Unfolding equation for the whole loop, with recursive self-calls. -/
  theorem loop_eq
      (coordinates : Slice (alloc.vec.Vec Std.I64)) (n : Std.Usize) (x0 y0 dx dy : Std.I64)
      (i : Std.Usize) :
      check_straight_line_loop coordinates n x0 y0 dx dy i =
        (do let r ← check_straight_line_loop.body coordinates n x0 y0 dx dy i
            match r with
              | cont x => Aeneas.Std.loop (fun i1 => check_straight_line_loop.body coordinates n x0 y0 dx dy i1) x
              | done x => ok x) := by
      rw [check_straight_line_loop.eq_1, loop_unfold]
      congr 1
      funext r
      cases r <;> rfl

 /-- The raw vector index access reduces to `index_usize`. -/
  theorem vec_index_eq (v : alloc.vec.Vec Std.I64) (k : Std.Usize) :
      (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v k :
        Result Std.I64) = v.index_usize k := rfl

 /-- `index_usize` on a valid index returns the element. -/
  theorem index_usize_eq {α : Type} (v : Slice α) (i : Std.Usize) (hi : (i : ℕ) < v.val.length) :
      (v.index_usize i : Result α) = Result.ok (v.val[i.val]'hi) := by
      unfold Slice.index_usize
      have hv : (v[(i : Std.Usize)]? : Option α) = some (v.val[i.val]'hi) := by
        exact List.getElem?_eq_getElem hi
      rw [hv]

 /-- `index_usize` on a valid index of a `Vec` returns the element. -/
  theorem vec_index_usize_eq (v : alloc.vec.Vec Std.I64) (k : Std.Usize)
      (hk : (k : ℕ) < v.val.length) :
      (v.index_usize k : Result Std.I64) = Result.ok (v.val[k.val]'hk) := by
      have hv : (v[(k.val : ℕ)]? : Option Std.I64) = some (v.val[k.val]'hk) :=
        List.getElem?_eq_getElem hk
      unfold alloc.vec.Vec.index_usize
      rw [hv]

 /-- The `ℤ` coordinate value at row `j`, column `k`, matching `px`/`py`. -/
  def coordZ (coordinates : Slice (alloc.vec.Vec Std.I64)) (j k : ℕ) : ℤ :=
    (((pts coordinates).getD j []).getD k 0)

  def crossZ (coordinates : Slice (alloc.vec.Vec Std.I64)) (j : ℕ) (x0 y0 dx dy : ℤ) : ℤ :=
    (coordZ coordinates j 0 - x0) * dy - (coordZ coordinates j 1 - y0) * dx

 /-- The loop correctness predicate: all crosses from `i` up to `n` vanish. -/
  def AllCrossZero (coordinates : Slice (alloc.vec.Vec Std.I64)) (n : Std.Usize)
      (x0 y0 dx dy : ℤ) (i : Std.Usize) : Prop :=
    ∀ j : ℕ, (i : ℕ) ≤ j → j < (n : ℕ) → crossZ coordinates j x0 y0 dx dy = 0

 /-- Helper: reading a mapped list by index. -/
  theorem map_getD_eq {α β : Type} (f : α → β) (d : β) (l : List α) (k : ℕ)
      (hk : k < l.length) : (l.map f).getD k d = f (l[k]) := by
    have hk' : k < (l.map f).length := by simpa using hk
    rw [List.getD_eq_getElem _ _ hk', List.getElem_map]

 /-- `coordZ` at a valid index reads off the raw integer coordinate value. -/
  theorem coordZ_eq_raw (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ)
      (hi : i < coordinates.val.length) (k : ℕ) (hk : k < (coordinates.val[i]'hi).val.length) :
      coordZ coordinates i k = ((coordinates.val[i]'hi).val[k]'hk).val := by
      unfold coordZ pts
      have hi2 : i < (List.map (fun v => v.val.map (fun z => z.val)) coordinates.val).length := by
        simpa using hi
      rw [List.getD_eq_getElem _ _ hi2, List.getElem_map]
      exact map_getD_eq (fun (z : Std.I64) => (z : ℤ)) 0 ((coordinates.val[i]'hi) : List Std.I64) k (by simpa using hk)

  /-! #### Value lemmas for `Std.I64` arithmetic -/

 /-- `tryMk` on `I64` succeeds with the given integer value when it is in range. -/
  theorem tryMk_ok_of_range (z : ℤ)
      (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ z ∧ z < 2 ^ (IScalarTy.I64.numBits - 1)) :
      IScalar.tryMk IScalarTy.I64 z =
        Result.ok (IScalar.ofIntCore (ty := IScalarTy.I64) z h) := by
      unfold IScalar.tryMk IScalar.tryMkOpt
      simp only [IScalar.check_bounds]
      rw [dif_pos (by simpa using h)]
      rfl

 /-- The bounds satisfied by a genuine `I64` value. -/
  theorem I64_bounds (a : Std.I64) :
      -2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val ∧ a.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
      constructor
      · exact a.bv.le_toInt
      · exact a.bv.toInt_lt

 /-- `sub` on `I64` values returns the difference (when in range). -/
  theorem sub_eq_ok (a b : Std.I64)
      (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val - b.val ∧
          a.val - b.val < 2 ^ (IScalarTy.I64.numBits - 1)) :
      (a - b : Result Std.I64) =
        Result.ok (IScalar.ofIntCore (ty := IScalarTy.I64) (a.val - b.val) h) := by
      show IScalar.sub a b = _
      unfold IScalar.sub
      rw [tryMk_ok_of_range]

 /-- `mul` on `I64` values returns the product (when in range). -/
  theorem mul_eq_ok (a b : Std.I64)
      (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val * b.val ∧
          a.val * b.val < 2 ^ (IScalarTy.I64.numBits - 1)) :
      (a * b : Result Std.I64) =
        Result.ok (IScalar.ofIntCore (ty := IScalarTy.I64) (a.val * b.val) h) := by
      show IScalar.mul a b = _
      unfold IScalar.mul
      rw [tryMk_ok_of_range]

  /-! #### Body computation -/

 /-- Range bound for the integer coordinates after differences/products. -/
  theorem range_big (z : ℤ) (hz : -1000000000 ≤ z ∧ z ≤ 1000000000) :
      -2 ^ (IScalarTy.I64.numBits - 1) ≤ z ∧ z < 2 ^ (IScalarTy.I64.numBits - 1) := by
      have h1 : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
        norm_num [IScalarTy.I64]
      constructor
      · rw [h1]; linarith
      · rw [h1]; linarith

 /-- The integer cross product at index `i` for the loop's `dx,dy`. -/
  def loopCross (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ) (x0 y0 dx dy : ℤ) : ℤ :=
    (coordZ coordinates i 0 - x0) * dy - (coordZ coordinates i 1 - y0) * dx

 /-- The result `Std.I64` value of the cross product computation in the body,
      defined via `ofIntCore` from the integer cross. -/
  def loopCrossI64 (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ)
      (x0 y0 dx dy : Std.I64) (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤
        (coordZ coordinates i 0 - x0.val) * dy.val - (coordZ coordinates i 1 - y0.val) * dx.val ∧
        (coordZ coordinates i 0 - x0.val) * dy.val - (coordZ coordinates i 1 - y0.val) * dx.val <
          2 ^ (IScalarTy.I64.numBits - 1)) : Std.I64 :=
    IScalar.ofIntCore (ty := IScalarTy.I64)
      ((coordZ coordinates i 0 - x0.val) * dy.val - (coordZ coordinates i 1 - y0.val) * dx.val) h

 /-- Range bound for the I64 cross product value. -/
  theorem range_cross (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ)
      (hi : i < coordinates.val.length) (x0 y0 dx dy : Std.I64)
      (hx0 : -10000 ≤ x0.val ∧ x0.val ≤ 10000) (hy0 : -10000 ≤ y0.val ∧ y0.val ≤ 10000)
      (hdx : -20000 ≤ dx.val ∧ dx.val ≤ 20000) (hdy : -20000 ≤ dy.val ∧ dy.val ≤ 20000)
      (hcx : -10000 ≤ coordZ coordinates i 0 ∧ coordZ coordinates i 0 ≤ 10000)
      (hcy : -10000 ≤ coordZ coordinates i 1 ∧ coordZ coordinates i 1 ≤ 10000)
      (hi0 : (0 : ℕ) < (coordinates.val[i]'hi).val.length)
      (hi1 : (1 : ℕ) < (coordinates.val[i]'hi).val.length) :
      -2 ^ (IScalarTy.I64.numBits - 1) ≤
          (coordZ coordinates i 0 - x0.val) * dy.val - (coordZ coordinates i 1 - y0.val) * dx.val ∧
        (coordZ coordinates i 0 - x0.val) * dy.val - (coordZ coordinates i 1 - y0.val) * dx.val <
          2 ^ (IScalarTy.I64.numBits - 1) := by
      set a := coordZ coordinates i 0 - x0.val with ha
      set b := coordZ coordinates i 1 - y0.val with hb
      set c := dx.val with hc
      set d := dy.val with hd
      have ha1 : -20000 ≤ a := by rw [ha]; linarith [hcx.1, hx0.1]
      have ha2 : a ≤ 20000 := by rw [ha]; linarith [hcx.2, hx0.2]
      have hb1 : -20000 ≤ b := by rw [hb]; linarith [hcy.1, hy0.1]
      have hb2 : b ≤ 20000 := by rw [hb]; linarith [hcy.2, hy0.2]
      have hc1 : -20000 ≤ c := hdx.1
      have hc2 : c ≤ 20000 := hdx.2
      have hd1 : -20000 ≤ d := hdy.1
      have hd2 : d ≤ 20000 := hdy.2
      have p1 : -400000000 ≤ a * d := by nlinarith
      have p2 : a * d ≤ 400000000 := by nlinarith
      have p3 : -400000000 ≤ b * c := by nlinarith
      have p4 : b * c ≤ 400000000 := by nlinarith
      have h1 : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
        norm_num [IScalarTy.I64]
      rw [h1]; constructor <;> linarith

 /-- The loop body, for a valid index `i < n`: when the cross vanishes the loop
      continues. -/
  theorem body_cont
      (coordinates : Slice (alloc.vec.Vec Std.I64)) (n : Std.Usize) (x0 y0 dx dy : Std.I64)
      (i : Std.Usize) (hi : (i : ℕ) < coordinates.val.length) (hin : i < n)
      (hx0 : -10000 ≤ x0.val ∧ x0.val ≤ 10000) (hy0 : -10000 ≤ y0.val ∧ y0.val ≤ 10000)
      (hdx : -20000 ≤ dx.val ∧ dx.val ≤ 20000) (hdy : -20000 ≤ dy.val ∧ dy.val ≤ 20000)
      (hi0 : (0 : ℕ) < (coordinates.val[i.val]'hi).val.length)
      (hi1 : (1 : ℕ) < (coordinates.val[i.val]'hi).val.length)
      (hcx : -10000 ≤ coordZ coordinates i.val 0 ∧ coordZ coordinates i.val 0 ≤ 10000)
      (hcy : -10000 ≤ coordZ coordinates i.val 1 ∧ coordZ coordinates i.val 1 ≤ 10000)
      (hcross : loopCross coordinates i.val x0.val y0.val dx.val dy.val = 0) :
      check_straight_line_loop.body coordinates n x0 y0 dx dy i =
        (do let i5 ← i + 1#usize; ok (cont i5) :
          Result (ControlFlow Std.Usize Bool)) := by
      rw [loop_body_eq, if_pos hin]
      rw [index_usize_eq coordinates i hi]
      simp only [Std.pure_bind]
      rw [vec_index_eq, vec_index_eq]
      rw [vec_index_usize_eq (coordinates.val[i.val]'hi) 0#usize (by simpa using hi0),
          vec_index_usize_eq (coordinates.val[i.val]'hi) 1#usize (by simpa using hi1)]
      simp only [Std.pure_bind]
      set xi : Std.I64 := (coordinates.val[i.val]'hi).val[(((0#usize : Std.Usize) : ℕ))]'hi0 with hxi
      set yi : Std.I64 := (coordinates.val[i.val]'hi).val[(((1#usize : Std.Usize) : ℕ))]'hi1 with hyi
      have hcxv : -10000 ≤ xi.val ∧ xi.val ≤ 10000 := by
        have := coordZ_eq_raw coordinates i.val hi 0 (by simpa using hi0)
        rw [this] at hcx; exact hcx
      have hcyv : -10000 ≤ yi.val ∧ yi.val ≤ 10000 := by
        have := coordZ_eq_raw coordinates i.val hi 1 (by simpa using hi1)
        rw [this] at hcy; exact hcy
      set a : ℤ := xi.val - x0.val with ha
      set c : ℤ := yi.val - y0.val with hc
      have ba := range_big a ⟨by linarith [hcxv.1, hx0.1], by linarith [hcxv.2, hx0.2]⟩
      have bc := range_big c ⟨by linarith [hcyv.1, hy0.1], by linarith [hcyv.2, hy0.2]⟩
      have bapdy := range_big (a * dy.val)
        ⟨by nlinarith [hcxv.1, hx0.1, hy0.1, hdy.1, hdy.2],
          by nlinarith [hcxv.2, hx0.2, hy0.2, hdy.1, hdy.2]⟩
      have bqcdx := range_big (c * dx.val)
        ⟨by nlinarith [hcyv.1, hy0.1, hx0.1, hdx.1, hdx.2],
          by nlinarith [hcyv.2, hy0.2, hx0.2, hdx.1, hdx.2]⟩
      have bsub := range_big (a * dy.val - c * dx.val)
        ⟨by nlinarith [bapdy.1, bqcdx.1], by nlinarith [bapdy.2, bqcdx.2]⟩
      have hcross_eq : a * dy.val - c * dx.val =
          loopCross coordinates i.val x0.val y0.val dx.val dy.val := by
        have h0 := coordZ_eq_raw coordinates i.val hi 0 (by simpa using hi0)
        have h1 := coordZ_eq_raw coordinates i.val hi 1 (by simpa using hi1)
        have hx0eq : xi.val = coordZ coordinates i.val 0 := by rw [h0, hxi]; rfl
        have hy0eq : yi.val = coordZ coordinates i.val 1 := by rw [h1, hyi]; rfl
        rw [loopCross, ← hx0eq, ← hy0eq, ha, hc]
      have e1 : (xi - x0 : Result Std.I64) =
          Result.ok (IScalar.ofIntCore (ty := IScalarTy.I64) a ba) :=
        sub_eq_ok xi x0 ba
      rw [e1]
      simp only [Std.pure_bind]
      set v1 : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) a ba with hv1
      have hv1a : v1.val = a := by rw [hv1, IScalar.ofInt_val_eq]
      have e2 : (v1 * dy : Result Std.I64) =
          Result.ok (IScalar.ofIntCore (ty := IScalarTy.I64) (v1.val * dy.val)
            (by rw [hv1a]; exact bapdy)) :=
        mul_eq_ok v1 dy (by rw [hv1a]; exact bapdy)
      rw [e2]
      simp only [Std.pure_bind]
      set v2 : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) (v1.val * dy.val)
        (by rw [hv1a]; exact bapdy) with hv2
      have hv2a : v2.val = v1.val * dy.val := by rw [hv2, IScalar.ofInt_val_eq]
      have e3 : (yi - y0 : Result Std.I64) =
          Result.ok (IScalar.ofIntCore (ty := IScalarTy.I64) c bc) :=
        sub_eq_ok yi y0 bc
      rw [e3]
      simp only [Std.pure_bind]
      set v3 : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) c bc with hv3
      have hv3a : v3.val = c := by rw [hv3, IScalar.ofInt_val_eq]
      have e4 : (v3 * dx : Result Std.I64) =
          Result.ok (IScalar.ofIntCore (ty := IScalarTy.I64) (v3.val * dx.val)
            (by rw [hv3a]; exact bqcdx)) :=
        mul_eq_ok v3 dx (by rw [hv3a]; exact bqcdx)
      rw [e4]
      simp only [Std.pure_bind]
      set v4 : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) (v3.val * dx.val)
        (by rw [hv3a]; exact bqcdx) with hv4
      have hv4a : v4.val = v3.val * dx.val := by rw [hv4, IScalar.ofInt_val_eq]
      have hval5 : v2.val - v4.val = a * dy.val - c * dx.val := by
        rw [hv2a, hv4a, hv1a, hv3a]
      have hbnd5 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ v2.val - v4.val ∧
          v2.val - v4.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
        rw [hval5]; exact bsub
      have e5 : (v2 - v4 : Result Std.I64) =
          Result.ok (IScalar.ofIntCore (ty := IScalarTy.I64) (v2.val - v4.val) hbnd5) :=
        sub_eq_ok v2 v4 hbnd5
      rw [e5]
      simp only [Std.pure_bind]
      set crossv : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) (v2.val - v4.val)
        hbnd5 with hcrossv
      have hval : v2.val - v4.val = a * dy.val - c * dx.val := by
        rw [hv2a, hv4a, hv1a, hv3a]
      have hzero : crossv = 0#i64 := by
        apply IScalar.val_eq_imp
        rw [hcrossv, IScalar.ofInt_val_eq, hval, hcross_eq, hcross]
        rfl
      have hcond : (crossv != 0#i64) = false := by
        rw [hzero]; rfl
      simp only [hcond]
      rfl

 /-- The loop body, for a valid index `i < n`: when the cross is nonzero the loop
      terminates with `false`. -/
  theorem body_done
      (coordinates : Slice (alloc.vec.Vec Std.I64)) (n : Std.Usize) (x0 y0 dx dy : Std.I64)
      (i : Std.Usize) (hi : (i : ℕ) < coordinates.val.length) (hin : i < n)
      (hx0 : -10000 ≤ x0.val ∧ x0.val ≤ 10000) (hy0 : -10000 ≤ y0.val ∧ y0.val ≤ 10000)
      (hdx : -20000 ≤ dx.val ∧ dx.val ≤ 20000) (hdy : -20000 ≤ dy.val ∧ dy.val ≤ 20000)
      (hi0 : (0 : ℕ) < (coordinates.val[i.val]'hi).val.length)
      (hi1 : (1 : ℕ) < (coordinates.val[i.val]'hi).val.length)
      (hcx : -10000 ≤ coordZ coordinates i.val 0 ∧ coordZ coordinates i.val 0 ≤ 10000)
      (hcy : -10000 ≤ coordZ coordinates i.val 1 ∧ coordZ coordinates i.val 1 ≤ 10000)
      (hcross : loopCross coordinates i.val x0.val y0.val dx.val dy.val ≠ 0) :
      check_straight_line_loop.body coordinates n x0 y0 dx dy i =
        ok (done false) := by
      rw [loop_body_eq, if_pos hin]
      rw [index_usize_eq coordinates i hi]
      simp only [Std.pure_bind]
      rw [vec_index_eq, vec_index_eq]
      rw [vec_index_usize_eq (coordinates.val[i.val]'hi) 0#usize (by simpa using hi0),
          vec_index_usize_eq (coordinates.val[i.val]'hi) 1#usize (by simpa using hi1)]
      simp only [Std.pure_bind]
      set xi : Std.I64 := (coordinates.val[i.val]'hi).val[(((0#usize : Std.Usize) : ℕ))]'hi0 with hxi
      set yi : Std.I64 := (coordinates.val[i.val]'hi).val[(((1#usize : Std.Usize) : ℕ))]'hi1 with hyi
      have hcxv : -10000 ≤ xi.val ∧ xi.val ≤ 10000 := by
        have := coordZ_eq_raw coordinates i.val hi 0 (by simpa using hi0)
        rw [this] at hcx; exact hcx
      have hcyv : -10000 ≤ yi.val ∧ yi.val ≤ 10000 := by
        have := coordZ_eq_raw coordinates i.val hi 1 (by simpa using hi1)
        rw [this] at hcy; exact hcy
      set a : ℤ := xi.val - x0.val with ha
      set c : ℤ := yi.val - y0.val with hc
      have ba := range_big a ⟨by linarith [hcxv.1, hx0.1], by linarith [hcxv.2, hx0.2]⟩
      have bc := range_big c ⟨by linarith [hcyv.1, hy0.1], by linarith [hcyv.2, hy0.2]⟩
      have bapdy := range_big (a * dy.val)
        ⟨by nlinarith [hcxv.1, hx0.1, hy0.1, hdy.1, hdy.2],
          by nlinarith [hcxv.2, hx0.2, hy0.2, hdy.1, hdy.2]⟩
      have bqcdx := range_big (c * dx.val)
        ⟨by nlinarith [hcyv.1, hy0.1, hx0.1, hdx.1, hdx.2],
          by nlinarith [hcyv.2, hy0.2, hx0.2, hdx.1, hdx.2]⟩
      have bsub := range_big (a * dy.val - c * dx.val)
        ⟨by nlinarith [bapdy.1, bqcdx.1], by nlinarith [bapdy.2, bqcdx.2]⟩
      have hcross_eq : a * dy.val - c * dx.val =
          loopCross coordinates i.val x0.val y0.val dx.val dy.val := by
        have h0 := coordZ_eq_raw coordinates i.val hi 0 (by simpa using hi0)
        have h1 := coordZ_eq_raw coordinates i.val hi 1 (by simpa using hi1)
        have hx0eq : xi.val = coordZ coordinates i.val 0 := by rw [h0, hxi]; rfl
        have hy0eq : yi.val = coordZ coordinates i.val 1 := by rw [h1, hyi]; rfl
        rw [loopCross, ← hx0eq, ← hy0eq, ha, hc]
      have e1 : (xi - x0 : Result Std.I64) =
          Result.ok (IScalar.ofIntCore (ty := IScalarTy.I64) a ba) :=
        sub_eq_ok xi x0 ba
      rw [e1]
      simp only [Std.pure_bind]
      set v1 : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) a ba with hv1
      have hv1a : v1.val = a := by rw [hv1, IScalar.ofInt_val_eq]
      have e2 : (v1 * dy : Result Std.I64) =
          Result.ok (IScalar.ofIntCore (ty := IScalarTy.I64) (v1.val * dy.val)
            (by rw [hv1a]; exact bapdy)) :=
        mul_eq_ok v1 dy (by rw [hv1a]; exact bapdy)
      rw [e2]
      simp only [Std.pure_bind]
      set v2 : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) (v1.val * dy.val)
        (by rw [hv1a]; exact bapdy) with hv2
      have hv2a : v2.val = v1.val * dy.val := by rw [hv2, IScalar.ofInt_val_eq]
      have e3 : (yi - y0 : Result Std.I64) =
          Result.ok (IScalar.ofIntCore (ty := IScalarTy.I64) c bc) :=
        sub_eq_ok yi y0 bc
      rw [e3]
      simp only [Std.pure_bind]
      set v3 : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) c bc with hv3
      have hv3a : v3.val = c := by rw [hv3, IScalar.ofInt_val_eq]
      have e4 : (v3 * dx : Result Std.I64) =
          Result.ok (IScalar.ofIntCore (ty := IScalarTy.I64) (v3.val * dx.val)
            (by rw [hv3a]; exact bqcdx)) :=
        mul_eq_ok v3 dx (by rw [hv3a]; exact bqcdx)
      rw [e4]
      simp only [Std.pure_bind]
      set v4 : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) (v3.val * dx.val)
        (by rw [hv3a]; exact bqcdx) with hv4
      have hv4a : v4.val = v3.val * dx.val := by rw [hv4, IScalar.ofInt_val_eq]
      have hval5 : v2.val - v4.val = a * dy.val - c * dx.val := by
        rw [hv2a, hv4a, hv1a, hv3a]
      have hbnd5 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ v2.val - v4.val ∧
          v2.val - v4.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
        rw [hval5]; exact bsub
      have e5 : (v2 - v4 : Result Std.I64) =
          Result.ok (IScalar.ofIntCore (ty := IScalarTy.I64) (v2.val - v4.val) hbnd5) :=
        sub_eq_ok v2 v4 hbnd5
      rw [e5]
      simp only [Std.pure_bind]
      set crossv : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) (v2.val - v4.val)
        hbnd5 with hcrossv
      have hval : v2.val - v4.val = a * dy.val - c * dx.val := by
        rw [hv2a, hv4a, hv1a, hv3a]
      have hzero_val : crossv.val = loopCross coordinates i.val x0.val y0.val dx.val dy.val := by
        rw [hcrossv, IScalar.ofInt_val_eq, hval, hcross_eq]
      have hzero0 : (0#i64 : Std.I64).val = 0 :=
        IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 0 (by decide))
      have hne : crossv ≠ 0#i64 := by
        intro heq
        apply hcross
        have hv0 : crossv.val = (0#i64 : Std.I64).val := by rw [heq]
        rw [hzero_val, hzero0] at hv0
        exact hv0
      have hcond : (crossv != 0#i64) = true := by
        by_cases hc : crossv = 0#i64
        · exact absurd hc hne
        · simp [hc]
      simp only [hcond]
      rfl

  theorem px_eq_coordZ (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ) :
      px coordinates i = coordZ coordinates i 0 := rfl

  theorem py_eq_coordZ (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ) :
      py coordinates i = coordZ coordinates i 1 := rfl

  theorem loopCross_eq_crossZ (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ)
      (x0 y0 dx dy : ℤ) :
      loopCross coordinates i x0 y0 dx dy = crossZ coordinates i x0 y0 dx dy := rfl

  def RowValid (coordinates : Slice (alloc.vec.Vec Std.I64)) (k : ℕ) : Prop :=
    -10000 ≤ coordZ coordinates k 0 ∧ coordZ coordinates k 0 ≤ 10000 ∧
    -10000 ≤ coordZ coordinates k 1 ∧ coordZ coordinates k 1 ≤ 10000

  theorem next_index_eq
      (i : Std.Usize) (hlt : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits)
      {γ : Type} (f : UScalar UScalarTy.Usize → Result γ) :
      ((i + 1#usize : Result (UScalar UScalarTy.Usize)) >>= f) =
        f (UScalar.ofNatCore ((i:ℕ) + 1) hlt) := by
      show (UScalar.add i (1#usize)) >>= f = _
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
      simp only [show ((1#usize : UScalar UScalarTy.Usize) : ℕ) = 1 from rfl]
      rw [dif_pos (by simp; exact hlt)]
      show Result.ok (UScalar.ofNatCore ((i:ℕ) + 1) hlt) >>= f = _
      simp

  theorem body_bind_reduce
      (i : Std.Usize)
      (loop : Std.Usize → Result Bool) :
      ((i + 1#usize : Result (UScalar UScalarTy.Usize)) >>= fun i5 => ok (cont i5)) >>=
        (fun r => match r with | cont x => loop x | done x => ok x) =
        (i + 1#usize : Result (UScalar UScalarTy.Usize)) >>= fun i5 => loop i5 := by
      rw [bind_assoc_eq]
      simp only [bind_tc_ok]

  theorem loop_crossZero_of_ok_true
      (coordinates : Slice (alloc.vec.Vec Std.I64)) (n : Std.Usize) (x0 y0 dx dy : Std.I64)
      (hx0 : -10000 ≤ x0.val ∧ x0.val ≤ 10000) (hy0 : -10000 ≤ y0.val ∧ y0.val ≤ 10000)
      (hdx : -20000 ≤ dx.val ∧ dx.val ≤ 20000) (hdy : -20000 ≤ dy.val ∧ dy.val ≤ 20000)
      (hrowlen : ∀ k : ℕ, ∀ hk : k < coordinates.val.length,
        (coordinates.val[k]'hk).val.length = 2)
      (hrowvalid : ∀ k : ℕ, k < coordinates.val.length → RowValid coordinates k)
      (i : Std.Usize) (hn : (i : ℕ) ≤ (n : ℕ))
      (hnlen : (n : ℕ) = coordinates.val.length)
      (hn64 : (n : ℕ) < 2 ^ UScalarTy.Usize.numBits)
      (hres : check_straight_line_loop coordinates n x0 y0 dx dy i = ok true) :
      AllCrossZero coordinates n x0 y0 dx dy i := by
      have key : ∀ k : ℕ, ∀ i : Std.Usize, (n : ℕ) - (i : ℕ) = k →
          (i : ℕ) ≤ (n : ℕ) →
          check_straight_line_loop coordinates n x0 y0 dx dy i = ok true →
          AllCrossZero coordinates n x0 y0 dx dy i := by
        intro k
        induction k with
        | zero =>
          intro i hik hi hres
          have hnle : (n : ℕ) ≤ (i : ℕ) := Nat.sub_eq_zero_iff_le.mp hik
          refine fun j hij hjn => ?_
          exact absurd hjn (by omega)
        | succ k ih =>
          intro i hik hi hres
          by_cases hin : i < n
          · have hinval : (i : ℕ) < (n : ℕ) := (UScalar.lt_equiv i n).mp hin
            have hi_len : (i : ℕ) < coordinates.val.length := by omega
            have hrv1 : -10000 ≤ coordZ coordinates i.val 0 ∧ coordZ coordinates i.val 0 ≤ 10000 :=
              ⟨(hrowvalid i.val hi_len).1, (hrowvalid i.val hi_len).2.1⟩
            have hrv2 : -10000 ≤ coordZ coordinates i.val 1 ∧ coordZ coordinates i.val 1 ≤ 10000 :=
              ⟨(hrowvalid i.val hi_len).2.2.1, (hrowvalid i.val hi_len).2.2.2⟩
            have hlen2 := hrowlen i.val hi_len
            have hi0 : (0 : ℕ) < (coordinates.val[i.val]'hi_len).val.length := by omega
            have hi1 : (1 : ℕ) < (coordinates.val[i.val]'hi_len).val.length := by omega
            rw [loop_eq] at hres
            by_cases hcross : loopCross coordinates i.val x0.val y0.val dx.val dy.val = 0
            · have hbody := body_cont coordinates n x0 y0 dx dy i hi_len hin
                hx0 hy0 hdx hdy hi0 hi1 hrv1 hrv2 hcross
              rw [hbody] at hres
              have hlt : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
              have hbb := body_bind_reduce i
                (Aeneas.Std.loop (fun i1 => check_straight_line_loop.body coordinates n x0 y0 dx dy i1))
              have hres2 : (i + 1#usize : Result (UScalar UScalarTy.Usize)) >>=
                  (fun i5 => check_straight_line_loop coordinates n x0 y0 dx dy i5) = ok true :=
                hbb.symm.trans hres
              rw [next_index_eq i hlt (fun i5 => check_straight_line_loop coordinates n x0 y0 dx dy i5)]
                at hres2
              set i' : Std.Usize := UScalar.ofNatCore ((i:ℕ) + 1) hlt with hi'
              have hi'val : (i' : ℕ) = (i : ℕ) + 1 := rfl
              have hstep : (i' : ℕ) ≤ (n : ℕ) := by rw [hi'val]; omega
              have hrec := ih i' (by rw [hi'val]; omega) hstep hres2
              refine fun j hij hjn => ?_
              have hiv : (i : ℕ) = i.val := rfl
              rcases Nat.lt_or_ge (i.val) j with hlt2 | hge
              · exact hrec j (by rw [hi'val]; omega) hjn
              · have hiv : (i : ℕ) = i.val := rfl
                have hjeq : j = i.val := by omega
                subst hjeq
                have := hcross
                rw [loopCross_eq_crossZ] at this
                exact this
            · have hbody := body_done coordinates n x0 y0 dx dy i hi_len hin
                hx0 hy0 hdx hdy hi0 hi1 hrv1 hrv2 hcross
              rw [hbody] at hres
              simp only [Std.pure_bind] at hres
              exact absurd hres (by simp)
          · refine fun j hij hjn => ?_
            have hn_ge : (n : ℕ) ≤ (i : ℕ) := by
              by_contra hc
              apply hin
              exact (UScalar.lt_equiv i n).mpr (by omega)
            omega
      exact key (n - i) i rfl hn hres

  end Helpers

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1]. Whenever the function returns a result r, if r = true then for every i with 0 <= i < n, (x_i - x_0)*(y_1 - y_0) = (y_i - y_0)*(x_1 - x_0).
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_4 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r → r = true →
        ∀ i : ℕ, i < coordinates.val.length →
          (px coordinates i - px coordinates 0) * (py coordinates 1 - py coordinates 0) =
            (py coordinates i - py coordinates 0) * (px coordinates 1 - px coordinates 0) := by
    intro r hr htrue i hi
    by_cases hn2 : coordinates.val.length ≤ 2
    · -- small case: i ∈ {0, 1}
      have hi2 : i < 2 := lt_of_lt_of_le hi hn2
      have : i = 0 ∨ i = 1 := by omega
      rcases this with h0 | h1
      · subst h0; ring
      · subst h1; ring
    · -- large case: the loop runs
      have hnlen : (Slice.len coordinates : ℕ) = coordinates.val.length :=
        Slice.len_val coordinates
      have hge2 : 2 ≤ coordinates.val.length := h.len_ge_two
      -- unfold check_straight_line
      unfold check_straight_line at hr
      dsimp only at hr
      split at hr
      · rename_i hc; exact absurd hc hn2
      · -- reduce the monadic reads
        have hi0 : ((0#usize : Std.Usize) : ℕ) < coordinates.val.length := by
          have e0 : ((0#usize : Std.Usize) : ℕ) = 0 := rfl
          rw [e0]; omega
        have hi1 : ((1#usize : Std.Usize) : ℕ) < coordinates.val.length := by
          have e1 : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
          rw [e1]; omega
        have hv0 : (coordinates.index_usize 0#usize : Result _) =
            Result.ok (coordinates.val[0]'hi0) :=
          Helpers.index_usize_eq coordinates (0#usize) hi0
        have hv1 : (coordinates.index_usize 1#usize : Result _) =
            Result.ok (coordinates.val[1]'hi1) :=
          Helpers.index_usize_eq coordinates (1#usize) hi1
        simp only [hv0, hv1, Std.pure_bind] at hr
        -- column reads: each row has length 2
        have hrowlen : ∀ (k : ℕ) (hk : k < coordinates.val.length),
            (coordinates.val[k]'hk).val.length = 2 := by
          intro k hk
          have hd := h.dims k hk
          -- pts getD k [] has length = raw length
          unfold pts at hd
          have hk2 : k < (List.map (fun v => v.val.map (fun z => z.val)) coordinates.val).length := by
            simpa using hk
          rw [List.getD_eq_getElem _ _ hk2, List.getElem_map] at hd
          simpa using hd
        have hc0_0 : ((0#usize : Std.Usize) : ℕ) < (coordinates.val[0]'hi0).val.length := by
          have e0 : ((0#usize : Std.Usize) : ℕ) = 0 := rfl
          rw [e0, hrowlen 0 hi0]; norm_num
        have hc0_1 : ((1#usize : Std.Usize) : ℕ) < (coordinates.val[0]'hi0).val.length := by
          have e1 : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
          rw [e1, hrowlen 0 hi0]; norm_num
        have hc1_0 : ((0#usize : Std.Usize) : ℕ) < (coordinates.val[1]'hi1).val.length := by
          have e0 : ((0#usize : Std.Usize) : ℕ) = 0 := rfl
          rw [e0, hrowlen 1 hi1]; norm_num
        have hc1_1 : ((1#usize : Std.Usize) : ℕ) < (coordinates.val[1]'hi1).val.length := by
          have e1 : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
          rw [e1, hrowlen 1 hi1]; norm_num
        -- reduce the column reads
        simp only [Helpers.vec_index_eq,
          Helpers.vec_index_usize_eq (coordinates.val[0]'hi0) 0#usize (by simpa using hc0_0),
          Helpers.vec_index_usize_eq (coordinates.val[0]'hi0) 1#usize (by simpa using hc0_1),
          Helpers.vec_index_usize_eq (coordinates.val[1]'hi1) 0#usize (by simpa using hc1_0),
          Helpers.vec_index_usize_eq (coordinates.val[1]'hi1) 1#usize (by simpa using hc1_1),
          Std.pure_bind] at hr
        -- name the coordinate values after reduction
        set x0 : Std.I64 := (coordinates.val[0]'hi0).val[(((0#usize : Std.Usize) : ℕ))]'hc0_0
          with hx0def
        set y0 : Std.I64 := (coordinates.val[0]'hi0).val[(((1#usize : Std.Usize) : ℕ))]'hc0_1
          with hy0def
        set x1 : Std.I64 := (coordinates.val[1]'hi1).val[(((0#usize : Std.Usize) : ℕ))]'hc1_0
          with hx1def
        set y1 : Std.I64 := (coordinates.val[1]'hi1).val[(((1#usize : Std.Usize) : ℕ))]'hc1_1
          with hy1def
        -- relate raw values to px / py
        have hx0px : x0.val = px coordinates 0 := by
          rw [Helpers.px_eq_coordZ, Helpers.coordZ_eq_raw coordinates 0 hi0 0 (by simpa using hc0_0)]; rfl
        have hy0py : y0.val = py coordinates 0 := by
          rw [Helpers.py_eq_coordZ, Helpers.coordZ_eq_raw coordinates 0 hi0 1 (by simpa using hc0_1)]; rfl
        have hx1px : x1.val = px coordinates 1 := by
          rw [Helpers.px_eq_coordZ, Helpers.coordZ_eq_raw coordinates 1 hi1 0 (by simpa using hc1_0)]; rfl
        have hy1py : y1.val = py coordinates 1 := by
          rw [Helpers.py_eq_coordZ, Helpers.coordZ_eq_raw coordinates 1 hi1 1 (by simpa using hc1_1)]; rfl
        -- bounds on raw values
        have hx0bv : -10000 ≤ x0.val ∧ x0.val ≤ 10000 := by
          rw [hx0px]; exact h.x_bounds 0 hi0
        have hy0bv : -10000 ≤ y0.val ∧ y0.val ≤ 10000 := by
          rw [hy0py]; exact h.y_bounds 0 hi0
        have hx1bv : -10000 ≤ x1.val ∧ x1.val ≤ 10000 := by
          rw [hx1px]; exact h.x_bounds 1 hi1
        have hy1bv : -10000 ≤ y1.val ∧ y1.val ≤ 10000 := by
          rw [hy1py]; exact h.y_bounds 1 hi1
        -- the subtraction binds are monadic Result subtraction; reduce them
        have e_dx : (x1 - x0 : Result Std.I64) =
            Result.ok (IScalar.ofIntCore (ty := IScalarTy.I64) (x1.val - x0.val)
              (Helpers.range_big (x1.val - x0.val)
                ⟨by linarith [hx1bv.1, hx0bv.2], by linarith [hx1bv.2, hx0bv.1]⟩)) :=
          Helpers.sub_eq_ok x1 x0 (Helpers.range_big (x1.val - x0.val)
            ⟨by linarith [hx1bv.1, hx0bv.2], by linarith [hx1bv.2, hx0bv.1]⟩)
        have e_dy : (y1 - y0 : Result Std.I64) =
            Result.ok (IScalar.ofIntCore (ty := IScalarTy.I64) (y1.val - y0.val)
              (Helpers.range_big (y1.val - y0.val)
                ⟨by linarith [hy1bv.1, hy0bv.2], by linarith [hy1bv.2, hy0bv.1]⟩)) :=
          Helpers.sub_eq_ok y1 y0 (Helpers.range_big (y1.val - y0.val)
            ⟨by linarith [hy1bv.1, hy0bv.2], by linarith [hy1bv.2, hy0bv.1]⟩)
        rw [e_dx, e_dy] at hr
        simp only [Std.pure_bind] at hr
        -- name the reduced dx, dy values
        set dxv : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) (x1.val - x0.val)
          (Helpers.range_big (x1.val - x0.val)
            ⟨by linarith [hx1bv.1, hx0bv.2], by linarith [hx1bv.2, hx0bv.1]⟩) with hdxvdef
        set dyv : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) (y1.val - y0.val)
          (Helpers.range_big (y1.val - y0.val)
            ⟨by linarith [hy1bv.1, hy0bv.2], by linarith [hy1bv.2, hy0bv.1]⟩) with hdyvdef
        have hdxval : dxv.val = x1.val - x0.val := by
          rw [hdxvdef, IScalar.ofInt_val_eq]
        have hdyval : dyv.val = y1.val - y0.val := by
          rw [hdyvdef, IScalar.ofInt_val_eq]
        -- now hr is a plain loop application
        have hloop : check_straight_line_loop coordinates (Slice.len coordinates) x0 y0 dxv dyv
            (2#usize) = ok true := htrue ▸ hr
        -- bounds on dxv, dyv
        have hdxbv : -20000 ≤ dxv.val ∧ dxv.val ≤ 20000 := by rw [hdxval]; omega
        have hdybv : -20000 ≤ dyv.val ∧ dyv.val ≤ 20000 := by rw [hdyval]; omega
        -- row validity
        have hrowvalid : ∀ (k : ℕ), k < coordinates.val.length →
            Helpers.RowValid coordinates k := by
          intro k hk
          have hdk := h.dims k hk
          have hxk := h.x_bounds k hk
          have hyk := h.y_bounds k hk
          unfold pts at hdk
          have hk2 : k < (List.map (fun v => v.val.map (fun z => z.val)) coordinates.val).length := by
            simpa using hk
          rw [List.getD_eq_getElem _ _ hk2, List.getElem_map, List.length_map] at hdk
          have hlen0 : (0 : ℕ) < (coordinates.val[k]'hk).val.length := by rw [hdk]; norm_num
          have hlen1 : (1 : ℕ) < (coordinates.val[k]'hk).val.length := by rw [hdk]; norm_num
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Helpers.px_eq_coordZ] at hxk; exact hxk.1
          · rw [Helpers.px_eq_coordZ] at hxk; exact hxk.2
          · rw [Helpers.py_eq_coordZ] at hyk; exact hyk.1
          · rw [Helpers.py_eq_coordZ] at hyk; exact hyk.2
        -- bounds on n
        have hn64 : (Slice.len coordinates : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
          have hle : coordinates.val.length ≤ 1000 := h.len_le_thousand
          have h32 : (32 : ℕ) ≤ UScalarTy.Usize.numBits := System.Platform.le_numBits
          have hge : (1000 : ℕ) < 2 ^ 32 := by norm_num
          have hmono : (2 : ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
            Nat.pow_le_pow_right (by norm_num) h32
          rw [hnlen]; omega
        -- apply loop correctness at i = 2#usize
        have hcross := Helpers.loop_crossZero_of_ok_true coordinates (Slice.len coordinates)
          x0 y0 dxv dyv ⟨hx0bv.1, hx0bv.2⟩ ⟨hy0bv.1, hy0bv.2⟩ hdxbv hdybv hrowlen hrowvalid
          (2#usize) (by have e2 : ((2#usize : Std.Usize) : ℕ) = 2 := rfl; rw [e2]; exact hge2) hnlen hn64 hloop
        -- now prove the goal using hcross
        rcases Nat.lt_or_ge i 2 with hsmall | hbig
        · -- i ∈ {0, 1}
          have : i = 0 ∨ i = 1 := by omega
          rcases this with h0 | h1
          · subst h0; ring
          · subst h1; ring
        · -- i ≥ 2: cross at i vanishes
          have hci := hcross i hbig (by rw [hnlen]; exact hi)
          -- crossZ coordinates i x0 y0 dxv dyv = 0
          have hci0 : Helpers.coordZ coordinates i 0 = px coordinates i := by
            rw [Helpers.px_eq_coordZ]
          have hci1 : Helpers.coordZ coordinates i 1 = py coordinates i := by
            rw [Helpers.py_eq_coordZ]
          have hgoal : (Helpers.coordZ coordinates i 0 - x0.val) * dyv.val -
              (Helpers.coordZ coordinates i 1 - y0.val) * dxv.val = 0 := hci
          rw [hci0, hci1] at hgoal
          -- hgoal : (px i - x0.val) * dyv.val - (py i - y0.val) * dxv.val = 0
          rw [hdxval, hdyval] at hgoal
          -- now in terms of x0,y0,x1,y1 vals; relate to px/py
          have hpx0 : px coordinates 0 = x0.val := hx0px.symm
          have hpy0 : py coordinates 0 = y0.val := hy0py.symm
          have hpx1 : px coordinates 1 = x1.val := hx1px.symm
          have hpy1 : py coordinates 1 = y1.val := hy1py.symm
          rw [hpx0, hpy0, hpx1, hpy1]
          linarith [hgoal]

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
    sorry

  theorem spec_9_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r →
          (∃ i j k : ℕ, i < j ∧ j < k ∧ k < coordinates.val.length ∧
              D coordinates i j k ≠ 0) →
            r = false) := by
    sorry

  end AegisSpec.CheckStraightLine
