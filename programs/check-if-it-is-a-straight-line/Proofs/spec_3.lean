import Aegis.CheckStraightLine.Code.Funs
import Aeneas

/-
Proof of `spec_3` (check-if-it-is-a-straight-line).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckStraightLine.Code.Correctness

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.CheckStraightLine

/-- The successor of a `Usize` index, computed monadically, reduces to `ok` of a
concrete index whose underlying `ℕ` value is `(i : ℕ) + 1`. -/
theorem succ_reduce (i : Std.Usize) (h : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result (Std.Usize)) =
      ok ({ bv := ⟨(i : ℕ) + 1, h⟩ } : Std.Usize) := by
  have he : (i + 1#usize : Result (Std.Usize)) =
      UScalar.tryMk UScalarTy.Usize ((i : ℕ) + ((1#usize : Std.Usize) : ℕ)) := by
    unfold Aeneas.Std.instHAddUScalarResult Aeneas.Std.UScalar.add
    rfl
  have hone : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
  rw [hone] at he
  rw [he]
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  simp only [Aeneas.Std.UScalar.check_bounds, decide_eq_true_eq]
  split <;> rfl

/-- Unfolding equation for the loop. -/
theorem loop_unfold (coordinates : Slice (alloc.vec.Vec Std.I64)) (n : Std.Usize) (x0 y0 dx dy : Std.I64)
    (i : Std.Usize) :
    check_straight_line_loop coordinates n x0 y0 dx dy i =
      (do let r ← check_straight_line_loop.body coordinates n x0 y0 dx dy i
          match r with
            | cont x => check_straight_line_loop coordinates n x0 y0 dx dy x
            | done x => ok x) := by
  conv_lhs => rw [check_straight_line_loop]
  rw [loop.eq_1]
  congr 1
  funext r
  cases r <;> rfl

/-- Indexing a `Slice` by a `Usize` reads the underlying list. -/
theorem slice_index_usize_eq {α} (v : Slice α) (i : Std.Usize) (h : (i : ℕ) < v.val.length) :
    v.index_usize i = ok (v.val[(i : ℕ)]) := by
  unfold Slice.index_usize
  have : v[(i : Std.Usize)]? = some (v.val[(i : ℕ)]) := by
    show v.val[(i : ℕ)]? = some (v.val[(i : ℕ)])
    rw [List.getElem?_eq_getElem h]
  rw [this]

/-- Indexing a `Vec` reads the underlying list. -/
theorem vec_index_eq {α} (v : alloc.vec.Vec α) (j : Std.Usize) (h : (j : ℕ) < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v j = ok (v.val[(j : ℕ)]) := by
  show v.slice.index_usize j = _
  apply slice_index_usize_eq v.slice j

/-- Value read as the x-coordinate from index `i` (when in bounds). -/
theorem body_eq (coordinates : Slice (alloc.vec.Vec Std.I64)) (n : Std.Usize) (x0 y0 dx dy : Std.I64)
    (i : Std.Usize) :
    check_straight_line_loop.body coordinates n x0 y0 dx dy i =
      if (i : Std.Usize) < n then
        (do let v ← coordinates.index_usize i
            let xi ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v 0#usize
            let yi ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v 1#usize
            let i1 ← xi - x0
            let i2 ← i1 * dy
            let i3 ← yi - y0
            let i4 ← i3 * dx
            let cross ← i2 - i4
            if (cross != 0#i64) = true then ok (done false)
            else do let i5 ← i + 1#usize; ok (cont i5))
      else ok (done true) := by
  rfl

/-- The cross product computed by the body at index `m`, expressed via the raw reads. -/
def bodyCross (coordinates : Slice (alloc.vec.Vec Std.I64)) (n : Std.Usize)
    (x0 y0 dx dy : Std.I64) (m : Std.Usize) : ℤ :=
  let v := coordinates.val[(m : ℕ)]!
  let xi := v.val[0]!
  let yi := v.val[1]!
  (xi - x0) * dy - (yi - y0) * dx

/-- Bind of an `if` over `ok` values distributes over the condition in the
`Result` monad. -/
theorem ite_bind_result {α β : Type} (c : Prop) [Decidable c] (a b : α)
    (f : α → Result β) :
    ((if c then (ok a : Result α) else ok b) >>= f) = (if c then f a else f b) := by
  by_cases h : c <;> simp [h]

set_option maxRecDepth 4000 in
/-- The value of `ofIntCore` is the integer itself. -/
theorem ofIntCore_val (x : ℤ) (h : -2 ^ (64 - 1) ≤ x ∧ x < 2 ^ (64 - 1)) :
    (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) x h).val = x := by
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  simp only [Aeneas.Std.IScalarTy.numBits]
  rw [BitVec.toInt_eq_toNat_bmod]
  simp only [BitVec.toNat_ofFin]
  obtain ⟨h1, h2⟩ := h
  have hcast : ((x % 2 ^ 64).toNat : ℤ) = x % 2 ^ 64 :=
    Int.toNat_of_nonneg (Int.emod_nonneg x (by positivity))
  rw [hcast]
  rw [Int.bmod_eq_iff (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · norm_num; omega
  · norm_num; omega
  · exact Int.dvd_self_sub_emod

/-- An integer in the I64 range has `check_bounds = true`. -/
theorem check_bounds_of_bounds (a : ℤ) (h : -2 ^ (64 - 1) ≤ a ∧ a < 2 ^ (64 - 1)) :
    Aeneas.Std.IScalar.check_bounds IScalarTy.I64 a = true := by
  unfold Aeneas.Std.IScalar.check_bounds
  rw [decide_eq_true_eq]
  exact h

/-- Subtraction in bounds produces a known `ofIntCore`. -/
theorem sub_in_bounds (a b : IScalar IScalarTy.I64)
    (h : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (a.val - b.val) = true) :
    (a - b : Result (IScalar IScalarTy.I64)) =
      ok (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (a.val - b.val)
        (by exact decide_eq_true_eq.mp h)) := by
  show Aeneas.Std.IScalar.sub a b = _
  unfold Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.Result.ofOption
  simp only [h, if_pos]
  rfl

/-- Multiplication in bounds produces a known `ofIntCore`. -/
theorem mul_in_bounds (a b : IScalar IScalarTy.I64)
    (h : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (a.val * b.val) = true) :
    (a * b : Result (IScalar IScalarTy.I64)) =
      ok (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (a.val * b.val)
        (by exact decide_eq_true_eq.mp h)) := by
  show Aeneas.Std.IScalar.mul a b = _
  unfold Aeneas.Std.IScalar.mul Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.Result.ofOption
  simp only [h, if_pos]
  rfl

theorem scalar_ne_eq_val_ne (a b : IScalar IScalarTy.I64) :
    (a != b) = true ↔ a.val ≠ b.val := by
  simp

/-- Comparison of an `ofIntCore` value with `0` reflects integer equality. -/
theorem ofIntCore_ne_zero (x : ℤ) (h : -2 ^ (64 - 1) ≤ x ∧ x < 2 ^ (64 - 1)) :
    (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) x h != 0#i64) = true ↔ x ≠ 0 := by
  rw [scalar_ne_eq_val_ne, ofIntCore_val x h]
  show x ≠ (0#i64 : IScalar IScalarTy.I64).val ↔ x ≠ 0
  rfl

/-- Reduction of the body computation given all operands are in range. -/
theorem body_reduce (v0 v1 x0 y0 dx dy : IScalar IScalarTy.I64) (i : Std.Usize)
    (hbv0 : -10000 ≤ v0.val ∧ v0.val ≤ 10000) (hbv1 : -10000 ≤ v1.val ∧ v1.val ≤ 10000)
    (hbx0 : -10000 ≤ x0.val ∧ x0.val ≤ 10000) (hby0 : -10000 ≤ y0.val ∧ y0.val ≤ 10000)
    (hbdx : -20000 ≤ dx.val ∧ dx.val ≤ 20000) (hbdy : -20000 ≤ dy.val ∧ dy.val ≤ 20000) :
    ((do
      let i1 ← v0 - x0
      let i2 ← i1 * dy
      let i3 ← v1 - y0
      let i4 ← i3 * dx
      let cross ← i2 - i4
      if (cross != 0#i64) = true then ok (done false)
      else do let i5 ← i + 1#usize; ok (cont i5) :
            Result (ControlFlow Std.Usize Bool)) =
      (if ((v0.val - x0.val) * dy.val - (v1.val - y0.val) * dx.val) ≠ 0 then
          ok (done false) else do let i5 ← i + 1#usize; ok (cont i5))) := by
  obtain ⟨hv0a, hv0b⟩ := hbv0
  obtain ⟨hv1a, hv1b⟩ := hbv1
  obtain ⟨hx0a, hx0b⟩ := hbx0
  obtain ⟨hy0a, hy0b⟩ := hby0
  obtain ⟨hdxa, hdxb⟩ := hbdx
  obtain ⟨hdya, hdyb⟩ := hbdy
  have hp1 : -400000000 ≤ (v0.val - x0.val) * dy.val ∧
      (v0.val - x0.val) * dy.val ≤ 400000000 := by
    constructor
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 20000 - (v0.val - x0.val)) (by linarith : (0:ℤ) ≤ 20000 + dy.val),
        mul_nonneg (by linarith : (0:ℤ) ≤ 20000 + (v0.val - x0.val)) (by linarith : (0:ℤ) ≤ 20000 - dy.val)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 20000 - (v0.val - x0.val)) (by linarith : (0:ℤ) ≤ 20000 + dy.val),
        mul_nonneg (by linarith : (0:ℤ) ≤ 20000 + (v0.val - x0.val)) (by linarith : (0:ℤ) ≤ 20000 - dy.val)]
  have hp2 : -400000000 ≤ (v1.val - y0.val) * dx.val ∧
      (v1.val - y0.val) * dx.val ≤ 400000000 := by
    constructor
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 20000 - (v1.val - y0.val)) (by linarith : (0:ℤ) ≤ 20000 + dx.val),
        mul_nonneg (by linarith : (0:ℤ) ≤ 20000 + (v1.val - y0.val)) (by linarith : (0:ℤ) ≤ 20000 - dx.val)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 20000 - (v1.val - y0.val)) (by linarith : (0:ℤ) ≤ 20000 + dx.val),
        mul_nonneg (by linarith : (0:ℤ) ≤ 20000 + (v1.val - y0.val)) (by linarith : (0:ℤ) ≤ 20000 - dx.val)]
  rw [sub_in_bounds v0 x0 (check_bounds_of_bounds _ (by constructor <;> omega))]
  simp only [bind_ok]
  rw [mul_in_bounds _ dy (check_bounds_of_bounds _ (by simp only [ofIntCore_val]; constructor <;> omega))]
  simp only [bind_ok]
  rw [sub_in_bounds v1 y0 (check_bounds_of_bounds _ (by constructor <;> omega))]
  simp only [bind_ok]
  rw [mul_in_bounds _ dx (check_bounds_of_bounds _ (by simp only [ofIntCore_val]; constructor <;> omega))]
  simp only [bind_ok]
  rw [sub_in_bounds _ _ (check_bounds_of_bounds _ (by simp only [ofIntCore_val]; constructor <;> omega))]
  simp only [bind_ok]
  simp only [ofIntCore_val, scalar_ne_eq_val_ne]

/-- Correctness of the loop: if it returns `ok b`, then either every index in
`[i, n)` is collinear (`b = true`), or some index in that range has nonzero
cross product (`b = false`). -/
theorem loop_correct (coordinates : Slice (alloc.vec.Vec Std.I64)) (n : Std.Usize)
    (x0 y0 dx dy : Std.I64) (hlen : (n : ℕ) ≤ coordinates.val.length)
    (hpt : ∀ m : ℕ, (hm : m < coordinates.val.length) → 2 ≤ (coordinates.val[m]'hm).val.length)
    (hb_v : ∀ m : ℕ, (hm : m < coordinates.val.length) →
        (hn : 2 ≤ (coordinates.val[m]'hm).val.length) →
        (-10000 ≤ (((coordinates.val[m]'hm).val[(0 : ℕ)]' (by omega)).val) ∧
          (((coordinates.val[m]'hm).val[(0 : ℕ)]' (by omega)).val) ≤ 10000) ∧
        (-10000 ≤ (((coordinates.val[m]'hm).val[(1 : ℕ)]' (by omega)).val) ∧
          (((coordinates.val[m]'hm).val[(1 : ℕ)]' (by omega)).val) ≤ 10000))
    (hb_x0 : -10000 ≤ x0.val ∧ x0.val ≤ 10000)
    (hb_y0 : -10000 ≤ y0.val ∧ y0.val ≤ 10000)
    (hb_dx : -20000 ≤ dx.val ∧ dx.val ≤ 20000)
    (hb_dy : -20000 ≤ dy.val ∧ dy.val ≤ 20000) :
    ∀ (i : Std.Usize) (b : Bool),
      check_straight_line_loop coordinates n x0 y0 dx dy i = ok b →
        (b = false → ∃ m : Std.Usize, (i : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) < n ∧ bodyCross coordinates n x0 y0 dx dy m ≠ 0) ∧
        (b = true → ∀ m : Std.Usize, (i : ℕ) ≤ (m : ℕ) → (m : ℕ) < n → bodyCross coordinates n x0 y0 dx dy m = 0) := by
  have key : ∀ (k : ℕ) (i : Std.Usize) (b : Bool),
      (n : ℕ) - (i : ℕ) ≤ k →
      check_straight_line_loop coordinates n x0 y0 dx dy i = ok b →
        (b = false → ∃ m : Std.Usize, (i : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) < n ∧ bodyCross coordinates n x0 y0 dx dy m ≠ 0) ∧
        (b = true → ∀ m : Std.Usize, (i : ℕ) ≤ (m : ℕ) → (m : ℕ) < n → bodyCross coordinates n x0 y0 dx dy m = 0) := by
    intro k
    induction k with
    | zero =>
      intro i b hk hloop
      have hnle : (n : ℕ) ≤ (i : ℕ) := by omega
      have hval : check_straight_line_loop coordinates n x0 y0 dx dy i = ok true := by
        rw [loop_unfold, body_eq]
        have hnot : ¬ ((i : Std.Usize) < n) := by
          intro hlt
          have hlt' : (i : ℕ) < (n : ℕ) := hlt
          omega
        rw [if_neg hnot]
        simp
      rw [hval] at hloop
      have hbtrue : b = true := by simpa using hloop
      refine ⟨?_, ?_⟩
      · intro hb; rw [hbtrue] at hb; exact absurd hb (by decide)
      · intro _ m him hn
        exact absurd (lt_of_le_of_lt him hn) (by omega)
    | succ k ih =>
      intro i b hk hloop
      by_cases hin : (i : Std.Usize) < n
      · rw [loop_unfold, body_eq, if_pos hin] at hloop
        have hib : (i : ℕ) < coordinates.val.length := by
          have : (i : ℕ) < (n : ℕ) := hin
          omega
        have hiv : coordinates.index_usize i = ok (coordinates.val[(i : ℕ)]) :=
          slice_index_usize_eq coordinates i hib
        have hc0 : ((0#usize : Std.Usize) : ℕ) = 0 := rfl
        have hc1 : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
        have hlen0 : ((0#usize : Std.Usize) : ℕ) < (coordinates.val[(i : ℕ)]).val.length := by
          have := hpt (i : ℕ) hib; omega
        have hlen1 : ((1#usize : Std.Usize) : ℕ) < (coordinates.val[(i : ℕ)]).val.length := by
          have := hpt (i : ℕ) hib; omega
        have hxi : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
            (coordinates.val[(i : ℕ)]) 0#usize = ok ((coordinates.val[(i : ℕ)]).val[(0#usize : Std.Usize)]) :=
          vec_index_eq _ 0#usize hlen0
        have hyi : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
            (coordinates.val[(i : ℕ)]) 1#usize = ok ((coordinates.val[(i : ℕ)]).val[(1#usize : Std.Usize)]) :=
          vec_index_eq _ 1#usize hlen1
        have hbi := hb_v (i : ℕ) hib (hpt (i : ℕ) hib)
        set v0 : IScalar IScalarTy.I64 := (coordinates.val[(i : ℕ)]).val[(0#usize : Std.Usize)] with hv0def
        set v1 : IScalar IScalarTy.I64 := (coordinates.val[(i : ℕ)]).val[(1#usize : Std.Usize)] with hv1def
        have hbv0 : -10000 ≤ v0.val ∧ v0.val ≤ 10000 := hbi.1
        have hbv1 : -10000 ≤ v1.val ∧ v1.val ≤ 10000 := hbi.2
        have hbody := body_reduce v0 v1 x0 y0 dx dy i hbv0 hbv1 hb_x0 hb_y0 hb_dx hb_dy
        rw [hiv] at hloop
        simp only [bind_ok] at hloop
        rw [hxi, hyi] at hloop
        simp only [bind_ok] at hloop
        rw [hbody] at hloop
        have hcross : (((v0.val - x0.val) * dy.val - (v1.val - y0.val) * dx.val) : ℤ) =
            bodyCross coordinates n x0 y0 dx dy i := by
          show _ = _
          simp only [bodyCross]
          have hbang : coordinates.val[(i : ℕ)]! = coordinates.val[(i : ℕ)] :=
            getElem!_pos _ (i : ℕ) hib
          have e0 : (coordinates.val[(i : ℕ)]).val[0]! = v0.val := by
            rw [hv0def, getElem!_pos _ (0 : ℕ) (by simpa using hlen0)]
            congr 1
          have e1 : (coordinates.val[(i : ℕ)]).val[1]! = v1.val := by
            rw [hv1def, getElem!_pos _ (1 : ℕ) (by simpa using hlen1)]
            congr 1
          rw [hbang, e0, e1]
        have hinN : (i : ℕ) < (n : ℕ) := hin
        by_cases hcond : (((v0.val - x0.val) * dy.val - (v1.val - y0.val) * dx.val) : ℤ) ≠ 0
        · rw [if_pos hcond] at hloop
          have hbfalse : b = false := by simpa using hloop
          refine ⟨?_, ?_⟩
          · intro _
            exact ⟨i, le_rfl, hinN, hcross ▸ hcond⟩
          · intro hb; rw [hbfalse] at hb; exact absurd hb (by decide)
        · rw [if_neg hcond] at hloop
          have hsucc : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
            have hi := UScalar.hmax i
            have hn := UScalar.hmax n
            omega
          rw [succ_reduce i hsucc] at hloop
          simp only [bind_ok] at hloop
          set jnext : Std.Usize := { bv := ⟨(i : ℕ) + 1, hsucc⟩ } with hjnextdef
          have hjval : (jnext : ℕ) = (i : ℕ) + 1 := rfl
          have hile : (i : ℕ) ≤ (jnext : ℕ) := by omega
          have hcont : check_straight_line_loop coordinates n x0 y0 dx dy jnext = ok b := hloop
          obtain ⟨hwit, hall⟩ := ih jnext b (by omega) hcont
          refine ⟨?_, ?_⟩
          · intro hb
            obtain ⟨m, hm1, hm2, hm3⟩ := hwit hb
            exact ⟨m, by omega, hm2, hm3⟩
          · intro hb m him hn
            have hbci : bodyCross coordinates n x0 y0 dx dy i = 0 := by
              rw [← hcross]; exact not_not.mp hcond
            rcases Nat.lt_or_ge (i : ℕ) (m : ℕ) with hlt | hge
            · exact hall hb m (by omega) hn
            · have hmi : (m : ℕ) = (i : ℕ) := by omega
              have hmeq : m = i := UScalar.val_eq_imp_iff.mpr hmi
              rw [hmeq]; exact hbci
      · have hval : check_straight_line_loop coordinates n x0 y0 dx dy i = ok true := by
          rw [loop_unfold, body_eq, if_neg hin]; simp
        rw [hval] at hloop
        have hbtrue : b = true := by simpa using hloop
        refine ⟨?_, ?_⟩
        · intro hb; rw [hbtrue] at hb; exact absurd hb (by decide)
        · intro _ m him hn
          have hni : (n : ℕ) ≤ (i : ℕ) := by
            by_contra hc
            exact hin (by exact_mod_cast Nat.lt_of_not_le hc)
          exact absurd (lt_of_le_of_lt him hn) (by omega)
  intro i b hloop
  exact key ((n : ℕ) - (i : ℕ)) i b le_rfl hloop

end Aegis.CheckStraightLine

end -- Aegis.CheckStraightLine.Code.Correctness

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

  -- Bridge: `pts.getD` at a valid index reduces to the mapped point.
  theorem pts_getD (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ)
      (hi : i < coordinates.val.length) :
      (pts coordinates).getD i [] = (coordinates.val[i]'hi).val.map (fun z => z.val) := by
    unfold pts
    rw [List.getD_eq_getElem _ _ (by simp; exact hi), List.getElem_map]

  -- `px` at a valid index equals the raw x read.
  theorem px_eq (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ)
      (hi : i < coordinates.val.length) (h0 : 0 < (coordinates.val[i]'hi).val.length) :
      px coordinates i = ((coordinates.val[i]'hi).val[(0 : ℕ)]' (by omega)).val := by
    unfold px
    rw [pts_getD coordinates i hi]
    rw [List.getD_eq_getElem _ _ (by simp; exact h0), List.getElem_map]

  -- `py` at a valid index equals the raw y read.
  theorem py_eq (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ)
      (hi : i < coordinates.val.length) (h1 : 1 < (coordinates.val[i]'hi).val.length) :
      py coordinates i = ((coordinates.val[i]'hi).val[(1 : ℕ)]' (by omega)).val := by
    unfold py
    rw [pts_getD coordinates i hi]
    rw [List.getD_eq_getElem _ _ (by simp; exact h1), List.getElem_map]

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
    intro r hr hrfalse
    unfold check_straight_line at hr
    have hlen : (Slice.len coordinates : ℕ) = coordinates.val.length := by
      rfl
    by_cases hle : (Slice.len coordinates : Std.Usize) ≤ 2#usize
    · -- then-branch: result is ok true, contradiction with r = false
      rw [if_pos hle] at hr
      simp only [ok.injEq] at hr
      rw [← hr] at hrfalse
      exact absurd hrfalse (by decide)
    · rw [if_neg hle] at hr
      -- n = Slice.len > 2, so length ≥ 3
      have hn3 : (2#usize : Std.Usize) < (Slice.len coordinates : Std.Usize) := not_le.mp hle
      have hn3N : 2 < (Slice.len coordinates : ℕ) := by
        have h2 : ((2#usize : Std.Usize) : ℕ) = 2 := rfl
        have hc : ((2#usize : Std.Usize) : ℕ) < (Slice.len coordinates : ℕ) := by
          exact_mod_cast hn3
        omega
      have hlen3 : 2 < coordinates.val.length := by rw [← hlen]; exact hn3N
      -- bounds for index reads
      have hb0 : ((0#usize : Std.Usize) : ℕ) < coordinates.val.length := by
        have : ((0#usize : Std.Usize) : ℕ) = 0 := rfl
        rw [this]; omega
      have hb1 : ((1#usize : Std.Usize) : ℕ) < coordinates.val.length := by
        have : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
        rw [this]; omega
      -- simplify the reads in the else branch
      have hiv0 : coordinates.index_usize 0#usize = ok (coordinates.val[(0 : ℕ)]) :=
        slice_index_usize_eq coordinates 0#usize hb0
      have hiv1 : coordinates.index_usize 1#usize = ok (coordinates.val[(1 : ℕ)]) :=
        slice_index_usize_eq coordinates 1#usize hb1
      -- point lengths are 2
      have hpt0 : 2 ≤ (coordinates.val[(0 : ℕ)]'hb0).val.length := by
        have hd := h.dims 0 hb0
        rw [pts_getD coordinates 0 hb0, List.length_map] at hd
        omega
      have hpt1 : 2 ≤ (coordinates.val[(1 : ℕ)]'hb1).val.length := by
        have hd := h.dims 1 hb1
        rw [pts_getD coordinates 1 hb1, List.length_map] at hd
        omega
      -- bounds within the points
      have hb00 : ((0#usize : Std.Usize) : ℕ) < (coordinates.val[(0:ℕ)]).val.length := by
        have h00 : ((0#usize : Std.Usize) : ℕ) = 0 := rfl; omega
      have hb01 : ((1#usize : Std.Usize) : ℕ) < (coordinates.val[(0:ℕ)]).val.length := by
        have h01 : ((1#usize : Std.Usize) : ℕ) = 1 := rfl; omega
      have hb10 : ((0#usize : Std.Usize) : ℕ) < (coordinates.val[(1:ℕ)]).val.length := by
        have h10 : ((0#usize : Std.Usize) : ℕ) = 0 := rfl; omega
      have hb11 : ((1#usize : Std.Usize) : ℕ) < (coordinates.val[(1:ℕ)]).val.length := by
        have h11 : ((1#usize : Std.Usize) : ℕ) = 1 := rfl; omega
      -- reduce the index/vec reads in hr
      rw [hiv0] at hr
      simp only [bind_ok] at hr
      rw [hiv1] at hr
      simp only [bind_ok] at hr
      -- Vec.index reads at 0 and 1 of each point
      have hv0_0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
          (coordinates.val[(0 : ℕ)]) 0#usize = ok ((coordinates.val[(0:ℕ)]).val[(0#usize : Std.Usize)]) :=
        vec_index_eq _ 0#usize hb00
      have hv0_1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
          (coordinates.val[(0 : ℕ)]) 1#usize = ok ((coordinates.val[(0:ℕ)]).val[(1#usize : Std.Usize)]) :=
        vec_index_eq _ 1#usize hb01
      have hv1_0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
          (coordinates.val[(1 : ℕ)]) 0#usize = ok ((coordinates.val[(1:ℕ)]).val[(0#usize : Std.Usize)]) :=
        vec_index_eq _ 0#usize hb10
      have hv1_1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
          (coordinates.val[(1 : ℕ)]) 1#usize = ok ((coordinates.val[(1:ℕ)]).val[(1#usize : Std.Usize)]) :=
        vec_index_eq _ 1#usize hb11
      rw [hv0_0, hv0_1, hv1_0, hv1_1] at hr
      simp only [bind_ok] at hr
      -- now hr is a loop equation; generalize the read values
      have hloop := hr
      revert hloop
      set x0 := ((coordinates.val[(0:ℕ)]).val[(0#usize : Std.Usize)] : IScalar IScalarTy.I64) with hx0eq
      set y0 := ((coordinates.val[(0:ℕ)]).val[(1#usize : Std.Usize)] : IScalar IScalarTy.I64) with hy0eq
      set x1 := ((coordinates.val[(1:ℕ)]).val[(0#usize : Std.Usize)] : IScalar IScalarTy.I64) with hx1eq
      set y1 := ((coordinates.val[(1:ℕ)]).val[(1#usize : Std.Usize)] : IScalar IScalarTy.I64) with hy1eq
      intro hloop
      subst hrfalse
      -- val-equalities connecting the generalized reads to px/py at indices 0,1
      have hx0v : x0.val = px coordinates 0 := by
        rw [hx0eq, px_eq coordinates 0 hb0 (by omega)]
        exact congrArg (fun a : Std.I64 => (a : ℤ)) (Array.ugetElem_eq_getElem hb00)
      have hy0v : y0.val = py coordinates 0 := by
        rw [hy0eq, py_eq coordinates 0 hb0 (by omega)]
        exact congrArg (fun a : Std.I64 => (a : ℤ)) (Array.ugetElem_eq_getElem hb01)
      have hx1v : x1.val = px coordinates 1 := by
        rw [hx1eq, px_eq coordinates 1 hb1 (by omega)]
        exact congrArg (fun a : Std.I64 => (a : ℤ)) (Array.ugetElem_eq_getElem hb10)
      have hy1v : y1.val = py coordinates 1 := by
        rw [hy1eq, py_eq coordinates 1 hb1 (by omega)]
        exact congrArg (fun a : Std.I64 => (a : ℤ)) (Array.ugetElem_eq_getElem hb11)
      -- bounds-check facts so the monadic subtraction/multiplication reduce
      have hbX : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (x1.val - x0.val) = true := by
        apply Aegis.CheckStraightLine.check_bounds_of_bounds
        have hx0 := h.x_bounds 0 hb0
        have hx1 := h.x_bounds 1 hb1
        constructor <;> omega
      have hbY : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (y1.val - y0.val) = true := by
        apply Aegis.CheckStraightLine.check_bounds_of_bounds
        have hy0 := h.y_bounds 0 hb0
        have hy1 := h.y_bounds 1 hb1
        constructor <;> omega
      -- reduce the monadic binds over ok values in the loop equation
      rw [sub_in_bounds x1 x0 hbX, sub_in_bounds y1 y0 hbY] at hloop
      simp only [bind_ok] at hloop
      -- abstract the (plain integer) increment values, now concrete
      set dX : Std.I64 :=
        Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (x1.val - x0.val)
          (by exact decide_eq_true_eq.mp hbX) with hdX
      set dY : Std.I64 :=
        Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (y1.val - y0.val)
          (by exact decide_eq_true_eq.mp hbY) with hdY
      -- bound hypotheses for the points used by loop_correct
      have hpt : ∀ m : ℕ, (hm : m < coordinates.val.length) →
          2 ≤ (coordinates.val[m]'hm).val.length := by
        intro m hm
        have hd := h.dims m hm
        rw [pts_getD coordinates m hm, List.length_map] at hd
        omega
      have hb_v : ∀ m : ℕ, (hm : m < coordinates.val.length) →
          (hn : 2 ≤ (coordinates.val[m]'hm).val.length) →
          (-10000 ≤ (((coordinates.val[m]'hm).val[(0 : ℕ)]' (by omega)).val) ∧
            (((coordinates.val[m]'hm).val[(0 : ℕ)]' (by omega)).val) ≤ 10000) ∧
          (-10000 ≤ (((coordinates.val[m]'hm).val[(1 : ℕ)]' (by omega)).val) ∧
            (((coordinates.val[m]'hm).val[(1 : ℕ)]' (by omega)).val) ≤ 10000) := by
        intro m hm hn
        have hx := h.x_bounds m hm
        have hy := h.y_bounds m hm
        rw [px_eq coordinates m hm (by omega)] at hx
        rw [py_eq coordinates m hm (by omega)] at hy
        exact ⟨hx, hy⟩
      have hb_x0 : -10000 ≤ (x0 : Std.I64).val ∧ (x0 : Std.I64).val ≤ 10000 := by
        rw [hx0v]; exact h.x_bounds 0 hb0
      have hb_y0 : -10000 ≤ (y0 : Std.I64).val ∧ (y0 : Std.I64).val ≤ 10000 := by
        rw [hy0v]; exact h.y_bounds 0 hb0
      have hb_dX : -20000 ≤ dX.val ∧ dX.val ≤ 20000 := by
        have hdXval : dX.val = x1.val - x0.val :=
          Aegis.CheckStraightLine.ofIntCore_val _ (by
            have hx0 := h.x_bounds 0 hb0
            have hx1 := h.x_bounds 1 hb1
            constructor <;> omega)
        rw [hdXval]
        have hx0 := h.x_bounds 0 hb0
        have hx1 := h.x_bounds 1 hb1
        constructor <;> omega
      have hb_dY : -20000 ≤ dY.val ∧ dY.val ≤ 20000 := by
        have hdYval : dY.val = y1.val - y0.val :=
          Aegis.CheckStraightLine.ofIntCore_val _ (by
            have hy0 := h.y_bounds 0 hb0
            have hy1 := h.y_bounds 1 hb1
            constructor <;> omega)
        rw [hdYval]
        have hy0 := h.y_bounds 0 hb0
        have hy1 := h.y_bounds 1 hb1
        constructor <;> omega
      have hlen' : (Slice.len coordinates : ℕ) ≤ coordinates.val.length := le_of_eq hlen
      have hcor := Aegis.CheckStraightLine.loop_correct coordinates (Slice.len coordinates)
        x0 y0 dX dY hlen' hpt hb_v hb_x0 hb_y0 hb_dX hb_dY (2#usize) false hloop
      obtain ⟨hwit, _⟩ := hcor
      obtain ⟨m, hm_ge2, hm_lt, hm_ne⟩ := hwit rfl
      -- indices 0,1 valid and bounds
      have hmN : (m : ℕ) < coordinates.val.length := by rw [← hlen]; exact hm_lt
      -- point m length is ≥ 2
      have hptm : 2 ≤ (coordinates.val[(m : ℕ)]'hmN).val.length := by
        have hd := h.dims (m : ℕ) hmN
        rw [pts_getD coordinates (m : ℕ) hmN, List.length_map] at hd
        omega
      have h2u : ((2#usize : Std.Usize) : ℕ) = 2 := rfl
      refine ⟨0, 1, (m : ℕ), by norm_num, by omega, hmN, ?_⟩
      -- relate px/py at 0,1,m to the raw reads
      have hx0eq : px coordinates 0 = ((coordinates.val[(0:ℕ)]'hb0).val[(0:ℕ)]' (by omega)).val :=
        px_eq coordinates 0 hb0 (by omega)
      have hy0eq : py coordinates 0 = ((coordinates.val[(0:ℕ)]'hb0).val[(1:ℕ)]' (by omega)).val :=
        py_eq coordinates 0 hb0 (by omega)
      have hx1eq : px coordinates 1 = ((coordinates.val[(1:ℕ)]'hb1).val[(0:ℕ)]' (by omega)).val :=
        px_eq coordinates 1 hb1 (by omega)
      have hy1eq : py coordinates 1 = ((coordinates.val[(1:ℕ)]'hb1).val[(1:ℕ)]' (by omega)).val :=
        py_eq coordinates 1 hb1 (by omega)
      have hxmeq : px coordinates (m : ℕ) = ((coordinates.val[(m:ℕ)]'hmN).val[(0:ℕ)]' (by omega)).val :=
        px_eq coordinates (m : ℕ) hmN (by omega)
      have hymeq : py coordinates (m : ℕ) = ((coordinates.val[(m:ℕ)]'hmN).val[(1:ℕ)]' (by omega)).val :=
        py_eq coordinates (m : ℕ) hmN (by omega)
      -- the increment values equal differences of px/py at indices 1 and 0
      have hdXeq : dX = px coordinates 1 - px coordinates 0 := by
        have hdXval : dX.val = x1.val - x0.val :=
          Aegis.CheckStraightLine.ofIntCore_val _ (by
            have hx0 := h.x_bounds 0 hb0
            have hx1 := h.x_bounds 1 hb1
            constructor <;> omega)
        have hbd : (dX : ℤ) = dX.val := rfl
        rw [hbd, hdXval, ← hx0v, ← hx1v]
      have hdYeq : dY = py coordinates 1 - py coordinates 0 := by
        have hdYval : dY.val = y1.val - y0.val :=
          Aegis.CheckStraightLine.ofIntCore_val _ (by
            have hy0 := h.y_bounds 0 hb0
            have hy1 := h.y_bounds 1 hb1
            constructor <;> omega)
        have hbd : (dY : ℤ) = dY.val := rfl
        rw [hbd, hdYval, ← hy0v, ← hy1v]
      -- bang reads equal the bounded reads used by px/py at m
      have hM0 : (coordinates.val[(m:ℕ)]!).val[(0:ℕ)]! =
          ((coordinates.val[(m:ℕ)]'hmN).val[(0:ℕ)]' (by omega)).val := by
        rw [getElem!_pos _ (m:ℕ) hmN, getElem!_pos _ (0:ℕ) (by omega)]
      have hM1 : (coordinates.val[(m:ℕ)]!).val[(1:ℕ)]! =
          ((coordinates.val[(m:ℕ)]'hmN).val[(1:ℕ)]' (by omega)).val := by
        rw [getElem!_pos _ (m:ℕ) hmN, getElem!_pos _ (1:ℕ) (by omega)]
      -- bodyCross at m equals -(D 0 1 m)
      have hbody : Aegis.CheckStraightLine.bodyCross coordinates (Slice.len coordinates)
          x0 y0 dX dY m =
          - ((px coordinates 1 - px coordinates 0) * (py coordinates (m:ℕ) - py coordinates 0) -
              (py coordinates 1 - py coordinates 0) * (px coordinates (m:ℕ) - px coordinates 0)) := by
        unfold Aegis.CheckStraightLine.bodyCross
        simp only []
        rw [hx0v, hy0v, hdXeq, hdYeq, hM0, hM1, ← hxmeq, ← hymeq]; ring
      rw [hbody] at hm_ne
      -- bodyCross = -(D 0 1 m), so the negated cross being nonzero gives D ≠ 0
      intro hDzero
      apply hm_ne
      unfold D at hDzero
      rw [hDzero]; ring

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
    sorry

  theorem spec_9_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r →
          (∃ i j k : ℕ, i < j ∧ j < k ∧ k < coordinates.val.length ∧
              D coordinates i j k ≠ 0) →
            r = false) := by
    sorry

  end AegisSpec.CheckStraightLine
