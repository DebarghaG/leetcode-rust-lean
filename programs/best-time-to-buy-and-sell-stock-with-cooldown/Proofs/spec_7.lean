import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_7` (best-time-to-buy-and-sell-stock-with-cooldown).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfit.Code.Helpers

-- Helper lemmas for computing `max_profit_loop` on short price slices.

open Aeneas Aeneas.Std Result
open Aegis.MaxProfit

namespace Aegis.MaxProfit.SpecHelpers

/-- Reduction of scalar subtraction when the result is in range. -/
theorem sub_eq_ok (x y : Std.I64)
    (hb : -2 ^ (63 : ℕ) ≤ x.val - y.val ∧ x.val - y.val < 2 ^ (63 : ℕ)) :
    x - y = ok (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (x.val - y.val) hb) := by
  show Aeneas.Std.IScalar.sub x y = _
  unfold Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.Result.ofOption
  have hcb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (x.val - y.val) = true := by
    rw [Aeneas.Std.IScalar.check_bounds]; exact decide_eq_true_eq.mpr hb
  rw [dif_pos hcb]

/-- Reduction of scalar addition when the result is in range. -/
theorem add_eq_ok (x y : Std.I64)
    (hb : -2 ^ (63 : ℕ) ≤ x.val + y.val ∧ x.val + y.val < 2 ^ (63 : ℕ)) :
    x + y = ok (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (x.val + y.val) hb) := by
  show Aeneas.Std.IScalar.add x y = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.Result.ofOption
  have hcb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (x.val + y.val) = true := by
    rw [Aeneas.Std.IScalar.check_bounds]; exact decide_eq_true_eq.mpr hb
  rw [dif_pos hcb]

/-- The loop body, evaluated at a valid index `i < n`, returns `cont` with the
    updated state (still carrying the scalar `ite`/arithmetic expressions). -/
theorem body_pos (prices : Slice Std.I64) (n : Std.Usize)
    (hold sold rest : Std.I64) (i : Std.Usize) (h : i < n) (p : Std.I64)
    (hp : Slice.index_usize prices i = ok p) :
    max_profit_loop.body prices n hold sold rest i
      = (do
          let buy ← rest - p
          let hold1 ← if hold > buy then ok hold else ok buy
          let sold1 ← hold + p
          let rest1 ← if rest > sold then ok rest else ok sold
          let i1 ← i + 1#usize
          ok (ControlFlow.cont (hold1, sold1, rest1, i1))) := by
  unfold max_profit_loop.body
  rw [if_pos h]
  simp only [hp, bind_ok, pure_bind]

/-- Reconstruction of `Slice.index_usize` on a valid index. -/
theorem index_usize_ok {α : Type} (s : Slice α) (i : Usize) (h : (i : ℕ) < s.val.length) :
    Slice.index_usize s i = ok ((s.val : List α)[(i : ℕ)]) := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem h]

section LoopComputation

open Aeneas Aeneas.Std Result
open Aegis.MaxProfit

theorem val_ofIntCore (z : ℤ) (h : -2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) ≤ z ∧
      z < 2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1)) :
    (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 z h).val = z := by
  simp only [Aeneas.Std.IScalar.ofInt_val_eq]

/-- Helper to build a scalar from an integer with the range proof baked in. -/
noncomputable def sc (z : ℤ) (h : -9223372036854775808 ≤ z ∧ z < 9223372036854775808) :
    Std.I64 :=
  @Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 z
    (by
      have : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
      simp only [this] at h ⊢
      norm_num
      exact ⟨h.1, h.2⟩)

theorem sc_val (z : ℤ) (h : -9223372036854775808 ≤ z ∧ z < 9223372036854775808) :
    (sc z h).val = z := val_ofIntCore _ _

/-- Iteration 1: state (hold=-1e9, sold=-1e9, rest=0, i=0), price `p`. -/
theorem body_iter1 (prices : Slice Std.I64) (n : Std.Usize) (hn : n.val = 2)
    (p : Std.I64) (hp : Slice.index_usize prices (0#usize) = ok p)
    (hp0 : 0 ≤ p.val) (hp1 : p.val ≤ 1000) :
    max_profit_loop.body prices n (sc (-1000000000) (by omega))
        (sc (-1000000000) (by omega)) (sc 0 (by omega)) (0#usize)
      = ok (ControlFlow.cont
          (sc (-p.val) (by omega),
           sc (-1000000000 + p.val) (by omega),
           sc 0 (by omega),
           (1#usize))) := by
  have nb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  have hi : (0#usize : Std.Usize) < n := by
    have : ((0#usize : Std.Usize) : ℕ) < (n : ℕ) := by rw [hn]; decide
    exact (Bvify.Usize.lt_bv _ _).mpr this
  rw [body_pos prices n _ _ _ (0#usize) hi p hp]
  have v0 : (sc (0:ℤ) (by omega)).val = 0 := sc_val _ _
  have vh : (sc (-1000000000 : ℤ) (by omega)).val = -1000000000 := sc_val _ _
  have e1 : (sc 0 (by omega)) - p
      = ok (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (0 - p.val)
          (by constructor <;> · rw [nb]; norm_num; omega)) := by
    have := sub_eq_ok (sc 0 (by omega)) p (by constructor <;> omega)
    simpa only [v0] using this
  rw [e1]
  simp only [bind_ok]
  have c1 : ¬ ((sc (-1000000000) (by omega)) >
      (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (0 - p.val)
        (by constructor <;> · rw [nb]; norm_num; omega))) := by
    rw [gt_iff_lt, IScalar.lt_equiv]
    simp only [sc_val, val_ofIntCore]
    omega
  rw [if_neg c1]
  simp only [bind_ok]
  have e3 : (sc (-1000000000) (by omega)) + p
      = ok (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-1000000000 + p.val)
          (by constructor <;> · rw [nb]; norm_num; omega)) := by
    have := add_eq_ok (sc (-1000000000) (by omega)) p (by constructor <;> omega)
    simpa only [vh] using this
  rw [e3]
  simp only [bind_ok]
  have c4 : (sc 0 (by omega)) > (sc (-1000000000) (by omega)) := by
    rw [gt_iff_lt, IScalar.lt_equiv]
    simp only [v0, vh]
    omega
  rw [if_pos c4]
  simp only [bind_ok]
  have e6 : (0#usize : Std.Usize) + 1#usize = ok (1#usize) := by
    show Aeneas.Std.UScalar.add (0#usize) (1#usize) = _
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
      Aeneas.Std.Result.ofOption
    have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize
        (((0#usize : Std.Usize) : ℕ) + ((1#usize : Std.Usize) : ℕ)) = true := by
      have hval : (((0#usize : Std.Usize) : ℕ) + ((1#usize : Std.Usize) : ℕ)) = 1 := rfl
      rw [Aeneas.Std.UScalar.check_bounds, hval]
      have hnb : Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl
      have hle := System.Platform.le_numBits
      rw [hnb]
      simp only [decide_eq_true_eq]
      exact Nat.one_lt_two_pow (by omega)
    rw [dif_pos hb]
    rfl
  rw [e6]
  simp only [bind_ok]
  have eq1 : sc (-p.val) (by omega)
      = @Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (0 - p.val)
          (by constructor <;> · rw [nb]; norm_num; omega) := by
    show _ = _
    congr 1
    ring
  have eq2 : sc (-1000000000 + p.val) (by omega)
      = @Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-1000000000 + p.val)
          (by constructor <;> · rw [nb]; norm_num; omega) := rfl
  rw [eq1, eq2]

/-- Iteration 2, condition false branch (`hold ≤ buy`). -/
theorem body_iter2_false (prices : Slice Std.I64) (n : Std.Usize) (hn : n.val = 2)
    (p0 p1 : Std.I64) (hp0 : 0 ≤ p0.val) (hp1 : p0.val ≤ 1000)
    (hq0 : 0 ≤ p1.val) (hq1 : p1.val ≤ 1000)
    (hle : p1.val ≤ p0.val)
    (hp : Slice.index_usize prices (1#usize) = ok p1) :
    max_profit_loop.body prices n (sc (-p0.val) (by omega))
        (sc (-1000000000 + p0.val) (by omega)) (sc 0 (by omega)) (1#usize)
      = ok (ControlFlow.cont
          (sc (-p1.val) (by omega),
           sc (-p0.val + p1.val) (by omega),
           sc 0 (by omega),
           (2#usize))) := by
  have nb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  have hi : (1#usize : Std.Usize) < n := by
    have : ((1#usize : Std.Usize) : ℕ) < (n : ℕ) := by rw [hn]; decide
    exact (Bvify.Usize.lt_bv _ _).mpr this
  rw [body_pos prices n _ _ _ (1#usize) hi p1 hp]
  have v0 : (sc (0:ℤ) (by omega)).val = 0 := sc_val _ _
  have vh : (sc (-p0.val) (by omega)).val = -p0.val := sc_val _ _
  have vs : (sc (-1000000000 + p0.val) (by omega)).val = -1000000000 + p0.val := sc_val _ _
  have e1 : (sc 0 (by omega)) - p1
      = ok (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (0 - p1.val)
          (by constructor <;> · rw [nb]; norm_num; omega)) := by
    have := sub_eq_ok (sc 0 (by omega)) p1 (by constructor <;> omega)
    simpa only [v0] using this
  rw [e1]
  simp only [bind_ok]
  have c1 : ¬ ((sc (-p0.val) (by omega)) >
      (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (0 - p1.val)
        (by constructor <;> · rw [nb]; norm_num; omega))) := by
    rw [gt_iff_lt, IScalar.lt_equiv]
    simp only [sc_val, val_ofIntCore]
    omega
  rw [if_neg c1]
  simp only [bind_ok]
  have e3 : (sc (-p0.val) (by omega)) + p1
      = ok (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
          (by constructor <;> · rw [nb]; norm_num; omega)) := by
    have := add_eq_ok (sc (-p0.val) (by omega)) p1 (by constructor <;> omega)
    simpa only [vh] using this
  rw [e3]
  simp only [bind_ok]
  have c4 : (sc 0 (by omega)) > (sc (-1000000000 + p0.val) (by omega)) := by
    rw [gt_iff_lt, IScalar.lt_equiv]
    simp only [v0, vs]
    omega
  rw [if_pos c4]
  simp only [bind_ok]
  have e6 : (1#usize : Std.Usize) + 1#usize = ok (2#usize) := by
    show Aeneas.Std.UScalar.add (1#usize) (1#usize) = _
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
      Aeneas.Std.Result.ofOption
    have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize
        (((1#usize : Std.Usize) : ℕ) + ((1#usize : Std.Usize) : ℕ)) = true := by
      have hval : (((1#usize : Std.Usize) : ℕ) + ((1#usize : Std.Usize) : ℕ)) = 2 := rfl
      rw [Aeneas.Std.UScalar.check_bounds, hval]
      have hnb : Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl
      have hle := System.Platform.le_numBits
      rw [hnb]
      simp only [decide_eq_true_eq]
      calc (2:ℕ) = 2^1 := rfl
        _ < 2 ^ System.Platform.numBits := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [dif_pos hb]
    rfl
  rw [e6]
  simp only [bind_ok]
  have eq1 : sc (-p1.val) (by omega)
      = @Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (0 - p1.val)
          (by constructor <;> · rw [nb]; norm_num; omega) := by
    show _ = _
    congr 1
    ring
  have eq2 : sc (-p0.val + p1.val) (by omega)
      = @Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
          (by constructor <;> · rw [nb]; norm_num; omega) := rfl
  rw [eq1, eq2]

/-- Iteration 2, condition true branch (`hold > buy`). -/
theorem body_iter2_true (prices : Slice Std.I64) (n : Std.Usize) (hn : n.val = 2)
    (p0 p1 : Std.I64) (hp0 : 0 ≤ p0.val) (hp1 : p0.val ≤ 1000)
    (hq0 : 0 ≤ p1.val) (hq1 : p1.val ≤ 1000)
    (hlt : p0.val < p1.val)
    (hp : Slice.index_usize prices (1#usize) = ok p1) :
    max_profit_loop.body prices n (sc (-p0.val) (by omega))
        (sc (-1000000000 + p0.val) (by omega)) (sc 0 (by omega)) (1#usize)
      = ok (ControlFlow.cont
          (sc (-p0.val) (by omega),
           sc (-p0.val + p1.val) (by omega),
           sc 0 (by omega),
           (2#usize))) := by
  have nb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  have hi : (1#usize : Std.Usize) < n := by
    have : ((1#usize : Std.Usize) : ℕ) < (n : ℕ) := by rw [hn]; decide
    exact (Bvify.Usize.lt_bv _ _).mpr this
  rw [body_pos prices n _ _ _ (1#usize) hi p1 hp]
  have v0 : (sc (0:ℤ) (by omega)).val = 0 := sc_val _ _
  have vh : (sc (-p0.val) (by omega)).val = -p0.val := sc_val _ _
  have vs : (sc (-1000000000 + p0.val) (by omega)).val = -1000000000 + p0.val := sc_val _ _
  have e1 : (sc 0 (by omega)) - p1
      = ok (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (0 - p1.val)
          (by constructor <;> · rw [nb]; norm_num; omega)) := by
    have := sub_eq_ok (sc 0 (by omega)) p1 (by constructor <;> omega)
    simpa only [v0] using this
  rw [e1]
  simp only [bind_ok]
  have c2 : ((sc (-p0.val) (by omega)) >
      (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (0 - p1.val)
        (by constructor <;> · rw [nb]; norm_num; omega))) := by
    rw [gt_iff_lt, IScalar.lt_equiv]
    simp only [sc_val, val_ofIntCore]
    omega
  rw [if_pos c2]
  simp only [bind_ok]
  have e3 : (sc (-p0.val) (by omega)) + p1
      = ok (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
          (by constructor <;> · rw [nb]; norm_num; omega)) := by
    have := add_eq_ok (sc (-p0.val) (by omega)) p1 (by constructor <;> omega)
    simpa only [vh] using this
  rw [e3]
  simp only [bind_ok]
  have c4 : (sc 0 (by omega)) > (sc (-1000000000 + p0.val) (by omega)) := by
    rw [gt_iff_lt, IScalar.lt_equiv]
    simp only [v0, vs]
    omega
  rw [if_pos c4]
  simp only [bind_ok]
  have e6 : (1#usize : Std.Usize) + 1#usize = ok (2#usize) := by
    show Aeneas.Std.UScalar.add (1#usize) (1#usize) = _
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
      Aeneas.Std.Result.ofOption
    have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize
        (((1#usize : Std.Usize) : ℕ) + ((1#usize : Std.Usize) : ℕ)) = true := by
      have hval : (((1#usize : Std.Usize) : ℕ) + ((1#usize : Std.Usize) : ℕ)) = 2 := rfl
      rw [Aeneas.Std.UScalar.check_bounds, hval]
      have hnb : Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl
      have hle := System.Platform.le_numBits
      rw [hnb]
      simp only [decide_eq_true_eq]
      calc (2:ℕ) = 2^1 := rfl
        _ < 2 ^ System.Platform.numBits := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [dif_pos hb]
    rfl
  rw [e6]
  simp only [bind_ok]
  have eq2 : sc (-p0.val + p1.val) (by omega)
      = @Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
          (by constructor <;> · rw [nb]; norm_num; omega) := rfl
  rw [eq2]

/-- Termination iteration: at index `i = n`, body returns done. -/
theorem body_term (prices : Slice Std.I64) (n : Std.Usize)
    (hold sold rest : Std.I64) (i : Std.Usize) (hi : ¬ (i < n)) :
    max_profit_loop.body prices n hold sold rest i
      = ok (ControlFlow.done (sold, rest)) := by
  unfold max_profit_loop.body
  rw [if_neg hi]

/-- Iteration rewriter: one body step producing `cont x'`. -/
theorem iter_once (prices : Slice Std.I64) (n : Std.Usize)
    (hold sold rest : Std.I64) (i : Std.Usize)
    (x' : Std.I64 × Std.I64 × Std.I64 × Std.Usize)
    (hx : max_profit_loop.body prices n hold sold rest i
        = ok (ControlFlow.cont x')) :
    max_profit_loop prices n hold sold rest i
      = max_profit_loop prices n x'.1 x'.2.1 x'.2.2.1 x'.2.2.2 := by
  unfold max_profit_loop
  rw [Aeneas.Std.loop.eq_def]
  dsimp only
  rw [hx]
  simp only [bind_ok]

/-- Termination of the loop via `iter_term`. -/
theorem iter_term (prices : Slice Std.I64) (n : Std.Usize)
    (hold sold rest : Std.I64) (i : Std.Usize)
    (y : Std.I64 × Std.I64)
    (hy : max_profit_loop.body prices n hold sold rest i
        = ok (ControlFlow.done y)) :
    max_profit_loop prices n hold sold rest i = ok y := by
  unfold max_profit_loop
  rw [Aeneas.Std.loop.eq_def]
  dsimp only
  rw [hy]
  simp only [bind_ok]

theorem range_pp (p0 p1 : Std.I64) (hp0 : 0 ≤ p0.val) (hp1 : p0.val ≤ 1000)
    (hq0 : 0 ≤ p1.val) (hq1 : p1.val ≤ 1000) :
    -2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) ≤ -p0.val + p1.val ∧
      -p0.val + p1.val < 2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) := by
  have nb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  rw [nb]; norm_num; constructor <;> omega

/-- Full computation of `max_profit_loop` for `n = 2`, two prices `p0, p1`. -/
theorem loop_full (prices : Slice Std.I64) (n : Std.Usize) (hn : n.val = 2)
    (p0 p1 : Std.I64)
    (hp0 : 0 ≤ p0.val) (hp1 : p0.val ≤ 1000)
    (hq0 : 0 ≤ p1.val) (hq1 : p1.val ≤ 1000)
    (h0 : Slice.index_usize prices (0#usize) = ok p0)
    (h1 : Slice.index_usize prices (1#usize) = ok p1) :
    max_profit_loop prices n (sc (-1000000000) (by omega))
        (sc (-1000000000) (by omega)) (sc 0 (by omega)) (0#usize)
      = ok ((@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
            (range_pp p0 p1 hp0 hp1 hq0 hq1)),
          sc 0 (by omega)) := by
  have nb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  rw [iter_once prices n _ _ _ _ _ (body_iter1 prices n hn p0 h0 hp0 hp1)]
  rcases le_or_gt p1.val p0.val with hle | hlt
  · rw [iter_once prices n _ _ _ _ _
        (body_iter2_false prices n hn p0 p1 hp0 hp1 hq0 hq1 hle h1)]
    rw [iter_term prices n _ _ _ _ _
        (body_term prices n _ _ _ _ (by
          show ¬ ((2#usize : Std.Usize) < n)
          have : ¬ (((2#usize : Std.Usize) : ℕ) < (n : ℕ)) := by rw [hn]; decide
          exact (Bvify.Usize.lt_bv _ _).not.mpr this))]
    rfl
  · rw [iter_once prices n _ _ _ _ _
        (body_iter2_true prices n hn p0 p1 hp0 hp1 hq0 hq1 hlt h1)]
    rw [iter_term prices n _ _ _ _ _
        (body_term prices n _ _ _ _ (by
          show ¬ ((2#usize : Std.Usize) < n)
          have : ¬ (((2#usize : Std.Usize) : ℕ) < (n : ℕ)) := by rw [hn]; decide
          exact (Bvify.Usize.lt_bv _ _).not.mpr this))]
    rfl

end LoopComputation

end Aegis.MaxProfit.SpecHelpers

end -- Aegis.MaxProfit.Code.Helpers

/-!
# Specifications of `Aegis.MaxProfit.max_profit`

LeetCode problem `best-time-to-buy-and-sell-stock-with-cooldown`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.MaxProfit

open Aegis.MaxProfit

def valAt (l : List I64) (i : ℕ) : ℤ := if h : i < l.length then (l.get ⟨i, h⟩).val else 0

theorem valAt_of_lt (l : List I64) (i : ℕ) (h : i < l.length) :
    valAt l i = (l.get ⟨i, h⟩).val := by
  simp [valAt, h]

theorem valAt_of_ge (l : List I64) (i : ℕ) (h : ¬ i < l.length) : valAt l i = 0 := by
  simp [valAt, h]

def CooldownOk : List (ℕ × ℕ) → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => p.2 + 2 ≤ q.1 ∧ CooldownOk (q :: rest)

def IsSchedule (n : ℕ) (ts : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ ts, p.1 < p.2 ∧ p.2 < n) ∧ CooldownOk ts

@[simp]
theorem isSchedule_nil (n : ℕ) : IsSchedule n [] := ⟨by simp, trivial⟩

def scheduleProfit (l : List I64) (ts : List (ℕ × ℕ)) : ℤ :=
  (ts.map (fun p => valAt l p.2 - valAt l p.1)).sum

@[simp]
theorem scheduleProfit_nil (l : List I64) : scheduleProfit l [] = 0 := rfl

def IsMaxScheduleProfit (l : List I64) (r : ℤ) : Prop :=
  (∀ ts, IsSchedule l.length ts → scheduleProfit l ts ≤ r) ∧
    ∃ ts, IsSchedule l.length ts ∧ scheduleProfit l ts = r

def sumPositiveDiffs (l : List I64) : ℤ :=
  ((List.range (l.length - 1)).map (fun i => max 0 (valAt l (i + 1) - valAt l i))).sum

/-- Let n = len(prices). A trading schedule is a finite sequence of transactions (b_1, s_1), ..., (b_k, s_k) for some k >= 0 such that for every j with 1 <= j <= k we have 0 <= b_j < s_j < n, and for every j with 1 <= j < k we have s_j + 2 <= b_{j+1}. The profit of such a schedule is the sum over j = 1..k of (prices[s_j] - prices[b_j]); the empty schedule (k = 0) has profit 0. The function returns a result r, and r is equal to the maximum profit over all trading schedules on prices. (The maximum exists because there are finitely many schedules, and it is at least 0 because the empty schedule is allowed.)
  Preconditions: 1 <= len(prices) <= 5000, and 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices). -/
theorem spec_1 (prices : Slice I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000) :
    ∃ r, max_profit prices = ok r ∧ IsMaxScheduleProfit prices.val r.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (prices : Slice I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000), ∃ r, max_profit prices = ok r ∧ IsMaxScheduleProfit prices.val r.val) := by
  sorry

/-- For every prices satisfying the preconditions, the function returns a result r; it does not panic, overflow, or access an index out of bounds.
  Preconditions: 1 <= len(prices) <= 5000, and 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices). -/
theorem spec_2 (prices : Slice I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000) :
    ∃ r, max_profit prices = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (prices : Slice I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000), ∃ r, max_profit prices = ok r) := by
  sorry

/-- Whenever the function returns a result r, r >= 0.
  Preconditions: 1 <= len(prices) <= 5000, and 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices). -/
theorem spec_3 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r) :
    0 ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r), 0 ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, r <= sum_{i=0}^{len(prices)-2} max(0, prices[i+1] - prices[i]).
  Preconditions: 1 <= len(prices) <= 5000, and 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices). -/
theorem spec_4 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r) :
    r.val ≤ sumPositiveDiffs prices.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r), r.val ≤ sumPositiveDiffs prices.val) := by
  sorry

/-- Whenever the function returns a result r, there exists a finite sequence of transactions (b_1, s_1), ..., (b_k, s_k) with k >= 0 such that for every j with 1 <= j <= k, 0 <= b_j < s_j < len(prices), for every j with 1 <= j < k, s_j + 2 <= b_{j+1}, and sum_{j=1}^{k} (prices[s_j] - prices[b_j]) = r.
  Preconditions: 1 <= len(prices) <= 5000, and 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices). -/
theorem spec_5 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r) :
    ∃ ts, IsSchedule prices.val.length ts ∧ scheduleProfit prices.val ts = r.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r), ∃ ts, IsSchedule prices.val.length ts ∧ scheduleProfit prices.val ts = r.val) := by
  sorry

/-- Whenever the function returns a result r, r = prices[len(prices)-1] - prices[0].
  Preconditions: 1 <= len(prices) <= 5000, 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices), and prices[i] < prices[i+1] for every integer i with 0 <= i < len(prices)-1. -/
theorem spec_6 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hincr : ∀ i, i + 1 < prices.val.length →
      valAt prices.val i < valAt prices.val (i + 1))
    (hres : max_profit prices = ok r) :
    r.val = valAt prices.val (prices.val.length - 1) - valAt prices.val 0 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hincr : ∀ i, i + 1 < prices.val.length →
      valAt prices.val i < valAt prices.val (i + 1))
    (hres : max_profit prices = ok r), r.val = valAt prices.val (prices.val.length - 1) - valAt prices.val 0) := by
  sorry

/-- Whenever the function returns a result r, r = max(0, prices[1] - prices[0]).
  Preconditions: 1 <= len(prices) <= 5000, 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices), and len(prices) = 2. -/
theorem spec_7 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hlen : prices.val.length = 2)
    (hres : max_profit prices = ok r) :
    r.val = max 0 (valAt prices.val 1 - valAt prices.val 0) := by
  classical
  set n := Slice.len prices with hndef
  have hnval : n.val = 2 := by rw [hndef]; exact hlen
  have hlen0 : (0 : ℕ) < prices.val.length := by omega
  have hlen1 : (1 : ℕ) < prices.val.length := by omega
  set p0 : Std.I64 := prices.val.get ⟨0, hlen0⟩ with hp0def
  set p1 : Std.I64 := prices.val.get ⟨1, hlen1⟩ with hp1def
  have hp0val : p0.val = valAt prices.val 0 := by
    rw [hp0def, valAt_of_lt _ _ hlen0]
  have hp1val : p1.val = valAt prices.val 1 := by
    rw [hp1def, valAt_of_lt _ _ hlen1]
  -- bounds on the two prices
  have hb0 : 0 ≤ p0.val ∧ p0.val ≤ 1000 := by rw [hp0val]; exact hbound 0 (by omega)
  have hb1 : 0 ≤ p1.val ∧ p1.val ≤ 1000 := by rw [hp1val]; exact hbound 1 (by omega)
  -- index_usize at 0 and 1
  have h0 : Slice.index_usize prices (0#usize) = ok p0 := by
    have := SpecHelpers.index_usize_ok prices (0#usize) hlen0
    simpa [hp0def] using this
  have h1 : Slice.index_usize prices (1#usize) = ok p1 := by
    have := SpecHelpers.index_usize_ok prices (1#usize) hlen1
    simpa [hp1def] using this
  -- run the full loop computation
  have hloop := SpecHelpers.loop_full prices n hnval p0 p1 hb0.1 hb0.2 hb1.1 hb1.2 h0 h1
  -- unfold max_profit
  have hne : n ≠ (0#usize) := by
    intro h; rw [h] at hnval; simp at hnval
  have hmaxprofit : max_profit prices = ok
      (if (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
            (SpecHelpers.range_pp p0 p1 hb0.1 hb0.2 hb1.1 hb1.2)) >
            (SpecHelpers.sc 0 (by omega))
        then (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
            (SpecHelpers.range_pp p0 p1 hb0.1 hb0.2 hb1.1 hb1.2))
        else (SpecHelpers.sc 0 (by omega))) := by
    unfold max_profit
    rw [← hndef]
    rw [if_neg hne]
    have hloop2 : max_profit_loop prices n ((-1000000000)#i64) ((-1000000000)#i64) (0#i64) (0#usize)
        = ok (IScalar.ofIntCore (-p0.val + p1.val) (SpecHelpers.range_pp p0 p1 hb0.1 hb0.2 hb1.1 hb1.2), SpecHelpers.sc 0 (by omega)) := by
      exact hloop
    rw [hloop2]
    simp only [bind_ok]
    by_cases hc : (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
        (SpecHelpers.range_pp p0 p1 hb0.1 hb0.2 hb1.1 hb1.2)) >
        (SpecHelpers.sc 0 (by omega))
    · show (if (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
            (SpecHelpers.range_pp p0 p1 hb0.1 hb0.2 hb1.1 hb1.2)) >
            (SpecHelpers.sc 0 (by omega))
            then ok (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
                (SpecHelpers.range_pp p0 p1 hb0.1 hb0.2 hb1.1 hb1.2))
            else ok (SpecHelpers.sc 0 (by omega))) = _
      rw [if_pos hc, if_pos hc]
    · show (if (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
            (SpecHelpers.range_pp p0 p1 hb0.1 hb0.2 hb1.1 hb1.2)) >
            (SpecHelpers.sc 0 (by omega))
            then ok (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
                (SpecHelpers.range_pp p0 p1 hb0.1 hb0.2 hb1.1 hb1.2))
            else ok (SpecHelpers.sc 0 (by omega))) = _
      rw [if_neg hc, if_neg hc]
  rw [hmaxprofit] at hres
  -- extract r from the Result equality
  have hr : r = (if (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
            (SpecHelpers.range_pp p0 p1 hb0.1 hb0.2 hb1.1 hb1.2)) >
            (SpecHelpers.sc 0 (by omega))
        then (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
            (SpecHelpers.range_pp p0 p1 hb0.1 hb0.2 hb1.1 hb1.2))
        else (SpecHelpers.sc 0 (by omega))) := by
    exact (Result.ok.injEq.mp hres).symm
  -- compute the max on both sides
  have hv : (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
      (SpecHelpers.range_pp p0 p1 hb0.1 hb0.2 hb1.1 hb1.2)).val = -p0.val + p1.val :=
    SpecHelpers.val_ofIntCore _ _
  have hsc0 : (SpecHelpers.sc 0 (by omega)).val = 0 := SpecHelpers.sc_val _ _
  have hval : r.val = max 0 (p1.val - p0.val) := by
    rw [hr]
    by_cases hc : (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (-p0.val + p1.val)
        (SpecHelpers.range_pp p0 p1 hb0.1 hb0.2 hb1.1 hb1.2)) >
        (SpecHelpers.sc 0 (by omega))
    · rw [if_pos hc, hv]
      have hcval : (0:ℤ) < -p0.val + p1.val := by
        have := hc; rw [gt_iff_lt, IScalar.lt_equiv, hv, hsc0] at this
        exact this
      rw [max_eq_right (by omega)]; ring
    · rw [if_neg hc, hsc0]
      have hcval : -p0.val + p1.val ≤ 0 := by
        have := hc
        rw [gt_iff_lt, IScalar.lt_equiv, hv, hsc0] at this
        omega
      rw [max_eq_left (by omega)]
  -- connect with valAt
  rw [hval, ← hp0val, ← hp1val]

theorem spec_7_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hlen : prices.val.length = 2)
    (hres : max_profit prices = ok r), r.val = max 0 (valAt prices.val 1 - valAt prices.val 0)) := by
  sorry

/-- Whenever the function returns r on input prices and r2 on input prices2, r = r2.
  Preconditions: prices and prices2 are slices of the same length n with 1 <= n <= 5000; 0 <= prices[i] <= 1000 and 0 <= prices2[i] <= 1000 for every integer i with 0 <= i < n; and there exists an integer c such that prices2[i] = prices[i] + c for every integer i with 0 <= i < n. -/
theorem spec_8 (prices prices2 : Slice I64) (n : ℕ) (r r2 : I64)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 5000)
    (hlen : prices.val.length = n) (hlen2 : prices2.val.length = n)
    (hbound : ∀ i, i < n → 0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hbound2 : ∀ i, i < n → 0 ≤ valAt prices2.val i ∧ valAt prices2.val i ≤ 1000)
    (hshift : ∃ c : ℤ, ∀ i, i < n → valAt prices2.val i = valAt prices.val i + c)
    (hres : max_profit prices = ok r) (hres2 : max_profit prices2 = ok r2) :
    r.val = r2.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (prices prices2 : Slice I64) (n : ℕ) (r r2 : I64)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 5000)
    (hlen : prices.val.length = n) (hlen2 : prices2.val.length = n)
    (hbound : ∀ i, i < n → 0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hbound2 : ∀ i, i < n → 0 ≤ valAt prices2.val i ∧ valAt prices2.val i ≤ 1000)
    (hshift : ∃ c : ℤ, ∀ i, i < n → valAt prices2.val i = valAt prices.val i + c)
    (hres : max_profit prices = ok r) (hres2 : max_profit prices2 = ok r2), r.val = r2.val) := by
  sorry

/-- Whenever the function returns r on input prices and r2 on input prices2, r <= r2.
  Preconditions: prices and prices2 are slices of the same length n with 1 <= n <= 5000; 0 <= prices[i] <= 1000 and 0 <= prices2[i] <= 1000 for every integer i with 0 <= i < n; prices[i] <= prices2[i] for every integer i with 0 <= i < n; and the differences d_i = prices2[i] - prices[i] are nondecreasing, i.e. d_i <= d_{i+1} for every integer i with 0 <= i < n-1. -/
theorem spec_9 (prices prices2 : Slice I64) (n : ℕ) (r r2 : I64)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 5000)
    (hlen : prices.val.length = n) (hlen2 : prices2.val.length = n)
    (hbound : ∀ i, i < n → 0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hbound2 : ∀ i, i < n → 0 ≤ valAt prices2.val i ∧ valAt prices2.val i ≤ 1000)
    (hle : ∀ i, i < n → valAt prices.val i ≤ valAt prices2.val i)
    (hdiff : ∀ i, i + 1 < n →
      valAt prices2.val i - valAt prices.val i ≤
        valAt prices2.val (i + 1) - valAt prices.val (i + 1))
    (hres : max_profit prices = ok r) (hres2 : max_profit prices2 = ok r2) :
    r.val ≤ r2.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (prices prices2 : Slice I64) (n : ℕ) (r r2 : I64)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 5000)
    (hlen : prices.val.length = n) (hlen2 : prices2.val.length = n)
    (hbound : ∀ i, i < n → 0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hbound2 : ∀ i, i < n → 0 ≤ valAt prices2.val i ∧ valAt prices2.val i ≤ 1000)
    (hle : ∀ i, i < n → valAt prices.val i ≤ valAt prices2.val i)
    (hdiff : ∀ i, i + 1 < n →
      valAt prices2.val i - valAt prices.val i ≤
        valAt prices2.val (i + 1) - valAt prices.val (i + 1))
    (hres : max_profit prices = ok r) (hres2 : max_profit prices2 = ok r2), r.val ≤ r2.val) := by
  sorry

/-- Let prefix be the slice of prices consisting of its first k entries (indices 0 through k-1). Whenever the function returns r on input prices and rk on input prefix, rk <= r.
  Preconditions: 1 <= len(prices) <= 5000, 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices), and 1 <= k <= len(prices). -/
theorem spec_10 (prices pre : Slice I64) (k : ℕ) (r rk : I64)
    (hlen1 : 1 ≤ prices.val.length) (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hk1 : 1 ≤ k) (hk2 : k ≤ prices.val.length)
    (hprefix : pre.val = prices.val.take k)
    (hres : max_profit prices = ok r) (hresk : max_profit pre = ok rk) :
    rk.val ≤ r.val := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (prices pre : Slice I64) (k : ℕ) (r rk : I64)
    (hlen1 : 1 ≤ prices.val.length) (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hk1 : 1 ≤ k) (hk2 : k ≤ prices.val.length)
    (hprefix : pre.val = prices.val.take k)
    (hres : max_profit prices = ok r) (hresk : max_profit pre = ok rk), rk.val ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, for every pair of integers b and s with 0 <= b < s < len(prices) we have r >= prices[s] - prices[b].
  Preconditions: 1 <= len(prices) <= 5000, and 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices). -/
theorem spec_11 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r)
    (b s : ℕ) (hbs : b < s) (hs : s < prices.val.length) :
    r.val ≥ valAt prices.val s - valAt prices.val b := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r)
    (b s : ℕ) (hbs : b < s) (hs : s < prices.val.length), r.val ≥ valAt prices.val s - valAt prices.val b) := by
  sorry

/-- Whenever the function returns a result r, r > 0 if and only if there exists an integer i with 0 <= i < len(prices)-1 and prices[i+1] > prices[i].
  Preconditions: 1 <= len(prices) <= 5000, and 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices). -/
theorem spec_12 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r) :
    (r.val > 0 ↔ ∃ i, i + 1 < prices.val.length ∧
      valAt prices.val i < valAt prices.val (i + 1)) := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r), (r.val > 0 ↔ ∃ i, i + 1 < prices.val.length ∧
      valAt prices.val i < valAt prices.val (i + 1))) := by
  sorry

/-- Whenever the function returns a result r, r = 0.
  Preconditions: 1 <= len(prices) <= 5000, 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices), and prices[i] >= prices[i+1] for every integer i with 0 <= i < len(prices)-1. -/
theorem spec_13 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hdecr : ∀ i, i + 1 < prices.val.length →
      valAt prices.val (i + 1) ≤ valAt prices.val i)
    (hres : max_profit prices = ok r) :
    r.val = 0 := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hdecr : ∀ i, i + 1 < prices.val.length →
      valAt prices.val (i + 1) ≤ valAt prices.val i)
    (hres : max_profit prices = ok r), r.val = 0) := by
  sorry

/-- Whenever the function returns a result r, r = max(0, prices[1] - prices[0], prices[2] - prices[1], prices[2] - prices[0]).
  Preconditions: 1 <= len(prices) <= 5000, 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices), and len(prices) = 3. -/
theorem spec_14 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hlen : prices.val.length = 3)
    (hres : max_profit prices = ok r) :
    r.val = max (max (max 0 (valAt prices.val 1 - valAt prices.val 0))
      (valAt prices.val 2 - valAt prices.val 1))
      (valAt prices.val 2 - valAt prices.val 0) := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hlen : prices.val.length = 3)
    (hres : max_profit prices = ok r), r.val = max (max (max 0 (valAt prices.val 1 - valAt prices.val 0))
      (valAt prices.val 2 - valAt prices.val 1))
      (valAt prices.val 2 - valAt prices.val 0)) := by
  sorry

end AegisSpec.MaxProfit
