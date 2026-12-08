import Aegis.MinOperations.Code.Funs

/-
Proof of `spec_5` (apply-operations-to-make-sum-of-array-greater-than-or-equal-to-k).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MinOperations.Helpers

/-!
Helper lemmas for reasoning about `Aegis.MinOperations.min_operations`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.MinOperations

theorem tryMk_eq_ok (ty : IScalarTy) (x : ℤ) (h : IScalar.check_bounds ty x = true) :
    IScalar.tryMk ty x = ok (IScalar.ofIntCore x (by
      simp only [IScalar.check_bounds] at h
      simpa using h)) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  simp only [h, ofOption]
  rfl

theorem check_bounds_I64 {v : ℤ} (h1 : -2^63 ≤ v) (h2 : v < 2^63) :
    IScalar.check_bounds Std.IScalarTy.I64 v = true := by
  simp only [IScalar.check_bounds]
  have : (Std.IScalarTy.I64).numBits = 64 := rfl
  rw [this, decide_eq_true_eq]; exact ⟨h1, h2⟩

theorem tryMk_I64_eq_ofInt (x : ℤ) (h1 : -2^63 ≤ x) (h2 : x < 2^63) :
    IScalar.tryMk Std.IScalarTy.I64 x = ok (I64.ofInt x
      (show IScalar.cMin Std.IScalarTy.I64 ≤ x ∧ x ≤ IScalar.cMax Std.IScalarTy.I64 by
        refine ⟨?_, ?_⟩
        · rw [show IScalar.cMin Std.IScalarTy.I64 = -2^63 from rfl]; omega
        · rw [show IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 from rfl]; omega)) := by
  have hb : IScalar.check_bounds Std.IScalarTy.I64 x = true := by
    simp only [IScalar.check_bounds]
    rw [show (Std.IScalarTy.I64).numBits = 64 from rfl, decide_eq_true_eq]
    exact ⟨h1, h2⟩
  rw [tryMk_eq_ok _ _ hb]

/-- The division operation on `I64` in the Result monad. -/
theorem div_eq_ok (a b : Std.I64) (hb : b.val ≠ 0)
    (hn : ¬(a.val = IScalar.min Std.IScalarTy.I64 && b.val = -1)) :
    a / b = ok (IScalar.mk (ty := Std.IScalarTy.I64) (a.bv.sdiv b.bv)) := by
  show IScalar.div a b = _
  rw [IScalar.div]
  rw [if_pos (by simpa using hb), if_pos (by simpa using hn)]

/-- Value of the division result equals integer division of the values,
    provided the operands are nonnegative. -/
theorem div_val_eq (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 < b.val)
    (hlt : a.val / b.val < 2^63) :
    (IScalar.mk (ty := Std.IScalarTy.I64) (a.bv.sdiv b.bv)).val = a.val / b.val := by
  show (a.bv.sdiv b.bv).toInt = a.val / b.val
  have hav : a.bv.toInt = a.val := rfl
  have hbv : b.bv.toInt = b.val := rfl
  rw [BitVec.toInt_sdiv, hav, hbv]
  have htd : a.val.tdiv b.val = a.val / b.val := by
    rw [Int.tdiv_eq_ediv_of_nonneg ha]
  rw [htd]
  have hlt64 : a.val / b.val < ((2^64 : ℕ) : ℤ) := by
    have h2 : (2:ℤ)^63 ≤ 2^64 := by
      apply pow_le_pow_right₀ (by norm_num) (by norm_num)
    push_cast
    omega
  have hnn : 0 ≤ a.val / b.val := Int.ediv_nonneg ha (le_of_lt hb)
  rw [Int.bmod_eq_emod, Int.emod_eq_of_lt hnn hlt64]
  rw [if_neg (by
    push_cast
    omega)]
  simp

theorem add_eq_ok (a b : Std.I64) (h1 : -2^63 ≤ a.val + b.val) (h2 : a.val + b.val < 2^63) :
    IScalar.add a b = ok (I64.ofInt (a.val + b.val)
      (show IScalar.cMin Std.IScalarTy.I64 ≤ a.val + b.val ∧
            a.val + b.val ≤ IScalar.cMax Std.IScalarTy.I64 by
        refine ⟨?_, ?_⟩
        · rw [show IScalar.cMin Std.IScalarTy.I64 = -2^63 from rfl]; omega
        · rw [show IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 from rfl]; omega)) := by
  show IScalar.tryMk Std.IScalarTy.I64 (a.val + b.val) = _
  exact tryMk_I64_eq_ofInt _ h1 h2

theorem sub_eq_ok (a b : Std.I64) (h1 : -2^63 ≤ a.val - b.val) (h2 : a.val - b.val < 2^63) :
    IScalar.sub a b = ok (I64.ofInt (a.val - b.val)
      (show IScalar.cMin Std.IScalarTy.I64 ≤ a.val - b.val ∧
            a.val - b.val ≤ IScalar.cMax Std.IScalarTy.I64 by
        refine ⟨?_, ?_⟩
        · rw [show IScalar.cMin Std.IScalarTy.I64 = -2^63 from rfl]; omega
        · rw [show IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 from rfl]; omega)) := by
  show IScalar.tryMk Std.IScalarTy.I64 (a.val - b.val) = _
  exact tryMk_I64_eq_ofInt _ h1 h2

/-- Integer operation count associated with starting the loop at `x` for target `k`. -/
def opsVal (k x : ℤ) : ℤ := (x - 1) + ((k + x - 1) / x - 1)

theorem body_eq (k best x : Std.I64) (hx1 : 1 ≤ x.val) (hxk : x.val ≤ k.val)
    (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) :
    ∃ v w : Std.I64, min_operations_loop.body k best x = ok (cont (v, w)) ∧
      v.val = min (opsVal k.val x.val) best.val ∧ w.val = x.val + 1 := by
  rw [min_operations_loop.body.eq_1]
  have hxk' : x ≤ k := (IScalar.le_equiv x k).mpr hxk
  rw [if_pos hxk']
  -- bounds
  have hx0 : (0:ℤ) < x.val := hx1
  have hk0 : (0:ℤ) < k.val := lt_of_lt_of_le hx0 hxk
  -- k + x
  have e1 : k + x = ok (I64.ofInt (k.val + x.val)
      (show IScalar.cMin Std.IScalarTy.I64 ≤ k.val + x.val ∧
            k.val + x.val ≤ IScalar.cMax Std.IScalarTy.I64 by
        refine ⟨?_, ?_⟩
        · rw [show IScalar.cMin Std.IScalarTy.I64 = -2^63 from rfl]; omega
        · rw [show IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 from rfl]; omega)) :=
    add_eq_ok k x (by omega) (by omega)
  have h1val : (1#i64).val = 1 := rfl
  -- name the intermediate values
  set vkx : Std.I64 := I64.ofInt (k.val + x.val)
    (show IScalar.cMin Std.IScalarTy.I64 ≤ k.val + x.val ∧
        k.val + x.val ≤ IScalar.cMax Std.IScalarTy.I64 by
      refine ⟨?_, ?_⟩
      · rw [show IScalar.cMin Std.IScalarTy.I64 = -2^63 from rfl]; omega
      · rw [show IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 from rfl]; omega) with hvkx
  set vi1 : Std.I64 := I64.ofInt (k.val + x.val - 1)
    (show IScalar.cMin Std.IScalarTy.I64 ≤ k.val + x.val - 1 ∧
        k.val + x.val - 1 ≤ IScalar.cMax Std.IScalarTy.I64 by
      refine ⟨?_, ?_⟩
      · rw [show IScalar.cMin Std.IScalarTy.I64 = -2^63 from rfl]; omega
      · rw [show IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 from rfl]; omega) with hvi1
  set vi2 : Std.I64 := I64.ofInt (x.val - 1)
    (show IScalar.cMin Std.IScalarTy.I64 ≤ x.val - 1 ∧
        x.val - 1 ≤ IScalar.cMax Std.IScalarTy.I64 by
      refine ⟨?_, ?_⟩
      · rw [show IScalar.cMin Std.IScalarTy.I64 = -2^63 from rfl]; omega
      · rw [show IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 from rfl]; omega) with hvi2
  have hdiv_nn : 0 ≤ (k.val + x.val - 1) / x.val :=
    Int.ediv_nonneg (by omega) (le_of_lt hx0)
  have hdiv_le : (k.val + x.val - 1) / x.val ≤ k.val + x.val - 1 :=
    Int.ediv_le_self _ (by omega)
  set vcopies : Std.I64 := I64.ofInt ((k.val + x.val - 1) / x.val)
    (show IScalar.cMin Std.IScalarTy.I64 ≤ (k.val + x.val - 1) / x.val ∧
        (k.val + x.val - 1) / x.val ≤ IScalar.cMax Std.IScalarTy.I64 by
      refine ⟨?_, ?_⟩
      · rw [show IScalar.cMin Std.IScalarTy.I64 = -2^63 from rfl]; omega
      · rw [show IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 from rfl]; omega) with hvcopies
  set vi3 : Std.I64 := I64.ofInt ((k.val + x.val - 1) / x.val - 1)
    (show IScalar.cMin Std.IScalarTy.I64 ≤ (k.val + x.val - 1) / x.val - 1 ∧
        (k.val + x.val - 1) / x.val - 1 ≤ IScalar.cMax Std.IScalarTy.I64 by
      refine ⟨?_, ?_⟩
      · rw [show IScalar.cMin Std.IScalarTy.I64 = -2^63 from rfl]; omega
      · rw [show IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 from rfl]; omega) with hvi3
  set vops : Std.I64 := I64.ofInt ((x.val - 1) + ((k.val + x.val - 1) / x.val - 1))
    (show IScalar.cMin Std.IScalarTy.I64 ≤ (x.val - 1) + ((k.val + x.val - 1) / x.val - 1) ∧
        (x.val - 1) + ((k.val + x.val - 1) / x.val - 1) ≤ IScalar.cMax Std.IScalarTy.I64 by
      refine ⟨?_, ?_⟩
      · rw [show IScalar.cMin Std.IScalarTy.I64 = -2^63 from rfl]; omega
      · rw [show IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 from rfl]; omega) with hvops
  -- value facts
  have hvkxv : vkx.val = k.val + x.val := by simp [hvkx]
  have hvi1v : vi1.val = k.val + x.val - 1 := by simp [hvi1]
  have hvi2v : vi2.val = x.val - 1 := by simp [hvi2]
  have hvcopiesv : vcopies.val = (k.val + x.val - 1) / x.val := by simp [hvcopies]
  have hvi3v : vi3.val = (k.val + x.val - 1) / x.val - 1 := by simp [hvi3]
  have hvopsv : vops.val = (x.val - 1) + ((k.val + x.val - 1) / x.val - 1) := by simp [hvops]
  -- operation reductions
  have r_add : k + x = ok vkx := e1
  have r_sub1 : vkx - 1#i64 = ok vi1 := by
    have h := sub_eq_ok vkx (1#i64) (by rw [h1val, hvkxv]; omega) (by rw [h1val, hvkxv]; omega)
    rw [show vkx - 1#i64 = IScalar.sub vkx (1#i64) from rfl, h]
    congr 1
    rw [hvi1]; congr 1; omega
  have r_div : vi1 / x = ok vcopies := by
    have hb : x.val ≠ 0 := by omega
    have hn : ¬(decide (vi1.val = IScalar.min Std.IScalarTy.I64) &&
        decide (x.val = -1) = true) := by
      have hxne : x.val ≠ -1 := by omega
      simp [hxne]
    have hlt : vi1.val / x.val < 2^63 := by
      rw [hvi1v]; omega
    rw [div_eq_ok vi1 x hb hn]
    apply congrArg ok
    apply IScalar.val_eq_imp
    rw [div_val_eq vi1 x (by rw [hvi1v]; omega) hx0 hlt, hvcopiesv, hvi1v]
  have r_sub2 : x - 1#i64 = ok vi2 := by
    have h := sub_eq_ok x (1#i64) (by rw [h1val]; omega) (by rw [h1val]; omega)
    rw [show x - 1#i64 = IScalar.sub x (1#i64) from rfl, h]
    congr 1
  have r_sub3 : vcopies - 1#i64 = ok vi3 := by
    have h := sub_eq_ok vcopies (1#i64) (by rw [h1val, hvcopiesv]; omega) (by rw [h1val, hvcopiesv]; omega)
    rw [show vcopies - 1#i64 = IScalar.sub vcopies (1#i64) from rfl, h]
    congr 1
    apply IScalar.val_eq_imp
    simp [h1val, hvcopiesv, hvi3v]
  -- operations reduction
  have r_addops : vi2 + vi3 = ok vops := by
    have h := add_eq_ok vi2 vi3 (by rw [hvi2v, hvi3v]; omega) (by rw [hvi2v, hvi3v]; omega)
    rw [show vi2 + vi3 = IScalar.add vi2 vi3 from rfl, h]
    apply congrArg ok
    apply IScalar.val_eq_imp
    simp [hvi2v, hvi3v, hvopsv]
  -- x + 1 reduction
  set vx1 : Std.I64 := I64.ofInt (x.val + 1)
    (show IScalar.cMin Std.IScalarTy.I64 ≤ x.val + 1 ∧
        x.val + 1 ≤ IScalar.cMax Std.IScalarTy.I64 by
      refine ⟨?_, ?_⟩
      · rw [show IScalar.cMin Std.IScalarTy.I64 = -2^63 from rfl]; omega
      · rw [show IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 from rfl]; omega) with hvx1
  have hvx1v : vx1.val = x.val + 1 := by simp [hvx1]
  have r_add1 : x + 1#i64 = ok vx1 := by
    have h := add_eq_ok x (1#i64) (by rw [h1val]; omega) (by rw [h1val]; omega)
    rw [show x + 1#i64 = IScalar.add x (1#i64) from rfl, h]
    apply congrArg ok
    apply IScalar.val_eq_imp
    simp [h1val, hvx1v]
  -- if-result reduction
  set vbest1 : Std.I64 := if vops < best then vops else best with hvbest1
  have hvbest1v : vbest1.val = min (opsVal k.val x.val) best.val := by
    rw [hvbest1]
    by_cases hc : vops < best
    · rw [if_pos hc, min_eq_left (by rw [opsVal, ← hvopsv]; exact hc.le), opsVal, hvopsv]
    · rw [if_neg hc]; rw [min_eq_right (by rw [opsVal, ← hvopsv]; exact not_lt.mp hc)]
  refine ⟨vbest1, vx1, ?_, hvbest1v, hvx1v⟩
  rw [r_add, bind_ok, r_sub1, bind_ok, r_div, bind_ok, r_sub2, bind_ok, r_sub3, bind_ok,
      r_addops, bind_ok, r_add1]
  simp only [bind_ok]
  by_cases hc : vops < best
  · rw [if_pos hc]
    simp only [bind_ok]
    congr 1
    congr 1
    rw [hvbest1, if_pos hc]
  · rw [if_neg hc]
    simp only [bind_ok]
    congr 1
    congr 1
    rw [hvbest1, if_neg hc]

/-- One iteration of `min_operations_loop` when `x > k`: it terminates with `done best`. -/
theorem min_loop_done (k best x : Std.I64) (hx : ¬ x.val ≤ k.val) :
    min_operations_loop k best x = ok best := by
  rw [min_operations_loop.eq_1, Aeneas.Std.loop.eq_1]
  have hb : min_operations_loop.body k best x = ok (done best) := by
    rw [min_operations_loop.body.eq_1]
    rw [if_neg (by simpa using hx)]
  dsimp only
  rw [hb]
  simp only [bind_ok]

/-- One iteration of `min_operations_loop` when `x ≤ k`: it advances to `(min ..., x+1)`. -/
theorem min_loop_cont (k best x : Std.I64) (hx1 : 1 ≤ x.val) (hxk : x.val ≤ k.val)
    (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) :
    ∃ best1 x1 : Std.I64, min_operations_loop k best x = min_operations_loop k best1 x1 ∧
      best1.val = min (opsVal k.val x.val) best.val ∧ x1.val = x.val + 1 := by
  obtain ⟨v, w, hbody, hv, hw⟩ := body_eq k best x hx1 hxk hk1 hk2
  refine ⟨v, w, ?_, hv, hw⟩
  rw [min_operations_loop.eq_1, Aeneas.Std.loop.eq_1]
  have hb : min_operations_loop.body k best x = ok (cont (v, w)) := hbody
  dsimp only
  rw [hb]
  simp only [bind_ok]
  rw [min_operations_loop.eq_1]

/-- The result of the loop is at most the initial `best`, and at most `opsVal k y`
    for every target `y` in `[x, k]`. -/
theorem min_loop_bound (k best x : Std.I64) (r : Std.I64)
    (hr : min_operations_loop k best x = ok r) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000)
    (hx1 : 1 ≤ x.val) :
    r.val ≤ best.val ∧
      ∀ y : Std.I64, x.val ≤ y.val → y.val ≤ k.val → r.val ≤ opsVal k.val y.val := by
  -- strong induction on n = (k.val - x.val).toNat
  generalize hn : (k.val - x.val).toNat = n
  induction n using Nat.strong_induction_on generalizing best x with
  | _ n ih =>
    by_cases hxk : x.val ≤ k.val
    · obtain ⟨best1, x1, heq, hbest1, hx1v⟩ :=
        min_loop_cont k best x hx1 hxk hk1 hk2
      -- x1.val = x.val + 1
      have hx1val : x1.val = x.val + 1 := hx1v
      have hx1pos : 1 ≤ x1.val := by rw [hx1val]; omega
      have hr' : min_operations_loop k best1 x1 = ok r := heq.symm.trans hr
      have hbest1le : best1.val ≤ best.val := by
        rw [hbest1]; exact min_le_right _ _
      have hbest1ops : best1.val ≤ opsVal k.val x.val := by
        rw [hbest1]; exact min_le_left _ _
      -- r.val ≤ best.val
      have hmain_le : r.val ≤ best.val := by
        by_cases hxlt : x.val < k.val
        · have hdec : (k.val - x1.val).toNat < n := by
            have heqn : (k.val - x1.val).toNat + 1 = (k.val - x.val).toNat := by
              rw [hx1val]; omega
            omega
          obtain ⟨hrec_le, _⟩ := ih _ hdec best1 x1 hr' hx1pos rfl
          exact le_trans hrec_le hbest1le
        · -- x.val = k.val: sub-loop terminates immediately, r = best1 ≤ best
          have hx1gt : ¬ x1.val ≤ k.val := by rw [hx1val]; omega
          have hdone := min_loop_done k best1 x1 hx1gt
          rw [hdone] at hr'
          have hrbeq : r = best1 := Result.ok_injective (by rw [← hr'])
          rw [hrbeq]; exact hbest1le
      refine ⟨hmain_le, ?_⟩
      -- bound against opsVal for y ∈ [x, k]
      intro y hyx hyk
      by_cases hxlt : x.val < k.val
      · have hdec : (k.val - x1.val).toNat < n := by
          have heqn : (k.val - x1.val).toNat + 1 = (k.val - x.val).toNat := by
            rw [hx1val]; omega
          omega
        obtain ⟨hrec_le, hrec_ops⟩ := ih _ hdec best1 x1 hr' hx1pos rfl
        rcases eq_or_lt_of_le hyx with hyeq | hylt
        · -- y = x: bound via best1
          calc r.val ≤ best1.val := hrec_le
            _ ≤ opsVal k.val x.val := hbest1ops
            _ = opsVal k.val y.val := by rw [hyeq]
        · -- y ≥ x+1 = x1: recurse
          have hyx1 : x1.val ≤ y.val := by rw [hx1val]; omega
          exact hrec_ops y hyx1 hyk
      · -- x.val = k.val: only y = x in range, x1 = k+1 > y
        have hxk_eq : x.val = k.val := le_antisymm hxk (by omega)
        have hx1gt : ¬ x1.val ≤ k.val := by rw [hx1val]; omega
        have hdone := min_loop_done k best1 x1 hx1gt
        rw [hdone] at hr'
        have hrbeq : r = best1 := Result.ok_injective (by rw [← hr'])
        -- y in [x,k] with x = k means y = k = x
        have hy_eq : y.val = x.val := by omega
        rw [hrbeq]
        calc best1.val ≤ opsVal k.val x.val := hbest1ops
          _ = opsVal k.val y.val := by rw [← hy_eq]
    · -- x > k: terminates immediately, result = best
      have hdone := min_loop_done k best x hxk
      rw [hdone] at hr
      have hrb : r = best := by
        have h := hr.symm
        exact (Result.ok_injective h)
      subst hrb
      refine ⟨le_refl _, ?_⟩
      intro y hyx hyk
      -- impossible: x.val ≤ y.val ≤ k.val < x.val
      omega

/-- `k - 1#i64` as a `Result` when `1 ≤ k.val` and `k.val ≤ 2^63 - 1`. -/
theorem sub_one_result (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 2^63 - 1) :
    k - 1#i64 = ok (I64.ofInt (k.val - 1)
      (show IScalar.cMin Std.IScalarTy.I64 ≤ k.val - 1 ∧
            k.val - 1 ≤ IScalar.cMax Std.IScalarTy.I64 by
        refine ⟨?_, ?_⟩
        · rw [show IScalar.cMin Std.IScalarTy.I64 = -2^63 from rfl]; omega
        · rw [show IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 from rfl]; omega)) := by
  have h := sub_eq_ok k (1#i64) (by simp only [show (1#i64).val = 1 from rfl]; omega)
      (by simp only [show (1#i64).val = 1 from rfl]; omega)
  rw [show k - 1#i64 = IScalar.sub k (1#i64) from rfl, h]
  norm_num

/-- Unfolding of `min_operations` to one application of the loop. -/
theorem min_operations_eq (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 2^63 - 1) :
    min_operations k = min_operations_loop k
      (I64.ofInt (k.val - 1)
        (show IScalar.cMin Std.IScalarTy.I64 ≤ k.val - 1 ∧
              k.val - 1 ≤ IScalar.cMax Std.IScalarTy.I64 by
          refine ⟨?_, ?_⟩
          · rw [show IScalar.cMin Std.IScalarTy.I64 = -2^63 from rfl]; omega
          · rw [show IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 from rfl]; omega))
      1#i64 := by
  rw [min_operations, sub_one_result k hk1 hk2]
  simp only [bind_ok]

/-- Pure arithmetic core for `spec_5`: if `r ≤ t + q - 2`, `0 < r`, `t ≥ 1`,
    `t*t ≤ K < (t+1)²`, and `t ≤ q ≤ t+2`, then `(r+1)*(r+1) < 4*K`. -/
theorem spec_5_arith (r K t q : ℤ) (hr0 : 0 < r) (ht_pos : 0 < t)
    (hKt2 : t * t ≤ K) (hKlt : K < (t + 1) * (t + 1))
    (hqt : t * q ≤ K + t - 1) (hqtu : K + t - 1 < t * q + t)
    (hr_le : r ≤ t + q - 2) :
    (r + 1) * (r + 1) < 4 * K := by
  -- derive bounds on q: t ≤ q ≤ t+2
  have hq_ge : t ≤ q := by nlinarith [hqtu, hKt2, ht_pos]
  have hq_le : q ≤ t + 2 := by nlinarith [hqt, hKlt, ht_pos]
  -- key polynomial bound: (t+q-1)^2 < 4*(t*q-t+1)
  have hpoly : (t + q - 1) ^ 2 < 4 * (t * q - t + 1) := by
    have hd0 : (0:ℤ) ≤ q - t := by omega
    have hd2 : (0:ℤ) ≤ 3 - (q - t) := by omega
    have hfac : (0:ℤ) ≤ (q - t) * (3 - (q - t)) := mul_nonneg hd0 hd2
    nlinarith [hfac]
  have hKge : t * q - t + 1 ≤ K := by linarith [hqt]
  have hkey : (t + q - 1) ^ 2 < 4 * K := by linarith [hpoly, hKge]
  -- r+1 ≤ t+q-1 and r+1 > 0
  have hub : r + 1 ≤ t + q - 1 := by omega
  have hpos : (0:ℤ) < r + 1 := by omega
  have hsqle : (r + 1) * (r + 1) ≤ (t + q - 1) * (t + q - 1) :=
    mul_le_mul hub hub hpos.le (by omega)
  have hfin : (t + q - 1) * (t + q - 1) < 4 * K := by nlinarith [hkey]
  exact lt_of_le_of_lt hsqle hfin

end Aegis.MinOperations

end -- Aegis.MinOperations.Helpers

/-!
# Specifications of `Aegis.MinOperations.min_operations`

LeetCode problem `apply-operations-to-make-sum-of-array-greater-than-or-equal-to-k`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.MinOperations

  def operations_values (k : ℤ) : Set ℤ :=
    { r | ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ k ≤ a * b ∧ a + b - 2 = r }

  def IsLeastSqrtCeil (k s : ℤ) : Prop :=
    0 < s ∧ k ≤ s * s ∧ ∀ t : ℤ, 0 < t → k ≤ t * t → s ≤ t

  def IsGreatestSqrtFloor (k s : ℤ) : Prop :=
    0 ≤ s ∧ s * s ≤ k ∧ ∀ t : ℤ, 0 ≤ t → t * t ≤ k → t ≤ s

  /-- The function returns a result r (it does not fail), and r = min { a + b - 2 | a and b are positive integers and a * b >= k }.
    Preconditions: 1 <= k <= 100000 (k is the value of the parameter k). -/
  theorem spec_1 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) :
      ∃ r : Std.I64,
        Aegis.MinOperations.min_operations k = ok r ∧
          IsLeast (operations_values k.val) r.val := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000), ∃ r : Std.I64,
          Aegis.MinOperations.min_operations k = ok r ∧
            IsLeast (operations_values k.val) r.val) := by
    sorry

  /-- For every k with 1 <= k <= 100000, the function returns a result r; it does not fail (no overflow, out-of-bounds, panic, or other run-time failure).
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_2 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) :
      ∃ r : Std.I64, Aegis.MinOperations.min_operations k = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000), ∃ r : Std.I64, Aegis.MinOperations.min_operations k = ok r) := by
    sorry

  /-- Whenever the function returns a result r on input k, 0 <= r.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_3 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      0 ≤ r.val := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), 0 ≤ r.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, (r + 2) * (r + 2) >= 4 * k.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_4 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      (r.val + 2) * (r.val + 2) ≥ 4 * k.val := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), (r.val + 2) * (r.val + 2) ≥ 4 * k.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, if r > 0 then (r + 1) * (r + 1) < 4 * k.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_5 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) (hr0 : r.val > 0) :
      (r.val + 1) * (r.val + 1) < 4 * k.val := by
    have hk2' : k.val ≤ 2^63 - 1 := by omega
    -- unfold min_operations to one application of the loop
    rw [Aegis.MinOperations.min_operations_eq k hk1 hk2'] at hr
    -- natural-number sqrt of k.val
    have hkval_nat : (k.val.toNat : ℤ) = k.val := by omega
    have hs_pos : 0 < Nat.sqrt k.val.toNat := Nat.sqrt_pos.mpr (by omega)
    have hsq_le_nat : Nat.sqrt k.val.toNat * Nat.sqrt k.val.toNat ≤ k.val.toNat := by
      have := Nat.sqrt_le' k.val.toNat; nlinarith [this]
    have hsq_lt_nat : k.val.toNat < (Nat.sqrt k.val.toNat + 1) * (Nat.sqrt k.val.toNat + 1) := by
      have := Nat.lt_succ_sqrt' k.val.toNat; nlinarith [this]
    -- bounds on the sqrt value
    have hsle : Nat.sqrt k.val.toNat ≤ k.val.toNat := Nat.sqrt_le_self _
    have hsmall : (Nat.sqrt k.val.toNat : ℤ) ≤ 2^63 - 1 := by
      have h1 : Nat.sqrt k.val.toNat ≤ k.val.toNat := hsle
      have h2 : k.val.toNat ≤ 100000 := by omega
      have h3 : Nat.sqrt k.val.toNat ≤ 100000 := le_trans h1 h2
      have : (Nat.sqrt k.val.toNat : ℤ) ≤ (100000 : ℤ) := by exact_mod_cast h3
      omega
    -- the witness t = s (as I64)
    set t : Std.I64 := (Std.I64.ofInt (Nat.sqrt k.val.toNat : ℤ)
        (show IScalar.cMin Std.IScalarTy.I64 ≤ (Nat.sqrt k.val.toNat : ℤ) ∧
              (Nat.sqrt k.val.toNat : ℤ) ≤ IScalar.cMax Std.IScalarTy.I64 by
          refine ⟨?_, ?_⟩
          · rw [show IScalar.cMin Std.IScalarTy.I64 = -2^63 from rfl]; omega
          · rw [show IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 from rfl]; exact hsmall)) with ht
    have ht_val : t.val = (Nat.sqrt k.val.toNat : ℤ) := by simp [ht]
    have ht1 : 1 ≤ t.val := by rw [ht_val]; exact_mod_cast hs_pos
    have htk : t.val ≤ k.val := by
      rw [ht_val]
      have hle : Nat.sqrt k.val.toNat ≤ k.val.toNat :=
        le_trans (Nat.le_mul_of_pos_left _ hs_pos) hsq_le_nat
      have h2 : (Nat.sqrt k.val.toNat : ℤ) ≤ (k.val.toNat : ℤ) := by exact_mod_cast hle
      rw [hkval_nat] at h2; exact h2
    -- apply the second part of the bound at y = t
    have hr_le : r.val ≤ Aegis.MinOperations.opsVal k.val t.val := by
      have hx1 : (1:ℤ) ≤ (1#i64).val := by
        rw [show (1#i64).val = 1 from rfl]
      have := Aegis.MinOperations.min_loop_bound k _ 1#i64 r hr hk1 hk2 hx1
      exact this.2 t ht1 htk
    -- arithmetic with t = sqrt k, abstracted into spec_5_arith
    have ht_pos : (0:ℤ) < t.val := ht1
    -- opsVal value: r ≤ (t-1) + (q-1) = t + q - 2 where q = (K+t-1)/t
    set q : ℤ := (k.val + t.val - 1) / t.val with hq
    have hr_le' : r.val ≤ t.val + q - 2 := by
      have hval : Aegis.MinOperations.opsVal k.val t.val = (t.val - 1) + ((k.val + t.val - 1) / t.val - 1) := rfl
      have hthis : r.val ≤ (t.val - 1) + ((k.val + t.val - 1) / t.val - 1) := by
        rw [← hval]; exact hr_le
      rw [hq]; linarith [hthis]
    -- K ≥ t², K < (t+1)²
    have hKt2 : t.val * t.val ≤ k.val := by
      rw [ht_val]
      have h2 : (Nat.sqrt k.val.toNat : ℤ) * (Nat.sqrt k.val.toNat : ℤ)
          = ((Nat.sqrt k.val.toNat * Nat.sqrt k.val.toNat : ℕ) : ℤ) := by push_cast; ring
      rw [h2]
      have h3 : ((Nat.sqrt k.val.toNat * Nat.sqrt k.val.toNat : ℕ) : ℤ) ≤ (k.val.toNat : ℤ) :=
        by exact_mod_cast hsq_le_nat
      rw [hkval_nat] at h3; exact h3
    have hKlt : k.val < (t.val + 1) * (t.val + 1) := by
      rw [ht_val]
      have h2 : ((Nat.sqrt k.val.toNat : ℤ) + 1) * ((Nat.sqrt k.val.toNat : ℤ) + 1)
          = (((Nat.sqrt k.val.toNat + 1) * (Nat.sqrt k.val.toNat + 1) : ℕ) : ℤ) := by
        push_cast; ring
      rw [h2]
      have h3 : (((Nat.sqrt k.val.toNat + 1) * (Nat.sqrt k.val.toNat + 1) : ℕ) : ℤ)
          > (k.val.toNat : ℤ) := by exact_mod_cast hsq_lt_nat
      rw [hkval_nat] at h3; exact h3
    -- division bounds
    have hdiv_nn : 0 ≤ q := by
      rw [hq]; show 0 ≤ (k.val + t.val - 1) / t.val; apply Int.ediv_nonneg <;> omega
    have hqt : t.val * q ≤ k.val + t.val - 1 := by
      rw [hq]; show t.val * ((k.val + t.val - 1) / t.val) ≤ k.val + t.val - 1
      exact Int.mul_ediv_self_le (by omega)
    have hqtu : k.val + t.val - 1 < t.val * q + t.val := by
      rw [hq]; show k.val + t.val - 1 < t.val * ((k.val + t.val - 1) / t.val) + t.val
      exact Int.lt_mul_ediv_self_add (by omega)
    exact Aegis.MinOperations.spec_5_arith r.val k.val t.val q hr0 ht_pos hKt2 hKlt hqt hqtu hr_le'

  theorem spec_5_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r) (hr0 : r.val > 0), (r.val + 1) * (r.val + 1) < 4 * k.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, r = 0 if and only if k = 1.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_6 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      r.val = 0 ↔ k.val = 1 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), r.val = 0 ↔ k.val = 1) := by
    sorry

  /-- Whenever the function returns a result r on input k, r <= k - 1.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_7 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      r.val ≤ k.val - 1 := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), r.val ≤ k.val - 1) := by
    sorry

  /-- Let s be the least positive integer such that s * s >= k. Whenever the function returns a result r on input k, r <= 2 * s - 2.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_8 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
      (hs : IsLeastSqrtCeil k.val s) :
      r.val ≤ 2 * s - 2 := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
        (hs : IsLeastSqrtCeil k.val s), r.val ≤ 2 * s - 2) := by
    sorry

  /-- Let s be the greatest integer such that 0 <= s and s * s <= k. Whenever the function returns a result r on input k, r >= 2 * s - 2.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_9 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
      (hs : IsGreatestSqrtFloor k.val s) :
      r.val ≥ 2 * s - 2 := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
        (hs : IsGreatestSqrtFloor k.val s), r.val ≥ 2 * s - 2) := by
    sorry

  /-- Whenever the function returns a result r on input k, there exist positive integers a and b such that a * b >= k and a + b - 2 = r.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_10 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ k.val ≤ a * b ∧ a + b - 2 = r.val := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ k.val ≤ a * b ∧ a + b - 2 = r.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, for every pair of positive integers a and b with a * b >= k, we have r <= a + b - 2.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_11 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → k.val ≤ a * b → r.val ≤ a + b - 2 := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → k.val ≤ a * b → r.val ≤ a + b - 2) := by
    sorry

  /-- If min_operations(k1) returns r1 and min_operations(k2) returns r2, then r1 <= r2.
    Preconditions: 1 <= k1 <= k2 <= 100000. -/
  theorem spec_12 (k1 k2 : Std.I64) (hk1 : 1 ≤ k1.val) (hk12 : k1.val ≤ k2.val)
      (hk2 : k2.val ≤ 100000) (r1 r2 : Std.I64)
      (hr1 : Aegis.MinOperations.min_operations k1 = ok r1)
      (hr2 : Aegis.MinOperations.min_operations k2 = ok r2) :
      r1.val ≤ r2.val := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (k1 k2 : Std.I64) (hk1 : 1 ≤ k1.val) (hk12 : k1.val ≤ k2.val)
        (hk2 : k2.val ≤ 100000) (r1 r2 : Std.I64)
        (hr1 : Aegis.MinOperations.min_operations k1 = ok r1)
        (hr2 : Aegis.MinOperations.min_operations k2 = ok r2), r1.val ≤ r2.val) := by
    sorry

  /-- If min_operations(k) returns r and min_operations(k + 1) returns r', then r <= r' <= r + 1.
    Preconditions: 1 <= k < 100000. -/
  theorem spec_13 (k k' : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val < 100000)
      (hsucc : k'.val = k.val + 1) (r r' : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r)
      (hr' : Aegis.MinOperations.min_operations k' = ok r') :
      r.val ≤ r'.val ∧ r'.val ≤ r.val + 1 := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (k k' : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val < 100000)
        (hsucc : k'.val = k.val + 1) (r r' : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r)
        (hr' : Aegis.MinOperations.min_operations k' = ok r'), r.val ≤ r'.val ∧ r'.val ≤ r.val + 1) := by
    sorry

  end AegisSpec.MinOperations
