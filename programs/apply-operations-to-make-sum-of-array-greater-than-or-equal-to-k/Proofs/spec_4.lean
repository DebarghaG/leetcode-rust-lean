import Aegis.MinOperations.Code.Funs

/-
Proof of `spec_4` (apply-operations-to-make-sum-of-array-greater-than-or-equal-to-k).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MinOperations.Code.MinOpsAux

/-!
# Auxiliary lemmas on the I64 scalar type and `min_operations_loop.body`

These lemmas support the correctness specification of `Aegis.MinOperations.min_operations`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error Aegis.MinOperations

namespace Aegis.MinOperations.Aux

/-- Bounds of I64. -/
theorem cMin_I64 : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := by decide
theorem cMax_I64 : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
theorem numBits_I64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := by decide

/-- `tryMk` of an in-range value is `ok`. -/
theorem tryMk_eq_ok (x : ℤ)
    (h : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ x ∧ x ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64) :
    ∃ v : Aeneas.Std.I64, Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x = ok v ∧ v.val = x := by
  refine ⟨Aeneas.Std.I64.ofInt x h, ?_, ?_⟩
  · unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
      unfold Aeneas.Std.IScalar.check_bounds
      rw [numBits_I64]
      have h1 := h.1; have h2 := h.2
      rw [cMin_I64] at h1; rw [cMax_I64] at h2
      rw [decide_eq_true_eq]
      refine ⟨?_, ?_⟩ <;> norm_num <;> omega
    rw [dif_pos hb]
    rfl
  · exact Aeneas.Std.IScalar.ofInt_val_eq (Aeneas.Std.IScalar.bound_suffices Aeneas.Std.IScalarTy.I64 x h)

theorem tryMk_val {x : ℤ} {v : Aeneas.Std.I64}
    (h : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ x ∧ x ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64)
    (heq : Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x = ok v) : v.val = x := by
  obtain ⟨v', hv', hvv⟩ := tryMk_eq_ok x h
  rw [hv'] at heq
  simp only [Result.ok.injEq] at heq
  rw [← hvv, heq]

theorem add_eq_ok (a b : Aeneas.Std.I64)
    (h : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ a.val + b.val ∧ a.val + b.val ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64) :
    ∃ v : Aeneas.Std.I64, a + b = ok v ∧ v.val = a.val + b.val := by
  obtain ⟨v, hv, hvv⟩ := tryMk_eq_ok (a.val + b.val) h
  refine ⟨v, ?_, hvv⟩
  show a.add b = _
  unfold Aeneas.Std.IScalar.add
  exact hv

theorem sub_eq_ok (a b : Aeneas.Std.I64)
    (h : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ a.val - b.val ∧ a.val - b.val ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64) :
    ∃ v : Aeneas.Std.I64, a - b = ok v ∧ v.val = a.val - b.val := by
  obtain ⟨v, hv, hvv⟩ := tryMk_eq_ok (a.val - b.val) h
  refine ⟨v, ?_, hvv⟩
  show a.sub b = _
  unfold Aeneas.Std.IScalar.sub
  exact hv

theorem div_eq_ok (a b : Aeneas.Std.I64)
    (ha0 : 0 ≤ a.val)
    (hb0 : b.val ≠ 0)
    (hne : ¬ (a.val = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64 ∧ b.val = -1))
    (h : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ a.val / b.val ∧ a.val / b.val ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64) :
    ∃ v : Aeneas.Std.I64, a / b = ok v ∧ v.val = a.val / b.val := by
  obtain ⟨v, hv, hvv⟩ := tryMk_eq_ok (a.val / b.val) h
  refine ⟨v, ?_, hvv⟩
  show a.div b = _
  unfold Aeneas.Std.IScalar.div
  have hbne : (b.val != 0) = true := by simp [hb0]
  have hcond : ¬(decide (a.val = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64) && decide (b.val = -1)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact hne
  rw [if_pos hbne, if_pos hcond]
  have hval : (a.bv.sdiv b.bv).toInt = a.val / b.val := by
    have hor : a.bv ≠ BitVec.intMin 64 ∨ b.bv ≠ -1#(64 : Nat) := by
      left
      intro hcontra
      have : a.val = -2 ^ 63 := by
        have := congrArg BitVec.toInt hcontra
        simpa [BitVec.intMin, BitVec.toInt_intMin] using this
      omega
    rw [BitVec.toInt_sdiv_of_ne_or_ne a.bv b.bv hor]
    exact Int.tdiv_eq_ediv_of_nonneg ha0
  have hbounds : (-2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) : ℤ) ≤ (a.bv.sdiv b.bv).toInt ∧
      (a.bv.sdiv b.bv).toInt < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) := by
    rw [numBits_I64, hval]
    have h1 := h.1; have h2 := h.2
    rw [cMin_I64] at h1; rw [cMax_I64] at h2
    constructor <;> norm_num <;> omega
  have heqv : (a.bv.sdiv b.bv#iscalar : Aeneas.Std.I64) = v := by
    apply Aeneas.Std.IScalar.val_eq_imp
    show (a.bv.sdiv b.bv).toInt = v.val
    rw [hval, hvv]
  exact congrArg _ heqv

/-- For `1 ≤ x ≤ k`, the per-`x` operation count `c = (k+x-1)/x` satisfies
    `k ≤ x*c` and `(x+c)^2 ≥ 4*k`. -/
theorem ops_good (k x : ℤ) (hk : 1 ≤ k) (hx : 1 ≤ x) (hxk : x ≤ k) :
    let c := (k + x - 1) / x
    k ≤ x * c ∧ (x + c) ^ 2 ≥ 4 * k := by
  intro c
  have hcdef : c = (k + x - 1) / x := rfl
  have hpos : 0 ≤ c := by rw [hcdef]; exact Int.ediv_nonneg (by omega) (by omega)
  set q := (k + x - 1) / x with hq
  set r := (k + x - 1) % x with hr
  have hdm : x * q + r = k + x - 1 := Int.mul_ediv_add_emod (k + x - 1) x
  have hmod1 : 0 ≤ r := Int.emod_nonneg (k + x - 1) (by omega)
  have hmod2 : r < x := Int.emod_lt_of_pos (k + x - 1) (by omega)
  have hkc : k ≤ x * q := by omega
  refine ⟨by rw [hcdef]; exact hkc, ?_⟩
  have hge : (x + q) ^ 2 ≥ 4 * (x * q) := by nlinarith [sq_nonneg (x - q)]
  have : (x + c) ^ 2 = (x + q) ^ 2 := by rw [hcdef]
  rw [this]
  nlinarith [hkc, hge]

/-- One unfolding step of the loop, in the recursion form used by the invariant. -/
theorem loop_step (k best x : Aeneas.Std.I64) :
    min_operations_loop k best x =
      (do
        let r ← min_operations_loop.body k best x
        match r with
          | ControlFlow.cont st => min_operations_loop k st.1 st.2
          | ControlFlow.done v => ok v) := by
  conv_lhs => rw [min_operations_loop.eq_1]
  unfold Aeneas.Std.loop
  dsimp only
  simp only [min_operations_loop.eq_1]
  congr 1
  funext st
  cases st with
  | cont st => dsimp only
  | done v => rfl

/-- One step of the body on an in-range `x ≤ k`: it returns `cont (best1, x+1)`
    where `best1` is the recorded arithmetic value. -/
theorem body_step_pos (k best x : Aeneas.Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000)
    (hx1 : 1 ≤ x.val) (hx : x ≤ k) (hxk : x.val ≤ k.val) :
    ∃ (b1 x1 : Aeneas.Std.I64),
      min_operations_loop.body k best x = ok (cont (b1, x1)) ∧
      b1.val = (if ((x.val - 1) + (((k.val + x.val - 1) / x.val) - 1)) < best.val
                  then (x.val - 1) + (((k.val + x.val - 1) / x.val) - 1) else best.val) ∧
      x1.val = x.val + 1 := by
  unfold min_operations_loop.body
  rw [if_pos hx]
  have h1val : (1#i64 : Aeneas.Std.I64).val = 1 := by rfl
  have hxle : x.val ≤ 100000 := by omega
  obtain ⟨i, hi, hiv⟩ := add_eq_ok k x
    (by have hcmin := cMin_I64; have hcmax := cMax_I64; simp only [hcmin, hcmax]; omega)
  rw [hi, bind_ok]
  obtain ⟨i1, hi1, hiv1⟩ := sub_eq_ok i (1#i64)
    (by have hcmin := cMin_I64; have hcmax := cMax_I64; simp only [hcmin, hcmax, h1val]; omega)
  rw [hi1, bind_ok]
  have hxne : x.val ≠ 0 := by omega
  have hiv1' : i1.val = k.val + x.val - 1 := by rw [hiv1, hiv, h1val]
  have hq1 : 0 ≤ i1.val / x.val := Int.ediv_nonneg (by omega) (by omega)
  have hq2 : i1.val / x.val ≤ i1.val := Int.ediv_le_self x.val (by omega)
  obtain ⟨copies, hcopies, hcopiesv⟩ := div_eq_ok i1 x (by omega) hxne (by omega)
    (by have hcmin := cMin_I64; have hcmax := cMax_I64; simp only [hcmin, hcmax]; omega)
  rw [hcopies, bind_ok]
  have hcopies_bound : copies.val ≤ k.val + x.val := by rw [hcopiesv]; omega
  obtain ⟨i2, hi2, hi2v⟩ := sub_eq_ok x (1#i64)
    (by have hcmin := cMin_I64; have hcmax := cMax_I64; simp only [hcmin, hcmax, h1val]; omega)
  rw [hi2, bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := sub_eq_ok copies (1#i64)
    (by have hcmin := cMin_I64; have hcmax := cMax_I64; simp only [hcmin, hcmax, h1val]; omega)
  rw [hi3, bind_ok]
  obtain ⟨ops, hops, hopsv⟩ := add_eq_ok i2 i3
    (by have hcmin := cMin_I64; have hcmax := cMax_I64; simp only [hcmin, hcmax]; omega)
  rw [hops, bind_ok]
  obtain ⟨x1, hx1add, hx1v⟩ := add_eq_ok x (1#i64)
    (by have hcmin := cMin_I64; have hcmax := cMax_I64; simp only [hcmin, hcmax, h1val]; omega)
  rw [hx1add]
  have hopsv' : ops.val = (x.val - 1) + (copies.val - 1) := by rw [hopsv, hi2v, hi3v, h1val]
  have hx1v' : x1.val = x.val + 1 := by rw [hx1v, h1val]
  have hcondeq : ((x.val - 1) + (((k.val + x.val - 1) / x.val) - 1) : ℤ) = ops.val := by
    rw [hopsv', hcopiesv, hiv1']
  by_cases hcond : ops < best
  · have hC : ((x.val - 1) + (((k.val + x.val - 1) / x.val) - 1) : ℤ) < best.val := by
      rw [hcondeq]; exact_mod_cast hcond
    rw [if_pos hcond, bind_ok, bind_ok]
    refine ⟨ops, x1, rfl, ?_, hx1v'⟩
    rw [if_pos hC, ← hcondeq]
  · have hC : ¬ ((x.val - 1) + (((k.val + x.val - 1) / x.val) - 1) : ℤ) < best.val := by
      rw [hcondeq]; exact_mod_cast hcond
    rw [if_neg hcond, bind_ok, bind_ok]
    refine ⟨best, x1, rfl, ?_, hx1v'⟩
    rw [if_neg hC]

/-- The loop invariant: at every iteration start, the current `best` value satisfies
    `(best + 2)^2 ≥ 4*k`, and the loop terminates with such a result. -/
theorem loop_good (k : Aeneas.Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) :
    ∀ (n : ℕ) (best x : Aeneas.Std.I64),
      1 ≤ x.val → x.val ≤ k.val + 1 → k.val + 1 ≤ x.val + n →
      (best.val + 2) * (best.val + 2) ≥ 4 * k.val →
      ∃ r : Aeneas.Std.I64,
        min_operations_loop k best x = ok r ∧
          (r.val + 2) * (r.val + 2) ≥ 4 * k.val := by
  intro n
  induction n with
  | zero =>
    intro best x hx1 hxk hfuel hbest
    -- x.val ≤ k.val + 1 and k.val + 1 ≤ x.val + 0 = x.val, so x.val = k.val + 1 > k.val
    have hxgt : ¬ x ≤ k := by
      intro h; have : x.val ≤ k.val := h
      push_cast at hfuel; omega
    have hstep : min_operations_loop k best x = ok best := by
      rw [loop_step]
      unfold min_operations_loop.body
      rw [if_neg hxgt]
      simp
    exact ⟨best, hstep, hbest⟩
  | succ m ih =>
    intro best x hx1 hxk hfuel hbest
    by_cases hxle : x ≤ k
    · -- in range: body computes ops(x) and continues with x+1
      obtain ⟨b1, x1, hbody, hb1v, hx1v⟩ := body_step_pos k best x hk1 hk2 hx1 hxle (by omega)
      have hstep : min_operations_loop k best x = min_operations_loop k b1 x1 := by
        rw [loop_step, hbody]
        simp
      -- the new best b1 satisfies the invariant
      set c := (k.val + x.val - 1) / x.val with hc
      have hgood := ops_good k.val x.val hk1 hx1 (by omega)
      have hkc : k.val ≤ x.val * c := hgood.1
      have hsq : (x.val + c) ^ 2 ≥ 4 * k.val := hgood.2
      -- b1.val = min (x.val + c - 2) best.val
      have hb1eq : b1.val = min ((x.val - 1) + (c - 1)) best.val := by
        rw [hb1v]
        by_cases hlt : ((x.val - 1) + (c - 1) : ℤ) < best.val
        · rw [if_pos hlt]; rw [min_eq_left (le_of_lt hlt)]
        · rw [if_neg hlt]; rw [min_eq_right (not_lt.1 hlt)]
      have hxle_val : x.val ≤ k.val := hxle
      have hb1good : (b1.val + 2) * (b1.val + 2) ≥ 4 * k.val := by
        rcases le_total ((x.val + c - 2 : ℤ)) best.val with hle | hle
        · have hbv : b1.val = x.val + c - 2 := by rw [hb1eq]; omega
          have heq : (b1.val + 2) = x.val + c := by rw [hbv]; ring
          rw [heq]; nlinarith [hsq]
        · have hbv : b1.val = best.val := by rw [hb1eq]; omega
          rw [hbv]; exact hbest
      -- recurse with x1 = x + 1
      obtain ⟨r, hr, hrgood⟩ := ih b1 x1 (by omega) (by omega) (by omega) hb1good
      exact ⟨r, hstep.trans hr, hrgood⟩
    · -- x > k: done immediately
      have hxgt : ¬ x ≤ k := hxle
      have hstep : min_operations_loop k best x = ok best := by
        rw [loop_step]
        unfold min_operations_loop.body
        rw [if_neg hxgt]
        simp
      exact ⟨best, hstep, hbest⟩

/-- The initial `best = k - 1` value satisfies the invariant. -/
theorem init_best_good (k best : Aeneas.Std.I64) (hk1 : 1 ≤ k.val)
    (hbest : best.val = k.val - 1) :
    (best.val + 2) * (best.val + 2) ≥ 4 * k.val := by
  rw [hbest]
  nlinarith [sq_nonneg (k.val - 1)]

/-- Specification of `min_operations`: it returns a result `r` with
    `(r + 2)^2 ≥ 4*k`. -/
theorem min_operations_good (k : Aeneas.Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) :
    ∀ r : Aeneas.Std.I64,
      Aegis.MinOperations.min_operations k = ok r →
        (r.val + 2) * (r.val + 2) ≥ 4 * k.val := by
  intro r hr
  -- unfold min_operations to the loop call, extracting the `k - 1` value
  have h1val : (1#i64 : Aeneas.Std.I64).val = 1 := by rfl
  have hcmin := cMin_I64; have hcmax := cMax_I64
  obtain ⟨v, hv, hvv⟩ := sub_eq_ok k (1#i64)
    (by simp only [hcmin, hcmax, h1val]; omega)
  have hminop : Aegis.MinOperations.min_operations k = min_operations_loop k v (1#i64) := by
    unfold Aegis.MinOperations.min_operations
    rw [hv, bind_ok]
  rw [hminop] at hr
  -- apply loop_good with fuel n = k.val (enough iterations)
  have hbest := init_best_good k v hk1 (by rw [hvv, h1val])
  obtain ⟨s, hs, hsgood⟩ := loop_good k hk1 hk2 (k.val.toNat) v (1#i64)
    (by rw [h1val]) (by omega) (by
      have hkn : (k.val : ℤ) ≥ 1 := hk1
      have : (↑(k.val.toNat) : ℤ) = k.val := by omega
      omega) hbest
  have hrs : r = s := by
    rw [hr] at hs
    simp only [Result.ok.injEq] at hs
    exact hs
  rw [hrs]
  exact hsgood

end Aegis.MinOperations.Aux

end -- Aegis.MinOperations.Code.MinOpsAux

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
    exact Aegis.MinOperations.Aux.min_operations_good k hk1 hk2 r hr

  theorem spec_4_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), (r.val + 2) * (r.val + 2) ≥ 4 * k.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, if r > 0 then (r + 1) * (r + 1) < 4 * k.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_5 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) (hr0 : r.val > 0) :
      (r.val + 1) * (r.val + 1) < 4 * k.val := by
    sorry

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
