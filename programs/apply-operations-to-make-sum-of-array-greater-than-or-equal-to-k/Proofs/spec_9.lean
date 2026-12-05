import Aegis.MinOperations.Code.Funs

/-
Proof of `spec_9` (apply-operations-to-make-sum-of-array-greater-than-or-equal-to-k).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MinOperations.Dev.Ring

/-!
# Helper lemmas for reasoning about `Aegis.MinOperations.min_operations`

These provide bridges between the monadic `Aeneas.Std.I64` arithmetic (which
returns `Result` and saturates on overflow) and ordinary integer arithmetic,
together with the unfolding equation for the loop and the main correctness
argument for `spec_9`.
-/

open Aeneas Aeneas.Std Result Aegis.MinOperations

namespace AegisSpec.MinOperations

/-- The underlying integer value of `ofIntCore` for an in-range integer. -/
theorem ofIntCore_val (v : ℤ) (h : -2^(64-1) ≤ v ∧ v < 2^(64-1)) :
    (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) v h).val = v := by
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val BitVec.toInt
  have hnb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  simp only [hnb, BitVec.toNat]
  have hmod0 : 0 ≤ v % 2 ^ 64 := Int.emod_nonneg v (by norm_num)
  have hmodlt : v % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos v (by norm_num)
  have hcast : ((v % 2 ^ 64).toNat : ℤ) = v % 2 ^ 64 := Int.toNat_of_nonneg hmod0
  set q := (v % 2 ^ 64).toNat with hq
  have hqI : (q:ℤ) = v % 2 ^ 64 := hcast
  have hq64 : (q:ℤ) < 2 ^ 64 := by rw [hqI]; exact hmodlt
  rcases le_or_gt 0 v with hv | hv
  · have heq : v % 2 ^ 64 = v := Int.emod_eq_of_lt hv (by omega)
    have hqval : (q:ℤ) = v := by rw [hqI, heq]
    have hcond : 2 * q < 2 ^ 64 := by
      have hvlt : v < 2 ^ 63 := h.2
      have hlt : (q:ℤ) < 2 ^ 63 := by rw [hqval]; exact hvlt
      have : 2 * (q:ℤ) < 2 ^ 64 := by omega
      exact_mod_cast this
    rw [if_pos hcond]
    omega
  · have heq : v % 2 ^ 64 = v + 2 ^ 64 := by
      have h1 : (v + 2 ^ 64) % 2 ^ 64 = v % 2 ^ 64 := by
        have : v + 2 ^ 64 = v + 1 * 2 ^ 64 := by ring
        rw [this, Int.add_mul_emod_self_right]
      have hvge : -2 ^ 63 ≤ v := h.1
      have h2 : (v + 2 ^ 64) % 2 ^ 64 = v + 2 ^ 64 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      omega
    have hqval : (q:ℤ) = v + 2 ^ 64 := by rw [hqI, heq]
    have hcond : ¬ (2 * q < 2 ^ 64) := by
      have hvge : -2 ^ 63 ≤ v := h.1
      have hge : (2:ℤ) ^ 63 ≤ (q:ℤ) := by rw [hqval]; omega
      intro hlt
      have : (2:ℤ) * (q:ℤ) < 2 ^ 64 := by exact_mod_cast hlt
      omega
    rw [if_neg hcond]
    omega

/-- `tryMk` of an in-range integer succeeds with the given value. -/
theorem tryMk_val (v : ℤ) (h : -2^(64-1) ≤ v ∧ v < 2^(64-1)) :
    ∃ w : Aeneas.Std.I64, Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 v = Result.ok w ∧ w.val = v := by
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 v = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    have hnb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
    rw [hnb]
    simp only [decide_eq_true_eq]
    exact h
  refine ⟨Aeneas.Std.IScalar.ofIntCore v h, ?_, ofIntCore_val v h⟩
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos hb]
  rfl

/-- Bridge: addition of two in-range I64 values. -/
theorem add_val (a b : Aeneas.Std.I64)
    (h : -2^(64-1) ≤ a.val + b.val ∧ a.val + b.val < 2^(64-1)) :
    ∃ w : Aeneas.Std.I64, (a + b : Result Aeneas.Std.I64) = Result.ok w ∧ w.val = a.val + b.val := by
  have : (a + b : Result Aeneas.Std.I64)
      = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val + b.val) := rfl
  rw [this]
  exact tryMk_val _ h

/-- Bridge: subtraction of two in-range I64 values. -/
theorem sub_val (a b : Aeneas.Std.I64)
    (h : -2^(64-1) ≤ a.val - b.val ∧ a.val - b.val < 2^(64-1)) :
    ∃ w : Aeneas.Std.I64, (a - b : Result Aeneas.Std.I64) = Result.ok w ∧ w.val = a.val - b.val := by
  have : (a - b : Result Aeneas.Std.I64)
      = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val - b.val) := rfl
  rw [this]
  exact tryMk_val _ h

/-- Bridge: multiplication of two in-range I64 values. -/
theorem mul_val (a b : Aeneas.Std.I64)
    (h : -2^(64-1) ≤ a.val * b.val ∧ a.val * b.val < 2^(64-1)) :
    ∃ w : Aeneas.Std.I64, (a * b : Result Aeneas.Std.I64) = Result.ok w ∧ w.val = a.val * b.val := by
  have : (a * b : Result Aeneas.Std.I64)
      = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val * b.val) := rfl
  rw [this]
  exact tryMk_val _ h

/-- Bridge: division of two I64 values with positive divisor. -/
theorem div_val (a b : Aeneas.Std.I64)
    (hb : 0 < b.val) :
    ∃ w : Aeneas.Std.I64,
      (Aeneas.Std.IScalar.div a b : Result Aeneas.Std.I64) = Result.ok w ∧ w.val = a.val.tdiv b.val := by
  unfold Aeneas.Std.IScalar.div
  have hbne0 : (b.val != 0) = true := by simpa using (by omega : b.val ≠ 0)
  rw [if_pos hbne0]
  have hcond : ¬(decide (a.val = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64) && decide (b.val = -1)) = true := by
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    intro ⟨_, h2⟩
    omega
  rw [if_pos hcond]
  refine ⟨_, rfl, ?_⟩
  show (a.bv.sdiv b.bv).toInt = a.val.tdiv b.val
  have hne' : a.bv ≠ BitVec.intMin 64 ∨ b.bv ≠ -1#(64) := by
    right
    intro hbv
    have hbv2 : b.val = -1 := by
      have : b.val = (b.bv.toInt) := rfl
      rw [this, hbv]; rfl
    omega
  rw [BitVec.toInt_sdiv_of_ne_or_ne a.bv b.bv hne']
  rfl

/-- Unfolding equation for the loop: one iteration then recursive call. -/
theorem min_operations_loop_eq (k best x : Aeneas.Std.I64) :
    min_operations_loop k best x = min_operations_loop.body k best x >>= (fun r =>
      match r with
        | ControlFlow.cont p => min_operations_loop k p.1 p.2
        | ControlFlow.done p => Result.ok p) := by
  conv_lhs => rw [min_operations_loop]
  unfold Aeneas.Std.loop
  dsimp only
  congr 1
  funext r
  cases r <;> rfl

/-- Body semantics when `x ≤ k`: computes operations and increments `x`. -/
theorem body_eq_le (k best x : Aeneas.Std.I64) (hk2 : k.val ≤ 100000)
    (hle : x.val ≤ k.val) (hx : 0 < x.val) :
    ∃ best1 x1 : Aeneas.Std.I64,
      min_operations_loop.body k best x = Result.ok (ControlFlow.cont (best1, x1)) ∧
      best1.val = min best.val (x.val + ((k.val + x.val - 1).tdiv x.val) - 2) ∧
      x1.val = x.val + 1 := by
  have hk1 : (1:ℤ) ≤ k.val := by omega
  have h1val : (1#i64 : Aeneas.Std.I64).val = 1 := rfl
  unfold min_operations_loop.body
  rw [if_pos (by simpa using hle)]
  have hkbound : -2^63 ≤ k.val + x.val ∧ k.val + x.val < 2^63 := by
    constructor <;> omega
  obtain ⟨w_i, h_i, hv_i⟩ := add_val k x hkbound
  rw [h_i]
  simp only [bind_ok]
  have hb1 : -2^63 ≤ w_i.val - (1#i64 : Aeneas.Std.I64).val ∧
      w_i.val - (1#i64 : Aeneas.Std.I64).val < 2^63 := by
    have : (1#i64 : Aeneas.Std.I64).val = 1 := rfl
    constructor <;> omega
  obtain ⟨w_i1, h_i1, hv_i1⟩ := sub_val w_i (1#i64 : Aeneas.Std.I64) hb1
  rw [h_i1]
  simp only [bind_ok]
  have hw1 : w_i1.val = k.val + x.val - 1 := by rw [hv_i1, hv_i, h1val]
  have hcdiv : 0 < x.val := hx
  obtain ⟨w_c, h_c, hv_c⟩ := div_val w_i1 x hcdiv
  rw [show (w_i1 / x : Result Aeneas.Std.I64) = Aeneas.Std.IScalar.div w_i1 x from rfl, h_c]
  simp only [bind_ok]
  -- bounds on copies value
  have hwnn : 0 ≤ w_c.val := by
    rw [hv_c]; exact Int.tdiv_nonneg (by omega) (by omega)
  have hwub : w_c.val ≤ k.val + x.val := by
    rw [hv_c, hw1]
    have h1 : (k.val + x.val - 1).tdiv x.val ≤ k.val + x.val - 1 :=
      Int.tdiv_le_self x.val (by omega)
    omega
  -- key: x * copies ≥ k
  have hkey : k.val ≤ x.val * w_c.val := by
    have hmul := Int.mul_tdiv_add_tmod w_i1.val x.val
    have hrem0 : 0 ≤ w_i1.val.tmod x.val := Int.tmod_nonneg x.val (by omega)
    have hrem_lt : w_i1.val.tmod x.val < x.val := Int.tmod_lt_of_pos w_i1.val (by omega)
    rw [hv_c]
    -- hmul : x.val * (w_i1.val.tdiv x.val) + w_i1.val.tmod x.val = w_i1.val
    have hval : w_i1.val = k.val + x.val - 1 := hw1
    nlinarith [hmul, hrem0, hrem_lt, hval]
  have hb2 : -2^63 ≤ x.val - (1#i64 : Aeneas.Std.I64).val ∧
      x.val - (1#i64 : Aeneas.Std.I64).val < 2^63 := by
    have : (1#i64 : Aeneas.Std.I64).val = 1 := rfl
    constructor <;> omega
  obtain ⟨w_i2, h_i2, hv_i2⟩ := sub_val x (1#i64 : Aeneas.Std.I64) hb2
  rw [h_i2]
  simp only [bind_ok]
  have hb3 : -2^63 ≤ w_c.val - (1#i64 : Aeneas.Std.I64).val ∧
      w_c.val - (1#i64 : Aeneas.Std.I64).val < 2^63 := by
    have : (1#i64 : Aeneas.Std.I64).val = 1 := rfl
    constructor <;> omega
  obtain ⟨w_i3, h_i3, hv_i3⟩ := sub_val w_c (1#i64 : Aeneas.Std.I64) hb3
  rw [h_i3]
  simp only [bind_ok]
  have hsum : -2^63 ≤ w_i2.val + w_i3.val ∧ w_i2.val + w_i3.val < 2^63 := by
    constructor <;> omega
  obtain ⟨w_op, h_op, hv_op⟩ := add_val w_i2 w_i3 hsum
  rw [h_op]
  simp only [bind_ok]
  -- x1 = x + 1
  have hx1bound : -2^63 ≤ x.val + (1#i64 : Aeneas.Std.I64).val ∧
      x.val + (1#i64 : Aeneas.Std.I64).val < 2^63 := by
    have : (1#i64 : Aeneas.Std.I64).val = 1 := rfl
    constructor <;> omega
  obtain ⟨w_x1, h_x1, hv_x1⟩ := add_val x (1#i64 : Aeneas.Std.I64) hx1bound
  -- value of operations
  have hopval : w_op.val = x.val + ((k.val + x.val - 1).tdiv x.val) - 2 := by
    rw [hv_op, hv_i2, hv_i3, hv_c, hw1]; omega
  -- now the if operations < best
  by_cases hcmp : w_op.val < best.val
  · rw [if_pos (by simpa using hcmp), bind_ok, h_x1, bind_ok]
    refine ⟨w_op, w_x1, rfl, ?_, ?_⟩
    · -- w_op.val = min best.val (x + copies - 2); since op < best, min = op
      rw [hopval]
      rw [min_eq_right (by omega)]
    · rw [hv_x1]; omega
  · rw [if_neg (by simpa using hcmp), bind_ok, h_x1, bind_ok]
    refine ⟨best, w_x1, rfl, ?_, ?_⟩
    · -- best.val = min best.val (x + copies - 2); since op ≥ best, min = best
      have hle_op : best.val ≤ x.val + ((k.val + x.val - 1).tdiv x.val) - 2 := by
        rw [← hopval]; omega
      rw [min_eq_left hle_op]
    · rw [hv_x1]; omega

/-- Body semantics when `x > k`: returns `done best` immediately. -/
theorem body_eq_gt (k best x : Aeneas.Std.I64) (hle : ¬ x.val ≤ k.val) :
    min_operations_loop.body k best x = Result.ok (ControlFlow.done best) := by
  unfold min_operations_loop.body
  rw [if_neg (by simpa using hle)]

/-- AM-GM style bound: if `a, b ≥ 1` and `a * b ≥ s²` with `s ≥ 0`, then
    `a + b ≥ 2 * s`. -/
theorem amgm_bound (a b s : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 0 ≤ s)
    (hab : s * s ≤ a * b) : 2 * s ≤ a + b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2 * s), hab, hs, ha, hb]

/-- The number of "copy" operations is at least enough to cover `k`:
    `k ≤ x * ((k + x - 1) / x)` for positive `x`. -/
theorem copies_ge (k x : Aeneas.Std.I64) (hx : 0 < x.val) (hk1 : 1 ≤ k.val) :
    k.val ≤ x.val * ((k.val + x.val - 1).tdiv x.val) := by
  have hmul := Int.mul_tdiv_add_tmod (k.val + x.val - 1) x.val
  have hrem0 : 0 ≤ (k.val + x.val - 1).tmod x.val := Int.tmod_nonneg x.val (by omega)
  have hrem_lt : (k.val + x.val - 1).tmod x.val < x.val := Int.tmod_lt_of_pos _ (by omega)
  nlinarith [hmul, hrem0, hrem_lt]

/-- Main correctness lemma for the loop: the invariant `2 * s - 2 ≤ best.val`
    is preserved, where `s` is the greatest sqrt floor of `k`.

    The measure `(k.val - x.val + 1).toNat` counts the number of remaining
    iterations: it is `0` exactly when `x.val > k.val`, and otherwise equals
    `k.val - x.val + 1`. -/
theorem min_operations_loop_correct (s : ℤ) (hs : 0 ≤ s) :
    ∀ (n : ℕ) (k best x r : Aeneas.Std.I64),
      k.val ≤ 100000 →
      (k.val - x.val + 1).toNat ≤ n →
      1 ≤ x.val →
      2 * s - 2 ≤ best.val →
      s * s ≤ k.val →
      min_operations_loop k best x = Result.ok r →
      2 * s - 2 ≤ r.val := by
  intro n
  induction n with
  | zero =>
    intro k best x r hk2 hmeas hx1 hbest hsk loop
    -- measure ≤ 0, so k.val - x.val + 1 ≤ 0, i.e. x.val > k.val, base case
    have hkx : k.val < x.val := by omega
    rw [min_operations_loop_eq, body_eq_gt k best x (by omega : ¬ x.val ≤ k.val)] at loop
    simp at loop
    rw [show r = best from loop.symm]; exact hbest
  | succ m ih =>
    intro k best x r hk2 hmeas hx1 hbest hsk loop
    by_cases hle : x.val ≤ k.val
    · -- main step: compute operations and recurse
      obtain ⟨best1, x1, hbody, hbest1, hx1val⟩ :=
        body_eq_le k best x hk2 hle hx1
      -- new measure is smaller
      have hmeas' : (k.val - x1.val + 1).toNat ≤ m := by
        rw [hx1val]; omega
      -- bounds for recursion
      have hx1pos : 1 ≤ x1.val := by rw [hx1val]; omega
      have hbest1' : 2 * s - 2 ≤ best1.val := by
        rw [hbest1]
        -- best1.val = min best.val (x + copies - 2); both ≥ 2s-2
        have hop_ge : 2 * s - 2 ≤ x.val + ((k.val + x.val - 1).tdiv x.val) - 2 := by
          -- AM-GM: x + copies ≥ 2s
          have hkey : k.val ≤ x.val * ((k.val + x.val - 1).tdiv x.val) :=
            copies_ge k x hx1 (by omega)
          have hsk_le : s * s ≤ x.val * ((k.val + x.val - 1).tdiv x.val) :=
            le_trans hsk hkey
          have hAMGM : 2 * s ≤ x.val + ((k.val + x.val - 1).tdiv x.val) :=
            amgm_bound x.val ((k.val + x.val - 1).tdiv x.val) s
              (by omega) (by
                -- copies ≥ 1 since x * copies ≥ k ≥ 1
                have hk1 : (1:ℤ) ≤ k.val := by omega
                nlinarith [hkey, hk1]) hs hsk_le
          omega
        have hmin : 2 * s - 2 ≤ min best.val (x.val + ((k.val + x.val - 1).tdiv x.val) - 2) :=
          le_min hbest hop_ge
        exact hmin
      -- recurse
      have hrec : min_operations_loop k best1 x1 = Result.ok r := by
        have hloop := loop
        rw [min_operations_loop_eq, hbody] at hloop
        simp at hloop
        exact hloop
      exact ih k best1 x1 r hk2 hmeas' hx1pos hbest1' hsk hrec
    · -- x > k: else branch returns done best
      have hloop := loop
      rw [min_operations_loop_eq, body_eq_gt k best x hle] at hloop
      simp at hloop
      rw [show r = best from hloop.symm]; exact hbest

/-- The integer value of an `I64` lies in `[-2^63, 2^63)`. -/
theorem i64_val_bounds (a : Aeneas.Std.I64) :
    -2^(64-1) ≤ a.val ∧ a.val < 2^(64-1) := by
  have hnb : (Aeneas.Std.IScalarTy.I64.numBits) = 64 := rfl
  constructor
  · have := BitVec.le_toInt (w := 64) a.bv
    show -2^(64-1) ≤ a.bv.toInt
    simpa [hnb] using this
  · have := BitVec.toInt_lt (w := 64) (x := a.bv)
    show a.bv.toInt < 2^(64-1)
    simpa [hnb] using this

/-- The value of `k - 1#i64` as a result. -/
theorem sub_one_val (k : Aeneas.Std.I64) (hk1 : 1 ≤ k.val) :
    ∃ w : Aeneas.Std.I64,
      (k - (1#i64 : Aeneas.Std.I64) : Result Aeneas.Std.I64) = Result.ok w ∧ w.val = k.val - 1 := by
  obtain ⟨hlb, hub⟩ := i64_val_bounds k
  have hb : -2^63 ≤ k.val - (1#i64 : Aeneas.Std.I64).val ∧
      k.val - (1#i64 : Aeneas.Std.I64).val < 2^63 := by
    have h1 : (1#i64 : Aeneas.Std.I64).val = 1 := rfl
    constructor <;> omega
  exact sub_val k (1#i64 : Aeneas.Std.I64) hb

/-- Main lower bound for `min_operations`: if it returns `r` on input `k` with
    `1 ≤ k.val ≤ 100000`, then for the greatest sqrt floor `s` of `k`,
    `r.val ≥ 2 * s - 2`. -/
theorem min_operations_lower_bound (k : Aeneas.Std.I64) (hk1 : 1 ≤ k.val)
    (hk2 : k.val ≤ 100000) (r : Aeneas.Std.I64)
    (hr : Aegis.MinOperations.min_operations k = Result.ok r) (s : ℤ)
    (hs : 0 ≤ s) (hsk : s * s ≤ k.val) :
    2 * s - 2 ≤ r.val := by
  unfold Aegis.MinOperations.min_operations at hr
  -- first bind: k - 1
  obtain ⟨best, hbest_eq, hbest_val⟩ := sub_one_val k hk1
  rw [hbest_eq] at hr
  simp only [bind_ok] at hr
  -- now hr : min_operations_loop k best 1#i64 = ok r
  have hx1 : (1 : ℤ) ≤ (1#i64 : Aeneas.Std.I64).val := by
    show (1 : ℤ) ≤ 1; rfl
  -- initial invariant: 2s-2 ≤ best.val
  have hbest_inv : 2 * s - 2 ≤ best.val := by
    rw [hbest_val]
    -- best.val = k.val - 1 ≥ s² - 1 ≥ 2s - 2
    nlinarith [sq_nonneg (s - 1), hsk, hs]
  exact min_operations_loop_correct s hs (k.val - (1#i64 : Aeneas.Std.I64).val + 1).toNat
    k best (1#i64 : Aeneas.Std.I64) r hk2 (le_refl _) hx1 hbest_inv hsk hr

end AegisSpec.MinOperations

end -- Aegis.MinOperations.Dev.Ring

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
    obtain ⟨hs0, hsk, _⟩ := hs
    exact AegisSpec.MinOperations.min_operations_lower_bound k hk1 hk2 r hr s hs0 hsk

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
