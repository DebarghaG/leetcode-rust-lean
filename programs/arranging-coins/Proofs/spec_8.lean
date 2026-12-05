import Aegis.ArrangeCoins.Code.Funs

/-
Proof of `spec_8` (arranging-coins).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.ArrangeCoins.Loop.Characterization

/-!
# Characterization of `arrange_coins_loop`

We prove that the loop computes the unique `r ≥ rows` with
`T r ≤ T rows + remaining < T (r+1)`, where `T k = k*(k+1)/2`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.ArrangeCoins

namespace Aeneas.ArrangeCoins.Loop

/-- Triangular-number-like function `T k = k*(k+1)/2`. -/
def T (k : Int) : Int := k * (k + 1) / 2

/-- The scalar literal `1#i64` has value `1`. -/
theorem add_one_val (rows : Std.I64)
    (hmin : -(2^63) ≤ rows.val + 1) (hmax : rows.val + 1 ≤ 2^63 - 1)
    (v : Std.I64) (hv : v.val = rows.val + 1) :
    (rows + (1#i64 : Std.IScalar Std.IScalarTy.I64) : Std.Result (Std.IScalar Std.IScalarTy.I64)) =
      ok v := by
  have hmin' : IScalar.cMin Std.IScalarTy.I64 = -9223372036854775808 := by
    unfold IScalar.cMin IScalar.rMin; rfl
  have hmax' : IScalar.cMax Std.IScalarTy.I64 = 9223372036854775807 := by
    unfold IScalar.cMax IScalar.rMax; rfl
  rw [show (rows + (1#i64 : Std.IScalar Std.IScalarTy.I64)) = Aeneas.Std.IScalar.add rows (1#i64) from rfl,
    Aeneas.Std.IScalar.add]
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : IScalar.cMin Std.IScalarTy.I64 ≤ rows.val + 1 ∧ rows.val + 1 ≤ IScalar.cMax Std.IScalarTy.I64 := by
    rw [hmin', hmax']; constructor <;> omega
  have hcoe : ((1#i64 : Std.IScalar Std.IScalarTy.I64) : ℤ) = 1 := by
    show (Std.I64.ofInt (1:ℤ) _).val = 1
    simp [IScalar.ofInt_val_eq]
  have hb2 : IScalar.check_bounds Std.IScalarTy.I64 ((rows : ℤ) + ((1#i64 : Std.IScalar Std.IScalarTy.I64) : ℤ)) = true := by
    unfold IScalar.check_bounds
    rw [decide_eq_true_eq]
    simp only [Std.IScalarTy.numBits, hcoe]
    obtain ⟨h1, h2⟩ := hb
    constructor <;> omega
  rw [dif_pos hb2, Aeneas.Std.Result.ofOption]
  rw [Result.ok.injEq]
  apply IScalar.val_eq_imp
  rw [IScalar.ofInt_val_eq, hv, hcoe]

/-- `2 * T k = k * (k + 1)`, avoiding integer division. -/
theorem two_mul_T (k : Int) : 2 * T k = k * (k + 1) := by
  unfold T
  obtain ⟨c, hc⟩ := Int.even_mul_succ_self k
  omega

/-- `T (a+1) = T a + (a + 1)`. -/
theorem T_succ (a : Int) : T (a + 1) = T a + (a + 1) := by
  have h1 := two_mul_T (a + 1)
  have h2 := two_mul_T a
  have : (a + 1) * ((a + 1) + 1) = a * (a + 1) + 2 * (a + 1) := by ring
  omega

/-- `T` is monotone for nonnegative arguments. -/
theorem T_mono {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : T a ≤ T b := by
  have h1 := two_mul_T a
  have h2 := two_mul_T b
  nlinarith [h1, h2, mul_nonneg (sub_nonneg.mpr hab) (by omega : (0:ℤ) ≤ b + a + 1)]

theorem T_unique {a b m : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1a : T a ≤ m) (h2a : m < T (a + 1))
    (h1b : T b ≤ m) (h2b : m < T (b + 1)) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exfalso
    have : T (a + 1) ≤ T b := T_mono (by omega) (by omega)
    omega
  · exact h
  · exfalso
    have : T (b + 1) ≤ T a := T_mono (by omega) (by omega)
    omega

/-- If `T a ≤ 2^63 - 1` then `a ≤ 2^63 - 2`, for nonnegative `a`. -/
theorem T_small_imp (a : Int) (ha : 0 ≤ a) (h : T a ≤ 2^63 - 1) : a ≤ 2^63 - 2 := by
  by_contra hcon
  push_neg at hcon
  have hge : (2^63 - 1 : Int) ≤ a := by omega
  have := T_mono (by norm_num : (0:ℤ) ≤ 2^63 - 1) hge
  have hbig : T (2^63 - 1) > 2^63 - 1 := by
    have h2 := two_mul_T (2^63 - 1)
    have : (2^63 - 1 : Int) * ((2^63 - 1) + 1) = (2^63 - 1) * 2^63 := by ring
    omega
  omega

/-- Lower bound on the value of an `Std.I64`. -/
theorem i64_rMin (rows : Std.I64) : -(2^63) ≤ rows.val := by
  have hv : rows.bv.toInt = (rows.val : Int) := Aeneas.Std.IScalar.bv_toInt_eq rows
  have h := BitVec.le_toInt rows.bv
  simp only [show (64 - 1 : ℕ) = 63 from rfl] at h
  omega

/-- Upper bound on the value of an `Std.I64`. -/
theorem i64_rMax (rows : Std.I64) : rows.val ≤ 2^63 - 1 := by
  have hv : rows.bv.toInt = (rows.val : Int) := Aeneas.Std.IScalar.bv_toInt_eq rows
  have h : rows.bv.toInt < 2 ^ (64 - 1) := BitVec.toInt_lt
  simp only [show (64 - 1 : ℕ) = 63 from rfl] at h
  omega

/-- The value of `rows + 1#i64` as an `Std.I64`. -/
def nextRow' (rows : Std.I64) (h : rows.val ≤ 2^63 - 2) : Std.I64 :=
  Std.I64.ofInt (rows.val + 1) (by
    have hmin' : IScalar.cMin Std.IScalarTy.I64 = -9223372036854775808 := by
      unfold IScalar.cMin IScalar.rMin; rfl
    have hmax' : IScalar.cMax Std.IScalarTy.I64 = 9223372036854775807 := by
      unfold IScalar.cMax IScalar.rMax; rfl
    rw [hmin', hmax']
    have hlo := i64_rMin rows
    have hhi := i64_rMax rows
    omega)

theorem nextRow'_val (rows : Std.I64) (h : rows.val ≤ 2^63 - 2) :
    (nextRow' rows h).val = rows.val + 1 := by
  rw [nextRow']; simp [IScalar.ofInt_val_eq]

/-- The value of scalar subtraction `remaining - (rows+1)` as an `Std.I64`. -/
def subRow (rows remaining : Std.I64)
    (hsub_min : -(2^63) ≤ remaining.val - (rows.val + 1))
    (hsub_max : remaining.val - (rows.val + 1) ≤ 2^63 - 1) : Std.I64 :=
  Std.I64.ofInt (remaining.val - (rows.val + 1)) (by
    have hmin' : IScalar.cMin Std.IScalarTy.I64 = -9223372036854775808 := by
      unfold IScalar.cMin IScalar.rMin; rfl
    have hmax' : IScalar.cMax Std.IScalarTy.I64 = 9223372036854775807 := by
      unfold IScalar.cMax IScalar.rMax; rfl
    rw [hmin', hmax']; exact ⟨by omega, by omega⟩)

theorem subRow_val (rows remaining : Std.I64)
    (hsub_min : -(2^63) ≤ remaining.val - (rows.val + 1))
    (hsub_max : remaining.val - (rows.val + 1) ≤ 2^63 - 1) :
    (subRow rows remaining hsub_min hsub_max).val = remaining.val - (rows.val + 1) := by
  rw [subRow]; simp [IScalar.ofInt_val_eq]

/-- The scalar subtraction in the Result monad yields `subRow`. -/
theorem sub_eq_subRow (rows remaining : Std.I64) (hrlt : rows.val ≤ 2^63 - 2)
    (hsub_min : -(2^63) ≤ remaining.val - (rows.val + 1))
    (hsub_max : remaining.val - (rows.val + 1) ≤ 2^63 - 1) :
    (remaining - (nextRow' rows hrlt) : Std.Result (Std.IScalar Std.IScalarTy.I64)) =
      ok (subRow rows remaining hsub_min hsub_max) := by
  rw [show (remaining - (nextRow' rows hrlt) : Std.Result (Std.IScalar Std.IScalarTy.I64))
      = Aeneas.Std.IScalar.sub remaining (nextRow' rows hrlt) from rfl,
    Aeneas.Std.IScalar.sub]
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hcoe : ((nextRow' rows hrlt) : ℤ) = (rows.val + 1) := by
    rw [nextRow'_val]
  have hb2 : IScalar.check_bounds Std.IScalarTy.I64
      (((remaining : ℤ) - ((nextRow' rows hrlt) : ℤ))) = true := by
    unfold IScalar.check_bounds
    rw [decide_eq_true_eq]
    simp only [Std.IScalarTy.numBits, hcoe]
    constructor <;> omega
  rw [dif_pos hb2, Aeneas.Std.Result.ofOption]
  rw [Result.ok.injEq]
  apply IScalar.val_eq_imp
  rw [IScalar.ofInt_val_eq, subRow_val, hcoe]

/-- One iteration of the loop. The recursive arguments are given by their values. -/
theorem loop_step (rows remaining : Std.I64) (hrlt : rows.val ≤ 2^63 - 2)
    (hsub_min : -(2^63) ≤ remaining.val - (rows.val + 1))
    (hsub_max : remaining.val - (rows.val + 1) ≤ 2^63 - 1) :
    arrange_coins_loop rows remaining =
      (if remaining.val < (rows.val + 1) then ok rows
       else arrange_coins_loop (nextRow' rows hrlt)
          (subRow rows remaining hsub_min hsub_max)) := by
  rw [arrange_coins_loop.eq_def, Aeneas.Std.loop]
  simp only [arrange_coins_loop.body]
  have hlo := i64_rMin rows
  have hhi := i64_rMax rows
  have hmin : -(2^63) ≤ rows.val + 1 := by omega
  have hmax : rows.val + 1 ≤ 2^63 - 1 := by omega
  rw [show ((rows + (1#i64 : Std.IScalar Std.IScalarTy.I64)) : Std.Result (Std.IScalar Std.IScalarTy.I64))
      = (ok (nextRow' rows hrlt) : Std.Result (Std.I64)) from
      add_one_val rows hmin hmax (nextRow' rows hrlt) (nextRow'_val rows hrlt)]
  simp only [Aeneas.Std.bind_ok]
  have hcond : (nextRow' rows hrlt ≤ remaining) ↔ ¬ (remaining.val < (rows.val + 1)) := by
    rw [IScalar.le_equiv, nextRow'_val]
    omega
  by_cases hc : nextRow' rows hrlt ≤ remaining
  · -- recurse
    have hcR : ¬ (remaining.val < (rows.val + 1)) := hcond.mp hc
    simp only [hc, hcR, if_true, if_false]
    rw [sub_eq_subRow rows remaining hrlt hsub_min hsub_max]
    simp only [Aeneas.Std.bind_ok]
    rfl
  · -- terminate
    have hcL : remaining.val < (rows.val + 1) := by by_contra h; exact hc (hcond.mpr h)
    simp only [hc, hcL, if_true, if_false]
    simp only [Aeneas.Std.bind_ok]

/-- Characterization of the loop by strong induction on `remaining`. -/
theorem loop_charm (rows remaining : Std.I64)
    (hr : 0 ≤ rows.val) (hrlt : rows.val ≤ 2^63 - 2)
    (hm : 0 ≤ remaining.val)
    (hsub_min : -(2^63) ≤ remaining.val - (rows.val + 1))
    (hsub_max : remaining.val - (rows.val + 1) ≤ 2^63 - 1)
    (hC : T rows.val + remaining.val ≤ 2^63 - 1) :
    ∃ r : Std.I64, arrange_coins_loop rows remaining = ok r ∧
      0 ≤ r.val ∧ rows.val ≤ r.val ∧
      T r.val ≤ T rows.val + remaining.val ∧
      T (r.val + 1) > T rows.val + remaining.val := by
  have hlo := i64_rMin rows
  have hhi := i64_rMax rows
  have hm_lo := i64_rMin remaining
  have hm_hi := i64_rMax remaining
  -- strong induction on the natural value of `remaining.val`
  suffices H : ∀ m : ℕ, ∀ rows remaining : Std.I64,
      0 ≤ rows.val → rows.val ≤ 2^63 - 2 → 0 ≤ remaining.val →
      remaining.val.toNat = m →
      -(2^63) ≤ remaining.val - (rows.val + 1) →
      remaining.val - (rows.val + 1) ≤ 2^63 - 1 →
      T rows.val + remaining.val ≤ 2^63 - 1 →
      ∃ r : Std.I64, arrange_coins_loop rows remaining = ok r ∧
        0 ≤ r.val ∧ rows.val ≤ r.val ∧
        T r.val ≤ T rows.val + remaining.val ∧
        T (r.val + 1) > T rows.val + remaining.val by
    exact H remaining.val.toNat rows remaining hr hrlt hm rfl hsub_min hsub_max hC
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro rows remaining hr hrlt hm hm_eq hsub_min hsub_max hC
    subst hm_eq
    -- apply one loop step
    rw [loop_step rows remaining hrlt hsub_min hsub_max]
    by_cases hterm : remaining.val < (rows.val + 1)
    · -- terminate immediately
      refine ⟨rows, by simp [hterm], hr, le_refl _, ?_, ?_⟩
      · nlinarith [hm]
      · rw [T_succ]; omega
    · -- recurse: rows increases by 1, remaining decreases by (rows+1)
      push_neg at hterm
      -- `rows.val ≤ 2^63 - 3` because otherwise `T rows.val` exceeds the invariant bound
      have hrows3 : rows.val ≤ 2^63 - 3 := by
        by_contra hcon
        push_neg at hcon
        have := T_mono (by norm_num : (0:ℤ) ≤ 2^63 - 2) (by omega : (2^63 - 2 : Int) ≤ rows.val)
        have hbig : T (2^63 - 2) > 2^63 - 1 := by
          have h2 := two_mul_T (2^63 - 2)
          have he : (2^63 - 2 : Int) * ((2^63 - 2) + 1) = (2^63 - 2) * (2^63 - 1) := by ring
          omega
        omega
      -- new state values
      have hr1_val : (nextRow' rows hrlt).val = rows.val + 1 := nextRow'_val rows hrlt
      have hr1_min : 0 ≤ (nextRow' rows hrlt).val := by rw [hr1_val]; omega
      have hr1_bound : (nextRow' rows hrlt).val ≤ 2^63 - 2 := by rw [hr1_val]; omega
      have rem1_val : (subRow rows remaining hsub_min hsub_max).val
          = remaining.val - (rows.val + 1) := subRow_val rows remaining hsub_min hsub_max
      have hrem1_nonneg : 0 ≤ (subRow rows remaining hsub_min hsub_max).val := by
        rw [rem1_val]; omega
      have hrem1_lt : (subRow rows remaining hsub_min hsub_max).val.toNat < remaining.val.toNat := by
        rw [rem1_val]; omega
      -- invariant preserved
      have hC1 : T (nextRow' rows hrlt).val + (subRow rows remaining hsub_min hsub_max).val
          ≤ 2^63 - 1 := by
        rw [hr1_val, rem1_val, T_succ]; omega
      -- sub bounds for the new state
      have hs1_min : -(2^63) ≤ (subRow rows remaining hsub_min hsub_max).val
          - ((nextRow' rows hrlt).val + 1) := by rw [hr1_val, rem1_val]; omega
      have hs1_max : (subRow rows remaining hsub_min hsub_max).val
          - ((nextRow' rows hrlt).val + 1) ≤ 2^63 - 1 := by rw [hr1_val, rem1_val]; omega
      -- apply IH to the new state
      obtain ⟨r, hr_eq, hr0, hrge, hrle, hrgt⟩ :=
        IH (subRow rows remaining hsub_min hsub_max).val.toNat hrem1_lt
          (nextRow' rows hrlt) (subRow rows remaining hsub_min hsub_max)
          hr1_min hr1_bound hrem1_nonneg rfl hs1_min hs1_max hC1
      refine ⟨r, ?_, hr0, ?_, ?_, ?_⟩
      · -- the loop on the original state reduces to the loop on the new state
        have : (if remaining.val < (rows.val + 1) then ok rows
            else arrange_coins_loop (nextRow' rows hrlt)
              (subRow rows remaining hsub_min hsub_max))
            = arrange_coins_loop (nextRow' rows hrlt)
              (subRow rows remaining hsub_min hsub_max) := by
          rw [if_neg (by omega)]
        rw [this, hr_eq]
      · omega
      · -- T r.val ≤ T rows.val + remaining.val
        have key : T (nextRow' rows hrlt).val + (subRow rows remaining hsub_min hsub_max).val
            = T rows.val + remaining.val := by rw [hr1_val, rem1_val, T_succ]; ring
        omega
      · have key : T (nextRow' rows hrlt).val + (subRow rows remaining hsub_min hsub_max).val
            = T rows.val + remaining.val := by rw [hr1_val, rem1_val, T_succ]; ring
        omega

end Aeneas.ArrangeCoins.Loop

end -- Aegis.ArrangeCoins.Loop.Characterization

/-!
# Specifications of `Aegis.ArrangeCoins.arrange_coins`

LeetCode problem `arranging-coins`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.ArrangeCoins (arrange_coins)

namespace AegisSpec.ArrangeCoins

def T (k : Int) : Int := k * (k + 1) / 2

def IsTriangular (m : Int) : Prop := ∃ k : Int, 1 ≤ k ∧ m = T k

def succ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) : Std.I64 :=
  Std.I64.ofInt (n.val + 1) (by
    simp [Aeneas.Std.IScalar.cMin, Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin,
      Aeneas.Std.IScalar.rMax, Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax]
    omega)

@[simp]
theorem succ_val (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) :
    (succ n h1 h2).val = n.val + 1 := by
  rw [succ]
  simp only [Aeneas.Std.I64.ofInt, Aeneas.Std.IScalar.ofInt, Aeneas.Std.IScalar.val,
    Aeneas.Std.IScalar.ofIntCore_bv, BitVec.toInt_ofInt, Aeneas.Std.IScalarTy.numBits]
  have hv : n.bv.toInt = (n.val : Int) := Aeneas.Std.IScalar.bv_toInt_eq n
  have h3 : n.bv.toInt + 1 < 2 ^ 63 := by omega
  have h4 : -(2 ^ 63) ≤ n.bv.toInt + 1 := by omega
  exact
    Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds' 64 (n.bv.toInt + 1) (by norm_num)
      (by simpa using h4) (by simpa using h3)

/-- Let T(k) = k(k+1)/2 for integer k >= 0. The function returns a result r and r is the unique integer such that r >= 0, T(r) <= n, and n < T(r+1). Equivalently, r is the number of complete rows in the staircase built with n coins, where row i contains i coins for each complete row i.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_1 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) :
    ∃ r : Std.I64, arrange_coins n = ok r ∧ 0 ≤ r.val ∧ T r.val ≤ n.val ∧
      n.val < T (r.val + 1) ∧
      ∀ r' : Int, 0 ≤ r' → T r' ≤ n.val → n.val < T (r' + 1) → r' = r.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647), ∃ r : Std.I64, arrange_coins n = ok r ∧ 0 ≤ r.val ∧ T r.val ≤ n.val ∧
      n.val < T (r.val + 1) ∧
      ∀ r' : Int, 0 ≤ r' → T r' ≤ n.val → n.val < T (r' + 1) → r' = r.val) := by
  sorry

/-- For every such n, the function returns some result r; it does not fail, panic, or overflow.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_2 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) :
    ∃ r : Std.I64, arrange_coins n = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647), ∃ r : Std.I64, arrange_coins n = ok r) := by
  sorry

/-- Whenever the function returns a result r, we have 1 <= r.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_3 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    1 ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r), 1 ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, we have r <= n.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_4 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    r.val ≤ n.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r), r.val ≤ n.val) := by
  sorry

/-- Whenever the function returns a result r, we have r <= 65535.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_5 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    r.val ≤ 65535 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r), r.val ≤ 65535) := by
  sorry

/-- The function returns the result r = 1.
  Preconditions: n = 1. -/
theorem spec_6 (n : Std.I64) (h : n.val = 1) :
    ∃ r : Std.I64, arrange_coins n = ok r ∧ r.val = 1 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (n : Std.I64) (h : n.val = 1), ∃ r : Std.I64, arrange_coins n = ok r ∧ r.val = 1) := by
  sorry

/-- The function returns the result r = 65535.
  Preconditions: n = 2147483647. -/
theorem spec_7 (n : Std.I64) (h : n.val = 2147483647) :
    ∃ r : Std.I64, arrange_coins n = ok r ∧ r.val = 65535 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (n : Std.I64) (h : n.val = 2147483647), ∃ r : Std.I64, arrange_coins n = ok r ∧ r.val = 65535) := by
  sorry

/-- Let T(k) = k(k+1)/2. For every integer k with 2 <= k <= 65535, if n = T(k), then whenever the function returns a result r, we have r = k.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_8 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    r.val = k := by
  open Aeneas.ArrangeCoins.Loop in
  -- bounds on n
  have hn_lo : (1:ℤ) ≤ n.val := h1
  have hn_hi : n.val ≤ 2^63 - 1 := by
    have : (2147483647 : ℤ) ≤ 2^63 - 1 := by norm_num
    omega
  have h0val : (0#i64 : Std.I64).val = 0 := by
    show (Std.I64.ofInt (0:ℤ) _).val = 0
    simp [Aeneas.Std.IScalar.ofInt_val_eq]
  -- apply the loop characterization with rows = 0, remaining = n
  have key := Aeneas.ArrangeCoins.Loop.loop_charm (0#i64 : Std.I64) n
    (by rw [h0val]) (by rw [h0val]; norm_num) (by omega)
    (by rw [h0val]; omega) (by rw [h0val]; omega)
    (by rw [h0val]; simp [Aeneas.ArrangeCoins.Loop.T]; omega)
  obtain ⟨r', hr'_eq, hr'_0, hr'_ge, hr'_le, hr'_gt⟩ := key
  -- arrange_coins reduces to the loop
  have harr : arrange_coins n = ok r' := hr'_eq
  rw [harr] at hr
  -- uniqueness of the ok result
  have hrr : r' = r := Result.ok.injEq.mp hr
  subst r'
  -- now use T_unique to conclude r.val = k
  have hT0 : Aeneas.ArrangeCoins.Loop.T (0#i64 : Std.I64).val = 0 := by
    rw [h0val]; rfl
  have h1a : Aeneas.ArrangeCoins.Loop.T r.val ≤ n.val := by
    have := hr'_le; rw [hT0] at this; simpa using this
  have h2a : n.val < Aeneas.ArrangeCoins.Loop.T (r.val + 1) := by
    have := hr'_gt; rw [hT0] at this; simpa using this
  have hnk : n.val = Aeneas.ArrangeCoins.Loop.T k := hn
  have h1b : Aeneas.ArrangeCoins.Loop.T k ≤ n.val := by omega
  have h2b : n.val < Aeneas.ArrangeCoins.Loop.T (k + 1) := by
    have hsucc := Aeneas.ArrangeCoins.Loop.T_succ k
    rw [hsucc, hnk]; omega
  have hres := Aeneas.ArrangeCoins.Loop.T_unique
    (by omega : (0:ℤ) ≤ r.val) (by omega : (0:ℤ) ≤ k)
    h1a h2a h1b h2b
  exact hres

theorem spec_8_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k) (r : Std.I64)
    (hr : arrange_coins n = ok r), r.val = k) := by
  sorry

/-- Let T(k) = k(k+1)/2. For every integer k with 2 <= k <= 65535, if n = T(k) - 1, then whenever the function returns a result r, we have r = k - 1.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_9 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k - 1) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    r.val = k - 1 := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k - 1) (r : Std.I64)
    (hr : arrange_coins n = ok r), r.val = k - 1) := by
  sorry

/-- Let T(k) = k(k+1)/2. For every integer k with 2 <= k <= 65535, if n = T(k) + 1, then whenever the function returns a result r, we have r = k.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_10 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k + 1) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    r.val = k := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k + 1) (r : Std.I64)
    (hr : arrange_coins n = ok r), r.val = k) := by
  sorry

/-- Let T(k) = k(k+1)/2. Whenever the function returns a result r, let m = n - T(r). Then 0 <= m <= r; m is exactly the number of coins left after r complete rows, and these m coins form the next incomplete row if m > 0, or no incomplete row exists if m = 0.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_11 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    0 ≤ n.val - T r.val ∧ n.val - T r.val ≤ r.val := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r), 0 ≤ n.val - T r.val ∧ n.val - T r.val ≤ r.val) := by
  sorry

/-- Whenever arrange_coins(n1) returns r1 and arrange_coins(n2) returns r2, we have r1 <= r2.
  Preconditions: n1 and n2 are integers with 1 <= n1 <= n2 <= 2147483647. -/
theorem spec_12 (n1 n2 : Std.I64) (h1 : 1 ≤ n1.val) (h12 : n1.val ≤ n2.val)
    (h2 : n2.val ≤ 2147483647) (r1 r2 : Std.I64) (hr1 : arrange_coins n1 = ok r1)
    (hr2 : arrange_coins n2 = ok r2) :
    r1.val ≤ r2.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (n1 n2 : Std.I64) (h1 : 1 ≤ n1.val) (h12 : n1.val ≤ n2.val)
    (h2 : n2.val ≤ 2147483647) (r1 r2 : Std.I64) (hr1 : arrange_coins n1 = ok r1)
    (hr2 : arrange_coins n2 = ok r2), r1.val ≤ r2.val) := by
  sorry

/-- Whenever arrange_coins(n) returns r and arrange_coins(n+1) returns s, the difference s - r is either 0 or 1.
  Preconditions: The value of n is an integer with 1 <= n < 2147483647. -/
theorem spec_13 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) (r s : Std.I64)
    (hr : arrange_coins n = ok r) (hs : arrange_coins (succ n h1 h2) = ok s) :
    s.val - r.val = 0 ∨ s.val - r.val = 1 := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) (r s : Std.I64)
    (hr : arrange_coins n = ok r) (hs : arrange_coins (succ n h1 h2) = ok s), s.val - r.val = 0 ∨ s.val - r.val = 1) := by
  sorry

/-- Let T(k) = k(k+1)/2. Whenever arrange_coins(n) returns r and arrange_coins(n+1) returns s, we have s = r + 1 if and only if n + 1 = T(k) for some integer k >= 1; otherwise s = r.
  Preconditions: The value of n is an integer with 1 <= n < 2147483647. -/
theorem spec_14 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) (r s : Std.I64)
    (hr : arrange_coins n = ok r) (hs : arrange_coins (succ n h1 h2) = ok s) :
    (s.val = r.val + 1 ↔ IsTriangular (n.val + 1)) ∧
      (¬ IsTriangular (n.val + 1) → s.val = r.val) := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) (r s : Std.I64)
    (hr : arrange_coins n = ok r) (hs : arrange_coins (succ n h1 h2) = ok s), (s.val = r.val + 1 ↔ IsTriangular (n.val + 1)) ∧
      (¬ IsTriangular (n.val + 1) → s.val = r.val)) := by
  sorry

/-- Let T(k) = k(k+1)/2. Whenever the function returns a result r, for every integer k with r < k <= 65536, we have T(k) > n.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_15 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) (k : Int) (hk1 : r.val < k) (hk2 : k ≤ 65536) :
    T k > n.val := by
  sorry

theorem spec_15_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) (k : Int) (hk1 : r.val < k) (hk2 : k ≤ 65536), T k > n.val) := by
  sorry

end AegisSpec.ArrangeCoins
