import Aegis.FlowerGame.Code.Funs

/-
Proof of `spec_3` (alice-and-bob-playing-flower-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.FlowerGame.flower_game`

LeetCode problem `alice-and-bob-playing-flower-game`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.FlowerGame

namespace AegisSpec.FlowerGame

def intOneTo (n : ℤ) : Finset ℤ :=
  (Finset.range n.toNat).image (fun k : ℕ => (k : ℤ) + 1)

def oddPairs (n m : ℤ) : Finset (ℤ × ℤ) :=
  ((intOneTo n) ×ˢ (intOneTo m)).filter (fun p => Odd (p.1 + p.2))

def countOddPairs (n m : ℤ) : ℕ := (oddPairs n m).card

def intToI64 (x : ℤ) (h0 : 0 ≤ x) (hle : x ≤ 100000) : Aeneas.Std.I64 :=
  Aeneas.Std.IScalar.ofInt x (by
    have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2 ^ 63) := by
      decide
    have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by
      decide
    omega)

/-- Let C be the number of ordered pairs (x, y) of integers such that 1 <= x <= n, 1 <= y <= m, and x + y is odd. The function returns a result r and r = C.
  Preconditions: n and m are the integer values of the parameters, with 1 <= n <= 100000 and 1 <= m <= 100000. -/
theorem spec_1 (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000) :
    ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ r.val = (countOddPairs n.val m.val : ℤ) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000), ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ r.val = (countOddPairs n.val m.val : ℤ)) := by
  sorry

/-- The function returns a result r; it does not fail (no overflow, out-of-bounds access, panic, or other error) for any inputs satisfying the preconditions.
  Preconditions: n and m are the integer values of the parameters, with 1 <= n <= 100000 and 1 <= m <= 100000. -/
theorem spec_2 (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000) :
    ∃ r : Aeneas.Std.I64, flower_game n m = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000), ∃ r : Aeneas.Std.I64, flower_game n m = ok r) := by
  sorry

open Aeneas.Std in
/-- If an integer is within the bounds of the I64 scalar type, `tryMk` returns `ok` of that value. -/
private theorem tryMk_eq_ok_of_bounds (x : ℤ)
    (h : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ x ∧ x ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x =
      ok (Aeneas.Std.IScalar.ofInt x h) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    obtain ⟨h1, h2⟩ := h
    have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2 ^ 63) := by decide
    have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
    rw [hmin] at h1
    rw [hmax] at h2
    simp only [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]
    rw [decide_eq_true_eq]
    omega
  simp only [hb, dif_pos]
  rfl

/-- The function returns a result r and r = floor((n * m) / 2), where floor denotes integer division by 2 with the remainder discarded.
  Preconditions: n and m are the integer values of the parameters, with 1 <= n <= 100000 and 1 <= m <= 100000. -/
theorem spec_3 (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000) :
    ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ r.val = n.val * m.val / 2 := by
  have hn0 : (0:ℤ) ≤ n.val := by omega
  have hm0 : (0:ℤ) ≤ m.val := by omega
  have hprod_nonneg : (0:ℤ) ≤ n.val * m.val := by positivity
  have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2 ^ 63) := by decide
  have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
  have hbound : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ n.val * m.val / 2 ∧
      n.val * m.val / 2 ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 := by
    rw [hmin, hmax]
    constructor
    · have : (0:ℤ) ≤ n.val * m.val / 2 := by positivity
      nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) 63]
    · have hle : n.val * m.val ≤ 100000 * 100000 := by nlinarith
      omega
  -- the product element
  set p : Aeneas.Std.I64 := Aeneas.Std.IScalar.ofInt (n.val * m.val)
    ⟨by rw [hmin]; nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) 63],
      by rw [hmax]; nlinarith⟩ with hp
  have hpval : p.val = n.val * m.val := Aeneas.Std.IScalar.ofInt_val_eq _
  refine ⟨Aeneas.Std.IScalar.ofInt (n.val * m.val / 2) hbound, ?_, ?_⟩
  · -- compute flower_game
    unfold flower_game
    have hmul : n * m = ok p := by
      show Aeneas.Std.IScalar.mul n m = _
      unfold Aeneas.Std.IScalar.mul
      exact tryMk_eq_ok_of_bounds (n.val * m.val)
        ⟨by rw [hmin]; nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) 63],
          by rw [hmax]; nlinarith⟩
    rw [hmul]
    simp only [bind_ok]
    show Aeneas.Std.IScalar.div p (2#i64) = _
    have hdval : (2#i64 : Aeneas.Std.I64).val = 2 := by decide
    have hpv : p.val = n.val * m.val := hpval
    unfold Aeneas.Std.IScalar.div
    have hne : ((2#i64 : Aeneas.Std.I64).val != 0) = true := by rw [hdval]; decide
    rw [if_pos hne]
    have hcond : ¬(decide (p.val = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64) &&
        decide ((2#i64 : Aeneas.Std.I64).val = -1)) = true := by
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      intro hc
      have : ((2#i64 : Aeneas.Std.I64).val = -1) := hc.2
      rw [hdval] at this
      exact absurd this (by decide)
    rw [if_pos hcond]
    congr 1
    apply Aeneas.Std.IScalar.val_eq_imp
    rw [Aeneas.Std.IScalar.ofInt_val_eq]
    simp only [Aeneas.Std.IScalar.val]
    rw [BitVec.toInt_sdiv]
    have hpint : p.bv.toInt = n.val * m.val := hpval
    have hdint : (2#i64 : Aeneas.Std.I64).bv.toInt = 2 := by decide
    rw [hpint, hdint]
    show ((n.val * m.val).tdiv 2).bmod (2 ^ 64) = n.val * m.val / 2
    have hdiv : (n.val * m.val).tdiv 2 = n.val * m.val / 2 :=
      Int.tdiv_eq_ediv_of_nonneg hprod_nonneg
    rw [hdiv]
    have hle : n.val * m.val ≤ 100000 * 100000 := by nlinarith
    have h2x1 : (n.val * m.val / 2) * 2 < (2 ^ 64 : ℤ) := by
      have : n.val * m.val / 2 * 2 ≤ n.val * m.val := by omega
      nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) 64]
    have h2x2 : -(2 ^ 64 : ℤ) ≤ (n.val * m.val / 2) * 2 := by
      have : 0 ≤ n.val * m.val / 2 := by positivity
      nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) 64]
    rw [Int.bmod_eq_of_le_mul_two h2x2 h2x1]
  · show (Aeneas.Std.IScalar.ofInt (n.val * m.val / 2) hbound).val = n.val * m.val / 2
    exact Aeneas.Std.IScalar.ofInt_val_eq _

theorem spec_3_neg :
    ¬ (∀ (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000), ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ r.val = n.val * m.val / 2) := by
  sorry

/-- The function returns a result r and 0 <= r <= floor((n * m) / 2), where floor denotes integer division by 2 with the remainder discarded.
  Preconditions: n and m are the integer values of the parameters, with 1 <= n <= 100000 and 1 <= m <= 100000. -/
theorem spec_4 (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000) :
    ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ 0 ≤ r.val ∧ r.val ≤ n.val * m.val / 2 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000), ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ 0 ≤ r.val ∧ r.val ≤ n.val * m.val / 2) := by
  sorry

/-- Whenever the call flower_game(n, m) returns r and the call flower_game(m, n) returns s, we have r = s.
  Preconditions: n and m are the integer values of the parameters, with 1 <= n <= 100000 and 1 <= m <= 100000. -/
theorem spec_5 (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000) :
    ∀ r s : Aeneas.Std.I64,
      flower_game n m = ok r → flower_game m n = ok s → r.val = s.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000), ∀ r s : Aeneas.Std.I64,
      flower_game n m = ok r → flower_game m n = ok s → r.val = s.val) := by
  sorry

/-- The function returns a result r, and r = 0 if and only if n = 1 and m = 1.
  Preconditions: n and m are the integer values of the parameters, with 1 <= n <= 100000 and 1 <= m <= 100000. -/
theorem spec_6 (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000) :
    ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ (r.val = 0 ↔ n.val = 1 ∧ m.val = 1) := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000), ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ (r.val = 0 ↔ n.val = 1 ∧ m.val = 1)) := by
  sorry

/-- The function returns a result r and r = floor(m / 2), where floor denotes integer division by 2 with the remainder discarded.
  Preconditions: 1 <= m <= 100000 and n = 1. -/
theorem spec_7 (n m : Aeneas.Std.I64)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000)
    (hn : n.val = 1) :
    ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ r.val = m.val / 2 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (n m : Aeneas.Std.I64)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000)
    (hn : n.val = 1), ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ r.val = m.val / 2) := by
  sorry

/-- The function returns a result r and r = floor(n / 2), where floor denotes integer division by 2 with the remainder discarded.
  Preconditions: 1 <= n <= 100000 and m = 1. -/
theorem spec_8 (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm : m.val = 1) :
    ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ r.val = n.val / 2 := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm : m.val = 1), ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ r.val = n.val / 2) := by
  sorry

/-- The function returns a result r and r = (n * m) / 2, with exact integer division.
  Preconditions: 1 <= n <= 100000, 1 <= m <= 100000, n is even, and m is even. -/
theorem spec_9 (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000)
    (hnEven : Even n.val) (hmEven : Even m.val) :
    ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ r.val = n.val * m.val / 2 := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000)
    (hnEven : Even n.val) (hmEven : Even m.val), ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ r.val = n.val * m.val / 2) := by
  sorry

/-- The function returns a result r and r = (n * m - 1) / 2, with exact integer division.
  Preconditions: 1 <= n <= 100000, 1 <= m <= 100000, n is odd, and m is odd. -/
theorem spec_10 (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000)
    (hnOdd : Odd n.val) (hmOdd : Odd m.val) :
    ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ r.val = (n.val * m.val - 1) / 2 := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000)
    (hnOdd : Odd n.val) (hmOdd : Odd m.val), ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ r.val = (n.val * m.val - 1) / 2) := by
  sorry

/-- Whenever flower_game(n, m) returns r and flower_game(n + 2, m) returns s, we have s = r + m.
  Preconditions: 1 <= n <= 99998 and 1 <= m <= 100000. -/
theorem spec_11 (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 99998)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000) :
    ∀ r s : Aeneas.Std.I64,
      flower_game n m = ok r →
      flower_game (intToI64 (n.val + 2) (by omega) (by omega)) m = ok s →
      s.val = r.val + m.val := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 99998)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000), ∀ r s : Aeneas.Std.I64,
      flower_game n m = ok r →
      flower_game (intToI64 (n.val + 2) (by omega) (by omega)) m = ok s →
      s.val = r.val + m.val) := by
  sorry

/-- Whenever flower_game(n, m) returns r and flower_game(n, m + 2) returns s, we have s = r + n.
  Preconditions: 1 <= n <= 100000 and 1 <= m <= 99998. -/
theorem spec_12 (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 99998) :
    ∀ r s : Aeneas.Std.I64,
      flower_game n m = ok r →
      flower_game n (intToI64 (m.val + 2) (by omega) (by omega)) = ok s →
      s.val = r.val + n.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 99998), ∀ r s : Aeneas.Std.I64,
      flower_game n m = ok r →
      flower_game n (intToI64 (m.val + 2) (by omega) (by omega)) = ok s →
      s.val = r.val + n.val) := by
  sorry

/-- Whenever flower_game(n1, m) returns r1 and flower_game(n2, m) returns r2, we have r1 <= r2.
  Preconditions: 1 <= n1 <= n2 <= 100000 and 1 <= m <= 100000. -/
theorem spec_13 (n1 n2 m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n1.val) (hn12 : n1.val ≤ n2.val) (hn2 : n2.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000) :
    ∀ r1 r2 : Aeneas.Std.I64,
      flower_game n1 m = ok r1 → flower_game n2 m = ok r2 → r1.val ≤ r2.val := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (n1 n2 m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n1.val) (hn12 : n1.val ≤ n2.val) (hn2 : n2.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000), ∀ r1 r2 : Aeneas.Std.I64,
      flower_game n1 m = ok r1 → flower_game n2 m = ok r2 → r1.val ≤ r2.val) := by
  sorry

/-- Whenever flower_game(n, m1) returns r1 and flower_game(n, m2) returns r2, we have r1 <= r2.
  Preconditions: 1 <= n <= 100000 and 1 <= m1 <= m2 <= 100000. -/
theorem spec_14 (n m1 m2 : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m1.val) (hm12 : m1.val ≤ m2.val) (hm2 : m2.val ≤ 100000) :
    ∀ r1 r2 : Aeneas.Std.I64,
      flower_game n m1 = ok r1 → flower_game n m2 = ok r2 → r1.val ≤ r2.val := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (n m1 m2 : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m1.val) (hm12 : m1.val ≤ m2.val) (hm2 : m2.val ≤ 100000), ∀ r1 r2 : Aeneas.Std.I64,
      flower_game n m1 = ok r1 → flower_game n m2 = ok r2 → r1.val ≤ r2.val) := by
  sorry

end AegisSpec.FlowerGame
