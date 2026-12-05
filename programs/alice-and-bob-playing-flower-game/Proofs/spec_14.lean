import Aegis.FlowerGame.Code.Funs

/-
Proof of `spec_14` (alice-and-bob-playing-flower-game).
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

/-- The function returns a result r and r = floor((n * m) / 2), where floor denotes integer division by 2 with the remainder discarded.
  Preconditions: n and m are the integer values of the parameters, with 1 <= n <= 100000 and 1 <= m <= 100000. -/
theorem spec_3 (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000) :
    ∃ r : Aeneas.Std.I64, flower_game n m = ok r ∧ r.val = n.val * m.val / 2 := by
  sorry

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

open Aeneas.Std in
/-- cMin/cMax of I64 as concrete integers. -/
private theorem i64_cMin_cMax :
    Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2 ^ 63) ∧
    Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by
  constructor <;> decide

open Aeneas.Std in
/-- tryMk with an in-range value yields ok of the ofInt. -/
private theorem tryMk_eq_ok (x : ℤ) (hmin : -(2 ^ 63) ≤ x) (hmax : x ≤ 2 ^ 63 - 1) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x
      = ok (Aeneas.Std.I64.ofInt x (by
          obtain ⟨h0, h1⟩ := i64_cMin_cMax
          rw [h0, h1]; constructor <;> omega)) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    have hn : Aeneas.Std.IScalarTy.I64.numBits = 64 := by decide
    rw [hn]
    rw [decide_eq_true_eq]
    constructor <;> [skip; skip] <;> omega
  rw [dif_pos hb]
  rfl

/-- Division by two on I64 as a Result, computed correctly. -/
private theorem div_two_eq_ok (i : Aeneas.Std.I64) (hpos : 0 ≤ i.val) :
    Aeneas.Std.IScalar.div i (Aeneas.Std.I64.ofInt 2 (by
        obtain ⟨h0, h1⟩ := i64_cMin_cMax
        rw [h0, h1]; constructor <;> norm_num))
      = ok (Aeneas.Std.I64.ofInt (i.val / 2) (by
          obtain ⟨h0, h1⟩ := i64_cMin_cMax
          have hmin : -(2 ^ 63) ≤ i.val := by linarith
          have hmax : i.val ≤ 2 ^ 63 - 1 := by
            have := BitVec.toInt_le (w := 64) (x := i.bv)
            show i.bv.toInt ≤ _
            norm_num at this ⊢; linarith
          rw [h0, h1]; constructor <;> omega)) := by
  unfold Aeneas.Std.IScalar.div
  have hval2 : ((Aeneas.Std.I64.ofInt 2 (by
        obtain ⟨h0, h1⟩ := i64_cMin_cMax
        rw [h0, h1]; constructor <;> norm_num)) : Aeneas.Std.I64).val = 2 := by
    decide
  simp only [hval2]
  have hc1 : (((2 : ℤ) != 0)) = true := by decide
  have hc2 : ¬((decide ((i.val = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64)) &&
      decide ((2 : ℤ) = -1)) = true) := by
    rw [show decide ((2 : ℤ) = -1) = false from by decide, Bool.and_false]
    decide
  rw [if_pos hc1, if_pos hc2]
  congr 1
  apply IScalar.val_eq_imp
  show (i.bv.sdiv _).toInt = _
  have hbne : ((Aeneas.Std.I64.ofInt 2 (by
        obtain ⟨h0, h1⟩ := i64_cMin_cMax
        rw [h0, h1]; constructor <;> norm_num)) : Aeneas.Std.I64).bv
      ≠ (-1 : BitVec 64) := by
    intro hcontra
    have : ((Aeneas.Std.I64.ofInt 2 (by
          obtain ⟨h0, h1⟩ := i64_cMin_cMax
          rw [h0, h1]; constructor <;> norm_num)) : Aeneas.Std.I64).val = -1 := by
      have := congrArg BitVec.toInt hcontra
      simpa using this
    have h2 : ((Aeneas.Std.I64.ofInt 2 (by
          obtain ⟨h0, h1⟩ := i64_cMin_cMax
          rw [h0, h1]; constructor <;> norm_num)) : Aeneas.Std.I64).val = 2 := by decide
    omega
  rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inr hbne)]
  have hd2 : (((Aeneas.Std.I64.ofInt 2 (by
        obtain ⟨h0, h1⟩ := i64_cMin_cMax
        rw [h0, h1]; constructor <;> norm_num)) : Aeneas.Std.I64).bv).toInt = 2 := by decide
  rw [hd2]
  rw [IScalar.ofInt_val_eq]
  show i.val.tdiv 2 = i.val / 2
  rw [Int.tdiv_eq_ediv_of_nonneg hpos]

open Aeneas.Std in
/-- The product of two I64, as a multiplication, reduces to tryMk of the integer product. -/
private theorem mul_eq_tryMk (n m : Aeneas.Std.I64) :
    n * m = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (n.val * m.val) := by
  rfl

open Aeneas.Std in
/-- Full computation of flower_game for in-range inputs. -/
private theorem flower_game_eq (n m : Aeneas.Std.I64)
    (hn1 : 0 ≤ n.val) (hm1 : 0 ≤ m.val)
    (hbound : n.val * m.val ≤ 2 ^ 63 - 1) :
    flower_game n m = ok (Aeneas.Std.I64.ofInt (n.val * m.val / 2) (by
        obtain ⟨h0, h1⟩ := i64_cMin_cMax
        have hprod : 0 ≤ n.val * m.val := mul_nonneg hn1 hm1
        rw [h0, h1]; constructor <;> omega)) := by
  have hprod : 0 ≤ n.val * m.val := mul_nonneg hn1 hm1
  unfold flower_game
  rw [mul_eq_tryMk]
  rw [tryMk_eq_ok _ (by obtain ⟨h0, h1⟩ := i64_cMin_cMax; omega)
        (by obtain ⟨h0, h1⟩ := i64_cMin_cMax; omega)]
  rw [bind_ok]
  have hpos : 0 ≤ (Aeneas.Std.I64.ofInt (n.val * m.val) (by
      obtain ⟨h0, h1⟩ := i64_cMin_cMax
      rw [h0, h1]; constructor <;> omega)).val := by
    rw [IScalar.ofInt_val_eq]; exact hprod
  show Aeneas.Std.IScalar.div _ _ = _
  rw [div_two_eq_ok _ hpos]
  congr 1
  apply IScalar.val_eq_imp
  simp only [IScalar.ofInt_val_eq]

/-- Whenever flower_game(n, m1) returns r1 and flower_game(n, m2) returns r2, we have r1 <= r2.
  Preconditions: 1 <= n <= 100000 and 1 <= m1 <= m2 <= 100000. -/
theorem spec_14 (n m1 m2 : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m1.val) (hm12 : m1.val ≤ m2.val) (hm2 : m2.val ≤ 100000) :
    ∀ r1 r2 : Aeneas.Std.I64,
      flower_game n m1 = ok r1 → flower_game n m2 = ok r2 → r1.val ≤ r2.val := by
  intro r1 r2 h1 h2
  have hnge : 0 ≤ n.val := by omega
  have hm1ge : 0 ≤ m1.val := by omega
  have hm2ge : 0 ≤ m2.val := by omega
  have hb1 : n.val * m1.val ≤ 2 ^ 63 - 1 := by nlinarith [hn2, hm2, hm1ge, hm2ge]
  have hb2 : n.val * m2.val ≤ 2 ^ 63 - 1 := by nlinarith [hn2, hm2, hm1ge, hm2ge]
  have e1 := flower_game_eq n m1 hnge hm1ge hb1
  have e2 := flower_game_eq n m2 hnge hm2ge hb2
  rw [e1] at h1
  rw [e2] at h2
  have key : ∀ {a b : Aeneas.Std.I64},
      (ok a : Aeneas.Std.Result Aeneas.Std.I64) = ok b → a = b := by
    intro a b h
    unfold Aeneas.Std.Result at h
    exact Data.Coinductive.ret_inj.mp h
  have hr1 := key h1
  have hr2 := key h2
  subst hr1 hr2
  rw [IScalar.ofInt_val_eq, IScalar.ofInt_val_eq]
  have hmul : n.val * m1.val ≤ n.val * m2.val := by
    apply mul_le_mul_of_nonneg_left hm12 hnge
  omega

theorem spec_14_neg :
    ¬ (∀ (n m1 m2 : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m1.val) (hm12 : m1.val ≤ m2.val) (hm2 : m2.val ≤ 100000), ∀ r1 r2 : Aeneas.Std.I64,
      flower_game n m1 = ok r1 → flower_game n m2 = ok r2 → r1.val ≤ r2.val) := by
  sorry

end AegisSpec.FlowerGame
