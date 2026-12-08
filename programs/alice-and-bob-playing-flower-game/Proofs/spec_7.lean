import Aegis.FlowerGame.Code.Funs

/-
Proof of `spec_7` (alice-and-bob-playing-flower-game).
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

/-- The `val` of `ofInt x` is `x` when `x` is in range. -/
theorem ofInt_val' (x : ℤ)
    (h : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ x ∧ x ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64) :
    (Aeneas.Std.I64.ofInt x h).val = x :=
  IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 x h)

/-- In-range bounds proof for values in `[-2^63, 2^63-1]`. -/
theorem in_bounds_64 (x : ℤ) (h1 : -(2 ^ 63) ≤ x) (h2 : x ≤ 2 ^ 63 - 1) :
    Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ x ∧ x ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 := by
  have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2 ^ 63) := by decide
  have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
  rw [hmin, hmax]; exact ⟨h1, h2⟩

/-- `val` is `bv.toInt`. -/
theorem val_eq_bv_toInt (y : Aeneas.Std.I64) : y.val = y.bv.toInt := rfl

/-- Signed bit-vector division toInt equals integer division, for nonnegative operands. -/
theorem bv_sdiv_toInt (a b : BitVec 64) (ha : 0 ≤ a.toInt) (hb : 0 ≤ b.toInt) :
    (a.sdiv b).toInt = a.toInt / b.toInt := by
  rw [BitVec.toInt_sdiv]
  have ha63 : a.toInt ≤ 2 ^ 63 - 1 := by
    have h := BitVec.toInt_le (w := 64) (x := a)
    simpa using h
  rcases eq_or_ne b.toInt 0 with hb0 | hb0
  · -- b.toInt = 0 : both sides reduce to 0
    have h1 : a.toInt.tdiv b.toInt = 0 := by rw [hb0]; exact Int.tdiv_zero _
    have h2 : a.toInt / b.toInt = 0 := by rw [hb0]; exact Int.ediv_zero _
    rw [h1, h2]; simp
  · have hb1 : 1 ≤ b.toInt := by omega
    have hr_nonneg : 0 ≤ a.toInt.tdiv b.toInt := Int.tdiv_nonneg ha hb
    have hr_le : a.toInt.tdiv b.toInt ≤ a.toInt := Int.tdiv_le_self b.toInt ha
    rw [Int.tdiv_eq_ediv_of_nonneg ha]
    set r := a.toInt / b.toInt with hr
    have hr_nonneg' : 0 ≤ r := Int.ediv_nonneg ha hb
    have hr_lea : r ≤ a.toInt := Int.ediv_le_self b.toInt ha
    have ha_lt63 : a.toInt < 2 ^ 63 := by
      have h63 : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
      rw [h63] at ha63 ⊢
      omega
    have hr_lt63 : r < 2 ^ 63 := lt_of_le_of_lt hr_lea ha_lt63
    have hbpos : (0 : Nat) < (2 ^ 64 : Nat) := by norm_num
    have hcond : r % ((2 ^ 64 : Nat) : ℤ) < (((2 ^ 64 : Nat) : ℤ) + 1) / 2 := by
      have hnn := Int.emod_nonneg r (by positivity : ((2 ^ 64 : Nat) : ℤ) ≠ 0)
      have hlt : r % ((2 ^ 64 : Nat) : ℤ) < ((2 ^ 64 : Nat) : ℤ) :=
        Int.emod_lt_of_pos r (by positivity)
      have h63 : ((2 ^ 63 : ℤ)) ≤ (((2 ^ 64 : Nat) : ℤ) + 1) / 2 := by norm_num
      omega
    rw [Int.bmod_eq_emod_of_lt hcond]
    have hr_lt64 : r < ((2 ^ 64 : Nat) : ℤ) := by
      have : (2 ^ 63 : ℤ) ≤ ((2 ^ 64 : Nat) : ℤ) := by norm_num
      omega
    rw [Int.emod_eq_of_lt hr_nonneg' hr_lt64]

-- probe: full reduction of flower_game for in-bounds inputs
example (n m : Aeneas.Std.I64)
    (hn : n.val = 1) (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 100000) :
    flower_game n m = ok (Aeneas.Std.I64.ofInt (m.val / 2)
      (in_bounds_64 _ (by omega) (by omega))) := by
  have hprod : n.val * m.val = m.val := by rw [hn]; ring
  have hmul : n * m = ok (Aeneas.Std.I64.ofInt (n.val * m.val)
      (in_bounds_64 _ (by omega) (by omega))) := by
    show Aeneas.Std.IScalar.mul n m = _
    unfold Aeneas.Std.IScalar.mul Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
      Aeneas.Std.Result.ofOption
    have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (↑n * ↑m) = true := by
      unfold Aeneas.Std.IScalar.check_bounds
      have hnb : IScalarTy.I64.numBits = 64 := rfl
      rw [hnb]
      have hn' : (n.val : ℤ) = 1 := hn
      simp only [hn']
      norm_num
      omega
    rw [dif_pos hb]
  unfold flower_game
  rw [hmul]
  show Aeneas.Std.bind (ok _) (fun i => i / 2#i64) = _
  rw [bind_ok]
  show (_ : Aeneas.Std.I64).div (2#i64) = _
  unfold Aeneas.Std.IScalar.div
  rw [if_pos (by decide)]
  rw [if_pos (by
    have hb2 : decide (((2#i64 : Aeneas.Std.I64).val : ℤ) = -1) = false := by decide
    rw [hb2, Bool.and_false]; decide)]
  -- goal: ok (v.bv.sdiv 2.bv) = ok (ofInt (m.val/2))
  congr 1
  apply Aeneas.Std.IScalar.val_eq_imp
  have key := bv_sdiv_toInt
    ((Aeneas.Std.I64.ofInt (n.val * m.val) (in_bounds_64 _ (by omega) (by omega))).bv)
    ((2#i64 : Aeneas.Std.I64).bv)
    (by rw [← val_eq_bv_toInt, ofInt_val']; omega)
    (by decide)
  have e1 : (Aeneas.Std.I64.ofInt (n.val * m.val) (in_bounds_64 _ (by omega) (by omega))).bv.toInt
      = n.val * m.val := by
    rw [← val_eq_bv_toInt, ofInt_val']
  have e2 : ((2#i64 : Aeneas.Std.I64).bv).toInt = 2 := by decide
  have e3 : (Aeneas.Std.I64.ofInt (m.val / 2) (in_bounds_64 _ (by omega) (by omega))).bv.toInt
      = m.val / 2 := by
    rw [← val_eq_bv_toInt, ofInt_val']
  show (((Aeneas.Std.I64.ofInt (n.val * m.val)
      (in_bounds_64 _ (by omega) (by omega))).bv.sdiv
      (2#i64).bv).toInt) = (Aeneas.Std.I64.ofInt (m.val / 2)
      (in_bounds_64 _ (by omega) (by omega))).bv.toInt
  rw [key, e1, e2, e3, hprod]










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
  refine ⟨Aeneas.Std.I64.ofInt (m.val / 2)
    (in_bounds_64 _ (by omega) (by omega)), ?_, ?_⟩
  · show flower_game n m = ok _
    have hprod : n.val * m.val = m.val := by rw [hn]; ring
    have hmul : n * m = ok (Aeneas.Std.I64.ofInt (n.val * m.val)
        (in_bounds_64 _ (by omega) (by omega))) := by
      show Aeneas.Std.IScalar.mul n m = _
      unfold Aeneas.Std.IScalar.mul Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
        Aeneas.Std.Result.ofOption
      have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (↑n * ↑m) = true := by
        unfold Aeneas.Std.IScalar.check_bounds
        have hnb : IScalarTy.I64.numBits = 64 := rfl
        rw [hnb]
        have hn' : (n.val : ℤ) = 1 := hn
        simp only [hn']
        norm_num
        omega
      rw [dif_pos hb]
    unfold flower_game
    rw [hmul]
    show Aeneas.Std.bind (ok _) (fun i => i / 2#i64) = _
    rw [bind_ok]
    show (_ : Aeneas.Std.I64).div (2#i64) = _
    unfold Aeneas.Std.IScalar.div
    rw [if_pos (by decide)]
    rw [if_pos (by
      have hb2 : decide (((2#i64 : Aeneas.Std.I64).val : ℤ) = -1) = false := by decide
      rw [hb2, Bool.and_false]; decide)]
    congr 1
    apply Aeneas.Std.IScalar.val_eq_imp
    have key := bv_sdiv_toInt
      ((Aeneas.Std.I64.ofInt (n.val * m.val) (in_bounds_64 _ (by omega) (by omega))).bv)
      ((2#i64 : Aeneas.Std.I64).bv)
      (by rw [← val_eq_bv_toInt, ofInt_val']; omega)
      (by decide)
    have e1 : (Aeneas.Std.I64.ofInt (n.val * m.val) (in_bounds_64 _ (by omega) (by omega))).bv.toInt
        = n.val * m.val := by
      rw [← val_eq_bv_toInt, ofInt_val']
    have e2 : ((2#i64 : Aeneas.Std.I64).bv).toInt = 2 := by decide
    have e3 : (Aeneas.Std.I64.ofInt (m.val / 2) (in_bounds_64 _ (by omega) (by omega))).bv.toInt
        = m.val / 2 := by
      rw [← val_eq_bv_toInt, ofInt_val']
    show (((Aeneas.Std.I64.ofInt (n.val * m.val)
        (in_bounds_64 _ (by omega) (by omega))).bv.sdiv
        (2#i64).bv).toInt) = (Aeneas.Std.I64.ofInt (m.val / 2)
        (in_bounds_64 _ (by omega) (by omega))).bv.toInt
    rw [key, e1, e2, e3, hprod]
  · exact ofInt_val' _ _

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
