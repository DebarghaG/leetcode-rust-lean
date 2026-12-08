import Aegis.FlowerGame.Code.Funs

/-
Proof of `spec_11` (alice-and-bob-playing-flower-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.FlowerGame.Code.FlowerGameAux

/-!
# Auxiliary lemmas for `Aegis.FlowerGame.flower_game`

These lemmas compute the value of `flower_game n m = (n * m) / 2` on the fallible
`Aeneas.Std.I64` arithmetic, relating it to ordinary integer arithmetic.
-/

open Aeneas Aeneas.Std Result
open Aegis.FlowerGame

namespace AegisAux.FlowerGame

theorem numBits_I64 : IScalarTy.I64.numBits = 64 := by decide

theorem cMin_I64 : IScalar.cMin IScalarTy.I64 = -(2 ^ 63) := by decide
theorem cMax_I64 : IScalar.cMax IScalarTy.I64 = 2 ^ 63 - 1 := by decide

/-- The value of `ofInt` is the integer (in I64 bounds form). -/
theorem ofInt_val {x : ℤ}
    (h : -(2 ^ 63) ≤ x ∧ x ≤ 2 ^ 63 - 1) :
    (IScalar.ofInt x (by rw [cMin_I64, cMax_I64]; omega)).val = x :=
  IScalar.ofInt_val_eq (by rw [numBits_I64]; omega)

/-- Multiplication of two `I64` values lands in `ok` when the product is in range. -/
theorem mul_ok {n m : Std.I64}
    (hb : -(2 ^ 63) ≤ n.val * m.val ∧ n.val * m.val < 2 ^ 63) :
    n * m = ok (IScalar.ofInt (n.val * m.val) (by rw [cMin_I64, cMax_I64]; omega)) := by
  show IScalar.mul n m = _
  unfold IScalar.mul
  have hmin : IScalar.cMin IScalarTy.I64 = -(2 ^ (IScalarTy.I64.numBits - 1)) := by decide
  have hmax : IScalar.cMax IScalarTy.I64 = 2 ^ (IScalarTy.I64.numBits - 1) - 1 := by decide
  have htk : IScalar.tryMk IScalarTy.I64 (n.val * m.val)
      = ok (IScalar.ofInt (n.val * m.val) (by rw [cMin_I64, cMax_I64]; omega)) := by
    unfold IScalar.tryMk IScalar.tryMkOpt
    have hbnd : IScalar.check_bounds IScalarTy.I64 (n.val * m.val) = true := by
      unfold IScalar.check_bounds
      have hh : -2 ^ (IScalarTy.I64.numBits - 1) ≤ n.val * m.val ∧
          n.val * m.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
        rw [numBits_I64]; omega
      rw [decide_eq_true_eq]; exact hh
    simp only [hbnd, dite_eq_left]
    rfl
  exact htk

/-- Dividing an `I64` value by `2` yields an `ok` result. -/
theorem div_two (x : Std.I64) :
    x.div (2#i64) = ok (IScalar.mk (ty := IScalarTy.I64) (x.bv.sdiv (2#i64).bv)) := by
  unfold IScalar.div
  norm_num

/-- The value of a division-by-two result. -/
theorem div_two_val (x : Std.I64) (hpos : 0 ≤ x.val) :
    (IScalar.mk (ty := IScalarTy.I64) (x.bv.sdiv (2#i64).bv)).val = x.val / 2 := by
  show (x.bv.sdiv (2#i64).bv).toInt = x.val / 2
  rw [BitVec.toInt_sdiv]
  have h2 : ((2#i64 : Std.I64).bv).toInt = 2 := by decide
  rw [h2]
  have hx : x.bv.toInt = x.val := rfl
  rw [hx, Int.tdiv_eq_ediv_of_nonneg hpos]
  have hlt : x.val < 2 ^ 63 := BitVec.toInt_lt
  show (x.val / 2).bmod (2 ^ 64) = x.val / 2
  rw [Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)]

/-- Full computation of `flower_game` value. -/
theorem flower_game_val {n m : Std.I64}
    (hb : -(2 ^ 63) ≤ n.val * m.val ∧ n.val * m.val < 2 ^ 63) (hpos : 0 ≤ n.val * m.val) :
    ∀ r : Std.I64, flower_game n m = ok r → r.val = n.val * m.val / 2 := by
  intro r hr
  have hmul : n * m = ok (IScalar.ofInt (n.val * m.val) (by rw [cMin_I64, cMax_I64]; omega)) :=
    mul_ok hb
  have hfg : flower_game n m = (do
      let i ← n * m
      i.div (2#i64)) := rfl
  rw [hfg, hmul] at hr
  -- the do-block on `ok k` reduces definitionally to `ok (k.div 2)`
  have hred : (do let i ← ok (IScalar.ofInt (n.val * m.val)
        (by rw [cMin_I64, cMax_I64]; omega)); i.div (2#i64))
      = (IScalar.ofInt (n.val * m.val) (by rw [cMin_I64, cMax_I64]; omega)).div (2#i64) := by
    simp only [bind_ok]
  rw [hred] at hr
  have hk : (IScalar.ofInt (n.val * m.val) (by rw [cMin_I64, cMax_I64]; omega)).div (2#i64)
      = ok r := hr
  rw [div_two] at hk
  have hr' : r = IScalar.mk (ty := IScalarTy.I64)
      ((IScalar.ofInt (n.val * m.val) (by rw [cMin_I64, cMax_I64]; omega)).bv.sdiv (2#i64).bv) := by
    simpa using hk.symm
  rw [hr']
  have hv : (IScalar.ofInt (n.val * m.val) (by rw [cMin_I64, cMax_I64]; omega)).val
      = n.val * m.val := ofInt_val (by constructor <;> omega)
  rw [div_two_val (IScalar.ofInt (n.val * m.val) (by rw [cMin_I64, cMax_I64]; omega))
    (by rw [hv]; exact hpos), hv]

end AegisAux.FlowerGame

end -- Aegis.FlowerGame.Code.FlowerGameAux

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
  intro r s hr hs
  -- value of `intToI64 x _ _` is `x`
  have hintval : ∀ (x : ℤ) (h0 : 0 ≤ x) (hle : x ≤ 100000),
      (intToI64 x h0 hle).val = x := by
    intro x h0 hle
    have hlo : -(2 ^ 63 : ℤ) ≤ x := by
      have : (0 : ℤ) ≤ 2 ^ 63 := by positivity
      omega
    have hhi : x ≤ 2 ^ 63 - 1 := by
      have h1 : (1 : ℤ) ≤ 2 ^ 63 := by norm_num
      have h2 : (100000 : ℤ) ≤ 2 ^ 63 := by norm_num
      omega
    exact AegisAux.FlowerGame.ofInt_val ⟨hlo, hhi⟩
  -- bounds for the product n*m
  have hb1 : -(2 ^ 63) ≤ n.val * m.val ∧ n.val * m.val < 2 ^ 63 := by
    constructor <;> nlinarith [hn1, hn2, hm1, hm2]
  have hpos1 : 0 ≤ n.val * m.val := by nlinarith [hn1, hm1]
  -- bounds for the product (intToI64 (n+2)) * m
  have hn2' : (intToI64 (n.val + 2) (by omega) (by omega)).val = n.val + 2 := by
    have := hintval (n.val + 2) (by omega) (by omega)
    simpa using this
  have hb2 : -(2 ^ 63) ≤ (intToI64 (n.val + 2) (by omega) (by omega)).val * m.val ∧
      (intToI64 (n.val + 2) (by omega) (by omega)).val * m.val < 2 ^ 63 := by
    rw [hn2']
    constructor <;> nlinarith [hn1, hn2, hm1, hm2]
  have hpos2 : 0 ≤ (intToI64 (n.val + 2) (by omega) (by omega)).val * m.val := by
    rw [hn2']; nlinarith [hn1, hm1]
  -- compute both values
  have hrv : r.val = n.val * m.val / 2 :=
    AegisAux.FlowerGame.flower_game_val hb1 hpos1 r hr
  have hsv : s.val = (intToI64 (n.val + 2) (by omega) (by omega)).val * m.val / 2 :=
    AegisAux.FlowerGame.flower_game_val hb2 hpos2 s hs
  rw [hn2'] at hsv
  -- ((n+2)*m)/2 = n*m/2 + m
  have key : (n.val + 2) * m.val / 2 = n.val * m.val / 2 + m.val := by
    have hexp : (n.val + 2) * m.val = n.val * m.val + 2 * m.val := by ring
    rw [hexp]
    omega
  rw [key] at hsv
  omega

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
