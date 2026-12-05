import Aegis.FlowerGame.Code.Funs

/-
Proof of `spec_12` (alice-and-bob-playing-flower-game).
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

/-- Injectivity of the `ok` constructor of the coinductive `Result` type. -/
theorem ok_inj {α : Type} (a b : α) (h : (ok a : Result α) = ok b) : a = b := by
  unfold Aeneas.Std.Result at h
  injection h with h1
  have h2 := congrFun h1 1
  have h3 : Data.Coinductive.ITreeF.ret a = Data.Coinductive.ITreeF.ret b := h2
  exact Data.Coinductive.ITreeF.ret.injEq _ _ |>.mp h3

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

/-- For an in-range integer `x`, `tryMk` produces `ok` wrapping the scalar whose value is `x`. -/
theorem tryMk_eq_ok_of_bounds (x : ℤ)
    (h : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ x ∧ x ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64) :
    ∃ w : Aeneas.Std.I64, Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x = ok w ∧ w.val = x := by
  refine ⟨Aeneas.Std.IScalar.ofInt x h, ?_, ?_⟩
  · unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt Aeneas.Std.IScalar.ofInt
    have hcb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
      unfold Aeneas.Std.IScalar.check_bounds
      have hnum : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
      rw [hnum, decide_eq_true_eq]
      obtain ⟨h1, h2⟩ := h
      have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2 ^ 63) := by decide
      have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
      rw [hmin] at h1
      rw [hmax] at h2
      constructor <;> omega
    rw [dif_pos hcb]
    rfl
  · exact IScalar.ofInt_val_eq (IScalar.bound_suffices Aeneas.Std.IScalarTy.I64 x h)

/-- Dividing an I64 scalar by the literal `2#i64` yields `ok` of the BitVec signed division. -/
theorem div_by_two_eq (w : Aeneas.Std.I64) :
    w / 2#i64 = ok (Aeneas.Std.IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
      (w.bv.sdiv (2#i64).bv)) := by
  show w.div (2#i64) = _
  unfold Aeneas.Std.IScalar.div
  refine if_pos (by decide) |>.trans ?_
  have hc : ¬(decide ((↑w : ℤ) = IScalar.min Aeneas.Std.IScalarTy.I64) &&
      decide ((↑(2#i64) : ℤ) = -1)) = true := by
    have : ((↑(2#i64) : ℤ) = -1) = false := by decide
    simp [this]
  refine if_pos hc |>.trans ?_
  rfl

/-- The value of the division result is the truncated integer quotient, for nonnegative
  operands (where truncation and Euclidean division agree). -/
theorem val_div_by_two (w : Aeneas.Std.I64) (hw : 0 ≤ w.val) :
    (Aeneas.Std.IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
      (w.bv.sdiv (2#i64).bv)).val = w.val / 2 := by
  show (w.bv.sdiv (2#i64).bv).toInt = w.val / 2
  have key := BitVec.toInt_sdiv_of_ne_or_ne (w.bv) ((2#i64 : Aeneas.Std.I64).bv)
    (Or.inr (by decide))
  rw [key]
  have hd : ((2#i64 : Aeneas.Std.I64).bv).toInt = 2 := by decide
  show w.bv.toInt.tdiv ((2#i64 : Aeneas.Std.I64).bv).toInt = w.val / 2
  rw [hd]
  have hval : w.bv.toInt = w.val := rfl
  rw [hval]
  rw [Int.tdiv_eq_ediv_of_nonneg hw]

/-- Characterization of `flower_game` for inputs whose product fits in I64. -/
theorem flower_game_eq (a b : Aeneas.Std.I64)
    (hnn : 0 ≤ (↑a.val * ↑b.val : ℤ))
    (hb : -(2 ^ 63) ≤ (↑a.val * ↑b.val : ℤ) ∧ (↑a.val * ↑b.val : ℤ) ≤ 2 ^ 63 - 1) :
    ∃ v : Aeneas.Std.I64, flower_game a b = ok v ∧ v.val = (↑a.val * ↑b.val : ℤ) / 2 := by
  -- the product computation
  have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2 ^ 63) := by decide
  have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
  obtain ⟨w, hw, hwval⟩ := tryMk_eq_ok_of_bounds (↑a.val * ↑b.val : ℤ)
    ⟨by rw [hmin]; exact hb.1, by rw [hmax]; exact hb.2⟩
  -- a * b = ok w
  have hprod : a * b = ok w := by
    have h1 : a * b = a.mul b := rfl
    have h2 : a.mul b = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (↑a * ↑b) := rfl
    rw [h1, h2, hw]
  refine ⟨Aeneas.Std.IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
      (w.bv.sdiv (2#i64).bv), ?_, ?_⟩
  · show flower_game a b = ok _
    unfold flower_game
    rw [hprod]
    rw [show (ok w : Result Aeneas.Std.I64) = pure w from rfl]
    exact (LawfulMonad.pure_bind w (fun i => i / 2#i64)).trans (div_by_two_eq w)
  · show (Aeneas.Std.IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
      (w.bv.sdiv (2#i64).bv)).val = (↑a.val * ↑b.val : ℤ) / 2
    rw [val_div_by_two w (by rw [hwval]; exact hnn), hwval]



/-- Whenever flower_game(n, m) returns r and flower_game(n, m + 2) returns s, we have s = r + n.
  Preconditions: 1 <= n <= 100000 and 1 <= m <= 99998. -/
theorem spec_12 (n m : Aeneas.Std.I64)
    (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 100000)
    (hm1 : 1 ≤ m.val) (hm2 : m.val ≤ 99998) :
    ∀ r s : Aeneas.Std.I64,
      flower_game n m = ok r →
      flower_game n (intToI64 (m.val + 2) (by omega) (by omega)) = ok s →
      s.val = r.val + n.val := by
  intro r s hr hs
  -- value of the second argument
  have hmval : (intToI64 (m.val + 2) (by omega) (by omega)).val = m.val + 2 := by
    unfold intToI64
    exact IScalar.ofInt_val_eq (IScalar.bound_suffices Aeneas.Std.IScalarTy.I64 (m.val + 2)
      (by
        have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2 ^ 63) := by decide
        have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
        omega))
  have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2 ^ 63) := by decide
  have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
  -- first game
  obtain ⟨v1, hv1, hv1v⟩ := flower_game_eq n m
    (by positivity) (by
      refine ⟨?_, ?_⟩
      · have : (0 : ℤ) ≤ (↑n.val * ↑m.val : ℤ) := by positivity
        linarith
      · nlinarith [hn1, hn2, hm1, hm2])
  -- second game
  have hpos2 : (0 : ℤ) ≤ ((intToI64 (m.val + 2) (by omega) (by omega)).val : ℤ) := by
    unfold intToI64
    rw [IScalar.ofInt_val_eq (IScalar.bound_suffices Aeneas.Std.IScalarTy.I64 (m.val + 2)
      (by
        have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2 ^ 63) := by decide
        have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
        omega))]
    positivity
  obtain ⟨v2, hv2, hv2v⟩ := flower_game_eq n (intToI64 (m.val + 2) (by omega) (by omega))
    (mul_nonneg (by positivity) hpos2) (by
      rw [hmval]
      refine ⟨?_, ?_⟩
      · have : (0 : ℤ) ≤ (↑n.val * ↑(m.val + 2) : ℤ) := by positivity
        linarith
      · nlinarith [hn1, hn2, hm1, hm2])
  have hrv : r = v1 := ok_inj _ _ (hr.symm.trans hv1)
  have hsv : s = v2 := ok_inj _ _ (hs.symm.trans hv2)
  rw [hmval] at hv2v
  show s.val = r.val + n.val
  have e1 : r.val = (↑n.val * ↑m.val : ℤ) / 2 := by rw [hrv]; exact hv1v
  have e2 : s.val = (↑n.val * (↑m.val + 2) : ℤ) / 2 := by rw [hsv]; exact hv2v
  have hdc : (↑n.val * (↑m.val + 2) : ℤ) = (↑n.val * ↑m.val : ℤ) + 2 * ↑n.val := by ring
  omega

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
