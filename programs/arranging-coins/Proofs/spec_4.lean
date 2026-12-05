import Aegis.ArrangeCoins.Code.Funs

/-
Proof of `spec_4` (arranging-coins).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.ArrangeCoins.arrange_coins`

LeetCode problem `arranging-coins`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.ArrangeCoins (arrange_coins)

namespace AegisSpec.ArrangeCoins

def T (k : Int) : Int := k * (k + 1) / 2

open Aeneas Aeneas.Std Result ControlFlow Aegis.ArrangeCoins

/-- The `val` of `ofIntCore` is the integer it was built from, when in range. -/
theorem val_ofIntCore (x : ℤ)
    (h : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
    (Aeneas.Std.IScalar.ofIntCore x h).val = x := by
  show (Aeneas.Std.IScalar.ofIntCore x h).bv.toInt = x
  rw [Aeneas.Std.IScalar.ofIntCore_bv]
  rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from Aeneas.Std.IScalarTy.I64_numBits_eq]
  rw [BitVec.toInt_ofInt]
  have hb1 : -(2^63) ≤ x := by
    have := h.1; simp only [Aeneas.Std.IScalarTy.I64_numBits_eq] at this; omega
  have hb2 : x < 2^63 := by
    have := h.2; simp only [Aeneas.Std.IScalarTy.I64_numBits_eq] at this; omega
  exact Int.bmod_eq_of_le (m := 2^64) (n := x) (by push_cast; omega) (by push_cast; omega)

/-- The `check_bounds` predicate for `I64` on an integer in range. -/
theorem check_bounds_eq_true (v : ℤ)
    (h : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ v ∧ v < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
    Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 v = true := by
  simp only [Aeneas.Std.IScalar.check_bounds, Aeneas.Std.IScalarTy.I64_numBits_eq, decide_eq_true_eq]
  refine ⟨?_, ?_⟩ <;> · first
    | (have := h.1; simp only [Aeneas.Std.IScalarTy.I64_numBits_eq] at this; omega)
    | (have := h.2; simp only [Aeneas.Std.IScalarTy.I64_numBits_eq] at this; omega)

/-- In range, `tryMk v` succeeds. -/
theorem tryMk_eq_ok (v : ℤ)
    (h : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ v ∧ v < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 v =
      ok (Aeneas.Std.IScalar.ofIntCore v (by simpa using h)) := by
  have hb := check_bounds_eq_true v h
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos hb]
  rfl

theorem add_def (a b : Std.I64) :
    Aeneas.Std.IScalar.add a b = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (↑a + ↑b) :=
  rfl

theorem sub_def (a b : Std.I64) :
    Aeneas.Std.IScalar.sub a b = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (↑a - ↑b) :=
  rfl

/-- `I64` addition succeeds when the sum is in range. -/
theorem add_eq_ok (a b : Std.I64)
    (h : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ a.val + b.val ∧
         a.val + b.val < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
    a + b = ok (Aeneas.Std.IScalar.ofIntCore (a.val + b.val) (by simpa using h)) := by
  rw [show a + b = Aeneas.Std.IScalar.add a b from rfl, add_def]
  exact tryMk_eq_ok (a.val + b.val) h

/-- `I64` subtraction succeeds when the difference is in range. -/
theorem sub_eq_ok (a b : Std.I64)
    (h : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ a.val - b.val ∧
         a.val - b.val < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
    a - b = ok (Aeneas.Std.IScalar.ofIntCore (a.val - b.val) (by simpa using h)) := by
  rw [show a - b = Aeneas.Std.IScalar.sub a b from rfl, sub_def]
  exact tryMk_eq_ok (a.val - b.val) h

theorem T_succ (k : Int) : T (k + 1) = T k + (k + 1) := by
  unfold T
  obtain ⟨a, ha⟩ := Int.even_mul_succ_self k
  obtain ⟨b, hb⟩ := Int.even_mul_succ_self (k + 1)
  have e1 : k * (k + 1) = 2 * a := by rw [ha]; ring
  have e2 : (k + 1) * (k + 1 + 1) = 2 * b := by rw [hb]; ring
  rw [show k * (k + 1) = 2 * a from e1, show (k + 1) * (k + 1 + 1) = 2 * b from e2,
    Int.mul_ediv_cancel_left a (by norm_num), Int.mul_ediv_cancel_left b (by norm_num)]
  have : 2 * b = 2 * a + 2 * (k + 1) := by nlinarith [e1, e2]
  omega

theorem T_le (k : Int) (hk : 0 ≤ k) : k ≤ T k := by
  unfold T
  obtain ⟨a, ha⟩ := Int.even_mul_succ_self k
  have e1 : k * (k + 1) = 2 * a := by rw [ha]; ring
  rw [show k * (k + 1) = 2 * a from e1, Int.mul_ediv_cancel_left a (by norm_num)]
  rcases eq_or_lt_of_le hk with hk0 | hk1
  · rw [← hk0] at e1; nlinarith [e1]
  · have hkk : 0 ≤ k * (k - 1) := by nlinarith [hk1]
    nlinarith [hk, e1, hkk]

/-- Order on `I64` is the order on `val`. -/
theorem i64_le_iff (a b : Std.I64) : a ≤ b ↔ a.val ≤ b.val :=
  Aeneas.Std.IScalar.le_equiv a b

/-- Correctness characterization of the loop. Starting from state `(rows, remaining)`
    with the coin invariant `T rows.val + remaining.val = N`, if the loop terminates
    with result `r`, then `r` satisfies the triangular bounds relative to `N`, and
    `rows.val ≤ r.val`. -/
theorem loop_char : ∀ (N : ℤ) (m : ℕ) (rows remaining : Std.I64),
    remaining.val.toNat = m → 0 ≤ rows.val → rows.val ≤ N → 0 ≤ remaining.val →
    T rows.val + remaining.val = N → N < 2^62 →
    arrange_coins_loop rows remaining = ok r →
    T r.val ≤ N ∧ N < T (r.val + 1) ∧ rows.val ≤ r.val := by
  intro N m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro rows remaining hm hrows hrowsN hrem hN hNub hrec
    rw [arrange_coins_loop, Aeneas.Std.loop.eq_1] at hrec
    unfold arrange_coins_loop.body at hrec
    -- bounds for rows+1
    have h1val : (1#i64).val = 1 := rfl
    have hb1 : -(2^63) ≤ rows.val + 1 := by omega
    have hb2 : rows.val + 1 < 2^63 := by omega
    have hadd : rows + 1#i64 = ok (Aeneas.Std.IScalar.ofIntCore (rows.val + 1)
        ⟨by simpa using hb1, by simpa using hb2⟩) := by
      apply add_eq_ok
      rw [h1val]
      simp only [Aeneas.Std.IScalarTy.I64_numBits_eq]
      constructor <;> omega
    set i₀ : Std.I64 := Aeneas.Std.IScalar.ofIntCore (rows.val + 1)
        ⟨by simpa using hb1, by simpa using hb2⟩ with hi₀def
    have hi₀val : i₀.val = rows.val + 1 := val_ofIntCore _ _
    dsimp only at hrec
    rw [hadd] at hrec
    rw [bind_ok] at hrec
    by_cases hc : i₀ ≤ remaining
    · -- continue branch: recurse on (i₀, ofIntCore (remaining.val - i₀.val))
      rw [if_pos hc] at hrec
      have hle : i₀.val ≤ remaining.val := (i64_le_iff i₀ remaining).mp hc
      have hTnn : 0 ≤ T rows.val := le_trans hrows (T_le rows.val hrows)
      have hrem_le_N : remaining.val ≤ N := by
        have h := hN
        omega
      have hrem_lt : remaining.val < 2^63 := by omega
      have hrange : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤
          remaining.val - i₀.val ∧ remaining.val - i₀.val <
          2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) := by
        have h64 : Aeneas.Std.IScalarTy.I64.numBits = 64 :=
          Aeneas.Std.IScalarTy.I64_numBits_eq
        rw [h64]
        have hi₀lt : i₀.val < 2^63 := by rw [hi₀val]; omega
        norm_num
        omega
      rw [sub_eq_ok remaining i₀ hrange] at hrec
      simp only [bind_ok] at hrec
      -- now hrec : arrange_coins_loop i₀ newRem = ok r
      set newRem : Std.I64 := Aeneas.Std.IScalar.ofIntCore (remaining.val - i₀.val)
        ⟨by simpa using hrange.1, by simpa using hrange.2⟩ with hnewRemdef
      have hnewRemval : newRem.val = remaining.val - i₀.val := val_ofIntCore _ _
      -- apply IH to the smaller remaining
      have hm_lt : newRem.val.toNat < m := by
        rw [hnewRemval]; omega
      have hnew_rowsN : i₀.val ≤ N := by omega
      have hnew_rem : 0 ≤ newRem.val := by rw [hnewRemval]; omega
      have hnew_inv : T i₀.val + newRem.val = N := by
        rw [hnewRemval, hi₀val]
        have := T_succ rows.val
        omega
      have hIH := IH newRem.val.toNat hm_lt i₀ newRem
        rfl (by rw [hi₀val]; omega) hnew_rowsN hnew_rem hnew_inv hNub hrec
      refine ⟨hIH.1, hIH.2.1, ?_⟩
      have hrows_i₀ : rows.val ≤ i₀.val := by rw [hi₀val]; omega
      exact hrows_i₀.trans hIH.2.2
    · -- done branch: r = rows
      rw [if_neg hc] at hrec
      rw [bind_ok] at hrec
      rw [Result.ok.injEq] at hrec
      have hr_eq : rows = r := hrec
      subst hr_eq
      have hrem_le : remaining.val ≤ rows.val := by
        have hnle : ¬ (rows.val + 1 ≤ remaining.val) := by
          intro h
          exact hc (i64_le_iff i₀ remaining |>.mpr (by rw [hi₀val]; exact h))
        omega
      refine ⟨?_, ?_, le_refl _⟩
      · have := T_le rows.val hrows; omega
      · have := T_succ rows.val
        have := T_le rows.val hrows
        omega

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
  have hzero : (0#i64 : Std.I64).val = 0 := rfl
  have hNub : n.val < 2^62 := by omega
  have hrec : arrange_coins_loop (0#i64) n = ok r := by
    rw [← arrange_coins]; exact hr
  have hloop := loop_char n.val n.val.toNat (0#i64) n
    rfl (by rw [hzero]) (by rw [hzero]; omega) (by omega)
    (by rw [hzero]; show T 0 + n.val = n.val; simp [T]) hNub hrec
  -- hloop.1 : T r.val ≤ n.val
  rcases lt_or_ge r.val 0 with hr_neg | hr_nonneg
  · omega
  · have := T_le r.val hr_nonneg
    omega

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
  sorry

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
