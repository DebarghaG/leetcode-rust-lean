import Aegis.ArrangeCoins.Code.Funs

/-
Proof of `spec_11` (arranging-coins).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.ArrangeCoins.ProofHelpers

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.ArrangeCoins (arrange_coins arrange_coins_loop arrange_coins_loop.body)

namespace AegisSpec.ArrangeCoins

/-- Auxiliary triangular number function, definitionally equal to `AegisSpec.ArrangeCoins.T`. -/
def tri (k : Int) : Int := k * (k + 1) / 2

theorem tri_succ (k : Int) : tri (k + 1) = tri k + (k + 1) := by
  unfold tri
  have : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

theorem i64_val_lb (rows : Std.I64) : -(2:ℤ)^63 ≤ rows.val := by
  have h1 := BitVec.le_toInt (w := 64) rows.bv
  have h2 := Aeneas.Std.IScalar.bv_toInt_eq rows
  norm_num at h1
  omega

theorem i64_val_ub (rows : Std.I64) : rows.val < 2^63 := by
  have h1 := BitVec.toInt_le (w := 64) (x := rows.bv)
  have h2 := Aeneas.Std.IScalar.bv_toInt_eq rows
  norm_num at h1
  omega

theorem ofIntCore_val (v : Int) (h : -(2:ℤ)^(64-1) ≤ v ∧ v < 2^(64-1)) :
    (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) v h).val = v := by
  have hnumBits : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
  have hbt := Aeneas.Std.IScalar.bv_toInt_eq (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) v h)
  rw [Aeneas.Std.IScalar.ofIntCore_bv] at hbt
  rw [← hbt, BitVec.toInt_ofInt, hnumBits]
  apply Int.bmod_eq_of_le
  · norm_num; omega
  · norm_num; omega

theorem add_reduce (rows : Std.I64) :
    (rows + 1#i64 : Result Std.I64) =
      Aeneas.Std.IScalar.tryMk (Aeneas.Std.IScalarTy.I64) (rows.val + 1) := rfl

theorem sub_reduce (remaining i : Std.I64) :
    (remaining - i : Result Std.I64) =
      Aeneas.Std.IScalar.tryMk (Aeneas.Std.IScalarTy.I64) (remaining.val - i.val) := rfl

theorem tryMk_ok (v : Int) (h : -(2:ℤ)^(64-1) ≤ v ∧ v < 2^(64-1)) :
    Aeneas.Std.IScalar.tryMk (Aeneas.Std.IScalarTy.I64) v =
      ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) v
        (by simpa using h)) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos]
  · simp
  · show Aeneas.Std.IScalar.check_bounds _ _ = true
    unfold Aeneas.Std.IScalar.check_bounds
    have : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
    rw [this]
    simp only [decide_eq_true_eq]
    omega

theorem le_val {a b : Std.I64} (h : a ≤ b) : a.val ≤ b.val :=
  (Aeneas.Std.IScalar.le_equiv a b).mp h

theorem body_neg (rows remaining : Std.I64)
    (i₀ : Std.I64) (hi : (rows + 1#i64 : Result Std.I64) = ok i₀)
    (hcond : ¬ (i₀ ≤ remaining)) :
    arrange_coins_loop.body rows remaining = ok (done rows) := by
  conv_lhs => rw [arrange_coins_loop.body.eq_1, hi]
  simp only [bind_ok]
  rw [if_neg hcond]

theorem body_pos (rows remaining : Std.I64)
    (i₀ : Std.I64) (hi : (rows + 1#i64 : Result Std.I64) = ok i₀)
    (hcond : i₀ ≤ remaining) (h0 : 0 ≤ i₀.val) :
    ∃ r1 : Std.I64, arrange_coins_loop.body rows remaining = ok (cont (i₀, r1)) ∧
      r1.val = remaining.val - i₀.val := by
  have hle : i₀.val ≤ remaining.val := le_val hcond
  have hlb := i64_val_lb remaining
  have hub := i64_val_ub remaining
  have hi0lb := i64_val_lb i₀
  have hi0ub := i64_val_ub i₀
  have hb : -(2:ℤ)^(64-1) ≤ remaining.val - i₀.val ∧ remaining.val - i₀.val < 2^(64-1) := by
    constructor <;> · norm_num; omega
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
    (remaining.val - i₀.val) (by simpa using hb), ?_, ?_⟩
  · conv_lhs => rw [arrange_coins_loop.body.eq_1, hi]
    simp only [bind_ok]
    rw [if_pos hcond, sub_reduce, tryMk_ok _ hb, bind_ok]
  · exact ofIntCore_val _ hb

theorem add_one_eq (rows : Std.I64) (hbound : rows.val + 1 < 2^63) :
    ∃ i : Std.I64, (rows + 1#i64 : Result Std.I64) = ok i ∧ i.val = rows.val + 1 := by
  have hb : -(2:ℤ)^(64-1) ≤ rows.val + 1 ∧ rows.val + 1 < 2^(64-1) := by
    have hu := i64_val_ub rows
    have hl := i64_val_lb rows
    have e : (2:ℤ)^(64-1) = 2^63 := by norm_num
    rw [e]; constructor <;> omega
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (rows.val + 1)
    (by simpa using hb), ?_, ?_⟩
  · rw [add_reduce, tryMk_ok _ hb]
  · exact ofIntCore_val _ hb

theorem loop_cont (rows remaining i₀ r1 : Std.I64)
    (hbody : arrange_coins_loop.body rows remaining = ok (cont (i₀, r1))) :
    arrange_coins_loop rows remaining = arrange_coins_loop i₀ r1 := by
  conv_lhs => rw [arrange_coins_loop.eq_1, Aeneas.Std.loop]
  dsimp only
  rw [hbody]
  simp only [bind_ok]
  rfl

theorem loop_done (rows remaining : Std.I64)
    (hbody : arrange_coins_loop.body rows remaining = ok (done rows)) :
    arrange_coins_loop rows remaining = ok rows := by
  conv_lhs => rw [arrange_coins_loop.eq_1, Aeneas.Std.loop]
  dsimp only
  rw [hbody]
  simp only [bind_ok]

/-- Main characterization of `arrange_coins_loop` by strong induction on `remaining.val.toNat`,
    with the invariant `remaining.val = n.val - tri rows.val`. -/
theorem loop_char (n : Std.I64) : ∀ (m : ℕ) (rows remaining : Std.I64) (r : Std.I64),
    remaining.val.toNat = m → 0 ≤ rows.val → 0 ≤ remaining.val →
    remaining.val = n.val - tri rows.val → rows.val ≤ n.val → n.val ≤ 2147483647 →
    n.val < 2^63 →
    arrange_coins_loop rows remaining = ok r →
    tri r.val ≤ n.val ∧ n.val - tri r.val ≤ r.val := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro rows remaining r hm hrows hrem hEq hrowsn hnub hnlt heq
    obtain ⟨i₀, hi, hi_val⟩ := add_one_eq rows (by omega)
    have hT0 : 0 ≤ tri rows.val := by
      have := i64_val_lb rows; have := i64_val_ub rows
      unfold tri; positivity
    by_cases hcond : i₀ ≤ remaining
    · -- recursive case
      obtain ⟨r1, hbody, hr1⟩ := body_pos rows remaining i₀ hi hcond (by omega)
      have hrec : arrange_coins_loop rows remaining = arrange_coins_loop i₀ r1 :=
        loop_cont rows remaining i₀ r1 hbody
      have hle : i₀.val ≤ remaining.val := le_val hcond
      have hr1pos : 0 ≤ r1.val := by omega
      have hr1eq : r1.val = n.val - tri i₀.val := by
        have hts : tri i₀.val = tri rows.val + (rows.val + 1) := by rw [hi_val]; exact tri_succ rows.val
        omega
      have hi0n : i₀.val ≤ n.val := by omega
      have hi0bound : i₀.val + 1 < 2^63 := by
        have e : (2:ℤ)^63 = 9223372036854775808 := by norm_num
        rw [e]; omega
      have hmeasure : r1.val.toNat < m := by rw [← hm]; omega
      have hrec2 : arrange_coins_loop i₀ r1 = ok r := by rw [← hrec]; exact heq
      exact IH r1.val.toNat hmeasure i₀ r1 r rfl (by omega) hr1pos hr1eq hi0n hnub hnlt hrec2
    · -- termination case
      have hdone : arrange_coins_loop rows remaining = ok rows :=
        loop_done rows remaining (body_neg rows remaining i₀ hi hcond)
      have hr_eq : r = rows := by
        have h2 : (ok rows : Result Std.I64) = ok r := by rw [← hdone]; exact heq
        exact (Result.ok.injEq.mp h2).symm
      rw [hr_eq]
      have hle : remaining.val ≤ rows.val := by
        have hc : remaining.val < i₀.val := by
          have := not_le.mp hcond
          exact this
        omega
      have hnT : n.val - tri rows.val = remaining.val := hEq.symm
      refine ⟨?_, ?_⟩
      · -- tri rows.val ≤ n.val since remaining.val = n.val - tri rows.val ≥ 0
        omega
      · -- n.val - tri rows.val = remaining.val ≤ rows.val
        omega

end AegisSpec.ArrangeCoins

end -- Aegis.ArrangeCoins.ProofHelpers

/-!
# Specifications of `Aegis.ArrangeCoins.arrange_coins`

LeetCode problem `arranging-coins`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.ArrangeCoins (arrange_coins arrange_coins_loop)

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
  have hbound : n.val < 2^63 := by
    have e : (2:ℤ)^63 = 9223372036854775808 := by norm_num
    rw [e]; omega
  have hr' : arrange_coins_loop (0#i64) n = ok r := hr
  have hzero : ((0#i64 : Std.I64)).val = 0 := rfl
  have htri0 : tri ((0#i64 : Std.I64)).val = 0 := by rw [hzero]; rfl
  have hkey := loop_char n n.val.toNat (0#i64) n r rfl (by simp) (by omega)
    (by rw [htri0]; ring) (by simp; omega) h2 hbound hr'
  -- `hkey : tri r.val ≤ n.val ∧ n.val - tri r.val ≤ r.val`, with `tri = T` definitionally.
  have hkey' : T r.val ≤ n.val ∧ n.val - T r.val ≤ r.val := hkey
  exact ⟨by omega, hkey'.2⟩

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
