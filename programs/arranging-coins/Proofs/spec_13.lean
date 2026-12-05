import Aegis.ArrangeCoins.Code.Funs

/-
Proof of `spec_13` (arranging-coins).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.ArrangeCoins.arrange_coins`

LeetCode problem `arranging-coins`. Each `spec_<n>` theorem states one property of the function.
-/

set_option linter.auxLemma false
set_option linter.deprecated false

open Aeneas Aeneas.Std Result
open Aegis.ArrangeCoins (arrange_coins)
open Aegis.ArrangeCoins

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

/-- One-step unfolding of the Aeneas `loop` combinator used by the staircase function. -/
theorem loop_step (body : (Std.I64 × Std.I64) →
    Result (ControlFlow (Std.I64 × Std.I64) Std.I64)) (x : Std.I64 × Std.I64) :
    loop body x =
      Aeneas.Std.bind (body x) (fun r => @Aeneas.Std.loop.match_1 (Std.I64 × Std.I64) Std.I64
        (fun (_ : ControlFlow (Std.I64 × Std.I64) Std.I64) => Result Std.I64) r
        (fun x => loop body x) (fun x => ok x)) := by
  rw [loop.eq_1]

/-- The I64 numeral one. -/
def iOne : Std.I64 := 1#i64

/-- Fuel-based recursion mirroring `arrange_coins_loop`, using safe (Result) arithmetic. -/
def findRowsAux (fuel : Nat) (rows rem : Std.I64) : Result Std.I64 :=
  match fuel with
  | 0 => ok rows
  | fuel + 1 =>
      do let i ← rows + iOne
         if i ≤ rem then
           let rem1 ← rem - i
           findRowsAux fuel i rem1
         else ok rows

/-- The staircase-counting function obtained from `findRowsAux` with enough fuel. -/
def findRows (rows rem : Std.I64) : Result Std.I64 :=
  findRowsAux rem.toNat rows rem

/-- One unfolding step of `arrange_coins_loop`. -/
theorem arrange_coins_loop_step (rows rem : Std.I64) :
    arrange_coins_loop rows rem =
      Aeneas.Std.bind (arrange_coins_loop.body rows rem) (fun r => @Aeneas.Std.loop.match_1
        (Std.I64 × Std.I64) Std.I64
        (fun (_ : ControlFlow (Std.I64 × Std.I64) Std.I64) => Result Std.I64) r
        (fun p => arrange_coins_loop p.1 p.2) (fun x => ok x)) := by
  show loop (fun (rows1, remaining1) => arrange_coins_loop.body rows1 remaining1) (rows, rem) = _
  exact loop_step _ _

/-- One unfolding step of the loop body. -/
theorem arrange_coins_loop_body_step (rows rem : Std.I64) :
    arrange_coins_loop.body rows rem =
      (do let i ← rows + iOne
          if i ≤ rem then let rem1 ← rem - i; ok (ControlFlow.cont (i, rem1))
          else ok (ControlFlow.done rows)) := by
  show (do let i ← rows + iOne; if i ≤ rem then let remaining1 ← rem - i; ok (ControlFlow.cont (i, remaining1)) else ok (ControlFlow.done rows)) = _
  rfl

theorem i64_cMin : Aeneas.Std.IScalar.cMin IScalarTy.I64 = -(2^63) := by
  show Aeneas.Std.I64.rMin = _
  norm_num [Aeneas.Std.I64.rMin]

theorem i64_cMax : Aeneas.Std.IScalar.cMax IScalarTy.I64 = 2^63 - 1 := by
  show Aeneas.Std.I64.rMax = _
  norm_num [Aeneas.Std.I64.rMax]

theorem i64_add_val (a b : Std.I64) (h1 : -(2^63) ≤ a.val + b.val) (h2 : a.val + b.val < 2^63) :
    a + b = ok (Std.I64.ofInt (a.val + b.val) (by
      rw [i64_cMin, i64_cMax]; constructor <;> omega)) := by
  have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    simp only [decide_eq_true_eq]
    have hn : IScalarTy.I64.numBits = 64 := by rfl
    rw [hn]; constructor <;> omega
  unfold Aeneas.Std.instHAddIScalarResult
  show Aeneas.Std.IScalar.add a b = _
  rw [Aeneas.Std.IScalar.add, Aeneas.Std.IScalar.tryMk, Aeneas.Std.IScalar.tryMkOpt,
    dif_pos hb]
  rfl

theorem i64_sub_val (a b : Std.I64) (h1 : -(2^63) ≤ a.val - b.val) (h2 : a.val - b.val < 2^63) :
    a - b = ok (Std.I64.ofInt (a.val - b.val) (by
      rw [i64_cMin, i64_cMax]; constructor <;> omega)) := by
  have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (a.val - b.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    simp only [decide_eq_true_eq]
    have hn : IScalarTy.I64.numBits = 64 := by rfl
    rw [hn]; constructor <;> omega
  unfold Aeneas.Std.instHSubIScalarResult
  show Aeneas.Std.IScalar.sub a b = _
  rw [Aeneas.Std.IScalar.sub, Aeneas.Std.IScalar.tryMk, Aeneas.Std.IScalar.tryMkOpt,
    dif_pos hb]
  rfl

/-- Value of `iOne` is `1`. -/
theorem iOne_val : iOne.val = 1 := by
  show (1#i64).val = 1
  rfl

/-- Iteration of the loop when there are enough remaining coins. -/
theorem arrange_coins_loop_iter_succ (rows rem : Std.I64)
    (hrows : 0 ≤ rows.val) (hrem : rem.val < 2^63) (hcond : rows.val + 1 ≤ rem.val) :
    arrange_coins_loop rows rem =
      arrange_coins_loop (Std.I64.ofInt (rows.val + 1) (by
        rw [i64_cMin, i64_cMax]; constructor <;> omega))
        (Std.I64.ofInt (rem.val - (rows.val + 1)) (by
          rw [i64_cMin, i64_cMax]; constructor <;> omega)) := by
  rw [arrange_coins_loop_step, arrange_coins_loop_body_step]
  -- compute rows + iOne
  have hadd : rows + iOne = ok (Std.I64.ofInt (rows.val + 1) (by
      rw [i64_cMin, i64_cMax]; constructor <;> omega)) := by
    have h := i64_add_val rows iOne (by rw [iOne_val]; omega) (by rw [iOne_val]; omega)
    simp only [iOne_val] at h
    exact h
  rw [hadd]
  rw [Std.pure_bind]
  -- the match on the ofInt value: condition rows.val+1 ≤ rem
  have hival : (Std.I64.ofInt (rows.val + 1) (by rw [i64_cMin, i64_cMax]; constructor <;> omega)).val
      = rows.val + 1 :=
    Aeneas.Std.IScalar.ofInt_val_eq
      (Aeneas.Std.IScalar.bound_suffices IScalarTy.I64 (rows.val + 1)
        ⟨by rw [i64_cMin]; omega, by rw [i64_cMax]; omega⟩)
  have hle : (Std.I64.ofInt (rows.val + 1) (by rw [i64_cMin, i64_cMax]; constructor <;> omega)) ≤ rem := by
    apply (IScalar.le_equiv _ _).mpr
    rw [hival]; omega
  rw [if_pos hle]
  -- compute rem - i
  have hiv2 : (Std.I64.ofInt (rows.val + 1) (by rw [i64_cMin, i64_cMax]; constructor <;> omega)).val
      = rows.val + 1 :=
    Aeneas.Std.IScalar.ofInt_val_eq
      (Aeneas.Std.IScalar.bound_suffices IScalarTy.I64 (rows.val + 1)
        ⟨by rw [i64_cMin]; omega, by rw [i64_cMax]; omega⟩)
  have hsub : rem - Std.I64.ofInt (rows.val + 1) (by rw [i64_cMin, i64_cMax]; constructor <;> omega)
      = ok (Std.I64.ofInt (rem.val - (rows.val + 1)) (by
          rw [i64_cMin, i64_cMax]; constructor <;> omega)) := by
    have := i64_sub_val rem (Std.I64.ofInt (rows.val + 1) (by rw [i64_cMin, i64_cMax]; constructor <;> omega))
      (by rw [hiv2]; omega) (by rw [hiv2]; omega)
    simp only [hiv2] at this
    exact this
  rw [hsub]
  rw [Std.pure_bind, Std.pure_bind]

/-- Doubling `T k` clears the division, since `k * (k + 1)` is always even. -/
theorem T_two_mul (k : Int) : 2 * T k = k * (k + 1) := by
  unfold T
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have : (m + m) * (m + m + 1) = 2 * (m * (2 * m + 1)) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  · subst hm
    have : (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- T(k+1) = T(k) + (k+1) for integers. -/
theorem T_succ (k : Int) : T (k + 1) = T k + (k + 1) := by
  have h1 := T_two_mul (k + 1)
  have h2 := T_two_mul k
  nlinarith [h1, h2]

/-- `T` is monotone on nonnegative integers: adding a natural number does not decrease `T`. -/
theorem T_add_nat (a : Int) (ha : 0 ≤ a) (d : Nat) : T a ≤ T (a + d) := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hcast : (a + (↑(k + 1) : Int)) = (a + ↑k) + 1 := by push_cast; ring
    rw [hcast]
    have hts := T_succ (a + ↑k)
    have hge : 0 ≤ a + ↑k := by positivity
    omega

/-- `T` is monotone on nonnegative integers. -/
theorem T_le (a b : Int) (ha : 0 ≤ a) (hab : a ≤ b) : T a ≤ T b := by
  obtain ⟨d, rfl⟩ : ∃ d : Nat, b = a + d := ⟨(b - a).toNat, by omega⟩
  exact T_add_nat a ha d

/-- `T` is strictly monotone on nonnegative integers. -/
theorem T_lt (a b : Int) (ha : 0 ≤ a) (hab : a < b) : T a < T b := by
  obtain ⟨d, rfl⟩ : ∃ d : Nat, b = a + (d + 1) := ⟨(b - a).toNat - 1, by omega⟩
  have h1 := T_add_nat a ha d
  have hts := T_succ (a + ↑d)
  have hge : 0 ≤ a + ↑d := by positivity
  have hcast : a + ((d : Int) + 1) = a + ↑d + 1 := by ring
  rw [hcast]
  push_cast at h1
  omega

/-- Termination case: when there are not enough coins to build the next row,
    the loop returns `ok rows`. -/
theorem arrange_coins_loop_term (rows rem : Std.I64)
    (hrows : 0 ≤ rows.val) (hrows_lt : rows.val + 1 < 2^63)
    (hcond : ¬ (rows.val + 1 ≤ rem.val)) :
    arrange_coins_loop rows rem = ok rows := by
  rw [arrange_coins_loop_step, arrange_coins_loop_body_step]
  have hadd : rows + iOne = ok (Std.I64.ofInt (rows.val + 1) (by rw [i64_cMin, i64_cMax]; constructor <;> omega)) := by
    have h := i64_add_val rows iOne (by rw [iOne_val]; omega) (by rw [iOne_val]; omega)
    simp only [iOne_val] at h
    exact h
  rw [hadd, Std.pure_bind]
  have hiv : (Std.I64.ofInt (rows.val + 1) (by rw [i64_cMin, i64_cMax]; constructor <;> omega)).val
      = rows.val + 1 :=
    Aeneas.Std.IScalar.ofInt_val_eq
      (Aeneas.Std.IScalar.bound_suffices IScalarTy.I64 (rows.val + 1)
        ⟨by rw [i64_cMin]; omega, by rw [i64_cMax]; omega⟩)
  have hcond' : ¬ (Std.I64.ofInt (rows.val + 1) (by rw [i64_cMin, i64_cMax]; constructor <;> omega) ≤ rem) := by
    apply fun hc => hcond (by
      have := (IScalar.le_equiv _ _).mp hc
      rw [hiv] at this; exact this)
  rw [if_neg hcond', Std.pure_bind]

/-- Correctness of the staircase loop: given a result `r`, there is a nonnegative
    `leftover` bounded by `r.val`, and the coin count is preserved. -/
theorem arrange_coins_loop_correct (rows rem : Std.I64)
    (hrows : 0 ≤ rows.val) (hrows_lt : rows.val + 1 < 2^63) (hrem : 0 ≤ rem.val)
    (hrem_small : rem.val < 2^31) (r : Std.I64)
    (hr : arrange_coins_loop rows rem = ok r) :
    ∃ leftover : Int, 0 ≤ leftover ∧ leftover ≤ r.val ∧ rows.val ≤ r.val ∧
      T rows.val + rem.val = T r.val + leftover := by
  generalize hn : rem.toNat = n
  induction n using Nat.strong_induction_on generalizing rows rem with
  | _ n ih =>
    subst hn
    by_cases hcond : rows.val + 1 ≤ rem.val
    · -- step case
      have hrem2 : rem.val < 2^63 := by omega
      rw [arrange_coins_loop_iter_succ rows rem hrows hrem2 hcond] at hr
      set rows' := Std.I64.ofInt (rows.val + 1) (by rw [i64_cMin, i64_cMax]; constructor <;> omega) with hrows'def
      set rem' := Std.I64.ofInt (rem.val - (rows.val + 1)) (by
          rw [i64_cMin, i64_cMax]; constructor <;> omega) with hrem'def
      have hvrows : rows'.val = rows.val + 1 :=
        Aeneas.Std.IScalar.ofInt_val_eq
          (Aeneas.Std.IScalar.bound_suffices IScalarTy.I64 (rows.val + 1)
            ⟨by rw [i64_cMin]; omega, by rw [i64_cMax]; omega⟩)
      have hvrem : rem'.val = rem.val - (rows.val + 1) :=
        Aeneas.Std.IScalar.ofInt_val_eq
          (Aeneas.Std.IScalar.bound_suffices IScalarTy.I64 (rem.val - (rows.val + 1))
            ⟨by rw [i64_cMin]; omega, by rw [i64_cMax]; omega⟩)
      have hrows' : 0 ≤ rows'.val := by rw [hvrows]; omega
      have hrows'lt : rows'.val + 1 < 2^63 := by rw [hvrows]; omega
      have hrem' : 0 ≤ rem'.val := by rw [hvrem]; omega
      have hrem'small : rem'.val < 2^31 := by rw [hvrem]; omega
      have htoNat : rem'.toNat < rem.toNat := by
        have e2 : rem.toNat = rem.val := Int.toNat_of_nonneg hrem
        have e3 : rem'.toNat = rem'.val := Int.toNat_of_nonneg hrem'
        omega
      obtain ⟨leftover, hl0, hlr, hrowsr, hbal⟩ :=
        ih rem'.toNat htoNat rows' rem' hrows' hrows'lt hrem' hrem'small hr rfl
      refine ⟨leftover, hl0, hlr, ?_, ?_⟩
      · omega
      · have hts : T (rows.val + 1) = T rows.val + (rows.val + 1) := T_succ rows.val
        rw [hvrows] at hbal
        rw [hts] at hbal
        omega
    · -- termination case
      rw [arrange_coins_loop_term rows rem hrows hrows_lt hcond] at hr
      have hreq : r = rows := by aesop
      subst hreq
      refine ⟨rem.val, hrem, ?_, le_refl _, ?_⟩
      · omega
      · ring

/-- Whenever arrange_coins(n) returns r and arrange_coins(n+1) returns s, the difference s - r is either 0 or 1.
  Preconditions: The value of n is an integer with 1 <= n < 2147483647. -/
theorem spec_13 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) (r s : Std.I64)
    (hr : arrange_coins n = ok r) (hs : arrange_coins (succ n h1 h2) = ok s) :
    s.val - r.val = 0 ∨ s.val - r.val = 1 := by
  -- zero value
  have hzero : (0#i64).val = 0 := rfl
  -- apply correctness to n
  have hr' : arrange_coins_loop (0#i64) n = ok r := hr
  have hcorr1 := arrange_coins_loop_correct (0#i64) n
    (by rw [hzero])
    (by rw [hzero]; norm_num)
    (by omega)
    (by omega)
    r hr'
  -- apply correctness to n+1
  have hs' : arrange_coins_loop (0#i64) (succ n h1 h2) = ok s := hs
  have hcorr2 := arrange_coins_loop_correct (0#i64) (succ n h1 h2)
    (by rw [hzero])
    (by rw [hzero]; norm_num)
    (by simp only [succ_val]; omega)
    (by simp only [succ_val]; omega)
    s hs'
  obtain ⟨lo, hl0, hlo_r, hr0, hbal1⟩ := hcorr1
  obtain ⟨lo2, hl02, hlo2_s, hs0, hbal2⟩ := hcorr2
  -- simplify T 0 = 0
  have hT0 : T (0#i64).val = 0 := by rw [hzero]; decide
  rw [hT0] at hbal1
  rw [hT0] at hbal2
  have hsn : (succ n h1 h2).val = n.val + 1 := succ_val n h1 h2
  rw [hsn] at hbal2
  -- n.val = T r.val + lo
  have he1 : n.val = T r.val + lo := by simpa using hbal1
  have he2 : n.val + 1 = T s.val + lo2 := by simpa using hbal2
  -- bounds
  have hr_le : T r.val ≤ n.val := by omega
  have hr_ub : n.val ≤ T r.val + r.val := by omega
  have hs_le : T s.val ≤ n.val + 1 := by omega
  have hs_ub : n.val + 1 ≤ T s.val + s.val := by omega
  -- show r.val ≤ s.val and s.val ≤ r.val + 1
  have hge : r.val ≤ s.val := by
    by_contra hc
    push_neg at hc
    -- s.val ≤ r.val - 1
    have hle1 := T_le s.val (r.val - 1) (by omega) (by omega)
    have hts := T_succ (r.val - 1)
    have hrp : r.val - 1 + 1 = r.val := by omega
    rw [hrp] at hts
    -- T s.val ≤ T(r.val-1); T r.val = T(r.val-1) + r.val
    omega
  have hle : s.val ≤ r.val + 1 := by
    by_contra hc
    push_neg at hc
    -- r.val + 2 ≤ s.val
    have hlt := T_le (r.val + 2) s.val (by omega) (by omega)
    have hts1 := T_succ r.val
    have hts2 := T_succ (r.val + 1)
    have hrp : r.val + 1 + 1 = r.val + 2 := by ring
    rw [hrp] at hts2
    -- T(r.val+2) = T(r.val+1) + (r.val+2) = T r.val + (r.val+1) + (r.val+2)
    omega
  omega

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
