import Aegis.ArrangeCoins.Code.Funs

/-
Proof of `spec_15` (arranging-coins).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from LrlEnv.ArrangeCoinsChar

/-!
# Operational lemmas for `Aegis.ArrangeCoins.arrange_coins`

These develop the step equation and a correctness characterization of the
underlying while-loop `arrange_coins_loop`, used to prove the specifications
in `Specs.lean`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace LrlEnv.ArrangeCoinsChar

/-- `tryMk` succeeds (reduces to `ok`) when the value is in range. -/
theorem tryMk_in {ty : Aeneas.Std.IScalarTy} (x : Int)
    (h : -2 ^ (ty.numBits - 1) ≤ x ∧ x < 2 ^ (ty.numBits - 1)) :
    Aeneas.Std.IScalar.tryMk ty x = ok (Aeneas.Std.IScalar.ofIntCore x h) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt Aeneas.Std.Result.ofOption
  rcases h with ⟨hl, hr⟩
  norm_num
  rw [dif_pos (by constructor <;> omega)]

/-- The monadic `rows + 1#i64` equals `tryMk` of `rows.val + 1`. -/
theorem add_one_val (rows : Std.I64) :
    (rows + 1#i64 : Result Std.I64) =
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (rows.val + 1) := by
  unfold Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalar.add
  norm_num

/-- The monadic `a - b` equals `tryMk` of `a.val - b.val`. -/
theorem sub_val (a b : Std.I64) :
    (a - b : Result Std.I64) =
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val - b.val) := by
  unfold Aeneas.Std.instHSubIScalarResult Aeneas.Std.IScalar.sub
  norm_num

/-- Value of `ofIntCore` on an in-range integer. -/
theorem ofIntCore_val {ty : Aeneas.Std.IScalarTy} (x : Int)
    (h : -2 ^ (ty.numBits - 1) ≤ x ∧ x < 2 ^ (ty.numBits - 1)) :
    (Aeneas.Std.IScalar.ofIntCore x h).val = x :=
  Aeneas.Std.IScalar.ofInt_val_eq h

/-- The comparison on `I64` is a comparison on values. -/
theorem le_iff_val (a b : Std.I64) : (a ≤ b) ↔ (a.val ≤ b.val) :=
  Aeneas.Std.IScalar.le_equiv a b

/-- One unfolding step of the loop body. -/
theorem arrange_coins_loop_body_eq (rows remaining : Std.I64) :
    Aegis.ArrangeCoins.arrange_coins_loop.body rows remaining =
      (do
        let i ← rows + 1#i64
        if i ≤ remaining
        then let remaining1 ← remaining - i
             ok (cont (i, remaining1))
        else ok (done rows)) := by
  rfl

/-- One unfolding step of `arrange_coins_loop`, as a match on the body result. -/
theorem arrange_coins_loop_step_match (rows remaining : Std.I64) :
    Aegis.ArrangeCoins.arrange_coins_loop rows remaining =
      (do let r ← Aegis.ArrangeCoins.arrange_coins_loop.body rows remaining
          match r with
            | cont x => Aegis.ArrangeCoins.arrange_coins_loop x.1 x.2
            | done x => ok x) := by
  rw [Aegis.ArrangeCoins.arrange_coins_loop.eq_def, Aeneas.Std.loop.eq_def]
  simp only [Aegis.ArrangeCoins.arrange_coins_loop.eq_def, Prod.mk.eta]
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- Associativity for `Aeneas.Std.bind` on `Result`. -/
theorem std_bind_assoc {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ) :
    Aeneas.Std.bind (Aeneas.Std.bind x f) g =
      Aeneas.Std.bind x (fun a => Aeneas.Std.bind (f a) g) :=
  bind_assoc x f g

/-- The loop step, matching the body structure: the subtraction is only computed
    in the `i ≤ remaining` branch. -/
theorem loop_step (rows remaining : Std.I64) :
    Aegis.ArrangeCoins.arrange_coins_loop rows remaining =
      (rows + 1#i64 : Result Std.I64) >>= fun i =>
        if i ≤ remaining then
          (remaining - i : Result Std.I64) >>= fun r => Aegis.ArrangeCoins.arrange_coins_loop i r
        else ok rows := by
  rw [arrange_coins_loop_step_match, arrange_coins_loop_body_eq]
  generalize (rows + 1#i64 : Result Std.I64) = i0
  rw [std_bind_assoc]
  congr 1
  funext i
  by_cases hc : i ≤ remaining
  · simp only [hc, ite_true]
    rw [std_bind_assoc]
    congr 1
    funext a
    rw [Std.pure_bind]
  · simp only [hc, ite_false]
    rw [Std.pure_bind]

/-- `T` as a function on `Int`. -/
def T (k : Int) : Int := k * (k + 1) / 2

/-- Recurrence for the triangular-number function `T`, valid for all integers. -/
theorem T_succ (k : Int) : T (k + 1) = T k + k + 1 := by
  unfold T
  have h1 : k * (k + 1) % 2 = 0 := by
    rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · subst ht; ring_nf; omega
    · subst ht; ring_nf; omega
  have h2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

/-- `T` is monotone on nonnegative integers. -/
theorem T_mono (a b : Int) (ha : 0 ≤ a) (hab : a ≤ b) : T a ≤ T b := by
  -- induction on the gap `b - a`
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d := ⟨(b - a).toNat, by omega⟩
  clear hab
  induction d with
  | zero => simp
  | succ d IH =>
    have hstep : T (a + (d : Int) + 1) = T (a + (d : Int)) + (a + (d : Int)) + 1 := by
      have := T_succ (a + (d : Int)); simpa using this
    have hge : 0 ≤ a + (d : Int) := by positivity
    have : T (a + (d : Int)) ≤ T (a + ((d : Int) + 1)) := by
      rw [show a + ((d : Int) + 1) = a + (d : Int) + 1 by ring, hstep]; omega
    calc T a ≤ T (a + (d : Int)) := IH
      _ ≤ T (a + ((d : Int) + 1)) := this

/-- Characterization of the loop: if it terminates with `ok r`, then the number
    of rows is at most `r`, the remaining coins are nonnegative, and the total
    number of coins used (`remaining` plus those in the `rows` rows) is strictly
    below `T (r + 1)`. Proof by strong induction on `remaining.val.toNat`. -/
theorem loop_char (m : ℕ) :
    ∀ rows remaining : Std.I64, 0 ≤ rows.val → remaining.val.toNat = m → 0 ≤ remaining.val →
      ∀ r : Std.I64, Aegis.ArrangeCoins.arrange_coins_loop rows remaining = ok r →
        0 ≤ rows.val ∧ 0 ≤ remaining.val ∧ rows.val ≤ r.val ∧
          remaining.val + T rows.val < T (r.val + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro rows remaining hrows0 hrem hpos0 r hloop
    -- unfold one step
    rw [loop_step] at hloop
    -- the `rows + 1` step computes `tryMk (rows.val + 1)`
    rw [add_one_val] at hloop
    by_cases hbounds : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ rows.val + 1 ∧
        rows.val + 1 < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)
    · -- in range: the tryMk succeeds
      rw [tryMk_in _ hbounds, bind_tc_ok] at hloop
      set i : Std.I64 := Aeneas.Std.IScalar.ofIntCore (rows.val + 1) hbounds with hi
      have hiv : i.val = rows.val + 1 := ofIntCore_val _ _
      -- case on the condition
      by_cases hc : i ≤ remaining
      · -- cont branch: recurse
        simp only [hc, if_true] at hloop
        -- the subtraction `remaining - i` is in range
        have hcval : i.val ≤ remaining.val := (le_iff_val i remaining).mp hc
        have hi0 : 0 ≤ i.val := by rw [hiv]; omega
        have hnb : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ remaining.val - i.val ∧
            remaining.val - i.val < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) := by
          have h64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
          have hub : remaining.val < 2 ^ 63 := by
            have h := BitVec.toInt_lt (w := 64) (x := remaining.bv)
            have h2 : remaining.bv.toInt = remaining.val :=
              Aeneas.Std.IScalar.bv_toInt_eq remaining
            omega
          have hval : (2 : Int) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
            rw [h64]; norm_num
          have h63 : (2 : Int) ^ 63 = 9223372036854775808 := by norm_num
          rw [hval]
          constructor
          · omega
          · omega
        rw [sub_val, tryMk_in _ hnb, bind_tc_ok] at hloop
        set r' : Std.I64 := Aeneas.Std.IScalar.ofIntCore (remaining.val - i.val) hnb with hr'
        have hr'v : r'.val = remaining.val - i.val := ofIntCore_val _ _
        -- apply the induction hypothesis
        have hlt : (remaining.val - i.val).toNat < m := by
          rw [← hrem]; omega
        have heq : r'.val.toNat = (remaining.val - i.val).toNat := by rw [hr'v]
        have hposr' : 0 ≤ r'.val := by rw [hr'v]; omega
        obtain ⟨hi0r, hpos, hle, hstrict⟩ := IH _ hlt i r' hi0 heq hposr' r hloop
        -- hi0r : 0 ≤ i.val, hpos : 0 ≤ r'.val,  hle : i.val ≤ r.val,
        -- hstrict : r'.val + T i.val < T (r.val + 1)
        refine ⟨?_, ?_, ?_, ?_⟩
        · -- 0 ≤ rows.val
          omega
        · -- 0 ≤ remaining.val
          omega
        · -- rows.val ≤ r.val
          have : i.val ≤ r.val := hle
          omega
        · -- remaining.val + T rows.val < T (r.val + 1)
          have hirow : i.val = rows.val + 1 := hiv
          have hT : T i.val = T rows.val + rows.val + 1 := by
            rw [hirow]; exact T_succ rows.val
          have key : remaining.val + T rows.val = r'.val + T i.val := by
            rw [hr'v, hT, hirow]; omega
          rw [key]
          exact hstrict
      · -- done branch: termination
        simp only [hc, if_false] at hloop
        -- hloop : ok rows = ok r, so r = rows
        have hrrows : r = rows := by
          have h := hloop
          simpa using h.symm
        -- condition failed: remaining.val < i.val = rows.val + 1
        have hlt : remaining.val < i.val := by
          by_contra hge
          exact hc ((le_iff_val i remaining).mpr (not_lt.mp hge))
        refine ⟨hrows0, hpos0, hrrows ▸ le_refl _, ?_⟩
        -- remaining.val + T rows.val < T (rows.val + 1)
        have hirow : i.val = rows.val + 1 := hiv
        rw [hrrows, T_succ]
        omega
    · -- out of range: tryMk fails, contradicting the `ok r` result
      exfalso
      -- tryMk (rows.val + 1) errors, so the whole step errors, contradicting ok r
      have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (rows.val + 1) = true → False := by
        intro hb
        rw [Aeneas.Std.IScalar.check_bounds, decide_eq_true_eq] at hb
        exact hbounds hb
      have hbad : ¬ (Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (rows.val + 1) >>=
          (fun i => if i ≤ remaining then (remaining - i : Result Std.I64) >>=
            (fun r => Aegis.ArrangeCoins.arrange_coins_loop i r) else ok rows) = ok r) := by
        unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt Aeneas.Std.Result.ofOption
        rw [dif_neg hb]
        simp
      exact hbad hloop

end LrlEnv.ArrangeCoinsChar

end -- LrlEnv.ArrangeCoinsChar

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
  -- unfold the loop and apply the characterization with `rows = 0`, `remaining = n`
  have hloop : Aegis.ArrangeCoins.arrange_coins_loop (0#i64) n = ok r := hr
  have hzero : (0#i64 : Std.I64).val = 0 := rfl
  obtain ⟨_, _, _, hstrict⟩ :=
    LrlEnv.ArrangeCoinsChar.loop_char n.val.toNat (0#i64 : Std.I64) n
      (by rw [hzero]) rfl (by omega) r hloop
  -- hstrict : n.val + T 0.val < T (r.val + 1)   (with the library `T`)
  -- the library `T` agrees with the local `T` on all integers
  have hTeq : ∀ j : Int, LrlEnv.ArrangeCoinsChar.T j = T j := by
    intro j; rfl
  rw [hTeq, hTeq] at hstrict
  -- hstrict : n.val + T (0#i64).val < T (r.val + 1)
  have hT0 : T ((0#i64 : Std.I64).val) = 0 := by rw [hzero]; rfl
  rw [hT0] at hstrict
  -- hstrict : n.val + 0 < T (r.val + 1), i.e. n.val < T (r.val + 1)
  have hlt : n.val < T (r.val + 1) := by simpa using hstrict
  -- monotonicity: r.val + 1 ≤ k, both nonnegative, so T (r.val + 1) ≤ T k
  have hmono : T (r.val + 1) ≤ T k := by
    apply LrlEnv.ArrangeCoinsChar.T_mono
    · omega
    · omega
  omega

theorem spec_15_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) (k : Int) (hk1 : r.val < k) (hk2 : k ≤ 65536), T k > n.val) := by
  sorry



end AegisSpec.ArrangeCoins
