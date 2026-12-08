import Aegis.ArrangeCoins.Code.Funs

/-
Proof of `spec_2` (arranging-coins).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.ArrangeCoins.arrange_coins`

LeetCode problem `arranging-coins`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow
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

/-- The body computes the next control-flow value. -/
theorem arrange_coins_loop_body (rows remaining : Std.I64) :
    Aegis.ArrangeCoins.arrange_coins_loop.body rows remaining =
      (do
        let i ← rows + 1#i64
        if i ≤ remaining
        then let remaining1 ← remaining - i
             ok (ControlFlow.cont (i, remaining1))
        else ok (ControlFlow.done rows)) := by
  rw [Aegis.ArrangeCoins.arrange_coins_loop.body.eq_def]

theorem arrange_coins_loop_step (rows remaining : Std.I64) :
    Aegis.ArrangeCoins.arrange_coins_loop rows remaining =
      (do let r ← Aegis.ArrangeCoins.arrange_coins_loop.body rows remaining
          match r with
            | ControlFlow.cont x => Aegis.ArrangeCoins.arrange_coins_loop x.1 x.2
            | ControlFlow.done x => ok x) := by
  rw [Aegis.ArrangeCoins.arrange_coins_loop.eq_def, Aeneas.Std.loop.eq_def]
  simp only [Aegis.ArrangeCoins.arrange_coins_loop.eq_def]
  congr 1
  funext r
  cases r <;> rfl

theorem add_one_eq_ok (rows : Std.I64) (h0 : 0 ≤ rows.val) (h : rows.val + 1 ≤ 2^63 - 1) :
    (rows + 1#i64 : Result Std.I64) =
      ok (Std.I64.ofInt (rows.val + 1) (by
        simp [Aeneas.Std.IScalar.cMin, Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin,
          Aeneas.Std.IScalar.rMax, Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax]
        omega)) := by
  unfold Aeneas.Std.instHAddIScalarResult
  show Aeneas.Std.IScalar.add rows _ = _
  unfold Aeneas.Std.IScalar.add
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  unfold Aeneas.Std.IScalar.check_bounds
  have hbits : Aeneas.Std.IScalarTy.I64.numBits = 64 := by rfl
  have hlit : ((↑(1#i64) : Std.I64) : Int) = 1 := by rfl
  have hcond : decide (-2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ (↑rows + ↑(1#i64) : Int) ∧
      ((↑rows + ↑(1#i64) : Int)) < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) = true := by
    rw [hbits, hlit, Bool.decide_iff]
    refine ⟨by omega, by omega⟩
  rw [dif_pos hcond]
  rfl

theorem sub_eq_ok (remaining i : Std.I64) (h0 : 0 ≤ remaining.val - i.val)
    (h : remaining.val - i.val ≤ 2^63 - 1) :
    (remaining - i : Result Std.I64) =
      ok (Std.I64.ofInt (remaining.val - i.val) (by
        simp [Aeneas.Std.IScalar.cMin, Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin,
          Aeneas.Std.IScalar.rMax, Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax]
        omega)) := by
  unfold Aeneas.Std.instHSubIScalarResult
  show Aeneas.Std.IScalar.sub remaining _ = _
  unfold Aeneas.Std.IScalar.sub
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  unfold Aeneas.Std.IScalar.check_bounds
  have hbits : Aeneas.Std.IScalarTy.I64.numBits = 64 := by rfl
  have hcond : decide (-2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤
      ((↑remaining - ↑i) : Int) ∧ ((↑remaining - ↑i) : Int) < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) = true := by
    rw [hbits, Bool.decide_iff]
    refine ⟨by omega, by omega⟩
  rw [dif_pos hcond]
  rfl

/-- The body reduction in the continuing case. -/
theorem body_cont (rows remaining : Std.I64)
    (h0 : 0 ≤ rows.val) (h : rows.val + 1 ≤ 2^63 - 1)
    (hlt : (rows.val + 1 : Int) ≤ remaining.val)
    (hhi : remaining.val ≤ 2^63 - 1) :
    ∃ a b : Std.I64, a.val = rows.val + 1 ∧ b.val = remaining.val - (rows.val + 1) ∧
      Aegis.ArrangeCoins.arrange_coins_loop.body rows remaining =
        ok (ControlFlow.cont (a, b)) := by
  have hadd : (rows + 1#i64 : Result Std.I64) =
      ok (Std.I64.ofInt (rows.val + 1) (by simp [Aeneas.Std.IScalar.cMin, Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin, Aeneas.Std.IScalar.rMax, Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax]; omega)) := add_one_eq_ok rows h0 h
  set a : Std.I64 := Std.I64.ofInt (rows.val + 1) (by simp [Aeneas.Std.IScalar.cMin, Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin, Aeneas.Std.IScalar.rMax, Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax]; omega) with ha
  have ha_val : a.val = rows.val + 1 := by
    rw [ha]
    simp only [Aeneas.Std.I64.ofInt, Aeneas.Std.IScalar.ofInt, Aeneas.Std.IScalar.val,
      Aeneas.Std.IScalar.ofIntCore_bv, BitVec.toInt_ofInt, Aeneas.Std.IScalarTy.numBits]
    have hv : rows.bv.toInt = (rows.val : Int) := Aeneas.Std.IScalar.bv_toInt_eq rows
    have h3 : rows.bv.toInt + 1 < 2 ^ 63 := by omega
    have h4 : -(2 ^ 63) ≤ rows.bv.toInt + 1 := by omega
    exact Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds' 64 (rows.bv.toInt + 1) (by norm_num)
      (by simpa using h4) (by simpa using h3)
  set b : Std.I64 := Std.I64.ofInt (remaining.val - a.val) (by simp [Aeneas.Std.IScalar.cMin, Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin, Aeneas.Std.IScalar.rMax, Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax]; omega) with hb
  have hb_val : b.val = remaining.val - (rows.val + 1) := by
    have hbv : b.val = remaining.val - a.val := by
      rw [hb]
      simp only [Aeneas.Std.I64.ofInt, Aeneas.Std.IScalar.ofInt, Aeneas.Std.IScalar.val,
        Aeneas.Std.IScalar.ofIntCore_bv, BitVec.toInt_ofInt, Aeneas.Std.IScalarTy.numBits]
      have hv : remaining.bv.toInt = (remaining.val : Int) := Aeneas.Std.IScalar.bv_toInt_eq remaining
      have ha : a.bv.toInt = (a.val : Int) := Aeneas.Std.IScalar.bv_toInt_eq a
      have h3 : remaining.bv.toInt - a.bv.toInt < 2 ^ 63 := by
        rw [hv, ha]; omega
      have h4 : -(2 ^ 63) ≤ remaining.bv.toInt - a.bv.toInt := by
        rw [hv, ha]; omega
      exact Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds' 64
        (remaining.bv.toInt - a.bv.toInt) (by norm_num) (by simpa using h4)
        (by simpa using h3)
    rw [hbv, ha_val]
  refine ⟨a, b, ha_val, hb_val, ?_⟩
  have hle : a ≤ remaining ↔ (rows.val + 1 : Int) ≤ remaining.val := by
    rw [IScalar.le_equiv, ha_val]
  have hcond : a ≤ remaining := by rw [hle]; exact hlt
  have hsub : (remaining - a : Result Std.I64) = ok b := by
    exact sub_eq_ok remaining a (by rw [ha_val]; omega) (by rw [ha_val]; omega)
  rw [arrange_coins_loop_body, hadd]
  have key := bind_tc_ok a
    (fun i => if i ≤ remaining then
      ((remaining - i) >>= fun remaining1 => ok (ControlFlow.cont (i, remaining1)))
      else ok (ControlFlow.done rows))
  refine key.trans ?_
  rw [if_pos hcond, hsub]
  exact bind_tc_ok b (fun r => ok (ControlFlow.cont (a, r)))

/-- The body reduction in the terminating case. -/
theorem body_done (rows remaining : Std.I64)
    (h0 : 0 ≤ rows.val) (h : rows.val + 1 ≤ 2^63 - 1)
    (hge : remaining.val < rows.val + 1) :
    ∃ r : Std.I64, r = rows ∧
      Aegis.ArrangeCoins.arrange_coins_loop.body rows remaining =
        ok (ControlFlow.done r) := by
  refine ⟨rows, rfl, ?_⟩
  have hadd : (rows + 1#i64 : Result Std.I64) =
      ok (Std.I64.ofInt (rows.val + 1) (by simp [Aeneas.Std.IScalar.cMin, Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin, Aeneas.Std.IScalar.rMax, Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax]; omega)) := add_one_eq_ok rows h0 h
  set a : Std.I64 := Std.I64.ofInt (rows.val + 1) (by simp [Aeneas.Std.IScalar.cMin, Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin, Aeneas.Std.IScalar.rMax, Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax]; omega) with ha
  have ha_val : a.val = rows.val + 1 := by
    rw [ha]
    simp only [Aeneas.Std.I64.ofInt, Aeneas.Std.IScalar.ofInt, Aeneas.Std.IScalar.val,
      Aeneas.Std.IScalar.ofIntCore_bv, BitVec.toInt_ofInt, Aeneas.Std.IScalarTy.numBits]
    have hv : rows.bv.toInt = (rows.val : Int) := Aeneas.Std.IScalar.bv_toInt_eq rows
    have h3 : rows.bv.toInt + 1 < 2 ^ 63 := by omega
    have h4 : -(2 ^ 63) ≤ rows.bv.toInt + 1 := by omega
    exact Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds' 64 (rows.bv.toInt + 1) (by norm_num)
      (by simpa using h4) (by simpa using h3)
  have hle : a ≤ remaining ↔ (rows.val + 1 : Int) ≤ remaining.val := by
    rw [IScalar.le_equiv, ha_val]
  have hcond : ¬ (a ≤ remaining) := by
    rw [hle]; omega
  rw [arrange_coins_loop_body, hadd]
  have key := bind_tc_ok a
    (fun i => if i ≤ remaining then
      ((remaining - i) >>= fun remaining1 => ok (ControlFlow.cont (i, remaining1)))
      else ok (ControlFlow.done rows))
  refine key.trans ?_
  rw [if_neg hcond]

/-- The loop always terminates with an `ok` result, under a bound keeping values small. -/
theorem arrange_coins_loop_ok (m : Nat) :
    ∀ rows remaining : Std.I64, remaining.val.toNat = m →
      0 ≤ rows.val → 0 ≤ remaining.val → rows.val + remaining.val ≤ 2^62 →
      ∃ r : Std.I64, Aegis.ArrangeCoins.arrange_coins_loop rows remaining = ok r := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro rows remaining hrem hrows hrem0 hbound
    by_cases hcont : (rows.val + 1 : Int) ≤ remaining.val
    · -- continuing case
      have hhi : remaining.val ≤ 2^63 - 1 := by omega
      have hrows1 : rows.val + 1 ≤ 2^63 - 1 := by omega
      obtain ⟨a, b, ha_val, hb_val, hbody⟩ :=
        body_cont rows remaining hrows hrows1 hcont hhi
      have hrem_b : 0 ≤ b.val := by omega
      have ha_val1 : 0 ≤ a.val := by omega
      have hsum : a.val + b.val ≤ 2^62 := by omega
      -- new remaining value is strictly smaller
      have hsmaller : b.val.toNat < m := by
        rw [← hrem, hb_val]; omega
      obtain ⟨r, hr⟩ := ih b.val.toNat hsmaller a b rfl ha_val1 hrem_b hsum
      refine ⟨r, ?_⟩
      rw [arrange_coins_loop_step, hbody]
      exact (bind_tc_ok (ControlFlow.cont (a, b))
        (fun r => match r with
          | ControlFlow.cont (x : Std.I64 × Std.I64) =>
              Aegis.ArrangeCoins.arrange_coins_loop x.1 x.2
          | ControlFlow.done x => ok x)).trans hr
    · -- terminating case
      have hge : remaining.val < rows.val + 1 := by omega
      have hhi : remaining.val ≤ 2^63 - 1 := by omega
      have hrows1 : rows.val + 1 ≤ 2^63 - 1 := by omega
      obtain ⟨r, hr_eq, hbody⟩ := body_done rows remaining hrows hrows1 hge
      refine ⟨r, ?_⟩
      rw [arrange_coins_loop_step, hbody]
      exact (bind_tc_ok (ControlFlow.done r)
        (fun s => match s with
          | ControlFlow.cont (x : Std.I64 × Std.I64) =>
              Aegis.ArrangeCoins.arrange_coins_loop x.1 x.2
          | ControlFlow.done x => ok x)).trans (by rw [hr_eq])

/-- For every such n, the function returns some result r; it does not fail, panic, or overflow.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_2 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) :
    ∃ r : Std.I64, arrange_coins n = ok r := by
  have h0 : (0 : Int) ≤ (0#i64 : Std.I64).val := by rfl
  have hrem0 : (0 : Int) ≤ n.val := by omega
  have hbound : (0#i64 : Std.I64).val + n.val ≤ 2^62 := by
    simp only [show ((0#i64 : Std.I64).val = 0) from rfl]; omega
  obtain ⟨r, hr⟩ :=
    arrange_coins_loop_ok n.val.toNat 0#i64 n rfl h0 hrem0 hbound
  exact ⟨r, by rw [show arrange_coins n = Aegis.ArrangeCoins.arrange_coins_loop 0#i64 n from rfl]; exact hr⟩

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
  sorry

theorem spec_15_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) (k : Int) (hk1 : r.val < k) (hk2 : k ≤ 65536), T k > n.val) := by
  sorry

end AegisSpec.ArrangeCoins
