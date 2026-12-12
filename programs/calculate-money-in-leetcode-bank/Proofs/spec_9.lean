import Aegis.TotalMoney.Code.Funs

/-
Proof of `spec_9` (calculate-money-in-leetcode-bank).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.TotalMoney.AuxLemmas

/-!
# Auxiliary lemmas for `Aegis.TotalMoney.total_money`

These lemmas establish that the computations in the `total_money` loop succeed
(i.e. produce an `ok`-wrapped result) and describe the step relation of the
loop.  They are used to prove `spec_9` (existence of a result).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace AegisSpec.TotalMoneyAux

/-- Unfolding equation for the Aeneas `loop`. -/
theorem loop_eq {α β : Type} (f : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop f x = (do let r ← f x; match r with
      | ControlFlow.cont x => Aeneas.Std.loop f x | ControlFlow.done x => ok x) := by
  rw [Aeneas.Std.loop]
  rfl

/-- Existence of a result for a loop that strictly decreases a natural-number
measure along every `cont` step and never gets stuck. -/
theorem loop_exists {α β : Type} (f : α → Result (ControlFlow α β)) (x : α)
    (m : α → ℕ)
    (hstep : ∀ a, (∃ v, f a = ok (done v)) ∨ (∃ a', f a = ok (cont a') ∧ m a' < m a)) :
    ∃ v, Aeneas.Std.loop f x = ok v := by
  -- strong induction on the measure `m x`
  generalize hm : m x = N
  induction N using Nat.strong_induction_on generalizing x with
  | _ N IH =>
    rcases hstep x with ⟨v, hv⟩ | ⟨x', hx', hlt⟩
    · refine ⟨v, ?_⟩
      rw [loop_eq, hv]
      simp
    · refine ?_
      rw [loop_eq]
      simp only [hx', Aeneas.Std.bind_ok]
      exact IH (m x') (by rw [← hm]; exact hlt) x' rfl
/-- Addition succeeds whenever the result fits in `I64`, with its value. -/
theorem add_ok (x y : Aeneas.Std.I64)
    (h1 : -2 ^ 63 ≤ (x.val : ℤ) + (y.val : ℤ)) (h2 : (x.val : ℤ) + (y.val : ℤ) < 2 ^ 63) :
    ∃ w : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64,
      (x + y : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) = ok w ∧
        ((w : ℤ) = (x.val : ℤ) + (y.val : ℤ)) := by
  have h : (x + y : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) =
      Aeneas.Std.IScalar.add x y := rfl
  rw [h]
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.IScalar.check_bounds
  rw [dif_pos (by simpa using ⟨h1, h2⟩)]
  exact ⟨_, rfl, by simp [IScalar.ofInt_val_eq]⟩

/-- Division by `7` succeeds and is nonnegative when `x` is. -/
theorem div_seven_ok (x : Aeneas.Std.I64) (hx : 0 ≤ (x.val : ℤ)) :
    ∃ w : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64,
      (x / 7#i64 : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) = ok w ∧
        (0 ≤ (w : ℤ)) ∧ ((w : ℤ) ≤ (x.val : ℤ)) ∧
        ((w : ℤ) = (x.val : ℤ).tdiv 7) := by
  have h : (x / 7#i64 : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) =
      Aeneas.Std.IScalar.div x (7#i64) := rfl
  rw [h]
  unfold Aeneas.Std.IScalar.div
  refine ⟨Aeneas.Std.IScalar.mk (x.bv.sdiv (7#IScalarTy.I64.numBits#iscalar)), ?_, ?_, ?_, ?_⟩
  · norm_num
  · show (0 : ℤ) ≤ (x.bv.sdiv (7#IScalarTy.I64.numBits#iscalar)).toInt
    rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inr (by decide))]
    have h7 : ((↑(7#IScalarTy.I64.numBits#iscalar) : BitVec 64)).toInt = 7 := by decide
    rw [h7]
    exact Int.tdiv_nonneg hx (by norm_num)
  · show (x.bv.sdiv (7#IScalarTy.I64.numBits#iscalar)).toInt ≤ (x.val : ℤ)
    rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inr (by decide))]
    have h7 : ((↑(7#IScalarTy.I64.numBits#iscalar) : BitVec 64)).toInt = 7 := by decide
    rw [h7]
    exact Int.tdiv_le_self 7 hx
  · show (x.bv.sdiv (7#IScalarTy.I64.numBits#iscalar)).toInt = (x.val : ℤ).tdiv 7
    rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inr (by decide))]
    have h7 : ((↑(7#IScalarTy.I64.numBits#iscalar) : BitVec 64)).toInt = 7 := by decide
    rw [h7]
    rfl

/-- Modulo by `7` succeeds and lies in `[0, 7)`. -/
theorem mod_seven_ok (x : Aeneas.Std.I64) (hx : 0 ≤ (x.val : ℤ)) :
    ∃ w : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64,
      (x % 7#i64 : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) = ok w ∧
        (0 ≤ (w : ℤ)) ∧ ((w : ℤ) < 7) ∧ ((w : ℤ) = (x.val : ℤ).tmod 7) := by
  have h : (x % 7#i64 : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) =
      Aeneas.Std.IScalar.rem x (7#i64) := rfl
  rw [h]
  unfold Aeneas.Std.IScalar.rem
  norm_num
  refine ⟨?_, ?_, ?_⟩
  · show (0 : ℤ) ≤ (x.bv.srem (7#IScalarTy.I64.numBits#iscalar)).toInt
    rw [BitVec.toInt_srem]
    have h7 : ((↑(7#IScalarTy.I64.numBits#iscalar) : BitVec 64)).toInt = 7 := by decide
    rw [h7]
    exact Int.tmod_nonneg 7 hx
  · show (x.bv.srem (7#IScalarTy.I64.numBits#iscalar)).toInt < 7
    rw [BitVec.toInt_srem]
    have h7 : ((↑(7#IScalarTy.I64.numBits#iscalar) : BitVec 64)).toInt = 7 := by decide
    rw [h7]
    exact Int.tmod_lt_of_pos _ (by norm_num)
  · show (x.bv.srem (7#IScalarTy.I64.numBits#iscalar)).toInt = (x.val : ℤ).tmod 7
    rw [BitVec.toInt_srem]
    rfl

/-- The loop body, one step toward termination, when `day < n`. -/
theorem body_step (n total day : Aeneas.Std.I64) (hn : day < n)
    (ht0 : -2 ^ 61 ≤ (total.val : ℤ)) (ht1 : (total.val : ℤ) ≤ 2 ^ 61)
    (hd0pos : 0 ≤ (day.val : ℤ)) (hd1 : (day.val : ℤ) ≤ 2 ^ 61) :
    ∃ (w0 w1 : Aeneas.Std.I64) (p : Aeneas.Std.I64 × Aeneas.Std.I64),
      Aegis.TotalMoney.total_money_loop.body n total day = ok (cont p) ∧
        ((p.2 : ℤ) = (day.val : ℤ) + 1) ∧
        ((p.1 : ℤ) = (total.val : ℤ) + (w0.val : ℤ) + (w1.val : ℤ) + 1) ∧
        (0 ≤ (w0.val : ℤ)) ∧ ((w0.val : ℤ) ≤ (day.val : ℤ)) ∧
        (0 ≤ (w1.val : ℤ)) ∧ ((w1.val : ℤ) < 7) ∧
        ((w0.val : ℤ) * 7 + (w1.val : ℤ) = (day.val : ℤ)) := by
  unfold Aegis.TotalMoney.total_money_loop.body
  rw [if_pos hn]
  -- division by 7
  obtain ⟨w0, heq0, hw0a, hw0b, hw0v⟩ := div_seven_ok day hd0pos
  -- modulo by 7
  obtain ⟨w1, heq1, hw1a, hw1b, hw1v⟩ := mod_seven_ok day hd0pos
  -- total + week
  have hb2a : -2 ^ 63 ≤ (total.val : ℤ) + (w0.val : ℤ) := by nlinarith [hw0a, hd0pos, ht0]
  have hb2b : (total.val : ℤ) + (w0.val : ℤ) < 2 ^ 63 := by nlinarith [hw0b, hd1, ht1]
  obtain ⟨w2, heq2, hw2b⟩ := add_ok total w0 hb2a hb2b
  -- (total+week) + weekday
  have hb3a : -2 ^ 63 ≤ (w2.val : ℤ) + (w1.val : ℤ) := by nlinarith [hw2b, hw1a, hd0pos, ht0]
  have hb3b : (w2.val : ℤ) + (w1.val : ℤ) < 2 ^ 63 := by nlinarith [hw2b, hw1b, hw0b, hd1, ht1]
  obtain ⟨w3, heq3, hw3b⟩ := add_ok w2 w1 hb3a hb3b
  -- ((total+week)+weekday) + 1
  have h1val : ((1#i64 : Aeneas.Std.I64).val : ℤ) = 1 := by decide
  have hb4a : -2 ^ 63 ≤ (w3.val : ℤ) + ((1#i64 : Aeneas.Std.I64).val : ℤ) := by
    nlinarith [hw3b, hw2b, hw1b, hw0b, hd1, ht0, ht1]
  have hb4b : (w3.val : ℤ) + ((1#i64 : Aeneas.Std.I64).val : ℤ) < 2 ^ 63 := by
    nlinarith [hw3b, hw2b, hw1b, hw0b, hd1, ht1]
  obtain ⟨w4, heq4, hw4b⟩ := add_ok w3 (1#i64) hb4a hb4b
  -- day + 1
  have hb5a : -2 ^ 63 ≤ (day.val : ℤ) + ((1#i64 : Aeneas.Std.I64).val : ℤ) := by
    nlinarith [hd0pos]
  have hb5b : (day.val : ℤ) + ((1#i64 : Aeneas.Std.I64).val : ℤ) < 2 ^ 63 := by
    nlinarith [hd1]
  obtain ⟨w5, heq5, hw5b⟩ := add_ok day (1#i64) hb5a hb5b
  refine ⟨w0, w1, (w4, w5), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [heq0, heq1, heq2, heq3, heq4, heq5, Aeneas.Std.bind_ok]
  · show ((w5 : ℤ)) = (day.val : ℤ) + 1
    rw [hw5b, h1val]
  · show ((w4 : ℤ)) = (total.val : ℤ) + (w0.val : ℤ) + (w1.val : ℤ) + 1
    rw [hw4b, hw3b, hw2b, h1val]
  · exact hw0a
  · exact hw0b
  · exact hw1a
  · exact hw1b
  · rw [hw0v, hw1v]; exact Int.tdiv_mul_add_tmod (day.val : ℤ) 7

/-- Per-pair termination claim used by strong induction. -/
private theorem loop_step_exists (n : Aeneas.Std.I64) (hn1000 : n.val ≤ 1000) :
    ∀ (N : ℕ) (p : Aeneas.Std.I64 × Aeneas.Std.I64),
      (n.val - p.2.val).toNat ≤ N →
      (0 ≤ (p.2.val : ℤ)) → (p.2.val : ℤ) ≤ (n.val : ℤ) →
      (0 ≤ (p.1.val : ℤ)) → ((p.1.val : ℤ) ≤ (p.2.val : ℤ) * (p.2.val : ℤ)) →
      ∃ r : Aeneas.Std.I64,
        Aeneas.Std.loop (fun q => Aegis.TotalMoney.total_money_loop.body n q.1 q.2) p = ok r := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro p hmeas hd0pos hdle hd0tot htotq
    by_cases hlt : p.2 < n
    · -- cont step: recurse on the next pair with smaller measure
      obtain ⟨w0, w1, p', hcont, hval, htot, hw0a, hw0b, hw1a, hw1b, hdm⟩ :=
        body_step n p.1 p.2 hlt
          (by nlinarith [hd0pos, htotq, hdle, hn1000])
          (by nlinarith [hd0pos, htotq, hdle, hn1000]) hd0pos
          (by nlinarith [hdle, hn1000])
      have hdlt : p.2.val < n.val := by exact_mod_cast hlt
      -- value of p'.2 increments p.2 by 1 (as ℕ)
      have hpvalN : p'.2.val = p.2.val + 1 := by
        have : (p'.2.val : ℤ) = (p.2.val : ℤ) + 1 := hval
        omega
      have hpval : (p'.2.val : ℤ) = (p.2.val : ℤ) + 1 := hval
      -- measure of p' is strictly smaller
      have hmeas' : (n.val - p'.2.val).toNat < N := by omega
      -- invariants for p'
      have hd0pos' : 0 ≤ (p'.2.val : ℤ) := by omega
      have hdle' : (p'.2.val : ℤ) ≤ (n.val : ℤ) := by omega
      -- total bounds for p'
      have htotval : (p'.1.val : ℤ) = (p.1.val : ℤ) + (w0.val : ℤ) + (w1.val : ℤ) + 1 := htot
      have hd0tot' : 0 ≤ (p'.1.val : ℤ) := by nlinarith [hd0tot, hw0a, hw1a]
      have hdq' : (p'.1.val : ℤ) ≤ (p'.2.val : ℤ) * (p'.2.val : ℤ) := by
        -- p'.1 = total + w0 + w1 + 1 ≤ day² + day + 1 ≤ (day+1)² = p'.2²
        -- and ↑w0 + ↑w1 ≤ ↑p.2 since 7*↑w0 + ↑w1 = ↑p.2 and ↑w0 ≥ 0
        nlinarith [htotq, hpval, hdm, hw0a, hd0pos, hw1a]
      -- recurse via IH on p'
      obtain ⟨r, hr⟩ := IH (n.val - p'.2.val).toNat hmeas' p' le_rfl hd0pos' hdle' hd0tot' hdq'
      refine ⟨r, ?_⟩
      rw [loop_eq, hcont, Aeneas.Std.bind_ok]
      exact hr
    · -- done step
      refine ⟨p.1, ?_⟩
      rw [loop_eq]
      unfold Aegis.TotalMoney.total_money_loop.body
      rw [if_neg hlt]
      simp

/-- The loop runs to completion and produces a result, under the natural
invariants and bounds. -/
theorem total_money_loop_exists (n total day : Aeneas.Std.I64)
    (hn1000 : n.val ≤ 1000) (hn : day ≤ n) (hd0pos : 0 ≤ (day.val : ℤ))
    (hdle : (day.val : ℤ) ≤ (n.val : ℤ))
    (ht0 : 0 ≤ (total.val : ℤ))
    (htotq : (total.val : ℤ) ≤ (day.val : ℤ) * (day.val : ℤ)) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money_loop n total day = ok r := by
  show ∃ r : Aeneas.Std.I64,
    Aeneas.Std.loop (fun q => Aegis.TotalMoney.total_money_loop.body n q.1 q.2)
      (total, day) = ok r
  exact loop_step_exists n hn1000 (n.val - day.val).toNat (total, day) le_rfl
    hd0pos hdle ht0 htotq

end AegisSpec.TotalMoneyAux

end -- Aegis.TotalMoney.AuxLemmas

/-!
# Specifications of `Aegis.TotalMoney.total_money`

LeetCode problem `calculate-money-in-leetcode-bank`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

section Scratch
-- probe division by 7
example (x : Aeneas.Std.I64) :
    (x / 7#i64 : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) =
      ok (Aeneas.Std.IScalar.mk (x.val / (7:ℤ))) := by
  show Aeneas.Std.IScalar.div x (7#i64) = _
  unfold Aeneas.Std.IScalar.div
  norm_num
  sorry
theorem loop_eq {α β : Type} (f : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop f x = (do let r ← f x; match r with
      | ControlFlow.cont x => Aeneas.Std.loop f x | ControlFlow.done x => ok x) := by
  rw [Aeneas.Std.loop]
  rfl

end Scratch

namespace AegisSpec.TotalMoney

def i64OfInt (x : ℤ) : Aeneas.Std.I64 := ⟨BitVec.ofInt 64 x⟩

/-- The function returns a result r and r = Σ_{d=1}^{n} ( ((d-1) / 7) + 1 + ((d-1) mod 7) ), where / is integer division (floor) and mod is the remainder, so 0 <= (d-1) mod 7 < 7.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_1 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧
      r.val = ∑ d ∈ Finset.Icc (1 : ℕ) n.val.toNat,
        (((d : ℤ) - 1) / 7 + 1 + ((d : ℤ) - 1) % 7) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧
      r.val = ∑ d ∈ Finset.Icc (1 : ℕ) n.val.toNat,
        (((d : ℤ) - 1) / 7 + 1 + ((d : ℤ) - 1) % 7)) := by
  sorry

/-- Let q = n / 7 and rem = n mod 7, where / is integer division (floor) and mod is the remainder (0 <= rem < 7). The function returns a result r and r = 7*q*(q+1)/2 + 21*q + rem*(q+1) + rem*(rem-1)/2. The divisions by 2 are exact.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_2 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧
      r.val = (let q := n.val / 7
               let rem := n.val % 7
               7 * q * (q + 1) / 2 + 21 * q + rem * (q + 1) + rem * (rem - 1) / 2) := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧
      r.val = (let q := n.val / 7
               let rem := n.val % 7
               7 * q * (q + 1) / 2 + 21 * q + rem * (q + 1) + rem * (rem - 1) / 2)) := by
  sorry

/-- The function returns a result r and r >= n.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_3 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧ n.val ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧ n.val ≤ r.val) := by
  sorry

/-- The function returns a result r and r <= 74926.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_4 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧ r.val ≤ 74926 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧ r.val ≤ 74926) := by
  sorry

/-- Let r_n be the result returned by total_money(n) and r_{n-1} be the result returned by total_money(n-1). Then r_n - r_{n-1} = ((n-1) / 7) + 1 + ((n-1) mod 7), with / and mod as integer division and remainder.
  Preconditions: 2 <= n <= 1000. -/
theorem spec_5 (n : Aeneas.Std.I64) (hn1 : 2 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ rn rprev : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money n = ok rn ∧
      Aegis.TotalMoney.total_money (i64OfInt (n.val - 1)) = ok rprev ∧
      rn.val - rprev.val = (n.val - 1) / 7 + 1 + (n.val - 1) % 7 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 2 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ rn rprev : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money n = ok rn ∧
      Aegis.TotalMoney.total_money (i64OfInt (n.val - 1)) = ok rprev ∧
      rn.val - rprev.val = (n.val - 1) / 7 + 1 + (n.val - 1) % 7) := by
  sorry

/-- Let r_n = total_money(n) and r_m = total_money(m). Then r_m > r_n.
  Preconditions: 1 <= n < m <= 1000. -/
theorem spec_6 (n m : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hnm : n.val < m.val)
    (hm : m.val ≤ 1000) :
    ∃ rn rm : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money n = ok rn ∧
      Aegis.TotalMoney.total_money m = ok rm ∧
      rn.val < rm.val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (n m : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hnm : n.val < m.val)
    (hm : m.val ≤ 1000), ∃ rn rm : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money n = ok rn ∧
      Aegis.TotalMoney.total_money m = ok rm ∧
      rn.val < rm.val) := by
  sorry

/-- Let r = total_money(7*k) and r' = total_money(7*(k-1)). Then r - r' = 7*k + 21.
  Preconditions: 2 <= k and 7*k <= 1000. -/
theorem spec_7 (k : ℤ) (hk1 : 2 ≤ k) (hk2 : 7 * k ≤ 1000) :
    ∃ r r' : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money (i64OfInt (7 * k)) = ok r ∧
      Aegis.TotalMoney.total_money (i64OfInt (7 * (k - 1))) = ok r' ∧
      r.val - r'.val = 7 * k + 21 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (k : ℤ) (hk1 : 2 ≤ k) (hk2 : 7 * k ≤ 1000), ∃ r r' : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money (i64OfInt (7 * k)) = ok r ∧
      Aegis.TotalMoney.total_money (i64OfInt (7 * (k - 1))) = ok r' ∧
      r.val - r'.val = 7 * k + 21) := by
  sorry

/-- Let r = total_money(n+7) and r' = total_money(n). Then r - r' = 7*(n/7) + 28 + (n mod 7), where / is integer division and mod is remainder.
  Preconditions: 1 <= n and n+7 <= 1000. -/
theorem spec_8 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn7 : n.val + 7 ≤ 1000) :
    ∃ r r' : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money (i64OfInt (n.val + 7)) = ok r ∧
      Aegis.TotalMoney.total_money n = ok r' ∧
      r.val - r'.val = 7 * (n.val / 7) + 28 + n.val % 7 := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn7 : n.val + 7 ≤ 1000), ∃ r r' : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money (i64OfInt (n.val + 7)) = ok r ∧
      Aegis.TotalMoney.total_money n = ok r' ∧
      r.val - r'.val = 7 * (n.val / 7) + 28 + n.val % 7) := by
  sorry

/-- The function returns a result (it does not fail).
  Preconditions: 1 <= n <= 1000. -/
theorem spec_9 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r := by
  have hzero0 : (0#i64 : Aeneas.Std.I64).val = 0 := by decide
  have hd0pos : 0 ≤ ((0#i64 : Aeneas.Std.I64).val : ℤ) := by rw [hzero0]
  have hdle : ((0#i64 : Aeneas.Std.I64).val : ℤ) ≤ (n.val : ℤ) := by
    rw [hzero0]; positivity
  have ht0 : 0 ≤ (((0#i64 : Aeneas.Std.I64).val : ℤ)) := by rw [hzero0]
  have htotq : (((0#i64 : Aeneas.Std.I64).val : ℤ)) ≤
      ((0#i64 : Aeneas.Std.I64).val : ℤ) * ((0#i64 : Aeneas.Std.I64).val : ℤ) := by
    rw [hzero0]; norm_num
  exact AegisSpec.TotalMoneyAux.total_money_loop_exists n 0#i64 0#i64 hn2
    (le_of_lt hn1) hd0pos hdle ht0 htotq

theorem spec_9_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r) := by
  sorry

end AegisSpec.TotalMoney
