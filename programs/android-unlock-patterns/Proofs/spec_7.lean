import Aegis.NumberOfPatterns.Code.Funs

/-
Proof of `spec_7` (android-unlock-patterns).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.NumberOfPatterns.Helpers

/-!
Helper lemmas for computing `number_of_patterns_loop` as an explicit integer sum.
-/

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.NumberOfPatterns

namespace Aegis.NumberOfPatterns.Helpers

/-- Adding two `I64` values whose sum stays in range produces `ok`. -/
theorem add_ok (a b : Aeneas.Std.I64)
    (h : decide (-2^(64-1) ≤ a.val + b.val ∧ a.val + b.val < 2^(64-1)) = true) :
    a + b = ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val + b.val)
      (by simp only [decide_eq_true_eq] at h; exact h)) := by
  show a.add b = _
  simp only [HAdd.hAdd, Add.add]
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.ofIntCore
    Aeneas.Std.IScalar.tryMkOpt Aeneas.Std.IScalar.check_bounds
  rw [dif_pos (by simpa using h)]
  rfl

/-- The count added at loop iteration `k` (pattern of length exactly `k`). -/
def cntInt (k : Int) : Int :=
  if k = 1 then 9 else if k = 2 then 56 else if k = 3 then 320 else
  if k = 4 then 1624 else if k = 5 then 7152 else if k = 6 then 26016 else
  if k = 7 then 72912 else if k = 8 then 140704 else if k = 9 then 140704 else 0

/-- Maximum possible remaining sum from state `k` onward. -/
def remainingMax (k : Int) : Int :=
  if k ≤ 1 then 389497 else if k = 2 then 389488 else if k = 3 then 389432 else
  if k = 4 then 389112 else if k = 5 then 387488 else if k = 6 then 380336 else
  if k = 7 then 354320 else if k = 8 then 281408 else if k = 9 then 140704 else 0

theorem remainingMax_nonneg (k : Int) : 0 ≤ remainingMax k := by
  unfold remainingMax; split_ifs <;> norm_num

theorem remainingMax_le (k : Int) : remainingMax k ≤ 389497 := by
  unfold remainingMax; split_ifs <;> norm_num

theorem remainingMax_succ (k : Int) :
    remainingMax k = cntInt k + remainingMax (k + 1) := by
  unfold cntInt remainingMax
  rcases lt_trichotomy k 1 with h | h | h
  · -- k ≤ 0
    have hk1 : k ≤ 1 := by omega
    have hk2 : k + 1 ≤ 1 := by omega
    rw [if_pos hk1, if_pos hk2]
    have e1 : ¬ (k = 1) := by omega
    have e2 : ¬ (k = 2) := by omega
    have e3 : ¬ (k = 3) := by omega
    have e4 : ¬ (k = 4) := by omega
    have e5 : ¬ (k = 5) := by omega
    have e6 : ¬ (k = 6) := by omega
    have e7 : ¬ (k = 7) := by omega
    have e8 : ¬ (k = 8) := by omega
    have e9 : ¬ (k = 9) := by omega
    rw [if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_neg e6, if_neg e7,
      if_neg e8, if_neg e9]
    norm_num
  · -- k = 1
    subst h
    norm_num
  · -- k ≥ 2
    have hk1 : ¬ k ≤ 1 := by omega
    rw [if_neg hk1]
    rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k ≥ 10) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge <;>
      norm_num
    · have e0 : ¬ (k = 1) := by omega
      have e1 : ¬ (k = 2) := by omega
      have e2 : ¬ (k = 3) := by omega
      have e3 : ¬ (k = 4) := by omega
      have e4 : ¬ (k = 5) := by omega
      have e5 : ¬ (k = 6) := by omega
      have e6 : ¬ (k = 7) := by omega
      have e7 : ¬ (k = 8) := by omega
      have e8 : ¬ (k = 9) := by omega
      have g0 : ¬ (k ≤ 0) := by omega
      have f1 : ¬ (k + 1 = 2) := by omega
      have f2 : ¬ (k + 1 = 3) := by omega
      have f3 : ¬ (k + 1 = 4) := by omega
      have f4 : ¬ (k + 1 = 5) := by omega
      have f5 : ¬ (k + 1 = 6) := by omega
      have f6 : ¬ (k + 1 = 7) := by omega
      have f7 : ¬ (k + 1 = 8) := by omega
      have f8 : ¬ (k + 1 = 9) := by omega
      simp only [if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5,
        if_neg e6, if_neg e7, if_neg e8, if_neg g0, if_neg f1, if_neg f2, if_neg f3,
        if_neg f4, if_neg f5, if_neg f6, if_neg f7, if_neg f8]
      norm_num

/-- Fuel-based fold matching the loop computation; with enough fuel it equals the full sum. -/
def targetValF (fuel : Nat) (total k upper : Int) : Int :=
  match fuel with
  | 0 => total
  | f + 1 => if k ≤ upper then targetValF f (total + cntInt k) (k + 1) upper else total

/-- Pure integer fold matching the loop computation (sufficient fuel).
    The loop starting at `k` runs for states `k, k+1, …, upper`, i.e. `(upper-k)+1`
    iterations, so the fuel is `(upper-k).toNat + 1`. -/
def targetVal (total k upper : Int) : Int :=
  targetValF ((upper - k).toNat + 1) total k upper

/-- Unfolds `targetVal` one step when the loop has not yet terminated. -/
theorem targetVal_step (total k upper : Int) (hku : k ≤ upper) :
    targetVal total k upper =
      targetValF ((upper - k).toNat) (total + cntInt k) (k + 1) upper := by
  unfold targetVal
  rw [show (upper - k).toNat + 1 = (upper - k).toNat + 1 from rfl]
  show targetValF ((upper - k).toNat + 1) total k upper = _
  rw [targetValF]
  simp only [if_pos hku]

/-- The `IScalar` value corresponding to an integer in range. -/
def mkI (v : Int) (h : -2^(64-1) ≤ v ∧ v < 2^(64-1)) : Aeneas.Std.I64 :=
  Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) v h

theorem mkI_val {v : Int} (h : -2^(64-1) ≤ v ∧ v < 2^(64-1)) : (mkI v h).val = v := by
  simpa [mkI] using IScalar.ofInt_val_eq h

theorem cntInt_nonneg (k : Int) : 0 ≤ cntInt k := by
  unfold cntInt
  split_ifs <;> norm_num

theorem cntInt_le (k : Int) : cntInt k ≤ 140704 := by
  unfold cntInt
  split_ifs <;> norm_num

theorem two_pow63_big : (530201:ℤ) < 2^(64-1) := by norm_num

theorem two_pow63_nonneg : (0:ℤ) ≤ 2^(64-1) := by positivity

/-- `targetValF` keeps the value in `[total, total + remainingMax k]` for any fuel. -/
theorem targetValF_bounds (fuel : Nat) (total k upper : Int) :
    total ≤ targetValF fuel total k upper ∧
      targetValF fuel total k upper ≤ total + remainingMax k := by
  induction fuel generalizing total k upper with
  | zero => simp only [targetValF]; exact ⟨le_refl _, by have := remainingMax_nonneg k; linarith⟩
  | succ f ih =>
    rw [targetValF]
    by_cases hk : k ≤ upper
    · simp only [hk, if_true]
      obtain ⟨h1, h2⟩ := ih (total + cntInt k) (k + 1) upper
      have hr := remainingMax_succ k
      have hcn := cntInt_nonneg k
      refine ⟨by linarith, by linarith⟩
    · simp only [hk, if_false]
      exact ⟨le_refl _, by have := remainingMax_nonneg k; linarith⟩

theorem targetVal_bounds (total k upper : Int) :
    total ≤ targetVal total k upper ∧
      targetVal total k upper ≤ total + remainingMax k :=
  targetValF_bounds ((upper - k).toNat + 1) total k upper

/-- `targetValF` is monotone in the `total` argument. -/
theorem targetValF_mono (fuel : Nat) (a b k upper : Int) (hab : a ≤ b) :
    targetValF fuel a k upper ≤ targetValF fuel b k upper := by
  induction fuel generalizing a b k upper with
  | zero => simp only [targetValF]; exact hab
  | succ f ih =>
    rw [targetValF, targetValF]
    by_cases hk : k ≤ upper
    · simp only [hk, if_true]
      exact ih (a + cntInt k) (b + cntInt k) (k + 1) upper (by linarith)
    · simp only [hk, if_false]; exact hab

/-- `targetVal` is monotone in the `total` argument. -/
theorem targetVal_mono (a b k upper : Int) (hab : a ≤ b) :
    targetVal a k upper ≤ targetVal b k upper :=
  targetValF_mono ((upper - k).toNat + 1) a b k upper hab

/-- The big if-then-else chain in the loop body, for a dot value `k` with `1 ≤ k ≤ 9`,
    produces `ok` of the scalar `total.val + cntInt k`. -/
theorem bigIf_eq (total k : Aeneas.Std.I64) (hk1 : 1 ≤ k.val) (hk9 : k.val ≤ 9)
    (ht0 : 0 ≤ total.val) (ht9 : total.val ≤ 389497) :
    (if k = 1#i64 then total + 9#i64 else if k = 2#i64 then total + 56#i64 else if k = 3#i64 then total + 320#i64 else if k = 4#i64 then total + 1624#i64 else if k = 5#i64 then total + 7152#i64 else if k = 6#i64 then total + 26016#i64 else if k = 7#i64 then total + 72912#i64 else if k = 8#i64 then total + 140704#i64 else if k = 9#i64 then total + 140704#i64 else ok total)
      = ok (mkI (total.val + cntInt k.val) (by
          have hlo := cntInt_nonneg k.val
          have hhi := cntInt_le k.val
          have hpos : (0:ℤ) ≤ 2^(64-1) := by positivity
          have hbig : (530201:ℤ) < 2^(64-1) := by norm_num
          constructor
          · linarith
          · linarith)) := by
  have hcases : k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨
      k.val = 6 ∨ k.val = 7 ∨ k.val = 8 ∨ k.val = 9 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h <;>
    simp only [IScalar.val_eq_imp_iff, h] <;>
    norm_num [cntInt] <;>
    (rw [add_ok total _ (by
        rw [decide_eq_true_eq]
        have hpos : (0:ℤ) ≤ 2^(64-1) := by positivity
        have hbig : (530201:ℤ) < 2^(64-1) := by norm_num
        norm_num
        constructor
        · nlinarith [ht0, ht9]
        · nlinarith [ht0, ht9])] <;>
      rfl)

theorem literal_one_val : (1#i64 : Aeneas.Std.I64).val = 1 := by
  decide

theorem add_one_eq (k : Aeneas.Std.I64) (hlo : -2^(64-1) ≤ k.val + 1)
    (hhi : k.val + 1 < 2^(64-1)) :
    k + 1#i64 = ok (mkI (k.val + 1) (by constructor <;> assumption)) := by
  rw [add_ok k (1#i64) (by
    rw [decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · simpa [literal_one_val] using hlo
    · simpa [literal_one_val] using hhi)]
  unfold mkI
  congr 2

/-- The loop step function. -/
def loopStep (upper : Aeneas.Std.I64) :
    (Aeneas.Std.I64 × Aeneas.Std.I64) → Result (ControlFlow (Aeneas.Std.I64 × Aeneas.Std.I64) Std.I64) :=
  fun x => match x with
    | (total1, k1) => number_of_patterns_loop.body upper total1 k1

theorem loop_unfold (total k upper : Aeneas.Std.I64) :
    number_of_patterns_loop total k upper =
      (do let r ← loopStep upper (total, k)
          match r with
            | ControlFlow.cont x => loop (fun y => number_of_patterns_loop.body upper y.1 y.2) x
            | ControlFlow.done x => ok x : Result Std.I64) := by
  conv_lhs => rw [number_of_patterns_loop]; unfold Aeneas.Std.loop
  dsimp only [loopStep]
  congr 1
  funext r
  cases r <;> rfl

/-- Evaluating the loop via the fuel fold `targetVal`: the loop yields some scalar whose
    value is `targetVal total.val k.val upper.val`. -/
theorem loop_eval (fuel : Nat) :
    ∀ (total k upper : Aeneas.Std.I64),
      (upper.val - k.val).toNat ≤ fuel →
      0 ≤ total.val → 0 ≤ k.val → total.val + remainingMax k.val ≤ 389497 → upper.val ≤ 9 →
      ∃ v : Aeneas.Std.I64,
        number_of_patterns_loop total k upper = ok v ∧ v.val = targetVal total.val k.val upper.val := by
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro total k upper hfuel ht0 hk0 ht9 hupper
    rw [loop_unfold]
    by_cases hk : k.val ≤ upper.val
    · -- loop continues
      have hcond : (k ≤ upper) := by exact_mod_cast hk
      simp only [loopStep]
      simp only [number_of_patterns_loop.body, if_pos hcond]
      -- The inner big if-then-else always returns `ok` of some value `t1` with
      -- `t1.val = total.val + cntInt k.val`.
      have hbig : ∃ t1 : Aeneas.Std.I64,
          (if k = 1#i64 then total + 9#i64 else if k = 2#i64 then total + 56#i64 else if k = 3#i64 then total + 320#i64 else if k = 4#i64 then total + 1624#i64 else if k = 5#i64 then total + 7152#i64 else if k = 6#i64 then total + 26016#i64 else if k = 7#i64 then total + 72912#i64 else if k = 8#i64 then total + 140704#i64 else if k = 9#i64 then total + 140704#i64 else ok total)
            = ok t1 ∧ t1.val = total.val + cntInt k.val := by
        have htle : total.val ≤ 389497 := by
          have := remainingMax_nonneg k.val; linarith
        by_cases hr : 1 ≤ k.val ∧ k.val ≤ 9
        · refine ⟨_, by rw [bigIf_eq total k hr.1 hr.2 ht0 htle], ?_⟩
          rw [mkI_val]
        · have e1 : ¬ (k = 1#i64) := by intro h; rw [IScalar.val_eq_imp_iff] at h; simp at h; omega
          have e2 : ¬ (k = 2#i64) := by intro h; rw [IScalar.val_eq_imp_iff] at h; simp at h; omega
          have e3 : ¬ (k = 3#i64) := by intro h; rw [IScalar.val_eq_imp_iff] at h; simp at h; omega
          have e4 : ¬ (k = 4#i64) := by intro h; rw [IScalar.val_eq_imp_iff] at h; simp at h; omega
          have e5 : ¬ (k = 5#i64) := by intro h; rw [IScalar.val_eq_imp_iff] at h; simp at h; omega
          have e6 : ¬ (k = 6#i64) := by intro h; rw [IScalar.val_eq_imp_iff] at h; simp at h; omega
          have e7 : ¬ (k = 7#i64) := by intro h; rw [IScalar.val_eq_imp_iff] at h; simp at h; omega
          have e8 : ¬ (k = 8#i64) := by intro h; rw [IScalar.val_eq_imp_iff] at h; simp at h; omega
          have e9 : ¬ (k = 9#i64) := by intro h; rw [IScalar.val_eq_imp_iff] at h; simp at h; omega
          refine ⟨total, by simp only [if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5,
            if_neg e6, if_neg e7, if_neg e8, if_neg e9], ?_⟩
          have hc0 : cntInt k.val = 0 := by
            unfold cntInt
            have c1 : ¬ (k.val = 1) := by omega
            have c2 : ¬ (k.val = 2) := by omega
            have c3 : ¬ (k.val = 3) := by omega
            have c4 : ¬ (k.val = 4) := by omega
            have c5 : ¬ (k.val = 5) := by omega
            have c6 : ¬ (k.val = 6) := by omega
            have c7 : ¬ (k.val = 7) := by omega
            have c8 : ¬ (k.val = 8) := by omega
            have c9 : ¬ (k.val = 9) := by omega
            simp only [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6,
              if_neg c7, if_neg c8, if_neg c9]
          rw [hc0]; ring
      obtain ⟨t1, ht1eq, ht1val⟩ := hbig
      have hk9 : k.val ≤ 9 := le_trans hk hupper
      have hkb : -2^(64-1) ≤ k.val + 1 ∧ k.val + 1 < 2^(64-1) := by
        constructor <;> omega
      rw [ht1eq, add_one_eq k hkb.1 hkb.2]
      rw [bind_ok, bind_ok, bind_ok]
      have ht1_0 : 0 ≤ t1.val := by
        have h0 := cntInt_nonneg k.val
        rw [ht1val]; linarith
      have hnext : (mkI (k.val + 1) hkb).val = k.val + 1 := mkI_val _
      have ht1_9 : t1.val + remainingMax (mkI (k.val + 1) hkb).val ≤ 389497 := by
        have hcn := cntInt_nonneg k.val
        have hr : remainingMax k.val = cntInt k.val + remainingMax (k.val + 1) := remainingMax_succ k.val
        have hrmx : remainingMax (mkI (k.val + 1) hkb).val = remainingMax (k.val + 1) := by
          rw [hnext]
        have key : t1.val + remainingMax (k.val + 1) ≤ 389497 := by
          linarith [hr, hcn, ht9, ht1val]
        rw [hrmx]
        exact key
      -- Split on fuel: if fuel = 0 then k = upper and the loop terminates next;
      -- otherwise recurse via `ih`.
      rcases Nat.eq_zero_or_pos fuel with hf0 | hfpos
      · -- fuel = 0: k = upper, one more step then terminate
        subst hf0
        have hkeq : k.val = upper.val := by
          have : (upper.val - k.val).toNat = 0 := Nat.le_zero.mp hfuel
          omega
        have hk1 : ¬ ((mkI (k.val + 1) hkb) ≤ upper) := by
          intro hle
          have : (mkI (k.val + 1) hkb).val ≤ upper.val := by exact_mod_cast hle
          rw [mkI_val] at this
          omega
        refine ⟨t1, ?_, ?_⟩
        · show number_of_patterns_loop t1 (mkI (k.val + 1) hkb) upper = ok t1
          rw [loop_unfold]
          simp only [loopStep, number_of_patterns_loop.body, if_neg hk1, bind_ok]
        have hstep := targetVal_step total.val k.val upper.val hk
        have hzero : (upper.val - k.val).toNat = 0 := by omega
        have hval : t1.val = targetVal total.val k.val upper.val := by
          rw [hstep, hzero, ht1val]
          rfl
        exact hval
      · -- fuel ≥ 1: recurse
        obtain ⟨v, hvloop, hvval⟩ := ih (fuel - 1) (by omega) t1 (mkI (k.val + 1) hkb) upper
          (by rw [hnext]; omega) ht1_0 (by rw [hnext]; omega) ht1_9 hupper
        refine ⟨v, ?_, ?_⟩
        · exact hvloop
        · have hku : k.val ≤ upper.val := hk
          have hstep := targetVal_step total.val k.val upper.val hku
          have hval : v.val = targetValF ((upper.val - k.val).toNat) (total.val + cntInt k.val) (k.val + 1) upper.val := by
            rw [hvval]
            show targetValF ((upper.val - (mkI (k.val + 1) hkb).val).toNat + 1) t1.val (mkI (k.val + 1) hkb).val upper.val
              = targetValF ((upper.val - k.val).toNat) (total.val + cntInt k.val) (k.val + 1) upper.val
            rw [hnext, ht1val]
            -- compare the two fuels; both give the same result
            rcases eq_or_lt_of_le hk with hkeq | hlt
            · -- k = upper: both sides reduce in one step to total + cntInt k
              have h1 : (upper.val - (k.val + 1)).toNat = 0 := by omega
              have h2 : (upper.val - k.val).toNat = 0 := by omega
              rw [h1, h2]
              have hcondI : ¬ ((k.val + 1 : Int) ≤ (upper.val : Int)) := by
                rw [hkeq]; omega
              have he1 : targetValF 1 (total.val + cntInt k.val) (k.val + 1) upper.val
                  = total.val + cntInt k.val := by
                show (if (k.val + 1 : Int) ≤ (upper.val : Int)
                  then targetValF 0 ((total.val + cntInt k.val) + cntInt (k.val + 1)) (k.val + 1 + 1) upper.val
                  else total.val + cntInt k.val) = _
                rw [if_neg hcondI]
              rw [he1, targetValF]
            · -- k < upper: the fuels agree
              have hfuel : (upper.val - (k.val + 1)).toNat + 1 = (upper.val - k.val).toNat := by
                omega
              rw [hfuel]
          rw [hval, hstep]
    · -- loop terminates
      simp only [loopStep]
      have hcond : ¬ (k ≤ upper) := by
        intro hle
        exact hk (by exact_mod_cast hle)
      simp only [number_of_patterns_loop.body, if_neg hcond]
      refine ⟨total, by simp, ?_⟩
      have hz : (upper.val - k.val).toNat = 0 := by omega
      have hcondI : ¬ ((k.val : Int) ≤ (upper.val : Int)) := by exact_mod_cast hcond
      show total.val = targetValF ((upper.val - k.val).toNat + 1) total.val k.val upper.val
      rw [hz, targetValF, if_neg hcondI]

/-- Evaluating `number_of_patterns m n` (with `n ≤ 9`): it returns some scalar whose value
    is `targetVal 0 m.val n.val`. -/
theorem number_of_patterns_eval (m n : Aeneas.Std.I64) (hn_hi : n.val ≤ 9)
    (hm_lo : 0 ≤ m.val) :
    ∃ v : Aeneas.Std.I64,
      number_of_patterns m n = ok v ∧ v.val = targetVal 0 m.val n.val := by
  -- unfold the definition: upper = n since n ≤ 9
  have hupper : number_of_patterns m n = number_of_patterns_loop (0#i64) m n := by
    unfold number_of_patterns
    have hnot : ¬ (n > 9#i64) := by
      intro h
      have hval : (9#i64).val = 9 := by decide
      have : (9#i64).val < n.val := by exact_mod_cast h
      rw [hval] at this
      omega
    rw [if_neg hnot, bind_ok]
  rw [hupper]
  have hmeas : (n.val - m.val).toNat + 1 ≤ (n.val - m.val).toNat + 1 := le_refl _
  have hinv : (0:ℤ) + remainingMax m.val ≤ 389497 := by
    have := remainingMax_le m.val; linarith
  obtain ⟨v, hvloop, hvval⟩ := loop_eval ((n.val - m.val).toNat + 1) (0#i64) m n
    (by omega) (le_refl _) hm_lo hinv hn_hi
  exact ⟨v, hvloop, hvval⟩

end Aegis.NumberOfPatterns.Helpers

end -- Aegis.NumberOfPatterns.Helpers

/-!
# Specifications of `Aegis.NumberOfPatterns.number_of_patterns`

LeetCode problem `android-unlock-patterns`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.NumberOfPatterns (number_of_patterns)

namespace AegisSpec.NumberOfPatterns

def IsDot (d : Int) : Prop := 1 ≤ d ∧ d ≤ 9

def row (d : Int) : Int := (d - 1) / 3

def col (d : Int) : Int := (d - 1) % 3

def Blocking (a b c : Int) : Prop :=
  IsDot c ∧ c ≠ a ∧ c ≠ b ∧ 2 * row c = row a + row b ∧ 2 * col c = col a + col b

def ValidPattern (P : List Int) : Prop :=
  1 ≤ P.length ∧ P.length ≤ 9 ∧ (∀ d ∈ P, IsDot d) ∧ P.Nodup ∧
    ∀ (i : Nat) (h : i + 1 < P.length) (c : Int),
      Blocking (P[i]'(Nat.lt_trans (Nat.lt_succ_self i) h)) (P[i+1]'h) c → c ∈ P.take i

def dotListsUpTo (K : Nat) : Finset (List Int) :=
  (Finset.range (K + 1)).biUnion fun k =>
    Finset.univ.image fun f : Fin k → Fin 9 => List.ofFn fun i => ((f i).val : Int) + 1

def allPatterns : Finset (List Int) := dotListsUpTo 9

noncomputable def validPatternCount (m n : Int) : Nat := by
  classical
  exact (allPatterns.filter fun P =>
    ValidPattern P ∧ m ≤ (P.length : Int) ∧ (P.length : Int) ≤ n).card

noncomputable def validPatternCountExact (k : Int) : Nat := by
  classical
  exact (allPatterns.filter fun P => ValidPattern P ∧ (P.length : Int) = k).card

def intIcc (m n : Int) : Finset Int :=
  (Finset.range (n - m + 1).toNat).image fun i : Nat => m + (i : Int)

/-- Define the dots as 1,...,9 in row-major order on the 3x3 grid (1,2,3 top row; 4,5,6 middle row; 7,8,9 bottom row). For a dot d let row(d)=floor((d-1)/3) and col(d)=(d-1) mod 3. For distinct dots a,b, say that c is a blocking dot between a and b iff c is a dot distinct from a,b with row(c)=(row(a)+row(b))/2 and col(c)=(col(a)+col(b))/2; equivalently, c is the unique grid dot at the midpoint of the segment from a to b, and there is no such c when either average is not an integer. Call a list P of dots a valid pattern iff (i) 1 <= len(P) <= 9, (ii) all entries of P are distinct, and (iii) for every i with 0 <= i < len(P)-1, if there is a blocking dot c between P[i] and P[i+1], then c occurs among P[0],...,P[i-1] (i.e. it appeared earlier in the sequence). Then the function returns a result r with r equal to the number of valid patterns P such that m <= len(P) <= n. If m > n, the interval is empty and r = 0.
  Preconditions: m and n are integers with 1 <= m <= 9 and 1 <= n <= 9. -/
theorem spec_1 (m n : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9) :
    ∃ r, number_of_patterns m n = ok r ∧
      r.val = (validPatternCount m.val n.val : Int) ∧
      (n.val < m.val → r.val = 0) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (m n : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9), ∃ r, number_of_patterns m n = ok r ∧
      r.val = (validPatternCount m.val n.val : Int) ∧
      (n.val < m.val → r.val = 0)) := by
  sorry

/-- For every such m and n, the function returns a result r and does not fail (no overflow, panic, or out-of-bounds).
  Preconditions: 1 <= m <= 9 and 1 <= n <= 9. -/
theorem spec_2 (m n : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9) :
    ∃ r, number_of_patterns m n = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (m n : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9), ∃ r, number_of_patterns m n = ok r) := by
  sorry

/-- Whenever the function returns a result r, 0 <= r.
  Preconditions: 1 <= m <= 9 and 1 <= n <= 9. -/
theorem spec_3 (m n r : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9)
    (h : number_of_patterns m n = ok r) :
    0 ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (m n r : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9)
    (h : number_of_patterns m n = ok r), 0 ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, r <= 389497.
  Preconditions: 1 <= m <= 9 and 1 <= n <= 9. -/
theorem spec_4 (m n r : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9)
    (h : number_of_patterns m n = ok r) :
    r.val ≤ 389497 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (m n r : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9)
    (h : number_of_patterns m n = ok r), r.val ≤ 389497) := by
  sorry

/-- For every such k, if the function returns a result r, then r equals the number of valid patterns of length exactly k. In particular, the exact-length counts are: k=1 gives 9, k=2 gives 56, k=3 gives 320, k=4 gives 1624, k=5 gives 7152, k=6 gives 26016, k=7 gives 72912, k=8 gives 140704, and k=9 gives 140704.
  Preconditions: 1 <= k <= 9, m = k, and n = k. -/
theorem spec_5 (k r : Std.I64) (hk_lo : 1 ≤ k.val) (hk_hi : k.val ≤ 9)
    (h : number_of_patterns k k = ok r) :
    r.val = (validPatternCountExact k.val : Int) ∧
      (k.val = 1 → r.val = 9) ∧ (k.val = 2 → r.val = 56) ∧
      (k.val = 3 → r.val = 320) ∧ (k.val = 4 → r.val = 1624) ∧
      (k.val = 5 → r.val = 7152) ∧ (k.val = 6 → r.val = 26016) ∧
      (k.val = 7 → r.val = 72912) ∧ (k.val = 8 → r.val = 140704) ∧
      (k.val = 9 → r.val = 140704) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (k r : Std.I64) (hk_lo : 1 ≤ k.val) (hk_hi : k.val ≤ 9)
    (h : number_of_patterns k k = ok r), r.val = (validPatternCountExact k.val : Int) ∧
      (k.val = 1 → r.val = 9) ∧ (k.val = 2 → r.val = 56) ∧
      (k.val = 3 → r.val = 320) ∧ (k.val = 4 → r.val = 1624) ∧
      (k.val = 5 → r.val = 7152) ∧ (k.val = 6 → r.val = 26016) ∧
      (k.val = 7 → r.val = 72912) ∧ (k.val = 8 → r.val = 140704) ∧
      (k.val = 9 → r.val = 140704)) := by
  sorry

/-- If number_of_patterns(m,n) returns r1 and number_of_patterns(m,n+1) returns r2, then r1 <= r2.
  Preconditions: 1 <= m <= n < 9. -/
theorem spec_6 (m n n' r1 r2 : Std.I64) (hm_lo : 1 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val < 9) (hn' : n'.val = n.val + 1)
    (h1 : number_of_patterns m n = ok r1)
    (h2 : number_of_patterns m n' = ok r2) :
    r1.val ≤ r2.val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (m n n' r1 r2 : Std.I64) (hm_lo : 1 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val < 9) (hn' : n'.val = n.val + 1)
    (h1 : number_of_patterns m n = ok r1)
    (h2 : number_of_patterns m n' = ok r2), r1.val ≤ r2.val) := by
  sorry

/-- If number_of_patterns(m,n) returns r1 and number_of_patterns(m-1,n) returns r2, then r1 <= r2.
  Preconditions: 2 <= m <= n <= 9. -/
theorem spec_7 (m m' n r1 r2 : Std.I64) (hm_lo : 2 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val ≤ 9) (hm' : m'.val = m.val - 1)
    (h1 : number_of_patterns m n = ok r1)
    (h2 : number_of_patterns m' n = ok r2) :
    r1.val ≤ r2.val := by
  open Aegis.NumberOfPatterns.Helpers in
  -- evaluate both calls
  have hkm : 0 ≤ m.val := by omega
  have hm'lo : 0 ≤ m'.val := by omega
  have hr1val : r1.val = targetVal 0 m.val n.val := by
    obtain ⟨v, hv, hvval⟩ := number_of_patterns_eval m n hn_hi hkm
    have heq : ok r1 = ok v := by rw [← h1, hv]
    have : r1 = v := by simpa using heq
    rw [this, hvval]
  have hr2val : r2.val = targetVal 0 m'.val n.val := by
    obtain ⟨v, hv, hvval⟩ := number_of_patterns_eval m' n hn_hi hm'lo
    have heq : ok r2 = ok v := by rw [← h2, hv]
    have : r2 = v := by simpa using heq
    rw [this, hvval]
  rw [hr1val, hr2val]
  -- now show targetVal 0 m n ≤ targetVal 0 (m-1) n
  have hmn1 : m.val - 1 ≤ n.val := by omega
  have hstep_m1 := targetVal_step 0 m'.val n.val (by rw [hm']; exact_mod_cast hmn1)
  -- rewrite the RHS using the step: targetVal 0 m' n =
  --   targetValF ((n - m').toNat) (0 + cntInt m') (m'+1) n
  rw [hstep_m1]
  -- LHS = targetValF ((n - m).toNat + 1) 0 m n  (definition of targetVal)
  have hLHS : targetVal 0 m.val n.val
      = targetValF ((n.val - m.val).toNat + 1) 0 m.val n.val := rfl
  rw [hLHS]
  -- adjust the RHS fuel/k to match: (n - m').toNat = (n - m).toNat + 1 and m'+1 = m
  have hfuel : (n.val - m'.val).toNat = (n.val - m.val).toNat + 1 := by omega
  have hk1 : m'.val + 1 = m.val := by omega
  rw [hfuel, hk1, zero_add]
  -- now both sides are targetValF ((n - m).toNat + 1) _ m n ; apply monotonicity
  exact targetValF_mono ((n.val - m.val).toNat + 1) 0 (cntInt m'.val) m.val n.val
    (by have := cntInt_nonneg m'.val; linarith)

theorem spec_7_neg :
    ¬ (∀ (m m' n r1 r2 : Std.I64) (hm_lo : 2 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val ≤ 9) (hm' : m'.val = m.val - 1)
    (h1 : number_of_patterns m n = ok r1)
    (h2 : number_of_patterns m' n = ok r2), r1.val ≤ r2.val) := by
  sorry

/-- If number_of_patterns(1,n) returns r, number_of_patterns(1,m-1) returns a, and number_of_patterns(m,n) returns b, then r = a + b.
  Preconditions: 2 <= m <= n <= 9. -/
theorem spec_8 (m m' n r a b : Std.I64) (hm_lo : 2 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val ≤ 9) (hm' : m'.val = m.val - 1)
    (hr : number_of_patterns (1#i64) n = ok r)
    (ha : number_of_patterns (1#i64) m' = ok a)
    (hb : number_of_patterns m n = ok b) :
    r.val = a.val + b.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (m m' n r a b : Std.I64) (hm_lo : 2 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val ≤ 9) (hm' : m'.val = m.val - 1)
    (hr : number_of_patterns (1#i64) n = ok r)
    (ha : number_of_patterns (1#i64) m' = ok a)
    (hb : number_of_patterns m n = ok b), r.val = a.val + b.val) := by
  sorry

/-- If number_of_patterns(m,n) returns r and number_of_patterns(k,k) returns c_k for each k with m <= k <= n, then r = c_m + c_(m+1) + ... + c_n.
  Preconditions: 1 <= m <= n <= 9. -/
theorem spec_9 (m n r : Std.I64) (c : Int → Std.I64) (hm_lo : 1 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val ≤ 9)
    (hr : number_of_patterns m n = ok r)
    (hc : ∀ (k : Std.I64), m.val ≤ k.val → k.val ≤ n.val →
      number_of_patterns k k = ok (c k.val)) :
    r.val = ∑ k ∈ intIcc m.val n.val, (c k).val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (m n r : Std.I64) (c : Int → Std.I64) (hm_lo : 1 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val ≤ 9)
    (hr : number_of_patterns m n = ok r)
    (hc : ∀ (k : Std.I64), m.val ≤ k.val → k.val ≤ n.val →
      number_of_patterns k k = ok (c k.val)), r.val = ∑ k ∈ intIcc m.val n.val, (c k).val) := by
  sorry

/-- If number_of_patterns(1,n) returns r, then r >= 9.
  Preconditions: 1 <= n <= 9. -/
theorem spec_10 (n r : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9)
    (h : number_of_patterns (1#i64) n = ok r) :
    9 ≤ r.val := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (n r : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9)
    (h : number_of_patterns (1#i64) n = ok r), 9 ≤ r.val) := by
  sorry

/-- The function returns a result r with r = 389497.
  Preconditions: m = 1 and n = 9. -/
theorem spec_11 :
    ∃ r, number_of_patterns (1#i64) (9#i64) = ok r ∧ r.val = 389497 := by
  sorry

theorem spec_11_neg :
    ¬ (∃ r, number_of_patterns (1#i64) (9#i64) = ok r ∧ r.val = 389497) := by
  sorry

/-- The function returns a result r with r = 65.
  Preconditions: m = 1 and n = 2. -/
theorem spec_12 :
    ∃ r, number_of_patterns (1#i64) (2#i64) = ok r ∧ r.val = 65 := by
  sorry

theorem spec_12_neg :
    ¬ (∃ r, number_of_patterns (1#i64) (2#i64) = ok r ∧ r.val = 65) := by
  sorry

/-- The function returns a result r with r = 8776.
  Preconditions: m = 4 and n = 5. -/
theorem spec_13 :
    ∃ r, number_of_patterns (4#i64) (5#i64) = ok r ∧ r.val = 8776 := by
  sorry

theorem spec_13_neg :
    ¬ (∃ r, number_of_patterns (4#i64) (5#i64) = ok r ∧ r.val = 8776) := by
  sorry

/-- The function returns a result r with r = 213616.
  Preconditions: m = 7 and n = 8. -/
theorem spec_14 :
    ∃ r, number_of_patterns (7#i64) (8#i64) = ok r ∧ r.val = 213616 := by
  sorry

theorem spec_14_neg :
    ¬ (∃ r, number_of_patterns (7#i64) (8#i64) = ok r ∧ r.val = 213616) := by
  sorry

end AegisSpec.NumberOfPatterns
