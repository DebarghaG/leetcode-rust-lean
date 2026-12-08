import Aegis.NumberOfPatterns.Code.Funs
import Mathlib.Tactic.IntervalCases

/-
Proof of `spec_4` (android-unlock-patterns).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.NumberOfPatterns.Code.LoopHelpers

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.NumberOfPatterns

/-- Integer value added at each loop step for a given dot `k` (on `ℤ`). -/
def fZ (k : ℤ) : ℤ :=
  if k = 1 then 9
  else if k = 2 then 56
  else if k = 3 then 320
  else if k = 4 then 1624
  else if k = 5 then 7152
  else if k = 6 then 26016
  else if k = 7 then 72912
  else if k = 8 then 140704
  else if k = 9 then 140704
  else 0

/-- Integer value added at each loop step for a given dot `k` (on `Std.I64`). -/
def fval (k : Std.I64) : Std.I64 :=
  if k = 1#i64 then 9#i64
  else if k = 2#i64 then 56#i64
  else if k = 3#i64 then 320#i64
  else if k = 4#i64 then 1624#i64
  else if k = 5#i64 then 7152#i64
  else if k = 6#i64 then 26016#i64
  else if k = 7#i64 then 72912#i64
  else if k = 8#i64 then 140704#i64
  else if k = 9#i64 then 140704#i64
  else 0#i64

/-- Sum of step values, from dot `k`, for the next `d` steps (or until k > upper).
    Structural recursion on `d`. -/
def futureSumAux (d : ℕ) (k upper : ℤ) : ℤ :=
  match d with
  | 0 => 0
  | d + 1 => if k ≤ upper then fZ k + futureSumAux d (k + 1) upper else 0

/-- Sum of step values from dot `k` up to `upper`, on `ℤ`. -/
def futureSum (k upper : ℤ) : ℤ :=
  futureSumAux (upper - k + 1).toNat k upper

theorem fZ_nonneg (k : ℤ) : 0 ≤ fZ k := by
  unfold fZ
  split_ifs <;> positivity

theorem futureSumAux_nonneg (d : ℕ) (k upper : ℤ) : 0 ≤ futureSumAux d k upper := by
  induction d generalizing k with
  | zero => simp [futureSumAux]
  | succ d ih =>
    simp only [futureSumAux]
    split_ifs
    · exact add_nonneg (fZ_nonneg _) (ih _)
    · exact le_refl 0

theorem futureSum_nonneg (k upper : ℤ) : 0 ≤ futureSum k upper :=
  futureSumAux_nonneg _ k upper

theorem futureSum_one_nine : futureSum 1 9 = 389497 := by decide

/-- Each single step value is at most the total 389497. -/
theorem fZ_le (k : ℤ) : fZ k ≤ 389497 := by
  unfold fZ; split_ifs <;> norm_num

/-- Bound on the partial sum from `k` to `upper`. -/
theorem futureSum_le (k upper : ℤ) (hk : 1 ≤ k) (hk2 : k ≤ upper) (hupper : upper ≤ 9) :
    futureSum k upper ≤ 389497 := by
  have hku : k ≤ 9 := le_trans hk2 hupper
  interval_cases k <;> interval_cases upper <;> decide

-- probe: bind of monadic add extracts value correctly?
theorem i64_add_reduce (t v : Std.I64)
    (h1 : -2 ^ (64 - 1) ≤ t.val + v.val) (h2 : t.val + v.val < 2 ^ (64 - 1)) :
    (t + v : Result (IScalar IScalarTy.I64)) =
      ok (IScalar.ofIntCore (t.val + v.val) (by
        have hn : (IScalarTy.I64).numBits = 64 := rfl
        show (-2 ^ ((IScalarTy.I64).numBits - 1) : ℤ) ≤ t.val + v.val ∧ t.val + v.val < 2 ^ ((IScalarTy.I64).numBits - 1)
        rw [hn]; omega)) := by
  show IScalar.add t v = _
  rw [IScalar.add, IScalar.tryMk, IScalar.tryMkOpt]
  have hb : IScalar.check_bounds IScalarTy.I64 (t.val + v.val) = true := by
    unfold IScalar.check_bounds
    have hn : (IScalarTy.I64).numBits = 64 := rfl
    show decide (-2 ^ ((IScalarTy.I64).numBits - 1) ≤ t.val + v.val ∧ t.val + v.val < 2 ^ ((IScalarTy.I64).numBits - 1)) = true
    rw [hn]
    rw [decide_eq_true_eq]
    exact ⟨h1, h2⟩
  simp only [hb, dite_eq_left]
  rfl

theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (s : α) :
    Aeneas.Std.loop body s = (do
      let r ← body s
      match r with
        | ControlFlow.cont x => Aeneas.Std.loop body x
        | ControlFlow.done x => ok x) := by
  conv_lhs => rw [loop.eq_1]
  rfl

/-- One unfolding step of the loop. -/
theorem loop_step (total k upper : Std.I64) :
    number_of_patterns_loop total k upper =
      (do let r ← number_of_patterns_loop.body upper total k
          match r with
            | ControlFlow.cont x => number_of_patterns_loop x.1 x.2 upper
            | ControlFlow.done x => ok x) := by
  unfold number_of_patterns_loop
  conv_lhs => rw [loop.eq_1]
  dsimp only
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

theorem step_val_safe (total k : Std.I64) (htot : 0 ≤ total.val)
    (htot_hi : total.val ≤ 389497) (hk1 : 1 ≤ k.val) (hk9 : k.val ≤ 9) :
    -2 ^ (64 - 1) ≤ total.val + fZ k.val ∧ total.val + fZ k.val < 2 ^ (64 - 1) := by
  rw [show (64 - 1 : ℕ) = 63 from rfl]
  have h1 := fZ_nonneg k.val
  have h2 := fZ_le k.val
  constructor <;> omega

theorem inc_val_safe (k : Std.I64) (hk1 : 1 ≤ k.val) (hk9 : k.val ≤ 9) :
    -2 ^ (64 - 1) ≤ k.val + 1 ∧ k.val + 1 < 2 ^ (64 - 1) := by
  rw [show (64 - 1 : ℕ) = 63 from rfl]
  constructor <;> omega

/-- Body reduction when `k ≤ upper`. -/
theorem body_step (upper total k : Std.I64) (hk : k ≤ upper)
    (htot : 0 ≤ total.val) (htot_hi : total.val ≤ 389497)
    (hk1 : 1 ≤ k.val) (hk9 : k.val ≤ 9) :
    number_of_patterns_loop.body upper total k =
      ok (ControlFlow.cont
        (IScalar.ofIntCore (total.val + fZ k.val)
          (by have := step_val_safe total k htot htot_hi hk1 hk9;
              show (-2 ^ ((IScalarTy.I64).numBits - 1) : ℤ) ≤ _ ∧ _ < _
              rw [show (IScalarTy.I64).numBits = 64 from rfl]; exact this),
          IScalar.ofIntCore (k.val + 1)
            (by have := inc_val_safe k hk1 hk9;
                show (-2 ^ ((IScalarTy.I64).numBits - 1) : ℤ) ≤ _ ∧ _ < _
                rw [show (IScalarTy.I64).numBits = 64 from rfl]; exact this))) := by
  unfold number_of_patterns_loop.body
  simp only [hk, if_true]
  -- determine which constant branch applies
  have key : ∀ c : Std.I64, k.val = c.val → k = c := fun c hc => IScalar.val_eq_imp k c hc
  have hcases : k = 1#i64 ∨ k = 2#i64 ∨ k = 3#i64 ∨ k = 4#i64 ∨ k = 5#i64 ∨
      k = 6#i64 ∨ k = 7#i64 ∨ k = 8#i64 ∨ k = 9#i64 := by
    have hv : k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨
        k.val = 6 ∨ k.val = 7 ∨ k.val = 8 ∨ k.val = 9 := by omega
    rcases hv with h|h|h|h|h|h|h|h|h
    · exact Or.inl (key 1#i64 (by simpa using h))
    · exact Or.inr (Or.inl (key 2#i64 (by simpa using h)))
    · exact Or.inr (Or.inr (Or.inl (key 3#i64 (by simpa using h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (key 4#i64 (by simpa using h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key 5#i64 (by simpa using h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key 6#i64 (by simpa using h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key 7#i64 (by simpa using h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key 8#i64 (by simpa using h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (key 9#i64 (by simpa using h)))))))))
  rcases hcases with h|h|h|h|h|h|h|h|h
  · subst h
    have e1 : (9#i64).val = 9 := by decide
    have e3 : (1#i64).val = 1 := by decide
    simp only [reduceIte]
    rw [i64_add_reduce total 9#i64 (by rw [e1]; omega) (by rw [e1]; omega)]
    rw [i64_add_reduce (1#i64) (1#i64) (by rw [e3]; omega) (by rw [e3]; omega)]
    simp only [Std.pure_bind]
    rfl
  · subst h
    have c56 : (56#i64).val = 56 := by decide
    have c2 : (2#i64).val = 2 := by decide
    have c1 : (1#i64).val = 1 := by decide
    have ne1 : (2#i64 = 1#i64) = False := by decide
    simp only [ne1, if_false, if_true]
    rw [i64_add_reduce total 56#i64 (by rw [c56]; omega) (by rw [c56]; omega)]
    rw [i64_add_reduce (2#i64) (1#i64) (by rw [c2]; rw [c1]; omega) (by rw [c2]; rw [c1]; omega)]
    simp only [Std.pure_bind]
    rfl
  · subst h
    have c320 : (320#i64).val = 320 := by decide
    have c1 : (1#i64).val = 1 := by decide
    have c2 : (2#i64).val = 2 := by decide
    have c3 : (3#i64).val = 3 := by decide
    have n1 : (3#i64 = 1#i64) = False := by decide
    have n2 : (3#i64 = 2#i64) = False := by decide
    simp only [n1, n2, if_false, if_true]
    rw [i64_add_reduce total 320#i64 (by rw [c320]; omega) (by rw [c320]; omega)]
    rw [i64_add_reduce (3#i64) (1#i64) (by rw [c3]; rw [c1]; omega) (by rw [c3]; rw [c1]; omega)]
    simp only [Std.pure_bind]
    rfl
  · subst h
    have c1624 : (1624#i64).val = 1624 := by decide
    have c1 : (1#i64).val = 1 := by decide
    have c2 : (2#i64).val = 2 := by decide
    have c3 : (3#i64).val = 3 := by decide
    have c4 : (4#i64).val = 4 := by decide
    have n1 : (4#i64 = 1#i64) = False := by decide
    have n2 : (4#i64 = 2#i64) = False := by decide
    have n3 : (4#i64 = 3#i64) = False := by decide
    simp only [n1, n2, n3, if_false, if_true]
    rw [i64_add_reduce total 1624#i64 (by rw [c1624]; omega) (by rw [c1624]; omega)]
    rw [i64_add_reduce (4#i64) (1#i64) (by rw [c4]; rw [c1]; omega) (by rw [c4]; rw [c1]; omega)]
    simp only [Std.pure_bind]
    rfl
  · subst h
    have c7152 : (7152#i64).val = 7152 := by decide
    have c1 : (1#i64).val = 1 := by decide
    have c2 : (2#i64).val = 2 := by decide
    have c3 : (3#i64).val = 3 := by decide
    have c4 : (4#i64).val = 4 := by decide
    have c5 : (5#i64).val = 5 := by decide
    have n1 : (5#i64 = 1#i64) = False := by decide
    have n2 : (5#i64 = 2#i64) = False := by decide
    have n3 : (5#i64 = 3#i64) = False := by decide
    have n4 : (5#i64 = 4#i64) = False := by decide
    simp only [n1, n2, n3, n4, if_false, if_true]
    rw [i64_add_reduce total 7152#i64 (by rw [c7152]; omega) (by rw [c7152]; omega)]
    rw [i64_add_reduce (5#i64) (1#i64) (by rw [c5]; rw [c1]; omega) (by rw [c5]; rw [c1]; omega)]
    simp only [Std.pure_bind]
    rfl
  · subst h
    have c26016 : (26016#i64).val = 26016 := by decide
    have c1 : (1#i64).val = 1 := by decide
    have c2 : (2#i64).val = 2 := by decide
    have c3 : (3#i64).val = 3 := by decide
    have c4 : (4#i64).val = 4 := by decide
    have c5 : (5#i64).val = 5 := by decide
    have c6 : (6#i64).val = 6 := by decide
    have n1 : (6#i64 = 1#i64) = False := by decide
    have n2 : (6#i64 = 2#i64) = False := by decide
    have n3 : (6#i64 = 3#i64) = False := by decide
    have n4 : (6#i64 = 4#i64) = False := by decide
    have n5 : (6#i64 = 5#i64) = False := by decide
    simp only [n1, n2, n3, n4, n5, if_false, if_true]
    rw [i64_add_reduce total 26016#i64 (by rw [c26016]; omega) (by rw [c26016]; omega)]
    rw [i64_add_reduce (6#i64) (1#i64) (by rw [c6]; rw [c1]; omega) (by rw [c6]; rw [c1]; omega)]
    simp only [Std.pure_bind]
    rfl
  · subst h
    have c72912 : (72912#i64).val = 72912 := by decide
    have c1 : (1#i64).val = 1 := by decide
    have c2 : (2#i64).val = 2 := by decide
    have c3 : (3#i64).val = 3 := by decide
    have c4 : (4#i64).val = 4 := by decide
    have c5 : (5#i64).val = 5 := by decide
    have c6 : (6#i64).val = 6 := by decide
    have c7 : (7#i64).val = 7 := by decide
    have n1 : (7#i64 = 1#i64) = False := by decide
    have n2 : (7#i64 = 2#i64) = False := by decide
    have n3 : (7#i64 = 3#i64) = False := by decide
    have n4 : (7#i64 = 4#i64) = False := by decide
    have n5 : (7#i64 = 5#i64) = False := by decide
    have n6 : (7#i64 = 6#i64) = False := by decide
    simp only [n1, n2, n3, n4, n5, n6, if_false, if_true]
    rw [i64_add_reduce total 72912#i64 (by rw [c72912]; omega) (by rw [c72912]; omega)]
    rw [i64_add_reduce (7#i64) (1#i64) (by rw [c7]; rw [c1]; omega) (by rw [c7]; rw [c1]; omega)]
    simp only [Std.pure_bind]
    rfl
  · subst h
    have c140704 : (140704#i64).val = 140704 := by decide
    have c1 : (1#i64).val = 1 := by decide
    have c2 : (2#i64).val = 2 := by decide
    have c3 : (3#i64).val = 3 := by decide
    have c4 : (4#i64).val = 4 := by decide
    have c5 : (5#i64).val = 5 := by decide
    have c6 : (6#i64).val = 6 := by decide
    have c7 : (7#i64).val = 7 := by decide
    have c8 : (8#i64).val = 8 := by decide
    have n1 : (8#i64 = 1#i64) = False := by decide
    have n2 : (8#i64 = 2#i64) = False := by decide
    have n3 : (8#i64 = 3#i64) = False := by decide
    have n4 : (8#i64 = 4#i64) = False := by decide
    have n5 : (8#i64 = 5#i64) = False := by decide
    have n6 : (8#i64 = 6#i64) = False := by decide
    have n7 : (8#i64 = 7#i64) = False := by decide
    simp only [n1, n2, n3, n4, n5, n6, n7, if_false, if_true]
    rw [i64_add_reduce total 140704#i64 (by rw [c140704]; omega) (by rw [c140704]; omega)]
    rw [i64_add_reduce (8#i64) (1#i64) (by rw [c8]; rw [c1]; omega) (by rw [c8]; rw [c1]; omega)]
    simp only [Std.pure_bind]
    rfl
  · subst h
    have c140704 : (140704#i64).val = 140704 := by decide
    have c1 : (1#i64).val = 1 := by decide
    have c2 : (2#i64).val = 2 := by decide
    have c3 : (3#i64).val = 3 := by decide
    have c4 : (4#i64).val = 4 := by decide
    have c5 : (5#i64).val = 5 := by decide
    have c6 : (6#i64).val = 6 := by decide
    have c7 : (7#i64).val = 7 := by decide
    have c8 : (8#i64).val = 8 := by decide
    have c9 : (9#i64).val = 9 := by decide
    have n1 : (9#i64 = 1#i64) = False := by decide
    have n2 : (9#i64 = 2#i64) = False := by decide
    have n3 : (9#i64 = 3#i64) = False := by decide
    have n4 : (9#i64 = 4#i64) = False := by decide
    have n5 : (9#i64 = 5#i64) = False := by decide
    have n6 : (9#i64 = 6#i64) = False := by decide
    have n7 : (9#i64 = 7#i64) = False := by decide
    have n8 : (9#i64 = 8#i64) = False := by decide
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, if_false, if_true]
    rw [i64_add_reduce total 140704#i64 (by rw [c140704]; omega) (by rw [c140704]; omega)]
    rw [i64_add_reduce (9#i64) (1#i64) (by rw [c9]; rw [c1]; omega) (by rw [c9]; rw [c1]; omega)]
    simp only [Std.pure_bind]
    rfl

/-- Recurrence for `futureSum` when `k ≤ upper`. -/
theorem futureSum_succ (k upper : ℤ) (hk : k ≤ upper) :
    futureSum k upper = fZ k + futureSum (k + 1) upper := by
  have hd : (upper - k + 1).toNat = (upper - k).toNat + 1 := by omega
  have he : (upper - (k + 1) + 1).toNat = (upper - k).toNat := by omega
  unfold futureSum
  show futureSumAux (upper - k + 1).toNat k upper
      = fZ k + futureSumAux (upper - (k + 1) + 1).toNat (k + 1) upper
  rw [hd, he]
  simp only [futureSumAux, if_pos hk]

/-- When `upper < k`, `futureSum` is zero. -/
theorem futureSum_eq_zero (k upper : ℤ) (hk : ¬ k ≤ upper) :
    futureSum k upper = 0 := by
  unfold futureSum futureSumAux
  cases h : (upper - k + 1).toNat with
  | zero => rfl
  | succ d =>
    show (if k ≤ upper then fZ k + futureSumAux d (k + 1) upper else 0) = 0
    rw [if_neg hk]

/-- Main value lemma: the loop terminates with the accumulated sum. -/
theorem loop_value (total k upper : Std.I64) (d : ℕ)
    (hd : (upper.val - k.val + 1).toNat = d)
    (htot_nonneg : 0 ≤ total.val) (htot_hi : total.val ≤ 389497)
    (hk1 : 1 ≤ k.val) (hk9 : k.val ≤ 9) (hku : k.val ≤ upper.val)
    (hupper : upper.val ≤ 9)
    (H : total.val + futureSum k.val upper.val ≤ 389497) :
    ∃ V : Std.I64, number_of_patterns_loop total k upper = ok V ∧
      V.val = total.val + futureSum k.val upper.val := by
  induction d generalizing total k with
  | zero =>
    -- d = 0 ⇒ k > upper
    have hkupper : ¬ (k.val ≤ upper.val) := by omega
    have hz : futureSum k.val upper.val = 0 := futureSum_eq_zero k.val upper.val hkupper
    refine ⟨total, ?_, ?_⟩
    · rw [loop_step]
      unfold number_of_patterns_loop.body
      have hnot : ¬ (k ≤ upper) := by
        intro hle
        exact hkupper ((IScalar.le_equiv k upper).mp hle)
      simp only [hnot, if_false, Std.pure_bind]
    · rw [hz]; ring
  | succ d ih =>
    -- d+1 > 0 ⇒ k ≤ upper
    have hkupper' : k.val ≤ upper.val := by omega
    have hle : k ≤ upper := (IScalar.le_equiv k upper).mpr hkupper'
    -- bounds for current k are exactly hk1, hk9
    -- step value facts
    have hstep := step_val_safe total k htot_nonneg htot_hi hk1 hk9
    -- body reduces
    have hbody := body_step upper total k hle htot_nonneg htot_hi hk1 hk9
    -- new state values
    set tv : Std.I64 := IScalar.ofIntCore (total.val + fZ k.val)
      (by have := hstep;
          show (-2 ^ ((IScalarTy.I64).numBits - 1) : ℤ) ≤ _ ∧ _ < _
          rw [show (IScalarTy.I64).numBits = 64 from rfl]; exact this) with htv
    set kv : Std.I64 := IScalar.ofIntCore (k.val + 1)
      (by have := inc_val_safe k hk1 hk9;
          show (-2 ^ ((IScalarTy.I64).numBits - 1) : ℤ) ≤ _ ∧ _ < _
          rw [show (IScalarTy.I64).numBits = 64 from rfl]; exact this) with hkv
    have htv_val : tv.val = total.val + fZ k.val := by rw [htv]; exact IScalar.ofInt_val_eq _
    have hkv_val : kv.val = k.val + 1 := by rw [hkv]; exact IScalar.ofInt_val_eq _
    -- new bounds
    have htv_nonneg : 0 ≤ tv.val := by
      rw [htv_val]
      exact add_nonneg htot_nonneg (fZ_nonneg k.val)
    have htv_hi : tv.val ≤ 389497 := by
      -- futureSum k upper ≥ fZ k, and total + futureSum k ≤ 389497
      have hge : fZ k.val ≤ futureSum k.val upper.val := by
        rw [futureSum_succ k.val upper.val hkupper']
        exact le_add_of_nonneg_right (futureSum_nonneg (k.val + 1) upper.val)
      calc tv.val = total.val + fZ k.val := htv_val
        _ ≤ total.val + futureSum k.val upper.val := by gcongr
        _ ≤ 389497 := H
    have hk1' : 1 ≤ kv.val := by rw [hkv_val]; omega
    -- split on whether the new index is still ≤ upper
    by_cases hknew : kv.val ≤ upper.val
    · -- recurse via ih
      have hk9' : kv.val ≤ 9 := le_trans hknew hupper
      have hd' : (upper.val - kv.val + 1).toNat = d := by
        rw [hkv_val]; omega
      have H' : tv.val + futureSum kv.val upper.val ≤ 389497 := by
        -- futureSum k upper = fZ k + futureSum (k+1) upper
        have hrec : futureSum k.val upper.val = fZ k.val + futureSum (k.val + 1) upper.val :=
          futureSum_succ k.val upper.val hkupper'
        have hfs := futureSum_nonneg (k.val + 1) upper.val
        have hv1 : tv.val = total.val + fZ k.val := htv_val
        have hv2 : kv.val = k.val + 1 := hkv_val
        have hH : total.val + futureSum k.val upper.val ≤ 389497 := H
        have key : futureSum kv.val upper.val = futureSum (k.val + 1) upper.val := by
          rw [hv2]
        rw [key, hv1]
        omega
      obtain ⟨V, hVeq, hVval⟩ := ih tv kv hd' htv_nonneg htv_hi hk1' hk9' hknew H'
      refine ⟨V, ?_, ?_⟩
      · -- number_of_patterns_loop total k upper = ok V
        rw [loop_step, hbody, Std.pure_bind]
        exact hVeq
      · -- V.val = total.val + futureSum k upper
        have hrec : futureSum k.val upper.val = fZ k.val + futureSum (k.val + 1) upper.val :=
          futureSum_succ k.val upper.val hkupper'
        rw [hVval, htv_val, hrec, hkv_val]
        ring
    · -- new index > upper ⇒ loop terminates immediately
      have hd' : (upper.val - kv.val + 1).toNat = 0 := by
        rw [hkv_val]; omega
      have hnotf : ¬ (kv ≤ upper) := by
        intro hle; exact hknew ((IScalar.le_equiv kv upper).mp hle)
      refine ⟨tv, ?_, ?_⟩
      · rw [loop_step, hbody, Std.pure_bind]
        show number_of_patterns_loop tv kv upper = ok tv
        rw [loop_step]
        unfold number_of_patterns_loop.body
        simp only [hnotf, if_false, Std.pure_bind]
      · -- tv.val = total.val + futureSum k upper
        rw [htv_val]
        have hrec : futureSum k.val upper.val = fZ k.val + futureSum (k.val + 1) upper.val :=
          futureSum_succ k.val upper.val hkupper'
        have hzero : futureSum (k.val + 1) upper.val = 0 := by
          have h := futureSum_eq_zero kv.val upper.val (by
            intro hle; exact hknew ((IScalar.le_equiv kv upper).mp hle))
          rwa [hkv_val] at h
        rw [hrec, hzero]
        ring

end Aegis.NumberOfPatterns

end -- Aegis.NumberOfPatterns.Code.LoopHelpers

/-!
# Specifications of `Aegis.NumberOfPatterns.number_of_patterns`

LeetCode problem `android-unlock-patterns`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.NumberOfPatterns (number_of_patterns)
open Aegis.NumberOfPatterns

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

theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (s : α) :
    Aeneas.Std.loop body s = (do
      let r ← body s
      match r with
        | ControlFlow.cont x => Aeneas.Std.loop body x
        | ControlFlow.done x => ok x) := by
  conv_lhs => rw [loop.eq_1]
  rfl



/-- Whenever the function returns a result r, r <= 389497.
  Preconditions: 1 <= m <= 9 and 1 <= n <= 9. -/
theorem spec_4 (m n r : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9)
    (h : number_of_patterns m n = ok r) :
    r.val ≤ 389497 := by
  -- upper = n since n ≤ 9
  have hnle : n ≤ 9#i64 := by
    have := (IScalar.le_equiv n (9#i64)).mpr (by simpa using hn_hi)
    simpa using this
  have hgt : ¬ (n > 9#i64) := by
    intro hlt; exact absurd hnle (not_le.mpr hlt)
  -- unfold number_of_patterns
  have hdef : number_of_patterns m n = number_of_patterns_loop 0#i64 m n := by
    unfold number_of_patterns
    simp only [hgt, if_false, Std.pure_bind]
  rw [hdef] at h
  by_cases hmn : m.val ≤ n.val
  · -- main case: loop runs and terminates with the accumulated sum
    have hd : (n.val - m.val + 1).toNat = (n.val - m.val + 1).toNat := rfl
    have h0nonneg : 0 ≤ (0#i64).val := by decide
    have h0hi : (0#i64).val ≤ 389497 := by decide
    have hupper : n.val ≤ 9 := hn_hi
    have H : (0#i64).val + futureSum m.val n.val ≤ 389497 := by
      have hfs := futureSum_le m.val n.val hm_lo hmn hn_hi
      have : (0#i64).val = 0 := by decide
      rw [this]; omega
    obtain ⟨V, hVeq, hVval⟩ :=
      loop_value (0#i64) m n ((n.val - m.val + 1).toNat) hd h0nonneg h0hi
        hm_lo hm_hi hmn hupper H
    -- from hVeq and h: ok r = ok V, so r = V
    have hrV : r = V := by
      have heq : (ok r : Result Std.I64) = ok V := by rw [← h, hVeq]
      unfold Result Result.ok at heq
      exact Data.Coinductive.ret_inj (E := I64) (α := RustEffect) |>.mp heq
    rw [hrV]
    have hfs := futureSum_le m.val n.val hm_lo hmn hn_hi
    have h0 : (0#i64).val = 0 := by decide
    rw [hVval, h0]; omega
  · -- m > n: loop terminates immediately with total = 0
    have hkupper : ¬ (m ≤ n) := by
      intro hle; exact hmn ((IScalar.le_equiv m n).mp hle)
    have hbody : number_of_patterns_loop.body n (0#i64) m = ok (ControlFlow.done (0#i64)) := by
      unfold number_of_patterns_loop.body
      simp only [hkupper, if_false]
    have hterm : number_of_patterns_loop (0#i64) m n = ok (0#i64) := by
      rw [loop_step, hbody]
      simp only [Std.pure_bind]
    rw [hterm] at h
    have hr0 : r = (0#i64) := by
      have h2 := h
      unfold Result Result.ok at h2
      exact (Data.Coinductive.ret_inj (E := I64) (α := RustEffect) |>.mp h2).symm
    rw [hr0]; decide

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
  sorry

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
