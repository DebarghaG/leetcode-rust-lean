import Aegis.MinSteps.Code.Funs

/-
Proof of `spec_9` (2-keys-keyboard).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MinSteps.Helpers

/-!
# Helper lemmas for `Aegis.MinSteps.min_steps`

These develop the reasoning needed to prove properties of
`Aegis.MinSteps.min_steps`, the "sum of prime factors with multiplicity"
function (LeetCode `2-keys-keyboard`).
-/

open Aegis.MinSteps Aeneas Aeneas.Std Result ControlFlow

namespace Aegis.MinSteps

/-- One step of the inner loop equation. -/
theorem min_steps_loop0_loop0_step (m ans d : Aeneas.Std.I64) :
    min_steps_loop0_loop0 m ans d =
      (min_steps_loop0_loop0.body d m ans >>= fun r => match r with
        | cont x => min_steps_loop0_loop0 x.1 x.2 d
        | done x => ok x) := by
  conv_lhs => rw [min_steps_loop0_loop0.eq_def, Aeneas.Std.loop]
  simp only [min_steps_loop0_loop0.eq_def]
  congr 1
  funext r
  cases r <;> rfl

/-- One step of the outer loop equation. -/
theorem min_steps_loop0_step (m ans d : Aeneas.Std.I64) :
    min_steps_loop0 m ans d =
      (min_steps_loop0.body m ans d >>= fun r => match r with
        | cont x => min_steps_loop0 x.1 x.2.1 x.2.2
        | done x => ok x) := by
  conv_lhs => rw [min_steps_loop0.eq_def, Aeneas.Std.loop]
  simp only [min_steps_loop0.eq_def]
  congr 1
  funext r
  cases r <;> rfl

/-- The inner loop body. -/
theorem min_steps_loop0_loop0_body_eq (d m ans : Aeneas.Std.I64) :
    min_steps_loop0_loop0.body d m ans =
      (m % d >>= fun i => if i = 0#i64 then
        (do let ans1 ← ans + d
            let m1 ← m / d
            ok (cont (m1, ans1)))
        else ok (done (m, ans))) := rfl

/-- The outer loop body. -/
theorem min_steps_loop0_body_eq (m ans d : Aeneas.Std.I64) :
    min_steps_loop0.body m ans d =
      (d * d >>= fun i => if i ≤ m then
        (do let (m1, ans1) ← min_steps_loop0_loop0 m ans d
            let d1 ← d + 1#i64
            ok (cont (m1, ans1, d1)))
        else ok (done (m, ans))) := rfl

/-- The value of `m % d` when `d ≠ 0`. -/
theorem mod_eq_ok (m d : Aeneas.Std.I64) (hd : d.val ≠ 0) :
    m % d = ok (⟨m.bv.srem d.bv⟩ : Aeneas.Std.I64) := by
  simp only [HMod.hMod, IScalar.rem]
  rw [if_pos (by simpa using hd)]

/-- The value of the remainder produced by `m % d`. -/
theorem mod_val_eq (m d : Aeneas.Std.I64) (hd : d.val ≠ 0) (hm : 0 ≤ m.val) :
    (⟨m.bv.srem d.bv⟩ : Aeneas.Std.I64).val = m.val % d.val := by
  show (m.bv.srem d.bv : BitVec 64).toInt = m.val % d.val
  rw [BitVec.toInt_srem]
  show m.val.tmod d.val = m.val % d.val
  rw [Int.tmod_eq_emod_of_nonneg hm]

/-- The value of `a * b` when the product does not overflow. -/
theorem mul_eq_ok (a b : Aeneas.Std.I64)
    (hbound : -(2:ℤ) ^ (64 - 1) ≤ a.val * b.val ∧ a.val * b.val < 2 ^ (64 - 1)) :
    a * b = ok (⟨a.bv.mul b.bv⟩ : Aeneas.Std.I64) := by
  show Aeneas.Std.IScalar.mul a b = _
  unfold Aeneas.Std.IScalar.mul Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val * b.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [decide_eq_true_eq]
    exact hbound
  rw [dif_pos hb]
  show Result.ok (Aeneas.Std.IScalar.ofIntCore (a.val * b.val) _) = _
  congr 1
  apply Aeneas.Std.IScalar.val_eq_imp_iff.mpr
  show (Aeneas.Std.IScalar.ofIntCore (a.val * b.val) _).val = (⟨a.bv.mul b.bv⟩ : Aeneas.Std.I64).val
  rw [IScalar.ofInt_val_eq]
  show (a.bv.toInt) * (b.bv.toInt) = (a.bv.mul b.bv : BitVec 64).toInt
  symm
  apply BitVec.toInt_mul_of_not_smulOverflow
  unfold BitVec.smulOverflow
  have e1 : a.bv.toInt = a.val := rfl
  have e2 : b.bv.toInt = b.val := rfl
  have hb1 : -(2:ℤ) ^ (64 - 1) ≤ a.val * b.val := hbound.1
  have hb2 : a.val * b.val < 2 ^ (64 - 1) := hbound.2
  have h1 : decide (a.bv.toInt * b.bv.toInt ≥ 2 ^ (64 - 1)) = false := by
    rw [decide_eq_false_iff_not, e1, e2]; intro h; linarith
  have h2 : decide (a.bv.toInt * b.bv.toInt < -2 ^ (64 - 1)) = false := by
    rw [decide_eq_false_iff_not, e1, e2]; intro h; linarith
  rw [h1, h2]; simp

/-- The value of `a + b` when the sum does not overflow. -/
theorem add_eq_ok (a b : Aeneas.Std.I64)
    (hbound : -(2:ℤ) ^ (64 - 1) ≤ a.val + b.val ∧ a.val + b.val < 2 ^ (64 - 1)) :
    a + b = ok (⟨a.bv.add b.bv⟩ : Aeneas.Std.I64) := by
  show Aeneas.Std.IScalar.add a b = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val + b.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [decide_eq_true_eq]
    exact hbound
  rw [dif_pos hb]
  show Result.ok (Aeneas.Std.IScalar.ofIntCore (a.val + b.val) _) = _
  congr 1
  apply Aeneas.Std.IScalar.val_eq_imp_iff.mpr
  show (Aeneas.Std.IScalar.ofIntCore (a.val + b.val) _).val = (⟨a.bv.add b.bv⟩ : Aeneas.Std.I64).val
  rw [IScalar.ofInt_val_eq]
  show (a.bv.toInt) + (b.bv.toInt) = (a.bv.add b.bv : BitVec 64).toInt
  symm
  apply BitVec.toInt_add_of_not_saddOverflow
  unfold BitVec.saddOverflow
  have e1 : a.bv.toInt = a.val := rfl
  have e2 : b.bv.toInt = b.val := rfl
  have hb1 : -(2:ℤ) ^ (64 - 1) ≤ a.val + b.val := hbound.1
  have hb2 : a.val + b.val < 2 ^ (64 - 1) := hbound.2
  have h1 : decide (a.bv.toInt + b.bv.toInt ≥ 2 ^ (64 - 1)) = false := by
    rw [decide_eq_false_iff_not, e1, e2]; intro h; linarith
  have h2 : decide (a.bv.toInt + b.bv.toInt < -2 ^ (64 - 1)) = false := by
    rw [decide_eq_false_iff_not, e1, e2]; intro h; linarith
  rw [Bool.not_eq_true]
  show (decide (a.bv.toInt + b.bv.toInt ≥ 2 ^ (64 - 1)) ||
    decide (a.bv.toInt + b.bv.toInt < -2 ^ (64 - 1))) = false
  rw [h1, h2]; simp

/-- Collapse a nested double-bind over `ok` values (with destructuring), matching
the shape produced by the outer loop body. -/
theorem bind_ok_destruct {α β γ δ : Type} (x : α × β) (y : γ)
    (g : α × β → γ → δ) :
    (do let (a, b) ← ok x; let c ← ok y; ok (g (a, b) c)) =
      ok (g x y) := by
  cases x with
  | mk a b =>
    have h1 : (do let (a, b) ← ok (a, b); let c ← ok y; ok (g (a, b) c)) =
        (do let c ← ok y; ok (g (a, b) c)) := bind_tc_ok (a, b) _
    exact h1.trans (bind_tc_ok y (fun c => ok (g (a, b) c)))

/-- The inner loop terminates in one step when `d ∤ m` (with `m ≥ 0`, `d ≠ 0`). -/
theorem min_steps_loop0_loop0_of_not_dvd (m ans d : Aeneas.Std.I64)
    (hd : d.val ≠ 0) (hm : 0 ≤ m.val) (hnd : ¬ (d.val ∣ m.val)) :
    min_steps_loop0_loop0 m ans d = ok (m, ans) := by
  rw [min_steps_loop0_loop0_step, min_steps_loop0_loop0_body_eq,
      mod_eq_ok m d hd, bind_tc_ok]
  -- now the if with i = ⟨m.bv.srem d.bv⟩
  have hival : (⟨m.bv.srem d.bv⟩ : Aeneas.Std.I64).val = m.val % d.val :=
    mod_val_eq m d hd hm
  have hne : (⟨m.bv.srem d.bv⟩ : Aeneas.Std.I64) ≠ 0#i64 := by
    intro h
    apply hnd
    have : (⟨m.bv.srem d.bv⟩ : Aeneas.Std.I64).val = (0#i64 : Aeneas.Std.I64).val := by rw [h]
    rw [hival] at this
    rw [show (0#i64 : Aeneas.Std.I64).val = 0 from rfl] at this
    exact Int.dvd_of_emod_eq_zero this
  rw [if_neg hne, bind_tc_ok]

/-- The product of two bounded `I64` values does not overflow. -/
theorem not_smulOverflow_of_bounds (a b : Aeneas.Std.I64)
    (hbound : -(2:ℤ) ^ (64 - 1) ≤ a.val * b.val ∧ a.val * b.val < 2 ^ (64 - 1)) :
    ¬ a.bv.smulOverflow b.bv := by
  unfold BitVec.smulOverflow
  have e1 : a.bv.toInt = a.val := rfl
  have e2 : b.bv.toInt = b.val := rfl
  have hb1 : -(2:ℤ) ^ (64 - 1) ≤ a.val * b.val := hbound.1
  have hb2 : a.val * b.val < 2 ^ (64 - 1) := hbound.2
  have h1 : decide (a.bv.toInt * b.bv.toInt ≥ 2 ^ (64 - 1)) = false := by
    rw [decide_eq_false_iff_not, e1, e2]; intro h; linarith
  have h2 : decide (a.bv.toInt * b.bv.toInt < -2 ^ (64 - 1)) = false := by
    rw [decide_eq_false_iff_not, e1, e2]; intro h; linarith
  rw [Bool.not_eq_true]
  show (decide (a.bv.toInt * b.bv.toInt ≥ 2 ^ (64 - 1)) ||
    decide (a.bv.toInt * b.bv.toInt < -2 ^ (64 - 1))) = false
  rw [h1, h2]; simp

/-- The I64 successor built from a BitVec addition. -/
theorem succ_val_eq (d : Aeneas.Std.I64)
    (hb1 : -(2:ℤ) ^ (64 - 1) ≤ d.val + 1) (hb2 : d.val + 1 < 2 ^ (64 - 1)) :
    (⟨d.bv.add (1 : BitVec 64)⟩ : Aeneas.Std.I64).val = d.val + 1 := by
  show (d.bv.add (1 : BitVec 64)).toInt = d.val + 1
  have key : (d.bv.add (1 : BitVec 64)).toInt = d.bv.toInt + (1 : BitVec 64).toInt :=
    BitVec.toInt_add_of_not_saddOverflow (by
      unfold BitVec.saddOverflow
      have e1 : d.bv.toInt = d.val := rfl
      have e2 : (1 : BitVec 64).toInt = (1 : ℤ) := rfl
      have h1 : decide (d.bv.toInt + (1 : BitVec 64).toInt ≥ 2 ^ (64 - 1)) = false := by
        rw [decide_eq_false_iff_not, e1, e2]; intro h; linarith
      have h2 : decide (d.bv.toInt + (1 : BitVec 64).toInt < -2 ^ (64 - 1)) = false := by
        rw [decide_eq_false_iff_not, e1, e2]; intro h; linarith
      rw [Bool.not_eq_true]
      show (decide (d.bv.toInt + (1 : BitVec 64).toInt ≥ 2 ^ (64 - 1)) ||
        decide (d.bv.toInt + (1 : BitVec 64).toInt < -2 ^ (64 - 1))) = false
      rw [h1, h2]; simp)
  rw [key]; rfl

/-- For an odd prime `n` and any starting divisor `d ≥ 2`, the outer loop
returns `(n, ans)` unchanged. -/
theorem min_steps_loop0_prime
    (n : Aeneas.Std.I64) (hn2 : 2 < n.val) (hn1000 : n.val ≤ 1000)
    (hnprime : ∀ d : ℤ, 1 ≤ d → d ∣ n.val → d = 1 ∨ d = n.val)
    (ans d : Aeneas.Std.I64) (hd : 2 ≤ d.val) (hdn : d.val ≤ n.val) :
    min_steps_loop0 n ans d = ok (n, ans) := by
  -- For any divisor `e` with `2 ≤ e.val ≤ n.val`, the square bounds hold.
  have hsq : ∀ e : Aeneas.Std.I64, 2 ≤ e.val → e.val ≤ 1001 →
      -(2:ℤ) ^ (64 - 1) ≤ e.val * e.val ∧ e.val * e.val < 2 ^ (64 - 1) := by
    intro e he2 hen
    have hb : e.val ≤ 1001 := hen
    have hb0 : 0 ≤ e.val := by omega
    have hbig : (2:ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
    have hle : e.val * e.val ≤ 1001 * 1001 := by nlinarith [he2, hb0, hb]
    rw [hbig]
    constructor
    · nlinarith [hle, he2, hb0]
    · nlinarith [hle, he2, hb0]
  -- strong induction on the gap n - d
  generalize hk : n.val.toNat - d.val.toNat = k
  induction k using Nat.strong_induction_on generalizing d with
  | _ k ih =>
    subst hk
    rw [min_steps_loop0_step, min_steps_loop0_body_eq]
    have hdpos : (0:ℤ) ≤ d.val := by omega
    have hd1001 : d.val ≤ 1001 := by omega
    have hnoov : -(2:ℤ) ^ (64 - 1) ≤ d.val * d.val ∧ d.val * d.val < 2 ^ (64 - 1) :=
      hsq d hd hd1001
    have heval' : (⟨d.bv.add (1 : BitVec 64)⟩ : Aeneas.Std.I64).val = d.val + 1 :=
      succ_val_eq d (by nlinarith [hd]) (by nlinarith [hnoov.2])
    have hsuccov : -(2:ℤ) ^ (64 - 1) ≤ (d.val + 1) * (d.val + 1) ∧
        (d.val + 1) * (d.val + 1) < 2 ^ (64 - 1) := by
      have h := hsq (⟨d.bv.add (1 : BitVec 64)⟩ : Aeneas.Std.I64)
        (by rw [heval']; omega) (by rw [heval']; omega)
      rwa [heval'] at h
    -- evaluate the product d * d
    rw [mul_eq_ok d d hnoov, bind_tc_ok]
    by_cases hcase : (⟨d.bv.mul d.bv⟩ : Aeneas.Std.I64) ≤ n
    · -- one iteration, then recurse at d + 1
      rw [if_pos hcase]
      -- the condition d.val*d.val ≤ n.val
      have hcase' : d.val * d.val ≤ n.val := by
        have : (⟨d.bv.mul d.bv⟩ : Aeneas.Std.I64).val ≤ n.val := hcase
        rw [show (⟨d.bv.mul d.bv⟩ : Aeneas.Std.I64).val = (d.bv.mul d.bv : BitVec 64).toInt from rfl] at this
        rwa [show (d.bv.mul d.bv : BitVec 64).toInt = d.val * d.val from
          BitVec.toInt_mul_of_not_smulOverflow (not_smulOverflow_of_bounds d d hnoov)] at this
      -- ¬ d ∣ n
      have hndvd : ¬ (d.val ∣ n.val) := by
        intro hdvd
        rcases hnprime d.val (by omega) hdvd with h | h
        · omega
        · have hdn : d.val = n.val := h
          nlinarith [hcase', hn2, hdn]
      rw [min_steps_loop0_loop0_of_not_dvd n ans d (by omega) (by omega) hndvd]
      -- bounds for the increment d + 1
      have haddbound : -(2:ℤ) ^ (64 - 1) ≤ d.val + (1#i64 : Aeneas.Std.I64).val ∧
          d.val + (1#i64 : Aeneas.Std.I64).val < 2 ^ (64 - 1) := by
        rw [show (1#i64 : Aeneas.Std.I64).val = 1 from rfl]
        constructor
        · nlinarith [hd]
        · nlinarith [hnoov.2, hnoov.1, hd, sq_nonneg (d.val - 1)]
      rw [show (d + (1#i64 : Aeneas.Std.I64)) =
            ok (⟨d.bv.add (1 : BitVec 64)⟩ : Aeneas.Std.I64) from
          add_eq_ok d (1#i64 : Aeneas.Std.I64) haddbound]
      set e : Aeneas.Std.I64 := ⟨d.bv.add (1 : BitVec 64)⟩ with he
      have heval : e.val = d.val + 1 := succ_val_eq d (by nlinarith [hd]) (by nlinarith [hnoov.2])
      have h2e : 2 ≤ e.val := by rw [heval]; omega
      -- e.val ≤ n.val since d+1 ≤ d*d ≤ n
      have hen : e.val ≤ n.val := by
        rw [heval]; nlinarith [hcase', hd]
      have hetnat : e.val.toNat = d.val.toNat + 1 := by
        rw [heval, Int.toNat_add (by omega : (0:ℤ) ≤ d.val) (by norm_num : (0:ℤ) ≤ 1)]
        rfl
      have hgap : n.val.toNat - e.val.toNat < n.val.toNat - d.val.toNat := by
        rw [hetnat]; omega
      have hinner := @bind_ok_destruct I64 I64 I64
        (ControlFlow (I64 × I64 × I64) (I64 × I64)) (n, ans) e
        (fun p c => cont (p.1, p.2, c))
      rw [hinner, bind_tc_ok]
      exact ih (n.val.toNat - e.val.toNat) hgap e h2e hen rfl
    · -- d * d > n, terminate
      rw [if_neg hcase, bind_tc_ok]

/-- For an odd prime `n`, `min_steps n` returns `n`. -/
theorem min_steps_prime
    (n : Aeneas.Std.I64) (hn2 : 2 < n.val) (hn1000 : n.val ≤ 1000)
    (hnprime : ∀ d : ℤ, 1 ≤ d → d ∣ n.val → d = 1 ∨ d = n.val) :
    min_steps n = ok n := by
  rw [min_steps]
  rw [min_steps_loop0_prime n hn2 hn1000 hnprime (0#i64) (2#i64)
    (by norm_num) (by have : (2#i64 : Aeneas.Std.I64).val = 2 := rfl; omega)]
  -- now `do let (m, ans) ← ok (n, 0#i64); if m > 1#i64 then ans + m else ok ans`
  have hinit := bind_tc_ok (n, 0#i64)
    (fun p => match p with
      | (m, ans) => if m > 1#i64 then ans + m else ok ans)
  refine hinit.trans ?_
  -- goal: match (n, 0#i64) with | (m, ans) => if m > 1#i64 then ans + m else ok ans = ok n
  simp only []
  have hgt : (1#i64 : Aeneas.Std.I64) < n := by
    show (1#i64 : Aeneas.Std.I64).bv.toInt < n.bv.toInt
    rw [show (1#i64 : Aeneas.Std.I64).bv.toInt = 1 from rfl]
    show (1:ℤ) < n.val
    omega
  rw [if_pos hgt]
  -- `0 + n = ok n`
  have hbig : (2:ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
  have hbound : -(2:ℤ) ^ (64 - 1) ≤ (0#i64 : Aeneas.Std.I64).val + n.val ∧
      (0#i64 : Aeneas.Std.I64).val + n.val < 2 ^ (64 - 1) := by
    rw [show (0#i64 : Aeneas.Std.I64).val = 0 from rfl, hbig]
    refine ⟨by omega, by omega⟩
  rw [add_eq_ok (0#i64 : Aeneas.Std.I64) n hbound]
  have hzero : (⟨(0#i64 : Aeneas.Std.I64).bv.add n.bv⟩ : Aeneas.Std.I64) = n := by
    apply Aeneas.Std.IScalar.val_eq_imp_iff.mpr
    show ((0#i64 : Aeneas.Std.I64).bv.add n.bv : BitVec 64).toInt = n.bv.toInt
    have hbv : (0#i64 : Aeneas.Std.I64).bv.add n.bv = n.bv := by
      rw [show (0#i64 : Aeneas.Std.I64).bv = 0 from rfl]; exact BitVec.zero_add n.bv
    rw [hbv]
  exact congrArg ok hzero

end Aegis.MinSteps

end -- Aegis.MinSteps.Helpers

/-!
# Specifications of `Aegis.MinSteps.min_steps`

LeetCode problem `2-keys-keyboard`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.MinSteps

inductive Op where
  | copyAll
  | paste
  deriving DecidableEq, Repr

def Op.step : Op → ℤ × ℤ → ℤ × ℤ
  | .copyAll, st => (st.1, st.1)
  | .paste, st => (st.1 + st.2, st.2)

def runOps (st : ℤ × ℤ) : List Op → ℤ × ℤ
  | [] => st
  | o :: os => runOps (Op.step o st) os

def ReachesIn (n : ℤ) (k : ℕ) : Prop :=
  ∃ ops : List Op, ops.length = k ∧ (runOps (1, 0) ops).1 = n

def IsLeastStepCount (n r : ℤ) : Prop :=
  0 ≤ r ∧ ReachesIn n r.toNat ∧ ∀ k : ℕ, ReachesIn n k → r.toNat ≤ k

def IntPrime (m : ℤ) : Prop :=
  2 ≤ m ∧ ∀ d : ℤ, 1 ≤ d → d ∣ m → d = 1 ∨ d = m

def IntOddPrime (m : ℤ) : Prop :=
  2 < m ∧ ∀ d : ℤ, 1 ≤ d → d ∣ m → d = 1 ∨ d = m

def IntComposite (m : ℤ) : Prop :=
  ∃ a b : ℤ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = m

def IntPrimePower (n p : ℤ) (k : ℕ) : Prop :=
  IntPrime p ∧ 2 ≤ k ∧ n = p ^ k

def IntTwoPrimePower (n p q : ℤ) (a b : ℕ) : Prop :=
  IntPrime p ∧ IntPrime q ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ b ∧ n = p ^ a * q ^ b

def IntLeastPrimeDivisor (p n : ℤ) : Prop :=
  IntPrime p ∧ p ∣ n ∧ ∀ q : ℤ, IntPrime q → q ∣ n → p ≤ q

def FactorSums (n s : ℤ) : Prop :=
  ∃ l : List ℤ, (∀ a ∈ l, 2 ≤ a) ∧ l.prod = n ∧ l.sum = s

/-- The function returns a result r and r is the least nonnegative integer k for which there exists a finite sequence of k operations, each operation being either Copy All or Paste, starting from the state (screen = 1, clipboard = 0), where Copy All changes a state (s, c) to (s, s) and Paste changes (s, c) to (s + c, c), such that after the k operations the screen equals n. The clipboard after the last operation is unconstrained.
  Preconditions: 1 <= n <= 1000 (n is the i64 parameter, interpreted as a mathematical integer). -/
theorem spec_1 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ IsLeastStepCount n.val r.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ IsLeastStepCount n.val r.val) := by
  sorry

/-- The function returns a result r; in particular, it does not fail, overflow, or panic on any input in this range.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_2 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r) := by
  sorry

/-- The function returns a result r and r >= 0.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_3 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 0 ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 0 ≤ r.val) := by
  sorry

/-- The function returns a result r and r <= n.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_4 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val ≤ n.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val ≤ n.val) := by
  sorry

/-- The function returns a result r and r >= 2.
  Preconditions: 2 <= n <= 1000. -/
theorem spec_5 (n : Aeneas.Std.I64) (h1 : 2 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 2 ≤ r.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 2 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 2 ≤ r.val) := by
  sorry

/-- The function returns a result r and r = 0.
  Preconditions: n = 1. -/
theorem spec_6 (n : Aeneas.Std.I64) (hn : n.val = 1) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = 0 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn : n.val = 1), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = 0) := by
  sorry

/-- The function returns a result r and r = 2.
  Preconditions: n = 2. -/
theorem spec_7 (n : Aeneas.Std.I64) (hn : n.val = 2) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = 2 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn : n.val = 2), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = 2) := by
  sorry

/-- The function returns a result r and r >= 3.
  Preconditions: 3 <= n <= 1000. -/
theorem spec_8 (n : Aeneas.Std.I64) (h1 : 3 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 3 ≤ r.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 3 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 3 ≤ r.val) := by
  sorry

/-- The function returns a result r and r = n.
  Preconditions: 1 <= n <= 1000 and n is an odd prime (n > 2 and its only positive divisors are 1 and n). -/
theorem spec_9 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (hp : IntOddPrime n.val) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = n.val := by
  exact ⟨n, Aegis.MinSteps.min_steps_prime n hp.1 h2 hp.2, rfl⟩

theorem spec_9_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (hp : IntOddPrime n.val), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = n.val) := by
  sorry

/-- The function returns a result r and r < n.
  Preconditions: 1 <= n <= 1000, n is composite, and n != 4. -/
theorem spec_10 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (hc : IntComposite n.val) (h4 : n.val ≠ 4) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val < n.val := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (hc : IntComposite n.val) (h4 : n.val ≠ 4), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val < n.val) := by
  sorry

/-- The function returns a result r and r = k * p.
  Preconditions: 1 <= n <= 1000 and n = p^k for some prime p and integer k >= 2. -/
theorem spec_11 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (p : ℤ) (k : ℕ) (hpk : IntPrimePower n.val p k) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = (k : ℤ) * p := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (p : ℤ) (k : ℕ) (hpk : IntPrimePower n.val p k), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = (k : ℤ) * p) := by
  sorry

/-- The function returns a result r and r = a * p + b * q.
  Preconditions: 1 <= n <= 1000 and n = p^a * q^b where p and q are distinct primes and a >= 1, b >= 1 are integers. -/
theorem spec_12 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (p q : ℤ) (a b : ℕ) (hpq : IntTwoPrimePower n.val p q a b) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = (a : ℤ) * p + (b : ℤ) * q := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (p q : ℤ) (a b : ℕ) (hpq : IntTwoPrimePower n.val p q a b), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = (a : ℤ) * p + (b : ℤ) * q) := by
  sorry

/-- The function returns a result r and n <= 2^r, where 2^r is the usual integer power and r is the nonnegative operation count.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_13 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ n.val ≤ (2 : ℤ) ^ r.val.toNat := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ n.val ≤ (2 : ℤ) ^ r.val.toNat) := by
  sorry

/-- The function returns a result r and r >= p.
  Preconditions: 1 <= n <= 1000, n > 1, and p is the smallest prime divisor of n (the least prime p such that p divides n). -/
theorem spec_14 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) (hgt : 1 < n.val)
    (p : ℤ) (hp : IntLeastPrimeDivisor p n.val) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ p ≤ r.val := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) (hgt : 1 < n.val)
    (p : ℤ) (hp : IntLeastPrimeDivisor p n.val), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ p ≤ r.val) := by
  sorry

/-- The function returns a result r and there exists a finite sequence of exactly r operations, each being Copy All or Paste, starting from the state (screen = 1, clipboard = 0), where Copy All changes (s, c) to (s, s) and Paste changes (s, c) to (s + c, c), such that after the r operations the screen equals n.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_15 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ ReachesIn n.val r.val.toNat := by
  sorry

theorem spec_15_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ ReachesIn n.val r.val.toNat) := by
  sorry

/-- The function returns a result r; r = 0 when n = 1, and for n >= 2, r equals the sum of the prime factors of n counted with multiplicity (equivalently, the minimum over all factorizations n = a1 * ... * ak with each ai >= 2 of a1 + ... + ak).
  Preconditions: 1 <= n <= 1000. -/
theorem spec_16 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧
      (n.val = 1 → r.val = 0) ∧
      (2 ≤ n.val →
        FactorSums n.val r.val ∧ ∀ s : ℤ, FactorSums n.val s → r.val ≤ s) := by
  sorry

theorem spec_16_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧
      (n.val = 1 → r.val = 0) ∧
      (2 ≤ n.val →
        FactorSums n.val r.val ∧ ∀ s : ℤ, FactorSums n.val s → r.val ≤ s)) := by
  sorry

end AegisSpec.MinSteps
