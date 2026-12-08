import Aegis.MinSteps.Code.Funs

/-
Proof of `spec_11` (2-keys-keyboard).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MinSteps.Eval

/-!
# Value lemmas for `Aeneas.Std.I64` arithmetic

These lemmas connect the monadic arithmetic of the virtual machine type
`Aeneas.Std.I64` to ordinary integer arithmetic on `ℤ`, allowing us to
reason about the `min_steps` loops concretely.
-/

open Aeneas Aeneas.Std Result ControlFlow Error Aegis.MinSteps

namespace Aeneas.MinSteps.Eval

/-- `Std.pure_bind` reduces a bind on `ok`. -/
theorem bind_ok {α : Type} (x : α) (f : α → Result.{0} α) :
    (ok x >>= f) = f x := Std.pure_bind x f

/-- The value of `tryMk x` recovered through a bind, when `x` is in range. -/
theorem tryMk_val (x : ℤ) (hx0 : 0 ≤ x)
    (hx : -2 ^ (64 - 1) ≤ x ∧ x < 2 ^ (64 - 1)) :
    ((Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x : Result Aeneas.Std.I64) >>=
      fun a => (pure a.val : Result ℤ)) = Result.ok x := by
  have hbx : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    simp only [show Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 from rfl,
      decide_eq_true_eq]
    exact hx
  have hbounds : (-2 ^ (64 - 1) ≤ x ∧ x < 2 ^ (64 - 1)) := hx
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.Result.ofOption Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos hbx]
  have key := Std.pure_bind
    (x := (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) x (by
      simpa using hbounds)))
    (f := fun (a : Aeneas.Std.I64) => (pure a.val : Result ℤ))
  refine key.trans ?_
  show Result.ok _ = Result.ok _
  congr 1
  unfold Aeneas.Std.IScalar.val Aeneas.Std.IScalar.ofIntCore
  simp only [show Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 from rfl,
    BitVec.toInt]
  have hmod : (x % 2 ^ 64).toNat = x.toNat := by
    have h1 : 0 ≤ x % 2 ^ 64 := Int.emod_nonneg x (by norm_num)
    have h2 : x % 2 ^ 64 = x := Int.emod_eq_of_lt hx0 (by
      have : (2:ℤ) ^ (64 - 1) ≤ 2 ^ 64 := by norm_num
      linarith [hx.2])
    omega
  show (if 2 * ((x % 2 ^ 64).toNat) < 2 ^ 64 then ((x % 2 ^ 64).toNat : ℤ)
      else ((x % 2 ^ 64).toNat : ℤ) - (2 ^ 64 : ℤ)) = x
  by_cases hc : 2 * ((x % 2 ^ 64).toNat) < 2 ^ 64
  · rw [if_pos hc]; omega
  · rw [if_neg hc]; omega

/-- Value of `x + y` when the sum is in range. -/
theorem add_val (x y : Aeneas.Std.I64)
    (h0 : 0 ≤ x.val + y.val)
    (hs : -2 ^ (64 - 1) ≤ x.val + y.val ∧ x.val + y.val < 2 ^ (64 - 1)) :
    ((x + y : Result Aeneas.Std.I64) >>= fun z => (pure z.val : Result ℤ)) =
      Result.ok (x.val + y.val) := by
  have key := tryMk_val (x.val + y.val) h0 hs
  show ((Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val + y.val) :
      Result Aeneas.Std.I64) >>= fun a => (pure a.val : Result ℤ)) = Result.ok (x.val + y.val)
  exact key

theorem mul_val (x y : Aeneas.Std.I64)
    (h0 : 0 ≤ x.val * y.val)
    (hs : -2 ^ (64 - 1) ≤ x.val * y.val ∧ x.val * y.val < 2 ^ (64 - 1)) :
    ((x * y : Result Aeneas.Std.I64) >>= fun z => (pure z.val : Result ℤ)) =
      Result.ok (x.val * y.val) := by
  have key := tryMk_val (x.val * y.val) h0 hs
  show ((Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val * y.val) :
      Result Aeneas.Std.I64) >>= fun a => (pure a.val : Result ℤ)) = Result.ok (x.val * y.val)
  exact key

theorem div_val (x y : Aeneas.Std.I64) (hy : y.val ≠ 0) (hy1 : y.val ≠ -1)
    (hr : -2 ^ (64 - 1) ≤ x.val.tdiv y.val ∧ x.val.tdiv y.val < 2 ^ (64 - 1)) :
    ((x / y : Result Aeneas.Std.I64) >>= fun z => (pure z.val : Result ℤ)) =
      Result.ok (x.val.tdiv y.val) := by
  show ((Aeneas.Std.IScalar.div x y : Result Aeneas.Std.I64) >>=
      fun z => (pure z.val : Result ℤ)) = Result.ok (x.val.tdiv y.val)
  unfold Aeneas.Std.IScalar.div
  rw [if_pos (by simpa using hy)]
  have hdisj : x.bv ≠ BitVec.intMin Aeneas.Std.IScalarTy.I64.numBits ∨
      y.bv ≠ (-1 : BitVec Aeneas.Std.IScalarTy.I64.numBits) := by
    right
    intro hcontra
    apply hy1
    have := congrArg BitVec.toInt hcontra
    simpa using this
  rw [if_pos ?_]
  · have key := Std.pure_bind
      ((x.bv.sdiv y.bv#iscalar : Aeneas.Std.I64))
      (fun z => (pure z.val : Result ℤ))
    refine key.trans ?_
    show Result.ok _ = Result.ok _
    congr 1
    unfold Aeneas.Std.IScalar.val
    rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ hdisj]
  · intro hdec
    rw [Bool.and_eq_true] at hdec
    exact absurd (decide_eq_true_eq.mp hdec.2) hy1

/-- The value recovered from `m % d` is `m.val.tmod d.val` when `d ≠ 0`. -/
theorem rem_val (m d : Aeneas.Std.I64) (hd : d.val ≠ 0) :
    ((m % d : Result Aeneas.Std.I64) >>= fun x => (pure x.val : Result ℤ)) =
      Result.ok (m.val.tmod d.val) := by
  unfold Aeneas.Std.instHModIScalarResult Aeneas.Std.IScalar.rem
  have h1 : ((d.val != 0) = true) = True := by simp [hd]
  simp only [h1, ite_true]
  have key := Std.pure_bind (m.bv.srem d.bv#iscalar : Aeneas.Std.I64)
    (fun x => (pure x.val : Result ℤ))
  refine key.trans ?_
  show Result.ok _ = Result.ok _
  congr 1
  unfold Aeneas.Std.IScalar.val
  rw [BitVec.toInt_srem]

/-- The result of `m % d` equals `ok (the srem BitVec)` when `d ≠ 0`. -/
theorem mod_result (m d : Aeneas.Std.I64) (hd : d.val ≠ 0) :
    (m % d : Result Aeneas.Std.I64) =
      ok (m.bv.srem d.bv#iscalar : Aeneas.Std.I64) := by
  unfold Aeneas.Std.instHModIScalarResult Aeneas.Std.IScalar.rem
  have h1 : ((d.val != 0) = true) = True := by simp [hd]
  simp only [h1, ite_true]

/-- Result of `x / y` is `ok (sdiv BitVec)` when `y ≠ 0`, `y ≠ -1`. -/
theorem div_result (x y : Aeneas.Std.I64) (hy : y.val ≠ 0) (hy1 : y.val ≠ -1) :
    (x / y : Result Aeneas.Std.I64) =
      ok ((x.bv.sdiv y.bv#iscalar : Aeneas.Std.I64)) := by
  show (Aeneas.Std.IScalar.div x y : Result Aeneas.Std.I64) = _
  unfold Aeneas.Std.IScalar.div
  rw [if_pos (by simpa using hy)]
  have hdisj : x.bv ≠ BitVec.intMin Aeneas.Std.IScalarTy.I64.numBits ∨
      y.bv ≠ (-1 : BitVec Aeneas.Std.IScalarTy.I64.numBits) := by
    right
    intro hcontra
    apply hy1
    have := congrArg BitVec.toInt hcontra
    simpa using this
  rw [if_pos (by
    intro hdec
    rw [Bool.and_eq_true] at hdec
    exact absurd (decide_eq_true_eq.mp hdec.2) hy1)]

/-- Value of `x / y` recovered through a bind equals `tdiv` when `y ≠ 0`, `y ≠ -1`. -/
theorem div_val_eq (x y : Aeneas.Std.I64) (hy : y.val ≠ 0) (hy1 : y.val ≠ -1) :
    ((x / y : Result Aeneas.Std.I64) >>= fun z => (pure z.val : Result ℤ)) =
      Result.ok (x.val.tdiv y.val) := by
  rw [div_result x y hy hy1]
  have key := Std.pure_bind ((x.bv.sdiv y.bv#iscalar : Aeneas.Std.I64))
    (fun z => (pure z.val : Result ℤ))
  refine key.trans ?_
  show Result.ok _ = Result.ok _
  congr 1
  unfold Aeneas.Std.IScalar.val
  exact BitVec.toInt_sdiv_of_ne_or_ne _ _ (by
    right
    intro hcontra
    apply hy1
    have := congrArg BitVec.toInt hcontra
    simpa using this)

end Aeneas.MinSteps.Eval

end -- Aegis.MinSteps.Eval

section -- inlined from Aegis.MinSteps.Unfold

open Aeneas Aeneas.Std Result ControlFlow Error Aegis.MinSteps

namespace Aeneas.MinSteps

variable {α β : Type}

/-- The fix function underlying `Aeneas.Std.loop`. -/
def loopFix (body : α → Aeneas.Std.Result (Aeneas.Std.ControlFlow α β)) :
    (α → Aeneas.Std.Result β) → (α → Aeneas.Std.Result β) :=
  fun g x => do
    let r ← body x
    match r with
      | Aeneas.Std.ControlFlow.cont y => g y
      | Aeneas.Std.ControlFlow.done y => Aeneas.Std.Result.ok y

theorem loopFix_monotone (body : α → Aeneas.Std.Result (Aeneas.Std.ControlFlow α β)) :
    Lean.Order.monotone (loopFix body) := by
  intro h₁ h₂ hle
  apply Lean.Order.le_of_forall_le
  intro x
  refine Lean.Order.MonoBind.bind_mono_right (f₁ := fun r => match r with
      | Aeneas.Std.ControlFlow.cont y => h₁ y | Aeneas.Std.ControlFlow.done y => Aeneas.Std.Result.ok y)
    (f₂ := fun r => match r with
      | Aeneas.Std.ControlFlow.cont y => h₂ y | Aeneas.Std.ControlFlow.done y => Aeneas.Std.Result.ok y) ?_
  intro r
  cases r with
  | cont y => exact hle y
  | done y => exact Lean.Order.PartialOrder.rel_refl

theorem loop_unfold
    (body : α → Aeneas.Std.Result (Aeneas.Std.ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x
          match r with
            | Aeneas.Std.ControlFlow.cont y => Aeneas.Std.loop body y
            | Aeneas.Std.ControlFlow.done y => Aeneas.Std.Result.ok y) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-- Unfolding of `min_steps_loop0_loop0` by one iteration. -/
theorem loop0_loop0_step (m a d : Aeneas.Std.I64) :
    min_steps_loop0_loop0 m a d =
      (do let r ← min_steps_loop0_loop0.body d m a
          match r with
            | Aeneas.Std.ControlFlow.cont y => min_steps_loop0_loop0 y.1 y.2 d
            | Aeneas.Std.ControlFlow.done y => ok y) := by
  conv_lhs => unfold min_steps_loop0_loop0
  rw [loop_unfold]
  conv_rhs => unfold min_steps_loop0_loop0
  simp only [Prod.mk.eta]
  congr 1
  funext r
  cases r with
  | cont y => rfl
  | done y => rfl

/-- Unfolding of `min_steps_loop0` by one iteration. -/
theorem loop0_step (m a d : Aeneas.Std.I64) :
    min_steps_loop0 m a d =
      (do let r ← min_steps_loop0.body m a d
          match r with
            | Aeneas.Std.ControlFlow.cont y => min_steps_loop0 y.1 y.2.1 y.2.2
            | Aeneas.Std.ControlFlow.done y => ok y) := by
  conv_lhs => unfold min_steps_loop0
  rw [loop_unfold]
  conv_rhs => unfold min_steps_loop0
  simp only [Prod.mk.eta]
  congr 1
  funext r
  cases r with
  | cont y => rfl
  | done y => rfl

end Aeneas.MinSteps

end -- Aegis.MinSteps.Unfold

section -- inlined from Aegis.MinSteps.Spec

/-!
# Loop specifications for `min_steps`

We prove structural specifications of the two loops, connecting the monadic
execution to ordinary integer arithmetic.
-/

open Aeneas Aeneas.Std Result ControlFlow Error Aegis.MinSteps
open Aeneas.MinSteps.Eval

namespace Aeneas.MinSteps.Spec

/-- Value of `(0 : I64)`. -/
theorem val_zero : (0#i64 : Aeneas.Std.I64).val = 0 := rfl

/-- Value of `(1 : I64)`. -/
theorem val_one : (1#i64 : Aeneas.Std.I64).val = 1 := rfl

/-- Value of `(2 : I64)`. -/
theorem val_two : (2#i64 : Aeneas.Std.I64).val = 2 := rfl

/-- Value of the remainder BitVec equals `tmod`. -/
theorem srem_val (m d : Aeneas.Std.I64) :
    (m.bv.srem d.bv#iscalar : Aeneas.Std.I64).val = m.val.tmod d.val := by
  unfold Aeneas.Std.IScalar.val
  exact BitVec.toInt_srem _ _

/-- Value of `(a + d)` recovered through a bind. -/
theorem add_bind_val (a d : Aeneas.Std.I64)
    (h0 : 0 ≤ a.val + d.val)
    (hs : -2 ^ (64 - 1) ≤ a.val + d.val ∧ a.val + d.val < 2 ^ (64 - 1)) :
    ((a + d : Result Aeneas.Std.I64) >>= fun z => (pure z.val : Result ℤ)) =
      Result.ok (a.val + d.val) :=
  add_val a d h0 hs

/-- The value of `ofIntCore x` is `x` when `x` is in range. -/
theorem val_ofIntCore (x : ℤ) (hx0 : 0 ≤ x)
    (hx : -2 ^ (64 - 1) ≤ x ∧ x < 2 ^ (64 - 1)) :
    (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) x (by
      simpa using hx)).val = x := by
  unfold Aeneas.Std.IScalar.val Aeneas.Std.IScalar.ofIntCore
  simp only [show Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 from rfl,
    BitVec.toInt]
  have hmod : (x % 2 ^ 64).toNat = x.toNat := by
    have h1 : 0 ≤ x % 2 ^ 64 := Int.emod_nonneg x (by norm_num)
    have h2 : x % 2 ^ 64 = x := Int.emod_eq_of_lt hx0 (by
      have : (2:ℤ) ^ (64 - 1) ≤ 2 ^ 64 := by norm_num
      linarith [hx.2])
    omega
  show (if 2 * ((x % 2 ^ 64).toNat) < 2 ^ 64 then ((x % 2 ^ 64).toNat : ℤ)
      else ((x % 2 ^ 64).toNat : ℤ) - (2 ^ 64 : ℤ)) = x
  by_cases hc : 2 * ((x % 2 ^ 64).toNat) < 2 ^ 64
  · rw [if_pos hc]; omega
  · rw [if_neg hc]; omega

/-- When the sum is in range, `a + d` is `ok` of an I64 with value `a.val + d.val`. -/
theorem add_eq_ok (a d : Aeneas.Std.I64)
    (h0 : 0 ≤ a.val + d.val)
    (hs : -2 ^ (64 - 1) ≤ a.val + d.val ∧ a.val + d.val < 2 ^ (64 - 1)) :
    ∃ s : Aeneas.Std.I64, a + d = ok s ∧ s.val = a.val + d.val := by
  have hbx : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val + d.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    simp only [show Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 from rfl,
      decide_eq_true_eq]
    exact hs
  have hadd : (a + d : Result Aeneas.Std.I64) =
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val + d.val) := rfl
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val + d.val)
      (by simpa using hs), ?_, ?_⟩
  · rw [hadd]
    unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.Result.ofOption
        Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos hbx]
  · exact val_ofIntCore _ h0 hs

/-- The inner loop body, when `d ∣ m`. -/
theorem body_eq_dvd (m d a : Aeneas.Std.I64) (hd : 2 ≤ d.val)
    (hdvd : d.val ∣ m.val)
    (ha0 : 0 ≤ a.val + d.val)
    (ha : -2 ^ (64 - 1) ≤ a.val + d.val ∧ a.val + d.val < 2 ^ (64 - 1)) :
    ∃ q s : Aeneas.Std.I64,
      min_steps_loop0_loop0.body d m a = ok (ControlFlow.cont (q, s)) ∧
      q.val = m.val.tdiv d.val ∧ s.val = a.val + d.val := by
  have hd0 : d.val ≠ 0 := by omega
  unfold min_steps_loop0_loop0.body
  rw [mod_result m d hd0]
  have hval : (m.bv.srem d.bv#iscalar : Aeneas.Std.I64).val = (0#i64 : Aeneas.Std.I64).val := by
    rw [srem_val, val_zero, Int.tmod_eq_zero_of_dvd hdvd]
  have hcond : (m.bv.srem d.bv#iscalar : Aeneas.Std.I64) = (0#i64 : Aeneas.Std.I64) :=
    IScalar.val_eq_imp _ _ hval
  rw [Std.pure_bind, if_pos hcond]
  -- now evaluate `let ans1 ← a + d; let m1 ← m / d; ok (cont (m1, ans1))`
  obtain ⟨s, hadd, hsval⟩ := add_eq_ok a d ha0 ha
  obtain ⟨q, hdiv, hqval⟩ : ∃ q : Aeneas.Std.I64,
      (m / d : Result Aeneas.Std.I64) = ok q ∧ q.val = m.val.tdiv d.val := by
    refine ⟨_, div_result m d hd0 (by omega), ?_⟩
    unfold Aeneas.Std.IScalar.val
    rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (by
      right
      intro hcontra
      apply (show d.val ≠ -1 by omega)
      have := congrArg BitVec.toInt hcontra
      simpa using this)]
  refine ⟨q, s, ?_, ?_, ?_⟩
  · rw [hadd]
    conv_lhs => rw [hdiv]
    rw [Std.pure_bind, Std.pure_bind]
  · exact hqval
  · exact hsval

/-- The inner loop body, when `d ∤ m`. -/
theorem body_eq_ndvd (m d a : Aeneas.Std.I64) (hd : d.val ≠ 0)
    (hndvd : ¬ d.val ∣ m.val) :
    min_steps_loop0_loop0.body d m a = ok (ControlFlow.done (m, a)) := by
  unfold min_steps_loop0_loop0.body
  rw [mod_result m d hd]
  have hval : ¬ (m.bv.srem d.bv#iscalar : Aeneas.Std.I64).val = (0#i64 : Aeneas.Std.I64).val := by
    rw [srem_val, val_zero]
    intro h
    exact hndvd (Int.dvd_of_tmod_eq_zero h)
  have hcond : ¬ (m.bv.srem d.bv#iscalar : Aeneas.Std.I64) = (0#i64 : Aeneas.Std.I64) :=
    fun h => hval (by rw [h])
  rw [Std.pure_bind, if_neg hcond]

/-- The inner loop divides out all factors of `d` from `m`. -/
theorem inner_spec (d m : Aeneas.Std.I64) (a : Aeneas.Std.I64)
    (hd : 2 ≤ d.val) (hm : 1 ≤ m.val) (ha : 0 ≤ a.val)
    (hacc : a.val + d.val * m.val < 2 ^ (64 - 1)) :
    ∃ (ν : ℕ) (m' a' : Aeneas.Std.I64),
      min_steps_loop0_loop0 m a d = ok (m', a') ∧
      m'.val * d.val ^ ν = m.val ∧
      a'.val = a.val + d.val * ν ∧
      ¬ (d.val ∣ m'.val) := by
  -- strong induction on the size of `m`
  generalize hn : m.val.toNat = n
  induction n using Nat.strong_induction_on generalizing m a with
  | _ n ih =>
    subst hn
    by_cases hdvd : d.val ∣ m.val
    · -- divide out one factor of d and recurse
      have hal : a.val < 2 ^ (64 - 1) := by
        show a.bv.toInt < 2 ^ (64 - 1)
        exact BitVec.toInt_lt
      have hadd0 : 0 ≤ a.val + d.val := by nlinarith [ha, hd]
      -- a.val + d.val < 2^63 since d.val ≤ d.val * m.val
      have hbound : -2 ^ (64 - 1) ≤ a.val + d.val ∧ a.val + d.val < 2 ^ (64 - 1) := by
        constructor <;> nlinarith [ha, hal, hd, hm, hacc]
      obtain ⟨q, s, hbody, hqval, hsval⟩ := body_eq_dvd m d a hd hdvd hadd0 hbound
      have hstep := loop0_loop0_step m a d
      rw [hbody] at hstep
      -- size facts about q
      have hcancel : m.val.tdiv d.val * d.val = m.val := Int.tdiv_mul_cancel_of_dvd hdvd
      have hqpos : 1 ≤ q.val := by
        have : 1 ≤ m.val.tdiv d.val * d.val := by rw [hcancel]; exact hm
        nlinarith [hd]
      have hqlt : q.val < m.val := by
        rw [hqval]
        nlinarith [hcancel, hd, hm, Int.tdiv_pos_of_pos_of_dvd (by omega) (by omega) hdvd]
      -- recurse: need the accumulator bound for (s, q)
      have hqnat : q.val.toNat < m.val.toNat := by omega
      have hs0 : 0 ≤ s.val := by rw [hsval]; exact hadd0
      -- new bound: s.val + d.val * q.val < 2^63
      have hqle : q.val ≤ m.val := le_of_lt hqlt
      have hnewbound : s.val + d.val * q.val < 2 ^ (64 - 1) := by
        rw [hsval]
        -- (a + d) + d * q ≤ a + d * m  using q ≤ m, d ≥ 2, m ≥ 1
        nlinarith [hacc, hqle, hd, hm, ha]
      obtain ⟨ν', m', a', hrec, hmul, ha', hndvd'⟩ :=
        ih q.val.toNat hqnat q s hqpos hs0 hnewbound rfl
      refine ⟨ν' + 1, m', a', ?_, ?_, ?_, ?_⟩
      · rw [hstep, Std.pure_bind]
        exact hrec
      · -- m'.val * d^(ν'+1) = m.val
        have hq : m'.val * d.val ^ ν' = q.val := hmul
        rw [pow_succ]
        calc m'.val * (d.val ^ ν' * d.val) = (m'.val * d.val ^ ν') * d.val := by ring
          _ = q.val * d.val := by rw [hq]
          _ = m.val.tdiv d.val * d.val := by rw [hqval]
          _ = m.val := hcancel
      · -- a'.val = a.val + d * (ν'+1)
        rw [ha', hsval]
        push_cast
        ring
      · exact hndvd'
    · -- d does not divide m: loop terminates immediately
      have hstep := loop0_loop0_step m a d
      rw [body_eq_ndvd m d a (by omega) hdvd] at hstep
      refine ⟨0, m, a, ?_, ?_, ?_, ?_⟩
      · rw [hstep, Std.pure_bind]
      · simp
      · simp
      · simpa using hdvd

/-- Product of two `I64` in the Result monad. -/
theorem mul_result (x y : Aeneas.Std.I64) :
    (x * y : Result Aeneas.Std.I64) =
      (Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val * y.val) :
        Result Aeneas.Std.I64) := rfl

/-- Comparison of two `I64` as a `Bool`. -/
theorem le_bool (x y : Aeneas.Std.I64) :
    ((x ≤ y) : Bool) = decide (x.val ≤ y.val) := rfl

/-- The product `d * d` in the Result monad, as an `ok` when in range. -/
theorem mul_ok (d : Aeneas.Std.I64)
    (h0 : 0 ≤ d.val * d.val)
    (hs : -2 ^ (64 - 1) ≤ d.val * d.val ∧ d.val * d.val < 2 ^ (64 - 1)) :
    (d * d : Result Aeneas.Std.I64) =
      ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (d.val * d.val)
        (by simpa using hs)) := by
  show (Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (d.val * d.val) :
      Result Aeneas.Std.I64) = _
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.Result.ofOption
      Aeneas.Std.IScalar.tryMkOpt
  have hbx : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (d.val * d.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    simp only [show Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 from rfl,
      decide_eq_true_eq]
    exact hs
  rw [dif_pos hbx]

/-- The outer loop body, when `d*d ≤ m`. -/
theorem body0_step_dvd (m d a : Aeneas.Std.I64)
    (hc : d.val * d.val ≤ m.val)
    (hd0 : 0 ≤ d.val * d.val)
    (hdr : -2 ^ (64 - 1) ≤ d.val * d.val ∧ d.val * d.val < 2 ^ (64 - 1)) :
    min_steps_loop0.body m a d =
      (do let (m1, ans1) ← min_steps_loop0_loop0 m a d
          let d1 ← d + 1#i64
          ok (cont (m1, ans1, d1))) := by
  show (min_steps_loop0.body m a d) = _
  unfold min_steps_loop0.body
  rw [mul_ok d hd0 hdr, Std.pure_bind]
  have hval : (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
      (d.val * d.val) (by simpa using hdr)).val = d.val * d.val :=
    val_ofIntCore _ hd0 hdr
  have hprop : (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
      (d.val * d.val) (by simpa using hdr) : Aeneas.Std.I64) ≤ m := by
    show (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
      (d.val * d.val) (by simpa using hdr)).val ≤ m.val
    rw [hval]; exact hc
  rw [if_pos hprop]

/-- The outer loop body, when `m < d*d`. -/
theorem body0_step_ndvd (m d a : Aeneas.Std.I64)
    (hc : m.val < d.val * d.val)
    (hd0 : 0 ≤ d.val * d.val)
    (hdr : -2 ^ (64 - 1) ≤ d.val * d.val ∧ d.val * d.val < 2 ^ (64 - 1)) :
    min_steps_loop0.body m a d = ok (done (m, a)) := by
  show (min_steps_loop0.body m a d) = _
  unfold min_steps_loop0.body
  rw [mul_ok d hd0 hdr, Std.pure_bind]
  have hval : (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
      (d.val * d.val) (by simpa using hdr)).val = d.val * d.val :=
    val_ofIntCore _ hd0 hdr
  have hprop : ¬ ((Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
      (d.val * d.val) (by simpa using hdr) : Aeneas.Std.I64) ≤ m) := by
    intro hle
    have : (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
      (d.val * d.val) (by simpa using hdr)).val ≤ m.val := hle
    rw [hval] at this
    omega
  rw [if_neg hprop]

/-- A local `IntPrime` (in the sense of the specification) is a Mathlib prime. -/
theorem intPrime_prime {p : ℤ} (hp : 2 ≤ p)
    (hdvd : ∀ d : ℤ, 1 ≤ d → d ∣ p → d = 1 ∨ d = p) :
    Prime p := by
  rw [Int.prime_iff_natAbs_prime]
  rw [Nat.prime_def]
  have hpos : 0 < p := by omega
  constructor
  · -- 2 ≤ p.natAbs
    omega
  · intro m hm
    -- transfer `m ∣ p.natAbs` to `↑m ∣ p`
    have hmnat : (m : ℤ) ∣ p := by
      have : (m : ℤ) ∣ (p.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hm
      simpa [Int.natAbs_of_nonneg (le_of_lt hpos)] using this
    have hm1 : 1 ≤ (m : ℤ) := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hmnat; omega
      · exact_mod_cast h
    rcases hdvd (m : ℤ) hm1 hmnat with h | h
    · left; exact_mod_cast h
    · right
      have : (m : ℤ) = p := h
      have : (m : ℤ) = (p.natAbs : ℤ) := by
        rw [this, Int.natAbs_of_nonneg (le_of_lt hpos)]
      exact_mod_cast this

/-- For a prime `p` and `2 ≤ D < p`, `D` does not divide `p ^ k` (with `k ≥ 1`). -/
theorem not_dvd_prime_pow {p D : ℤ} (hp : Prime p) (hp2 : 2 ≤ p)
    (hD : 2 ≤ D) (hDp : D < p) (hk : 1 ≤ k) :
    ¬ D ∣ p ^ k := by
  intro hdvd
  -- transfer to ℕ
  have hppos : 0 < p := by omega
  have hDpos : 0 < D := by omega
  set P := p.toNat with hP
  set Dn := D.toNat with hDn
  have hPp : Nat.Prime P := by
    have heq : (P : ℤ) = p := by simp [hP, Int.toNat_of_nonneg (le_of_lt hppos)]
    have hPrime : Prime (P : ℤ) := heq ▸ hp
    exact (Nat.prime_iff_prime_int).mpr hPrime
  have hcast : (Dn : ℤ) ∣ (P : ℤ) ^ k := by
    have h1 : (Dn : ℤ) = D := by simp [hDn, Int.toNat_of_nonneg (le_of_lt hDpos)]
    have h2 : (P : ℤ) = p := by simp [hP, Int.toNat_of_nonneg (le_of_lt hppos)]
    rw [h1, h2]; exact hdvd
  have hdvdnat : Dn ∣ P ^ k := by exact_mod_cast hcast
  rw [Nat.dvd_prime_pow hPp] at hdvdnat
  obtain ⟨j, hjle, hjeq⟩ := hdvdnat
  -- Dn = P^j, with Dn ≥ 2 so j ≥ 1
  have hPge : 2 ≤ P := by
    have : (P : ℤ) = p := by simp [hP, Int.toNat_of_nonneg (le_of_lt hppos)]
    omega
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp at hjeq; omega
    · exact h
  -- P^j ≥ P ≥ 2 > Dn? Need Dn < P
  have hDnP : Dn < P := by
    have h1 : (Dn : ℤ) = D := by simp [hDn, Int.toNat_of_nonneg (le_of_lt hDpos)]
    have h2 : (P : ℤ) = p := by simp [hP, Int.toNat_of_nonneg (le_of_lt hppos)]
    have : (Dn : ℤ) < (P : ℤ) := by rw [h1, h2]; exact hDp
    exact_mod_cast this
  have : P ≤ P ^ j := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ j := Nat.pow_le_pow_right (by omega) hj1
  omega

/-- The outer loop body, when `d*d ≤ m`, reduces to the continuation `ok (cont ...)`. -/
theorem body0_step_dvd_eq (m a d m1 a1 d1 : Aeneas.Std.I64)
    (hc : d.val * d.val ≤ m.val)
    (hd0 : 0 ≤ d.val * d.val)
    (hdr : -2 ^ (64 - 1) ≤ d.val * d.val ∧ d.val * d.val < 2 ^ (64 - 1))
    (hinner : min_steps_loop0_loop0 m a d = ok (m1, a1))
    (hsucc : (d + 1#i64 : Result Aeneas.Std.I64) = ok d1) :
    min_steps_loop0.body m a d = ok (cont (m1, a1, d1)) := by
  rw [body0_step_dvd m d a hc hd0 hdr, hinner, hsucc]
  simp only [Std.pure_bind]
  rfl

/-- One outer iteration that divides, followed by the continuation, reduces to the
outer loop at the successor divisor. -/
theorem loop0_step_dvd_reduce (m a d m1 a1 d1 : Aeneas.Std.I64)
    (hc : d.val * d.val ≤ m.val)
    (hd0 : 0 ≤ d.val * d.val)
    (hdr : -2 ^ (64 - 1) ≤ d.val * d.val ∧ d.val * d.val < 2 ^ (64 - 1))
    (hinner : min_steps_loop0_loop0 m a d = ok (m1, a1))
    (hsucc : (d + 1#i64 : Result Aeneas.Std.I64) = ok d1) :
    min_steps_loop0 m a d = min_steps_loop0 m1 a1 d1 := by
  rw [loop0_step m a d, body0_step_dvd_eq m a d m1 a1 d1 hc hd0 hdr hinner hsucc]
  simp only [Std.pure_bind]

set_option maxHeartbeats 1000000 in
/-- The outer loop, started at `d`, computes the full factorisation result once
`d` reaches the prime `p`.  Here `n = p ^ k` with `p` prime and `k ≥ 2`. -/
theorem outer_spec (p : ℤ) (k : ℕ) (hp2 : 2 ≤ p) (hk : 2 ≤ k)
    (hp_prime : Prime p)
    (n : Aeneas.Std.I64) (hn : n.val = p ^ k) (hn1000 : n.val ≤ 1000)
    (d : Aeneas.Std.I64) (hd2 : 2 ≤ d.val) (hdp : d.val ≤ p) :
    ∃ ans : Aeneas.Std.I64,
      min_steps_loop0 n 0#i64 d = ok (1#i64, ans) ∧ ans.val = (k : ℤ) * p := by
  have hp0 : 0 < p := by omega
  -- p ≤ 31 since p^2 ≤ p^k = n.val ≤ 1000
  have hpk_pos : 0 < p ^ k := by positivity
  have hp2le : p ^ 2 ≤ p ^ k := by
    apply pow_le_pow_right₀ (by omega) hk
  have hp31 : p ≤ 31 := by
    nlinarith [hpk_pos, hn1000, hp2le]
  -- strong induction on (p - d.val).toNat
  generalize hdn : (p - d.val).toNat = N
  induction N using Nat.strong_induction_on generalizing d with
  | _ N ih =>
    subst hdn
    -- basic range facts
    have hd31 : d.val ≤ 31 := le_trans hdp hp31
    have hbig : (2 : ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
    have hdd_range : 0 ≤ d.val * d.val ∧
        (-2 ^ (64 - 1) ≤ d.val * d.val ∧ d.val * d.val < 2 ^ (64 - 1)) := by
      rw [hbig]; refine ⟨by nlinarith [hd2, hd31], by nlinarith [hd2, hd31], by nlinarith [hd2, hd31]⟩
    -- value of the accumulator 0#i64
    have hzero : (0#i64 : Aeneas.Std.I64).val = 0 := rfl
    have hn1 : 1 ≤ n.val := by rw [hn]; exact one_le_pow₀ (by omega)
    by_cases hcase : d.val = p
    · -- d = p: one outer iteration then inner divides everything, then terminate
      -- first outer iteration
      have hdd_le : d.val * d.val ≤ n.val := by
        rw [hn, hcase]
        have : p * p = p ^ 2 := by ring
        rw [this]
        calc p ^ 2 ≤ p ^ k := hp2le
          _ = p ^ k := rfl
      have hacc : (0#i64 : Aeneas.Std.I64).val + d.val * n.val < 2 ^ (64 - 1) := by
        rw [hzero, hbig]
        have hnn : n.val ≤ 1000 := hn1000
        nlinarith [hd2, hd31, hn1, hnn]
      -- inner spec with d, m=n, a=0
      obtain ⟨ν, m', a', hinner, hmul, ha', hndvd⟩ :=
        inner_spec d n (0#i64) hd2 hn1 (by rw [hzero]) hacc
      -- for d = p, ν = k, m' = 1, a' = p*k
      have hval_eq : d.val = p := hcase
      -- m'.val * d.val^ν = n.val = p^k, and ¬ d.val ∣ m'.val with d.val = p prime
      -- so m' must be 1 and ν = k
      have hpν0 : (0 : ℤ) < p ^ ν := by positivity
      have hm'pos : 1 ≤ m'.val := by
        -- m'.val * p^ν = n.val = p^k > 0, so m'.val ≥ 1
        by_contra hlt
        push_neg at hlt
        have hnval : m'.val * d.val ^ ν = p ^ k := by rw [hmul, hn]
        have hpk : (0 : ℤ) < p ^ k := by positivity
        have hdν : (0 : ℤ) < d.val ^ ν := by
          have := one_le_pow₀ (show (1:ℤ) ≤ d.val by omega) (n := ν)
          linarith
        nlinarith [hnval, hpν0, hpk, hlt, hdν]
      have hm'le : m'.val ≤ n.val := by
        have hdν : (1 : ℤ) ≤ d.val ^ ν := one_le_pow₀ (by omega)
        nlinarith [hmul, hm'pos, hdν]
      -- m' divides n = p^k, m' > 0, p prime ⟹ m' = p^j; and ¬ p ∣ m' ⟹ m' = 1
      have hm'1 : m'.val = 1 := by
        by_contra hne
        -- since ¬ p ∣ m'.val but m'.val ∣ p^k (as m'.val * p^ν = p^k)
        have hdvd_mk : m'.val ∣ p ^ k := by
          refine ⟨p ^ ν, ?_⟩
          have : m'.val * p ^ ν = n.val := by rw [← hval_eq]; exact hmul
          rw [this, hn]
        -- transfer to ℕ: m'.val = p.toNat ^ j
        set Mn := m'.val.toNat with hMn
        set P := p.toNat with hP
        have hMpos : 0 < m'.val := by omega
        have hMcast : (Mn : ℤ) = m'.val := by simp [hMn, Int.toNat_of_nonneg (le_of_lt hMpos)]
        have hPcast : (P : ℤ) = p := by simp [hP, Int.toNat_of_nonneg (le_of_lt hp0)]
        have hcast : (Mn : ℤ) ∣ (P : ℤ) ^ k := by
          rw [hMcast, hPcast]; exact hdvd_mk
        have hdvdnat : Mn ∣ P ^ k := by exact_mod_cast hcast
        have hPp : Nat.Prime P := by
          have hPrime : Prime (P : ℤ) := hPcast ▸ hp_prime
          exact (Nat.prime_iff_prime_int).mpr hPrime
        rw [Nat.dvd_prime_pow hPp] at hdvdnat
        obtain ⟨j, hjle, hjeq⟩ := hdvdnat
        -- Mn = P^j; if j ≥ 1 then P ∣ Mn i.e. p ∣ m'.val, contradiction
        have hj1 : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with h | h
          · subst h; simp at hjeq
            -- Mn = 1 ⟹ m'.val = 1, contradiction
            have hm1 : m'.val = 1 := by
              have hc := hMcast; rw [hjeq] at hc; push_cast at hc; omega
            exact absurd hm1 hne
          · exact h
        -- P ∣ Mn
        have hPdvd : P ∣ Mn := by
          rw [hjeq]; exact dvd_pow_self P (by omega)
        have hpdvd : (p : ℤ) ∣ m'.val := by
          have h1 : (P : ℤ) ∣ (Mn : ℤ) := by exact_mod_cast hPdvd
          rw [hPcast, hMcast] at h1; exact h1
        exact hndvd (hval_eq ▸ hpdvd)
      -- now ν = k since m'.val = 1 ⟹ p^ν = p^k
      have hνk : ν = k := by
        have h1 : m'.val * p ^ ν = p ^ k := by
          have hh : m'.val * d.val ^ ν = p ^ k := by rw [hmul, hn]
          rw [hval_eq] at hh; exact hh
        rw [hm'1, one_mul] at h1
        have hpne : p ^ ν = p ^ k := h1
        rcases lt_trichotomy ν k with h | h | h
        · exact absurd hpne (by
            have := pow_lt_pow_right₀ (by omega : (1:ℤ) < p) h
            omega)
        · exact h
        · exact absurd hpne (by
            have := pow_lt_pow_right₀ (by omega : (1:ℤ) < p) h
            omega)
      -- a'.val = 0 + p * ν = p * k
      have ha'val : a'.val = (k : ℤ) * p := by
        rw [ha', hzero, hval_eq, hνk]; ring
      -- m' = 1#i64
      have hm'one : m' = (1#i64 : Aeneas.Std.I64) :=
        IScalar.val_eq_imp _ _ (by rw [hm'1, val_one])
      -- bound for d.val + 1 (`ofIntCore`/`check_bounds` take the two-part signed bound)
      have hbnd : -2 ^ (64 - 1) ≤ d.val + 1 ∧ d.val + 1 < 2 ^ (64 - 1) := by
        constructor <;> nlinarith [hd2, hd31]
      have hbnd' : -2 ^ (64 - 1) ≤ d.val + (1#i64).val ∧
          d.val + (1#i64).val < 2 ^ (64 - 1) := by
        rw [val_one]; exact hbnd
      -- the successor of `d` as an I64, obtained from the `d + 1#i64` result
      have hbnd1 : (d + 1#i64 : Result Aeneas.Std.I64) =
          ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (d.val + 1)
            hbnd) := by
        show (Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (d.val + (1#i64).val) :
            Result Aeneas.Std.I64) = _
        unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.Result.ofOption
            Aeneas.Std.IScalar.tryMkOpt
        have hbx : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64
            (d.val + (1#i64).val) = true := by
          unfold Aeneas.Std.IScalar.check_bounds
          simp only [show Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 from rfl,
            decide_eq_true_eq]
          exact hbnd'
        rw [dif_pos hbx]
        rfl
      have hsval : (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
          (d.val + 1) hbnd).val = d.val + 1 :=
        val_ofIntCore _ (by omega) hbnd
      set s := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (d.val + 1) hbnd
        with hsdef
      have hsval' : s.val = d.val + 1 := hsval
      -- range facts for the next outer step with d1 = s, m = m' (val 1)
      have hd1_range : 0 ≤ s.val * s.val ∧
          (-2 ^ (64 - 1) ≤ s.val * s.val ∧ s.val * s.val < 2 ^ (64 - 1)) := by
        rw [hsval', hbig]
        refine ⟨by nlinarith [hd2], by nlinarith [hd2, hd31], by nlinarith [hd2, hd31]⟩
      -- compute the full reduction
      refine ⟨a', ?_, ha'val⟩
      have hreduce : min_steps_loop0 n 0#i64 d = min_steps_loop0 m' a' s :=
        loop0_step_dvd_reduce n (0#i64) d m' a' s hdd_le hdd_range.1 hdd_range.2 hinner hbnd1
      rw [hreduce, loop0_step m' a' s]
      -- body with m = m' (val 1) < s*s: ndvd
      rw [body0_step_ndvd m' s a' (by rw [hm'1, hsval']; nlinarith [hd2])
        hd1_range.1 hd1_range.2]
      -- done (m', a') -> ok (m', a'); and m' = 1#i64
      simp only [Std.pure_bind]
      rw [hm'one]
    · -- d < p: inner loop no-op, recurse with d+1
      have hdp_lt : d.val < p := lt_of_le_of_ne hdp hcase
      -- first outer iteration: d*d ≤ n.val
      have hdd_le : d.val * d.val ≤ n.val := by
        rw [hn]
        have hpp : p * p = p ^ 2 := by ring
        calc d.val * d.val ≤ p * p := by nlinarith [hd2, hdp_lt]
          _ = p ^ 2 := hpp
          _ ≤ p ^ k := hp2le
      have hacc : (0#i64 : Aeneas.Std.I64).val + d.val * n.val < 2 ^ (64 - 1) := by
        rw [hzero, hbig]
        have hnn : n.val ≤ 1000 := hn1000
        nlinarith [hd2, hd31, hn1, hnn]
      -- inner spec with d, m=n, a=0; ¬ d ∣ n so ν = 0, m' = n, a' = 0
      obtain ⟨ν, m', a', hinner, hmul, ha', hndvd⟩ :=
        inner_spec d n (0#i64) hd2 hn1 (by rw [hzero]) hacc
      -- since ¬ d.val ∣ n.val = p^k, by not_dvd_prime_pow this is consistent with ν = 0
      have hnd' : ¬ d.val ∣ n.val := by
        rw [hn]
        exact not_dvd_prime_pow hp_prime hp2 hd2 hdp_lt (by omega)
      -- m'.val * d.val^ν = n.val, ¬ d.val ∣ m'.val.  Since d.val ∤ n.val but
      -- d.val ∣ m'.val*d.val^ν when ν ≥ 1, we must have ν = 0.
      have hν0 : ν = 0 := by
        by_contra hne
        have hν1 : 1 ≤ ν := Nat.one_le_iff_ne_zero.mpr hne
        -- then d.val ∣ m'.val * d.val^ν = n.val
        have : d.val ∣ n.val := by
          rw [← hmul]
          exact Dvd.dvd.mul_left (dvd_pow_self d.val hne) m'.val
        exact hnd' this
      subst hν0
      -- now m'.val * 1 = n.val so m' = n; a' = 0
      have hm'n : m'.val = n.val := by
        have h := hmul
        rw [pow_zero, mul_one] at h
        exact h
      have ha'0 : a'.val = 0 := by rw [ha', hzero]; ring
      have hm'eq : m' = n := IScalar.val_eq_imp _ _ hm'n
      have ha'eq : a' = (0#i64 : Aeneas.Std.I64) := IScalar.val_eq_imp _ _ (by
        rw [ha'0, val_zero])
      -- build the successor s of d
      have hbnd : -2 ^ (64 - 1) ≤ d.val + 1 ∧ d.val + 1 < 2 ^ (64 - 1) := by
        constructor <;> nlinarith [hd2, hd31]
      have hbnd' : -2 ^ (64 - 1) ≤ d.val + (1#i64).val ∧
          d.val + (1#i64).val < 2 ^ (64 - 1) := by
        rw [val_one]; exact hbnd
      have hbnd1 : (d + 1#i64 : Result Aeneas.Std.I64) =
          ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (d.val + 1)
            hbnd) := by
        show (Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (d.val + (1#i64).val) :
            Result Aeneas.Std.I64) = _
        unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.Result.ofOption
            Aeneas.Std.IScalar.tryMkOpt
        have hbx : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64
            (d.val + (1#i64).val) = true := by
          unfold Aeneas.Std.IScalar.check_bounds
          simp only [show Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 from rfl,
            decide_eq_true_eq]
          exact hbnd'
        rw [dif_pos hbx]
        rfl
      set s := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (d.val + 1) hbnd
        with hsdef
      have hsval' : s.val = d.val + 1 := val_ofIntCore _ (by omega) hbnd
      -- range facts for successor
      have hbig : (2 : ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
      have hd1_range : 0 ≤ s.val * s.val ∧
          (-2 ^ (64 - 1) ≤ s.val * s.val ∧ s.val * s.val < 2 ^ (64 - 1)) := by
        rw [hsval', hbig]
        refine ⟨by nlinarith [hd2], by nlinarith [hd2, hd31], by nlinarith [hd2, hd31]⟩
      -- bounds for IH at successor s
      have hs2 : 2 ≤ s.val := by rw [hsval']; omega
      have hsp : s.val ≤ p := by rw [hsval']; omega
      have hslt : (p - s.val).toNat < (p - d.val).toNat := by
        have h1 : (p - s.val) = (p - d.val) - 1 := by
          have : s.val = d.val + 1 := hsval'
          omega
        rw [h1]
        have hpos : 0 < p - d.val := by omega
        omega
      -- apply induction hypothesis
      obtain ⟨ans, hans, hansval⟩ := ih (p - s.val).toNat hslt s hs2 hsp rfl
      -- connect `d` to `s` via one outer iteration
      have hd2s : min_steps_loop0 n 0#i64 d = min_steps_loop0 n 0#i64 s :=
        loop0_step_dvd_reduce n (0#i64) d n (0#i64) s hdd_le hdd_range.1 hdd_range.2
          (by rw [hinner, hm'eq, ha'eq]) hbnd1
      refine ⟨ans, ?_, hansval⟩
      rw [hd2s, hans]

end Aeneas.MinSteps.Spec

end -- Aegis.MinSteps.Spec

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
  sorry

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
  obtain ⟨hIntPrime, hk2, hn_eq⟩ := hpk
  have hp2 : 2 ≤ p := hIntPrime.1
  have hp_prime : Prime p := Aeneas.MinSteps.Spec.intPrime_prime hp2 hIntPrime.2
  have hd2 : (2#i64 : Aeneas.Std.I64).val ≤ p := by
    rw [Aeneas.MinSteps.Spec.val_two]; exact hp2
  obtain ⟨ans, hans, hansval⟩ :=
    Aeneas.MinSteps.Spec.outer_spec p k hp2 hk2 hp_prime n hn_eq h2 2#i64
      (by rw [Aeneas.MinSteps.Spec.val_two]) hd2
  -- min_steps reduces min_steps_loop0 n 0#i64 2#i64, with m = 1#i64, so the `if` is false
  refine ⟨ans, ?_, hansval⟩
  unfold Aegis.MinSteps.min_steps
  rw [hans]
  simp only [Std.pure_bind]
  show (if (1#i64 : Aeneas.Std.I64) > 1#i64 then ans + (1#i64) else ok ans) = ok ans
  rw [if_neg (by decide)]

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
