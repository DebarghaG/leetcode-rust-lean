import Aegis.BulbSwitch.Code.Funs

/-
Proof of `spec_6` (bulb-switcher).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BulbSwitch.Code.Reductions

/-!
# Reduction lemmas for `bulb_switch_loop.body`

These lemmas characterise the one-step behaviour of the compiled loop body in
terms of the integer values of the scalar arguments.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.BulbSwitch

namespace Aegis.BulbSwitch.Reductions

/-- Value of the scalar literal `1#i64`. -/
theorem val_one : (1#i64 : Std.I64).val = 1 := by decide

/-- Value of the scalar literal `0#i64`. -/
theorem val_zero : (0#i64 : Std.I64).val = 0 := by decide

/-- `check_bounds` returns `true` for an in-range integer. -/
theorem check_bounds_true (x : ℤ) (hlo : -2 ^ 63 ≤ x) (hhi : x < 2 ^ 63) :
    IScalar.check_bounds IScalarTy.I64 x = true := by
  rw [IScalar.check_bounds, decide_eq_true_iff]
  have : (-2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) := by
    simpa using ⟨hlo, hhi⟩
  exact this

/-- The value of `ofIntCore x h` is `x`, when `x` is in the I64 range and
nonnegative. -/
theorem val_ofIntCore (x : ℤ) (hx : 0 ≤ x) (hhi : x < 2 ^ 63) :
    (IScalar.ofIntCore x (by
      have h64 : IScalarTy.I64.numBits = 64 := rfl
      refine ⟨?_, ?_⟩ <;> rw [h64] <;> omega) : Std.I64).val = x := by
  unfold IScalar.ofIntCore Aeneas.Std.IScalar.val
  simp only [BitVec.toInt]
  show (if 2 * (x % 2 ^ IScalarTy.I64.numBits).toNat < 2 ^ IScalarTy.I64.numBits then
      ((x % 2 ^ IScalarTy.I64.numBits).toNat : ℤ)
    else ((x % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) - 2 ^ IScalarTy.I64.numBits) = x
  have h64 : IScalarTy.I64.numBits = 64 := rfl
  rw [h64]
  have hxmod : x % 2 ^ 64 = x := by
    apply Int.emod_eq_of_lt (by omega)
    have : (2:ℤ)^63 ≤ 2^64 := by norm_num
    omega
  rw [hxmod, if_pos]
  · norm_num; omega
  · norm_num; omega

/-- The scalar addition `r + s` reduces to `ok` of a scalar whose value is
`r.val + s.val`, provided the result stays in range. -/
theorem add_reduce (r s : Std.I64)
    (hpos : 0 ≤ r.val + s.val) (hhi : r.val + s.val < 2 ^ 63) :
    ∃ w : Std.I64, (r + s : Result Std.I64) = ok w ∧ w.val = r.val + s.val := by
  have h64 : IScalarTy.I64.numBits = 64 := rfl
  have hb : (-2 ^ (IScalarTy.I64.numBits - 1) ≤ r.val + s.val ∧
      r.val + s.val < 2 ^ (IScalarTy.I64.numBits - 1)) := by
    rw [h64]; constructor <;> omega
  refine ⟨IScalar.ofIntCore (r.val + s.val) hb, ?_, ?_⟩
  · show IScalar.add r s = ok _
    rw [IScalar.add, IScalar.tryMk]
    show Result.ofOption (IScalar.tryMkOpt IScalarTy.I64 (r.val + s.val)) integerOverflow = ok _
    have hcb : IScalar.check_bounds IScalarTy.I64 (r.val + s.val) = true := by
      apply check_bounds_true
      · omega
      · omega
    rw [IScalar.tryMkOpt, dif_pos hcb]
    rfl
  · exact val_ofIntCore _ hpos hhi

/-- The scalar multiplication `a * b` reduces to `ok` of a scalar whose value
is `a.val * b.val`, provided the result stays in range. -/
theorem mul_reduce (a b : Std.I64)
    (hpos : 0 ≤ a.val * b.val) (hhi : a.val * b.val < 2 ^ 63) :
    ∃ w : Std.I64, (a * b : Result Std.I64) = ok w ∧ w.val = a.val * b.val := by
  have h64 : IScalarTy.I64.numBits = 64 := rfl
  have hb : (-2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val * b.val ∧
      a.val * b.val < 2 ^ (IScalarTy.I64.numBits - 1)) := by
    rw [h64]; constructor <;> omega
  refine ⟨IScalar.ofIntCore (a.val * b.val) hb, ?_, ?_⟩
  · show IScalar.mul a b = ok _
    rw [IScalar.mul, IScalar.tryMk]
    show Result.ofOption (IScalar.tryMkOpt IScalarTy.I64 (a.val * b.val)) integerOverflow = ok _
    have hcb : IScalar.check_bounds IScalarTy.I64 (a.val * b.val) = true := by
      apply check_bounds_true
      · omega
      · omega
    rw [IScalar.tryMkOpt, dif_pos hcb]
    rfl
  · exact val_ofIntCore _ hpos hhi

/-- The scalar comparison `a ≤ b` unfolds to a comparison of integer values. -/
theorem le_iff_val (a b : Std.I64) : (a ≤ b) ↔ a.val ≤ b.val := by
  rw [Aeneas.Std.instLEIScalar]; rfl

/-- One-step reduction of the loop body.  Given `r.val ≥ 0` and `n.val ≤ 10^9`,
the body from state `r` returns `cont w` with `w.val = r.val + 1` when
`(r.val+1)^2 ≤ n.val`, and `done r` otherwise. -/
theorem body_step (n r : Std.I64) (hr0 : 0 ≤ r.val)
    (hrange : (r.val + 1) * (r.val + 1) < 2 ^ 63) :
    ∃ w : Std.I64, w.val = r.val + 1 ∧
      (do let i ← r + 1#i64; let i1 ← i * i; if i1 ≤ n then ok (cont i) else ok (done r))
        = (if (r.val + 1) * (r.val + 1) ≤ n.val
            then ok (cont w)
            else ok (done r)) := by
  have hr1 : r.val + 1 ≤ (r.val + 1) * (r.val + 1) := by nlinarith [hr0]
  obtain ⟨i, hi, hiv⟩ := add_reduce r (1#i64) (by rw [val_one]; omega) (by
    rw [val_one]; omega)
  have hi1 : i.val = r.val + 1 := by rw [val_one] at hiv; exact hiv
  refine ⟨i, hi1, ?_⟩
  -- reduce the first bind
  show ((r + 1#i64 : Result Std.I64) >>= fun i =>
      (do let i1 ← i * i; if i1 ≤ n then ok (cont i) else ok (done r))) = _
  rw [hi, bind_tc_ok]
  -- reduce second bind
  obtain ⟨i1, hi1eq, hi1v⟩ := mul_reduce i i (by rw [hi1]; positivity) (by
    rw [hi1]; exact hrange)
  show ((i * i : Result Std.I64) >>= fun i1 =>
      (if i1 ≤ n then ok (cont i) else ok (done r))) = _
  rw [hi1eq, bind_tc_ok]
  have hval : i1.val = (r.val + 1) * (r.val + 1) := by rw [hi1v, hi1]
  by_cases hc : i1.val ≤ n.val
  · have hc' : (r.val + 1) * (r.val + 1) ≤ n.val := by rw [← hval]; exact hc
    rw [if_pos (by rw [le_iff_val]; exact hc), if_pos hc']
  · have hc' : ¬ (r.val + 1) * (r.val + 1) ≤ n.val := by
      rw [hval] at hc; exact hc
    rw [if_neg (by rw [le_iff_val]; exact hc), if_neg hc']

/-- `unfold ∘ fold = id` for the coinductive `ITree` of the `RustEffect`. -/
theorem unfold_fold_eq {α : Type*}
    (t : Data.Coinductive.ITreeF RustEffect α (Data.Coinductive.ITree RustEffect α)) :
    Data.Coinductive.CoInd.unfold (Data.Coinductive.ITreeF RustEffect α)
      (Data.Coinductive.CoInd.fold (Data.Coinductive.ITreeF RustEffect α) t) = t := by
  cases t with
  | ret a => rfl
  | div => rfl
  | vis i k => rfl

/-- Injectivity of the `ok` constructor on results. -/
theorem result_ok_inj {α : Type*} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  unfold Result at h
  have h2 : Data.Coinductive.CoInd.unfold (Data.Coinductive.ITreeF RustEffect α)
        (Data.Coinductive.CoInd.fold (Data.Coinductive.ITreeF RustEffect α) (Data.Coinductive.ITreeF.ret a))
      = Data.Coinductive.CoInd.unfold (Data.Coinductive.ITreeF RustEffect α)
        (Data.Coinductive.CoInd.fold (Data.Coinductive.ITreeF RustEffect α) (Data.Coinductive.ITreeF.ret b)) :=
    congrArg (fun r => Data.Coinductive.CoInd.unfold (Data.Coinductive.ITreeF RustEffect α) r) h
  rw [unfold_fold_eq, unfold_fold_eq] at h2
  exact Data.Coinductive.ITreeF.ret.injEq .. ▸ h2

end Aegis.BulbSwitch.Reductions

end -- Aegis.BulbSwitch.Code.Reductions

/-!
# Specifications of `Aegis.BulbSwitch.bulb_switch`

LeetCode problem `bulb-switcher`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.BulbSwitch

open Aegis.BulbSwitch (bulb_switch)
open Aegis.BulbSwitch

theorem loop_unfold {α β : Type*} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (do
      let r ← body x
      match r with
        | ControlFlow.cont x => loop body x
        | ControlFlow.done x => ok x : Result β) := by
  conv_lhs => rw [loop.eq_def]
  rfl

theorem loop_spec (n : Std.I64) (hn_ub : n.val ≤ 10^9) : ∀ k : ℕ, ∀ r : Std.I64,
    0#i64 ≤ r → (n.val - r.val).toNat = k → r.val * r.val ≤ n.val →
    (r.val + 1) * (r.val + 1) < 2 ^ 63 →
    ∃ m : Std.I64, bulb_switch_loop n r = ok m ∧ r ≤ m ∧
      m.val * m.val ≤ n.val ∧ n.val < (m.val + 1) * (m.val + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r hr0 hk hrn hrange
    have hr0v : 0 ≤ r.val := by
      have := hr0; rw [Reductions.le_iff_val, Reductions.val_zero] at this; exact this
    rw [bulb_switch_loop.eq_def, loop_unfold]
    -- reduce the body using body_step
    obtain ⟨w, hwv, hbody⟩ := Reductions.body_step n r hr0 hrange
    -- inline the loop body so the goal mentions its do-block
    simp only [bulb_switch_loop.body]
    rw [hbody]
    by_cases hc : (r.val + 1) * (r.val + 1) ≤ n.val
    · -- cont case: recurse on w
      rw [if_pos hc]
      -- basic facts about w
      have hw0 : (0#i64 : Std.I64) ≤ w := by
        have h : (0#i64 : Std.I64).val ≤ w.val := by
          rw [Reductions.val_zero]; rw [hwv]; omega
        exact h
      have hw_le_n : w.val ≤ n.val := by
        have : (r.val + 1) * (r.val + 1) ≤ n.val := hc
        nlinarith [hr0]
      have hwrange : (w.val + 1) * (w.val + 1) < 2 ^ 63 := by
        rw [hwv]
        -- (r.val+2)² < 2^63 ; from (r.val+1)² ≤ n ≤ 10^9
        nlinarith [hc, hn_ub, hr0]
      have hw_sq : w.val * w.val ≤ n.val := by
        rw [hwv]; exact hc
      have hmeasure : (n.val - w.val).toNat < k := by
        rw [hwv]
        -- k = (n.val - r.val).toNat, and w.val = r.val + 1
        have h1 : r.val + 1 ≤ n.val := by nlinarith [hc, hr0]
        omega
      obtain ⟨m, hm_eq, hrm, hmn, hnm⟩ := ih _ hmeasure w hw0 rfl hw_sq hwrange
      refine ⟨m, ?_, ?_, hmn, hnm⟩
      · -- goal: (do let x ← ok (cont w); match ...) = ok m, defeq to loop...w = ok m
        exact bind_tc_ok (ControlFlow.cont w) _ |>.trans hm_eq
      · calc r ≤ r.val + 1 := by omega
          _ = w.val := by rw [hwv]
          _ ≤ m.val := hrm
    · -- done case: result is r
      rw [if_neg hc]
      have hn_lt : n.val < (r.val + 1) * (r.val + 1) := by
        have := hc
        omega
      refine ⟨r, ?_, le_refl _, hrn, hn_lt⟩
      exact bind_tc_ok (ControlFlow.done r) _

def isSquare (z : ℤ) : Prop := ∃ k : ℤ, z = k * k

noncomputable def squareCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter (fun (i : ℕ) => isSquare (i : ℤ))).card

noncomputable def posDivisorCount (i : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 i).filter (fun d => d ∣ i)).card

noncomputable def oddDivisorCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter (fun i => Odd (posDivisorCount i))).card

/-- Whenever bulb_switch(n) returns a result r, r equals the number of integers i with 1 <= i <= n for which there exists an integer k such that i = k*k. Equivalently, r is the number of perfect squares in the interval [1, n] (this count is 0 when n = 0).
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_1 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    r.val = (squareCount n.val.toNat : ℤ) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), r.val = (squareCount n.val.toNat : ℤ)) := by
  sorry

/-- For every n with 0 <= n <= 1000000000, the call bulb_switch(n) returns some result r; it does not fail, panic, or overflow.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_2 (n : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000) :
    ∃ r : Std.I64, bulb_switch n = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (n : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000), ∃ r : Std.I64, bulb_switch n = ok r) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, 0 <= r <= n and r <= 31622.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_3 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    0 ≤ r.val ∧ r.val ≤ n.val ∧ r.val ≤ 31622 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), 0 ≤ r.val ∧ r.val ≤ n.val ∧ r.val ≤ 31622) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, r*r <= n.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_4 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    r.val * r.val ≤ n.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), r.val * r.val ≤ n.val) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, n < (r+1)*(r+1).
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_5 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    n.val < (r.val + 1) * (r.val + 1) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), n.val < (r.val + 1) * (r.val + 1)) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, r = 0 if and only if n = 0.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_6 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    r.val = 0 ↔ n.val = 0 := by
  -- unfold bulb_switch
  have hsw : bulb_switch n =
      (if n ≤ 0#i64 then ok 0#i64 else bulb_switch_loop n 0#i64) := rfl
  rw [hsw] at hr
  constructor
  · -- forward: r.val = 0 → n.val = 0
    intro hr0
    by_contra hn0
    -- n.val ≥ 1, so n > 0, so the if takes the else branch
    have hn_pos : ¬ (n ≤ 0#i64) := by
      rw [Reductions.le_iff_val, Reductions.val_zero]
      omega
    rw [if_neg hn_pos] at hr
    -- now bulb_switch_loop n 0 = ok r; apply loop_spec
    have hr0v : 0 ≤ (0#i64 : Std.I64).val := by
      rw [Reductions.val_zero]
    have hrange : ((0#i64 : Std.I64).val + 1) * ((0#i64 : Std.I64).val + 1) < 2 ^ 63 := by
      rw [Reductions.val_zero]; norm_num
    obtain ⟨m, hm_eq, hrm, hmn, hnm⟩ :=
      loop_spec n hn_ub (n.val - (0#i64).val).toNat (0#i64) hr0v rfl
        (by rw [Reductions.val_zero]; positivity) hrange
    -- m = r since both are results of the same loop
    have hmr : m = r := by
      rw [hm_eq] at hr
      exact Reductions.result_ok_inj hr
    subst hmr
    -- n.val < (r.val+1)^2 and r.val = 0 give n.val < 1
    rw [hr0] at hnm
    omega
  · -- backward: n.val = 0 → r.val = 0
    intro hn0
    have hn_le : n ≤ 0#i64 := by
      rw [Reductions.le_iff_val, Reductions.val_zero]; omega
    rw [if_pos hn_le] at hr
    have hr0eq : r = (0#i64 : Std.I64) := by
      exact (Reductions.result_ok_inj hr).symm
    rw [hr0eq, Reductions.val_zero]

theorem spec_6_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), r.val = 0 ↔ n.val = 0) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, r = 1 if and only if 1 <= n <= 3.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_7 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    r.val = 1 ↔ 1 ≤ n.val ∧ n.val ≤ 3 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), r.val = 1 ↔ 1 ≤ n.val ∧ n.val ≤ 3) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, r equals the number of integers i with 1 <= i <= n whose number of positive divisors is odd.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_8 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    r.val = (oddDivisorCount n.val.toNat : ℤ) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), r.val = (oddDivisorCount n.val.toNat : ℤ)) := by
  sorry

/-- If bulb_switch(a) returns ra and bulb_switch(b) returns rb, then ra <= rb.
  Preconditions: 0 <= a <= b <= 1000000000. -/
theorem spec_9 (a b ra rb : Std.I64) (ha : 0 ≤ a.val) (hab : a.val ≤ b.val)
    (hb_ub : b.val ≤ 1000000000) (hra : bulb_switch a = ok ra) (hrb : bulb_switch b = ok rb) :
    ra.val ≤ rb.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (a b ra rb : Std.I64) (ha : 0 ≤ a.val) (hab : a.val ≤ b.val)
    (hb_ub : b.val ≤ 1000000000) (hra : bulb_switch a = ok ra) (hrb : bulb_switch b = ok rb), ra.val ≤ rb.val) := by
  sorry

/-- If bulb_switch(n) returns r and bulb_switch(n-1) returns rprev, then r = rprev + 1 when n is a perfect square (that is, when n = k*k for some integer k), and r = rprev otherwise.
  Preconditions: 1 <= n <= 1000000000. -/
theorem spec_10 (n m r rprev : Std.I64) (hn : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hm : m.val = n.val - 1) (hr : bulb_switch n = ok r) (hrprev : bulb_switch m = ok rprev) :
    (isSquare n.val → r.val = rprev.val + 1) ∧
      (¬ isSquare n.val → r.val = rprev.val) := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (n m r rprev : Std.I64) (hn : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hm : m.val = n.val - 1) (hr : bulb_switch n = ok r) (hrprev : bulb_switch m = ok rprev), (isSquare n.val → r.val = rprev.val + 1) ∧
      (¬ isSquare n.val → r.val = rprev.val)) := by
  sorry

end AegisSpec.BulbSwitch
