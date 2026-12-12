import Aegis.BulbSwitch.Code.Funs

/-
Proof of `spec_3` (bulb-switcher).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BulbSwitch.Code.BulbSwitchProbe

open Aeneas Aeneas.Std Result ControlFlow

namespace Aegis.BulbSwitch

open Aeneas Aeneas.Std Result ControlFlow

noncomputable def Ffun (n : Std.I64) : (Std.I64 → Result Std.I64) → (Std.I64 → Result Std.I64) :=
  fun g y => (bulb_switch_loop.body n y) >>= (fun r => match r with
    | cont z => g z
    | done z => ok z)

theorem loop_fp (n r : Std.I64) :
    bulb_switch_loop n r = Ffun n (bulb_switch_loop n) r := by
  conv_lhs => unfold bulb_switch_loop loop
  unfold Ffun
  congr 1
  funext z
  cases z with
  | cont x => rfl
  | done x => rfl

-- one step: Ffun n g y in terms of body
theorem Ffun_step (n y : Std.I64) (g : Std.I64 → Result Std.I64) :
    Ffun n g y = (bulb_switch_loop.body n y) >>= (fun r => match r with
      | cont z => g z | done z => ok z) := rfl

-- probe types
open Aeneas.Std Result ControlFlow in
example (n r : Std.I64) : True := by
  have h1 : (r + 1#i64) = (r + 1#i64) := rfl
  trivial

open Aeneas.Std Result ControlFlow in
example (n r : Std.I64) :
    bulb_switch_loop.body n r
      = ((r + 1#i64) >>= fun i => ((i * i) >>= fun i1 =>
          if i1 ≤ n then ok (cont i) else ok (done r))) := by
  rfl

open Aeneas.Std Result ControlFlow in
example (n r : Std.I64) :
    bulb_switch_loop.body n r
      = ((r + 1#i64) >>= fun i => ((i * i) >>= fun i1 =>
          if i1 ≤ n then ok (cont i) else ok (done r))) := by
  rfl

open Aeneas.Std Result ControlFlow in
example (n r : Std.I64) :
    bulb_switch_loop.body n r
      = ((r + 1#i64) >>= fun i => ((i * i) >>= fun i1 =>
          if i1 ≤ n then ok (cont i) else ok (done r))) := by
  rfl

open Aeneas.Std in
example : (5#i64 + 1#i64 : Result (IScalar IScalarTy.I64))
    = ok (⟨6, by decide⟩ : IScalar IScalarTy.I64) := by rfl

open Aeneas.Std in
#check fun (r : Std.I64) => r.val
open Aeneas.Std in
-- check_bounds always true for in-range
example (x : ℤ) (h1 : -2^(64-1) ≤ x) (h2 : x < 2^(64-1)) :
    Aeneas.Std.IScalar.check_bounds IScalarTy.I64 x = true := by
  unfold Aeneas.Std.IScalar.check_bounds
  rw [show Aeneas.Std.IScalarTy.numBits IScalarTy.I64 = 64 from rfl]
  simp only [decide_eq_true_eq]
  exact ⟨h1, h2⟩

open Aeneas.Std in
example : Aeneas.Std.IScalarTy.numBits IScalarTy.I64 = 64 := by rfl

-- value of ofIntCore
open Aeneas.Std in
example (x : ℤ) (h : -2^(64-1) ≤ x ∧ x < 2^(64-1)) :
    (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) x h).val
      = x := by
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  simp only [BitVec.toInt_ofFin, show Aeneas.Std.IScalarTy.numBits IScalarTy.I64 = 64 from rfl]
  have hx0 : 0 ≤ x % 2^(64:ℕ) := Int.emod_nonneg x (by norm_num)
  have hx1 : x % 2^(64:ℕ) < 2^(64:ℕ) := Int.emod_lt_of_pos x (by norm_num)
  rw [Int.bmod_eq_emod]
  have hv : ((x % 2^(64:ℕ)).toNat : ℤ) = x % 2^(64:ℕ) := Int.toNat_of_nonneg hx0
  have hlt : (x % 2^(64:ℕ)).toNat < 2^(64:ℕ) := by
    have : ((x % 2^(64:ℕ)).toNat : ℤ) < 2^(64:ℕ) := by rw [hv]; exact hx1
    exact_mod_cast this
  have hlt' : ((x % 2^(64:ℕ)).toNat : ℤ) < ((2^(64:ℕ) : ℕ) : ℤ) := by exact_mod_cast hlt
  have hge : (0:ℤ) ≤ ((x % 2^(64:ℕ)).toNat : ℤ) := by positivity
  rw [Int.emod_eq_of_lt hge hlt', hv]
  split_ifs with hc <;> omega

-- check_bounds always true for in-range
open Aeneas.Std in
theorem cb_I64 (x : ℤ) (h1 : -2^(64-1) ≤ x) (h2 : x < 2^(64-1)) :
    Aeneas.Std.IScalar.check_bounds IScalarTy.I64 x = true := by
  unfold Aeneas.Std.IScalar.check_bounds
  rw [show Aeneas.Std.IScalarTy.numBits IScalarTy.I64 = 64 from rfl]
  simp only [decide_eq_true_eq]
  exact ⟨h1, h2⟩

-- value of ofIntCore
open Aeneas.Std in
theorem ofIntCore_val (x : ℤ) (h : -2^(64-1) ≤ x ∧ x < 2^(64-1)) :
    (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) x h).val = x := by
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  simp only [BitVec.toInt_ofFin, show Aeneas.Std.IScalarTy.numBits IScalarTy.I64 = 64 from rfl]
  have hx0 : 0 ≤ x % 2^(64:ℕ) := Int.emod_nonneg x (by norm_num)
  have hx1 : x % 2^(64:ℕ) < 2^(64:ℕ) := Int.emod_lt_of_pos x (by norm_num)
  rw [Int.bmod_eq_emod]
  have hv : ((x % 2^(64:ℕ)).toNat : ℤ) = x % 2^(64:ℕ) := Int.toNat_of_nonneg hx0
  have hlt : (x % 2^(64:ℕ)).toNat < 2^(64:ℕ) := by
    have : ((x % 2^(64:ℕ)).toNat : ℤ) < 2^(64:ℕ) := by rw [hv]; exact hx1
    exact_mod_cast this
  have hlt' : ((x % 2^(64:ℕ)).toNat : ℤ) < ((2^(64:ℕ) : ℕ) : ℤ) := by exact_mod_cast hlt
  have hge : (0:ℤ) ≤ ((x % 2^(64:ℕ)).toNat : ℤ) := by positivity
  rw [Int.emod_eq_of_lt hge hlt', hv]
  split_ifs with hc <;> omega

-- bounds for I64 values
open Aeneas.Std in
theorem i64_bounds (x : IScalar IScalarTy.I64) :
    -2^(64-1) ≤ x.val ∧ x.val < 2^(64-1) := by
  constructor
  · exact BitVec.le_toInt x.bv
  · exact BitVec.toInt_lt

-- add reduces to ok with known value
open Aeneas.Std in
theorem add_val (x y : IScalar IScalarTy.I64)
    (hr : -2^(64-1) ≤ x.val + y.val ∧ x.val + y.val < 2^(64-1)) :
    (x + y : Result (IScalar IScalarTy.I64)) = ok (Aeneas.Std.IScalar.ofIntCore
      (ty := IScalarTy.I64) (x.val + y.val) ⟨hr.1, hr.2⟩) := by
  show Aeneas.Std.IScalar.add x y = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hcb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (x.val + y.val) = true :=
    cb_I64 (x.val + y.val) hr.1 hr.2
  simp only [hcb]
  rw [_root_.dite_true]
  rfl

-- mul reduces to ok with known value
open Aeneas.Std in
theorem mul_val (x y : IScalar IScalarTy.I64)
    (hr : -2^(64-1) ≤ x.val * y.val ∧ x.val * y.val < 2^(64-1)) :
    (x * y : Result (IScalar IScalarTy.I64)) = ok (Aeneas.Std.IScalar.ofIntCore
      (ty := IScalarTy.I64) (x.val * y.val) ⟨hr.1, hr.2⟩) := by
  show Aeneas.Std.IScalar.mul x y = _
  unfold Aeneas.Std.IScalar.mul Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hcb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (x.val * y.val) = true :=
    cb_I64 (x.val * y.val) hr.1 hr.2
  simp only [hcb]
  rw [_root_.dite_true]
  rfl

-- scalar le reduces to val comparison
open Aeneas.Std in
theorem le_val (x y : IScalar IScalarTy.I64) :
    (x ≤ y : Bool) = decide (x.val ≤ y.val) := by
  rfl

-- value of literal 1
open Aeneas.Std in
example : ((1#i64 : IScalar IScalarTy.I64)).val = 1 := by rfl

-- bounds: r.val + 1 in range when 0 ≤ r.val and r.val + 1 < 2^63
open Aeneas.Std in
theorem add_one_bounds (r : Std.I64) (hr0 : 0 ≤ r.val) (hr1 : r.val + 1 < 2^(64-1)) :
    -2^(64-1) ≤ r.val + 1 ∧ r.val + 1 < 2^(64-1) := by
  constructor <;> omega

-- value of r+1 as scalar (in range since r ≥ 0 and r.val + 1 < 2^63)
noncomputable def sval (r : Std.I64) (hr0 : 0 ≤ r.val) (hr1 : r.val + 1 < 2^(64-1)) :
    IScalar IScalarTy.I64 :=
  Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (r.val + 1)
    (add_one_bounds r hr0 hr1)

theorem sval_val (r : Std.I64) (hr0 : 0 ≤ r.val) (hr1 : r.val + 1 < 2^(64-1)) :
    (sval r hr0 hr1).val = r.val + 1 := by
  unfold sval
  exact ofIntCore_val _ (add_one_bounds r hr0 hr1)

-- value of sval is r.val + 1, so its square is in range given hsq
open Aeneas.Std in
theorem sval_sq_bounds (r : Std.I64) (hr0 : 0 ≤ r.val) (hr1 : r.val + 1 < 2^(64-1))
    (hsq : -2^(64-1) ≤ (r.val + 1) * (r.val + 1) ∧ (r.val + 1) * (r.val + 1) < 2^(64-1)) :
    -2^(64-1) ≤ (sval r hr0 hr1).val * (sval r hr0 hr1).val ∧
      (sval r hr0 hr1).val * (sval r hr0 hr1).val < 2^(64-1) := by
  simp only [sval_val]; exact hsq

-- one body step, positive case
open Aeneas.Std Result ControlFlow in
theorem body_pos (n r : Std.I64) (hr0 : 0 ≤ r.val) (hr1 : r.val + 1 < 2^(64-1))
    (hsq : -2^(64-1) ≤ (r.val + 1) * (r.val + 1) ∧ (r.val + 1) * (r.val + 1) < 2^(64-1))
    (h : (r.val + 1) * (r.val + 1) ≤ n.val) :
    bulb_switch_loop.body n r = ok (cont (sval r hr0 hr1)) := by
  show ((r + 1#i64) >>= fun i => ((i * i) >>= fun i1 =>
      if i1 ≤ n then ok (cont i) else ok (done r))) = _
  have h1val : ((1#i64 : IScalar IScalarTy.I64)).val = 1 := rfl
  have hadd : (r + 1#i64 : Result (IScalar IScalarTy.I64)) = ok (sval r hr0 hr1) := by
    rw [add_val r (1#i64) (by
      have := i64_bounds r
      rw [h1val]; omega)]
    rfl
  rw [hadd, bind_tc_ok]
  rw [mul_val (sval r hr0 hr1) (sval r hr0 hr1) (sval_sq_bounds r hr0 hr1 hsq)]
  rw [bind_tc_ok]
  apply if_pos
  apply (IScalar.le_equiv _ _).mpr
  rw [ofIntCore_val _ ⟨(sval_sq_bounds r hr0 hr1 hsq).1, (sval_sq_bounds r hr0 hr1 hsq).2⟩]
  simpa only [sval_val] using h

-- one body step, negative case
open Aeneas.Std Result ControlFlow in
theorem body_neg (n r : Std.I64) (hr0 : 0 ≤ r.val) (hr1 : r.val + 1 < 2^(64-1))
    (hsq : -2^(64-1) ≤ (r.val + 1) * (r.val + 1) ∧ (r.val + 1) * (r.val + 1) < 2^(64-1))
    (h : ¬ ((r.val + 1) * (r.val + 1) ≤ n.val)) :
    bulb_switch_loop.body n r = ok (done r) := by
  show ((r + 1#i64) >>= fun i => ((i * i) >>= fun i1 =>
      if i1 ≤ n then ok (cont i) else ok (done r))) = _
  have h1val : ((1#i64 : IScalar IScalarTy.I64)).val = 1 := rfl
  have hadd : (r + 1#i64 : Result (IScalar IScalarTy.I64)) = ok (sval r hr0 hr1) := by
    rw [add_val r (1#i64) (by
      have := i64_bounds r
      rw [h1val]; omega)]
    rfl
  rw [hadd, bind_tc_ok]
  rw [mul_val (sval r hr0 hr1) (sval r hr0 hr1) (sval_sq_bounds r hr0 hr1 hsq)]
  rw [bind_tc_ok]
  apply if_neg
  rw [IScalar.le_equiv,
    ofIntCore_val _ ⟨(sval_sq_bounds r hr0 hr1 hsq).1, (sval_sq_bounds r hr0 hr1 hsq).2⟩]
  simpa only [sval_val] using h

-- characterization of the loop: starting from r (0 ≤ r.val, r.val^2 ≤ n),
-- it terminates returning s with 0 ≤ s.val, s.val^2 ≤ n, n < (s.val+1)^2.
-- small-value bound: if 0 ≤ x and x^2 ≤ 10^9 then x ≤ 31622
theorem small_bound (x : ℤ) (hx : 0 ≤ x) (h : x * x ≤ 1000000000) : x ≤ 31622 := by
  nlinarith [hx, h]

theorem loop_char (n : Std.I64) (hn_ub : n.val ≤ 1000000000) :
    ∀ (m : ℕ) (r : Std.I64), (n.val - r.val).toNat = m → 0 ≤ r.val → r.val * r.val ≤ n.val →
      ∃ s : Std.I64, bulb_switch_loop n r = ok s ∧
        0 ≤ s.val ∧ s.val * s.val ≤ n.val ∧ n.val < (s.val + 1) * (s.val + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro r hm hr0 hr2
    -- r.val ≤ 31622 since r^2 ≤ n ≤ 10^9
    have hr_le : r.val ≤ 31622 := small_bound r.val hr0 (le_trans hr2 hn_ub)
    have hr1 : r.val + 1 < 2^(64-1) := by
      have : (31622 : ℤ) < 2^(64-1) := by norm_num
      omega
    have hsq_ub : (r.val + 1) * (r.val + 1) ≤ 1000014129 := by nlinarith [hr_le, hr0]
    have hsq : -2^(64-1) ≤ (r.val + 1) * (r.val + 1) ∧ (r.val + 1) * (r.val + 1) < 2^(64-1) := by
      constructor
      · nlinarith [hr0]
      · have : (1000014129 : ℤ) < 2^(64-1) := by norm_num
        linarith [hsq_ub]
    by_cases hcase : (r.val + 1) * (r.val + 1) ≤ n.val
    · -- positive case: recurse at r+1
      have hbody := body_pos n r hr0 hr1 hsq hcase
      rw [loop_fp, Ffun_step, hbody]
      simp only [bind_tc_ok]
      have hval_add : (sval r hr0 hr1).val = r.val + 1 := sval_val r hr0 hr1
      have hdec : (n.val - (sval r hr0 hr1).val).toNat < m := by
        rw [hval_add, ← hm]
        have : r.val < n.val := by nlinarith [hr2, hcase]
        omega
      exact IH (n.val - (sval r hr0 hr1).val).toNat hdec (sval r hr0 hr1) rfl
        (by rw [hval_add]; omega) (by rw [hval_add]; exact hcase)
    · -- negative case: terminates at r
      have hbody := body_neg n r hr0 hr1 hsq hcase
      refine ⟨r, ?_, hr0, hr2, ?_⟩
      · rw [loop_fp, Ffun_step, hbody]; simp only [bind_tc_ok]
      · push_neg at hcase; exact hcase

section Probe

open Aeneas Aeneas.Std Result ControlFlow in
/-- Injectivity of `ok` for the coinductive `Result` type used by the Aeneas runtime.
Since `Result α = ITree (ITreeF RustEffect α)` is coinductive, standard `cases`/`injection`
on `ok a = ok b` does not apply; instead compare the two trees at approximation depth `1`,
where the single `PF.map (ITreeF ...) g (ITreeF.ret x)` reduces to `ITreeF.ret x` definitionally. -/
theorem ok_inj_aux {a b : Std.I64} (h : (ok a : Result Std.I64) = ok b) : a = b := by
  unfold Result Result.ok Data.Coinductive.ITree.ret Data.Coinductive.ITree.fold
    Data.Coinductive.CoInd.fold at h
  have h2 := congrArg (fun t : Data.Coinductive.CoInd (Data.Coinductive.ITreeF RustEffect Std.I64) => t.approx) h
  have h3 := congrFun h2 1
  -- h3 : PF.map ... (ITreeF.ret a) = PF.map ... (ITreeF.ret b), defeq to ITreeF.ret a = ITreeF.ret b
  change Data.Coinductive.ITreeF.ret a = Data.Coinductive.ITreeF.ret b at h3
  injection h3 with hab

end Probe

end Aegis.BulbSwitch

end -- Aegis.BulbSwitch.Code.BulbSwitchProbe

/-!
# Specifications of `Aegis.BulbSwitch.bulb_switch`

LeetCode problem `bulb-switcher`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.BulbSwitch

open Aegis.BulbSwitch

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
  by_cases hle : n ≤ 0#i64
  · -- result is 0
    have : bulb_switch n = ok (0#i64) := by
      show (if n ≤ 0#i64 then ok 0#i64 else bulb_switch_loop n 0#i64) = _
      rw [if_pos hle]
    rw [this] at hr
    have hr0 : r = (0#i64) := (Aegis.BulbSwitch.ok_inj_aux hr).symm
    subst hr0
    refine ⟨by simp, hn, by norm_num⟩
  · -- result from the loop at r = 0
    have hbs : bulb_switch n = bulb_switch_loop n 0#i64 := by
      show (if n ≤ 0#i64 then ok 0#i64 else bulb_switch_loop n 0#i64) = _
      rw [if_neg hle]
    rw [hbs] at hr
    have hm0 : (n.val - (0#i64).val).toNat = n.val.toNat := by simp
    have hr0_0 : (0 : ℤ) ≤ (0#i64).val := by norm_num
    have hr2_0 : (0#i64).val * (0#i64).val ≤ n.val := by simpa using hn
    obtain ⟨s, hloop, hs0, hs2, hsup⟩ :=
      Aegis.BulbSwitch.loop_char n hn_ub (n.val.toNat) 0#i64
        hm0 hr0_0 hr2_0
    rw [hloop] at hr
    have hrs : r = s := (Aegis.BulbSwitch.ok_inj_aux hr).symm
    subst hrs
    refine ⟨hs0, ?_, ?_⟩
    · -- r.val ≤ n.val
      rcases eq_or_lt_of_le hs0 with hz | hp
      · rw [← hz]; exact hn
      · have h1 : (1 : ℤ) ≤ r.val := hp
        nlinarith [hs2, h1]
    · -- r.val ≤ 31622
      exact Aegis.BulbSwitch.small_bound r.val hs0 (le_trans hs2 hn_ub)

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
  sorry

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
