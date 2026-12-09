import Aegis.TotalMoney.Code.Funs

/-
Proof of `spec_2` (calculate-money-in-leetcode-bank).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.TotalMoney.Helpers

/-!
# Value-level reasoning helpers for `Aegis.TotalMoney.total_money`
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.TotalMoney

theorem numBits_I64 : IScalarTy.I64.numBits = 64 := rfl

/-- An `I64` value is strictly below `2^63`. -/
theorem val_lt (x : Aeneas.Std.I64) : x.val < 2 ^ 63 := by
  have h : x.bv.toInt < 2 ^ (64 - 1) := BitVec.toInt_lt
  simpa using h

/-- An `I64` value is at least `-2^63`. -/
theorem val_ge (x : Aeneas.Std.I64) : -(2 ^ 63) ≤ x.val := by
  have h : -(2 ^ (64 - 1)) ≤ x.bv.toInt := BitVec.le_toInt x.bv
  simpa using h

/-- Adding two I64 values, when in range, returns `ok` of the integer sum. -/
theorem add64_eq (x y : Aeneas.Std.I64)
    (hb : -2 ^ (63) ≤ x.val + y.val ∧ x.val + y.val < 2 ^ 63) :
    x + y = ok (Aeneas.Std.IScalar.ofIntCore (x.val + y.val)
      (by
        show -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val + y.val ∧ x.val + y.val < 2 ^ (IScalarTy.I64.numBits - 1)
        simp only [numBits_I64]
        exact hb)) := by
  rw [show (x + y : Aeneas.Std.Result Aeneas.Std.I64)
      = Aeneas.Std.IScalar.add x y from rfl]
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hcb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (x.val+y.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    simp only [numBits_I64, decide_eq_true_eq]
    exact hb
  rw [dif_pos hcb]
  rfl

/-- Dividing an I64 by `7`, when the dividend is nonnegative, returns `ok` of
    the integer quotient. -/
theorem div7_eq (x : Aeneas.Std.I64) (hx0 : 0 ≤ x.val) :
    x / (7#i64) = ok (Aeneas.Std.IScalar.ofIntCore (x.val / 7)
      (by
        show -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val / 7 ∧ x.val / 7 < 2 ^ (IScalarTy.I64.numBits - 1)
        rw [numBits_I64]
        have := val_lt x
        have := val_ge x
        norm_num
        constructor
        · omega
        · omega)) := by
  rw [show (x / (7#i64) : Aeneas.Std.Result Aeneas.Std.I64)
      = Aeneas.Std.IScalar.div x (7#i64) from rfl]
  unfold Aeneas.Std.IScalar.div
  simp only [show ((7#i64 : Aeneas.Std.I64)).val = 7 from rfl]
  rw [if_pos (by simp)]
  rw [if_pos (by simp)]
  apply congrArg ok
  apply IScalar.val_eq_imp
  show (x.bv.sdiv ((7#i64 : Aeneas.Std.I64).bv)).toInt
      = (Aeneas.Std.IScalar.ofIntCore (x.val / 7) _).val
  rw [show (Aeneas.Std.IScalar.ofIntCore (x.val / 7) _).val = x.val / 7 from
    Aeneas.Std.IScalar.ofInt_val_eq _]
  rw [BitVec.toInt_sdiv]
  simp only [show ((7#i64 : Aeneas.Std.I64).bv).toInt = 7 from rfl,
    show x.bv.toInt = x.val from rfl]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have := val_lt x
  have := val_ge x
  apply Int.bmod_eq_of_le
  · omega
  · omega

/-- Taking an I64 modulo `7`, when the dividend is nonnegative, returns `ok` of
    the integer remainder. -/
theorem rem7_eq (x : Aeneas.Std.I64) (hx0 : 0 ≤ x.val) :
    x % (7#i64) = ok (Aeneas.Std.IScalar.ofIntCore (x.val % 7)
      (by
        show -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val % 7 ∧ x.val % 7 < 2 ^ (IScalarTy.I64.numBits - 1)
        rw [numBits_I64]
        have := val_lt x
        have := val_ge x
        norm_num
        constructor
        · omega
        · omega)) := by
  rw [show (x % (7#i64) : Aeneas.Std.Result Aeneas.Std.I64)
      = Aeneas.Std.IScalar.rem x (7#i64) from rfl]
  unfold Aeneas.Std.IScalar.rem
  simp only [show ((7#i64 : Aeneas.Std.I64)).val = 7 from rfl]
  rw [if_pos (by simp)]
  apply congrArg ok
  apply IScalar.val_eq_imp
  show (x.bv.srem ((7#i64 : Aeneas.Std.I64).bv)).toInt
      = (Aeneas.Std.IScalar.ofIntCore (x.val % 7) _).val
  rw [show (Aeneas.Std.IScalar.ofIntCore (x.val % 7) _).val = x.val % 7 from
    Aeneas.Std.IScalar.ofInt_val_eq _]
  rw [BitVec.toInt_srem]
  simp only [show ((7#i64 : Aeneas.Std.I64).bv).toInt = 7 from rfl,
    show x.bv.toInt = x.val from rfl]
  rw [Int.tmod_eq_emod_of_nonneg hx0]

/-- The loop unfolds one step. -/
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x = (do
      let r ← body x
      match r with
        | cont x => Aeneas.Std.loop body x
        | done x => ok x) := by
  rw [Aeneas.Std.loop]
  rfl

/-- Recursion equation for `total_money_loop`. -/
theorem total_money_loop_rec (n t d : Std.I64) :
    Aegis.TotalMoney.total_money_loop n t d = (do
      let r ← Aegis.TotalMoney.total_money_loop.body n t d
      match r with
        | cont p => Aegis.TotalMoney.total_money_loop n p.1 p.2
        | done x => ok x) := by
  conv_lhs => unfold Aegis.TotalMoney.total_money_loop
  rw [loop_unfold]
  congr 1
  funext r
  cases r <;> rfl

/-! ### Recurrence and closed-form helpers for the loop sum -/

def daySum (d : ℤ) : ℤ := d/7 + d%7 + 1

def loopSumAux (fuel : ℕ) (n d : ℤ) : ℤ :=
  match fuel with
  | 0 => 0
  | fuel+1 => if d < n then daySum d + loopSumAux fuel n (d+1) else 0

def loopSum (n d : ℤ) : ℤ := loopSumAux (n - d).toNat n d

def cf (n : ℤ) : ℤ :=
  let q := n/7
  let rem := n%7
  7*q*(q+1)/2 + 21*q + rem*(q+1) + rem*(rem-1)/2

theorem cf_rec (d : ℤ) : cf (d+1) = cf d + daySum d := by
  simp only [cf, daySum]
  have hr : 0 ≤ d % 7 ∧ d % 7 < 7 := ⟨by omega, by omega⟩
  set q := d / 7 with hqdef
  set r := d % 7 with hrdef
  obtain ⟨a, ha⟩ : ∃ a, q * (q + 1) = 2 * a := by
    obtain ⟨a, ha⟩ := Int.even_mul_succ_self q
    exact ⟨a, by linarith [ha]⟩
  obtain ⟨b, hb⟩ : ∃ b, r * (r - 1) = 2 * b := by
    obtain ⟨b, hb⟩ := Int.even_mul_pred_self r
    exact ⟨b, by linarith [hb]⟩
  have hq1 : 7 * q * (q + 1) = 2 * (7 * a) := by nlinarith [ha]
  have hr1 : r * (r - 1) = 2 * b := hb
  rcases (by omega : r = 6 ∨ r < 6) with hr6 | hrlt
  · have e1 : (d+1)/7 = q + 1 := by omega
    have e2 : (d+1)%7 = 0 := by omega
    rw [e1, e2]
    have hq2 : 7 * (q + 1) * (q + 1 + 1) = 2 * (7 * (a + (q + 1))) := by nlinarith [ha]
    have h3 : (0 : ℤ) * (0 - 1) = 2 * 0 := by ring
    have d1 : 7 * q * (q + 1) / 2 = 7 * a := by
      rw [hq1]; omega
    have d2 : 7 * (q + 1) * (q + 1 + 1) / 2 = 7 * (a + (q + 1)) := by
      rw [hq2]; omega
    have d4 : (0 : ℤ) * (0 - 1) / 2 = 0 := by rw [h3]; omega
    have hr30 : r * (r - 1) = 30 := by rw [hr6]; ring
    have d5 : r * (r - 1) / 2 = 15 := by omega
    have d6 : (0 : ℤ) * (q + 1 + 1) = 0 := by ring
    have hrq : r * (q + 1) = 6 * (q + 1) := by rw [hr6]
    rw [d1, d2, d4, d5, d6, hrq]
    omega
  · have e1 : (d+1)/7 = q := by omega
    have e2 : (d+1)%7 = r + 1 := by omega
    rw [e1, e2]
    have hr2 : (r + 1) * (r + 1 - 1) = 2 * (b + r) := by nlinarith [hb]
    have d3 : (r + 1) * (r + 1 - 1) / 2 = b + r := by rw [hr2]; omega
    have d5 : r * (r - 1) / 2 = b := by rw [hr1]; omega
    have hexp : (r + 1) * (q + 1) = r * (q + 1) + (q + 1) := by ring
    rw [d3, d5, hexp]
    omega

theorem cf_zero : cf 0 = 0 := by
  simp only [cf]; norm_num

theorem loopSumAux_eq (F : ℕ) (n d : ℤ) (hd : d ≤ n) (hF : (n - d).toNat ≤ F) :
    loopSumAux F n d = cf n - cf d := by
  induction F generalizing n d with
  | zero =>
    have hnd : (n - d).toNat = 0 := Nat.le_zero.mp hF
    have hne : n = d := by
      have h0 : n - d = 0 := by omega
      omega
    subst hne
    simp only [loopSumAux]
    norm_num
  | succ F ih =>
    rcases (by omega : d < n ∨ d = n) with hlt | heq
    · have hrec : loopSumAux (F + 1) n d = daySum d + loopSumAux F n (d + 1) := by
        simp only [loopSumAux, if_pos hlt]
      have hd1 : d + 1 ≤ n := by omega
      have hF1 : (n - (d + 1)).toNat ≤ F := by
        have heq2 : n - d = (n - (d + 1)) + 1 := by omega
        omega
      rw [hrec, ih (n := n) (d := d + 1) hd1 hF1]
      have := cf_rec d
      omega
    · subst heq
      simp only [loopSumAux]
      norm_num

theorem daySum_nonneg (d : ℤ) (hd : 0 ≤ d) : 0 ≤ daySum d := by
  unfold daySum
  have h1 : 0 ≤ d / 7 := Int.ediv_nonneg hd (by norm_num)
  have h2 : 0 ≤ d % 7 := Int.emod_nonneg d (by norm_num)
  omega

theorem cf_step (k : ℤ) (hk : 0 ≤ k) : cf k ≤ cf (k + 1) := by
  have h2 := cf_rec k
  have h3 := daySum_nonneg k hk
  omega

theorem cf_mono : ∀ (e d : ℤ), 0 ≤ d → d ≤ e → cf d ≤ cf e := by
  intro e d hd0 hde
  obtain ⟨m, hm⟩ : ∃ m : ℕ, e = d + m := ⟨(e - d).toNat, by omega⟩
  subst hm
  induction m with
  | zero => simp
  | succ k ih =>
    have hcast : d + ((k + 1 : ℕ) : ℤ) = d + (k : ℤ) + 1 := by push_cast; ring
    rw [hcast]
    have h1 : cf d ≤ cf (d + (k : ℤ)) := ih (by push_cast; omega)
    have h2 : cf (d + (k : ℤ)) ≤ cf (d + (k : ℤ) + 1) := cf_step _ (by omega)
    exact le_trans h1 h2

theorem cf_nonneg (m : ℤ) (hm : 0 ≤ m) : 0 ≤ cf m := by
  have : cf 0 ≤ cf m := cf_mono m 0 (by norm_num) hm
  rw [cf_zero] at this
  exact this

theorem cf_lt (m : ℤ) (hm0 : 0 ≤ m) (hm : m ≤ 1000) : cf m < 2 ^ 63 := by
  unfold cf
  simp only []
  have hq0 : 0 ≤ m / 7 := Int.ediv_nonneg hm0 (by norm_num)
  have hqle : m / 7 ≤ 142 := by omega
  have hr0 : 0 ≤ m % 7 := Int.emod_nonneg m (by norm_num)
  have hr6 : m % 7 < 7 := Int.emod_lt_of_pos m (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a, (m / 7) * ((m / 7) + 1) = 2 * a := by
    obtain ⟨a, ha⟩ := Int.even_mul_succ_self (m / 7)
    exact ⟨a, by linarith [ha]⟩
  obtain ⟨b, hb⟩ : ∃ b, (m % 7) * ((m % 7) - 1) = 2 * b := by
    obtain ⟨b, hb⟩ := Int.even_mul_pred_self (m % 7)
    exact ⟨b, by linarith [hb]⟩
  have hq1 : 7 * (m / 7) * ((m / 7) + 1) = 2 * (7 * a) := by nlinarith [ha]
  have hnum1 : 7 * (m / 7) * ((m / 7) + 1) / 2 = 7 * a := by rw [hq1]; omega
  have hnum2 : (m % 7) * ((m % 7) - 1) / 2 = b := by rw [hb]; omega
  rw [hnum1, hnum2]
  have ha_bound : a ≤ 10200 := by nlinarith [ha, hqle, hq0]
  have hb_bound : b ≤ 21 := by nlinarith [hb, hr6, hr0]
  have hr_mul : (m % 7) * ((m / 7) + 1) ≤ 7 * 143 := by nlinarith [hr6, hqle]
  omega

theorem loopSumAux_bounds (F : ℕ) (n d : ℤ) (hd0 : 0 ≤ d) (hdn : d ≤ n)
    (hF : (n - d).toNat ≤ F) :
    0 ≤ loopSumAux F n d ∧ loopSumAux F n d ≤ cf n := by
  rw [loopSumAux_eq F n d hdn hF]
  have h1 : cf d ≤ cf n := cf_mono n d hd0 hdn
  have h2 : 0 ≤ cf d := cf_nonneg d hd0
  constructor
  · omega
  · omega

theorem loopSumAux_nonneg (F : ℕ) (n d : ℤ) (hd0 : 0 ≤ d) (hdn : d ≤ n)
    (hF : (n - d).toNat ≤ F) : 0 ≤ loopSumAux F n d :=
  (loopSumAux_bounds F n d hd0 hdn hF).1

theorem total_money_loop_value (n t d : Std.I64) (hn0 : 0 ≤ n.val)
    (hd0 : 0 ≤ d.val) (hd : d.val ≤ n.val) (hn1000 : n.val ≤ 1000) (F : ℕ)
    (hF : (n.val - d.val).toNat ≤ F)
    (htlow : -(2 ^ 63) ≤ t.val + loopSumAux F n.val d.val)
    (hthigh : t.val + loopSumAux F n.val d.val < 2 ^ 63) :
    total_money_loop n t d =
      ok (Aeneas.Std.IScalar.ofIntCore (t.val + loopSumAux F n.val d.val)
        (by
          show -2 ^ (IScalarTy.I64.numBits - 1) ≤ t.val + loopSumAux F n.val d.val ∧
            t.val + loopSumAux F n.val d.val < 2 ^ (IScalarTy.I64.numBits - 1)
          simp only [numBits_I64]
          exact ⟨htlow, hthigh⟩)) := by
  induction F generalizing n t d with
  | zero =>
    have hnd : (n.val - d.val).toNat = 0 := Nat.le_zero.mp hF
    have hne : n.val = d.val := by omega
    have hbody : total_money_loop.body n t d = ok (done t) := by
      unfold total_money_loop.body
      rw [if_neg (by
        intro hlt
        rw [IScalar.lt_equiv] at hlt
        omega)]
    rw [total_money_loop_rec, hbody]
    simp only [bind_ok]
    apply congrArg ok
    apply IScalar.val_eq_imp
    rw [Aeneas.Std.IScalar.ofInt_val_eq]
    have hzero : loopSumAux 0 n.val d.val = 0 := by simp only [loopSumAux]
    rw [hzero]; omega
  | succ F ih =>
    rcases (by omega : d.val < n.val ∨ d.val = n.val) with hlt | heq
    · have hdb : -(2 ^ 63) ≤ d.val ∧ d.val < 2 ^ 63 := ⟨val_ge d, val_lt d⟩
      have hd1000 : d.val ≤ 1000 := by omega
      have htb : -(2 ^ 63) ≤ t.val ∧ t.val < 2 ^ 63 := ⟨val_ge t, val_lt t⟩
      have hpos : 0 ≤ loopSumAux F n.val (d.val + 1) :=
        loopSumAux_nonneg F n.val (d.val + 1) (by omega) (by omega) (by
          have h1 : n.val - d.val = (n.val - (d.val + 1)) + 1 := by omega
          omega)
      have hrec : loopSumAux (F + 1) n.val d.val
          = daySum d.val + loopSumAux F n.val (d.val + 1) := by
        simp only [loopSumAux, if_pos hlt]
      have hday_le : daySum d.val ≤ loopSumAux (F + 1) n.val d.val := by
        rw [hrec]; omega
      set w : Std.I64 := Aeneas.Std.IScalar.ofIntCore (d.val / 7)
        (by simp only [numBits_I64]; constructor <;> omega) with hwdef
      set wd : Std.I64 := Aeneas.Std.IScalar.ofIntCore (d.val % 7)
        (by simp only [numBits_I64]; constructor <;> omega) with hwddef
      have hdayval : daySum d.val = d.val / 7 + d.val % 7 + 1 := rfl
      set TT : Std.I64 := Aeneas.Std.IScalar.ofIntCore (t.val + d.val / 7 + d.val % 7 + 1)
        (by
          simp only [numBits_I64]
          constructor
          · omega
          · have hval : daySum d.val = d.val / 7 + d.val % 7 + 1 := rfl
            omega)
      set DD : Std.I64 := Aeneas.Std.IScalar.ofIntCore (d.val + 1)
        (by simp only [numBits_I64]; constructor <;> omega) with hDDdef
      have hwv : w.val = d.val / 7 := Aeneas.Std.IScalar.ofInt_val_eq _
      have hwdv : wd.val = d.val % 7 := Aeneas.Std.IScalar.ofInt_val_eq _
      have hTTv : TT.val = t.val + d.val / 7 + d.val % 7 + 1 := Aeneas.Std.IScalar.ofInt_val_eq _
      have hDDv : DD.val = d.val + 1 := Aeneas.Std.IScalar.ofInt_val_eq _
      have hwt := val_lt w; have hwg := val_ge w
      have hwdt := val_lt wd; have hwdg := val_ge wd
      have htt := val_lt t; have htg := val_ge t
      have hdd := val_lt DD; have hdg := val_ge DD
      have hwv' : w.val = d.val / 7 := hwv
      have hwdv' : wd.val = d.val % 7 := hwdv
      have hTTv' : TT.val = t.val + d.val / 7 + d.val % 7 + 1 := hTTv
      have hDDv' : DD.val = d.val + 1 := hDDv
      have hb_tw : -2 ^ 63 ≤ t.val + w.val ∧ t.val + w.val < 2 ^ 63 := by
        rw [hwv']; omega
      have hb_twwd : -2 ^ 63 ≤ t.val + w.val + wd.val ∧ t.val + w.val + wd.val < 2 ^ 63 := by
        rw [hwv', hwdv']; omega
      have hb_twwd1 : -2 ^ 63 ≤ t.val + w.val + wd.val + ((1#i64 : Std.I64)).val ∧
          t.val + w.val + wd.val + ((1#i64 : Std.I64)).val < 2 ^ 63 := by
        simp only [show ((1#i64 : Std.I64)).val = 1 from rfl]; omega
      have hb_d1 : -2 ^ 63 ≤ d.val + ((1#i64 : Std.I64)).val ∧
          d.val + ((1#i64 : Std.I64)).val < 2 ^ 63 := by
        simp only [show ((1#i64 : Std.I64)).val = 1 from rfl]; omega
      have hbody : total_money_loop.body n t d = ok (cont (TT, DD)) := by
        unfold total_money_loop.body
        rw [if_pos (by rw [IScalar.lt_equiv]; exact hlt)]
        rw [show (d / (7#i64) : Aeneas.Std.Result Aeneas.Std.I64) = ok w from div7_eq d (by omega)]
        rw [show (d % (7#i64) : Aeneas.Std.Result Aeneas.Std.I64) = ok wd from rem7_eq d (by omega)]
        simp only [bind_ok]
        rw [add64_eq t w hb_tw]
        simp only [bind_ok]
        set WW : Std.I64 := Aeneas.Std.IScalar.ofIntCore (t.val + w.val)
            (by
              show -2 ^ (IScalarTy.I64.numBits - 1) ≤ t.val + w.val ∧ t.val + w.val < 2 ^ (IScalarTy.I64.numBits - 1)
              simp only [numBits_I64]; exact hb_tw) with hWWdef
        have hWWv : WW.val = t.val + w.val := Aeneas.Std.IScalar.ofInt_val_eq _
        rw [add64_eq WW wd
          (by
            show -2 ^ (IScalarTy.I64.numBits - 1) ≤ WW.val + wd.val ∧
              WW.val + wd.val < 2 ^ (IScalarTy.I64.numBits - 1)
            simp only [numBits_I64, hWWv]; exact hb_twwd)]
        simp only [bind_ok]
        set WWW : Std.I64 := Aeneas.Std.IScalar.ofIntCore (WW.val + wd.val)
            (by
              show -2 ^ (IScalarTy.I64.numBits - 1) ≤ WW.val + wd.val ∧
                WW.val + wd.val < 2 ^ (IScalarTy.I64.numBits - 1)
              simp only [numBits_I64, hWWv]; exact hb_twwd) with hWWWdef
        have hWWWv : WWW.val = t.val + w.val + wd.val := by
          simp only [hWWWdef, Aeneas.Std.IScalar.ofInt_val_eq, hWWv]
        rw [add64_eq WWW (1#i64)
          (by
            show -2 ^ (IScalarTy.I64.numBits - 1) ≤ WWW.val + ((1#i64 : Std.I64)).val ∧
              WWW.val + ((1#i64 : Std.I64)).val < 2 ^ (IScalarTy.I64.numBits - 1)
            simp only [numBits_I64, hWWWv,
              show ((1#i64 : Std.I64)).val = 1 from rfl]; exact hb_twwd1)]
        simp only [bind_ok]
        rw [add64_eq d (1#i64) hb_d1]
        simp only [bind_ok]
        apply congrArg ok
        apply congrArg cont
        apply Prod.ext
        · apply IScalar.val_eq_imp
          simp only [Aeneas.Std.IScalar.ofInt_val_eq,
            show ((1#i64 : Std.I64)).val = 1 from rfl]
          omega
        · apply IScalar.val_eq_imp
          simp only [Aeneas.Std.IScalar.ofInt_val_eq,
            show ((1#i64 : Std.I64)).val = 1 from rfl]
          omega
      have hrec : loopSumAux (F + 1) n.val d.val
          = daySum d.val + loopSumAux F n.val (d.val + 1) := by
        simp only [loopSumAux, if_pos hlt]
      have hsum : TT.val + loopSumAux F n.val DD.val
          = t.val + loopSumAux (F + 1) n.val d.val := by
        rw [hrec, hDDv, hTTv]
        unfold daySum
        ring
      have hih := ih n TT DD hn0 (by rw [hDDv]; omega) (by rw [hDDv]; omega) hn1000
        (by
          rw [hDDv]
          have h1 : n.val - d.val = (n.val - (d.val + 1)) + 1 := by omega
          omega)
        (by rw [hsum]; exact htlow) (by rw [hsum]; exact hthigh)
      rw [total_money_loop_rec, hbody]
      simp only [bind_ok]
      rw [hih]
      apply congrArg ok
      apply IScalar.val_eq_imp
      simp only [Aeneas.Std.IScalar.ofInt_val_eq]
      exact hsum
    · have hbody : total_money_loop.body n t d = ok (done t) := by
        unfold total_money_loop.body
        rw [if_neg (by
          intro hlt
          rw [IScalar.lt_equiv] at hlt
          omega)]
      rw [total_money_loop_rec, hbody]
      simp only [bind_ok]
      have heqn : n.val = d.val := heq.symm
      have hzero : loopSumAux (F + 1) n.val d.val = 0 := by
        have heq2 := loopSumAux_eq (F + 1) n.val d.val (by omega) (by omega)
        rw [heq2, heqn]; omega
      apply congrArg ok
      apply IScalar.val_eq_imp
      rw [Aeneas.Std.IScalar.ofInt_val_eq]
      rw [hzero]; omega

end Aegis.TotalMoney

end -- Aegis.TotalMoney.Helpers

/-!
# Specifications of `Aegis.TotalMoney.total_money`

LeetCode problem `calculate-money-in-leetcode-bank`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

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
  have hn0 : (0 : ℤ) ≤ n.val := by omega
  -- the closed-form value computed by the loop
  have hcf : Aegis.TotalMoney.cf n.val
      = (let q := n.val / 7
         let rem := n.val % 7
         7 * q * (q + 1) / 2 + 21 * q + rem * (q + 1) + rem * (rem - 1) / 2) := rfl
  -- apply the loop-value lemma with fuel large enough
  have hval := Aegis.TotalMoney.total_money_loop_value n 0#i64 0#i64 hn0
    (by simp) (by simp [hn0]) hn2 (n.val).toNat (by simp)
    (by
      have h0 : Aegis.TotalMoney.loopSumAux (n.val).toNat (n.val) (0 : ℤ) = Aegis.TotalMoney.cf n.val := by
        rw [Aegis.TotalMoney.loopSumAux_eq (n.val).toNat n.val 0 (by omega) (by simp),
          Aegis.TotalMoney.cf_zero]
        ring
      simp only [show (0#i64 : Aeneas.Std.I64).val = 0 from rfl, h0]
      have hnn := Aegis.TotalMoney.cf_nonneg n.val hn0
      omega)
    (by
      have h0 : Aegis.TotalMoney.loopSumAux (n.val).toNat (n.val) (0 : ℤ) = Aegis.TotalMoney.cf n.val := by
        rw [Aegis.TotalMoney.loopSumAux_eq (n.val).toNat n.val 0 (by omega) (by simp),
          Aegis.TotalMoney.cf_zero]
        ring
      simp only [show (0#i64 : Aeneas.Std.I64).val = 0 from rfl, h0]
      have := Aegis.TotalMoney.cf_lt n.val hn0 hn2
      omega)
  refine ⟨_, hval, ?_⟩
  -- compute the value of the result
  have h0 : Aegis.TotalMoney.loopSumAux (n.val).toNat (n.val) (0 : ℤ) = Aegis.TotalMoney.cf n.val := by
    rw [Aegis.TotalMoney.loopSumAux_eq (n.val).toNat n.val 0 (by omega) (by simp),
      Aegis.TotalMoney.cf_zero]
    ring
  simp only [Aeneas.Std.IScalar.ofInt_val_eq, show (0#i64 : Aeneas.Std.I64).val = 0 from rfl, h0]
  rw [← hcf]; ring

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
  sorry

theorem spec_9_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r) := by
  sorry

end AegisSpec.TotalMoney
