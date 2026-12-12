import Aegis.BulbSwitch.Code.Funs

/-
Proof of `spec_9` (bulb-switcher).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.BulbSwitch.bulb_switch`

LeetCode problem `bulb-switcher`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error Lean.Order

namespace AegisSpec.BulbSwitch

open Aegis.BulbSwitch (bulb_switch)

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

/-- Bound check for integers fitting in I64. -/
private theorem inBounds_I64 (x : ℤ) :
    (-2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) ↔
      (-2^63 ≤ x ∧ x < 2^63) := by
  norm_num [IScalarTy.I64]

/-- Computing `x + y` in the I64 monad returns `ok (x + y)`. -/
private theorem add_ok (x y : Aeneas.Std.I64) (hb : -2^63 ≤ x.val + y.val ∧ x.val + y.val < 2^63) :
    (x + y : Aeneas.Std.Result Aeneas.Std.I64)
      = Aeneas.Std.Result.ok (Aeneas.Std.IScalar.ofIntCore (x.val + y.val) (by
          have := (inBounds_I64 (x.val + y.val)).mpr hb; simpa using this)) := by
  have hcb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (x.val + y.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    have h2 : (-2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val + y.val ∧ x.val + y.val < 2 ^ (IScalarTy.I64.numBits - 1)) := by
      have := (inBounds_I64 (x.val + y.val)).mpr hb; simpa using this
    exact decide_eq_true_eq.mpr h2
  show Aeneas.Std.Result.ofOption
      (if h : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (x.val + y.val) = true then
        some (Aeneas.Std.IScalar.ofIntCore (x.val + y.val) _) else none) integerOverflow
      = Aeneas.Std.Result.ok _
  rw [dif_pos hcb]
  rfl

/-- Computing `x * y` in the I64 monad returns `ok (x * y)`. -/
private theorem mul_ok (x y : Aeneas.Std.I64) (hb : -2^63 ≤ x.val * y.val ∧ x.val * y.val < 2^63) :
    (x * y : Aeneas.Std.Result Aeneas.Std.I64)
      = Aeneas.Std.Result.ok (Aeneas.Std.IScalar.ofIntCore (x.val * y.val) (by
          have := (inBounds_I64 (x.val * y.val)).mpr hb; simpa using this)) := by
  have hcb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (x.val * y.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    have h2 : (-2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val * y.val ∧ x.val * y.val < 2 ^ (IScalarTy.I64.numBits - 1)) := by
      have := (inBounds_I64 (x.val * y.val)).mpr hb; simpa using this
    exact decide_eq_true_eq.mpr h2
  show Aeneas.Std.Result.ofOption
      (if h : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (x.val * y.val) = true then
        some (Aeneas.Std.IScalar.ofIntCore (x.val * y.val) _) else none) integerOverflow
      = Aeneas.Std.Result.ok _
  rw [dif_pos hcb]
  rfl

/-- Unfolding one iteration of the loop. -/
private theorem loop_unfold (n r : Std.I64) :
    Aegis.BulbSwitch.bulb_switch_loop n r =
      (do let r ← Aegis.BulbSwitch.bulb_switch_loop.body n r
          match r with
            | cont x => Aegis.BulbSwitch.bulb_switch_loop n x
            | done x => ok x) := by
  show Aeneas.Std.loop (fun r1 => Aegis.BulbSwitch.bulb_switch_loop.body n r1) r = _
  conv_lhs => unfold Aeneas.Std.loop
  simp only [Aegis.BulbSwitch.bulb_switch_loop]
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- The IScalar `≤` on `ofIntCore m` reduces to the integer inequality. -/
private theorem cond_iff (m : ℤ) (hm : -2 ^ (IScalarTy.I64.numBits - 1) ≤ m ∧ m < 2 ^ (IScalarTy.I64.numBits - 1))
    (n : Std.I64) :
    (Aeneas.Std.IScalar.ofIntCore m hm ≤ n) ↔ (m ≤ n.val) := by
  show ((Aeneas.Std.IScalar.ofIntCore m hm : Std.I64).val ≤ n.val) ↔ (m ≤ n.val)
  rw [IScalar.ofInt_val_eq]

/-- Closed form of one loop body execution. -/
private theorem body_eq (n x : Std.I64)
    (hx1 : -2^63 ≤ x.val + 1 ∧ x.val + 1 < 2^63)
    (hmul : -2^63 ≤ (x.val + 1) * (x.val + 1) ∧ (x.val + 1) * (x.val + 1) < 2^63) :
    Aegis.BulbSwitch.bulb_switch_loop.body n x =
      ok (if (x.val + 1) * (x.val + 1) ≤ n.val then
            cont (Aeneas.Std.IScalar.ofIntCore (x.val + 1) (by
              have := (inBounds_I64 (x.val + 1)).mpr hx1; norm_num at this ⊢; exact this))
            else done x) := by
  unfold Aegis.BulbSwitch.bulb_switch_loop.body
  rw [add_ok x (1#i64) ⟨by simpa using hx1.1, by simpa using hx1.2⟩]
  rw [bind_ok]
  rw [mul_ok _ _ ⟨by simpa using hmul.1, by simpa using hmul.2⟩]
  rw [bind_ok]
  have hval1 : ((1#i64 : Std.I64).val) = 1 := rfl
  simp only [IScalar.ofInt_val_eq, hval1, cond_iff]
  split_ifs <;> rfl

/-- One step of the loop as an if-then-else. -/
private theorem loop_step (n x : Std.I64)
    (hx1 : -2^63 ≤ x.val + 1 ∧ x.val + 1 < 2^63)
    (hmul : -2^63 ≤ (x.val + 1) * (x.val + 1) ∧ (x.val + 1) * (x.val + 1) < 2^63) :
    Aegis.BulbSwitch.bulb_switch_loop n x =
      (if (x.val + 1) * (x.val + 1) ≤ n.val then
        Aegis.BulbSwitch.bulb_switch_loop n (Aeneas.Std.IScalar.ofIntCore (x.val + 1) (by
            have := (inBounds_I64 (x.val + 1)).mpr hx1; norm_num at this ⊢; exact this))
      else ok x) := by
  rw [loop_unfold]
  rw [body_eq n x hx1 hmul]
  simp only [bind_ok]
  split_ifs <;> rfl

/-- Characterization of the loop result, proved by well-founded recursion on `(n.val - r.val).toNat`. -/
private theorem loop_char_aux (n : Std.I64) (hnub : n.val < 2^63) (hn10 : n.val ≤ 1000000000) :
    ∀ (m : ℕ) (r v : Std.I64), (n.val - r.val).toNat ≤ m → 0 ≤ r.val → r.val * r.val ≤ n.val →
      Aegis.BulbSwitch.bulb_switch_loop n r = ok v →
      (r.val ≤ v.val ∧ 0 ≤ v.val ∧ v.val * v.val ≤ n.val ∧ n.val < (v.val + 1) * (v.val + 1)) := by
  intro m
  induction m with
  | zero =>
    intro r v hm hr0 hrn hloop
    have hge : n.val ≤ r.val := by
      have h0 : (n.val - r.val).toNat = 0 := Nat.le_zero.mp hm
      omega
    have hbound : -2^63 ≤ r.val + 1 ∧ r.val + 1 < 2^63 := by
      refine ⟨by nlinarith [hr0], by nlinarith [hr0, hnub, hge]⟩
    have hmul : -2^63 ≤ (r.val + 1) * (r.val + 1) ∧ (r.val + 1) * (r.val + 1) < 2^63 := by
      refine ⟨by nlinarith [hr0], by nlinarith [hr0, hnub, hge]⟩
    rw [loop_step n r hbound hmul] at hloop
    have hcond : ¬ ((r.val + 1) * (r.val + 1) ≤ n.val) := by nlinarith [hge, hr0]
    rw [if_neg hcond] at hloop
    have hv : v = r := (Result.ok_injective hloop).symm
    subst hv
    exact ⟨le_refl _, hr0, hrn, by nlinarith [hge, hr0]⟩
  | succ k ih =>
    intro r v hm hr0 hrn hloop
    have hbound : -2^63 ≤ r.val + 1 ∧ r.val + 1 < 2^63 := by
      refine ⟨by nlinarith [hr0], by nlinarith [hr0, hnub, hrn]⟩
    have hmul : -2^63 ≤ (r.val + 1) * (r.val + 1) ∧ (r.val + 1) * (r.val + 1) < 2^63 := by
      refine ⟨by nlinarith [hr0], by nlinarith [hr0, hnub, hrn]⟩
    rw [loop_step n r hbound hmul] at hloop
    by_cases hc : ((r.val + 1) * (r.val + 1) ≤ n.val)
    · rw [if_pos hc] at hloop
      set r' : Std.I64 := Aeneas.Std.IScalar.ofIntCore (r.val + 1) (by
        have := (inBounds_I64 (r.val + 1)).mpr ⟨by nlinarith [hr0], by nlinarith [hr0, hnub, hrn]⟩;
        norm_num at this ⊢; exact this) with hr'
      have hr'val : r'.val = r.val + 1 := by
        rw [hr', IScalar.ofInt_val_eq]
      have hm' : (n.val - r'.val).toNat ≤ k := by
        have h1 : (n.val - r.val).toNat = (n.val - r'.val).toNat + 1 := by
          have hle : r'.val ≤ n.val := by rw [hr'val]; nlinarith [hc, hr0]
          omega
        omega
      have hr0' : 0 ≤ r'.val := by rw [hr'val]; omega
      have hrn' : r'.val * r'.val ≤ n.val := by rw [hr'val]; exact hc
      have hrec := ih r' v hm' hr0' hrn' hloop
      obtain ⟨hlb, hv0, hvn, hvub⟩ := hrec
      refine ⟨by omega, hv0, hvn, hvub⟩
    · rw [if_neg hc] at hloop
      have hv : v = r := (Result.ok_injective hloop).symm
      subst hv
      exact ⟨le_refl _, hr0, hrn, by nlinarith [hc]⟩

/-- Characterization of `bulb_switch`: if it returns `r` for `n` with `0 ≤ n ≤ 10^9`,
    then `r` is exactly the integer square root of `n`. -/
private theorem bulb_char (n r : Std.I64) (hn0 : 0 ≤ n.val) (hn10 : n.val ≤ 1000000000)
    (hr : Aegis.BulbSwitch.bulb_switch n = ok r) :
    0 ≤ r.val ∧ r.val * r.val ≤ n.val ∧ n.val < (r.val + 1) * (r.val + 1) := by
  unfold Aegis.BulbSwitch.bulb_switch at hr
  by_cases hn : (n ≤ 0#i64)
  · have hnval : n.val ≤ 0 := by
      have := (Aeneas.Std.instLEIScalar (ty := IScalarTy.I64)); rw [Aeneas.Std.instLEIScalar] at hn
      simpa using hn
    have hn_eq : n.val = 0 := le_antisymm hnval hn0
    rw [if_pos hn] at hr
    have hr0 : r = (0#i64 : Std.I64) := (Result.ok_injective hr).symm
    subst hr0
    refine ⟨by simp, by simp [hn_eq], by simp [hn_eq]⟩
  · rw [if_neg hn] at hr
    have hz : (0#i64 : Std.I64).val = 0 := rfl
    have hm : (n.val - (0#i64 : Std.I64).val).toNat ≤ n.val.toNat := by rw [hz]; simp
    have h0 : (0 : ℤ) ≤ (0#i64 : Std.I64).val := by rw [hz]
    have hrn : (0#i64 : Std.I64).val * (0#i64 : Std.I64).val ≤ n.val := by rw [hz]; omega
    have hub : n.val < 2^63 := by nlinarith [hn10]
    have hloop := loop_char_aux n hub hn10 n.val.toNat (0#i64) r hm h0 hrn hr
    exact ⟨hloop.2.1, hloop.2.2.1, hloop.2.2.2⟩

/-- If bulb_switch(a) returns ra and bulb_switch(b) returns rb, then ra <= rb.
  Preconditions: 0 <= a <= b <= 1000000000. -/
theorem spec_9 (a b ra rb : Std.I64) (ha : 0 ≤ a.val) (hab : a.val ≤ b.val)
    (hb_ub : b.val ≤ 1000000000) (hra : bulb_switch a = ok ra) (hrb : bulb_switch b = ok rb) :
    ra.val ≤ rb.val := by
  have hb : 0 ≤ b.val := le_trans ha hab
  have ha10 : a.val ≤ 1000000000 := le_trans hab hb_ub
  obtain ⟨hra0, hraa, hraub⟩ := bulb_char a ra ha ha10 hra
  obtain ⟨hrb0, hrbp, hrbub⟩ := bulb_char b rb hb hb_ub hrb
  by_contra hlt
  push_neg at hlt
  have hge : rb.val + 1 ≤ ra.val := by omega
  nlinarith [hraa, hab, hrbub, hge, hrb0]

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
