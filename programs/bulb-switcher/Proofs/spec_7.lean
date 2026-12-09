import Aegis.BulbSwitch.Code.Funs

/-
Proof of `spec_7` (bulb-switcher).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BulbSwitch.Code.Semantics

/-!
# Operational semantics of `bulb_switch_loop`

This module provides the unfolding equation for the Aeneas `loop` used in
`bulb_switch`, together with a termination-correctness lemma characterising
the result of the loop as the (integer) floor square root of `n`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace Aegis.BulbSwitch

theorem result_ok_inj {α : Type u} (a b : α)
    (h : (Aeneas.Std.Result.ok a : Aeneas.Std.Result α) = Aeneas.Std.Result.ok b) : a = b :=
  (Aeneas.Std.Result.ok.injEq).mp h

theorem cMax_I64_eq : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 9223372036854775807 := by
  decide

theorem add_one_eq (r : Std.I64) :
    (r + 1#i64 : Result (IScalar IScalarTy.I64)) =
      Aeneas.Std.IScalar.tryMk IScalarTy.I64 (r.val + 1) := by
  rfl

theorem mul_eq (i : IScalar IScalarTy.I64) :
    (i * i : Result (IScalar IScalarTy.I64)) =
      Aeneas.Std.IScalar.tryMk IScalarTy.I64 (i.val * i.val) := by
  rfl

theorem tryMk_ok_of_bounds (v : ℤ) (hv : 0 ≤ v)
    (h : v ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64) :
    ∃ s : IScalar IScalarTy.I64, Aeneas.Std.IScalar.tryMk IScalarTy.I64 v =
      Aeneas.Std.Result.ok s ∧ s.val = v := by
  have hcb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 v = true := by
    simp only [Aeneas.Std.IScalar.check_bounds, Aeneas.Std.IScalarTy.numBits]
    have h1 : (-2 : ℤ) ^ (64 - 1) ≤ v := by norm_num; omega
    have h2 : v < (2 : ℤ) ^ (64 - 1) := by
      have : v ≤ 9223372036854775807 := h
      norm_num; omega
    simp only [decide_eq_true_eq]
    exact ⟨h1, h2⟩
  have hvle : v ≤ 9223372036854775807 := by rw [cMax_I64_eq] at h; exact h
  refine ⟨Aeneas.Std.IScalar.ofIntCore v ?_, ?_, ?_⟩
  · constructor
    · have hb : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
        show (2 : ℤ) ^ (64 - 1) = 9223372036854775808
        norm_num
      show -(2 : ℤ) ^ (IScalarTy.I64.numBits - 1) ≤ v
      rw [hb]; omega
    · have hb : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
        show (2 : ℤ) ^ (64 - 1) = 9223372036854775808
        norm_num
      rw [hb]; omega
  · show Aeneas.Std.Result.ofOption _ _ = _
    show Aeneas.Std.Result.ofOption (Aeneas.Std.IScalar.tryMkOpt IScalarTy.I64 v) _ = _
    rw [show Aeneas.Std.IScalar.tryMkOpt IScalarTy.I64 v =
          some (Aeneas.Std.IScalar.ofIntCore v _) from by
        rw [Aeneas.Std.IScalar.tryMkOpt]; rw [dif_pos hcb]]
    rfl
  · show (Aeneas.Std.IScalar.ofIntCore v _).val = v
    simp only [Aeneas.Std.IScalar.val, Aeneas.Std.IScalar.ofIntCore]
    show (if 2 * ((v % 2 ^ (IScalarTy.I64.numBits)).toNat) < 2 ^ (IScalarTy.I64.numBits)
            then ((v % 2 ^ (IScalarTy.I64.numBits)).toNat : ℤ)
            else ((v % 2 ^ (IScalarTy.I64.numBits)).toNat : ℤ) - 2 ^ (IScalarTy.I64.numBits)) = v
    have hbits : (IScalarTy.I64.numBits : ℕ) = 64 := rfl
    rw [hbits]
    have hvle : v ≤ 9223372036854775807 := by rw [cMax_I64_eq] at h; exact h
    have hmod : v % (2 : ℤ) ^ 64 = v := by
      apply Int.emod_eq_of_lt hv
      have : (2 : ℤ) ^ 64 = 18446744073709551616 := by norm_num
      omega
    rw [hmod]
    have htn : (v.toNat : ℤ) = v := Int.toNat_of_nonneg hv
    have h2lt : 2 * v.toNat < 2 ^ 64 := by
      have hz : (2 * v.toNat : ℤ) < 2 ^ 64 := by
        rw [htn]
        have : (2 : ℤ) ^ 64 = 18446744073709551616 := by norm_num
        omega
      exact_mod_cast hz
    rw [if_pos h2lt]
    exact Int.toNat_of_nonneg hv

/-- One unfolding step of the loop. -/
theorem loop_unfold (n r : Std.I64) :
    bulb_switch_loop n r =
      (bulb_switch_loop.body n r) >>= fun r => match r with
        | cont i => bulb_switch_loop n i
        | done r => ok r := by
  rw [bulb_switch_loop.eq_def, Aeneas.Std.loop.eq_def]
  simp only [bulb_switch_loop]
  congr 1
  funext r
  cases r with
  | cont i => rfl
  | done i => rfl

/-- Evaluating one step of the body. -/
theorem body_step (n r : Std.I64) :
    bulb_switch_loop.body n r =
      (do let i ← r + 1#i64
          let i1 ← i * i
          if i1 ≤ n then ok (cont i) else ok (done r) : Result (ControlFlow Std.I64 Std.I64)) :=
  bulb_switch_loop.body.eq_def n r

/-- One body step, assuming the relevant values fit in `I64`. If `(r+1)² ≤ n`
the body returns `cont i` with `i.val = r.val + 1`; otherwise it returns
`done r`. -/
theorem body_step_result (n r : Std.I64)
    (hr0 : 0 ≤ r.val)
    (hrmax : r.val + 1 ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64)
    (hsqmax : (r.val + 1) * (r.val + 1) ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64) :
    (bulb_switch_loop.body n r = ok (done r) ∧
        ¬ ((r.val + 1) * (r.val + 1) ≤ n.val)) ∨
    (∃ i : Std.I64, i.val = r.val + 1 ∧
        (r.val + 1) * (r.val + 1) ≤ n.val ∧
        bulb_switch_loop.body n r = ok (cont i)) := by
  have hbody : bulb_switch_loop.body n r =
      (Std.bind (r + 1#i64) fun i =>
        Std.bind (i * i) fun i1 =>
          if i1 ≤ n then ok (cont i) else ok (done r)) := by
    rw [body_step]
  rw [hbody, add_one_eq]
  obtain ⟨s1, hs1eq, hs1val⟩ := tryMk_ok_of_bounds (r.val + 1) (by omega) hrmax
  rw [hs1eq, bind_ok]
  have hs1mul : (s1 * s1 : Result (IScalar IScalarTy.I64)) =
      Aeneas.Std.IScalar.tryMk IScalarTy.I64 (s1.val * s1.val) := mul_eq s1
  rw [hs1mul]
  obtain ⟨s2, hs2eq, hs2val⟩ := tryMk_ok_of_bounds (s1.val * s1.val)
    (mul_nonneg (by omega) (by omega)) (by rw [hs1val]; exact hsqmax)
  rw [hs2eq, bind_ok]
  have hs2 : s2.val = (r.val + 1) * (r.val + 1) := by rw [hs2val, hs1val]
  by_cases hc : ((s2 : Std.I64) ≤ n)
  · right
    refine ⟨s1, hs1val, ?_, ?_⟩
    · rw [IScalar.le_equiv] at hc
      rw [hs2] at hc
      exact_mod_cast hc
    · have hcond : (s2 : Std.I64) ≤ n := hc
      rw [if_pos hcond]
  · left
    refine ⟨?_, ?_⟩
    · have hcond : ¬ ((s2 : Std.I64) ≤ n) := hc
      rw [if_neg hcond]
    · rw [IScalar.le_equiv] at hc
      rw [hs2] at hc
      exact fun hle => hc (by exact_mod_cast hle)

/-- Termination and correctness of the loop: it returns a value `r'` with
`r'² ≤ n < (r'+1)²`, and `r ≤ r'`. -/
theorem bulb_switch_loop_spec (n : Std.I64) (hn_ub : n.val ≤ 1000000000) :
    ∀ (k : ℕ) (r : Std.I64), 0 ≤ r.val → r.val * r.val ≤ n.val →
      (n.val - r.val).toNat ≤ k →
      ∃ r' : Std.I64, bulb_switch_loop n r = ok r' ∧
        r'.val * r'.val ≤ n.val ∧ n.val < (r'.val + 1) * (r'.val + 1) ∧ r ≤ r' := by
  intro k
  induction k with
  | zero =>
    intro r hr0 hrs hkn
    -- n - r ≤ 0 and n - r ≥ 0 (since r² ≤ n ⇒ r ≤ n) so n = r
    have hrn : r.val ≤ n.val := by nlinarith [hrs, hr0]
    have heq : n.val = r.val := by omega
    -- body returns done r since (r+1)² > n
    have hbody : ¬ ((r.val + 1) * (r.val + 1) ≤ n.val) := by nlinarith [hr0]
    refine ⟨r, ?_, hrs, by nlinarith [hr0], le_refl r⟩
    rw [loop_unfold]
    have hrmax : r.val + 1 ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 := by
      rw [cMax_I64_eq]
      nlinarith [hr0, hrs, hn_ub]
    have hb : bulb_switch_loop.body n r = ok (done r) := by
      rw [body_step]
      change (Std.bind (r + 1#i64) fun i =>
        Std.bind (i * i) fun i1 =>
          if i1 ≤ n then ok (cont i) else ok (done r)) = ok (done r)
      rw [add_one_eq]
      obtain ⟨s1, hs1eq, hs1val⟩ := tryMk_ok_of_bounds (r.val + 1) (by omega) hrmax
      rw [hs1eq, bind_ok]
      have hs1mul : (s1 * s1 : Result (IScalar IScalarTy.I64)) =
          Aeneas.Std.IScalar.tryMk IScalarTy.I64 (s1.val * s1.val) := mul_eq s1
      have hs1mulmax : s1.val * s1.val ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 := by
        rw [cMax_I64_eq, hs1val]
        nlinarith [hr0, hrs, hn_ub]
      rw [hs1mul]
      obtain ⟨s2, hs2eq, hs2val⟩ := tryMk_ok_of_bounds (s1.val * s1.val)
        (mul_nonneg (by omega) (by omega)) hs1mulmax
      rw [hs2eq, bind_ok]
      have hcond : ¬ ((s2 : Std.I64) ≤ n) := by
        have hs2 : s2.val = (r.val + 1) * (r.val + 1) := by rw [hs2val, hs1val]
        rw [IScalar.le_equiv]
        intro hle
        rw [hs2] at hle
        exact hbody (by exact_mod_cast hle)
      rw [if_neg hcond]
    rw [hb]
    exact bind_tc_ok (done r) fun y =>
      match y with
      | cont i => bulb_switch_loop n i
      | done r => ok r
  | succ k ih =>
    intro r hr0 hrs hkn
    -- bound on r since r² ≤ n ≤ 10^9
    have hr_le : r.val ≤ 31622 := by nlinarith [hrs, hn_ub]
    have hrmax : r.val + 1 ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 := by
      rw [cMax_I64_eq]; omega
    have hsqmax : (r.val + 1) * (r.val + 1) ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 := by
      rw [cMax_I64_eq]; nlinarith [hr_le]
    rcases body_step_result n r hr0 hrmax hsqmax with ⟨hbd, hbdbody⟩ | ⟨i, hiv, hsq_le, hbcont⟩
    · -- body returns done r: (r+1)² > n, so r' = r
      have hloop : bulb_switch_loop n r = ok r := by
        rw [loop_unfold, hbd]
        exact bind_tc_ok (done r) fun y =>
          match y with
          | cont j => bulb_switch_loop n j
          | done r => ok r
      refine ⟨r, hloop, hrs, ?_, le_refl r⟩
      have : ¬ ((r.val + 1) * (r.val + 1) ≤ n.val) := hbdbody
      omega
    · -- body returns cont i with i.val = r.val + 1
      have hloop : bulb_switch_loop n r = bulb_switch_loop n i := by
        rw [loop_unfold, hbcont]
        exact bind_ok (cont i) fun y =>
          match y with
          | cont j => bulb_switch_loop n j
          | done y => ok y
      have hii : i.val * i.val ≤ n.val := by rw [hiv]; exact hsq_le
      have hmeasure : (n.val - i.val).toNat ≤ k := by
        rw [hiv]; omega
      obtain ⟨r', hr'eq, hr'1, hr'2, hr'3⟩ := ih i (by rw [hiv]; omega) hii hmeasure
      refine ⟨r', ?_, hr'1, hr'2, ?_⟩
      · rw [hloop, hr'eq]
      · have : r.val ≤ i.val := by rw [hiv]; omega
        exact le_trans this hr'3

/-- Same as `bulb_switch_loop_spec`, but phrased to extract the properties of
an explicitly given result `r'` equal to the loop (avoiding constructor
injectivity on the coinductive `Result`). -/
theorem bulb_switch_loop_spec_result (n : Std.I64) (hn_ub : n.val ≤ 1000000000) :
    ∀ (k : ℕ) (r : Std.I64), 0 ≤ r.val → r.val * r.val ≤ n.val →
      (n.val - r.val).toNat ≤ k →
      ∀ r' : Std.I64, bulb_switch_loop n r = ok r' →
        r'.val * r'.val ≤ n.val ∧ n.val < (r'.val + 1) * (r'.val + 1) := by
  intro k
  induction k with
  | zero =>
    intro r hr0 hrs hkn r' heq
    have hrn : r.val ≤ n.val := by nlinarith [hrs, hr0]
    have heqn : n.val = r.val := by omega
    have hbody : ¬ ((r.val + 1) * (r.val + 1) ≤ n.val) := by nlinarith [hr0]
    -- body returns done r since (r+1)² > n
    have hb : bulb_switch_loop.body n r = ok (done r) := by
      rw [body_step]
      change (Std.bind (r + 1#i64) fun i =>
        Std.bind (i * i) fun i1 =>
          if i1 ≤ n then ok (cont i) else ok (done r)) = ok (done r)
      rw [add_one_eq]
      obtain ⟨s1, hs1eq, hs1val⟩ := tryMk_ok_of_bounds (r.val + 1) (by omega)
        (by rw [cMax_I64_eq]; nlinarith [hr0, hrs, hn_ub])
      rw [hs1eq, bind_ok]
      have hs1mul : (s1 * s1 : Result (IScalar IScalarTy.I64)) =
          Aeneas.Std.IScalar.tryMk IScalarTy.I64 (s1.val * s1.val) := mul_eq s1
      rw [hs1mul]
      obtain ⟨s2, hs2eq, hs2val⟩ := tryMk_ok_of_bounds (s1.val * s1.val)
        (mul_nonneg (by omega) (by omega))
        (by rw [cMax_I64_eq, hs1val]; nlinarith [hr0, hrs, hn_ub])
      rw [hs2eq, bind_ok]
      have hcond : ¬ ((s2 : Std.I64) ≤ n) := by
        have hs2 : s2.val = (r.val + 1) * (r.val + 1) := by rw [hs2val, hs1val]
        rw [IScalar.le_equiv]
        intro hle
        rw [hs2] at hle
        exact hbody (by exact_mod_cast hle)
      rw [if_neg hcond]
    -- loop n r = ok r, so r' = r by the equation below; but we avoid injectivity:
    -- we know loop n r = ok r (via hb and bind_tc_ok), and loop n r = ok r' (heq).
    have hloop : bulb_switch_loop n r = ok r := by
      rw [loop_unfold, hb]
      exact bind_tc_ok (done r) fun y =>
        match y with
        | cont i => bulb_switch_loop n i
        | done r => ok r
    -- both ok r and ok r' equal loop n r; use heq to get ok r = ok r'
    have hrr : (ok r : Aeneas.Std.Result Std.I64) = ok r' := by
      rw [← hloop, heq]
    -- extract r = r'
    have hval : r.val = r'.val := congrArg (fun x : Std.I64 => x.val) (result_ok_inj r r' hrr)
    refine ⟨?_, ?_⟩
    · rw [← hval]; exact hrs
    · rw [← hval]; nlinarith [hr0]
  | succ k ih =>
    intro r hr0 hrs hkn r' heq
    have hr_le : r.val ≤ 31622 := by nlinarith [hrs, hn_ub]
    have hrmax : r.val + 1 ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 := by
      rw [cMax_I64_eq]; omega
    have hsqmax : (r.val + 1) * (r.val + 1) ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 := by
      rw [cMax_I64_eq]; nlinarith [hr_le]
    rcases body_step_result n r hr0 hrmax hsqmax with ⟨hbd, hbdbody⟩ | ⟨i, hiv, hsq_le, hbcont⟩
    · -- body returns done r
      have hloop : bulb_switch_loop n r = ok r := by
        rw [loop_unfold, hbd]
        exact bind_tc_ok (done r) fun y =>
          match y with
          | cont j => bulb_switch_loop n j
          | done r => ok r
      have hval : r.val = r'.val := congrArg (fun x : Std.I64 => x.val) (result_ok_inj r r' (by rw [← hloop, heq]))
      refine ⟨?_, ?_⟩
      · rw [← hval]; exact hrs
      · rw [← hval]; nlinarith [hr0]
    · -- body returns cont i; loop n r = loop n i = ok r'
      have hloopi : bulb_switch_loop n i = ok r' := by
        have hloop : bulb_switch_loop n r = bulb_switch_loop n i := by
          rw [loop_unfold, hbcont]
          exact bind_ok (cont i) fun y =>
            match y with
            | cont j => bulb_switch_loop n j
            | done y => ok y
        rw [← hloop, heq]
      · have hii : i.val * i.val ≤ n.val := by rw [hiv]; exact hsq_le
        have hmeasure : (n.val - i.val).toNat ≤ k := by rw [hiv]; omega
        obtain ⟨hp1, hp2⟩ := ih i (by rw [hiv]; omega) hii hmeasure r' hloopi
        exact ⟨hp1, hp2⟩

/-- When `n > 0`, `bulb_switch n` is just the loop started at `0`. -/
theorem bulb_switch_eq_loop (n : Std.I64) (hn : 0 < n.val) :
    bulb_switch n = bulb_switch_loop n 0#i64 := by
  unfold bulb_switch
  rw [if_neg]
  intro hc
  have : n.val ≤ 0 := hc
  omega

/-- The full specification of `bulb_switch` for positive `n`: it returns the
integer floor square root `r'` with `r'² ≤ n < (r'+1)²`. -/
theorem bulb_switch_spec (n : Std.I64) (hn : 0 < n.val) (hn_ub : n.val ≤ 1000000000) :
    ∃ r' : Std.I64, bulb_switch n = ok r' ∧
      r'.val * r'.val ≤ n.val ∧ n.val < (r'.val + 1) * (r'.val + 1) := by
  rw [bulb_switch_eq_loop n hn]
  have h0 : (0#i64 : Std.I64).val = 0 := rfl
  have ha : (0 ≤ (0#i64 : Std.I64).val) := by rw [h0]
  have hb : (0#i64 : Std.I64).val * (0#i64 : Std.I64).val ≤ n.val := by
    rw [h0]; omega
  have hc : (n.val - (0#i64 : Std.I64).val).toNat ≤ n.val.toNat := by
    rw [h0]; simp
  obtain ⟨r', heq, h1, h2, _⟩ :=
    bulb_switch_loop_spec n hn_ub n.val.toNat (0#i64) ha hb hc
  exact ⟨r', heq, h1, h2⟩

end Aegis.BulbSwitch

end -- Aegis.BulbSwitch.Code.Semantics

/-!
# Specifications of `Aegis.BulbSwitch.bulb_switch`

LeetCode problem `bulb-switcher`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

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
  rcases eq_or_lt_of_le hn with h0 | hpos
  · -- n.val = 0, so bulb_switch n = ok 0, hence r.val = 0
    have hn0 : n.val = 0 := h0.symm
    have hcond : n ≤ 0#i64 := by
      have : n.val ≤ 0 := by omega
      exact this
    have hbs : bulb_switch n = ok 0#i64 := by
      unfold bulb_switch
      rw [if_pos hcond]
    rw [hbs] at hr
    have hr0 : r.val = 0 := by
      have h2 : r = (0#i64 : Std.I64) := by
        exact (Aegis.BulbSwitch.result_ok_inj (0#i64) r hr).symm
      rw [h2]; rfl
    constructor
    · intro h; rw [hr0] at h; exact absurd h (by norm_num)
    · intro h; omega
  · -- n.val ≥ 1
    have hpos' : 0 < n.val := hpos
    obtain ⟨r', heq, h1, h2⟩ := Aegis.BulbSwitch.bulb_switch_spec n hpos' hn_ub
    -- from hr, bulb_switch n = ok r, and heq says = ok r', so r = r'
    have hrr : r = r' := by
      exact (Aegis.BulbSwitch.result_ok_inj r r' (hr.symm.trans heq))
    rw [hrr]
    constructor
    · intro hr1
      -- r.val = 1 ⇒ 1 ≤ n ≤ 3
      refine ⟨?_, ?_⟩
      · nlinarith [h1, hr1]
      · nlinarith [h2, hr1]
    · intro ⟨hl, hu⟩
      -- 1 ≤ n ≤ 3 ⇒ r.val = 1
      -- r.val ≥ 0, r² ≤ n ≤ 3, n < (r+1)²
      nlinarith [h1, h2, hn]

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
