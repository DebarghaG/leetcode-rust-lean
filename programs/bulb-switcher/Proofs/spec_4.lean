import Aegis.BulbSwitch.Code.Funs

/-
Proof of `spec_4` (bulb-switcher).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.BulbSwitch.bulb_switch`

LeetCode problem `bulb-switcher`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.BulbSwitch

theorem loop_eq {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x =
      (body x) >>= fun r =>
        match r with
          | cont x' => loop body x'
          | done x => ok x := by
  conv_lhs => rw [loop]
  rfl

/-- Scalar addition `r + 1` reduces to `ok` when the result stays in range. -/
theorem add_one_eq (r : Std.I64) (hr : 0 ≤ r.val) (h : r.val + 1 < 2 ^ 63) :
    r + 1#i64 = ok (Std.I64.ofIntCore (r.val + 1)
      ⟨by norm_num; omega, h⟩) := by
  show Aeneas.Std.IScalar.add r (1#i64) = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (↑r + ↑(1#i64)) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    norm_num
    constructor <;> · first | rfl | (show (-2:ℤ)^63 ≤ _; nlinarith) | (show _ < (2:ℤ)^63; nlinarith)
  simp only [dif_pos hb]
  rfl

/-- Scalar multiplication `i * i` reduces to `ok` when the result stays in range. -/
theorem mul_eq (i : Std.I64) (h : i.val * i.val < 2 ^ 63) :
    i * i = ok (Std.I64.ofIntCore (i.val * i.val)
      ⟨by norm_num; nlinarith [mul_self_nonneg i.val], h⟩) := by
  show Aeneas.Std.IScalar.mul i i = _
  unfold Aeneas.Std.IScalar.mul Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (↑i * ↑i) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    norm_num
    refine ⟨?_, h⟩
    show (-2:ℤ)^63 ≤ ↑i * ↑i
    nlinarith [mul_self_nonneg (i.val : ℤ)]
  simp only [dif_pos hb]
  rfl

/-- The loop body reduces to a `done`/`cont` decision based on the square test. -/
theorem body_eq (n r : Std.I64) (hr : 0 ≤ r.val) (h : (r.val + 1) * (r.val + 1) < 2 ^ 63) :
    bulb_switch_loop.body n r =
      (r + 1#i64) >>= fun i =>
        (i * i) >>= fun i1 =>
          (if i1 ≤ n then ok (cont i) else ok (done r)) := by
  unfold bulb_switch_loop.body
  rfl

/-- Main one-step unfolding of the loop. -/
theorem loop_step (n r : Std.I64) (hr : 0 ≤ r.val)
    (h : (r.val + 1) * (r.val + 1) < 2 ^ 63) :
    bulb_switch_loop n r =
      if (r.val + 1) * (r.val + 1) ≤ n then
        bulb_switch_loop n (Std.I64.ofIntCore (r.val + 1)
          ⟨by show (-2:ℤ)^(64-1) ≤ _; norm_num; nlinarith [mul_self_nonneg (r.val+1), hr],
              by show _ < (2:ℤ)^(64-1); norm_num; nlinarith [mul_self_nonneg (r.val+1), hr, h]⟩)
      else ok r := by
  rw [show bulb_switch_loop n r = loop (fun r1 => bulb_switch_loop.body n r1) r from rfl,
    loop_eq, body_eq n r hr h]
  rw [add_one_eq r hr (by nlinarith [mul_self_nonneg (r.val + 1), hr] : r.val + 1 < 2 ^ 63)]
  set i0 : Std.I64 := Std.I64.ofIntCore (r.val + 1)
    ⟨by show (-2:ℤ)^(64-1) ≤ _; norm_num; nlinarith [mul_self_nonneg (r.val+1), hr],
        by show _ < (2:ℤ)^(64-1); norm_num; nlinarith [mul_self_nonneg (r.val+1), hr, h]⟩
    with hi0
  have hi0val : i0.val = r.val + 1 := by rw [hi0]; exact I64.ofInt_val_eq _
  have hsq : i0.val * i0.val < 2 ^ 63 := by rw [hi0val]; exact h
  have hinner : (ok i0 >>= fun i => (i * i) >>= fun i1 =>
        (if i1 ≤ n then ok (cont i) else ok (done r)))
      = (i0 * i0) >>= fun i1 => (if i1 ≤ n then ok (cont i0) else ok (done r)) := by
    simp
  rw [hinner, mul_eq i0 hsq]
  simp
  split
  · rename_i hcn
    rw [if_pos (by rw [← hi0val]; exact hcn)]
    simp
    rfl
  · rename_i hcn
    rw [if_neg (by rw [hi0val] at hcn; exact fun hc => hcn hc)]
    simp

/-- Correctness of the loop: it terminates at the largest `s` with `s*s ≤ n`. -/
theorem loop_spec_aux : ∀ (F : ℕ) (n r : Std.I64), 0 ≤ r.val → r.val ≤ 31622 →
    r.val * r.val ≤ n.val → n.val ≤ 1000000000 → (31622 - r.val).toNat = F → ∀ s,
    bulb_switch_loop n r = ok s →
    s.val * s.val ≤ n.val ∧ n.val < (s.val + 1) * (s.val + 1) := by
  intro F
  induction F with
  | zero =>
    intro n r hr hrub hrvalid hn_ub hF s hs
    have hr32 : r.val = 31622 := by omega
    have hov : (r.val + 1) * (r.val + 1) < 2 ^ 63 := by
      rw [hr32]; norm_num
    rw [loop_step n r hr hov] at hs
    have hfail : ¬ ((r.val + 1) * (r.val + 1) ≤ n.val) := by
      rw [hr32]; intro hc; omega
    rw [if_neg hfail] at hs
    have hrs : r = s := by simpa using hs
    subst hrs
    refine ⟨hrvalid, ?_⟩
    rw [hr32]; omega
  | succ F ih =>
    intro n r hr hrub hrvalid hn_ub hF s hs
    have hov : (r.val + 1) * (r.val + 1) < 2 ^ 63 := by
      nlinarith [hrub]
    rw [loop_step n r hr hov] at hs
    by_cases hcn : (r.val + 1) * (r.val + 1) ≤ n.val
    · rw [if_pos hcn] at hs
      set r' : Std.I64 := Std.I64.ofIntCore (r.val + 1)
        ⟨by show (-2:ℤ)^(64-1) ≤ _; norm_num; nlinarith [mul_self_nonneg (r.val+1), hr],
            by show _ < (2:ℤ)^(64-1); norm_num; nlinarith [mul_self_nonneg (r.val+1), hr, hov]⟩
        with hr'def
      have hr'val : r'.val = r.val + 1 := by rw [hr'def]; exact I64.ofInt_val_eq _
      have hr0 : 0 ≤ r'.val := by rw [hr'val]; omega
      have hrub' : r'.val ≤ 31622 := by rw [hr'val]; omega
      have hrvalid' : r'.val * r'.val ≤ n.val := by rw [hr'val]; exact hcn
      have hF' : (31622 - r'.val).toNat = F := by
        rw [hr'val]; omega
      have := ih n r' hr0 hrub' hrvalid' hn_ub hF' s hs
      exact this
    · rw [if_neg hcn] at hs
      have hrs : r = s := by simpa using hs
      subst hrs
      exact ⟨hrvalid, by omega⟩

end Aegis.BulbSwitch

open Aegis.BulbSwitch (bulb_switch)

namespace AegisSpec.BulbSwitch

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
  by_cases hn0 : n ≤ 0#i64
  · -- n ≤ 0 and 0 ≤ n.val forces n.val = 0, result is ok 0
    rw [show bulb_switch n = (if n ≤ 0#i64 then ok 0#i64 else Aegis.BulbSwitch.bulb_switch_loop n 0#i64) from rfl,
      if_pos hn0] at hr
    have hrs : r = 0#i64 := by simpa using hr.symm
    subst hrs
    simpa using hn
  · -- main case: loop runs from r = 0
    rw [show bulb_switch n = (if n ≤ 0#i64 then ok 0#i64 else Aegis.BulbSwitch.bulb_switch_loop n 0#i64) from rfl,
      if_neg hn0] at hr
    have hloop : Aegis.BulbSwitch.bulb_switch_loop n 0#i64 = ok r := hr
    have := Aegis.BulbSwitch.loop_spec_aux 31622 n 0#i64 (by norm_num) (by norm_num)
      (by simpa using hn) hn_ub (by norm_num) r hloop
    exact this.1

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
