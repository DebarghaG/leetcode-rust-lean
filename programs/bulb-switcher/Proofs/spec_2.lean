import Aegis.BulbSwitch.Code.Funs

/-
Proof of `spec_2` (bulb-switcher).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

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

open Aegis.BulbSwitch in
/-- The unfolding equation for `bulb_switch_loop`. -/
theorem bulb_switch_loop_unfold (n x : Std.I64) :
    bulb_switch_loop n x =
      (bulb_switch_loop.body n x) >>= fun r =>
        match r with
          | Aeneas.Std.ControlFlow.cont i => bulb_switch_loop n i
          | Aeneas.Std.ControlFlow.done x => ok x := by
  show Aeneas.Std.loop (fun r1 => bulb_switch_loop.body n r1) x = _
  conv_lhs => rw [Aeneas.Std.loop]
  unfold bulb_switch_loop
  congr 1
  funext r
  congr 1
  rcases r with ⟨i⟩ | ⟨x⟩ <;> rfl

open Aegis.BulbSwitch Aeneas.Std in
/-- The loop body unfolds to a sequence of monadic binds over scalar arithmetic. -/
theorem bulb_switch_body_eq (n x : Std.I64) :
    bulb_switch_loop.body n x =
      (x + 1#i64) >>= fun i =>
        (i * i) >>= fun i1 =>
          if i1 ≤ n then ok (ControlFlow.cont i) else ok (ControlFlow.done x) := by
  rfl

open Aegis.BulbSwitch Aeneas.Std in
/-- For `v` in `[0, 2^64)` with valid bounds, `tryMk I64 v` gives `ok` with value `v`. -/
theorem scalar_tryMk_eq_ok (v : Int)
    (hv : 0 ≤ v)
    (hv2 : v < 2^63)
    (h : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 v = true) :
    ∃ w : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64,
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 v = ok w ∧ w.val = v := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) v
    (Aeneas.Std.IScalar.check_bounds_imp_inBounds h), ?_, ?_⟩
  · unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    simp only [h]
    rfl
  · have hb := (Aeneas.Std.IScalar.check_bounds_imp_inBounds h)
    obtain ⟨h1, h2⟩ := hb
    have hn : Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 := rfl
    rw [hn] at h2
    unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
    simp only [BitVec.toInt_ofFin, hn]
    -- goal: (↑(v % 2^64).toNat).bmod (2^64) = v
    have he : v % (2:Int)^64 = v := Int.emod_eq_of_lt hv (by nlinarith [hv2])
    have hvtoNat : (((v % (2:Int)^64).toNat : Int)) = v := by rw [he]; omega
    rw [hvtoNat]
    apply Int.bmod_eq_of_le <;> push_cast <;> nlinarith [hv, hv2]

open Aegis.BulbSwitch Aeneas.Std in
/-- The scalar addition reduces to `tryMk` of the sum of values. -/
theorem scalar_add_eq (x y : Std.I64) :
    (x + y : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) =
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val + y.val) := by
  rfl

open Aegis.BulbSwitch Aeneas.Std in
/-- The scalar multiplication reduces to `tryMk` of the product of values. -/
theorem scalar_mul_eq (x y : Std.I64) :
    (x * y : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) =
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val * y.val) := by
  rfl

open Aegis.BulbSwitch Aeneas.Std in
/-- If the sum of two I64 values is in range, the scalar addition succeeds with value `x.val + y.val`. -/
theorem scalar_add_ok (x y : Std.I64)
    (hx : 0 ≤ x.val) (hy : 0 ≤ y.val) (hsum : x.val + y.val < 2^63) :
    ∃ w : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64,
      (x + y : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) = ok w ∧ w.val = x.val + y.val := by
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (x.val + y.val) = true := by
    have hn : Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 := rfl
    show decide (_ ∧ _) = true
    rw [hn]
    norm_num
    refine ⟨?_, ?_⟩
    · nlinarith [hx, hy]
    · exact_mod_cast hsum
  obtain ⟨w, hw, hwv⟩ := scalar_tryMk_eq_ok (x.val + y.val) (by omega) hsum hb
  refine ⟨w, ?_, hwv⟩
  rw [scalar_add_eq]; exact hw

open Aegis.BulbSwitch Aeneas.Std in
/-- If the product of two I64 values is in range, the scalar multiplication succeeds. -/
theorem scalar_mul_ok (x y : Std.I64)
    (hx : 0 ≤ x.val) (hy : 0 ≤ y.val) (hprod : x.val * y.val < 2^63) :
    ∃ w : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64,
      (x * y : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) = ok w ∧ w.val = x.val * y.val := by
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (x.val * y.val) = true := by
    have hn : Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 := rfl
    show decide (_ ∧ _) = true
    rw [hn]
    norm_num
    refine ⟨?_, ?_⟩
    · nlinarith [hx, hy]
    · exact_mod_cast hprod
  obtain ⟨w, hw, hwv⟩ := scalar_tryMk_eq_ok (x.val * y.val) (by positivity) hprod hb
  refine ⟨w, ?_, hwv⟩
  rw [scalar_mul_eq]; exact hw

open Aegis.BulbSwitch Aeneas.Std in
/-- Scalar LE on I64 reduces to comparison of values. -/
theorem scalar_le_iff (a b : Std.I64) :
    (a ≤ b : Prop) ↔ a.val ≤ b.val := Iff.rfl

open Aegis.BulbSwitch Aeneas.Std in
example : ((1#i64 : Std.I64)).val = 1 := by rfl

open Aegis.BulbSwitch Aeneas.Std in
/-- Core existence lemma: for any starting value `x` with `0 ≤ x.val ≤ n.val`,
    the loop terminates and returns some result. Proved by strong induction on
    `n.val - x.val`. -/
theorem bulb_switch_loop_exists (n : Std.I64) (hn_ub : n.val ≤ 1000000000) :
    ∀ (d : ℕ) (x : Std.I64), (n.val - x.val).toNat ≤ d → 0 ≤ x.val → x.val ≤ n.val →
      ∃ r : Std.I64, bulb_switch_loop n x = ok r := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro x hd hx0 hxn
    -- unfold the loop body
    rw [bulb_switch_loop_unfold, bulb_switch_body_eq]
    -- the value x + 1
    have h1 : (1#i64 : Std.I64).val = 1 := rfl
    have hx1 : 0 ≤ x.val + (1#i64 : Std.I64).val := by rw [h1]; omega
    have hx1ub : x.val + (1#i64 : Std.I64).val < 2^63 := by
      rw [h1]; omega
    obtain ⟨a, ha, hav⟩ := scalar_add_ok x (1#i64) hx0 (by rw [h1]; omega) hx1ub
    rw [ha, bind_tc_ok]
    -- now (a * a)
    have ha0 : 0 ≤ a.val := by rw [hav, h1]; omega
    have haval : a.val = x.val + 1 := by rw [hav, h1]
    have hprod : a.val * a.val < 2^63 := by
      rw [haval]; nlinarith [hxn, hn_ub]
    obtain ⟨b, hb, hbv⟩ := scalar_mul_ok a a ha0 ha0 hprod
    rw [hb, bind_tc_ok]
    -- now the if
    by_cases hbn : b ≤ n
    · -- recurse on `a`
      rw [if_pos hbn]
      rw [bind_tc_ok]
      have hbnv : b.val ≤ n.val := scalar_le_iff b n |>.mp hbn
      have han : a.val ≤ n.val := by
        have hle : a.val ≤ a.val * a.val := by nlinarith [ha0, haval]
        have : a.val ≤ b.val := by rw [hbv]; exact hle
        omega
      have hxlt : x.val < n.val := by omega
      have hlt : (n.val - a.val).toNat < (n.val - x.val).toNat := by
        have key : n.val - a.val < n.val - x.val := by
          rw [haval]; omega
        have hax : 0 < n.val - x.val := by omega
        omega
      exact ih ((n.val - a.val).toNat) (lt_of_lt_of_le hlt hd) a
        (Nat.le_refl _) (by omega) han
    · -- done
      rw [if_neg hbn]
      rw [bind_tc_ok]
      exact ⟨x, rfl⟩

/-- For every n with 0 <= n <= 1000000000, the call bulb_switch(n) returns some result r; it does not fail, panic, or overflow.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_2 (n : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000) :
    ∃ r : Std.I64, bulb_switch n = ok r := by
  unfold bulb_switch
  by_cases hn0 : n ≤ 0#i64
  · rw [if_pos hn0]; exact ⟨0#i64, rfl⟩
  · rw [if_neg hn0]
    have h0 : (0#i64 : Std.I64).val = 0 := rfl
    refine bulb_switch_loop_exists n hn_ub n.val.toNat (0#i64) ?_ ?_ ?_
    · rw [h0]; omega
    · rw [h0]
    · rw [h0]; exact hn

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
