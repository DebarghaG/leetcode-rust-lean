import Aegis.BulbSwitch.Code.Funs

/-
Proof of `spec_5` (bulb-switcher).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BulbSwitch.Reasoning

/-!
# Reasoning about `bulb_switch`

Helper lemmas for unfolding the Aeneas `Result`-monad semantics of
`bulb_switch_loop` and `bulb_switch_loop.body`, culminating in the
characterization `char` of the loop's behavior.
-/

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.BulbSwitch

namespace Aegis.BulbSwitch.Reasoning

set_option maxRecDepth 4000

/-- One bind step on `ok`. -/
theorem bind_ok {E : Data.Coinductive.Effect} {R S : Type} (a : R)
    (f : R → Data.Coinductive.ITree E S) :
    Data.Coinductive.ITree.bind (Data.Coinductive.ITree.ret a) f = f a := by
  unfold Data.Coinductive.ITree.bind
  rfl

/-- The scalar `+` in the Result monad. -/
theorem scalar_add (x y : Std.I64) :
    (x + y : Result Std.I64) = Std.IScalar.add x y := rfl

/-- The scalar `*` in the Result monad. -/
theorem scalar_mul (x y : Std.I64) :
    (x * y : Result Std.I64) = Std.IScalar.mul x y := rfl

/-- The value of `ofIntCore x` recovers `x` when `x` is nonnegative and in range. -/
theorem val_ofIntCore (x : ℤ) (hx : 0 ≤ x)
    (h0 : (-2 ^ (Std.IScalarTy.numBits Std.IScalarTy.I64 - 1) : ℤ) ≤ x)
    (h1 : x < 2 ^ (Std.IScalarTy.numBits Std.IScalarTy.I64 - 1)) :
    (↑(Aeneas.Std.IScalar.ofIntCore (ty := Std.IScalarTy.I64) x ⟨h0, h1⟩) : ℤ) = x := by
  have hb64 : Std.IScalarTy.numBits Std.IScalarTy.I64 = 64 := rfl
  rw [hb64] at h0 h1
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val Aeneas.Std.IScalar.bv
  change ((({ toFin := ⟨(x % 2 ^ 64).toNat, _⟩ }#iscalar) :
      Std.IScalar (ty := Std.IScalarTy.I64)).bv).toInt = x
  have key : ∀ (hlt : (x % 2 ^ 64).toNat < 2 ^ 64),
      (({ toFin := ⟨(x % 2 ^ 64).toNat, hlt⟩ }#iscalar) :
        Std.IScalar (ty := Std.IScalarTy.I64)).bv
        = BitVec.ofFin (w := 64) ⟨(x % 2 ^ 64).toNat, hlt⟩ := by
    intro hlt; rfl
  rw [key, BitVec.ofFin_eq_ofNat]
  have hval : (BitVec.ofNat 64 ((x % 2 ^ 64).toNat)).toInt
      = (((x % 2 ^ 64).toNat : ℤ)).bmod (2 ^ 64) := BitVec.toInt_ofNat' _
  rw [hval]
  have hxlt : x < 2 ^ 63 := by norm_num at h1 ⊢; exact h1
  have htn : (x % 2 ^ 64).toNat = x.toNat := by
    have : (0:ℤ) ≤ x % 2 ^ 64 := Int.emod_nonneg x (by positivity)
    omega
  rw [htn, Int.toNat_of_nonneg hx]
  apply Int.bmod_eq_of_le <;> norm_num <;> omega

/-- In-range `tryMk` reduces to `ok (ofIntCore v)`. -/
theorem tryMk_ok (ty : Std.IScalarTy) (v : ℤ)
    (h0 : (-2 ^ (ty.numBits - 1) : ℤ) ≤ v) (h1 : v < 2 ^ (ty.numBits - 1)) :
    Aeneas.Std.IScalar.tryMk ty v = ok (Aeneas.Std.IScalar.ofIntCore v ⟨h0, h1⟩) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos]
  congr 1
  unfold Aeneas.Std.IScalar.check_bounds
  rw [decide_eq_true_eq]
  exact ⟨h0, h1⟩

/-- The scalar `+` reduces to `ok (ofIntCore ...)` when in range. -/
theorem scalar_add_ok (x y : Std.I64)
    (h0 : (-2 ^ (Std.IScalarTy.numBits Std.IScalarTy.I64 - 1) : ℤ) ≤ x.val + y.val)
    (h1 : x.val + y.val < 2 ^ (Std.IScalarTy.numBits Std.IScalarTy.I64 - 1)) :
    (x + y : Result Std.I64) =
      ok (Aeneas.Std.IScalar.ofIntCore (x.val + y.val) ⟨h0, h1⟩) := by
  rw [scalar_add]
  show Std.IScalar.add x y = _
  unfold Aeneas.Std.IScalar.add
  rw [tryMk_ok (ty := Std.IScalarTy.I64) (v := x.val + y.val) h0 h1]

/-- The scalar `*` reduces to `ok (ofIntCore ...)` when in range. -/
theorem scalar_mul_ok (x y : Std.I64)
    (h0 : (-2 ^ (Std.IScalarTy.numBits Std.IScalarTy.I64 - 1) : ℤ) ≤ x.val * y.val)
    (h1 : x.val * y.val < 2 ^ (Std.IScalarTy.numBits Std.IScalarTy.I64 - 1)) :
    (x * y : Result Std.I64) =
      ok (Aeneas.Std.IScalar.ofIntCore (x.val * y.val) ⟨h0, h1⟩) := by
  rw [scalar_mul]
  show Std.IScalar.mul x y = _
  unfold Aeneas.Std.IScalar.mul
  rw [tryMk_ok (ty := Std.IScalarTy.I64) (v := x.val * y.val) h0 h1]

/-- The body unfolds to the do-block computing `(m+1)` then `(m+1)*(m+1)`. -/
theorem body_eq (n m : Std.I64) :
    bulb_switch_loop.body n m = (do
      let i ← m + 1#i64
      let i1 ← i * i
      if i1 ≤ n then ok (cont i) else ok (done m)) := rfl

/-- One body step, given range/regress bounds avoiding 64-bit overflow. -/
theorem body_step (n m : Std.I64) (hm : 0 ≤ m.val) (hm2 : m.val < 2 ^ 62)
    (hreg : (m.val + 1) * (m.val + 1) < 2 ^ 63) :
    bulb_switch_loop.body n m =
      (if (m.val + 1) * (m.val + 1) ≤ n.val then
        ok (cont (Aeneas.Std.IScalar.ofIntCore (m.val + 1)
          ⟨by norm_num; omega, by norm_num; omega⟩))
      else ok (done m)) := by
  have hb63 : (Std.IScalarTy.numBits Std.IScalarTy.I64 - 1) = 63 := rfl
  rw [body_eq]
  have hi0 : (m + 1#i64 : Result Std.I64) =
      ok (Aeneas.Std.IScalar.ofIntCore (m.val + 1)
        ⟨by rw [hb63]; norm_num; omega, by rw [hb63]; norm_num; omega⟩) := by
    apply scalar_add_ok
    · rw [hb63]; norm_num; omega
    · rw [hb63]; norm_num; omega
  set i0 : Std.I64 := Aeneas.Std.IScalar.ofIntCore (m.val + 1)
    ⟨by rw [hb63]; norm_num; omega, by rw [hb63]; norm_num; omega⟩ with hi0def
  have hi0val : i0.val = m.val + 1 := by
    rw [hi0def]; exact val_ofIntCore _ (by omega) (by rw [hb63]; norm_num; omega)
      (by rw [hb63]; norm_num; omega)
  have hmul : (i0 * i0 : Result Std.I64) =
      ok (Aeneas.Std.IScalar.ofIntCore (i0.val * i0.val)
        ⟨by rw [hb63]; nlinarith [hi0val], by rw [hb63]; nlinarith [hi0val]⟩) := by
    apply scalar_mul_ok
    · rw [hb63]; nlinarith [hi0val]
    · rw [hb63]; nlinarith [hi0val]
  rw [hi0, Aeneas.Std.bind_ok, hmul, Aeneas.Std.bind_ok]
  have hi1val : (Aeneas.Std.IScalar.ofIntCore (i0.val * i0.val)
      ⟨by rw [hb63]; nlinarith [hi0val], by rw [hb63]; nlinarith [hi0val]⟩).val
      = (m.val + 1) * (m.val + 1) := by
    rw [val_ofIntCore _ (by nlinarith [hi0val]) (by rw [hb63]; nlinarith [hi0val])
      (by rw [hb63]; nlinarith [hi0val])]
    rw [hi0val]
  congr 1
  apply propext
  show ((Aeneas.Std.IScalar.ofIntCore (i0.val * i0.val)
      ⟨by rw [hb63]; nlinarith [hi0val], by rw [hb63]; nlinarith [hi0val]⟩ : Std.I64).val
        ≤ n.val) ↔ ((m.val + 1) * (m.val + 1) ≤ n.val)
  rw [hi1val]

/-- The match after one body step, in either form. -/
theorem match_step (n : Std.I64) (m : ControlFlow Std.I64 Std.I64) :
    (match m with
      | ControlFlow.cont x => bulb_switch_loop n x
      | ControlFlow.done x => ok x) =
    (match m with
      | ControlFlow.cont x => Aeneas.Std.loop (fun r1 => bulb_switch_loop.body n r1) x
      | ControlFlow.done x => ok x) := by
  cases m <;> rfl

/-- The fixpoint (one-step unfolding) equation for `bulb_switch_loop`. -/
theorem loop_fix (n m : Std.I64) :
    bulb_switch_loop n m = (do
      let r' ← bulb_switch_loop.body n m
      match r' with
        | ControlFlow.cont x => bulb_switch_loop n x
        | ControlFlow.done x => ok x) := by
  have hfun : (fun m : ControlFlow Std.I64 Std.I64 =>
        match m with
          | ControlFlow.cont x => bulb_switch_loop n x
          | ControlFlow.done x => ok x) =
      (fun m : ControlFlow Std.I64 Std.I64 =>
        match m with
          | ControlFlow.cont x => Aeneas.Std.loop (fun r1 => bulb_switch_loop.body n r1) x
          | ControlFlow.done x => ok x) := funext fun m => match_step n m
  rw [bulb_switch_loop.eq_1]
  refine (Aeneas.Std.loop.eq_1 (fun r1 => bulb_switch_loop.body n r1) m).trans ?_
  rw [hfun]
  congr 1
  funext m
  cases m <;> rfl

/-- Any `I64` value is below `2^63`. -/
theorem i64_val_lt (x : Std.I64) : x.val < 2 ^ 63 := by
  have hb64 : Std.IScalarTy.numBits Std.IScalarTy.I64 = 64 := rfl
  show x.bv.toInt < 2 ^ 63
  have := BitVec.toInt_lt (w := 64) (x := x.bv)
  simpa [hb64] using this

/-- Characterization of the loop: starting from `m` with `m² ≤ n` and `n ≤ 10^9`,
    it terminates at some `k` with `k² ≤ n < (k+1)²`. -/
theorem char (n : Std.I64) (hn_ub : n.val ≤ 1000000000) :
    ∀ (d : ℕ) (m k : Std.I64), (n.val - m.val).toNat = d →
      0 ≤ m.val → m.val * m.val ≤ n.val →
      bulb_switch_loop n m = ok k →
      k.val * k.val ≤ n.val ∧ n.val < (k.val + 1) * (k.val + 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m k hd hm0 hmm hloop
    have hbound : m.val < 2 ^ 62 := by
      nlinarith [hmm, hn_ub, sq_nonneg m.val]
    have hreg : (m.val + 1) * (m.val + 1) < 2 ^ 63 := by
      nlinarith [hmm, hn_ub, hm0]
    rw [loop_fix n m, body_step n m hm0 hbound hreg] at hloop
    by_cases hcond : (m.val + 1) * (m.val + 1) ≤ n.val
    · rw [if_pos hcond, Aeneas.Std.bind_ok] at hloop
      set c : Std.I64 := Aeneas.Std.IScalar.ofIntCore (m.val + 1)
        ⟨by norm_num; omega, by norm_num; omega⟩ with hcdef
      have hcval : c.val = m.val + 1 := by
        rw [hcdef]; exact val_ofIntCore _ (by omega)
          (by norm_num; omega) (by norm_num; omega)
      have hloop' : bulb_switch_loop n c = ok k := hloop
      have hcle : c.val ≤ n.val := by
        rw [hcval]
        nlinarith [hcond, hm0]
      have hgap : (n.val - c.val).toNat < d := by
        rw [← hd, hcval]; omega
      have hmm' : c.val * c.val ≤ n.val := by rw [hcval]; exact hcond
      have hc0 : (0 : ℤ) ≤ c.val := by rw [hcval]; omega
      exact ih ((n.val - c.val).toNat) hgap c k rfl hc0 hmm' hloop'
    · rw [if_neg hcond, Aeneas.Std.bind_ok] at hloop
      have hloop' : (ok m : Result Std.I64) = ok k := hloop
      have hkeq : k = m := by
        have := congrArg (fun x => x) hloop'
        simpa using this.symm
      subst hkeq
      refine ⟨hmm, ?_⟩
      push_neg at hcond
      exact hcond

end Aegis.BulbSwitch.Reasoning

end -- Aegis.BulbSwitch.Reasoning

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
  by_cases hle : n ≤ 0#i64
  · -- n ≤ 0, combined with 0 ≤ n gives n = 0; result is 0
    rw [bulb_switch, if_pos hle] at hr
    have hr0 : r = (0#i64 : Std.I64) := by
      have := congrArg (fun x => x) hr
      simpa using this.symm
    subst hr0
    -- n.val = 0
    have hn0 : n.val = 0 := le_antisymm (by simpa using hle) hn
    simp [hn0]
  · -- n > 0
    rw [bulb_switch, if_neg hle] at hr
    have hmm : (0#i64 : Std.I64).val * (0#i64 : Std.I64).val ≤ n.val := by simp [hn]
    have := Aegis.BulbSwitch.Reasoning.char n hn_ub
      ((n.val - (0#i64 : Std.I64).val).toNat) (0#i64 : Std.I64) r rfl (by simp) hmm hr
    exact this.2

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
