import Aegis.IsFascinating.Code.Funs

/-
Proof of `spec_2` (check-if-the-number-is-fascinating).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsFascinating.Dev.FascinatingOps

/-!
# Reduction lemmas for the `Aeneas.Std.I64` result monad

Each arithmetic / control operation on the compiled `Result` monad reduces to
`ok (ofIntCore v _)` when the operands satisfy the obvious range conditions.
These lemmas let us unfold the monadic computation step by step.
-/

open Aeneas Aeneas.Std Result
open Aeneas ControlFlow
open Aegis.IsFascinating

namespace Aegis.IsFascinating.Ops

theorem bv_eq_zero_of_val_eq_zero (c : Std.I64) (h : c.val = 0) : c.bv = 0 := by
  apply (BitVec.toNat_inj (x := c.bv) (y := 0)).mp
  show c.bv.toNat = 0
  have hto : c.bv.toInt = 0 := h
  rw [BitVec.toInt_eq_toNat_bmod] at hto
  have hlt : c.bv.toNat < 2 ^ 64 := BitVec.toNat_lt_twoPow_of_le (by norm_num)
  have hpos : (0 : ℤ) < (2 : ℤ) ^ 64 := by positivity
  rw [Int.bmod_eq_iff (by positivity)] at hto
  have hdvd := hto.2.2
  have hdvd2 : ((2 : ℤ) ^ 64) ∣ (c.bv.toNat : ℤ) := by simpa using hdvd
  have hnat : (2 ^ 64 : Nat) ∣ c.bv.toNat := by exact_mod_cast hdvd2
  exact Nat.eq_zero_of_dvd_of_lt hnat hlt

theorem bv_ne_zero_of_val_ne (c : Std.I64) (h : c.val ≠ 0) : (c.bv != 0) = true := by
  have : c.bv ≠ 0 := by
    intro hc
    apply h
    rw [show c.val = c.bv.toInt from rfl, hc]
    exact BitVec.toInt_zero
  simpa using this

/-- `tryMk` of a value that passes the 64-bit signed bounds is `ok (ofIntCore v _)`. -/
theorem tryMk_of_bounds (v : ℤ) (h : IScalar.check_bounds Std.IScalarTy.I64 v = true) :
    IScalar.tryMk Std.IScalarTy.I64 v = ok (IScalar.ofIntCore v (by
      have : (-2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ v ∧ v < 2 ^ (Std.IScalarTy.I64.numBits - 1)) := by
        simpa [IScalar.check_bounds] using h
      exact this)) := by
  show Result.ofOption (IScalar.tryMkOpt Std.IScalarTy.I64 v) Error.integerOverflow = _
  unfold IScalar.tryMkOpt
  rw [dif_pos h]; rfl

/-- Range conditions imply the 64-bit signed bounds check passes. -/
theorem bounds_check (v : ℤ) (h0 : 0 ≤ v) (h1 : v < 2 ^ 63) :
    IScalar.check_bounds Std.IScalarTy.I64 v = true := by
  unfold IScalar.check_bounds
  rw [decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · have hb : Std.IScalarTy.I64.numBits = 64 := rfl
    rw [hb]; norm_num; omega
  · have hb : Std.IScalarTy.I64.numBits = 64 := rfl
    rw [hb]; norm_num; omega

/-- Multiplication reduces to `ok` for nonnegative, in-range products. -/
theorem mul_reduction (a c : Std.I64)
    (h0 : 0 ≤ a.val * c.val) (h1 : a.val * c.val < 2 ^ 63) :
    (a * c : Result Std.I64)
      = ok (IScalar.ofIntCore (a.val * c.val) (by
          have := bounds_check _ h0 h1
          simpa [IScalar.check_bounds] using this)) := by
  show IScalar.mul a c = _
  show IScalar.tryMk Std.IScalarTy.I64 (a.val * c.val) = _
  exact tryMk_of_bounds _ (bounds_check _ h0 h1)

/-- Addition reduces to `ok` for nonnegative, in-range sums. -/
theorem add_reduction (a c : Std.I64)
    (h0 : 0 ≤ a.val + c.val) (h1 : a.val + c.val < 2 ^ 63) :
    (a + c : Result Std.I64)
      = ok (IScalar.ofIntCore (a.val + c.val) (by
          have := bounds_check _ h0 h1
          simpa [IScalar.check_bounds] using this)) := by
  show IScalar.add a c = _
  show IScalar.tryMk Std.IScalarTy.I64 (a.val + c.val) = _
  exact tryMk_of_bounds _ (bounds_check _ h0 h1)

/-- Signed division reduces to `ok` when the divisor is nonzero, no overflow,
    and the quotient is nonnegative and in range. -/
theorem div_reduction (x c : Std.I64) (hc : c.val ≠ 0)
    (hx : x.val ≠ -2 ^ 63) (hc1 : c.val ≠ -1)
    (h0 : 0 ≤ x.val.tdiv c.val) (h1 : x.val.tdiv c.val < 2 ^ 63) :
    (x / c : Result Std.I64)
      = ok (IScalar.ofIntCore (x.val.tdiv c.val) (by
          have := bounds_check _ h0 h1
          simpa [IScalar.check_bounds] using this)) := by
  show IScalar.div x c = _
  unfold IScalar.div
  have hcZ : (c.bv != 0) = true := bv_ne_zero_of_val_ne c hc
  split
  · rename_i hne
    -- inner condition
    split
    · rename_i hin
      -- hin : ¬(decide ... && decide ...) = true, after double-negation the actual cond
      congr 1
      apply IScalar.val_eq_imp
      show (x.bv.sdiv c.bv).toInt = _
      rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inl ?_)]
      · show x.val.tdiv c.val = _
        exact (IScalar.ofInt_val_eq _).symm
      · intro hcontra
        apply hx
        have hm : (BitVec.intMin 64).toInt = (-2 : ℤ) ^ 63 := by decide
        have key : x.val = (BitVec.intMin 64).toInt := by
          show x.bv.toInt = _
          rw [hcontra]
        rw [key, hm]; norm_num
    · rename_i hbad
      -- inner condition was true: overflow case, contradiction needed
      simp only [decide_eq_true_eq, Bool.and_eq_true, not_not] at hbad
      exact absurd hbad.2 hc1
  · rename_i hz
    exact absurd hcZ (fun h => by simp_all)

/-- Signed remainder reduces to `ok` when the divisor is nonzero and the
    remainder is nonnegative and in range. -/
theorem mod_reduction (x c : Std.I64) (hc : c.val ≠ 0)
    (h0 : 0 ≤ x.val.tmod c.val) (h1 : x.val.tmod c.val < 2 ^ 63) :
    (x % c : Result Std.I64)
      = ok (IScalar.ofIntCore (x.val.tmod c.val) (by
          have := bounds_check _ h0 h1
          simpa [IScalar.check_bounds] using this)) := by
  show IScalar.rem x c = _
  unfold IScalar.rem
  have hcZ : (c.bv != 0) = true := bv_ne_zero_of_val_ne c hc
  split
  · congr 1
    apply IScalar.val_eq_imp
    show (x.bv.srem c.bv).toInt = _
    rw [BitVec.toInt_srem]
    show x.val.tmod c.val = _
    exact (IScalar.ofInt_val_eq _).symm
  · rename_i hz
    exact absurd hcZ (fun h => by simp_all)

end Aegis.IsFascinating.Ops

end -- Aegis.IsFascinating.Dev.FascinatingOps

section -- inlined from Aegis.IsFascinating.Dev.Termination

/-!
# Termination of the `is_fascinating` computation

The compiled function uses `Aeneas.Std.loop` (a well-founded fixpoint).  We
reprove the unfolding equation and establish, by strong induction on an
appropriate measure, that every loop terminates with an `ok` result.
-/

open Aeneas Aeneas.Std Result
open Aeneas ControlFlow
open Aegis.IsFascinating
open Aegis.IsFascinating.Ops

namespace Aegis.IsFascinating.Termination

/-- Unfolding equation for a `loop`. -/
theorem loop_eq {α β : Type} (B : α → Result (ControlFlow α β)) (y : α) :
    @Aeneas.Std.loop α β B y =
      Std.bind (B y) (fun r => match r with
        | cont x => @Aeneas.Std.loop α β B x
        | done x => ok x) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-- The inner bit-loop always terminates with an `ok` result, provided the
    invariant `bit.val = 2 ^ k.val`, `0 ≤ k.val`, `k.val ≤ d.val`, `d.val ≤ 9`
    holds, which keeps all doubling steps in range. -/
theorem add_digits_loop0_loop0_term (d bit k : Std.I64)
    (hbit : bit.val = (2 : ℤ) ^ k.val.toNat) (hk0 : 0 ≤ k.val) (hkd : k.val ≤ d.val)
    (hd9 : d.val ≤ 9) :
    ∃ r : Std.I64, add_digits_loop0_loop0 d bit k = ok r := by
  -- strong induction on the measure `d.val - k.val` (as a `Nat`)
  generalize hm : (d.val - k.val).toNat = m
  induction m using Nat.strong_induction_on generalizing d bit k with
  | _ m ih =>
    subst hm
    set B : (Std.I64 × Std.I64) → Result (ControlFlow (Std.I64 × Std.I64) Std.I64) :=
      fun x => match x with
        | (bit1, k1) => add_digits_loop0_loop0.body d bit1 k1 with hB
    have hloop : add_digits_loop0_loop0 d bit k = @Aeneas.Std.loop _ _ B (bit, k) := rfl
    rw [hloop, loop_eq]
    -- now case on the body
    simp only [hB]
    by_cases hkd : k < d
    · -- recursive case: measure decreases
      have hkdl : k.val < d.val := hkd
      have hk9 : k.val ≤ 9 := le_trans (le_of_lt hkdl) hd9
      have hkt : k.val.toNat ≤ 9 := by omega
      -- bounds for bit * 2
      have hb0 : (0 : ℤ) ≤ bit.val * 2 := by
        rw [hbit]; positivity
      have hb1 : bit.val * 2 < 2 ^ 63 := by
        rw [hbit]
        calc (2 : ℤ) ^ k.val.toNat * 2 = 2 ^ (k.val.toNat + 1) := by ring
          _ ≤ 2 ^ 10 := by
              apply pow_le_pow_right₀ (by norm_num)
              omega
          _ < 2 ^ 63 := by norm_num
      -- bounds for k + 1
      have ha0 : (0 : ℤ) ≤ k.val + 1 := by omega
      have ha1 : k.val + 1 < 2 ^ 63 := by
        omega
      -- reduce the two monadic steps
      have hmul : (bit * (2#i64) : Result Std.I64)
          = ok (IScalar.ofIntCore (bit.val * 2) (by
              have := bounds_check _ hb0 hb1
              simpa [IScalar.check_bounds] using this)) :=
        mul_reduction bit (2#i64) hb0 hb1
      have hadd : (k + (1#i64) : Result Std.I64)
          = ok (IScalar.ofIntCore (k.val + 1) (by
              have := bounds_check _ ha0 ha1
              simpa [IScalar.check_bounds] using this)) :=
        add_reduction k (1#i64) ha0 ha1
      simp only [add_digits_loop0_loop0.body, if_pos hkd]
      -- compute the bind over the two successful steps
      have key :
          (do
            let bit1 ← bit * (2#i64)
            let k1 ← k + (1#i64)
            ok (cont (bit1, k1)) : Result (ControlFlow (Std.I64 × Std.I64) Std.I64))
          = ok (cont (IScalar.ofIntCore (bit.val * 2) (by
              have := bounds_check _ hb0 hb1
              simpa [IScalar.check_bounds] using this),
              IScalar.ofIntCore (k.val + 1) (by
              have := bounds_check _ ha0 ha1
              simpa [IScalar.check_bounds] using this))) := by
        rw [show (bit * (2#i64) : Result Std.I64) = _ from hmul]
        rw [Std.pure_bind]
        rw [show (k + (1#i64) : Result Std.I64) = _ from hadd]
        rw [Std.pure_bind]
      rw [key]
      -- now we are back in the loop with the doubled bit and k+1
      set bv2 : Std.I64 := IScalar.ofIntCore (bit.val * 2) (by
        have := bounds_check _ hb0 hb1
        simpa [IScalar.check_bounds] using this) with hbv2
      set kv1 : Std.I64 := IScalar.ofIntCore (k.val + 1) (by
        have := bounds_check _ ha0 ha1
        simpa [IScalar.check_bounds] using this) with hkv1
      have bv2val : bv2.val = bit.val * 2 := IScalar.ofInt_val_eq _
      have kv1val : kv1.val = k.val + 1 := IScalar.ofInt_val_eq _
      have hmeas : (d.val - kv1.val).toNat < (d.val - k.val).toNat := by
        rw [kv1val]; omega
      -- the new bit invariant
      have hbit2 : bv2.val = (2 : ℤ) ^ kv1.val.toNat := by
        rw [bv2val, kv1val, hbit]
        have hkt' : (k.val + 1).toNat = k.val.toNat + 1 := by omega
        rw [hkt', pow_succ]
      obtain ⟨r, hr⟩ := ih _ hmeas d bv2 kv1 hbit2 (by omega) (by rw [kv1val]; omega) hd9 rfl
      refine ⟨r, ?_⟩
      show Std.bind (ok (cont (bv2, kv1))) _ = ok r
      rw [Std.pure_bind]
      exact hr
    · -- terminal case
      refine ⟨bit, ?_⟩
      show Std.bind (add_digits_loop0_loop0.body d bit k) _ = ok bit
      simp only [add_digits_loop0_loop0.body, if_neg hkd, Std.pure_bind]

/-- The outer digit-loop terminates with an `ok` result for every `x`. -/
theorem add_digits_loop0_term (x bits : Std.I64) :
    ∃ r : Std.I64, add_digits_loop0 x bits = ok r := by
  -- strong induction on `x.val.toNat`
  generalize hm : x.val.toNat = m
  induction m using Nat.strong_induction_on generalizing x bits with
  | _ m ih =>
    subst hm
    set B : (Std.I64 × Std.I64) → Result (ControlFlow (Std.I64 × Std.I64) Std.I64) :=
      fun y => match y with
        | (x1, bits1) => add_digits_loop0.body x1 bits1 with hB
    have hloop : add_digits_loop0 x bits = @Aeneas.Std.loop _ _ B (x, bits) := rfl
    rw [hloop, loop_eq]
    simp only [hB]
    by_cases hx0 : x > (0#i64)
    · -- x > 0: do one iteration then recurse on x / 10
      have hxpos : 0 < x.val := hx0
      have hxne : x.val ≠ -2 ^ 63 := by omega
      -- bounds for x % 10
      have hmod_nn : 0 ≤ x.val.tmod (10:ℤ) := Int.tmod_nonneg (10:ℤ) hxpos.le
      have hmod_lt : x.val.tmod (10:ℤ) < 2 ^ 63 := by
        have hlt := Int.tmod_lt_of_pos x.val (b := (10:ℤ)) (by norm_num)
        have h10 : (10:ℤ) < 2 ^ 63 := by norm_num
        omega
      have hmod_lt10 : x.val.tmod (10:ℤ) < 10 := Int.tmod_lt_of_pos x.val (by norm_num)
      -- bounds for x / 10
      have hdiv_nn : 0 ≤ x.val.tdiv (10:ℤ) :=
        Int.tdiv_nonneg hxpos.le (by norm_num)
      have hxlt : x.val < 2 ^ 63 := by
        have h2 := BitVec.two_mul_toInt_lt (x := x.bv)
        have hval : x.val = x.bv.toInt := rfl
        rw [hval]
        have : (2:ℤ) * x.bv.toInt < 2 ^ 64 := h2
        have h64 : (2:ℤ) ^ 64 = 2 * 2 ^ 63 := by norm_num
        rw [h64] at this
        omega
      have hdiv_lt : x.val.tdiv (10:ℤ) < 2 ^ 63 := by
        have hle := Int.tdiv_le_self (b := (10:ℤ)) hxpos.le
        omega
      have hdiv_lt_x : x.val.tdiv (10:ℤ) < x.val := by
        have hmul := Int.mul_tdiv_self_le (x := x.val) (k := (10:ℤ)) hxpos.le
        omega
      -- reduce x % 10
      have hmod : (x % (10#i64) : Result Std.I64)
          = ok (IScalar.ofIntCore (x.val.tmod (10:ℤ)) (by
              have := bounds_check (x.val.tmod (10:ℤ)) hmod_nn hmod_lt
              simpa [IScalar.check_bounds] using this)) :=
        mod_reduction x (10#i64)
          (by show (10#i64).val ≠ 0; show (10:ℤ) ≠ 0; decide)
          hmod_nn hmod_lt
      -- reduce x / 10
      have hdiv : (x / (10#i64) : Result Std.I64)
          = ok (IScalar.ofIntCore (x.val.tdiv (10:ℤ)) (by
              have := bounds_check (x.val.tdiv (10:ℤ)) hdiv_nn hdiv_lt
              simpa [IScalar.check_bounds] using this)) :=
        div_reduction x (10#i64)
          (by show (10#i64).val ≠ 0; show (10:ℤ) ≠ 0; decide)
          hxne (by show (10#i64).val ≠ -1; show (10:ℤ) ≠ -1; decide)
          hdiv_nn hdiv_lt
      -- name the digit value
      set d : Std.I64 := IScalar.ofIntCore (x.val.tmod (10:ℤ)) (by
          have := bounds_check (x.val.tmod (10:ℤ)) hmod_nn hmod_lt
          simpa [IScalar.check_bounds] using this) with hd
      have hdval : d.val = x.val.tmod (10:ℤ) := IScalar.ofInt_val_eq _
      have hd09 : d.val ≤ 9 := by rw [hdval]; omega
      have hdnn' : 0 ≤ d.val := by rw [hdval]; exact hmod_nn
      have hdnn : 0 ≤ d.val := by rw [hdval]; exact hmod_nn
      -- reduce the inner loop call add_digits_loop0_loop0 d 1 0
      obtain ⟨bit, hbit⟩ := add_digits_loop0_loop0_term d (1#i64) (0#i64)
        (by norm_num) (by norm_num) (by simpa using hdnn) hd09
      simp only [add_digits_loop0.body, if_pos hx0]
      -- bind over d reduction
      rw [hmod]
      rw [Std.pure_bind]
      by_cases hdz : d = (0#i64)
      · -- digit is zero: done (-1)
        refine ⟨((-1)#i64), ?_⟩
        rw [if_pos hdz]
        simp only [Std.pure_bind]
      · -- digit nonzero: inner loop, then bitwise, then recurse
        rw [if_neg hdz]
        -- reduce inner loop bind
        rw [hbit]
        rw [Std.pure_bind]
        -- reduce lift (bits &&& bit)
        rw [show (lift (bits &&& bit) : Result Std.I64) = ok (bits &&& bit) from rfl]
        rw [Std.pure_bind]
        -- case on i != 0
        by_cases hiz : (bits &&& bit) = (0#i64)
        · -- i = 0: condition false, continue
          rw [if_neg (by rw [hiz]; decide)]
          rw [show (lift (bits ||| bit) : Result Std.I64) = ok (bits ||| bit) from rfl]
          rw [Std.pure_bind]
          rw [hdiv]
          rw [Std.pure_bind]
          -- recurse on x1 = x / 10
          set x1 : Std.I64 := IScalar.ofIntCore (x.val.tdiv (10:ℤ)) (by
              have := bounds_check (x.val.tdiv (10:ℤ)) hdiv_nn hdiv_lt
              simpa [IScalar.check_bounds] using this) with hx1
          have hx1val : x1.val = x.val.tdiv (10:ℤ) := IScalar.ofInt_val_eq _
          have hmeas : x1.val.toNat < x.val.toNat := by
            rw [hx1val]; omega
          obtain ⟨r, hr⟩ := ih _ hmeas x1 (bits ||| bit) rfl
          refine ⟨r, ?_⟩
          show Std.bind (ok (cont (x1, bits ||| bit))) _ = ok r
          rw [Std.pure_bind]
          exact hr
        · -- i != 0: condition true, done (-1)
          refine ⟨((-1)#i64), ?_⟩
          rw [if_pos (by simp [hiz])]
          simp only [Std.pure_bind]
    · -- x ≤ 0: terminate immediately
      refine ⟨bits, ?_⟩
      show Std.bind (add_digits_loop0.body x bits) _ = ok bits
      simp only [add_digits_loop0.body]
      rw [if_neg hx0, Std.pure_bind]

/-- The digit-loop wrapper terminates with an `ok` result for every `x`. -/
theorem add_digits_term (x bits : Std.I64) :
    ∃ r : Std.I64, add_digits x bits = ok r :=
  add_digits_loop0_term x bits

/-- The top-level `is_fascinating` computation terminates with an `ok` result
    for inputs `n` with `0 < n.val ≤ 999` (so the doubling/tripling steps stay
    in range and never overflow). -/
theorem is_fascinating_term (n : Std.I64) (hlo : 0 < n.val) (hhi : n.val ≤ 999) :
    ∃ r : Bool, is_fascinating n = ok r := by
  have h2val : (2#i64).val = 2 := by decide
  have h3val : (3#i64).val = 3 := by decide
  -- the two monadic products reduce to `ok` of concrete values
  obtain ⟨v2, hv2⟩ : ∃ v, (2#i64 * n : Result Std.I64) = ok v :=
    ⟨_, mul_reduction (2#i64) n
      (by rw [h2val]; positivity)
      (by rw [h2val]; have hb : (2:ℤ) * n.val ≤ 2 * 999 := by omega
          have h63 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
          rw [h63]; omega)⟩
  obtain ⟨v3, hv3⟩ : ∃ v, (3#i64 * n : Result Std.I64) = ok v :=
    ⟨_, mul_reduction (3#i64) n
      (by rw [h3val]; positivity)
      (by rw [h3val]; have hb : (3:ℤ) * n.val ≤ 3 * 999 := by omega
          have h63 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
          rw [h63]; omega)⟩
  -- reduce each add_digits call to ok of some value, then case-split on conditions
  obtain ⟨s, hs⟩ := add_digits_term n (0#i64)
  obtain ⟨s1, hs1⟩ := add_digits_term v2 s
  obtain ⟨s2, hs2⟩ := add_digits_term v3 s1
  have hbody : is_fascinating n =
      (do
        let seen ← add_digits n (0#i64)
        if seen = (-1)#i64
        then ok false
        else
          let i ← (2#i64 * n : Result Std.I64)
          let seen1 ← add_digits i seen
          if seen1 = (-1)#i64
          then ok false
          else
            let i1 ← (3#i64 * n : Result Std.I64)
            let seen2 ← add_digits i1 seen1
            if seen2 = (-1)#i64
            then ok false
            else ok (seen2 = 1022#i64) : Result Bool) := rfl
  rw [hbody, hs]
  by_cases hc0 : s = ((-1)#i64)
  · refine ⟨false, ?_⟩
    simp only [Std.pure_bind, if_pos hc0]
  · simp only [Std.pure_bind, if_neg hc0]
    rw [hv2, Std.pure_bind, hs1]
    by_cases hc1 : s1 = ((-1)#i64)
    · refine ⟨false, ?_⟩
      simp only [Std.pure_bind, if_pos hc1]
    · simp only [Std.pure_bind, if_neg hc1]
      rw [hv3, Std.pure_bind, hs2]
      by_cases hc2 : s2 = ((-1)#i64)
      · refine ⟨false, ?_⟩
        simp only [Std.pure_bind, if_pos hc2]
      · refine ⟨decide (s2 = 1022#i64), ?_⟩
        simp only [Std.pure_bind, if_neg hc2]

end Aegis.IsFascinating.Termination

end -- Aegis.IsFascinating.Dev.Termination

/-!
# Specifications of `Aegis.IsFascinating.is_fascinating`

LeetCode problem `check-if-the-number-is-fascinating`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.IsFascinating (is_fascinating)

namespace AegisSpec.IsFascinating

def decDigitsRev (m : Nat) : List Nat :=
  if h : m = 0 then [] else (m % 10) :: decDigitsRev (m / 10)
termination_by m
decreasing_by
  have hpos : 0 < m := Nat.pos_of_ne_zero h
  omega

def decDigits (m : Nat) : List Nat := (decDigitsRev m).reverse

def fascinatingString (n : Nat) : List Nat :=
  decDigits n ++ decDigits (2 * n) ++ decDigits (3 * n)

def digitSet (m : Nat) : Finset Nat := (decDigits m).toFinset

/-- Whenever the function returns a result r, let S(n) be the decimal string obtained by writing n, then 2*n, then 3*n in base 10 without leading zeros. Then r = true if and only if len(S(n)) = 9, S(n) contains no digit '0', and for every d in {1,2,...,9}, the digit d occurs exactly once in S(n); otherwise r = false.
  Preconditions: n is a value of type Std.I64 with 100 <= n <= 999. -/
theorem spec_1 (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999) :
    ∀ r, is_fascinating n = ok r →
      (r = true ↔
        (fascinatingString n.val.toNat).length = 9 ∧
        (∀ d, d ∈ fascinatingString n.val.toNat → d ≠ 0) ∧
        (∀ d, 1 ≤ d → d ≤ 9 → (fascinatingString n.val.toNat).count d = 1)) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999), ∀ r, is_fascinating n = ok r →
      (r = true ↔
        (fascinatingString n.val.toNat).length = 9 ∧
        (∀ d, d ∈ fascinatingString n.val.toNat → d ≠ 0) ∧
        (∀ d, 1 ≤ d → d ≤ 9 → (fascinatingString n.val.toNat).count d = 1))) := by
  sorry

/-- For every n with 100 <= n <= 999, the function returns some result r of type Bool; it does not fail, panic, or overflow.
  Preconditions: n is a value of type Std.I64 with 100 <= n <= 999. -/
theorem spec_2 (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999) :
    ∃ r : Bool, is_fascinating n = ok r :=
  Aegis.IsFascinating.Termination.is_fascinating_term n (by omega) hhi

theorem spec_2_neg :
    ¬ (∀ (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999), ∃ r : Bool, is_fascinating n = ok r) := by
  sorry

/-- Whenever the function returns a result r, r = false.
  Preconditions: n is a value of type Std.I64 with 334 <= n <= 999. -/
theorem spec_3 (n : Std.I64) (hlo : 334 ≤ n.val) (hhi : n.val ≤ 999) :
    ∀ r, is_fascinating n = ok r → r = false := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (n : Std.I64) (hlo : 334 ≤ n.val) (hhi : n.val ≤ 999), ∀ r, is_fascinating n = ok r → r = false) := by
  sorry

/-- Whenever the function returns a result r, if r = true then the set of decimal digits appearing in n, the set appearing in 2*n, and the set appearing in 3*n are pairwise disjoint.
  Preconditions: n is a value of type Std.I64 with 100 <= n <= 999. -/
theorem spec_4 (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999) :
    ∀ r, is_fascinating n = ok r → r = true →
      (Disjoint (digitSet n.val.toNat) (digitSet (2 * n.val.toNat)) ∧
       Disjoint (digitSet n.val.toNat) (digitSet (3 * n.val.toNat)) ∧
       Disjoint (digitSet (2 * n.val.toNat)) (digitSet (3 * n.val.toNat))) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999), ∀ r, is_fascinating n = ok r → r = true →
      (Disjoint (digitSet n.val.toNat) (digitSet (2 * n.val.toNat)) ∧
       Disjoint (digitSet n.val.toNat) (digitSet (3 * n.val.toNat)) ∧
       Disjoint (digitSet (2 * n.val.toNat)) (digitSet (3 * n.val.toNat)))) := by
  sorry

/-- Whenever the function returns a result r, r = true.
  Preconditions: n = 192. -/
theorem spec_5 (n : Std.I64) (hn : n.val = 192) :
    ∀ r, is_fascinating n = ok r → r = true := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (n : Std.I64) (hn : n.val = 192), ∀ r, is_fascinating n = ok r → r = true) := by
  sorry

/-- Whenever the function returns a result r, if r = true then the sum of all decimal digits in S(n) is 45.
  Preconditions: n is a value of type Std.I64 with 100 <= n <= 999. -/
theorem spec_6 (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999) :
    ∀ r, is_fascinating n = ok r → r = true →
      (fascinatingString n.val.toNat).sum = 45 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999), ∀ r, is_fascinating n = ok r → r = true →
      (fascinatingString n.val.toNat).sum = 45) := by
  sorry

/-- Whenever the function returns a result r, if r = true then n is one of 192, 219, 273, or 327.
  Preconditions: n is a value of type Std.I64 with 100 <= n <= 999. -/
theorem spec_7 (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999) :
    ∀ r, is_fascinating n = ok r → r = true →
      (n.val = 192 ∨ n.val = 219 ∨ n.val = 273 ∨ n.val = 327) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999), ∀ r, is_fascinating n = ok r → r = true →
      (n.val = 192 ∨ n.val = 219 ∨ n.val = 273 ∨ n.val = 327)) := by
  sorry

end AegisSpec.IsFascinating
