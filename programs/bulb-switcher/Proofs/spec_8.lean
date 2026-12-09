import Aegis.BulbSwitch.Code.Funs
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-
Proof of `spec_8` (bulb-switcher).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BulbSwitch.BulbSwitchProofs

/-!
# Equation lemmas for `bulb_switch_loop`

These reduce the Aeneas-effect loop body to ordinary `if`/reduction form,
allowing us to reason that `bulb_switch` computes the integer square root.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace Aegis.BulbSwitch

/-- Range hypothesis for `I64`. -/
abbrev I64Range (x : ℤ) : Prop :=
  -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)

/-- `tryMk` of an in-range integer is `ok` of the core value. -/
theorem tryMk_eq_ok (x : ℤ) (h : I64Range x) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x =
      ok (Aeneas.Std.I64.ofIntCore x h) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  simp only [Aeneas.Std.IScalar.check_bounds]
  rw [dif_pos (decide_eq_true_eq.mpr h)]
  rfl

/-- The scalar literal `1#i64` has integer value `1`. -/
theorem coe_one : ((1#i64 : IScalar IScalarTy.I64) : ℤ) = 1 := rfl

/-- The monadic add reduces to `tryMk`. -/
theorem add_eq_tryMk (r : Std.I64) :
    (r + 1#i64 : Result (IScalar IScalarTy.I64)) =
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (r.val + 1) := by
  show Aeneas.Std.IScalar.add r (1#i64) = _
  unfold Aeneas.Std.IScalar.add
  congr 1

/-- The monadic mul reduces to `tryMk`. -/
theorem mul_eq_tryMk (i : Std.I64) :
    (i * i : Result (IScalar IScalarTy.I64)) =
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (i.val * i.val) := by
  show Aeneas.Std.IScalar.mul i i = _
  unfold Aeneas.Std.IScalar.mul
  congr 1

/-- Value of `ofIntCore`. -/
theorem ofIntCore_val (x : ℤ) (h : I64Range x) :
    (Aeneas.Std.I64.ofIntCore x h).val = x := I64.ofInt_val_eq h

/-- Range of `r.val + 1` when `0 ≤ r.val` and the value is small. -/
theorem range_succ (r : Std.I64) (hr : 0 ≤ r.val)
    (hsq : (r.val + 1) * (r.val + 1) ≤ 2 ^ 62) :
    I64Range (r.val + 1) := by
  constructor
  · have : (0 : ℤ) ≤ r.val + 1 := by omega
    have hb : -2 ^ (IScalarTy.I64.numBits - 1) = -2 ^ 63 := by decide
    rw [hb]; nlinarith
  · have hb : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 := by decide
    rw [hb]; nlinarith

/-- Range of `(r.val+1)*(r.val+1)` when the value is small. -/
theorem range_sq (r : Std.I64) (hsq : (r.val + 1) * (r.val + 1) ≤ 2 ^ 62) :
    I64Range ((r.val + 1) * (r.val + 1)) := by
  constructor
  · have hb : -2 ^ (IScalarTy.I64.numBits - 1) = -2 ^ 63 := by decide
    rw [hb]; nlinarith
  · have hb : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 := by decide
    rw [hb]; nlinarith

/-- The loop body reduces to an ordinary `if` on computed integer values. -/
theorem body_reduce (n r : Std.I64) (hr : 0 ≤ r.val)
    (hsq : (r.val + 1) * (r.val + 1) ≤ 2 ^ 62) :
    bulb_switch_loop.body n r =
      (if ((Aeneas.Std.I64.ofIntCore ((r.val + 1) * (r.val + 1)) (range_sq r hsq)) : Std.I64) ≤ n
        then ok (cont (Aeneas.Std.I64.ofIntCore (r.val + 1) (range_succ r hr hsq)))
        else ok (done r)) := by
  show (r + 1#i64) >>= (fun i => (i * i) >>= fun i1 => if i1 ≤ n then ok (cont i) else ok (done r)) = _
  rw [add_eq_tryMk, tryMk_eq_ok _ (range_succ r hr hsq)]
  rw [bind_tc_ok]
  show (Aeneas.Std.I64.ofIntCore (r.val + 1) (range_succ r hr hsq) *
        Aeneas.Std.I64.ofIntCore (r.val + 1) (range_succ r hr hsq)) >>= _ = _
  rw [mul_eq_tryMk]
  simp only [ofIntCore_val]
  rw [tryMk_eq_ok _ (range_sq r hsq)]
  rw [bind_tc_ok]

/-- The integer square root value is in I64 range (given the size bound on `n`). -/
theorem range_sqrt (n : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000) :
    I64Range (Nat.sqrt n.val.toNat : ℤ) := by
  have hnn : (0 : ℤ) ≤ (Nat.sqrt n.val.toNat : ℤ) := by positivity
  have hle : (Nat.sqrt n.val.toNat : ℤ) * (Nat.sqrt n.val.toNat : ℤ) ≤ n.val := by
    have hsq := Nat.sqrt_le' n.val.toNat
    have h2 : (Nat.sqrt n.val.toNat : ℤ) * (Nat.sqrt n.val.toNat : ℤ) ≤ (n.val.toNat : ℤ) := by
      have : (Nat.sqrt n.val.toNat) ^ 2 ≤ n.val.toNat := hsq
      nlinarith [this]
    rwa [Int.toNat_of_nonneg hn] at h2
  constructor
  · have hb : -2 ^ (IScalarTy.I64.numBits - 1) = -2 ^ 63 := by decide
    rw [hb]
    have : (0 : ℤ) ≤ 2 ^ 63 := by positivity
    linarith
  · have hb : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 := by decide
    rw [hb]
    have hub : n.val ≤ 1000000000 := hn_ub
    nlinarith [hle, hub]

/-- `Nat.sqrt n ≤ sqrt bound`: square of the sqrt is ≤ n, and n < (sqrt+1)^2. -/
theorem sqrt_facts (n : Std.I64) (hn : 0 ≤ n.val) :
    (Nat.sqrt n.val.toNat : ℤ) * (Nat.sqrt n.val.toNat : ℤ) ≤ n.val ∧
      n.val < ((Nat.sqrt n.val.toNat : ℤ) + 1) * ((Nat.sqrt n.val.toNat : ℤ) + 1) := by
  constructor
  · have hsq := Nat.sqrt_le' n.val.toNat
    have : (Nat.sqrt n.val.toNat : ℤ) * (Nat.sqrt n.val.toNat : ℤ) ≤ (n.val.toNat : ℤ) := by
      have : (Nat.sqrt n.val.toNat) ^ 2 ≤ n.val.toNat := hsq
      nlinarith [this]
    rwa [Int.toNat_of_nonneg hn] at this
  · have hsq := Nat.lt_succ_sqrt' n.val.toNat
    have : (n.val.toNat : ℤ) < ((Nat.sqrt n.val.toNat : ℤ) + 1) * ((Nat.sqrt n.val.toNat : ℤ) + 1) := by
      have := hsq
      push_cast at this ⊢
      nlinarith [this]
    rwa [Int.toNat_of_nonneg hn] at this

/-- Size bound: for `n ≤ 10^9`, `Nat.sqrt n ≤ 31623`. -/
theorem sqrt_bound (n : Std.I64) (hn_ub : n.val ≤ 1000000000) :
    Nat.sqrt n.val.toNat ≤ 31623 := by
  have h : n.val.toNat ≤ 1000000000 := by omega
  have h1 : Nat.sqrt n.val.toNat ≤ Nat.sqrt 1000000000 := Nat.sqrt_le_sqrt h
  have h2 : Nat.sqrt 1000000000 < 31623 := by
    rw [Nat.sqrt_lt']
    norm_num
  omega

/-- The loop condition is equivalent to an integer inequality. -/
theorem cond_equiv (n r : Std.I64) (hsq : (r.val + 1) * (r.val + 1) ≤ 2 ^ 62) :
    ((Aeneas.Std.I64.ofIntCore ((r.val + 1) * (r.val + 1)) (range_sq r hsq)) : Std.I64) ≤ n
      ↔ (r.val + 1) * (r.val + 1) ≤ n.val := by
  rw [IScalar.le_equiv, ofIntCore_val]

/-- Continuation case: when `(r+1)^2 ≤ n`, the loop recurses with `r+1`. -/
theorem loop_step_cont (n r : Std.I64) (hr : 0 ≤ r.val)
    (hsq : (r.val + 1) * (r.val + 1) ≤ 2 ^ 62)
    (hcond : ((Aeneas.Std.I64.ofIntCore ((r.val + 1) * (r.val + 1)) (range_sq r hsq)) : Std.I64) ≤ n) :
    bulb_switch_loop n r =
      bulb_switch_loop n (Aeneas.Std.I64.ofIntCore (r.val + 1) (range_succ r hr hsq)) := by
  rw [bulb_switch_loop.eq_1, Aeneas.Std.loop.eq_1]
  show (bulb_switch_loop.body n r) >>= _ = _
  rw [body_reduce n r hr hsq, if_pos hcond, bind_tc_ok]
  rfl

/-- Done case: when `¬ (r+1)^2 ≤ n`, the loop terminates with `r`. -/
theorem loop_step_done (n r : Std.I64) (hr : 0 ≤ r.val)
    (hsq : (r.val + 1) * (r.val + 1) ≤ 2 ^ 62)
    (hcond : ¬ ((Aeneas.Std.I64.ofIntCore ((r.val + 1) * (r.val + 1)) (range_sq r hsq)) : Std.I64) ≤ n) :
    bulb_switch_loop n r = ok r := by
  rw [bulb_switch_loop.eq_1, Aeneas.Std.loop.eq_1]
  show (bulb_switch_loop.body n r) >>= _ = _
  rw [body_reduce n r hr hsq, if_neg hcond, bind_tc_ok]

/-- Main computation: the loop starting from any `0 ≤ r ≤ sqrt n` terminates at `sqrt n`. -/
theorem loop_computes_sqrt_aux (n : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000) :
    ∀ (m : ℕ) (r : Std.I64), 0 ≤ r.val → r.val + m = Nat.sqrt n.val.toNat →
      bulb_switch_loop n r =
        ok (Aeneas.Std.I64.ofIntCore (Nat.sqrt n.val.toNat : ℤ) (range_sqrt n hn hn_ub)) := by
      have hbf := sqrt_bound n hn_ub
      have hsf := sqrt_facts n hn
      have hbound : (31623 : ℤ) * (31623 : ℤ) ≤ 2 ^ 62 := by norm_num
      intro m
      induction m with
      | zero =>
        intro r hr hgap
        have hr_eq : r.val = (Nat.sqrt n.val.toNat : ℤ) := by omega
        have hsq : (r.val + 1) * (r.val + 1) ≤ 2 ^ 62 := by
          rw [hr_eq]
          have : (Nat.sqrt n.val.toNat : ℤ) + 1 ≤ 31624 := by
            have : (Nat.sqrt n.val.toNat : ℤ) ≤ 31623 := by exact_mod_cast hbf
            omega
          nlinarith [this]
        have hdone : ¬ ((Aeneas.Std.I64.ofIntCore ((r.val + 1) * (r.val + 1))
            (range_sq r hsq)) : Std.I64) ≤ n := by
          rw [cond_equiv n r hsq]
          rw [hr_eq]
          nlinarith [hsf.2]
        have heq : r = Aeneas.Std.I64.ofIntCore (Nat.sqrt n.val.toNat : ℤ)
            (range_sqrt n hn hn_ub) := by
          apply IScalar.val_eq_imp
          rw [ofIntCore_val]
          exact hr_eq
        calc bulb_switch_loop n r
            = ok r := loop_step_done n r hr hsq hdone
          _ = ok (Aeneas.Std.I64.ofIntCore (Nat.sqrt n.val.toNat : ℤ)
                (range_sqrt n hn hn_ub)) := by rw [← heq]
      | succ k ih =>
        intro r hr hgap
        have hlt : r.val < (Nat.sqrt n.val.toNat : ℤ) := by omega
        have hsucc_le : r.val + 1 ≤ (Nat.sqrt n.val.toNat : ℤ) := by omega
        have hsq : (r.val + 1) * (r.val + 1) ≤ 2 ^ 62 := by
          have h1 : (r.val + 1) * (r.val + 1) ≤ (Nat.sqrt n.val.toNat : ℤ) * (Nat.sqrt n.val.toNat : ℤ) := by
            nlinarith [hsucc_le, hr]
          nlinarith [hsf.1, hbound]
        have hcond : ((Aeneas.Std.I64.ofIntCore ((r.val + 1) * (r.val + 1)) (range_sq r hsq)) : Std.I64) ≤ n := by
          rw [cond_equiv n r hsq]
          nlinarith [hsf.1]
        have hrec := loop_step_cont n r hr hsq hcond
        have hr'_val : (Aeneas.Std.I64.ofIntCore (r.val + 1) (range_succ r hr hsq)).val = r.val + 1 :=
          ofIntCore_val _ _
        have hgap' : (Aeneas.Std.I64.ofIntCore (r.val + 1) (range_succ r hr hsq)).val + k
            = Nat.sqrt n.val.toNat := by
          rw [hr'_val]; omega
        rw [hrec, ih (Aeneas.Std.I64.ofIntCore (r.val + 1) (range_succ r hr hsq))
          (by rw [hr'_val]; omega) hgap']

/-- `bulb_switch` computes the integer square root for nonnegative inputs. -/
theorem bulb_switch_eq_sqrt (n : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000) :
    bulb_switch n =
      ok (Aeneas.Std.I64.ofIntCore (Nat.sqrt n.val.toNat : ℤ) (range_sqrt n hn hn_ub)) := by
  by_cases h0 : n.val = 0
  · have hle : n ≤ 0#i64 := by
      rw [IScalar.le_equiv]
      show n.val ≤ (0#i64).val
      rw [h0]; rfl
    rw [bulb_switch, if_pos hle]
    have hs : Nat.sqrt n.val.toNat = 0 := by simp [h0]
    have h00 : (0#i64 : Std.I64) = Aeneas.Std.I64.ofIntCore (Nat.sqrt n.val.toNat : ℤ)
        (range_sqrt n hn hn_ub) := by
      apply IScalar.val_eq_imp
      rw [ofIntCore_val, hs]
      rfl
    rw [← h00]
  · have hpos : 0 < n.val := lt_of_le_of_ne hn (Ne.symm h0)
    have hgt : ¬ (n ≤ 0#i64) := by
      intro hle
      rw [IScalar.le_equiv] at hle
      have hz : ((0#i64 : Std.I64)).val = 0 := rfl
      rw [hz] at hle
      omega
    rw [bulb_switch, if_neg hgt]
    have hz : ((0#i64 : Std.I64)).val = 0 := rfl
    exact loop_computes_sqrt_aux n hn hn_ub (Nat.sqrt n.val.toNat) (0#i64)
      (by rw [hz]) (by rw [hz]; ring)

/-! ### Divisor-count parity and perfect-square counting -/

/-- For positive `i`, the count of divisors in `Icc 1 i` equals `i.divisors.card`. -/
theorem divCount_eq (i : ℕ) (hi : i ≠ 0) :
    ((Finset.Icc 1 i).filter (fun d => d ∣ i)).card = i.divisors.card := by
  apply congrArg Finset.card
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, hd⟩, hdvd⟩
    exact ⟨hdvd, hi⟩
  · rintro ⟨hdvd, _⟩
    have hpos : 0 < i := Nat.pos_of_ne_zero hi
    have hle : d ≤ i := Nat.le_of_dvd hpos hdvd
    have hdne : d ≠ 0 := by
      rintro rfl
      exact hi (Nat.eq_zero_of_zero_dvd hdvd)
    have h1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hdne
    exact ⟨⟨h1, hle⟩, hdvd⟩

/-- A finite product of naturals is odd iff every factor is odd. -/
theorem odd_prod_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ x ∈ s, f x) ↔ ∀ x ∈ s, Odd (f x) := by
  constructor
  · intro h x hx
    exact Odd.of_dvd_nat h (Finset.dvd_prod_of_mem f hx)
  · intro h
    refine Finset.prod_induction f Odd ?_ ?_ h
    · intro a b ha hb
      exact Odd.mul ha hb
    · exact odd_one

/-- The divisor count of a positive integer is odd iff the integer is a perfect square. -/
theorem odd_divCount_iff_isSquare (i : ℕ) (hi : i ≠ 0) :
    Odd (((Finset.Icc 1 i).filter (fun d => d ∣ i)).card) ↔ IsSquare i := by
  rw [divCount_eq i hi, Nat.card_divisors hi]
  rw [Nat.isSquare_iff_even_factorization]
  rw [odd_prod_iff]
  constructor
  · intro h p hp
    by_cases hdvd : p ∣ i
    · have hmem : p ∈ i.primeFactors := by
        rw [Nat.mem_primeFactors]
        exact ⟨hp, hdvd, hi⟩
      have := h p hmem
      rw [Nat.odd_add_one, Nat.not_odd_iff_even] at this
      exact this
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
      exact ⟨0, rfl⟩
  · intro h x hx
    rw [Nat.odd_add_one, Nat.not_odd_iff_even]
    exact h x (Nat.prime_of_mem_primeFactors hx)

/-- Perfect squares in `Icc 1 n` are the images of `Icc 1 (sqrt n)` under squaring. -/
theorem filter_isSquare_eq (n : ℕ) :
    (Finset.Icc 1 n).filter (fun i => IsSquare i) =
      (Finset.Icc 1 (Nat.sqrt n)).image (fun k => k * k) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, hn⟩, k, rfl⟩
    have hk1 : 1 ≤ k := by nlinarith [h1]
    refine ⟨k, ⟨hk1, ?_⟩, rfl⟩
    rw [Nat.le_sqrt]
    exact hn
  · rintro ⟨k, ⟨h1, hk⟩, rfl⟩
    have hnn : k * k ≤ n := by
      rw [← Nat.le_sqrt]; exact hk
    have hk1 : 1 ≤ k * k := by nlinarith [h1]
    refine ⟨⟨hk1, hnn⟩, k, rfl⟩

/-- The count of perfect squares in `Icc 1 n` equals `Nat.sqrt n`. -/
theorem count_squares_eq_sqrt (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun i => IsSquare i)).card = Nat.sqrt n := by
  rw [filter_isSquare_eq]
  rw [Finset.card_image_of_injective]
  · simp [Nat.card_Icc]
  · intro a b hab
    exact Nat.mul_self_inj.mp hab

end Aegis.BulbSwitch

end -- Aegis.BulbSwitch.BulbSwitchProofs

/-!
# Specifications of `Aegis.BulbSwitch.bulb_switch`

LeetCode problem `bulb-switcher`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.BulbSwitch

open Aegis.BulbSwitch (bulb_switch)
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
  classical
  -- r.val = Nat.sqrt n.val.toNat
  have hrval : r.val = Nat.sqrt n.val.toNat := by
    rw [bulb_switch_eq_sqrt n hn hn_ub] at hr
    have h : Aeneas.Std.I64.ofIntCore (Nat.sqrt n.val.toNat : ℤ) (range_sqrt n hn hn_ub) = r := by
      have hr' := hr
      unfold Aeneas.Std.Result at hr'
      have h2 := congrArg (Data.Coinductive.CoInd.unfold (Data.Coinductive.ITreeF _ _)) hr'
      have h3 : Data.Coinductive.ITreeF.ret (Aeneas.Std.I64.ofIntCore (Nat.sqrt n.val.toNat : ℤ)
          (range_sqrt n hn hn_ub)) = Data.Coinductive.ITreeF.ret r := h2
      injection h3 with h4
    rw [← h, Aeneas.Std.I64.ofInt_val_eq]
  -- oddDivisorCount n = Nat.sqrt n
  have hcount : oddDivisorCount n.val.toNat = Nat.sqrt n.val.toNat := by
    unfold oddDivisorCount posDivisorCount
    have hcongr : (Finset.Icc 1 n.val.toNat).filter
        (fun i => Odd (((Finset.Icc 1 i).filter (fun d => d ∣ i)).card)) =
        (Finset.Icc 1 n.val.toNat).filter (fun i => IsSquare i) := by
      apply Finset.filter_congr
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hi0 : i ≠ 0 := by omega
      exact odd_divCount_iff_isSquare i hi0
    rw [hcongr, count_squares_eq_sqrt]
  rw [hrval, hcount]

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
