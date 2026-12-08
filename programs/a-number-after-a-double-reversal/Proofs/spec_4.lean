import Aegis.IsSameAfterReversals.Code.Funs

/-
Proof of `spec_4` (a-number-after-a-double-reversal).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsSameAfterReversals.is_same_after_reversals`

LeetCode problem `a-number-after-a-double-reversal`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace AegisSpec.IsSameAfterReversals

def revAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc => if n = 0 then acc else revAux fuel (n / 10) (acc * 10 + n % 10)

def revNat (n : Nat) : Nat := revAux (n + 1) n 0

def rev (n : Int) : Int := (revNat n.toNat : Int)

def digitsAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc => if n = 0 then acc else digitsAux fuel (n / 10) (acc + 1)

def digitsNat (n : Nat) : Nat := if n = 0 then 1 else digitsAux (n + 1) n 0

def numDigits (n : Int) : Nat := digitsNat n.toNat

theorem mod_ten_eq (num : Std.I64) (hlo : 0 ≤ num.val) :
    ∃ v : Std.IScalar Std.IScalarTy.I64,
      num % 10#i64 = ok v ∧ v.val = num.val % 10 := by
  refine ⟨_, rfl, ?_⟩
  show (num.bv.srem 10#i64.bv).toInt = num.val % 10
  rw [BitVec.toInt_srem]
  have h1 : num.bv.toInt = num.val := IScalar.bv_toInt_eq num
  have h2 : (10#i64 : Std.I64).bv.toInt = 10 := by
    simp
  rw [h1, h2, Int.tmod_eq_emod_of_nonneg hlo]

/-! ### Helper lemmas about `digitsAux`/`digitsNat` and `revAux`/`revNat`. -/

theorem digitsAux_zero (fuel acc : Nat) : digitsAux fuel 0 acc = acc := by
  induction fuel generalizing acc with
  | zero => rfl
  | succ f ih => simp [digitsAux]

theorem revAux_zero (fuel acc : Nat) : revAux fuel 0 acc = acc := by
  induction fuel generalizing acc with
  | zero => rfl
  | succ f ih => simp [revAux]

theorem digitsNat_zero : digitsNat 0 = 1 := by simp [digitsNat]

theorem digitsNat_eq_one {n : Nat} (h1 : 1 ≤ n) (h2 : n < 10) : digitsNat n = 1 := by
  have hn : n ≠ 0 := by omega
  have hd0 : n / 10 = 0 := Nat.div_eq_of_lt h2
  have hdef : digitsNat n = digitsAux (n + 1) n 0 := by unfold digitsNat; rw [if_neg hn]
  have hstep0 : digitsAux (n + 1) n 0 = digitsAux n (n / 10) 1 := by
    rw [digitsAux, if_neg hn]
  rw [hdef, hstep0, hd0, digitsAux_zero]

/-- With at least `n` units of fuel, `digitsAux` computes `acc + (digit count of n)`. -/
theorem digitsAux_count : ∀ (fuel n acc : Nat), 1 ≤ n → n < fuel →
    digitsAux fuel n acc = acc + digitsNat n := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ f ih =>
    intro n acc hn hnf
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · omega
    · obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have hn0' : n ≠ 0 := by omega
      rw [digitsAux, if_neg hn0']
      -- goal: digitsAux g (n/10) (acc+1) = acc + digitsNat n
      rcases Nat.lt_or_ge n 10 with hsmall | hbig
      · -- single digit: n/10 = 0, digitsNat n = 1
        have hd0 : n / 10 = 0 := Nat.div_eq_of_lt hsmall
        rw [hd0, digitsAux_zero]
        have : digitsNat n = 1 := digitsNat_eq_one hn (by omega)
        omega
      · have hsub : 1 ≤ n / 10 := by omega
        have hlt : n / 10 < n := Nat.div_lt_self hnpos (by norm_num)
        have key := ih g (by omega) (n / 10) (acc + 1) hsub (by omega)
        rw [key]
        -- (acc+1) + digitsNat (n/10) = acc + digitsNat n
        have hstep : digitsNat n = digitsNat (n / 10) + 1 := by
          have hdef : digitsNat n = digitsAux (n + 1) n 0 := by
            unfold digitsNat; rw [if_neg hn0']
          have hstep0 : digitsAux (n + 1) n 0 = digitsAux n (n / 10) 1 := by
            rw [digitsAux, if_neg hn0']
          have h1 : digitsAux n (n / 10) 1 = 1 + digitsNat (n / 10) :=
            ih n (by omega) (n / 10) 1 hsub hlt
          omega
        omega

theorem digitsNat_step {n : Nat} (hn : 10 ≤ n) :
    digitsNat n = digitsNat (n / 10) + 1 := by
  have hn0 : n ≠ 0 := by omega
  have hdef : digitsNat n = digitsAux (n + 1) n 0 := by unfold digitsNat; rw [if_neg hn0]
  have hc : digitsAux (n + 1) n 0 = 0 + digitsNat n :=
    digitsAux_count (n + 1) n 0 (by omega) (by omega)
  have hstep : digitsAux (n + 1) n 0 = digitsAux n (n / 10) 1 := by
    rw [digitsAux, if_neg hn0]
  have hsub : 1 ≤ n / 10 := by omega
  have hc2 : digitsAux n (n / 10) 1 = 1 + digitsNat (n / 10) :=
    digitsAux_count n (n / 10) 1 hsub (by omega)
  omega

/-- Value decomposition for `revAux`: with enough fuel, reversing with an
  accumulator `acc` prepends `acc` (shifted by the digit-count of `n`) to the
  reversal of `n` with zero accumulator. -/
theorem revAux_value : ∀ (fuel n acc : Nat), 1 ≤ n → n ≤ fuel →
    revAux fuel n acc = revAux fuel n 0 + acc * 10 ^ digitsNat n := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ f ih =>
    intro n acc hn hnf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hn0' : n ≠ 0 := by omega
    have eL : revAux (g + 1) n acc = revAux g (n / 10) (acc * 10 + n % 10) := by
      rw [revAux, if_neg hn0']
    have eR : revAux (g + 1) n 0 = revAux g (n / 10) (n % 10) := by
      rw [revAux, if_neg hn0']; norm_num
    rw [eL, eR]
    -- goal: revAux g (n/10) (acc*10 + n%10) = revAux g (n/10) (n%10) + acc * 10^digitsNat n
    rcases Nat.eq_zero_or_pos (n / 10) with hm0 | hmpos
    · -- n is a single digit (1..9)
      have hd1 : digitsNat n = 1 := digitsNat_eq_one hn (by omega)
      rw [hm0, revAux_zero, revAux_zero, hd1]
      ring
    · -- n ≥ 10
      have hn10 : 10 ≤ n := by omega
      have hmle : n / 10 ≤ g := by
        have h1 : n / 10 ≤ n := Nat.div_le_self n 10
        omega
      have hsub : 1 ≤ n / 10 := hmpos
      have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by norm_num)
      have ihA := ih g (by omega) (n / 10) (acc * 10 + n % 10) hsub hmle
      have ihB := ih g (by omega) (n / 10) (n % 10) hsub hmle
      rw [ihA, ihB]
      have hstep : digitsNat n = digitsNat (n / 10) + 1 := digitsNat_step hn10
      have hpow : (10 : Nat) ^ digitsNat n = 10 * 10 ^ digitsNat (n / 10) := by
        rw [hstep]; ring
      rw [hpow]
      ring

/-- `revAux` only depends on enough fuel: any two fuel bounds `≥ n` give the
  same result. -/
theorem revAux_stable : ∀ (fuel1 fuel2 n acc : Nat), n ≤ fuel1 → n ≤ fuel2 →
    revAux fuel1 n acc = revAux fuel2 n acc := by
  intro fuel1
  induction fuel1 using Nat.strong_induction_on with
  | _ f1 ih =>
    intro fuel2 n acc h1 h2
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0; rw [revAux_zero, revAux_zero]
    · obtain ⟨g1, rfl⟩ : ∃ g1, f1 = g1 + 1 := ⟨f1 - 1, by omega⟩
      obtain ⟨g2, rfl⟩ : ∃ g2, fuel2 = g2 + 1 := ⟨fuel2 - 1, by omega⟩
      have hn0' : n ≠ 0 := by omega
      rw [revAux, if_neg hn0', revAux, if_neg hn0']
      -- goal: revAux g1 (n/10) (acc*10+n%10) = revAux g2 (n/10) (acc*10+n%10)
      have hlt : n / 10 < n := Nat.div_lt_self hnpos (by norm_num)
      have hm1 : n / 10 ≤ g1 := by
        have : n / 10 ≤ n := Nat.div_le_self n 10; omega
      have hm2 : n / 10 ≤ g2 := by
        have : n / 10 ≤ n := Nat.div_le_self n 10; omega
      exact ih g1 (by omega) g2 (n / 10) (acc * 10 + n % 10) hm1 hm2

/-- Step decomposition of `revNat` for `n ≥ 10`. -/
theorem revNat_step {n : Nat} (hn : 10 ≤ n) :
    revNat n = n % 10 * 10 ^ digitsNat (n / 10) + revNat (n / 10) := by
  have hn0 : n ≠ 0 := by omega
  have hn10 : 1 ≤ n / 10 := by omega
  have hdef : revNat n = revAux (n + 1) n 0 := rfl
  have hstep : revAux (n + 1) n 0 = revAux n (n / 10) (n % 10) := by
    rw [revAux, if_neg hn0]; norm_num
  have hval := revAux_value n (n / 10) (n % 10) hn10 (by omega)
  -- hval : revAux n (n/10) (n%10) = revAux n (n/10) 0 + (n%10)*10^digitsNat(n/10)
  have hstable : revAux n (n / 10) 0 = revNat (n / 10) := by
    have hdef2 : revNat (n / 10) = revAux (n / 10 + 1) (n / 10) 0 := rfl
    rw [hdef2]
    exact revAux_stable n (n / 10 + 1) (n / 10) 0 (by omega) (by omega)
  rw [hdef, hstep, hval, hstable]
  ring

theorem revNat_single {n : Nat} (h1 : 1 ≤ n) (h2 : n < 10) : revNat n = n := by
  have hn0 : n ≠ 0 := by omega
  have hd0 : n / 10 = 0 := Nat.div_eq_of_lt h2
  have hdef : revNat n = revAux (n + 1) n 0 := rfl
  rw [hdef, revAux, if_neg hn0, hd0, revAux_zero]
  omega

/-- If `10^d ≤ x < 10^(d+1)` then `x` has exactly `d + 1` digits. -/
theorem digitsNat_of_bounds {x d : Nat} (h1 : 10 ^ d ≤ x) (h2 : x < 10 ^ (d + 1)) :
    digitsNat x = d + 1 := by
  induction x using Nat.strong_induction_on generalizing d with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with hx0 | hxpos
    · subst hx0
      have : (0 : Nat) < 10 ^ d := by positivity
      omega
    · rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · subst hd0
        simp only [pow_zero, pow_one] at h1 h2
        exact digitsNat_eq_one hxpos (by omega)
      · have hx10 : 10 ≤ x := by
          have : (10 : Nat) ^ d ≥ 10 ^ 1 := Nat.pow_le_pow_right (by norm_num) hdpos
          simp only [pow_one] at this
          omega
        have hxne : x ≠ 0 := by omega
        have hstep : digitsNat x = digitsNat (x / 10) + 1 := digitsNat_step hx10
        have hlt : x / 10 < x := Nat.div_lt_self hxpos (by norm_num)
        have hsub1 : 10 ^ (d - 1) ≤ x / 10 := by
          have : 10 ^ d ≤ x := h1
          have h10 : 10 ^ d = 10 * 10 ^ (d - 1) := by
            rw [← pow_succ']
            congr 1
            omega
          rw [h10] at this
          omega
        have hsub2 : x / 10 < 10 ^ d := by
          have hxlt : x < 10 ^ (d + 1) := h2
          have h10 : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [pow_succ]; ring
          rw [h10] at hxlt
          omega
        have hdec : d - 1 + 1 = d := by omega
        have := ih (x / 10) hlt (d := d - 1) hsub1 (by rw [hdec]; exact hsub2)
        rw [hstep, this, hdec]

/-- A number of the form `a * 10^d + r` with `1 ≤ a < 10` and `r < 10^d`
  has exactly `d + 1` digits. -/
theorem digitsNat_append {a r d : Nat} (ha1 : 1 ≤ a) (ha2 : a < 10) (hr : r < 10 ^ d) :
    digitsNat (a * 10 ^ d + r) = d + 1 := by
  apply digitsNat_of_bounds
  · have hle : 10 ^ d ≤ a * 10 ^ d := Nat.le_mul_of_pos_left _ (by omega)
    have : 10 ^ d ≤ a * 10 ^ d + r := le_trans hle (Nat.le_add_right _ _)
    exact this
  · have hpos : 0 < 10 ^ d := by positivity
    have h1 : a * 10 ^ d ≤ 9 * 10 ^ d := by
      apply Nat.mul_le_mul_right; omega
    have heq : 10 * 10 ^ d = 10 ^ (d + 1) := by rw [pow_succ]; ring
    have h2 : a * 10 ^ d + r < 10 ^ (d + 1) := by omega
    exact h2

/-- The reversal of `m` is always less than `10 ^ (digit count of m)`. -/
theorem revNat_lt_pow (m : Nat) : revNat m < 10 ^ digitsNat m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 10 with hsmall | hbig
    · rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · subst hm0
        have hr0 : revNat 0 = 0 := by rw [revNat, revAux_zero]
        have hd0 : digitsNat 0 = 1 := digitsNat_zero
        rw [hr0, hd0]; norm_num
      · rw [revNat_single hmpos hsmall]
        have hdg : digitsNat m = 1 := digitsNat_eq_one hmpos hsmall
        rw [hdg]; simpa using hsmall
    · have hn10 : 10 ≤ m := hbig
      have hstep := revNat_step hn10
      have hd : digitsNat m = digitsNat (m / 10) + 1 := digitsNat_step hn10
      have hlt : m / 10 < m := Nat.div_lt_self (by omega) (by norm_num)
      have ihq := ih (m / 10) hlt
      rw [hstep, hd]
      -- goal: m%10 * 10^d + revNat(m/10) < 10^(d+1), d = digitsNat(m/10)
      have hpow : (10 : Nat) ^ (digitsNat (m / 10) + 1) = 10 * 10 ^ digitsNat (m / 10) := by
        rw [pow_succ]; ring
      rw [hpow]
      have hdigit : m % 10 < 10 := Nat.mod_lt _ (by norm_num)
      have hpos : 0 < 10 ^ digitsNat (m / 10) := by positivity
      have hmul : m % 10 * 10 ^ digitsNat (m / 10) ≤ 9 * 10 ^ digitsNat (m / 10) := by
        apply Nat.mul_le_mul_right; omega
      omega

/-- (U) The reversed number never has more digits than the original. -/
theorem digitsNat_revNat_le (n : Nat) : digitsNat (revNat n) ≤ digitsNat n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 10 with hsmall | hbig
    · rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · subst hn0; simp [revNat, revAux_zero]
      · rw [revNat_single hnpos hsmall]
    · -- n ≥ 10
      have hn0 : n ≠ 0 := by omega
      have hn10 : 10 ≤ n := hbig
      have hstep := revNat_step hn10
      have hd : digitsNat n = digitsNat (n / 10) + 1 := digitsNat_step hn10
      rcases Nat.eq_zero_or_pos (n % 10) with hm0 | hmpos
      · -- n % 10 = 0
        rw [hm0] at hstep
        simp only [Nat.zero_mul, Nat.zero_add] at hstep
        rw [hstep]
        have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by norm_num)
        have hsub : 1 ≤ n / 10 := by omega
        have hle := ih (n / 10) hlt
        omega
      · -- n % 10 ≠ 0
        rw [hstep]
        have happ := digitsNat_append (a := n % 10) (r := revNat (n / 10))
          (d := digitsNat (n / 10))
          (by omega : 1 ≤ n % 10) (by omega : n % 10 < 10)
          (revNat_lt_pow (n / 10))
        rw [happ, hd]

/-- (A) If `n ≥ 1` and its last digit is nonzero, reversal preserves digit count. -/
theorem digitsNat_revNat_eq {n : Nat} (hn : 1 ≤ n) (hd : n % 10 ≠ 0) :
    digitsNat (revNat n) = digitsNat n := by
  rcases Nat.lt_or_ge n 10 with hsmall | hbig
  · -- single digit: revNat n = n
    rw [revNat_single hn hsmall]
  · have hstep := revNat_step hbig
    have hdgt : digitsNat n = digitsNat (n / 10) + 1 := digitsNat_step hbig
    rw [hstep]
    have := digitsNat_append (by omega : 1 ≤ n % 10) (by omega : n % 10 < 10)
      (revNat_lt_pow (n / 10))
    rw [this, hdgt]

/-- The Nat-level equivalence driving `spec_4`. -/
theorem digitsNat_revNat_iff (n : Nat) :
    digitsNat (revNat n) = digitsNat n ↔ (n = 0 ∨ n % 10 ≠ 0) := by
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    obtain ⟨hn0, hm0⟩ := hcon
    -- n ≠ 0 and n % 10 = 0, so n ≥ 10
    have hn10 : 10 ≤ n := by omega
    have hstep := revNat_step hn10
    rw [hm0] at hstep
    simp only [Nat.zero_mul, Nat.zero_add] at hstep
    rw [hstep] at h
    have hdgt : digitsNat n = digitsNat (n / 10) + 1 := digitsNat_step hn10
    have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by norm_num)
    have hle := digitsNat_revNat_le (n / 10)
    omega
  · intro h
    rcases h with hn0 | hd
    · subst hn0; simp [revNat, revAux_zero, digitsNat_zero]
    · exact digitsNat_revNat_eq (by
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · exfalso; exact hd (by simp [h0])
        · exact hpos) hd

/-- The function returns a result r (it does not fail) and r = true if and only if rev(rev(num)) = num, where for a non-negative integer n, rev(n) is the integer obtained by writing n in decimal, reversing the order of the digits, and dropping any leading zeros (so rev(0) = 0).
  Preconditions: num is an I64 and 0 <= num <= 10^6. -/
theorem spec_1 (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6) :
    ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r ∧
      (r = true ↔ rev (rev num.val) = num.val) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6), ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r ∧
      (r = true ↔ rev (rev num.val) = num.val)) := by
  sorry

/-- The function returns a result r for every such num; in particular, it does not overflow, panic, or otherwise fail.
  Preconditions: num is an I64 and 0 <= num <= 10^6. -/
theorem spec_2 (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6) :
    ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6), ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r) := by
  sorry

/-- The function returns a result r and r = true if and only if num = 0 or the last decimal digit of num is nonzero (equivalently, num mod 10 != 0).
  Preconditions: num is an I64 and 0 <= num <= 10^6. -/
theorem spec_3 (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6) :
    ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r ∧
      (r = true ↔ (num.val = 0 ∨ num.val % 10 ≠ 0)) := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6), ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r ∧
      (r = true ↔ (num.val = 0 ∨ num.val % 10 ≠ 0))) := by
  sorry

/-- The function returns a result r and r = true if and only if d(rev(num)) = d(num), where rev reverses decimal digits and drops leading zeros as in spec_1, and d(n) is the number of decimal digits of n with d(0) = 1.
  Preconditions: num is an I64 and 0 <= num <= 10^6. -/
theorem spec_4 (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6) :
    ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r ∧
      (r = true ↔ numDigits (rev num.val) = numDigits num.val) := by
  set n : Nat := num.val.toNat with hn
  have hnum : num.val = (n : Int) := by rw [hn]; omega
  have hmodcast : num.val % (10 : Int) = ((n % 10 : Nat) : Int) := by
    rw [hnum]; push_cast; ring
  -- The function always returns a result; compute its value.
  by_cases hz : num = 0#i64
  · -- num = 0, r = true
    have hn0 : n = 0 := by
      have : num.val = 0 := by rw [hz]; rfl
      rw [hn, this]; simp
    refine ⟨true, ?_, ?_⟩
    · unfold Aegis.IsSameAfterReversals.is_same_after_reversals
      rw [if_pos hz]
    · -- goal: true = true ↔ numDigits (rev num.val) = numDigits num.val
      have hval0 : num.val = 0 := by rw [hz]; rfl
      have hrev : numDigits (rev num.val) = numDigits num.val := by
        rw [numDigits, numDigits, rev, hval0]
        simp [revNat, revAux_zero, digitsNat_zero]
      exact iff_of_true rfl hrev
  · -- num ≠ 0
    obtain ⟨v, hv, hvval⟩ := mod_ten_eq num hlo
    have hfun : Aegis.IsSameAfterReversals.is_same_after_reversals num
        = ok (v != 0#i64) := by
      unfold Aegis.IsSameAfterReversals.is_same_after_reversals
      rw [if_neg hz, hv]
      simp only [bind_ok]
    refine ⟨_, hfun, ?_⟩
    · -- r = true ↔ numDigits (rev num.val) = numDigits num.val
      have hiff := digitsNat_revNat_iff n
      have hrevnum : numDigits (rev num.val) = digitsNat (revNat n) := by
        rw [numDigits, rev]
        congr 1
      have hnumdig : numDigits num.val = digitsNat n := by
        rw [numDigits]
      have hn0 : n ≠ 0 := by
        intro hcontra
        apply hz
        have hv0 : num.val = 0 := by
          have hh : n = (num.val).toNat := hn
          rw [hh] at hcontra
          omega
        have heqval : num.val = (0#i64 : Std.I64).val := by
          rw [hv0]; rfl
        exact IScalar.val_eq_imp num (0#i64 : Std.I64) hv0
      -- goal: ((v != 0#i64) = true) ↔ digitsNat (revNat n) = digitsNat n
      rw [hrevnum, hnumdig, hiff]
      -- relate the I64 BEq to the Int mod condition
      have hzeroval : (0#i64 : Std.I64).val = 0 := rfl
      have hvne : ((v != 0#i64) = true) ↔ v.val ≠ 0 := by
        rw [bne_iff_ne]
        constructor
        · intro h hzero
          apply h
          exact IScalar.val_eq_imp v (0#i64 : Std.I64) (by rw [hzero, hzeroval])
        · intro h heq
          exact h (by rw [heq]; rfl)
      have hbeq : ((v != 0#i64) = true) ↔ (num.val % (10 : Int) ≠ 0) := by
        rw [hvne, hvval]
      rw [hbeq]
      -- goal: num.val % 10 ≠ 0 ↔ (n = 0 ∨ n % 10 ≠ 0)
      constructor
      · intro h
        right
        rw [hmodcast] at h
        exact_mod_cast h
      · intro h
        rcases h with hn0' | hd
        · exact absurd hn0' hn0
        · rw [hmodcast]
          exact_mod_cast hd

theorem spec_4_neg :
    ¬ (∀ (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6), ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r ∧
      (r = true ↔ numDigits (rev num.val) = numDigits num.val)) := by
  sorry

/-- Let x = 10 * num. The function returns a result r on input x, and r = true if and only if num = 0.
  Preconditions: num is an I64 and 0 <= num <= 100000. -/
theorem spec_5 (num x : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 100000)
    (hx : x.val = 10 * num.val) :
    ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals x = ok r ∧
      (r = true ↔ num.val = 0) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (num x : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 100000)
    (hx : x.val = 10 * num.val), ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals x = ok r ∧
      (r = true ↔ num.val = 0)) := by
  sorry

/-- Let x = 10 * num + digit. The function returns a result r on input x, and r = true.
  Preconditions: num is an I64, 0 <= num <= 99999, and digit is an integer with 1 <= digit <= 9. -/
theorem spec_6 (num x : Std.I64) (digit : Int) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 99999)
    (hdlo : 1 ≤ digit) (hdhi : digit ≤ 9) (hx : x.val = 10 * num.val + digit) :
    ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals x = ok r ∧ r = true := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (num x : Std.I64) (digit : Int) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 99999)
    (hdlo : 1 ≤ digit) (hdhi : digit ≤ 9) (hx : x.val = 10 * num.val + digit), ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals x = ok r ∧ r = true) := by
  sorry

/-- Let x = rev(num), where rev reverses decimal digits and drops leading zeros as in spec_1. The function returns a result r on input x, and r = true.
  Preconditions: num is an I64 and 0 <= num <= 10^6. -/
theorem spec_7 (num x : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6)
    (hx : x.val = rev num.val) :
    ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals x = ok r ∧ r = true := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (num x : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6)
    (hx : x.val = rev num.val), ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals x = ok r ∧ r = true) := by
  sorry

/-- If (num1 = 0 if and only if num2 = 0) and the last decimal digit of num1 equals the last decimal digit of num2, then the function returns the same Boolean value on num1 and num2 (if it returns r1 on num1 and r2 on num2, then r1 = r2).
  Preconditions: num1 and num2 are I64 values with 0 <= num1 <= 10^6 and 0 <= num2 <= 10^6. -/
theorem spec_8 (num1 num2 : Std.I64) (h1lo : 0 ≤ num1.val) (h1hi : num1.val ≤ 10 ^ 6)
    (h2lo : 0 ≤ num2.val) (h2hi : num2.val ≤ 10 ^ 6)
    (hzero : (num1.val = 0 ↔ num2.val = 0)) (hdigit : num1.val % 10 = num2.val % 10) :
    ∀ r1 r2, Aegis.IsSameAfterReversals.is_same_after_reversals num1 = ok r1 →
      Aegis.IsSameAfterReversals.is_same_after_reversals num2 = ok r2 → r1 = r2 := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (num1 num2 : Std.I64) (h1lo : 0 ≤ num1.val) (h1hi : num1.val ≤ 10 ^ 6)
    (h2lo : 0 ≤ num2.val) (h2hi : num2.val ≤ 10 ^ 6)
    (hzero : (num1.val = 0 ↔ num2.val = 0)) (hdigit : num1.val % 10 = num2.val % 10), ∀ r1 r2, Aegis.IsSameAfterReversals.is_same_after_reversals num1 = ok r1 →
      Aegis.IsSameAfterReversals.is_same_after_reversals num2 = ok r2 → r1 = r2) := by
  sorry

end AegisSpec.IsSameAfterReversals
