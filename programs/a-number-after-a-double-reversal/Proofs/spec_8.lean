import Aegis.IsSameAfterReversals.Code.Funs

/-
Proof of `spec_8` (a-number-after-a-double-reversal).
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
  sorry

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
theorem spec_8_aux (x : Std.I64) (hlo : 0 ≤ x.val) :
    (do let i ← x % 10#i64; ok (i != 0#i64) : Result Bool) = ok (decide (x.val % 10 ≠ 0)) := by
  have h : (decide (x.val % 10 ≠ 0) : Bool) = !decide (10 ∣ x.val) := by
    by_cases hdvd : (10 : Int) ∣ x.val
    · have h0 : x.val % 10 = 0 := Int.emod_eq_zero_of_dvd hdvd
      simp [hdvd, h0]
    · have : x.val % 10 ≠ 0 := fun h0 => hdvd (Int.dvd_of_emod_eq_zero h0)
      simp [hdvd, this]
  have hbnd : IScalar.cMin IScalarTy.I64 ≤ x.val % 10 ∧ x.val % 10 ≤ IScalar.cMax IScalarTy.I64 := by
    have hlo : IScalar.cMin IScalarTy.I64 = -(2 ^ 63) := by unfold IScalar.cMin; decide
    have hhi : IScalar.cMax IScalarTy.I64 = 2 ^ 63 - 1 := by unfold IScalar.cMax; decide
    rw [hlo, hhi]
    constructor <;> omega
  have hmod : (x % 10#i64 : Result Std.I64)
      = ok (Std.I64.ofInt (x.val % 10) hbnd) := by
    show (x % 10#i64 : Result Std.I64) = ok (Std.I64.ofInt (x.val % 10) hbnd)
    unfold HMod.hMod instHModIScalarResult
    change x.rem 10#i64 = _
    unfold IScalar.rem
    norm_num
    refine IScalar.val_eq_imp _ _ ?_
    simp only [IScalar.ofInt_val_eq]
    change (x.bv.srem _).toInt = _
    rw [BitVec.toInt_srem]
    have hbv : x.bv.toInt = x.val := rfl
    have hdvd : (10#IScalarTy.I64.numBits : BitVec _).toInt = 10 := by decide
    rw [hbv, hdvd, Int.tmod_eq_emod_of_nonneg hlo]
    rfl
  have hne : ((Std.I64.ofInt (x.val % 10) hbnd) != 0#i64) = !decide (10 ∣ x.val) := by
    have key : ∀ a b : Std.I64, (a != b) = decide (a.val ≠ b.val) := by
      intro a b
      have heq : (a = b) ↔ (a.val = b.val) := by
        constructor
        · intro h; rw [h]
        · intro h; exact IScalar.val_eq_imp a b h
      by_cases hab : a = b
      · subst hab
        have hv : a.val = a.val := rfl
        simp
      · have hv : a.val ≠ b.val := fun h => hab (IScalar.val_eq_imp a b h)
        have hbne : (a != b) = true := by
          rw [bne_iff_ne]; exact hab
        rw [hbne]
        exact (decide_eq_true_eq.mpr hv).symm
    rw [key]
    congr 1
    rw [IScalar.ofInt_val_eq]
    rfl
  have hblock : (do let i ← x % 10#i64; ok (i != 0#i64) : Result Bool)
      = ok (!decide (10 ∣ x.val)) := by
    rw [hmod, Aeneas.Std.bind_ok]
    rw [hne]
  rw [hblock, h]

theorem spec_8 (num1 num2 : Std.I64) (h1lo : 0 ≤ num1.val) (h1hi : num1.val ≤ 10 ^ 6)
    (h2lo : 0 ≤ num2.val) (h2hi : num2.val ≤ 10 ^ 6)
    (hzero : (num1.val = 0 ↔ num2.val = 0)) (hdigit : num1.val % 10 = num2.val % 10) :
    ∀ r1 r2, Aegis.IsSameAfterReversals.is_same_after_reversals num1 = ok r1 →
      Aegis.IsSameAfterReversals.is_same_after_reversals num2 = ok r2 → r1 = r2 := by
  intro r1 r2 h1 h2
  unfold Aegis.IsSameAfterReversals.is_same_after_reversals at h1 h2
  have key : ∀ x : Std.I64, (x = 0#i64) ↔ (x.val = 0) := by
    intro x
    constructor
    · intro h; rw [h]; rfl
    · intro h
      have hx : (x.val : Int) = ((0#i64 : Std.I64).val : Int) := by rw [h]; rfl
      exact IScalar.val_eq_imp x 0#i64 hx
  by_cases hn1 : num1.val = 0
  · -- num1 = 0, so num2 = 0
    have hn2 : num2.val = 0 := hzero.mp hn1
    have e1 : num1 = 0#i64 := (key num1).mpr hn1
    have e2 : num2 = 0#i64 := (key num2).mpr hn2
    rw [if_pos e1] at h1
    rw [if_pos e2] at h2
    simp only [Result.ok.injEq] at h1 h2
    rw [← h1, ← h2]
  · -- num1 ≠ 0
    have hn2 : num2.val ≠ 0 := fun h => hn1 (hzero.mpr h)
    have e1 : ¬ (num1 = 0#i64) := fun h => hn1 ((key num1).mp h)
    have e2 : ¬ (num2 = 0#i64) := fun h => hn2 ((key num2).mp h)
    rw [if_neg e1] at h1
    rw [if_neg e2] at h2
    rw [spec_8_aux num1 h1lo] at h1
    rw [spec_8_aux num2 h2lo] at h2
    simp only [Result.ok.injEq] at h1 h2
    rw [← h1, ← h2, hdigit]

theorem spec_8_neg :
    ¬ (∀ (num1 num2 : Std.I64) (h1lo : 0 ≤ num1.val) (h1hi : num1.val ≤ 10 ^ 6)
    (h2lo : 0 ≤ num2.val) (h2hi : num2.val ≤ 10 ^ 6)
    (hzero : (num1.val = 0 ↔ num2.val = 0)) (hdigit : num1.val % 10 = num2.val % 10), ∀ r1 r2, Aegis.IsSameAfterReversals.is_same_after_reversals num1 = ok r1 →
      Aegis.IsSameAfterReversals.is_same_after_reversals num2 = ok r2 → r1 = r2) := by
  sorry

end AegisSpec.IsSameAfterReversals
