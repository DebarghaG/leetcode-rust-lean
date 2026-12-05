import Aegis.AddDigits.Code.Funs

/-
Proof of `spec_1` (add-digits).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.AddDigits.add_digits`

LeetCode problem `add-digits`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

/-- When a 64-bit scalar `tryMk` of an in-range integer succeeds, it equals `ok (ofIntCore x _)`. -/
theorem tryMk_eq_ok {x : ℤ} (h : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x
      = ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) x h) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [IScalarTy.I64_numBits_eq]
    simp only [decide_eq_true_eq]
    exact h
  simp only [hb, dif_pos]
  rfl

/-- The integer value of `ofIntCore x _` recovers `x`. -/
theorem ofIntCore_val {x : ℤ} (h : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) :
    (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) x h).val = x := by
  unfold Aeneas.Std.IScalar.ofIntCore
  simp only [Aeneas.Std.IScalar.val, IScalarTy.I64_numBits_eq]
  obtain ⟨h1, h2⟩ := h
  rw [BitVec.toInt_eq_toNat_bmod]
  have hnn : 0 ≤ x % 2 ^ 64 := Int.emod_nonneg x (by norm_num)
  have hlt : x % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos x (by norm_num)
  simp only [BitVec.toNat]
  rw [Int.toNat_of_nonneg hnn, Int.bmod_def]
  split <;> omega

namespace AegisSpec.AddDigits

def i64OfInt (n : ℤ) : Aeneas.Std.I64 :=
  Aeneas.Std.IScalar.mk (BitVec.ofNat 64 n.toNat)

def digitSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 10 + digitSum ((n + 1) / 10)
termination_by n => n
decreasing_by omega

/-- Whenever add_digits(num) returns a result r, r is the digital root of num: r = 0 if num = 0, and r = 1 + ((num - 1) mod 9) if num > 0. Equivalently, for num > 0, r is the unique integer with 1 <= r <= 9 and r ≡ num (mod 9).
  Preconditions: num is a 64-bit integer with 0 <= num <= 2147483647. -/
theorem spec_1 (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r) :
    (num.val = 0 → r.val = 0) ∧ (0 < num.val → r.val = 1 + (num.val - 1) % 9) := by
  unfold Aegis.AddDigits.add_digits at hr
  by_cases h0 : num = 0#i64
  · subst h0
    rw [if_pos rfl] at hr
    simp only [Result.ok.injEq] at hr
    subst hr
    have h00 : (0#i64 : Aeneas.Std.I64).val = 0 := by simp
    exact ⟨fun _ => by rw [h00], fun hpos => absurd hpos (by rw [h00]; omega)⟩
  · rw [if_neg h0] at hr
    have hb1 : (-2:ℤ) ^ 63 ≤ num.val - 1 ∧ num.val - 1 < 2 ^ 63 := by
      constructor <;> [skip; skip] <;> norm_num <;> omega
    have hsub : (num - 1#i64)
        = ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (num.val - 1) hb1) := by
      show Aeneas.Std.IScalar.sub num (1#i64) = _
      show Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (num.val - 1) = _
      exact tryMk_eq_ok hb1
    rw [hsub, bind_ok] at hr
    set i := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (num.val - 1) hb1 with hi
    have hmod : (i % 9#i64)
        = ok (⟨i.bv.srem (9#i64 : Aeneas.Std.I64).bv⟩ : Aeneas.Std.I64) := by
      show Aeneas.Std.IScalar.rem i (9#i64) = _
      unfold Aeneas.Std.IScalar.rem
      norm_num
    rw [hmod, bind_ok] at hr
    set i1 : Aeneas.Std.I64 := ⟨i.bv.srem (9#i64 : Aeneas.Std.I64).bv⟩ with hi1
    have hival : i.bv.toInt = num.val - 1 := ofIntCore_val hb1
    have h9val : (9#i64 : Aeneas.Std.I64).bv.toInt = 9 := by simp
    have hi1val : i1.val = (num.val - 1).tmod 9 := by
      show (i.bv.srem (9#i64 : Aeneas.Std.I64).bv).toInt = _
      rw [BitVec.toInt_srem, hival, h9val]
    have hpos : 0 < num.val := by
      rcases lt_or_eq_of_le hlo with h | h
      · exact h
      · exact absurd (IScalar.val_eq_imp num 0#i64 h.symm) h0
    have htmod_nonneg : 0 ≤ (num.val - 1).tmod 9 := Int.tmod_nonneg 9 (by omega)
    have htmod_lt : (num.val - 1).tmod 9 < 9 := by
      have := Int.tmod_lt_of_pos (num.val - 1) (show (0:ℤ) < 9 by norm_num)
      omega
    have hb2 : (-2:ℤ) ^ 63 ≤ ((1#i64 : Aeneas.Std.I64).val + i1.val) ∧
        ((1#i64 : Aeneas.Std.I64).val + i1.val) < 2 ^ 63 := by
      rw [hi1val]
      have h1v : (1#i64 : Aeneas.Std.I64).val = 1 := by simp
      rw [h1v]
      constructor <;> [skip; skip] <;> norm_num <;> omega
    have hr_eq : r = Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        ((1#i64 : Aeneas.Std.I64).val + i1.val) hb2 := by
      have haddtry : ((1#i64 : Aeneas.Std.I64) + i1)
          = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64
              ((1#i64 : Aeneas.Std.I64).val + i1.val) := rfl
      rw [haddtry, tryMk_eq_ok hb2] at hr
      simp only [Result.ok.injEq] at hr
      exact hr.symm
    have hrval : r.val = 1 + (num.val - 1) % 9 := by
      rw [hr_eq, ofIntCore_val]
      have h1val : (1#i64 : Aeneas.Std.I64).val = 1 := by simp
      rw [h1val, hi1val]
      congr 1
      rw [Int.tmod_eq_emod]
      simp
      omega
    exact ⟨fun h => absurd h (by omega), fun _ => hrval⟩

theorem spec_1_neg :
    ¬ (∀ (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r), (num.val = 0 → r.val = 0) ∧ (0 < num.val → r.val = 1 + (num.val - 1) % 9)) := by
  sorry

/-- For every num with 0 <= num <= 2147483647, add_digits(num) returns a result r; it does not fail, overflow, panic, or go out of bounds.
  Preconditions: num is a 64-bit integer with 0 <= num <= 2147483647. -/
theorem spec_2 (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647) :
    ∃ r : Aeneas.Std.I64, Aegis.AddDigits.add_digits num = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647), ∃ r : Aeneas.Std.I64, Aegis.AddDigits.add_digits num = ok r) := by
  sorry

/-- Whenever add_digits(num) returns a result r, 0 <= r <= 9.
  Preconditions: num is a 64-bit integer with 0 <= num <= 2147483647. -/
theorem spec_3 (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r) :
    0 ≤ r.val ∧ r.val ≤ 9 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r), 0 ≤ r.val ∧ r.val ≤ 9) := by
  sorry

/-- Whenever add_digits(num) returns a result r, r = num.
  Preconditions: 0 <= num <= 9. -/
theorem spec_4 (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 9)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r) :
    r.val = num.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 9)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r), r.val = num.val) := by
  sorry

/-- Whenever add_digits(num) returns a result r, r = 9.
  Preconditions: 0 < num <= 2147483647 and num mod 9 = 0. -/
theorem spec_5 (num : Aeneas.Std.I64) (hlo : 0 < num.val) (hhi : num.val ≤ 2147483647)
    (hmod : num.val % 9 = 0) (r : Aeneas.Std.I64)
    (hr : Aegis.AddDigits.add_digits num = ok r) :
    r.val = 9 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (num : Aeneas.Std.I64) (hlo : 0 < num.val) (hhi : num.val ≤ 2147483647)
    (hmod : num.val % 9 = 0) (r : Aeneas.Std.I64)
    (hr : Aegis.AddDigits.add_digits num = ok r), r.val = 9) := by
  sorry

/-- Whenever add_digits(num) returns a result r, r ≡ num (mod 9); equivalently, num - r is divisible by 9.
  Preconditions: num is a 64-bit integer with 0 <= num <= 2147483647. -/
theorem spec_6 (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r) :
    (9 : ℤ) ∣ num.val - r.val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r), (9 : ℤ) ∣ num.val - r.val) := by
  sorry

/-- Whenever add_digits(num) returns a result r, r = 0 if and only if num = 0.
  Preconditions: num is a 64-bit integer with 0 <= num <= 2147483647. -/
theorem spec_7 (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r) :
    r.val = 0 ↔ num.val = 0 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r), r.val = 0 ↔ num.val = 0) := by
  sorry

/-- Let S(n) be the sum of the decimal digits of n. Whenever both add_digits(n) and add_digits(S(n)) return results r and r', we have r = r'.
  Preconditions: n is an integer with 0 <= n <= 2147483647 and n >= 10. -/
theorem spec_8 (n : Aeneas.Std.I64) (hlo : 0 ≤ n.val) (hhi : n.val ≤ 2147483647)
    (hge : 10 ≤ n.val) (r r' : Aeneas.Std.I64)
    (hr : Aegis.AddDigits.add_digits n = ok r)
    (hr' : Aegis.AddDigits.add_digits (i64OfInt (digitSum n.val.toNat)) = ok r') :
    r = r' := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hlo : 0 ≤ n.val) (hhi : n.val ≤ 2147483647)
    (hge : 10 ≤ n.val) (r r' : Aeneas.Std.I64)
    (hr : Aegis.AddDigits.add_digits n = ok r)
    (hr' : Aegis.AddDigits.add_digits (i64OfInt (digitSum n.val.toNat)) = ok r'), r = r') := by
  sorry

/-- Whenever both add_digits(num) and add_digits(num + 9) return results r and r', we have r = r'.
  Preconditions: 1 <= num <= 2147483638. -/
theorem spec_9 (num : Aeneas.Std.I64) (hlo : 1 ≤ num.val) (hhi : num.val ≤ 2147483638)
    (r r' : Aeneas.Std.I64)
    (hr : Aegis.AddDigits.add_digits num = ok r)
    (hr' : Aegis.AddDigits.add_digits (i64OfInt (num.val + 9)) = ok r') :
    r = r' := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (num : Aeneas.Std.I64) (hlo : 1 ≤ num.val) (hhi : num.val ≤ 2147483638)
    (r r' : Aeneas.Std.I64)
    (hr : Aegis.AddDigits.add_digits num = ok r)
    (hr' : Aegis.AddDigits.add_digits (i64OfInt (num.val + 9)) = ok r'), r = r') := by
  sorry

/-- Whenever add_digits(num) returns a result r, add_digits(r) returns the result r.
  Preconditions: 0 <= num <= 2147483647. -/
theorem spec_10 (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r) :
    Aegis.AddDigits.add_digits r = ok r := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r), Aegis.AddDigits.add_digits r = ok r) := by
  sorry

/-- Whenever add_digits(num) returns a result r, r = 1.
  Preconditions: num = 2147483647. -/
theorem spec_11 (num : Aeneas.Std.I64) (hnum : num.val = 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r) :
    r.val = 1 := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (num : Aeneas.Std.I64) (hnum : num.val = 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r), r.val = 1) := by
  sorry

/-- Whenever add_digits(num) returns a result r, r is the smallest positive integer d such that num - d is divisible by 9.
  Preconditions: 0 < num <= 2147483647. -/
theorem spec_12 (num : Aeneas.Std.I64) (hlo : 0 < num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r) :
    0 < r.val ∧ (9 : ℤ) ∣ num.val - r.val ∧
      ∀ d : ℤ, 0 < d → (9 : ℤ) ∣ num.val - d → r.val ≤ d := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (num : Aeneas.Std.I64) (hlo : 0 < num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r), 0 < r.val ∧ (9 : ℤ) ∣ num.val - r.val ∧
      ∀ d : ℤ, 0 < d → (9 : ℤ) ∣ num.val - d → r.val ≤ d) := by
  sorry

end AegisSpec.AddDigits
