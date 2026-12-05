import Aegis.AddDigits.Code.Funs

/-
Proof of `spec_2` (add-digits).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.AddDigits.add_digits`

LeetCode problem `add-digits`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.AddDigits

namespace AddDigitsAux

/-- The bounds check for a 64-bit scalar is true exactly when the value lies in
the signed 64-bit range. -/
theorem check_bounds_I64 (x : ℤ) (hlo : -(2 ^ 63) ≤ x) (hhi : x < 2 ^ 63) :
    Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
  simp only [Aeneas.Std.IScalar.check_bounds]
  have hbits : Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 := by
    rfl
  rw [hbits, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · simpa using hlo
  · simpa using hhi

/-- If a 64-bit value is in range, `tryMk` succeeds and returns `ok` of the
canonical representative. -/
theorem tryMk_ok_I64 (x : ℤ) (hlo : -(2 ^ 63) ≤ x) (hhi : x < 2 ^ 63) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x =
      ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) x ⟨hlo, hhi⟩) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.Result.ofOption
  simp only [check_bounds_I64 x hlo hhi, dif_pos]

/-- The bit-width of the `I64` scalar is `64`. -/
theorem numBits_I64 :
    Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 := rfl

/-- `(1#i64).val = 1`. -/
theorem val_one_I64 :
    (Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) (1#i64)) = 1 := by
  rfl

/-- `(9#i64).val = 9`. -/
theorem val_nine_I64 :
    (Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) (9#i64)) = 9 := by
  rfl

/-- Subtraction by `1#i64` on a value in `[0, 2147483647]` succeeds. -/
theorem sub_one_eq_ok (num : Aeneas.Std.I64)
    (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647) :
    ∃ i : Aeneas.Std.I64,
      num - 1#i64 = ok i := by
  have hbits := numBits_I64
  have hval : (Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) (1#i64)) = 1 :=
    val_one_I64
  have hlo' : -(2 ^ 63) ≤ num.val - 1 := by
    have h2 : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
    omega
  have hhi' : num.val - 1 < 2 ^ 63 := by
    have h2 : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
    omega
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
    (num.val - 1) ⟨hlo', hhi'⟩, ?_⟩
  · show Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64
      (num.val - (Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) (1#i64))) = _
    rw [hval]
    exact tryMk_ok_I64 (num.val - 1) hlo' hhi'

/-- Modulo by `9#i64` always succeeds (no division-by-zero). -/
theorem mod_nine_eq_ok (i : Aeneas.Std.I64) :
    ∃ i1 : Aeneas.Std.I64,
      i % 9#i64 = ok i1 := by
  refine ⟨Aeneas.Std.IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
    (BitVec.srem (Aeneas.Std.IScalar.bv i)
      (Aeneas.Std.IScalar.bv (9#i64))), ?_⟩
  show Aeneas.Std.IScalar.rem i (9#i64) = _
  unfold Aeneas.Std.IScalar.rem
  rw [if_pos (by simp only [val_nine_I64]; decide)]

/-- The modulo by `9#i64` succeeds with a witness whose value is `i.val.tmod 9`,
hence lies in `(-9, 9)`. -/
theorem mod_nine_eq_ok_bounds (i : Aeneas.Std.I64) :
    ∃ i1 : Aeneas.Std.I64,
      i % 9#i64 = ok i1 ∧ -9 < i1.val ∧ i1.val < 9 := by
  refine ⟨Aeneas.Std.IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
    (BitVec.srem (Aeneas.Std.IScalar.bv i) (Aeneas.Std.IScalar.bv (9#i64))), ?_, ?_, ?_⟩
  · show Aeneas.Std.IScalar.rem i (9#i64) = _
    unfold Aeneas.Std.IScalar.rem
    rw [if_pos (by simp only [val_nine_I64]; decide)]
  · have hval : (Aeneas.Std.IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
        (BitVec.srem (Aeneas.Std.IScalar.bv i) (Aeneas.Std.IScalar.bv (9#i64)))).val
        = i.val.tmod 9 := by
      simp only [Aeneas.Std.IScalar.val]
      rw [BitVec.toInt_srem]
      congr 2
    rw [hval]
    exact Int.lt_tmod_of_pos i.val (b := 9) (by norm_num)
  · have hval : (Aeneas.Std.IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
        (BitVec.srem (Aeneas.Std.IScalar.bv i) (Aeneas.Std.IScalar.bv (9#i64)))).val
        = i.val.tmod 9 := by
      simp only [Aeneas.Std.IScalar.val]
      rw [BitVec.toInt_srem]
      congr 2
    rw [hval]
    exact Int.tmod_lt_of_pos i.val (b := 9) (by norm_num)

end AddDigitsAux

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
  sorry

theorem spec_1_neg :
    ¬ (∀ (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r), (num.val = 0 → r.val = 0) ∧ (0 < num.val → r.val = 1 + (num.val - 1) % 9)) := by
  sorry

/-- For every num with 0 <= num <= 2147483647, add_digits(num) returns a result r; it does not fail, overflow, panic, or go out of bounds.
  Preconditions: num is a 64-bit integer with 0 <= num <= 2147483647. -/
theorem spec_2 (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647) :
    ∃ r : Aeneas.Std.I64, Aegis.AddDigits.add_digits num = ok r := by
  obtain ⟨i, hsub⟩ := AddDigitsAux.sub_one_eq_ok num hlo hhi
  obtain ⟨i1, hmod, hbnd1, hbnd2⟩ := AddDigitsAux.mod_nine_eq_ok_bounds i
  -- The final addition succeeds.
  obtain ⟨r, hr⟩ : ∃ r : Aeneas.Std.I64, (1#i64 + i1) = ok r := by
    have hlo' : -(2 ^ 63) ≤ (Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) (1#i64)) + i1.val := by
      have h2 : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
      have hv := AddDigitsAux.val_one_I64
      omega
    have hhi' : (Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) (1#i64)) + i1.val < 2 ^ 63 := by
      have h2 : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
      have hv := AddDigitsAux.val_one_I64
      omega
    refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
      ((Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) (1#i64)) + i1.val) ⟨hlo', hhi'⟩, ?_⟩
    show Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64
      ((Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) (1#i64)) + i1.val) = _
    exact AddDigitsAux.tryMk_ok_I64 _ hlo' hhi'
  unfold Aegis.AddDigits.add_digits
  rw [hsub, bind_ok, hmod, bind_ok, hr]
  split
  · exact ⟨0#i64, rfl⟩
  · exact ⟨r, rfl⟩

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
