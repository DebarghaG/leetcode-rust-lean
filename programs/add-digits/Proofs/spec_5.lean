import Aegis.AddDigits.Code.Funs

/-
Proof of `spec_5` (add-digits).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.AddDigits.add_digits`

LeetCode problem `add-digits`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace DevAddDigits

/-- Value of `ofIntCore` when the integer is nonnegative and fits in 63 bits. -/
theorem val_ofIntCore (x : ℤ) (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1))
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 63) :
    (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) x h).val = x := by
  unfold Aeneas.Std.IScalar.val Aeneas.Std.IScalar.ofIntCore
  simp only [BitVec.toInt_ofFin]
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  rw [hnum]
  have hmod : x % 2 ^ 64 = x := Int.emod_eq_of_lt hx0 (by nlinarith [hxlt])
  rw [hmod, Int.toNat_of_nonneg hx0]
  have hb1 : ((2 ^ 64 : ℕ) : ℤ) / 2 = 2 ^ 63 := by norm_num
  have hb2 : (((2 ^ 64 : ℕ) : ℤ) + 1) / 2 = 2 ^ 63 := by norm_num
  have e1 : -(((2 ^ 64 : ℕ) : ℤ) / 2) ≤ x := by rw [hb1]; linarith [hx0]
  have e2 : x < (((2 ^ 64 : ℕ) : ℤ) + 1) / 2 := by rw [hb2]; exact hxlt
  rw [Int.bmod_eq_of_le e1 e2]

/-- Value of a successful addition (exact, when the result is a small nonnegative integer). -/
theorem add_val {a b : Aeneas.Std.I64} (h : a + b = ok c)
    (h0 : 0 ≤ a.val + b.val) (hlt : a.val + b.val < 2 ^ 63) :
    c.val = a.val + b.val := by
  rw [show (a + b) = Aeneas.Std.IScalar.add a b from rfl] at h
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk at h
  rw [Aeneas.Std.Result.ofOption.eq_def] at h
  simp only [Aeneas.Std.IScalar.tryMkOpt] at h
  by_cases hbound : IScalar.check_bounds IScalarTy.I64 (↑a + ↑b) = true
  · rw [dif_pos hbound] at h
    have hc : c = IScalar.ofIntCore (↑a + ↑b) _ := (Aeneas.Std.Result.ok.injEq.mp h).symm
    rw [hc]
    exact val_ofIntCore _ _ h0 hlt
  · rw [dif_neg hbound] at h
    exact absurd h (by simp)

/-- Value of a successful subtraction (exact, when the result is a small nonnegative integer). -/
theorem sub_val {a b : Aeneas.Std.I64} (h : a - b = ok c)
    (h0 : 0 ≤ a.val - b.val) (hlt : a.val - b.val < 2 ^ 63) :
    c.val = a.val - b.val := by
  rw [show (a - b) = Aeneas.Std.IScalar.sub a b from rfl] at h
  unfold Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk at h
  rw [Aeneas.Std.Result.ofOption.eq_def] at h
  simp only [Aeneas.Std.IScalar.tryMkOpt] at h
  by_cases hbound : IScalar.check_bounds IScalarTy.I64 (↑a - ↑b) = true
  · rw [dif_pos hbound] at h
    have hc : c = IScalar.ofIntCore (↑a - ↑b) _ := (Aeneas.Std.Result.ok.injEq.mp h).symm
    rw [hc]
    exact val_ofIntCore _ _ h0 hlt
  · rw [dif_neg hbound] at h
    exact absurd h (by simp)

/-- Value of a successful remainder operation (exact, when the divisor is nonzero
and the dividend is nonnegative). -/
theorem rem_val {a b : Aeneas.Std.I64} (h : a % b = ok c)
    (hb0 : b.val ≠ 0) (ha : 0 ≤ a.val) :
    c.val = a.val % b.val := by
  rw [show (a % b) = Aeneas.Std.IScalar.rem a b from rfl] at h
  unfold Aeneas.Std.IScalar.rem at h
  split at h
  · rename_i hbne
    have hc := (Aeneas.Std.Result.ok.injEq.mp h).symm
    rw [hc]
    show (a.bv.srem b.bv).toInt = a.val % b.val
    rw [BitVec.toInt_srem]
    exact Int.tmod_eq_emod_of_nonneg ha
  · exact absurd h (by simp)

/-- The bounds check for a 64-bit scalar succeeds when the integer is in `[0, 2^63)`. -/
theorem check_bounds_eq_true_of_nonneg {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 2 ^ 63) :
    IScalar.check_bounds IScalarTy.I64 x = true := by
  unfold IScalar.check_bounds
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  rw [hnum, decide_eq_true_iff]
  refine ⟨?_, ?_⟩
  · have : (2:ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
    rw [this]; nlinarith [h0]
  · simpa using hlt

/-- Subtraction succeeds and yields the expected value, when the result is in range. -/
theorem sub_ok {a b : Aeneas.Std.I64} (h0 : 0 ≤ a.val - b.val) (hlt : a.val - b.val < 2 ^ 63) :
    ∃ c : Aeneas.Std.I64, a - b = ok c ∧ c.val = a.val - b.val := by
  rw [show (a - b) = Aeneas.Std.IScalar.sub a b from rfl]
  unfold Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk
  rw [Aeneas.Std.Result.ofOption.eq_def]
  simp only [Aeneas.Std.IScalar.tryMkOpt]
  by_cases hbound : IScalar.check_bounds IScalarTy.I64 (↑a - ↑b) = true
  · refine ⟨IScalar.ofIntCore (↑a - ↑b) (IScalar.check_bounds_imp_inBounds hbound), ?_, ?_⟩
    · rw [dif_pos hbound]
    · exact val_ofIntCore _ _ h0 hlt
  · exact absurd (check_bounds_eq_true_of_nonneg h0 hlt) hbound

/-- Addition succeeds and yields the expected value, when the result is in range. -/
theorem add_ok {a b : Aeneas.Std.I64} (h0 : 0 ≤ a.val + b.val) (hlt : a.val + b.val < 2 ^ 63) :
    ∃ c : Aeneas.Std.I64, a + b = ok c ∧ c.val = a.val + b.val := by
  rw [show (a + b) = Aeneas.Std.IScalar.add a b from rfl]
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk
  rw [Aeneas.Std.Result.ofOption.eq_def]
  simp only [Aeneas.Std.IScalar.tryMkOpt]
  by_cases hbound : IScalar.check_bounds IScalarTy.I64 (↑a + ↑b) = true
  · refine ⟨IScalar.ofIntCore (↑a + ↑b) (IScalar.check_bounds_imp_inBounds hbound), ?_, ?_⟩
    · rw [dif_pos hbound]
    · exact val_ofIntCore _ _ h0 hlt
  · exact absurd (check_bounds_eq_true_of_nonneg h0 hlt) hbound

/-- Remainder succeeds and yields the expected value, when the divisor is nonzero
and the dividend is nonnegative. -/
theorem rem_ok {a b : Aeneas.Std.I64} (hb0 : b.val ≠ 0) (ha : 0 ≤ a.val) :
    ∃ c : Aeneas.Std.I64, a % b = ok c ∧ c.val = a.val % b.val := by
  rw [show (a % b) = Aeneas.Std.IScalar.rem a b from rfl]
  unfold Aeneas.Std.IScalar.rem
  split
  · rename_i hbne
    refine ⟨a.bv.srem b.bv#iscalar, rfl, ?_⟩
    show (a.bv.srem b.bv).toInt = a.val % b.val
    rw [BitVec.toInt_srem]
    exact Int.tmod_eq_emod_of_nonneg ha
  · rename_i hbne
    exfalso
    apply hbne
    rw [bne_iff_ne]
    intro hbz
    exact hb0 hbz

end DevAddDigits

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
  sorry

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
  have h1 : (1#i64 : Aeneas.Std.I64).val = 1 := by decide
  have h9 : (9#i64 : Aeneas.Std.I64).val = 9 := by decide
  unfold Aegis.AddDigits.add_digits at hr
  rw [if_neg (by intro h; rw [h] at hlo; simp at hlo)] at hr
  obtain ⟨m, hm, hmval⟩ := DevAddDigits.sub_ok (a := num) (b := 1#i64)
    (by rw [h1]; omega) (by rw [h1]; omega)
  rw [hm] at hr
  have key1 : (do let i ← ok m; let i1 ← i % 9#i64; 1#i64 + i1)
      = (do let i1 ← m % 9#i64; 1#i64 + i1) := bind_tc_ok m _
  have hr2 : (do let i1 ← m % 9#i64; 1#i64 + i1) = ok r := key1.symm.trans hr
  obtain ⟨k, hk, hkval⟩ := DevAddDigits.rem_ok (a := m) (b := 9#i64)
    (by rw [h9]; norm_num) (by rw [h1] at hmval; omega)
  rw [hk] at hr2
  have key2 : (do let i2 ← ok k; 1#i64 + i2)
      = ((1#i64 + k : Result Aeneas.Std.I64)) := bind_tc_ok k _
  have hr3 : ((1#i64 + k : Result Aeneas.Std.I64)) = ok r := key2.symm.trans hr2
  rw [h1] at hmval
  rw [h9] at hkval
  have hk8 : k.val ≤ 8 := by omega
  have hk0 : 0 ≤ k.val := by omega
  obtain ⟨c, hc, hcval⟩ := DevAddDigits.add_ok (a := 1#i64) (b := k)
    (by rw [h1]; linarith)
    (by rw [h1]; omega)
  have hrc : r = c := by
    have : (ok r : Result Aeneas.Std.I64) = ok c := hr3.symm.trans hc
    exact Aeneas.Std.Result.ok.injEq.mp this
  rw [hrc]
  rw [h1] at hcval
  omega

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
