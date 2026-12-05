import Aegis.AddDigits.Code.Funs

/-
Proof of `spec_7` (add-digits).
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

-- Helper: val of ofInt
theorem ofInt_val_aux (x : ℤ) (h : -2^63 ≤ x ∧ x ≤ 2^63 - 1) :
    (Aeneas.Std.I64.ofInt x h).val = x :=
  Aeneas.Std.IScalar.ofInt_val_eq (by rw [Aeneas.Std.IScalarTy.I64_numBits_eq]; exact ⟨h.1, by omega⟩)

-- Helper: tryMk in bounds equals ok of ofInt
theorem tryMk_eq_ok_aux (x : ℤ) (h : -2^63 ≤ x ∧ x ≤ 2^63 - 1) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x
      = Result.ok (Aeneas.Std.I64.ofInt x h) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt Aeneas.Std.Result.ofOption
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [decide_eq_true_eq, Aeneas.Std.IScalarTy.I64_numBits_eq]
    refine ⟨?_, ?_⟩ <;> omega
  simp only [hb, dif_pos, if_true]

-- Helper: sub in bounds
theorem sub_eq_ok_aux (x y : Aeneas.Std.I64)
    (h : -2^63 ≤ (↑x : ℤ) - ↑y ∧ (↑x : ℤ) - ↑y ≤ 2^63 - 1) :
    x.sub y = Result.ok (Aeneas.Std.I64.ofInt ((↑x : ℤ) - ↑y) h) := by
  unfold Aeneas.Std.IScalar.sub
  exact tryMk_eq_ok_aux _ h

-- Helper: add in bounds
theorem add_eq_ok_aux (x y : Aeneas.Std.I64)
    (h : -2^63 ≤ (↑x : ℤ) + ↑y ∧ (↑x : ℤ) + ↑y ≤ 2^63 - 1) :
    x.add y = Result.ok (Aeneas.Std.I64.ofInt ((↑x : ℤ) + ↑y) h) := by
  unfold Aeneas.Std.IScalar.add
  exact tryMk_eq_ok_aux _ h

-- Helper: rem when divisor nonzero
theorem rem_eq_ok_aux (x y : Aeneas.Std.I64) (hy : (↑y : ℤ) ≠ 0) :
    ∃ w : Aeneas.Std.I64, x.rem y = Result.ok w ∧ w.val = (x.bv.srem y.bv).toInt := by
  unfold Aeneas.Std.IScalar.rem
  have hybv : ((↑y : ℤ) != 0) = true := by
    by_cases h0 : (↑y : ℤ) = 0
    · exact absurd h0 hy
    · simp [h0]
  rw [if_pos hybv]
  refine ⟨_, rfl, ?_⟩
  rfl

#print Aeneas.Std.instHModIScalarResult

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
  unfold Aegis.AddDigits.add_digits at hr
  rcases eq_or_ne num (0#i64) with hz | hnz
  · subst hz
    simp only [if_true, Result.ok.injEq] at hr
    subst hr
    rfl
  · -- nonzero case
    simp only [if_neg hnz] at hr
    -- num ≠ 0 ⇒ num.val ≥ 1
    have hval_ne : num.val ≠ 0 := by
      intro hv
      exact hnz (Aeneas.Std.IScalar.val_eq_imp num 0#i64 hv)
    -- the divisor literal
    set d9 : Aeneas.Std.I64 := 9#i64 with hd9
    have hd9val : d9.val = 9 := rfl
    have hd9ne : ((d9 : Aeneas.Std.I64) : ℤ) ≠ 0 := by rw [hd9val]; norm_num
    -- bounds for sub
    obtain ⟨w1, hw1eq, hw1val⟩ : ∃ w1 : Aeneas.Std.I64, num - (1#i64) = Result.ok w1 ∧ w1.val = num.val - 1 := by
      have hw := sub_eq_ok_aux num (1#i64) ⟨by simp; omega, by simp; omega⟩
      refine ⟨_, hw, ?_⟩
      exact ofInt_val_aux ((num : ℤ) - 1) ⟨by omega, by omega⟩
    rw [hw1eq, bind_ok] at hr
    -- bounds for rem (9 ≠ 0)
    obtain ⟨w2, hw2eq, hw2val⟩ := rem_eq_ok_aux w1 d9 hd9ne
    have hmod : w1 % d9 = Result.ok w2 := hw2eq
    rw [hmod, bind_ok] at hr
    -- w2.val = (num.val - 1) tmod 9, and its bounds
    have hw2tmod : w2.val = (num.val - 1).tmod 9 := by
      rw [hw2val]
      rw [show ((w1.bv.srem d9.bv)).toInt = w1.bv.toInt.tmod d9.bv.toInt from
          BitVec.toInt_srem _ _]
      have h9v : d9.bv.toInt = 9 := rfl
      have hnv : w1.bv.toInt = num.val - 1 := hw1val
      rw [h9v, hnv]
    have hw2bd : 0 ≤ w2.val ∧ w2.val < 9 := by
      rw [hw2tmod]
      refine ⟨Int.tmod_nonneg 9 (by omega), ?_⟩
      have := Int.tmod_lt_of_pos (num.val - 1) (show (0 : ℤ) < 9 by norm_num)
      omega
    -- bounds for add
    obtain ⟨w3, hw3eq, hw3val⟩ : ∃ w3 : Aeneas.Std.I64, (1#i64) + w2 = Result.ok w3 ∧ w3.val = 1 + w2.val := by
      have h1val : ((1#i64 : Aeneas.Std.I64) : ℤ) = 1 := rfl
      have hw := add_eq_ok_aux (1#i64) w2 ⟨by rw [h1val]; omega, by rw [h1val]; omega⟩
      refine ⟨_, hw, ?_⟩
      have hv1 : ((1#i64 : Aeneas.Std.I64) : ℤ) = 1 := rfl
      rw [ofInt_val_aux (((1#i64 : Aeneas.Std.I64) : ℤ) + (w2 : ℤ)) ⟨by omega, by omega⟩, hv1]
    have hadd3 : (1#i64) + w2 = Result.ok w3 := hw3eq
    rw [hadd3] at hr
    rw [Result.ok.injEq] at hr
    subst hr
    omega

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
