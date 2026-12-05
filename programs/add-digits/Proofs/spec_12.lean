import Aegis.AddDigits.Code.Funs

/-
Proof of `spec_12` (add-digits).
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

/-- Value of a successfully created `I64` from an in-range integer. -/
theorem val_ofIntCore (x : ℤ) (hx : 0 ≤ x) (h : x < 2 ^ (63 : ℕ)) :
    (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 x
      (by refine ⟨?_, by simpa using h⟩; have hnum : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
          rw [hnum]; exact le_trans (neg_nonpos.mpr (by positivity)) hx)).val = x := by
  unfold Aeneas.Std.IScalar.val Aeneas.Std.IScalar.ofIntCore
  show ((⟨(x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat, _⟩ : BitVec 64)).toInt = x
  have hnum : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  have hmod : x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits = x := by
    rw [hnum]; exact Int.emod_eq_of_lt hx (lt_trans h (by norm_num))
  have htn : (x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat = x.toNat := by
    rw [hmod]
  have hbproof : (x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat < 2 ^ 64 := by
    rw [htn]; nlinarith [Int.toNat_of_nonneg hx, hx, h]
  let b : BitVec 64 := ⟨(x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat, hbproof⟩
  have hlt : 2 * BitVec.toNat b < 2 ^ 64 := by
    show 2 * (x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat < 2 ^ 64
    rw [htn]; nlinarith [Int.toNat_of_nonneg hx, hx, h]
  rw [show ((⟨(x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat, _⟩ : BitVec 64)) = b from rfl,
    BitVec.toInt_eq_toNat_of_lt (n := 64) hlt]
  show (x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat = x
  rw [htn]
  exact Int.toNat_of_nonneg hx

/-- `tryMk` returns `ok` when the value is in range, with the right value. -/
theorem tryMk_of_inrange (x : ℤ) (h : -2 ^ (63 : ℕ) ≤ x ∧ x < 2 ^ (63 : ℕ)) :
    (Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x :
      Aeneas.Std.Result Aeneas.Std.I64) =
      ok (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 x (by simpa using h)) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hcond : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
    show decide (-2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ x ∧
      x < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) = true
    rw [decide_eq_true_iff]; exact_mod_cast h
  rw [dif_pos hcond]
  rfl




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

/-- Subtraction of two `I64` values as a result, in terms of `tryMk`. -/
theorem i64_sub_eq (a b : Aeneas.Std.I64) :
    (a - b : Aeneas.Std.Result Aeneas.Std.I64) =
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val - b.val) := rfl

/-- Addition of two `I64` values as a result, in terms of `tryMk`. -/
theorem i64_add_eq (a b : Aeneas.Std.I64) :
    (a + b : Aeneas.Std.Result Aeneas.Std.I64) =
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val + b.val) := rfl

/-- Reduction of a `bind` with a successful `ok` value. -/
theorem bind_ok_reduce {α β : Type} (a : α) (f : α → Aeneas.Std.Result β)
    (b : β) (h : (Aeneas.Std.bind (Aeneas.Std.Result.ok a) f) = Aeneas.Std.Result.ok b) :
    f a = Aeneas.Std.Result.ok b := by
  have heq : (Aeneas.Std.bind (Aeneas.Std.Result.ok a) f) = f a := Std.pure_bind a f
  rw [heq] at h; exact h

/-- Whenever add_digits(num) returns a result r, r is the smallest positive integer d such that num - d is divisible by 9.
  Preconditions: 0 < num <= 2147483647. -/
theorem spec_12 (num : Aeneas.Std.I64) (hlo : 0 < num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r) :
    0 < r.val ∧ (9 : ℤ) ∣ num.val - r.val ∧
      ∀ d : ℤ, 0 < d → (9 : ℤ) ∣ num.val - d → r.val ≤ d := by
  unfold Aegis.AddDigits.add_digits at hr
  -- num ≠ 0 since 0 < num.val
  have hnum0 : num ≠ 0#i64 := by
    intro h; rw [h] at hlo; simp at hlo
  rw [if_neg hnum0] at hr
  -- num - 1 is in range
  have hsub : (num - 1#i64 : Aeneas.Std.Result Aeneas.Std.I64) =
      ok (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (num.val - 1)
        (by refine ⟨?_, by simpa using (by omega : num.val - 1 < 2 ^ (63:ℕ))⟩;
            have : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
            rw [this]; exact le_trans (neg_nonpos.mpr (by positivity)) (by omega))) := by
    rw [i64_sub_eq]
    exact tryMk_of_inrange _ ⟨by simpa using (by omega : (-2:ℤ) ^ (63:ℕ) ≤ num.val - 1),
      by simpa using (by omega : num.val - 1 < 2 ^ (63:ℕ))⟩
  rw [hsub] at hr
  replace hr := bind_ok_reduce _ _ _ hr
  -- now i = ofIntCore (num.val - 1); its value is num.val - 1
  set i : Aeneas.Std.I64 := @Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (num.val - 1) _ with hi
  have hiv : i.val = num.val - 1 := val_ofIntCore (num.val - 1) (by omega) (by omega)
  -- i % 9 = ok of the srem value
  have hmod : (i % 9#i64 : Aeneas.Std.Result Aeneas.Std.I64) =
      ok (@Aeneas.Std.IScalar.mk Aeneas.Std.IScalarTy.I64
        (i.bv.srem (9#i64).bv : BitVec 64)) := by
    show (i.rem (9#i64) : Aeneas.Std.Result Aeneas.Std.I64) = _
    unfold Aeneas.Std.IScalar.rem
    rw [if_pos (by decide)]
  rw [hmod] at hr
  replace hr := bind_ok_reduce _ _ _ hr
  set i1 : Aeneas.Std.I64 := @Aeneas.Std.IScalar.mk Aeneas.Std.IScalarTy.I64
    (i.bv.srem (9#i64).bv : BitVec 64) with hi1
  -- value of i1
  have hi1v : i1.val = (num.val - 1) % 9 := by
    show (i.bv.srem (9#i64).bv).toInt = (num.val - 1) % 9
    rw [BitVec.toInt_srem]
    show i.val.tmod (9#i64).val = (num.val - 1) % 9
    rw [hiv, Int.tmod_eq_emod_of_nonneg (by omega)]
    have : (9#i64 : Aeneas.Std.I64).val = 9 := rfl
    rw [this]
  -- 1 + i1
  have hadd : (1#i64 + i1 : Aeneas.Std.Result Aeneas.Std.I64) =
      ok (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (1 + i1.val)
        (by refine ⟨?_, by simpa using (by omega : (1:ℤ) + i1.val < 2 ^ (63:ℕ))⟩;
            have : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
            rw [this]; exact le_trans (neg_nonpos.mpr (by positivity)) (by omega))) := by
    rw [i64_add_eq]
    exact tryMk_of_inrange _ ⟨by simpa using (by omega : (-2:ℤ) ^ (63:ℕ) ≤ 1 + i1.val),
      by simpa using (by omega : (1:ℤ) + i1.val < 2 ^ (63:ℕ))⟩
  rw [hadd] at hr
  -- now r = ofIntCore (1 + i1.val)
  have hreq : (@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 (1 + i1.val) _) = r :=
    Result.ok.injEq.mp hr
  have rval : r.val = 1 + i1.val := by
    rw [← hreq]; exact val_ofIntCore (1 + i1.val) (by omega) (by omega)
  rw [hi1v] at rval
  refine ⟨by omega, ?_, ?_⟩
  · -- 9 ∣ num.val - r.val
    rw [rval]; omega
  · intro d hd hdiv
    rw [rval]; omega

theorem spec_12_neg :
    ¬ (∀ (num : Aeneas.Std.I64) (hlo : 0 < num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r), 0 < r.val ∧ (9 : ℤ) ∣ num.val - r.val ∧
      ∀ d : ℤ, 0 < d → (9 : ℤ) ∣ num.val - d → r.val ≤ d) := by
  sorry

end AegisSpec.AddDigits
