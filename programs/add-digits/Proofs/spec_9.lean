import Aegis.AddDigits.Code.Funs
import Aeneas

/-
Proof of `spec_9` (add-digits).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AddDigits.Reduce

-- reduction lemmas for `add_digits`

/-!
Reduction lemmas for `Aegis.AddDigits.add_digits`, used to prove the specification.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.AddDigits.Reduce

theorem bind_ok (x : α) (f : α → Result β) :
    Aeneas.Std.bind (ok x) f = f x := by
  simp

/-- `tryMk` under the bounds check reduces to `ok (ofIntCore …)`. -/
theorem tryMk_eq_ok {ty : Aeneas.Std.IScalarTy} (x : ℤ)
    (h : -2 ^ (ty.numBits - 1) ≤ x ∧ x < 2 ^ (ty.numBits - 1))
    (hb : Aeneas.Std.IScalar.check_bounds ty x = true) :
    Aeneas.Std.IScalar.tryMk ty x = ok (Aeneas.Std.IScalar.ofIntCore x h) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos hb]
  rfl

/-- The bounds check for a value coming from a 64-bit integer in range is true. -/
theorem check_bounds_I64 {x : ℤ} (hlo : -2 ^ 63 ≤ x) (hhi : x < 2 ^ 63) :
    Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
  unfold Aeneas.Std.IScalar.check_bounds
  rw [decide_eq_true_eq]
  have h64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  rw [h64]
  constructor <;> omega

/-- Value of the literal `1#i64` as an integer is `1`. -/
theorem val_one_i64 : ((1#i64).val : ℤ) = 1 :=
  Aeneas.Std.IScalar.ofInt_val_eq
    (Aeneas.Std.IScalar.bound_suffices Aeneas.Std.IScalarTy.I64 1
      (of_decide_eq_true (id (Eq.refl true))))

/-- Reduction of subtraction by one when the result is in range, stated with an
existential result so the bounding proof term does not pollute later rewrites. -/
theorem sub_one_eq_ok (a : Aeneas.Std.I64) (hlo : 0 ≤ a.val) (hhi : a.val ≤ 2147483647) :
    ∃ i0 : Aeneas.Std.I64, a - 1#i64 = ok i0 ∧ i0.val = (a.val : ℤ) - 1 := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore ((a.val : ℤ) - 1) ?_, ?_, ?_⟩
  · have hl : (a.val : ℤ) ≥ 0 := by exact_mod_cast hlo
    have hh : (a.val : ℤ) ≤ 2147483647 := by exact_mod_cast hhi
    have hv : ((1#i64).val : ℤ) = 1 := val_one_i64
    have h64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
    refine ⟨?_, ?_⟩ <;> rw [h64] <;> omega
  · show Aeneas.Std.IScalar.sub a (1#i64) = _
    unfold Aeneas.Std.IScalar.sub
    apply tryMk_eq_ok
    apply check_bounds_I64
    · have hl : (a.val : ℤ) ≥ 0 := by exact_mod_cast hlo
      have hv : ((1#i64).val : ℤ) = 1 := val_one_i64
      omega
    · have hh : (a.val : ℤ) ≤ 2147483647 := by exact_mod_cast hhi
      have hv : ((1#i64).val : ℤ) = 1 := val_one_i64
      omega
  · exact Aeneas.Std.IScalar.ofInt_val_eq _

/-- Reduction of modulo by nine when the dividend is nonnegative, stated existentially. -/
theorem mod_nine_eq_ok (i : Aeneas.Std.I64) (hlo : 0 ≤ i.val) :
    ∃ i1 : Aeneas.Std.I64, i % 9#i64 = ok i1 ∧ i1.val = (i.val : ℤ) % 9 := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore ((i.val : ℤ) % 9) ?_, ?_, ?_⟩
  · have hl : (i.val : ℤ) ≥ 0 := by exact_mod_cast hlo
    have hm : (i.val : ℤ) % 9 ≥ 0 := Int.emod_nonneg _ (by norm_num)
    have hh : (i.val : ℤ) % 9 < 9 := Int.emod_lt_of_pos _ (by norm_num)
    have h64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
    have hbig : (9 : ℤ) ≤ 2 ^ 63 := by norm_num
    rw [h64]; constructor <;> omega
  · show i.rem 9#i64 = _
    unfold Aeneas.Std.IScalar.rem
    rw [if_pos (by decide)]
    congr 1
    apply IScalar.val_eq_imp
    show (i.bv.srem (9#i64).bv).toInt = _
    rw [BitVec.toInt_srem]
    have h9 : ((9#i64).bv.toInt : ℤ) = 9 := by exact rfl
    rw [h9]
    show (i.bv.toInt : ℤ).tmod 9 = ((Aeneas.Std.IScalar.ofIntCore ((i.val : ℤ) % 9) _ : Aeneas.Std.I64) : ℤ)
    rw [Aeneas.Std.IScalar.ofInt_val_eq]
    show (i.val : ℤ).tmod 9 = (i.val : ℤ) % 9
    exact Int.tmod_eq_emod_of_nonneg (by exact_mod_cast hlo)
  · exact Aeneas.Std.IScalar.ofInt_val_eq _

/-- Reduction of the scalar addition on `ok` values. -/
theorem result_add_ok (a b : Aeneas.Std.I64)
    (hb : -2 ^ 63 ≤ (a.val : ℤ) + (b.val : ℤ) ∧ (a.val : ℤ) + (b.val : ℤ) < 2 ^ 63) :
    (@HAdd.hAdd Aeneas.Std.I64 Aeneas.Std.I64
      (Aeneas.Std.Result Aeneas.Std.I64) (@Aeneas.Std.instHAddIScalarResult _) a b)
      = ok (Aeneas.Std.IScalar.ofIntCore ((a.val : ℤ) + (b.val : ℤ))
          (by have hb64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
              rw [hb64]; exact hb)) := by
  show Aeneas.Std.IScalar.add a b = _
  unfold Aeneas.Std.IScalar.add
  apply tryMk_eq_ok
  apply check_bounds_I64
  · exact hb.1
  · exact hb.2

open Aeneas.Std Data.Coinductive in
/-- Injectivity of `ok` on the coinductive `Result` type. -/
theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by
  unfold Result ok at h
  exact ret_inj.mp h

/-- Characterization of the result value of `add_digits` for positive inputs. -/
theorem add_digits_val (a : Aeneas.Std.I64) (hlo : 1 ≤ a.val) (hhi : a.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : add_digits a = ok r) :
    r.val = 1 + (a.val - 1) % 9 := by
  -- a ≠ 0
  have hane : a ≠ 0#i64 := by
    intro h
    rw [h] at hlo
    simp at hlo
  unfold add_digits at hr
  rw [if_neg hane] at hr
  obtain ⟨i0, hi0, hi0val⟩ := sub_one_eq_ok a (by omega) hhi
  rw [hi0] at hr
  rw [bind_ok i0] at hr
  obtain ⟨i1, hi1, hi1val⟩ := mod_nine_eq_ok i0 (by rw [hi0val]; omega)
  rw [hi1] at hr
  rw [bind_ok i1] at hr
  -- now hr : (1#i64 + i1 : Result I64) = ok r
  -- bounds on the sum (1).val + i1.val
  have hi1bound : (0:ℤ) ≤ i1.val ∧ i1.val < 9 := by
    rw [hi1val]; constructor
    · exact Int.emod_nonneg _ (by norm_num)
    · exact Int.emod_lt_of_pos _ (by norm_num)
  have hbound : -2 ^ 63 ≤ ((1#i64).val : ℤ) + (i1.val : ℤ) ∧
      ((1#i64).val : ℤ) + (i1.val : ℤ) < 2 ^ 63 := by
    have h1 : ((1#i64).val : ℤ) = 1 := val_one_i64
    rw [h1]; constructor <;> omega
  rw [result_add_ok (1#i64) i1 hbound] at hr
  -- now hr : ok (ofIntCore (...)) = ok r
  have heq : (Aeneas.Std.IScalar.ofIntCore (((1#i64).val : ℤ) + (i1.val : ℤ))
      (by have hb64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
          rw [hb64]; exact hbound)) = r :=
    by
      exact ok_inj hr
  -- compute val
  have hval : ((Aeneas.Std.IScalar.ofIntCore (((1#i64).val : ℤ) + (i1.val : ℤ))
      (by have hb64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
          rw [hb64]; exact hbound)) : Aeneas.Std.I64).val
      = ((1#i64).val : ℤ) + (i1.val : ℤ) :=
    Aeneas.Std.IScalar.ofInt_val_eq _
  rw [heq] at hval
  have h1 : ((1#i64).val : ℤ) = 1 := val_one_i64
  rw [hval, h1, hi1val, hi0val]

theorem i64OfInt_val (n : ℤ) (hn : 0 ≤ n) (hn64 : n < 2 ^ 63) :
    (Aeneas.Std.IScalar.mk (BitVec.ofNat 64 n.toNat) : Aeneas.Std.I64).val = n := by
  show (BitVec.ofNat 64 n.toNat).toInt = n
  rw [BitVec.toInt_ofNat']
  have h1 : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
  rw [h1]
  rw [Int.bmod_eq_of_le] <;> push_cast <;> omega

end Aegis.AddDigits.Reduce

end -- Aegis.AddDigits.Reduce

/-!
# Specifications of `Aegis.AddDigits.add_digits`

LeetCode problem `add-digits`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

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
  -- value of the argument `num + 9` as a 64-bit integer
  have hval9 : (i64OfInt (num.val + 9)).val = num.val + 9 := by
    have hnn : (0 : ℤ) ≤ num.val + 9 := by positivity
    have h := Aegis.AddDigits.Reduce.i64OfInt_val (num.val + 9) hnn (by push_cast; omega)
    exact h
  -- result value for num
  have hr_val : r.val = 1 + (num.val - 1) % 9 :=
    Aegis.AddDigits.Reduce.add_digits_val num hlo (by omega) r hr
  -- result value for num + 9
  have hr'_val : r'.val = 1 + ((num.val + 9) - 1) % 9 := by
    have h := Aegis.AddDigits.Reduce.add_digits_val (i64OfInt (num.val + 9))
      (by rw [hval9]; omega) (by rw [hval9]; omega) r' hr'
    rw [hval9] at h
    exact h
  -- the two mod-9 terms agree
  have hmod : (num.val - 1) % 9 = ((num.val + 9) - 1) % 9 := by omega
  have : r.val = r'.val := by rw [hr_val, hr'_val, hmod]
  exact Aeneas.Std.IScalar.val_eq_imp r r' this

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
