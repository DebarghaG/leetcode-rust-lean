import Aegis.AddDigits.Code.Funs

/-
Proof of `spec_6` (add-digits).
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

-- PROBE
open Aeneas.Std in
#print Aeneas.Std.IScalar.rem
#check @Aeneas.Std.IScalar.div
#print Aeneas.Std.IScalar.div



open Aeneas.Std in
/-- If an integer `n` fits in a signed 64-bit word, then `tryMk I64 n` succeeds and its
value is `n`. -/
private theorem tryMk_I64_val (n : ℤ) (h : -2 ^ 63 ≤ n ∧ n < 2 ^ 63) :
    ∃ c : Aeneas.Std.I64, IScalar.tryMk Aeneas.Std.IScalarTy.I64 n = ok c ∧ c.val = n := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  rw [hb] at *
  simp only [Aeneas.Std.IScalar.check_bounds]
  rw [dif_pos (by norm_num; exact h)]
  exact ⟨_, rfl, Aeneas.Std.IScalar.ofInt_val_eq h⟩

open Aeneas.Std in
/-- Value of a successful `sub` on `I64`. -/
private theorem sub_val_of (a b : Aeneas.Std.I64)
    (h : -2 ^ 63 ≤ a.val - b.val ∧ a.val - b.val < 2 ^ 63) :
    ∃ c : Aeneas.Std.I64, a - b = ok c ∧ c.val = a.val - b.val := by
  have heq : a - b = IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val - b.val) := rfl
  exact tryMk_I64_val _ h |>.imp (fun c hc => ⟨heq.trans hc.1, hc.2⟩)

open Aeneas.Std in
/-- Value of a successful `mod` on `I64` with nonzero divisor. -/
private theorem mod_val_of (a b : Aeneas.Std.I64) (ha : 0 ≤ a.val) (hb0 : b.val ≠ 0) :
    ∃ c : Aeneas.Std.I64, a % b = ok c ∧ c.val = a.val % b.val := by
  have heq : a % b = a.rem b := rfl
  unfold Aeneas.Std.IScalar.rem at heq
  have hbne : b.bv ≠ (0 : BitVec 64) := by
    intro hcontra
    apply hb0
    show b.bv.toInt = 0
    rw [hcontra]; simp
  rw [heq]
  split
  · next h =>
    refine ⟨_, rfl, ?_⟩
    show (a.bv.srem b.bv).toInt = a.val % b.val
    rw [BitVec.toInt_srem]
    show a.val.tmod b.val = a.val % b.val
    rw [Int.tmod_eq_emod_of_nonneg ha]
  · next h =>
    exact absurd (by simpa [ne_eq] using h) hb0

open Aeneas.Std in
/-- Value of a successful `add` on `I64`. -/
private theorem add_val_of (a b : Aeneas.Std.I64)
    (h : -2 ^ 63 ≤ a.val + b.val ∧ a.val + b.val < 2 ^ 63) :
    ∃ c : Aeneas.Std.I64, a + b = ok c ∧ c.val = a.val + b.val := by
  have heq : a + b = IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val + b.val) := rfl
  exact tryMk_I64_val _ h |>.imp (fun c hc => ⟨heq.trans hc.1, hc.2⟩)

open Aeneas.Std in
/-- If the value of an `I64` is zero, the element is `0#i64`. -/
private theorem val_zero_eq (num : Aeneas.Std.I64) (h : num.val = 0) :
    num = 0#i64 := by
  obtain ⟨bv⟩ := num
  have hbv : bv = (0#i64 : Aeneas.Std.I64).bv := by
    have hto : bv.toInt = (0#i64 : Aeneas.Std.I64).bv.toInt := h
    exact BitVec.toInt_inj.mp hto
  rw [hbv]

/-- Whenever add_digits(num) returns a result r, r ≡ num (mod 9); equivalently, num - r is divisible by 9.
  Preconditions: num is a 64-bit integer with 0 <= num <= 2147483647. -/
theorem spec_6 (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r) :
    (9 : ℤ) ∣ num.val - r.val := by
  unfold Aegis.AddDigits.add_digits at hr
  by_cases hnum : num = 0#i64
  · -- num = 0 case: r = 0
    subst hnum
    rw [if_pos rfl] at hr
    simp only [Result.ok.injEq] at hr
    rw [← hr]; simp
  · -- num ≠ 0 case
    rw [if_neg hnum] at hr
    -- num.val ≥ 1 since num ≠ 0 and 0 ≤ num.val
    have hnum1 : 1 ≤ num.val := by
      rcases lt_or_eq_of_le hlo with h | h
      · omega
      · exact absurd (val_zero_eq num h.symm) hnum
    have h1val : ((1#i64 : Aeneas.Std.I64)).val = 1 := rfl
    have h9val : ((9#i64 : Aeneas.Std.I64)).val = 9 := rfl
    -- num - 1#i64 succeeds
    obtain ⟨i, hi, hiv⟩ := sub_val_of num (1#i64)
      (by rw [h1val]; constructor <;> omega)
    have hiv0 : 0 ≤ i.val := by rw [hiv]; omega
    -- i % 9#i64 succeeds
    obtain ⟨i1, hi1, hi1v⟩ := mod_val_of i (9#i64) hiv0 (by rw [h9val]; norm_num)
    have hi1b : i1.val ≤ 8 := by
      rw [hi1v]
      have hgoal : i.val % (9 : ℤ) ≤ 8 := by
        have hlt := Int.emod_lt_of_pos (a := i.val) (show (0 : ℤ) < (9 : ℤ) by norm_num)
        omega
      exact hgoal
    have hi1nn : 0 ≤ i1.val := by
      rw [hi1v]
      exact Int.emod_nonneg _ (by rw [h9val]; norm_num)
    -- 1#i64 + i1 succeeds
    obtain ⟨r', hr', hr'v⟩ := add_val_of (1#i64) i1
      (by rw [h1val]; constructor <;> omega)
    -- identify r' with r: the do-block reduces definitionally to ok r'
    have hblock : (do
        let i ← num - 1#i64
        let i1 ← i % 9#i64
        1#i64 + i1) = ok r' := by
      have inner : ((i % 9#i64) >>= fun i1 => (1#i64 + i1)) = ok r' := by
        calc ((i % 9#i64) >>= fun i1 => (1#i64 + i1))
            = (ok i1 >>= fun i1 => (1#i64 + i1)) := congrArg (fun f => f) (congrArg (· >>= _) hi1)
          _ = (1#i64 + i1) := bind_tc_ok i1 _
          _ = ok r' := hr'
      calc (do let i ← num - 1#i64; let i1 ← i % 9#i64; 1#i64 + i1)
          = ((num - 1#i64) >>= fun i => (i % 9#i64) >>= fun i1 => 1#i64 + i1) := rfl
        _ = (ok i >>= fun i => (i % 9#i64) >>= fun i1 => 1#i64 + i1) := by rw [hi]
        _ = (i % 9#i64) >>= fun i1 => 1#i64 + i1 := bind_tc_ok i _
        _ = ok r' := inner
    rw [hblock] at hr
    have hreq : r = r' := by
      have h : (ok r' : Aeneas.Std.Result Aeneas.Std.I64) = ok r := hr
      simp only [Result.ok.injEq] at h
      exact h.symm
    rw [hreq, hr'v, hi1v, hiv, h1val, h9val]
    -- goal: 9 ∣ num.val - (1 + ((num.val - 1) % 9))
    have key : num.val - (1 + (num.val - 1) % 9) = 9 * ((num.val - 1) / 9) := by
      omega
    rw [key]
    exact Dvd.intro _ rfl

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
