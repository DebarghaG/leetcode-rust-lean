import Aegis.AddDigits.Code.Funs

/-
Proof of `spec_10` (add-digits).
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


/-- Value of a successful `I64` subtraction. -/
theorem i64_sub_ok (a b : Aeneas.Std.I64)
    (h : -2 ^ 63 ≤ a.val - b.val ∧ a.val - b.val < 2 ^ 63) :
    (a - b : Aeneas.Std.Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) =
      Aeneas.Std.Result.ok (Aeneas.Std.IScalar.ofIntCore (a.val - b.val)
        ⟨by simpa using h.1, by simpa using h.2⟩) := by
  show Aeneas.Std.IScalar.sub a b = _
  unfold Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.IScalar.check_bounds
  have hb : decide (-2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) ≤ a.val - b.val ∧
      a.val - b.val < 2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1)) = true := by
    rw [decide_eq_true_eq]; exact h
  rw [dif_pos hb]
  rfl

/-- Value of a successful `I64` addition. -/
theorem i64_add_ok (a b : Aeneas.Std.I64)
    (h : -2 ^ 63 ≤ a.val + b.val ∧ a.val + b.val < 2 ^ 63) :
    (a + b : Aeneas.Std.Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) =
      Aeneas.Std.Result.ok (Aeneas.Std.IScalar.ofIntCore (a.val + b.val)
        ⟨by simpa using h.1, by simpa using h.2⟩) := by
  show Aeneas.Std.IScalar.add a b = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.IScalar.check_bounds
  have hb : decide (-2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) ≤ a.val + b.val ∧
      a.val + b.val < 2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1)) = true := by
    rw [decide_eq_true_eq]; exact h
  rw [dif_pos hb]
  rfl

/-- The value of a successful `I64` modulo, when the divisor is nonzero. -/
theorem i64_mod_val (a b : Aeneas.Std.I64) (hb : b.val ≠ 0) (ha : 0 ≤ a.val) :
    ∃ c : Aeneas.Std.I64,
      (a % b : Aeneas.Std.Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) =
        Aeneas.Std.Result.ok c ∧ c.val = a.val % b.val := by
  refine ⟨Aeneas.Std.IScalar.mk (a.bv.srem b.bv), ?_, ?_⟩
  · show Aeneas.Std.IScalar.rem a b = _
    unfold Aeneas.Std.IScalar.rem
    split
    · rfl
    · exfalso
      rename_i h
      apply hb
      simp at h
      exact h
  · show (a.bv.srem b.bv).toInt = a.val % b.val
    rw [BitVec.toInt_srem]
    exact Int.tmod_eq_emod_of_nonneg ha

def i64OfInt (n : ℤ) : Aeneas.Std.I64 :=
  Aeneas.Std.IScalar.mk (BitVec.ofNat 64 n.toNat)

def digitSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 10 + digitSum ((n + 1) / 10)
termination_by n => n
decreasing_by omega

theorem i64_val_inj {ty : Aeneas.Std.IScalarTy} (x : ℤ)
    (h : -2 ^ (ty.numBits - 1) ≤ x ∧ x < 2 ^ (ty.numBits - 1)) (a : Aeneas.Std.IScalar ty)
    (hv : (Aeneas.Std.IScalar.ofIntCore x h).val = a.val) :
    (Aeneas.Std.IScalar.ofIntCore x h) = a :=
  Aeneas.Std.IScalar.val_eq_imp (Aeneas.Std.IScalar.ofIntCore x h) a hv

theorem i64_ofIntCore_val {ty : Aeneas.Std.IScalarTy} (a : Aeneas.Std.IScalar ty)
    (h : -2 ^ (ty.numBits - 1) ≤ a.val ∧ a.val < 2 ^ (ty.numBits - 1)) :
    Aeneas.Std.IScalar.ofIntCore a.val h = a := by
  apply i64_val_inj
  rw [Aeneas.Std.IScalar.ofInt_val_eq h]

/-- The value of an `I64` is bounded. -/
theorem i64_bound (a : Aeneas.Std.I64) : -2 ^ 63 ≤ a.val ∧ a.val < 2 ^ 63 := by
  constructor
  · have := BitVec.le_toInt (w := 64) a.bv
    simpa using this
  · have := BitVec.toInt_lt (w := 64) (x := a.bv)
    simpa using this

theorem i64_zero_eq : (0#i64 : Aeneas.Std.I64).val = 0 := rfl

/-- Two `I64` values with equal `.val` are equal. -/
theorem i64_ext {a b : Aeneas.Std.I64} (h : a.val = b.val) : a = b :=
  Aeneas.Std.IScalar.val_eq_imp a b h

/-- Compute the `add_digits` do-block from abstract intermediate values. -/
theorem compute_block (w c y : Aeneas.Std.I64)
    (hw : w % 9#i64 = Aeneas.Std.Result.ok c)
    (hadd : (1#i64 : Aeneas.Std.I64) + c = Aeneas.Std.Result.ok y) :
    (do let i ← (Aeneas.Std.Result.ok w : Aeneas.Std.Result (Aeneas.Std.I64));
        let i1 ← i % 9#i64; 1#i64 + i1 :
        Aeneas.Std.Result (Aeneas.Std.I64)) = Aeneas.Std.Result.ok y := by
  show ((Aeneas.Std.Result.ok w) >>= fun i => (i % 9#i64 >>= fun i1 => (1#i64 + i1))) = _
  rw [bind_tc_ok, hw, bind_tc_ok, hadd]

/-- For `x` with `0 ≤ x.val ≤ 9`, `add_digits x = ok x`. -/
theorem add_digits_small (x : Aeneas.Std.I64) (hxlo : 0 ≤ x.val) (hx : x.val ≤ 9) :
    Aegis.AddDigits.add_digits x = Aeneas.Std.Result.ok x := by
  have hbound := i64_bound x
  unfold Aegis.AddDigits.add_digits
  by_cases hx0 : x = 0#i64
  · rw [if_pos hx0, hx0]
  · rw [if_neg hx0]
    have h1 : (1 : ℤ) ≤ x.val := by
      rcases lt_or_eq_of_le hxlo with h | h
      · omega
      · exact absurd (i64_ext (by rw [i64_zero_eq, ← h])) hx0
    have hv1 : (1#i64 : Aeneas.Std.I64).val = 1 := rfl
    have hv9 : (9#i64 : Aeneas.Std.I64).val = 9 := rfl
    -- the intermediate subtraction value
    have hsub := i64_sub_ok x (1#i64) ⟨by rw [hv1]; nlinarith, by rw [hv1]; nlinarith⟩
    set w := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (x.val - (1#i64).val)
      ⟨by show -2 ^ 63 ≤ x.val - (1#i64).val; rw [hv1]; nlinarith,
         by show x.val - (1#i64).val < 2 ^ 63; rw [hv1]; nlinarith⟩ with hw
    -- w.val = x.val - 1
    have hwval : w.val = x.val - 1 := by
      rw [hw]; exact Aeneas.Std.IScalar.ofInt_val_eq _
    have hb9 : ((9#i64 : Aeneas.Std.I64)).val ≠ 0 := by rw [hv9]; norm_num
    have ha1 : (0 : ℤ) ≤ w.val := by rw [hwval]; omega
    -- the modulo value
    have hmod := i64_mod_val w (9#i64) hb9 ha1
    obtain ⟨c, hc, hcval⟩ := hmod
    have hcv : c.val = x.val - 1 := by
      rw [hcval, hv9, hwval]; omega
    -- the final addition
    have hadd := i64_add_ok (1#i64) c ⟨by rw [hv1, hcv]; omega, by rw [hv1, hcv]; nlinarith⟩
    -- the ofIntCore value equals x
    have hxeq : Aeneas.Std.IScalar.ofIntCore ((1#i64 : Aeneas.Std.I64).val + c.val)
        ⟨by show -2 ^ 63 ≤ (1#i64 : Aeneas.Std.I64).val + c.val; rw [hv1, hcv]; omega,
           by show (1#i64 : Aeneas.Std.I64).val + c.val < 2 ^ 63; rw [hv1, hcv]; nlinarith⟩ = x := by
      apply i64_ext
      rw [Aeneas.Std.IScalar.ofInt_val_eq]; rw [hv1, hcv]; omega
    rw [hxeq] at hadd
    -- assemble
    rw [hsub]
    exact compute_block w c x hc hadd

/-- For `x` with `1 ≤ x.val`, `add_digits x = ok (ofIntCore (1 + (x.val - 1) % 9))`. -/
theorem add_digits_eq_of_pos (x : Aeneas.Std.I64) (hx : (1 : ℤ) ≤ x.val) :
    Aegis.AddDigits.add_digits x =
      Aeneas.Std.Result.ok (Aeneas.Std.IScalar.ofIntCore (1 + (x.val - 1) % 9)
        ⟨by show -2 ^ 63 ≤ (1 : ℤ) + (x.val - 1) % 9; omega,
            by show (1 : ℤ) + (x.val - 1) % 9 < 2 ^ 63; omega⟩) := by
  have hbound := i64_bound x
  unfold Aegis.AddDigits.add_digits
  rw [if_neg (by
    intro hx0
    have hv0 : x.val = 0 := by rw [hx0, i64_zero_eq]
    omega)]
  have hv1 : (1#i64 : Aeneas.Std.I64).val = 1 := rfl
  have hv9 : (9#i64 : Aeneas.Std.I64).val = 9 := rfl
  have hsub := i64_sub_ok x (1#i64) ⟨by rw [hv1]; nlinarith, by rw [hv1]; nlinarith⟩
  set w := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (x.val - (1#i64).val)
    ⟨by show -2 ^ 63 ≤ x.val - (1#i64).val; rw [hv1]; nlinarith,
       by show x.val - (1#i64).val < 2 ^ 63; rw [hv1]; nlinarith⟩ with hw
  have hwval : w.val = x.val - 1 := by
    rw [hw]; exact Aeneas.Std.IScalar.ofInt_val_eq _
  have hb9 : ((9#i64 : Aeneas.Std.I64)).val ≠ 0 := by rw [hv9]; norm_num
  have ha1 : (0 : ℤ) ≤ w.val := by rw [hwval]; omega
  have hmod := i64_mod_val w (9#i64) hb9 ha1
  obtain ⟨c, hc, hcval⟩ := hmod
  have hcv : c.val = (x.val - 1) % 9 := by
    rw [hcval, hv9, hwval]
  have hlo9 : (0 : ℤ) ≤ 1 + (x.val - 1) % 9 := by
    have : (0 : ℤ) ≤ (x.val - 1) % 9 := by omega
    omega
  have hhi9 : 1 + (x.val - 1) % 9 ≤ 9 := by omega
  have h2 : (9 : ℤ) < 2 ^ 63 := by norm_num
  have hadd := i64_add_ok (1#i64) c ⟨by rw [hv1, hcv]; omega, by rw [hv1, hcv]; omega⟩
  have hceq : Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        ((1#i64 : Aeneas.Std.I64).val + c.val)
      ⟨by show -2 ^ 63 ≤ (1#i64 : Aeneas.Std.I64).val + c.val; rw [hv1, hcv]; omega,
         by show (1#i64 : Aeneas.Std.I64).val + c.val < 2 ^ 63; rw [hv1, hcv]; omega⟩ =
      Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (1 + (x.val - 1) % 9)
        ⟨by show -2 ^ 63 ≤ (1 : ℤ) + (x.val - 1) % 9; omega,
            by show (1 : ℤ) + (x.val - 1) % 9 < 2 ^ 63; omega⟩ := by
    apply i64_ext
    rw [Aeneas.Std.IScalar.ofInt_val_eq, hv1, hcv]
    exact (Aeneas.Std.IScalar.ofInt_val_eq _).symm
  rw [hceq] at hadd
  rw [hsub]
  exact compute_block w c _ hc hadd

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
  by_cases hx0 : num = 0#i64
  · -- num = 0 : then r = 0, and add_digits 0 = ok 0
    subst hx0
    have h0 := add_digits_small (0#i64) (by simp [i64_zero_eq]) (by simp [i64_zero_eq])
    rw [h0] at hr
    have hr0 : r = 0#i64 := by
      have := hr.symm
      simpa using this
    rw [hr0]
    exact add_digits_small (0#i64) (by simp [i64_zero_eq]) (by simp [i64_zero_eq])
  · -- num ≠ 0, so 1 ≤ num.val
    have h1 : (1 : ℤ) ≤ num.val := by
      rcases lt_or_eq_of_le hlo with h | h
      · omega
      · exact absurd (i64_ext (by rw [i64_zero_eq, ← h])) hx0
    have heq := add_digits_eq_of_pos num h1
    rw [heq] at hr
    -- r equals the ofIntCore value
    set rv := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
      (1 + (num.val - 1) % 9)
      ⟨by show -2 ^ 63 ≤ (1 : ℤ) + (num.val - 1) % 9; omega,
          by show (1 : ℤ) + (num.val - 1) % 9 < 2 ^ 63; omega⟩ with hrv
    have hrval : r.val = 1 + (num.val - 1) % 9 := by
      have hrr := hr.symm
      rw [Result.ok.injEq] at hrr
      rw [hrr, hrv]
      exact Aeneas.Std.IScalar.ofInt_val_eq _
    have hlo9 : (0 : ℤ) ≤ 1 + (num.val - 1) % 9 := by
      have : (0 : ℤ) ≤ (num.val - 1) % 9 := by omega
      omega
    have hhi9 : 1 + (num.val - 1) % 9 ≤ 9 := by omega
    exact add_digits_small r (by rw [hrval]; omega) (by rw [hrval]; omega)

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
