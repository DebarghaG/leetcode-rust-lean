import Aegis.AddDigits.Code.Funs

/-
Proof of `spec_8` (add-digits).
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

open Data.Coinductive in
theorem ok_inj' {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by
  unfold Aeneas.Std.Result at h
  exact (ret_inj (E := α) (α := RustEffect)).mp h

/-- `tryMk` of an in-range 64-bit integer succeeds and has the right value. -/
theorem tryMk_eq_ok (m : ℤ) (h1 : -2 ^ 63 ≤ m) (h2 : m < 2 ^ 63) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 m
      = ok (Aeneas.Std.IScalar.ofIntCore m ⟨by
          rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega, by
          rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega⟩) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 m = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]
    simp only [decide_eq_true_eq]
    exact ⟨h1, h2⟩
  simp only [hb, _root_.dite_true]
  rfl

open Aeneas.Std in
/-- Value computation for `add_digits` on positive, in-range inputs. -/
theorem add_digits_val (num : Aeneas.Std.I64) (hpos : 1 ≤ num.val)
    (hhi : num.val ≤ 2147483647) :
    Aegis.AddDigits.add_digits num
      = ok (Aeneas.Std.IScalar.ofIntCore (1 + (num.val - 1) % 9)
          (show -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ 1 + (num.val - 1) % 9 ∧
            1 + (num.val - 1) % 9 < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) from by
            rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega)) := by
  unfold Aegis.AddDigits.add_digits
  have hnum : num ≠ (0#i64) := by
    intro h; rw [h] at hpos; simp at hpos
  rw [if_neg hnum]
  -- sub: num - 1 = tryMk (num.val - 1) = ok (ofIntCore (num.val-1))
  have hsub : num - (1#i64) = ok (Aeneas.Std.IScalar.ofIntCore (num.val - 1)
      (show -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ num.val - 1 ∧
        num.val - 1 < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) from by
        rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega)) := by
    show Aeneas.Std.IScalar.sub num (1#i64) = _
    unfold Aeneas.Std.IScalar.sub
    have h1 : ((1#i64 : Aeneas.Std.I64).val : ℤ) = 1 := by decide
    rw [h1]
    rw [tryMk_eq_ok]
    · omega
    · omega
  rw [hsub, bind_ok]
  -- rem: i % 9 = ok (i.bv.srem (9#i64).bv)
  have hrem : (Aeneas.Std.IScalar.ofIntCore (num.val - 1)
      (show -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ num.val - 1 ∧
        num.val - 1 < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) from by
        rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega)) % (9#i64)
      = ok (Aeneas.Std.IScalar.ofIntCore ((num.val - 1) % 9)
          (show -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ (num.val - 1) % 9 ∧
            (num.val - 1) % 9 < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) from by
            rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega)) := by
    show Aeneas.Std.IScalar.rem _ (9#i64) = _
    unfold Aeneas.Std.IScalar.rem
    have h9 : ((9#i64 : Aeneas.Std.I64).val : ℤ) ≠ 0 := by decide
    rw [if_pos (by simp [h9])]
    congr 1
    apply IScalar.val_eq_imp
    rw [IScalar.ofInt_val_eq]
    show (((IScalar.ofIntCore ((num.val : ℤ) - 1) _).bv.srem (9#i64).bv#iscalar).bv).toInt
        = ((num.val : ℤ) - 1) % 9
    rw [BitVec.toInt_srem]
    have ha : ((IScalar.ofIntCore ((num.val : ℤ) - 1)
        (show -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ (num.val : ℤ) - 1 ∧
          (num.val : ℤ) - 1 < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) from by
          rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega)).bv).toInt
        = (num.val : ℤ) - 1 := IScalar.ofInt_val_eq _
    have hb : ((9#i64 : Aeneas.Std.I64).bv).toInt = 9 := by decide
    rw [ha, hb]
    have hnn : (0 : ℤ) ≤ (num.val : ℤ) - 1 := by omega
    exact Int.tmod_eq_emod_of_nonneg hnn
  rw [hrem, bind_ok]
  -- add: 1#i64 + ofIntCore ((num.val-1)%9) = tryMk (1 + (num.val-1)%9)
  show Aeneas.Std.IScalar.add (1#i64)
      (Aeneas.Std.IScalar.ofIntCore ((num.val - 1) % 9) _) = _
  unfold Aeneas.Std.IScalar.add
  have h1 : ((1#i64 : Aeneas.Std.I64).val : ℤ) = 1 := by decide
  rw [tryMk_eq_ok]
  · congr 1
    apply IScalar.val_eq_imp
    simp only [IScalar.ofInt_val_eq, h1]
  · simp only [IScalar.ofInt_val_eq, h1]; omega
  · simp only [IScalar.ofInt_val_eq, h1]; omega

def digitSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 10 + digitSum ((n + 1) / 10)
termination_by n => n
decreasing_by omega

/-- Value of `i64OfInt` on nonnegative integers below 2^63. -/
theorem i64OfInt_val (n : ℤ) (hn : 0 ≤ n) (hn2 : n < 2 ^ 63) :
    (i64OfInt n).val = n := by
  show (BitVec.ofNat 64 n.toNat).toInt = n
  rw [BitVec.toInt_ofNat']
  have htn : (n.toNat : ℤ) = n := by omega
  have hlt : (n.toNat : ℤ) < 2 ^ 63 := by omega
  rw [Int.bmod_pos]
  · rw [Int.emod_eq_of_lt] <;> omega
  · push_cast; omega

/-- `digitSum` is congruent to its argument modulo 9. -/
theorem digitSum_mod : ∀ m : ℕ, (digitSum m : ℤ) ≡ (m : ℤ) [ZMOD 9] := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [digitSum]
    | k + 1 =>
      have hlt : (k + 1) / 10 < k + 1 := by omega
      have ihq := ih ((k + 1) / 10) hlt
      set a : ℕ := (k + 1) / 10 with ha
      set b : ℕ := (k + 1) % 10 with hb
      have hdecomp : (k + 1 : ℤ) = 10 * (a : ℤ) + (b : ℤ) := by
        have := Nat.div_add_mod (k + 1) 10
        push_cast [ha, hb]; omega
      have hstep1 : (digitSum (k + 1) : ℤ) ≡ ((b : ℤ) + (a : ℤ)) [ZMOD 9] := by
        have heqn : digitSum (k + 1) = b + digitSum a := by
          rw [ha, hb]; simp only [digitSum]
        have heq : (digitSum (k + 1) : ℤ) = (b : ℤ) + (digitSum a : ℤ) := by
          exact_mod_cast heqn
        rw [heq]
        exact ihq.add_left (b : ℤ)
      have hstep2 : ((b : ℤ) + (a : ℤ)) ≡ (k + 1 : ℤ) [ZMOD 9] := by
        rw [hdecomp]
        have h3 : (10 : ℤ) * (a : ℤ) + (b : ℤ) ≡ 1 * (a : ℤ) + (b : ℤ) [ZMOD 9] :=
          Int.ModEq.add_right _ (Int.ModEq.mul_right (a : ℤ) (by decide))
        have h4 : (1 : ℤ) * (a : ℤ) + (b : ℤ) = (b : ℤ) + (a : ℤ) := by ring
        rw [h4] at h3
        exact h3.symm
      exact hstep1.trans hstep2

/-- `digitSum` of a positive number is positive. -/
theorem digitSum_pos : ∀ m : ℕ, 0 < m → 0 < digitSum m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    match m with
    | 0 => omega
    | k + 1 =>
      simp only [digitSum]
      show 0 < (k + 1) % 10 + digitSum ((k + 1) / 10)
      rcases Nat.eq_zero_or_pos ((k + 1) / 10) with hz | hp
      · rw [hz]; simp [digitSum]
        -- (k+1) < 10 so digit is (k+1) > 0
        have : (k + 1) % 10 = k + 1 := by omega
        omega
      · have := ih ((k + 1) / 10) (by omega) hp
        omega

/-- `digitSum m ≤ m`. -/
theorem digitSum_le : ∀ m : ℕ, digitSum m ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [digitSum]
    | k + 1 =>
      simp only [digitSum]
      have hlt : (k + 1) / 10 < k + 1 := by omega
      have := ih ((k + 1) / 10) hlt
      have hdm := Nat.div_add_mod (k + 1) 10
      omega

/-- Whenever add_digits(num) returns a result r, r is the digital root of num: r = 0 if num = 0, and r = 1 + ((num - 1) mod 9) if num > 0. Equivalently, for num > 0, r is the unique integer with 1 <= r <= 9 and r ≡ num (mod 9).
  Preconditions: num is a 64-bit integer with 0 <= num <= 2147483647. -/
theorem spec_1 (num : Aeneas.Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 2147483647)
    (r : Aeneas.Std.I64) (hr : Aegis.AddDigits.add_digits num = ok r) :
    (num.val = 0 → r.val = 0) ∧ (0 < num.val → r.val = 1 + (num.val - 1) % 9) := by
  by_cases h : num = (0#i64)
  · subst h
    have hd : Aegis.AddDigits.add_digits (0#i64) = ok (0#i64) := by
      unfold Aegis.AddDigits.add_digits
      simp
    rw [hd] at hr
    have hr0 : (0#i64) = r := ok_inj' hr
    constructor
    · intro _; rw [← hr0]; rfl
    · intro hpos; exact absurd hpos (by simp)
  · have hpos : 0 < num.val := by
      rcases lt_or_eq_of_le hlo with hp | hz
      · exact hp
      · exact absurd (IScalar.val_eq_imp num (0#i64) (by rw [← hz]; rfl)) h
    have hval := add_digits_val num hpos hhi
    rw [hval] at hr
    have heq := ok_inj' hr
    have hrval : r.val = 1 + (num.val - 1) % 9 := by
      rw [← heq, IScalar.ofInt_val_eq]
    exact ⟨fun hnum => absurd hnum (by omega), fun _ => hrval⟩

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
  -- positivity of n
  have hnpos : 1 ≤ n.val := by omega
  -- value of add_digits n
  have hrv : r.val = 1 + (n.val - 1) % 9 := by
    have hval := add_digits_val n hnpos hhi
    rw [hval] at hr
    have heq := ok_inj' hr
    rw [← heq, IScalar.ofInt_val_eq]
  -- properties of S = digitSum n.val.toNat
  set S : ℕ := digitSum n.val.toNat with hS
  have hSpos : 1 ≤ S := digitSum_pos _ (by omega)
  have hSle : S ≤ n.val.toNat := digitSum_le _
  have hSlt : S < 2 ^ 63 := by
    have : n.val.toNat ≤ 2147483647 := by omega
    omega
  -- value of (i64OfInt S).val
  have hival : (i64OfInt (S : ℤ)).val = S := by
    rw [i64OfInt_val (S : ℤ) (by positivity) (by exact_mod_cast hSlt)]
  -- value of add_digits (i64OfInt S)
  have hrv' : r'.val = 1 + ((i64OfInt S).val - 1) % 9 := by
    have hhi' : (i64OfInt (S : ℤ)).val ≤ 2147483647 := by
      rw [hival]; omega
    have hval := add_digits_val (i64OfInt (S : ℤ)) (by rw [hival]; omega) hhi'
    rw [hval] at hr'
    have heq := ok_inj' hr'
    rw [← heq, IScalar.ofInt_val_eq]
  -- congruence: S ≡ n.val mod 9
  have hcong : (S : ℤ) ≡ (n.val : ℤ) [ZMOD 9] := by
    rw [hS]
    have := digitSum_mod n.val.toNat
    rw [Int.ModEq] at this ⊢
    have hcast : ((n.val.toNat : ℤ)) = (n.val : ℤ) := by
      omega
    rw [hcast] at this
    exact this
  -- show r.val = r'.val
  have hrr : r.val = r'.val := by
    rw [hrv, hrv', hival]
    -- 1 + (n.val-1)%9 = 1 + (S-1)%9
    have hmod : ((n.val : ℤ) - 1) % 9 = ((S : ℤ) - 1) % 9 := by
      have hc := hcong
      rw [Int.ModEq] at hc
      omega
    omega
  exact IScalar.val_eq_imp _ _ hrr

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
