import Aegis.AddDigits.Code.Funs

/-
Proof of `spec_3` (add-digits).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.AddDigits.add_digits`

LeetCode problem `add-digits`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace Dev.AddDigits

theorem pow64 : (2:ℤ)^(64-1) = 9223372036854775808 := by norm_num

/-- I64 bounds predicate. -/
def InRange (x : ℤ) : Prop := -2^(64-1) ≤ x ∧ x < 2^(64-1)

theorem InRange.numBits {x : ℤ} (h : InRange x) :
    -2^(Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2^(Aeneas.Std.IScalarTy.I64.numBits - 1) := by
  show -2^(64-1) ≤ x ∧ x < 2^(64-1)
  exact h

/-- `tryMk` on a value in range produces `ok (ofIntCore x _)`. -/
theorem tryMk_eq_ok {x : ℤ} (h : InRange x) :
    IScalar.tryMk IScalarTy.I64 x = ok (IScalar.ofIntCore x (InRange.numBits h)) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  simp only [IScalar.check_bounds, decide_eq_true_eq]
  rw [dif_pos (InRange.numBits h)]
  rfl

/-- The `.val` of `ofIntCore x` for `x` in range is `x`. -/
theorem ofIntCore_val {x : ℤ} (h : InRange x) :
    (IScalar.ofIntCore x (InRange.numBits h)).val = x :=
  IScalar.ofInt_val_eq (InRange.numBits h)

/-- The constant `1#i64` has value `1`. -/
theorem one_val : (1#i64 : Std.I64).val = 1 :=
  IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 1
    (of_decide_eq_true (id (Eq.refl true))))

/-- The constant `9#i64` has value `9`. -/
theorem nine_val : (9#i64 : Std.I64).val = 9 := by decide

/-- The constant `0#i64` has value `0`. -/
theorem zero_val : (0#i64 : Std.I64).val = 0 := by decide

/-- The admissible range fits in I64 bounds. -/
theorem range_bounds {x : ℤ} (hlo : 0 ≤ x) (hhi : x ≤ 2147483647) :
    InRange x := by
  unfold InRange
  rw [pow64]
  omega

/-- `sub` on I64 is `tryMk` of the integer difference. -/
theorem sub_eq_tryMk (a b : Std.I64) :
    IScalar.sub a b = IScalar.tryMk IScalarTy.I64 (a.val - b.val) := by
  unfold IScalar.sub
  rfl

/-- `add` on I64 is `tryMk` of the integer sum. -/
theorem add_eq_tryMk (a b : Std.I64) :
    IScalar.add a b = IScalar.tryMk IScalarTy.I64 (a.val + b.val) := by
  unfold IScalar.add
  rfl

/-- The `rem` operation on I64 with constant `9` is `tryMk` of the integer
    remainder. -/
theorem rem_eq_tryMk {w1 : Std.I64} (hw : 0 ≤ w1.val) :
    w1 % 9#i64 = IScalar.tryMk IScalarTy.I64 (w1.val % 9) := by
  have hrange : InRange (w1.val % 9) := by
    show -2^(64-1) ≤ w1.val % 9 ∧ w1.val % 9 < 2^(64-1)
    rw [pow64]; omega
  have hrem : w1 % 9#i64 = ok ((IScalar.mk (w1.bv.srem (9#i64).bv) : Std.I64)) := by
    show IScalar.rem w1 (9#i64) = _
    unfold IScalar.rem
    exact «match».isOk.mp rfl
  have hval : (IScalar.mk (w1.bv.srem (9#i64).bv) : Std.I64).val = w1.val % 9 := by
    show (w1.bv.srem (9#i64).bv).toInt = _
    rw [BitVec.toInt_srem]
    have h9 : (9#i64 : Std.I64).bv.toInt = 9 := by decide
    show w1.val.tmod (9#i64).bv.toInt = _
    rw [h9]
    exact Int.tmod_eq_emod_of_nonneg hw
  rw [hrem]
  have hval2 : (IScalar.ofIntCore (w1.val % 9) (InRange.numBits hrange)).val = w1.val % 9 :=
    ofIntCore_val hrange
  have heq : (IScalar.mk (w1.bv.srem (9#i64).bv) : Std.I64)
      = IScalar.ofIntCore (w1.val % 9) (InRange.numBits hrange) := by
    apply IScalar.val_eq_imp
    rw [hval2]; exact hval
  rw [heq, tryMk_eq_ok hrange]

/-- Subtraction in range produces `ok`. -/
theorem sub_eq_ok {a b : Std.I64} (h : InRange (a.val - b.val)) :
    a - b = ok (IScalar.ofIntCore (a.val - b.val) (InRange.numBits h)) := by
  show IScalar.sub a b = _
  rw [sub_eq_tryMk]
  exact tryMk_eq_ok h

/-- Addition in range produces `ok`. -/
theorem add_eq_ok {a b : Std.I64} (h : InRange (a.val + b.val)) :
    a + b = ok (IScalar.ofIntCore (a.val + b.val) (InRange.numBits h)) := by
  show IScalar.add a b = _
  rw [add_eq_tryMk]
  exact tryMk_eq_ok h

/-- Remainder in range produces `ok`. -/
theorem rem_eq_ok {w1 : Std.I64} (hw : 0 ≤ w1.val) (h : InRange (w1.val % 9)) :
    w1 % 9#i64 = ok (IScalar.ofIntCore (w1.val % 9) (InRange.numBits h)) := by
  rw [rem_eq_tryMk hw]
  exact tryMk_eq_ok h

/-- The value `num.val - 1` is in range when `1 ≤ num.val ≤ 2147483647`. -/
theorem sub_one_range {num : Std.I64} (h1 : 1 ≤ num.val) (hhi : num.val ≤ 2147483647) :
    InRange (num.val - 1) := by
  apply range_bounds
  · omega
  · omega

/-- `num - 1#i64 = ok (ofIntCore (num.val - 1) _)` when `1 ≤ num.val`. -/
theorem sub_one_eq_ok {num : Std.I64} (h1 : 1 ≤ num.val) (hhi : num.val ≤ 2147483647) :
    (num - 1#i64 : Result Std.I64)
      = ok (IScalar.ofIntCore (num.val - 1) (InRange.numBits (sub_one_range h1 hhi))) := by
  have hrange : InRange (num.val - (1#i64 : Std.I64).val) := by
    show -2^(64-1) ≤ num.val - (1#i64 : Std.I64).val ∧ num.val - (1#i64 : Std.I64).val < 2^(64-1)
    rw [one_val, pow64]; omega
  exact sub_eq_ok hrange

end Dev.AddDigits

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
  unfold Aegis.AddDigits.add_digits at hr
  rcases eq_or_ne num (0#i64) with h | h
  · subst h
    rw [if_pos rfl] at hr
    simp only [Result.ok.injEq] at hr
    subst hr
    rw [Dev.AddDigits.zero_val]
    norm_num
  · -- num ≠ 0, so 1 ≤ num.val
    have h1 : 1 ≤ num.val := by
      rcases lt_or_eq_of_le hlo with hlt | heq
      · omega
      · exfalso
        apply h
        apply IScalar.val_eq_imp
        rw [Dev.AddDigits.zero_val]
        omega
    -- reduce the first bind: num - 1#i64 = ok w1
    rw [Dev.AddDigits.sub_one_eq_ok h1 hhi] at hr
    rw [if_neg h] at hr
    -- hr : (do let i ← ok w1; let i1 ← i % 9#i64; 1#i64 + i1) = ok r
    -- abstract the specific ofIntCore term to a variable w1
    generalize hw1def : IScalar.ofIntCore (num.val - 1)
        (Dev.AddDigits.InRange.numBits (Dev.AddDigits.sub_one_range h1 hhi)) = w1 at hr
    have hw1val : w1.val = num.val - 1 := by
      rw [← hw1def]; exact Dev.AddDigits.ofIntCore_val (Dev.AddDigits.InRange.numBits
        (Dev.AddDigits.sub_one_range h1 hhi))
    have hw1nonneg : 0 ≤ w1.val := by rw [hw1val]; omega
    have hmodrange : Dev.AddDigits.InRange (w1.val % 9) := by
      apply Dev.AddDigits.range_bounds <;> omega
    -- reduce the first bind: Bind.bind (ok w1) f = f w1
    simp only [bind_ok] at hr
    -- hr : (do let i1 ← w1 % 9#i64; 1#i64 + i1) = ok r
    rw [Dev.AddDigits.rem_eq_ok hw1nonneg hmodrange] at hr
    set w2 : Std.I64 := IScalar.ofIntCore (w1.val % 9)
      (Dev.AddDigits.InRange.numBits hmodrange) with hw2def
    have hw2val : w2.val = w1.val % 9 := Dev.AddDigits.ofIntCore_val hmodrange
    -- reduce the add bind
    simp only [bind_ok] at hr
    have hw2nonneg : 0 ≤ w2.val := by rw [hw2val]; omega
    have hw2le : w2.val ≤ 8 := by rw [hw2val]; omega
    have h1val : (1#i64 : Std.I64).val = 1 := Dev.AddDigits.one_val
    have haddrange : Dev.AddDigits.InRange ((1#i64 : Std.I64).val + w2.val) := by
      apply Dev.AddDigits.range_bounds
      · omega
      · omega
    rw [Dev.AddDigits.add_eq_ok haddrange] at hr
    -- hr : ok (ofIntCore (1.val + w2.val) _) = ok r
    simp only [Result.ok.injEq] at hr
    subst hr
    have hval : (IScalar.ofIntCore ((1#i64 : Std.I64).val + w2.val)
        (Dev.AddDigits.InRange.numBits haddrange)).val
        = (1#i64 : Std.I64).val + w2.val := Dev.AddDigits.ofIntCore_val haddrange
    rw [hval, Dev.AddDigits.one_val, hw2val, hw1val]
    omega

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
