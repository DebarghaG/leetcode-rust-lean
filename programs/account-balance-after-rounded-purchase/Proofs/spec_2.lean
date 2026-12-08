import Aegis.AccountBalanceAfterPurchase.Code.Funs

/-
Proof of `spec_2` (account-balance-after-rounded-purchase).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AccountBalanceAfterPurchase.Ring

/-!
# Helper lemmas for Aeneas I64 arithmetic operations

These lemmas characterise the `Aeneas.Std.Result`-valued arithmetic operations on
`Aeneas.Std.I64` in terms of the mathematical integer value, under the assumption
that the operands lie in the 64-bit signed range.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.AccountBalanceAfterPurchase.Ring

/-- The 64-bit signed range bounds. -/
def inRange64 (x : ℤ) : Prop :=
  -2 ^ (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 - 1) ≤ x ∧
    x < 2 ^ (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 - 1)

theorem check_bounds_true_of_inRange {x : ℤ} (h : inRange64 x) :
    Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
  unfold Aeneas.Std.IScalar.check_bounds
  simp only [Aeneas.Std.IScalarTy.numBits]
  rw [decide_eq_true_eq]
  exact h

/-- `tryMk` on an in-range value yields `ok` with the given core element. -/
theorem tryMk_eq_ok_of_inRange {x : ℤ} (h : inRange64 x) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x
      = ok (Aeneas.Std.IScalar.ofIntCore x h) := by
  have hb := check_bounds_true_of_inRange h
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  simp only [dif_pos hb]
  rfl

/-- `tryMk` on an out-of-range value yields the overflow error. -/
theorem tryMk_eq_fail_of_not_inRange {x : ℤ} (h : ¬ inRange64 x) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x = fail Error.integerOverflow := by
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = false := by
    unfold Aeneas.Std.IScalar.check_bounds
    simp only [Aeneas.Std.IScalarTy.numBits]
    rw [decide_eq_false_iff_not]
    exact h
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have : ¬ (Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true) := by
    rw [hb]; decide
  simp only [dif_neg this]
  rfl

/-- The `.val` of a 64-bit scalar equals its underlying integer. -/
theorem val_eq (x : Aeneas.Std.I64) : (x : ℤ) = x.val := rfl

/-- The `.val` of a core-built element recovers the integer, in range. -/
theorem val_ofIntCore {x : ℤ} (h : inRange64 x) :
    (Aeneas.Std.IScalar.ofIntCore x h).val = x := by
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  simp only [Aeneas.Std.IScalarTy.numBits]
  rw [BitVec.toInt_eq_toNat_cond]
  obtain ⟨h1, h2⟩ := h
  have hpos : (0:ℤ) < 2 ^ 64 := by norm_num
  have hnn : (0:ℤ) ≤ x % 2 ^ 64 := Int.emod_nonneg x (by norm_num)
  have hlt : x % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos x hpos
  have hcast : ((x % 2 ^ 64).toNat : ℤ) = x % 2 ^ 64 := Int.toNat_of_nonneg hnn
  norm_num at h1 h2 ⊢
  split
  · rename_i hc; omega
  · omega

/-- A small nonnegative integer is its own value modulo `2^64`. -/
theorem bmod_pow64_eq_self (x : ℤ) (h0 : 0 ≤ x) (hm : x < 2 ^ 63) :
    x.bmod (2 ^ 64) = x := by
  have hxM : x < (18446744073709551616 : ℤ) := by
    have : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
    linarith
  have hlt : x % (18446744073709551616 : ℤ) = x :=
    Int.emod_eq_of_lt h0 hxM
  rw [Int.bmod_def]
  push_cast
  rw [hlt]
  split <;> omega

/-- Addition in the Result monad equals `tryMk` of the sum of values. -/
theorem add_eq (x y : Aeneas.Std.I64) :
    (x + y) = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val + y.val) := rfl

/-- Multiplication in the Result monad equals `tryMk` of the product of values. -/
theorem mul_eq (x y : Aeneas.Std.I64) :
    (x * y) = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val * y.val) := rfl

/-- Subtraction in the Result monad equals `tryMk` of the difference of values. -/
theorem sub_eq (x y : Aeneas.Std.I64) :
    (x - y) = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val - y.val) := rfl

/-- Dividing by `10#i64` always succeeds (no overflow, no division by zero). -/
theorem div_by_ten_eq (x : Aeneas.Std.I64) :
    (x / 10#i64) = ok (Aeneas.Std.IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
      (@BitVec.sdiv (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64) x.bv ((10#i64).bv))) := by
  show Aeneas.Std.IScalar.div x (10#i64) = _
  unfold Aeneas.Std.IScalar.div
  have h10 : (((10#i64).val != 0) = true) := by decide
  rw [if_pos h10]
  have h2 : ¬((Bool.and (decide (x.val = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64))
      (decide ((10#i64).val = -1))) = true) := by
    rw [Bool.and_eq_true]
    rintro ⟨_, hc⟩
    exact absurd hc (by decide)
  rw [if_pos h2]

end Aegis.AccountBalanceAfterPurchase.Ring

end -- Aegis.AccountBalanceAfterPurchase.Ring

/-!
# Specifications of `Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase`

LeetCode problem `account-balance-after-rounded-purchase`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.AccountBalanceAfterPurchase

def roundedMultipleOfTen (p : ℤ) : ℤ := 10 * ((p + 5) / 10)

def IsNearestMultipleOfTen (p R : ℤ) : Prop :=
  10 ∣ R ∧
    (∀ R' : ℤ, 10 ∣ R' → |p - R| ≤ |p - R'|) ∧
      (∀ R' : ℤ, 10 ∣ R' → |p - R'| = |p - R| → R' ≤ R)

/-- The function returns a result r such that r = 100 - R, where R is the unique integer satisfying all of the following: (1) R is a multiple of 10; (2) |purchaseAmount - R| is minimal among all multiples of 10; (3) if purchaseAmount is exactly midway between two multiples of 10, then R is the larger of those two. Equivalently, R = 10 * floor((purchaseAmount + 5) / 10), with floor division on nonnegative integers, and r = 100 - R.
  Preconditions: 0 <= purchaseAmount <= 100, where purchaseAmount denotes the mathematical integer value of the I64 argument. -/
theorem spec_1 (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100) :
    ∃ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r ∧
        IsNearestMultipleOfTen purchaseAmount.val (100 - r.val) ∧
          (100 - r.val) = roundedMultipleOfTen purchaseAmount.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100), ∃ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r ∧
        IsNearestMultipleOfTen purchaseAmount.val (100 - r.val) ∧
          (100 - r.val) = roundedMultipleOfTen purchaseAmount.val) := by
  sorry

/-- For every purchaseAmount satisfying the precondition, the function returns a result r; in particular it does not fail with an overflow, panic, or out-of-bounds error.
  Preconditions: 0 <= purchaseAmount <= 100, where purchaseAmount denotes the mathematical integer value of the I64 argument. -/
theorem spec_2 (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100) :
    ∃ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r := by
  unfold Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase
  open Aegis.AccountBalanceAfterPurchase.Ring in
  -- abbreviations
  set av := purchaseAmount.val with hav
  have hlo : 0 ≤ av := h_lo
  have hhi : av ≤ 100 := h_hi
  have h5 : (5#i64).val = 5 := rfl
  have h10 : (10#i64).val = 10 := rfl
  have h100 : (100#i64).val = 100 := rfl
  -- range facts (numBits I64 = 64)
  have hbit : Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 := rfl
  -- av + 5 is in range
  have hadd : inRange64 (av + (5#i64).val) := by
    unfold inRange64
    rw [hbit]
    refine ⟨?_, ?_⟩ <;> simp only [show (5#i64).val = 5 from rfl] <;> norm_num <;> omega
  -- the add succeeds
  rw [add_eq, tryMk_eq_ok_of_inRange hadd, bind_ok]
  -- i := ofIntCore (av + 5) _ ; its val is av + 5
  set i1 := Aeneas.Std.IScalar.ofIntCore (av + (5#i64).val) hadd with hi1
  have hi1val : i1.val = av + (5#i64).val := by rw [hi1, val_ofIntCore]
  -- division by 10 succeeds
  rw [div_by_ten_eq, bind_ok]
  set i2 := Aeneas.Std.IScalar.mk (ty := Aeneas.Std.IScalarTy.I64)
    (@BitVec.sdiv (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64) i1.bv ((10#i64).bv)) with hi2
  -- value of i2 : signed division
  have hi2val : i2.val = ((av + (5#i64).val).tdiv (10#i64).val) := by
    have he : i2.val = (@BitVec.sdiv (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64)
        i1.bv ((10#i64).bv)).toInt := rfl
    rw [he, BitVec.toInt_sdiv]
    have hb1 : i1.bv.toInt = av + (5#i64).val := by
      show i1.val = _; rw [hi1val]
    have hb2 : ((10#i64).bv).toInt = (10#i64).val := rfl
    rw [hb1, hb2]
    have hval10 : (10#i64).val = 10 := rfl
    rw [hval10]
    have hlo5 : (0:ℤ) ≤ av + (5#i64).val := by norm_num; omega
    have hhi5 : av + (5#i64).val ≤ 105 := by norm_num; omega
    rw [hbit]
    have htdiv_lo : (0:ℤ) ≤ (av + (5#i64).val).tdiv 10 :=
      Int.tdiv_nonneg hlo5 (by norm_num)
    have htdiv_hi : (av + (5#i64).val).tdiv 10 ≤ 11 := by
      have h := Int.tdiv_le_of_le_mul (a := av + (5#i64).val) (b := 11) (c := 10)
        (by norm_num) (by omega)
      rw [if_pos (by omega)] at h
      omega
    have hbmod := bmod_pow64_eq_self ((av + (5#i64).val).tdiv 10) htdiv_lo
      (by
        have h63 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
        omega)
    exact hbmod
  -- bounds on the tdiv value, reused below
  have htdiv_lo : (0:ℤ) ≤ (av + (5#i64).val).tdiv 10 :=
    Int.tdiv_nonneg (by norm_num; omega) (by norm_num)
  have htdiv_hi : (av + (5#i64).val).tdiv 10 ≤ 11 := by
    have h := Int.tdiv_le_of_le_mul (a := av + (5#i64).val) (b := 11) (c := 10)
      (by norm_num) (by omega)
    rw [if_pos (by omega)] at h
    omega
  -- i2 * 10 succeeds (in range)
  have hmul : inRange64 (i2.val * (10#i64).val) := by
    unfold inRange64
    rw [hbit]
    have hval10 : (10#i64).val = 10 := rfl
    rw [hi2val, hval10]
    have hpow : (2:ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
    rw [hpow]
    refine ⟨by omega, by omega⟩
  rw [mul_eq, tryMk_eq_ok_of_inRange hmul, bind_ok]
  set roundedAmount := Aeneas.Std.IScalar.ofIntCore (i2.val * (10#i64).val) hmul with hround
  -- final subtraction succeeds (in range)
  have hsub : inRange64 ((100#i64).val - roundedAmount.val) := by
    unfold inRange64
    rw [hbit]
    have hval100 : (100#i64).val = 100 := rfl
    have hrv : roundedAmount.val = i2.val * (10#i64).val := by rw [hround, val_ofIntCore]
    rw [hval100, hrv]
    have hval10 : (10#i64).val = 10 := rfl
    rw [hi2val, hval10]
    have hpow : (2:ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
    rw [hpow]
    refine ⟨by omega, by omega⟩
  rw [sub_eq, tryMk_eq_ok_of_inRange hsub]
  exact ⟨_, rfl⟩

theorem spec_2_neg :
    ¬ (∀ (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100), ∃ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, 0 <= r <= 100.
  Preconditions: 0 <= purchaseAmount <= 100, where purchaseAmount denotes the mathematical integer value of the I64 argument. -/
theorem spec_3 (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100) :
    ∀ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r →
        0 ≤ r.val ∧ r.val ≤ 100 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100), ∀ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r →
        0 ≤ r.val ∧ r.val ≤ 100) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, the deducted amount 100 - r is a multiple of 10, i.e. (100 - r) mod 10 = 0 when residues are taken in {0,1,2,3,4,5,6,7,8,9}.
  Preconditions: 0 <= purchaseAmount <= 100, where purchaseAmount denotes the mathematical integer value of the I64 argument. -/
theorem spec_4 (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100) :
    ∀ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r →
        (100 - r.val) % 10 = 0 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100), ∀ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r →
        (100 - r.val) % 10 = 0) := by
  sorry

/-- If the function returns r_a on input a and r_b on input b, then r_a >= r_b.
  Preconditions: 0 <= a <= 100, 0 <= b <= 100, and a <= b. -/
theorem spec_5 (a b : I64) (ha_lo : 0 ≤ a.val) (ha_hi : a.val ≤ 100) (hb_lo : 0 ≤ b.val)
    (hb_hi : b.val ≤ 100) (hab : a.val ≤ b.val) :
    ∀ ra rb : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase a = ok ra →
        Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase b = ok rb → rb.val ≤ ra.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (a b : I64) (ha_lo : 0 ≤ a.val) (ha_hi : a.val ≤ 100) (hb_lo : 0 ≤ b.val)
    (hb_hi : b.val ≤ 100) (hab : a.val ≤ b.val), ∀ ra rb : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase a = ok ra →
        Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase b = ok rb → rb.val ≤ ra.val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, with R = 100 - r, we have |purchaseAmount - R| <= 5.
  Preconditions: 0 <= purchaseAmount <= 100, where purchaseAmount denotes the mathematical integer value of the I64 argument. -/
theorem spec_6 (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100) :
    ∀ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r →
        |purchaseAmount.val - (100 - r.val)| ≤ 5 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100), ∀ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r →
        |purchaseAmount.val - (100 - r.val)| ≤ 5) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, r = 100 if and only if 0 <= purchaseAmount <= 4.
  Preconditions: 0 <= purchaseAmount <= 100, where purchaseAmount denotes the mathematical integer value of the I64 argument. -/
theorem spec_7 (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100) :
    ∀ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r →
        (r.val = 100 ↔ 0 ≤ purchaseAmount.val ∧ purchaseAmount.val ≤ 4) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100), ∀ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r →
        (r.val = 100 ↔ 0 ≤ purchaseAmount.val ∧ purchaseAmount.val ≤ 4)) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, r = 0 if and only if 95 <= purchaseAmount <= 100.
  Preconditions: 0 <= purchaseAmount <= 100, where purchaseAmount denotes the mathematical integer value of the I64 argument. -/
theorem spec_8 (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100) :
    ∀ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r →
        (r.val = 0 ↔ 95 ≤ purchaseAmount.val ∧ purchaseAmount.val ≤ 100) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100), ∀ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r →
        (r.val = 0 ↔ 95 ≤ purchaseAmount.val ∧ purchaseAmount.val ≤ 100)) := by
  sorry

end AegisSpec.AccountBalanceAfterPurchase
