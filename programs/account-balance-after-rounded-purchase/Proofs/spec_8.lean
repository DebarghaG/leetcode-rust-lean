import Aegis.AccountBalanceAfterPurchase.Code.Funs

/-
Proof of `spec_8` (account-balance-after-rounded-purchase).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase`

LeetCode problem `account-balance-after-rounded-purchase`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

theorem result_ok_inj {α : Type u} {a b : α}
    (h : (ok a : Aeneas.Std.Result α) = ok b) : a = b := by
  unfold Aeneas.Std.Result at h
  exact (Data.Coinductive.ret_inj (E := α) (α := RustEffect) (x := a) (y := b)).mp h

namespace AegisSpec.AccountBalanceAfterPurchase

def roundedMultipleOfTen (p : ℤ) : ℤ := 10 * ((p + 5) / 10)

open Aeneas Aeneas.Std in
theorem tryMk_of_bounds {z : ℤ}
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ z ∧ z < 2 ^ (IScalarTy.I64.numBits - 1)) :
    IScalar.tryMk IScalarTy.I64 z = ok (IScalar.ofIntCore z h) := by
  have hb : IScalar.check_bounds IScalarTy.I64 z = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [decide_eq_true_eq]; exact h
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos hb]
  rfl

open Aeneas Aeneas.Std in
theorem add_eq (a b : Std.I64) :
    a + b = IScalar.tryMk IScalarTy.I64 (a.val + b.val) := rfl

open Aeneas Aeneas.Std in
theorem mul_eq (a b : Std.I64) :
    a * b = IScalar.tryMk IScalarTy.I64 (a.val * b.val) := rfl

open Aeneas Aeneas.Std in
theorem sub_eq (a b : Std.I64) :
    a - b = IScalar.tryMk IScalarTy.I64 (a.val - b.val) := rfl

open Aeneas Aeneas.Std in
theorem div_eq (a b : Std.I64) (hz : b.val ≠ 0) (hy : b.val ≠ -1) :
    ∃ w : Std.I64, a / b = ok w ∧ w.val = (a.bv.sdiv b.bv).toInt := by
  have hdiv : a / b = a.div b := rfl
  rw [hdiv]
  unfold Aeneas.Std.IScalar.div
  have hb0 : ((b.val : ℤ) != 0) = true := by
    rcases eq_or_ne b.val 0 with h | h <;> simp_all
  rw [if_pos hb0]
  have hbf : decide (b.val = -1) = false := by
    rw [decide_eq_false_iff_not]; exact hy
  have hcond : ¬((decide (a.val = IScalar.min IScalarTy.I64) && decide (b.val = -1)) = true) := by
    rw [hbf, Bool.and_false]; simp
  rw [if_pos hcond]
  exact ⟨_, rfl, rfl⟩

open Aeneas Aeneas.Std in
example : IScalarTy.I64.numBits = 64 := rfl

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
  sorry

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
  intro r hr
  -- abbreviations
  set p := purchaseAmount with hp
  -- literal values
  have h5 : (5#i64).val = 5 := by decide
  have h10 : (10#i64).val = 10 := by decide
  have h100 : (100#i64).val = 100 := by decide
  -- bounds helper for tryMk
  have bnd : ∀ z : ℤ, -2 ^ (IScalarTy.I64.numBits - 1) ≤ z ∧ z < 2 ^ (IScalarTy.I64.numBits - 1) →
      ∃ w : Std.I64, IScalar.tryMk IScalarTy.I64 z = ok w ∧ w.val = z := by
    intro z hz
    exact ⟨_, tryMk_of_bounds hz, IScalar.ofInt_val_eq hz⟩
  -- Step 1: p + 5#i64
  have step1 : ∃ w1 : Std.I64, p + 5#i64 = ok w1 ∧ w1.val = p.val + 5 := by
    have heq : p + 5#i64 = IScalar.tryMk IScalarTy.I64 (p.val + (5#i64).val) := add_eq p (5#i64)
    rw [heq, h5]
    apply bnd
    have hb64 : IScalarTy.I64.numBits = 64 := rfl
    rw [hb64]; constructor <;> omega
  obtain ⟨w1, hw1, hw1v⟩ := step1
  -- Step 2: w1 / 10#i64
  have step2 : ∃ w2 : Std.I64, w1 / 10#i64 = ok w2 ∧ w2.val = w1.val.tdiv 10 := by
    have hz10 : (10#i64).val ≠ 0 := by rw [h10]; decide
    have hy10 : (10#i64).val ≠ -1 := by rw [h10]; decide
    obtain ⟨w2, heq, hv⟩ := div_eq w1 (10#i64) hz10 hy10
    refine ⟨w2, heq, ?_⟩
    rw [hv]
    have hne : w1.bv ≠ BitVec.intMin 64 ∨ (10#i64).bv ≠ (-1 : BitVec 64) := by
      right
      intro hcontra
      have hval10 : (10#i64).bv.toInt = (-1 : BitVec 64).toInt := by rw [← hcontra]
      have : (10#i64).val = -1 := by
        rw [show (10#i64).val = (10#i64).bv.toInt from rfl, hval10]; rfl
      rw [h10] at this
      exact absurd this (by decide)
    rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ hne]
    show w1.bv.toInt.tdiv (10#i64).bv.toInt = w1.val.tdiv 10
    rw [show (10#i64).bv.toInt = (10#i64).val from rfl, h10]
    rfl
  obtain ⟨w2, hw2, hw2v⟩ := step2
  -- Step 3: w2 * 10#i64
  have step3 : ∃ w3 : Std.I64, w2 * 10#i64 = ok w3 ∧ w3.val = w2.val * 10 := by
    have hw2r : 0 ≤ w2.val ∧ w2.val ≤ 10 := by
      have heq2 : w2.val = w1.val / 10 := by
        rw [hw2v, Int.tdiv_eq_ediv_of_nonneg (show (0:ℤ) ≤ w1.val by rw [hw1v]; omega)]
      rw [heq2]; omega
    obtain ⟨hw2lo, hw2hi⟩ := hw2r
    have heq : w2 * 10#i64 = IScalar.tryMk IScalarTy.I64 (w2.val * (10#i64).val) := mul_eq w2 (10#i64)
    rw [heq, h10]
    apply bnd
    have hb64 : IScalarTy.I64.numBits = 64 := rfl
    rw [hb64]
    norm_num
    clear hw2v
    constructor
    · nlinarith [hw2lo, hw2hi]
    · nlinarith [hw2lo, hw2hi]
  obtain ⟨w3, hw3, hw3v⟩ := step3
  -- Step 4: 100#i64 - w3
  have step4 : ∃ w4 : Std.I64, 100#i64 - w3 = ok w4 ∧ w4.val = 100 - w3.val := by
    have hw3r : 0 ≤ w3.val ∧ w3.val ≤ 100 := by
      have hw2hi' : w2.val ≤ 10 := by
        have heq2 : w2.val = w1.val / 10 := by
          rw [hw2v, Int.tdiv_eq_ediv_of_nonneg (show (0:ℤ) ≤ w1.val by rw [hw1v]; omega)]
        rw [heq2]; omega
      have hw2lo' : 0 ≤ w2.val := by
        have heq2 : w2.val = w1.val / 10 := by
          rw [hw2v, Int.tdiv_eq_ediv_of_nonneg (show (0:ℤ) ≤ w1.val by rw [hw1v]; omega)]
        rw [heq2]; omega
      rw [hw3v]; clear hw2v; omega
    have heq : (100#i64 : Std.I64) - w3 = IScalar.tryMk IScalarTy.I64 ((100#i64).val - w3.val) := sub_eq (100#i64) w3
    rw [heq, h100]
    apply bnd
    have hb64 : IScalarTy.I64.numBits = 64 := rfl
    rw [hb64]; clear hw3v hw2v; constructor <;> omega
  obtain ⟨w4, hw4, hw4v⟩ := step4
  -- combine: the function computes w4
  have hfinal : r = w4 := by
    have hdb : (do
        let i ← p + 5#i64
        let i1 ← i / 10#i64
        let roundedAmount ← i1 * 10#i64
        100#i64 - roundedAmount) = ok w4 := by
      rw [hw1]
      rw [Std.pure_bind]
      rw [hw2]
      rw [Std.pure_bind]
      rw [hw3]
      rw [Std.pure_bind]
      exact hw4
    have hrw : Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase p
        = (do
        let i ← p + 5#i64
        let i1 ← i / 10#i64
        let roundedAmount ← i1 * 10#i64
        100#i64 - roundedAmount) := rfl
    rw [hrw, hdb] at hr
    exact result_ok_inj hr.symm
  -- now compute the value
  have hval : r.val = 100 - (p.val + 5).tdiv 10 * 10 := by
    rw [hfinal, hw4v, hw3v, hw2v, hw1v]
  -- tdiv of nonneg equals div
  have htdiv : (p.val + 5).tdiv 10 = (p.val + 5) / 10 := by
    exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw [htdiv] at hval
  constructor
  · intro hr0
    rw [hval] at hr0
    omega
  · intro hrange
    rw [hval]
    omega

theorem spec_8_neg :
    ¬ (∀ (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100), ∀ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r →
        (r.val = 0 ↔ 95 ≤ purchaseAmount.val ∧ purchaseAmount.val ≤ 100)) := by
  sorry

end AegisSpec.AccountBalanceAfterPurchase
