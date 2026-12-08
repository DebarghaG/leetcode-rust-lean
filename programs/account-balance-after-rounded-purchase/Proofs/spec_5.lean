import Aegis.AccountBalanceAfterPurchase.Code.Funs
import Aeneas

/-
Proof of `spec_5` (account-balance-after-rounded-purchase).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AccountBalanceAfterPurchase.SpecHelpers

/-!
Helper lemmas for reducing scalar arithmetic in Aeneas IScalar programs.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpecHelpers

theorem result_ok_inj {R : Type*} (x y : R) (h : (ok x : Result R) = ok y) : x = y := by
  simp only [Aeneas.Std.Result.ok.eq_def] at h
  unfold Result at h
  exact Data.Coinductive.ret_inj.mp h

/-- `ofInt` only depends on the integer value. -/
theorem ofInt_eq_ofInt {v w : ℤ} {hv : IScalar.cMin IScalarTy.I64 ≤ v ∧ v ≤ IScalar.cMax IScalarTy.I64}
    {hw : IScalar.cMin IScalarTy.I64 ≤ w ∧ w ≤ IScalar.cMax IScalarTy.I64} (h : v = w) :
    (IScalar.ofInt v (ty := IScalarTy.I64) hv) = IScalar.ofInt w hw := by
  subst h; rfl

/-- `tryMk` of an in-range value reduces to `ok (ofInt ..)`. -/
theorem tryMk_eq_ok {ty : IScalarTy} (x : ℤ)
    (h : IScalar.cMin ty ≤ x ∧ x ≤ IScalar.cMax ty) :
    (IScalar.tryMk ty x : Result (IScalar ty)) =
      ok (IScalar.ofInt x h) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · unfold IScalar.check_bounds
    obtain ⟨h1, h2⟩ := h
    have := IScalar.bound_suffices ty x ⟨h1, h2⟩
    exact decide_eq_true_eq.mpr this

/-- Addition reduces to `ok` of the integer sum (when in range). -/
theorem add_eq_ok {ty : IScalarTy} (a b : IScalar ty)
    (h : IScalar.cMin ty ≤ a.val + b.val ∧ a.val + b.val ≤ IScalar.cMax ty) :
    (a + b : Result (IScalar ty)) = ok (IScalar.ofInt (a.val + b.val) h) := by
  show IScalar.add a b = _
  unfold IScalar.add
  exact tryMk_eq_ok _ h

/-- Multiplication reduces to `ok` of the integer product (when in range). -/
theorem mul_eq_ok {ty : IScalarTy} (a b : IScalar ty)
    (h : IScalar.cMin ty ≤ a.val * b.val ∧ a.val * b.val ≤ IScalar.cMax ty) :
    (a * b : Result (IScalar ty)) = ok (IScalar.ofInt (a.val * b.val) h) := by
  show IScalar.mul a b = _
  unfold IScalar.mul
  exact tryMk_eq_ok _ h

/-- Subtraction reduces to `ok` of the integer difference (when in range). -/
theorem sub_eq_ok {ty : IScalarTy} (a b : IScalar ty)
    (h : IScalar.cMin ty ≤ a.val - b.val ∧ a.val - b.val ≤ IScalar.cMax ty) :
    (a - b : Result (IScalar ty)) = ok (IScalar.ofInt (a.val - b.val) h) := by
  show IScalar.sub a b = _
  unfold IScalar.sub
  exact tryMk_eq_ok _ h

/-- Value of a signed division of I64 scalars, when the divisor is not `-1`
and the dividend is nonnegative (so truncated and Euclidean division agree). -/
theorem val_sdiv (a b : IScalar IScalarTy.I64) (ha : 0 ≤ a.val) (hb : b.val ≠ -1) :
    ((a.bv.sdiv b.bv#iscalar : IScalar IScalarTy.I64)).val = a.val / b.val := by
  have h := Int64.ofBitVec_sdiv a.bv b.bv
  have h2 := congrArg Int64.toInt h
  simp only [Int64.toInt_ofBitVec] at h2
  -- h2 : (sdiv).toInt = (ofBitVec a / ofBitVec b).toInt
  show (a.bv.sdiv b.bv).toInt = a.val / b.val
  have hbne : (Int64.ofBitVec b.bv) ≠ (-1 : Int64) := by
    intro hc
    apply hb
    have := congrArg Int64.toInt hc
    simpa [Int64.toInt_ofBitVec] using this
  rw [show a.val = a.bv.toInt from rfl, show b.val = b.bv.toInt from rfl,
    h2, Int64.toInt_div_of_ne_right _ _ hbne]
  simp only [Int64.toInt_ofBitVec]
  exact Int.tdiv_eq_ediv_of_nonneg ha

/-- Division of I64 scalars reduces to `ok` of the integer quotient, when the
divisor is nonzero, the divisor is not `-1` with dividend at minimum, and the
quotient is in range. -/
theorem div_eq_ok (a b : IScalar IScalarTy.I64) (ha : 0 ≤ a.val) (hb0 : b.val ≠ 0)
    (hb1 : b.val ≠ -1)
    (hquot : IScalar.cMin IScalarTy.I64 ≤ a.val / b.val ∧
      a.val / b.val ≤ IScalar.cMax IScalarTy.I64) :
    (a / b : Result (IScalar IScalarTy.I64)) =
      ok (IScalar.ofInt (a.val / b.val) hquot) := by
  show Aeneas.Std.IScalar.div a b = _
  unfold Aeneas.Std.IScalar.div
  have hyne : ((b.val : ℤ) != 0) = true := by
    simpa using hb0
  rw [if_pos hyne]
  -- inner dite: ¬(a = min ∧ b = -1)
  have hbdecide : decide ((b.val : ℤ) = -1) = false := by
    rw [decide_eq_false_iff_not]; exact hb1
  have hcond : ¬(decide ((a.val : ℤ) = IScalar.min IScalarTy.I64) &&
      decide ((b.val : ℤ) = -1)) = true := by
    rw [hbdecide]; simp
  rw [if_pos hcond]
  -- now goal: ok (a.bv.sdiv b.bv) = ok (ofInt (a.val/b.val) hquot)
  congr 1
  apply IScalar.val_eq_imp
  rw [val_sdiv a b ha hb1, IScalar.ofInt_val_eq]

/-- Bounds of I64 scalars as concrete integers. -/
theorem cMin_I64 : IScalar.cMin IScalarTy.I64 = (-2 ^ 63 : ℤ) := by
  have : IScalar.cMin IScalarTy.I64 = (-2 ^ 63 : ℤ) := by rfl
  exact this

theorem cMax_I64 : IScalar.cMax IScalarTy.I64 = (2 ^ 63 - 1 : ℤ) := by
  rfl

open AegisSpecHelpers in
/-- The value of `account_balance_after_purchase x` for `0 ≤ x.val ≤ 100`
is `ok (ofInt (100 - ((x.val + 5) / 10) * 10))`. -/
theorem f_value (x : I64) (hx_lo : 0 ≤ x.val) (hx_hi : x.val ≤ 100) :
    Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase x =
      ok (IScalar.ofInt (100 - ((x.val + 5) / 10) * 10)
        (ty := IScalarTy.I64) ⟨by rw [cMin_I64]; omega, by rw [cMax_I64]; omega⟩) := by
  -- step 1: x + 5 reduces to ok (ofInt (x.val + 5))
  have s1 : (x + 5#i64 : Result I64) = ok (IScalar.ofInt (x.val + 5) (ty := IScalarTy.I64)
      ⟨by show (-2^63 : ℤ) ≤ x.val + 5; omega, by show x.val + 5 ≤ 2^63 - 1; omega⟩) :=
    add_eq_ok x _ ⟨by show (-2^63 : ℤ) ≤ x.val + 5; omega, by show x.val + 5 ≤ 2^63 - 1; omega⟩
  -- the three scalar values appearing in the do-block
  set sa : IScalar IScalarTy.I64 :=
    IScalar.ofInt (x.val + 5) (ty := IScalarTy.I64)
      ⟨by show (-2^63 : ℤ) ≤ x.val + 5; omega, by show x.val + 5 ≤ 2^63 - 1; omega⟩ with hsa
  set sb : IScalar IScalarTy.I64 :=
    IScalar.ofInt ((x.val + 5) / 10) (ty := IScalarTy.I64)
      ⟨by show (-2^63 : ℤ) ≤ (x.val + 5) / 10; omega, by show (x.val + 5) / 10 ≤ 2^63 - 1; omega⟩
      with hsb
  set sc : IScalar IScalarTy.I64 :=
    IScalar.ofInt (((x.val + 5) / 10) * 10) (ty := IScalarTy.I64)
      ⟨by show (-2^63 : ℤ) ≤ ((x.val + 5) / 10) * 10; omega,
        by show ((x.val + 5) / 10) * 10 ≤ 2^63 - 1; omega⟩ with hsc
  have hvaV : sa.val = x.val + 5 := IScalar.ofInt_val_eq _
  have hvbV : sb.val = (x.val + 5) / 10 := IScalar.ofInt_val_eq _
  have hvcV : sc.val = ((x.val + 5) / 10) * 10 := IScalar.ofInt_val_eq _
  have hquot2 : IScalar.cMin IScalarTy.I64 ≤ sa.val / (10#i64).val ∧
      sa.val / (10#i64).val ≤ IScalar.cMax IScalarTy.I64 := by
    rw [hvaV, show ((10#i64 : I64)).val = 10 from rfl]
    exact ⟨by show (-2^63 : ℤ) ≤ (x.val + 5) / 10; omega, by show (x.val + 5) / 10 ≤ 2^63 - 1; omega⟩
  have hquot3 : IScalar.cMin IScalarTy.I64 ≤ sb.val * (10#i64).val ∧
      sb.val * (10#i64).val ≤ IScalar.cMax IScalarTy.I64 := by
    rw [hvbV, show ((10#i64 : I64)).val = 10 from rfl]
    exact ⟨by show (-2^63 : ℤ) ≤ ((x.val + 5) / 10) * 10; omega,
      by show ((x.val + 5) / 10) * 10 ≤ 2^63 - 1; omega⟩
  -- step 2: sa / 10 = ok sb
  have s2 : sa / 10#i64 = ok sb := by
    rw [div_eq_ok sa (10#i64) (by rw [hvaV]; show (0 : ℤ) ≤ x.val + 5; omega)
      (by show ((10#i64 : I64)).val ≠ 0; rw [show ((10#i64 : I64)).val = 10 from rfl]; decide)
      (by show ((10#i64 : I64).val : ℤ) ≠ -1; rw [show ((10#i64 : I64)).val = 10 from rfl]; decide)
      hquot2]
    congr 1
    rw [hsb]
    apply ofInt_eq_ofInt
    rw [hvaV, show ((10#i64 : I64)).val = 10 from rfl]
  -- step 3: sb * 10 = ok sc
  have s3 : sb * 10#i64 = ok sc := by
    rw [mul_eq_ok sb (10#i64) hquot3]
    congr 1
    rw [hsc]
    apply ofInt_eq_ofInt
    rw [hvbV, show ((10#i64 : I64)).val = 10 from rfl]
  -- step 4: 100 - sc = ok (ofInt (100 - sc.val))
  have s4 : (100#i64 - sc : Result I64) =
      ok (IScalar.ofInt (100 - sc.val) (ty := IScalarTy.I64)
        ⟨by rw [hvcV]; show (-2^63 : ℤ) ≤ 100 - ((x.val + 5) / 10) * 10; omega,
          by rw [hvcV]; show 100 - ((x.val + 5) / 10) * 10 ≤ 2^63 - 1; omega⟩) :=
    sub_eq_ok _ _ ⟨by rw [hvcV]; show (-2^63 : ℤ) ≤ 100 - ((x.val + 5) / 10) * 10; omega,
      by rw [hvcV]; show 100 - ((x.val + 5) / 10) * 10 ≤ 2^63 - 1; omega⟩
  have e1 : (do let i ← ok sa; let i1 ← i / 10#i64; let roundedAmount ← i1 * 10#i64; 100#i64 - roundedAmount : Result I64) = (do let i1 ← sa / 10#i64; let roundedAmount ← i1 * 10#i64; 100#i64 - roundedAmount) := Std.pure_bind sa _
  have e2 : (do let i1 ← ok sb; let roundedAmount ← i1 * 10#i64; 100#i64 - roundedAmount : Result I64) = (do let roundedAmount ← sb * 10#i64; 100#i64 - roundedAmount) := Std.pure_bind sb _
  have e3 : (do let roundedAmount ← ok sc; 100#i64 - roundedAmount : Result I64) = (100#i64 - sc) := Std.pure_bind sc _
  unfold Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase
  rw [s1, e1, hsa, s2, e2, hsb, s3, e3, hsc, s4]
  congr 1
  apply ofInt_eq_ofInt
  rw [hvcV]

end AegisSpecHelpers

end -- Aegis.AccountBalanceAfterPurchase.SpecHelpers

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
  intro ra rb ha hb
  rw [AegisSpecHelpers.f_value a ha_lo ha_hi] at ha
  rw [AegisSpecHelpers.f_value b hb_lo hb_hi] at hb
  have hra : ra.val = 100 - ((a.val + 5) / 10) * 10 := by
    have h := AegisSpecHelpers.result_ok_inj _ _ ha.symm
    rw [h]
    exact IScalar.ofInt_val_eq _
  have hrb : rb.val = 100 - ((b.val + 5) / 10) * 10 := by
    have h := AegisSpecHelpers.result_ok_inj _ _ hb.symm
    rw [h]
    exact IScalar.ofInt_val_eq _
  rw [hra, hrb]
  omega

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
