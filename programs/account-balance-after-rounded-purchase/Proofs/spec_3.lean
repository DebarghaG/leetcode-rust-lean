import Aegis.AccountBalanceAfterPurchase.Code.Funs

/-
Proof of `spec_3` (account-balance-after-rounded-purchase).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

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

open Aeneas.Std in
/-- If `x` is in bounds, `tryMk` returns `ok`. -/
theorem tryMk_ok {ty : IScalarTy} (x : ℤ) (hlo : -2 ^ (ty.numBits - 1) ≤ x)
    (hhi : x < 2 ^ (ty.numBits - 1)) :
    IScalar.tryMk ty x = ok (IScalar.ofIntCore x ⟨hlo, hhi⟩) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  have hb : IScalar.check_bounds ty x = true := by
    unfold IScalar.check_bounds
    simp only [decide_eq_true_eq]
    exact ⟨hlo, hhi⟩
  simp only [hb, dif_pos]
  rfl

open Aeneas.Std in
/-- Monadic addition of two scalars, in bounds, reduces to `ok` of the sum. -/
theorem add_reduce (a b : I64)
    (hlo : -2 ^ 63 ≤ a.val + b.val) (hhi : a.val + b.val < 2 ^ 63) :
    (@HAdd.hAdd I64 I64 (Result (IScalar IScalarTy.I64))
      (@Aeneas.Std.instHAddIScalarResult IScalarTy.I64) a b) =
      ok (IScalar.ofIntCore (a.val + b.val) ⟨hlo, hhi⟩) := by
  show IScalar.add a b = _
  unfold IScalar.add
  have := tryMk_ok (ty := IScalarTy.I64) (a.val + b.val) hlo hhi
  convert this using 2

open Aeneas.Std in
theorem sub_reduce (a b : I64)
    (hlo : -2 ^ 63 ≤ a.val - b.val) (hhi : a.val - b.val < 2 ^ 63) :
    (@HSub.hSub I64 I64 (Result (IScalar IScalarTy.I64))
      (@Aeneas.Std.instHSubIScalarResult IScalarTy.I64) a b) =
      ok (IScalar.ofIntCore (a.val - b.val) ⟨hlo, hhi⟩) := by
  show IScalar.sub a b = _
  unfold IScalar.sub
  have := tryMk_ok (ty := IScalarTy.I64) (a.val - b.val) hlo hhi
  convert this using 2

open Aeneas.Std in
theorem mul_reduce (a b : I64)
    (hlo : -2 ^ 63 ≤ a.val * b.val) (hhi : a.val * b.val < 2 ^ 63) :
    (@HMul.hMul I64 I64 (Result (IScalar IScalarTy.I64))
      (@Aeneas.Std.instHMulIScalarResult IScalarTy.I64) a b) =
      ok (IScalar.ofIntCore (a.val * b.val) ⟨hlo, hhi⟩) := by
  show IScalar.mul a b = _
  unfold IScalar.mul
  have := tryMk_ok (ty := IScalarTy.I64) (a.val * b.val) hlo hhi
  convert this using 2

theorem ofIntCore_toInt (ty : IScalarTy) (x : ℤ) (hx0 : 0 ≤ x)
    (hhi : x < 2 ^ (ty.numBits - 1)) :
    (IScalar.ofIntCore x ⟨by linarith, hhi⟩).bv.toInt = x := by
  unfold IScalar.ofIntCore
  simp only []
  rcases Nat.eq_zero_or_pos ty.numBits with hn0 | hnbits
  · -- numBits = 0: then x < 1 and 0 ≤ x, so x = 0
    have hx0' : x = 0 := by
      have : (2 : ℤ) ^ (ty.numBits - 1) = 1 := by rw [hn0]; norm_num
      rw [this] at hhi
      omega
    subst hx0'
    have hb0 : 2 * ((0 % 2 ^ ty.numBits : ℤ).toNat) < 2 ^ ty.numBits := by
      simp [hn0]
    rw [BitVec.toInt_eq_toNat_of_lt hb0]
    simp [hn0]
  have hlt : x < 2 ^ ty.numBits := by
    have : (2 : ℤ) ^ (ty.numBits - 1) ≤ 2 ^ ty.numBits := by
      apply pow_le_pow_right₀ <;> omega
    linarith
  have hmod : x % 2 ^ ty.numBits = x := Int.emod_eq_of_lt hx0 hlt
  have hnat : (x % 2 ^ ty.numBits).toNat = x.toNat := by rw [hmod]
  have hxtoNat : x.toNat < 2 ^ (ty.numBits - 1) := by
    have h := Int.toNat_of_nonneg hx0
    have : (x.toNat : ℤ) < 2 ^ (ty.numBits - 1) := by rw [h]; exact hhi
    exact_mod_cast this
  have hbound : 2 * ((x % 2 ^ ty.numBits).toNat) < 2 ^ ty.numBits := by
    rw [hnat]
    have h2 : (2 : ℕ) ^ ty.numBits = 2 * 2 ^ (ty.numBits - 1) := by
      conv_lhs => rw [show ty.numBits = (ty.numBits - 1) + 1 by omega]
      ring
    rw [h2]; omega
  have hkey := BitVec.toInt_eq_toNat_of_lt (n := ty.numBits)
    (x := ({ toFin := ⟨(x % 2 ^ ty.numBits).toNat, by omega⟩ } : BitVec ty.numBits)) hbound
  calc ({ toFin := ⟨(x % 2 ^ ty.numBits).toNat, by omega⟩ } : BitVec ty.numBits).toInt
      = ↑({ toFin := ⟨(x % 2 ^ ty.numBits).toNat, by omega⟩ } : BitVec ty.numBits).toNat := hkey
    _ = ↑x.toNat := by exact_mod_cast hnat
    _ = x := Int.toNat_of_nonneg hx0

open Aeneas.Std in
/-- The `.val` of `ofIntCore x` recovers `x`. -/
theorem ofIntCore_val (ty : IScalarTy) (x : ℤ) (hx0 : 0 ≤ x)
    (hhi : x < 2 ^ (ty.numBits - 1)) :
    (IScalar.ofIntCore x ⟨by linarith, hhi⟩).val = x :=
  ofIntCore_toInt ty x hx0 hhi

open Aeneas.Std in
theorem div_reduce (a b : I64) (hb0 : b.val ≠ 0)
    (hno : ¬(a.val = IScalar.min IScalarTy.I64 ∧ b.val = -1))
    (hne : a.bv ≠ BitVec.intMin IScalarTy.I64.numBits ∨ b.bv ≠ (-1 : BitVec IScalarTy.I64.numBits))
    (ha0 : 0 ≤ a.val) (hq0 : 0 ≤ a.val / b.val)
    (hlo : -2 ^ 63 ≤ a.val / b.val) (hhi : a.val / b.val < 2 ^ 63) :
    (@HDiv.hDiv I64 I64 (Result (IScalar IScalarTy.I64))
      (@Aeneas.Std.instHDivIScalarResult IScalarTy.I64) a b) =
      ok (IScalar.ofIntCore (a.val / b.val) ⟨hlo, hhi⟩) := by
  show IScalar.div a b = _
  unfold IScalar.div
  have hy : ((b : ℤ) != 0) = true := by
    simpa using hb0
  have hov : ¬(decide ((a : ℤ) = IScalar.min IScalarTy.I64) && decide ((b : ℤ) = -1)) = true := by
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    rintro ⟨h1, h2⟩
    exact hno ⟨h1, h2⟩
  rw [hy, if_pos rfl, if_pos hov]
  have hlo63 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val / b.val := hlo
  have hhi63 : a.val / b.val < 2 ^ (IScalarTy.I64.numBits - 1) := hhi
  have hlhs : (a.bv.sdiv b.bv).toInt = a.val / b.val := by
    rw [BitVec.toInt_sdiv_of_ne_or_ne a.bv b.bv hne]
    -- goal: a.bv.toInt.tdiv b.bv.toInt = a.val / b.val
    show a.val.tdiv b.val = a.val / b.val
    exact Int.tdiv_eq_ediv_of_nonneg ha0
  have hrhs := ofIntCore_toInt IScalarTy.I64 (a.val / b.val) hq0 hhi63
  have key : (a.bv.sdiv b.bv).toInt = (IScalar.ofIntCore (a.val / b.val) ⟨hlo63, hhi63⟩).bv.toInt := by
    rw [hlhs, hrhs]
  have hvec : (a.bv.sdiv b.bv : BitVec IScalarTy.I64.numBits)
      = (IScalar.ofIntCore (a.val / b.val) ⟨hlo63, hhi63⟩).bv := BitVec.toInt_inj.mp key
  congr 1
  exact I64.bv_eq_imp_eq_iff.mpr hvec

/-- Whenever the function returns a result r on an input satisfying the precondition, 0 <= r <= 100.
  Preconditions: 0 <= purchaseAmount <= 100, where purchaseAmount denotes the mathematical integer value of the I64 argument. -/
theorem spec_3 (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100) :
    ∀ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r →
        0 ≤ r.val ∧ r.val ≤ 100 := by
  intro r hr
  unfold Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase at hr
  have e1 : ((5#i64 : I64)).val = 5 := by rfl
  have e2 : ((10#i64 : I64)).val = 10 := by rfl
  have e3 : ((100#i64 : I64)).val = 100 := by rfl
  have hbv : ((10#i64 : I64)).val = ((10#i64 : I64)).bv.toInt := rfl
  have hnb : IScalarTy.I64.numBits = 64 := rfl
  -- bounds
  have hp_lo : (0:ℤ) ≤ purchaseAmount.val := h_lo
  have hp_hi : purchaseAmount.val ≤ 100 := h_hi
  -- step 1: addition
  have hadd := add_reduce purchaseAmount (5#i64) (by simp only [e1]; omega) (by simp only [e1]; omega)
  rw [hadd, bind_ok] at hr
  -- now hr : Std.bind (ofIntCore (p+5) _ / 10) (...) = ok r
  -- step 2: division. Let `a` be the scalar from step 1.
  set a : I64 := IScalar.ofIntCore (purchaseAmount.val + (5#i64).val)
    ⟨by simp only [e1, hnb]; omega, by simp only [e1, hnb]; omega⟩ with ha_def
  have ha_val : a.val = purchaseAmount.val + 5 := by
    rw [ha_def]
    exact ofIntCore_val IScalarTy.I64 _ (by simp only [e1]; omega) (by simp only [e1, hnb]; omega)
  -- right disjunct for hne: (10#i64).bv ≠ -1
  have hbne : ((10#i64 : I64)).bv ≠ (-1 : BitVec IScalarTy.I64.numBits) := by
    intro hb
    have hcontra : ((10#i64 : I64)).val = (-1 : BitVec IScalarTy.I64.numBits).toInt := by
      rw [hbv, hb]
    have hneg : (-1 : BitVec IScalarTy.I64.numBits).toInt = -1 := by
      rw [hnb]; decide
    rw [hneg, e2] at hcontra
    omega
  have hdiv := div_reduce a (10#i64) (by rw [e2]; norm_num)
    (by rintro ⟨_, h2⟩; rw [e2] at h2; norm_num at h2)
    (Or.inr hbne)
    (by rw [ha_val]; omega)
    (by rw [ha_val, e2]; omega)
    (by rw [ha_val, e2]; omega)
    (by rw [ha_val, e2]; omega)
  rw [hdiv, bind_ok] at hr
  -- step 3: multiplication. Let `b` be the scalar from step 2.
  set b : I64 := IScalar.ofIntCore (a.val / (10#i64).val)
    ⟨by rw [ha_val, e2, hnb]; omega, by rw [ha_val, e2, hnb]; omega⟩ with hb_def
  have hb_val : b.val = a.val / (10#i64).val := by
    rw [hb_def]
    exact ofIntCore_val IScalarTy.I64 _ (by rw [ha_val, e2]; omega) (by rw [ha_val, e2, hnb]; omega)
  have hmul := mul_reduce b (10#i64) (by rw [hb_val, ha_val, e2]; omega) (by rw [hb_val, ha_val, e2]; omega)
  rw [hmul, bind_ok] at hr
  -- step 4: subtraction. Let `c` be the scalar from step 3.
  set c : I64 := IScalar.ofIntCore (b.val * (10#i64).val)
    ⟨by rw [hb_val, e2, hnb]; omega, by rw [hb_val, e2, hnb]; omega⟩ with hc_def
  have hc_val : c.val = b.val * (10#i64).val := by
    rw [hc_def]
    exact ofIntCore_val IScalarTy.I64 _ (by rw [hb_val, e2]; omega) (by rw [hb_val, e2, hnb]; omega)
  have hsub := sub_reduce (100#i64) c (by rw [e3, hc_val, hb_val, ha_val, e2]; omega)
    (by rw [e3, hc_val, hb_val, ha_val, e2]; omega)
  rw [hsub] at hr
  -- now hr : ok (ofIntCore (100 - c.val) _) = ok r
  have hrval : r.val = 100 - ((purchaseAmount.val + 5) / 10) * 10 := by
    have hr_eq : IScalar.ofIntCore ((100#i64 : I64).val - c.val)
        ⟨by rw [e3, hc_val, hb_val, ha_val, e2, hnb]; omega,
           by rw [e3, hc_val, hb_val, ha_val, e2, hnb]; omega⟩ = r :=
      Aeneas.Std.Result.ok.injEq.mp hr
    rw [← hr_eq, ofIntCore_val IScalarTy.I64 _ (by rw [e3, hc_val, hb_val, ha_val, e2]; omega)
      (by rw [e3, hc_val, hb_val, ha_val, e2, hnb]; omega)]
    -- goal : 100#i64.val - c.val = 100 - ((p+5)/10)*10
    rw [hc_val, hb_val, ha_val, e3, e2]
  constructor
  · omega
  · omega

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
