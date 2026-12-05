import Aegis.AccountBalanceAfterPurchase.Code.Funs

/-
Proof of `spec_1` (account-balance-after-rounded-purchase).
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

/-- bounds of I64 as concrete integers -/
lemma i64_bounds (v : ℤ) (h1 : -2 ^ 63 ≤ v) (h2 : v < 2 ^ 63) :
    Aeneas.Std.IScalar.check_bounds IScalarTy.I64 v = true := by
  unfold Aeneas.Std.IScalar.check_bounds
  simp only [IScalarTy.numBits]
  rw [decide_eq_true_eq]
  constructor <;> [exact h1; exact h2]

open Aeneas.Std in
/-- The `.val` of `ofIntCore v` recovers `v` whenever `v` is in the I64 range. -/
lemma ofIntCore_val (v : ℤ)
    (h : -2 ^ (IScalarTy.numBits IScalarTy.I64 - 1) ≤ v ∧ v < 2 ^ (IScalarTy.numBits IScalarTy.I64 - 1)) :
    (Aeneas.Std.IScalar.ofIntCore v h).val = v := by
  obtain ⟨hlo, hhi⟩ := h
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  show (BitVec.ofNatLT (v % 2 ^ IScalarTy.I64.numBits).toNat _).toInt = v
  have hnum : IScalarTy.I64.numBits = 64 := by
    simp [IScalarTy.numBits]
  rw [hnum] at hlo hhi
  norm_num at hlo hhi
  have hb : (v % 2 ^ IScalarTy.I64.numBits).toNat < 2 ^ IScalarTy.I64.numBits := by
    have hpos : (0:ℤ) ≤ v % 2 ^ IScalarTy.I64.numBits :=
      Int.emod_nonneg v (by positivity)
    have hlt : v % 2 ^ IScalarTy.I64.numBits < 2 ^ IScalarTy.I64.numBits :=
      Int.emod_lt_of_pos v (by positivity)
    have : ((v % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) < (2 : ℤ) ^ IScalarTy.I64.numBits := by
      rw [Int.toNat_of_nonneg hpos]; exact hlt
    exact_mod_cast this
  rw [BitVec.ofNatLT_eq_ofNat hb, BitVec.toInt_ofNat']
  simp only [hnum]
  -- goal: (↑(v % 2^64).toNat).bmod (2^64) = v
  have hpos : (0:ℤ) ≤ v % 2 ^ 64 := Int.emod_nonneg v (by norm_num)
  have hlt : v % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos v (by norm_num)
  rcases le_or_gt 0 v with hv | hv
  · -- v ≥ 0: v % 2^64 = v
    have hmod : v % 2 ^ 64 = v := Int.emod_eq_of_lt hv (by omega)
    have h3 : ((v % 2 ^ 64).toNat : ℤ) = v := by
      rw [Int.toNat_of_nonneg hpos, hmod]
    rw [h3]
    apply Int.bmod_eq_of_le
    · simpa using hlo
    · simpa using hhi
  · -- v < 0: v % 2^64 = v + 2^64
    have hmod : v % 2 ^ 64 = v + 2 ^ 64 := by omega
    have h3 : ((v % 2 ^ 64).toNat : ℤ) = v + 2 ^ 64 := by
      rw [Int.toNat_of_nonneg hpos, hmod]
    rw [h3]
    -- (v + 2^64).bmod (2^64) = v since v ∈ [-2^63, 0)
    rw [Int.bmod_eq_emod]
    have hmod2 : (v + 2 ^ 64) % ((2 ^ 64 : Nat) : ℤ) = v + 2 ^ 64 := by
      have h0 : (0:ℤ) ≤ v + 2 ^ 64 := by omega
      have h1 : v + 2 ^ 64 < ((2 ^ 64 : Nat) : ℤ) := by norm_num; omega
      exact Int.emod_eq_of_lt h0 h1
    rw [hmod2]
    have hge : (v + 2 ^ 64 : ℤ) ≥ (((2 ^ 64 : Nat) : ℤ) + 1) / 2 := by
      push_cast; norm_num; omega
    rw [if_pos hge]
    push_cast
    ring

/-- `ofIntCore` depends only on the value (proof irrelevance on the bounds proof). -/
lemma ofIntCore_congr {v1 v2 : ℤ}
    (h1 : -2 ^ (IScalarTy.numBits IScalarTy.I64 - 1) ≤ v1 ∧ v1 < 2 ^ (IScalarTy.numBits IScalarTy.I64 - 1))
    (h2 : -2 ^ (IScalarTy.numBits IScalarTy.I64 - 1) ≤ v2 ∧ v2 < 2 ^ (IScalarTy.numBits IScalarTy.I64 - 1))
    (hv : v1 = v2) :
    Aeneas.Std.IScalar.ofIntCore v1 h1 = Aeneas.Std.IScalar.ofIntCore v2 h2 := by
  subst hv; rfl

open Aeneas.Std in
/-- If `tryMk` receives an in-range value it returns `ok`. -/
lemma tryMk_ok (v : ℤ)
    (h : -2 ^ (IScalarTy.numBits IScalarTy.I64 - 1) ≤ v ∧ v < 2 ^ (IScalarTy.numBits IScalarTy.I64 - 1)) :
    Aeneas.Std.IScalar.tryMk IScalarTy.I64 v = ok (Aeneas.Std.IScalar.ofIntCore v h) := by
  unfold Aeneas.Std.IScalar.tryMk
  rw [Aeneas.Std.IScalar.tryMkOpt]
  have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 v = true := by
    apply i64_bounds <;> [exact h.1; exact h.2]
  rw [dif_pos hb]
  rfl

open Aeneas.Std in
/-- Addition of two I64 scalars with in-range result. -/
lemma add_ok (a b : I64) (v : ℤ)
    (hv : v = a.val + b.val)
    (h : -2 ^ (IScalarTy.numBits IScalarTy.I64 - 1) ≤ v ∧ v < 2 ^ (IScalarTy.numBits IScalarTy.I64 - 1)) :
    a + b = ok (Aeneas.Std.IScalar.ofIntCore v h) := by
  show Aeneas.Std.IScalar.add a b = ok _
  unfold Aeneas.Std.IScalar.add
  rw [← hv]
  exact tryMk_ok _ h

open Aeneas.Std in
/-- Multiplication of two I64 scalars with in-range result. -/
lemma mul_ok (a b : I64) (v : ℤ)
    (hv : v = a.val * b.val)
    (h : -2 ^ (IScalarTy.numBits IScalarTy.I64 - 1) ≤ v ∧ v < 2 ^ (IScalarTy.numBits IScalarTy.I64 - 1)) :
    a * b = ok (Aeneas.Std.IScalar.ofIntCore v h) := by
  show Aeneas.Std.IScalar.mul a b = ok _
  unfold Aeneas.Std.IScalar.mul
  rw [← hv]
  exact tryMk_ok _ h

open Aeneas.Std in
/-- Subtraction of two I64 scalars with in-range result. -/
lemma sub_ok (a b : I64) (v : ℤ)
    (hv : v = a.val - b.val)
    (h : -2 ^ (IScalarTy.numBits IScalarTy.I64 - 1) ≤ v ∧ v < 2 ^ (IScalarTy.numBits IScalarTy.I64 - 1)) :
    a - b = ok (Aeneas.Std.IScalar.ofIntCore v h) := by
  show Aeneas.Std.IScalar.sub a b = ok _
  unfold Aeneas.Std.IScalar.sub
  rw [← hv]
  exact tryMk_ok _ h

open Aeneas.Std in
/-- Division of two I64 scalars with valid divisor and non-min dividend. -/
lemma div_ok (a b : I64) (hb : b.val = 10) (ha0 : 0 ≤ a.val)
    (ha_lt : a.val < 2 ^ 63) :
    ∃ h : -2 ^ (IScalarTy.numBits IScalarTy.I64 - 1) ≤ a.val / b.val ∧
        a.val / b.val < 2 ^ (IScalarTy.numBits IScalarTy.I64 - 1),
      a / b = ok (Aeneas.Std.IScalar.ofIntCore (a.val / b.val) h) := by
  have hnum : IScalarTy.I64.numBits = 64 := by simp [IScalarTy.numBits]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hnum, hb]; omega
  · rw [hnum, hb]; omega
  · -- the division equation
    show Aeneas.Std.IScalar.div a b = _
    unfold Aeneas.Std.IScalar.div
    have hbne : ((b.val : ℤ) != 0) = true := by rw [hb]; decide
    have hcond : ¬(decide ((a.val : ℤ) = IScalar.min IScalarTy.I64) && decide ((b.val : ℤ) = -1)) = true := by
      have : ((b.val : ℤ) = -1) = False := by rw [hb]; decide
      simp [this]
    rw [if_pos hbne, if_pos hcond]
    -- now: ok (a.bv.sdiv b.bv) = ok (ofIntCore (a.val/b.val) h)
    apply congrArg ok
    apply IScalar.eq_of_val_eq
    rw [ofIntCore_val]
    show (a.bv.sdiv b.bv).toInt = a.val / b.val
    rw [BitVec.toInt_sdiv_of_ne_or_ne]
    · show a.val.tdiv b.val = a.val / b.val
      rw [hb]; exact (Int.tdiv_eq_ediv_of_nonneg ha0)
    · -- a ≠ intMin 64
      left
      intro hcontra
      have hval : a.bv.toInt = (BitVec.intMin 64).toInt := congrArg BitVec.toInt hcontra
      have hmin : (BitVec.intMin 64).toInt = -2 ^ 63 := by
        rw [BitVec.toInt_intMin]; norm_num
      rw [hmin] at hval
      -- a.bv.toInt = a.val, so 0 ≤ a.val = -2^63, contradiction
      have : a.val = a.bv.toInt := rfl
      omega

def IsNearestMultipleOfTen (p R : ℤ) : Prop :=
  10 ∣ R ∧
    (∀ R' : ℤ, 10 ∣ R' → |p - R| ≤ |p - R'|) ∧
      (∀ R' : ℤ, 10 ∣ R' → |p - R'| = |p - R| → R' ≤ R)

/-- Rounding to the nearest multiple of ten: minimality and tie-break. -/
lemma round_near (p q k : ℤ) (hlo : 10 * q ≤ p + 5) (hhi : p + 5 < 10 * q + 10) :
    |p - 10 * q| ≤ |p - 10 * k| ∧ (|p - 10 * k| = |p - 10 * q| → k ≤ q) := by
  constructor
  · -- -5 ≤ p - 10q ≤ 4
    rcases abs_cases (p - 10 * q) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases abs_cases (p - 10 * k) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> omega
  · intro htie
    rcases abs_cases (p - 10 * q) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases abs_cases (p - 10 * k) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> omega

/-- The bounds proof for a nonnegative value ≤ 1000 to fit in I64. -/
lemma inrange_val (v : ℤ) (h1 : 0 ≤ v) (h2 : v ≤ 1000) :
    -2 ^ (IScalarTy.numBits IScalarTy.I64 - 1) ≤ v ∧ v < 2 ^ (IScalarTy.numBits IScalarTy.I64 - 1) := by
  have hnum : IScalarTy.I64.numBits = 64 := by simp [IScalarTy.numBits]
  rw [hnum]
  norm_num
  omega

open Aeneas.Std in
/-- Closed form of the function result on in-range inputs. -/
lemma function_eq (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100) :
    Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount =
      ok (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64)
        (100 - ((purchaseAmount.val + 5) / 10) * 10) (inrange_val _ (by omega) (by omega))) := by
  unfold Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase
  -- step 1: purchaseAmount + 5#i64
  have h5 : ((5#i64 : I64).val) = 5 := by decide
  have h10 : ((10#i64 : I64).val) = 10 := by decide
  have h100 : ((100#i64 : I64).val) = 100 := by decide
  have step1 : purchaseAmount + 5#i64 =
      ok (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (purchaseAmount.val + 5)
        (inrange_val _ (by omega) (by omega))) := by
    exact add_ok purchaseAmount (5#i64) (purchaseAmount.val + 5) (by rw [h5])
      (inrange_val _ (by omega) (by omega))
  rw [step1, bind_ok]
  have hval1 : (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (purchaseAmount.val + 5)
        (inrange_val _ (by omega) (by omega))).val = purchaseAmount.val + 5 := ofIntCore_val _ _
  have step2 : (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (purchaseAmount.val + 5)
        (inrange_val _ (by omega) (by omega))) / 10#i64 =
      ok (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) ((purchaseAmount.val + 5) / 10)
        (inrange_val _ (by omega) (by omega))) := by
    obtain ⟨h, heq⟩ := div_ok (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (purchaseAmount.val + 5)
        (inrange_val _ (by omega) (by omega))) (10#i64) h10
        (by rw [hval1]; omega) (by rw [hval1]; omega)
    rw [heq]
    apply congrArg ok
    apply ofIntCore_congr
    rw [hval1, h10]
  rw [step2, bind_ok]
  have hval2 : (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) ((purchaseAmount.val + 5) / 10)
        (inrange_val _ (by omega) (by omega))).val = (purchaseAmount.val + 5) / 10 := ofIntCore_val _ _
  have step3 : (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) ((purchaseAmount.val + 5) / 10)
        (inrange_val _ (by omega) (by omega))) * 10#i64 =
      ok (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (((purchaseAmount.val + 5) / 10) * 10)
        (inrange_val _ (by omega) (by omega))) := by
    exact mul_ok (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) ((purchaseAmount.val + 5) / 10)
        (inrange_val _ (by omega) (by omega))) (10#i64) (((purchaseAmount.val + 5) / 10) * 10)
        (by rw [hval2, h10]) (by norm_num; omega)
  rw [step3, bind_ok]
  have hval3 : (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (((purchaseAmount.val + 5) / 10) * 10)
        (inrange_val _ (by omega) (by omega))).val = ((purchaseAmount.val + 5) / 10) * 10 := ofIntCore_val _ _
  have step4 : (100#i64 : I64) -
      (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (((purchaseAmount.val + 5) / 10) * 10)
        (inrange_val _ (by omega) (by omega))) =
      ok (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64)
        (100 - ((purchaseAmount.val + 5) / 10) * 10) (inrange_val _ (by omega) (by omega))) := by
    exact sub_ok (100#i64) (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64)
        (((purchaseAmount.val + 5) / 10) * 10) (inrange_val _ (by omega) (by omega)))
        (100 - ((purchaseAmount.val + 5) / 10) * 10) (by rw [hval3, h100])
        (by norm_num; omega)
  rw [step4]

/-- The function returns a result r such that r = 100 - R, where R is the unique integer satisfying all of the following: (1) R is a multiple of 10; (2) |purchaseAmount - R| is minimal among all multiples of 10; (3) if purchaseAmount is exactly midway between two multiples of 10, then R is the larger of those two. Equivalently, R = 10 * floor((purchaseAmount + 5) / 10), with floor division on nonnegative integers, and r = 100 - R.
  Preconditions: 0 <= purchaseAmount <= 100, where purchaseAmount denotes the mathematical integer value of the I64 argument. -/
theorem spec_1 (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100) :
    ∃ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r ∧
        IsNearestMultipleOfTen purchaseAmount.val (100 - r.val) ∧
          (100 - r.val) = roundedMultipleOfTen purchaseAmount.val := by
  set p := purchaseAmount.val with hp
  set R : ℤ := (p + 5) / 10 * 10 with hR
  have hRval : (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64)
      (100 - (p + 5) / 10 * 10) (inrange_val _ (by omega) (by omega))).val
      = 100 - R := ofIntCore_val _ _
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64)
      (100 - (p + 5) / 10 * 10) (inrange_val _ (by omega) (by omega)), ?_, ?_, ?_⟩
  · -- function_eq
    exact function_eq purchaseAmount h_lo h_hi
  · -- IsNearestMultipleOfTen p (100 - r.val)
    have hRle : 100 - (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64)
        (100 - (p + 5) / 10 * 10) (inrange_val _ (by omega) (by omega))).val = R := by
      rw [hRval]; omega
    rw [hRle]
    refine ⟨⟨(p + 5) / 10, by rw [hR]; ring⟩, ?_, ?_⟩
    · -- minimality
      intro R' ⟨k, hk⟩
      have hRq : R = 10 * ((p + 5) / 10) := by rw [hR]; ring
      rw [hk, hRq]
      exact (round_near p ((p + 5) / 10) k (by omega) (by omega)).1
    · -- tie-break
      intro R' ⟨k, hk⟩ htie
      have hRq : R = 10 * ((p + 5) / 10) := by rw [hR]; ring
      rw [hk, hRq] at htie ⊢
      have h := (round_near p ((p + 5) / 10) k (by omega) (by omega)).2 htie
      omega
  · -- 100 - r.val = roundedMultipleOfTen p
    rw [hRval, roundedMultipleOfTen, hR]
    omega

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
  sorry

theorem spec_8_neg :
    ¬ (∀ (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100), ∀ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r →
        (r.val = 0 ↔ 95 ≤ purchaseAmount.val ∧ purchaseAmount.val ≤ 100)) := by
  sorry

end AegisSpec.AccountBalanceAfterPurchase
