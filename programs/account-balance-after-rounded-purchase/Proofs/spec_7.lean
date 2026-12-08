import Aegis.AccountBalanceAfterPurchase.Code.Funs

/-
Proof of `spec_7` (account-balance-after-rounded-purchase).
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

/-- Value of `ofInt`. -/
theorem ofInt_val' (x : ℤ)
    (h : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ x ∧ x ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64) :
    (Aeneas.Std.I64.ofInt x h).val = x :=
  Aeneas.Std.IScalar.ofInt_val_eq (Aeneas.Std.IScalar.bound_suffices Aeneas.Std.IScalarTy.I64 x h)

/-- Any value in the I64 range is a valid I64. -/
theorem i64_bounds (x : ℤ) (h0 : -2 ^ 63 ≤ x) (h1 : x < 2 ^ 63) :
    Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ x ∧ x ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 := by
  have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := rfl
  have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
  rw [hmin, hmax]; omega

theorem numBits_I64 : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl

/-- Generic reduction of `tryMk` to `ok` when the value is in range. -/
theorem tryMk_reduce (ty : Aeneas.Std.IScalarTy) (x : ℤ)
    (hx : -2 ^ (ty.numBits - 1) ≤ x ∧ x < 2 ^ (ty.numBits - 1)) :
    Aeneas.Std.IScalar.tryMk ty x
      = ok (Aeneas.Std.IScalar.ofIntCore x ⟨hx.1, hx.2⟩) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hcheck : Aeneas.Std.IScalar.check_bounds ty x = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    simp only [decide_eq_true_eq]; exact hx
  simp only [hcheck, dif_pos]
  rfl

/-- Helper: I64 range bound in terms of `numBits`. -/
theorem i64_range (x : ℤ) (h0 : -2 ^ 63 ≤ x) (h1 : x < 2 ^ 63) :
    -2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) ≤ x ∧ x < 2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) := by
  rw [numBits_I64]; exact ⟨h0, h1⟩

theorem val_ofIntCore (x : ℤ) (h : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) :
    (Aeneas.Std.IScalar.ofIntCore x (by rw [numBits_I64]; exact h)).val = x := by
  exact Aeneas.Std.IScalar.ofInt_val_eq (by rw [numBits_I64]; exact h)

/-- Addition reduces on `Result` scalars. -/
theorem add_reduce (a b : Aeneas.Std.I64)
    (hs : -2 ^ 63 ≤ a.val + b.val ∧ a.val + b.val < 2 ^ 63) :
    (a + b : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64))
      = ok (Aeneas.Std.IScalar.ofIntCore (a.val + b.val) (i64_range _ hs.1 hs.2)) := by
  show Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val + b.val) = _
  exact tryMk_reduce _ _ (i64_range _ hs.1 hs.2)

/-- Subtraction reduces on `Result` scalars. -/
theorem sub_reduce (a b : Aeneas.Std.I64)
    (hs : -2 ^ 63 ≤ a.val - b.val ∧ a.val - b.val < 2 ^ 63) :
    (a - b : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64))
      = ok (Aeneas.Std.IScalar.ofIntCore (a.val - b.val) (i64_range _ hs.1 hs.2)) := by
  show Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val - b.val) = _
  exact tryMk_reduce _ _ (i64_range _ hs.1 hs.2)

/-- Multiplication reduces on `Result` scalars. -/
theorem mul_reduce (a b : Aeneas.Std.I64)
    (hs : -2 ^ 63 ≤ a.val * b.val ∧ a.val * b.val < 2 ^ 63) :
    (a * b : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64))
      = ok (Aeneas.Std.IScalar.ofIntCore (a.val * b.val) (i64_range _ hs.1 hs.2)) := by
  show Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val * b.val) = _
  exact tryMk_reduce _ _ (i64_range _ hs.1 hs.2)

/-- Division reduces on `Result` scalars when the divisor is nonzero and no overflow. -/
theorem div_reduce (a b : Aeneas.Std.I64) (hb : b.val ≠ 0) (hb1 : b.val ≠ -1)
    (hs : -2 ^ 63 ≤ a.val.tdiv b.val ∧ a.val.tdiv b.val < 2 ^ 63) :
    (a / b : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64))
      = ok (Aeneas.Std.IScalar.ofIntCore (a.val.tdiv b.val) (i64_range _ hs.1 hs.2)) := by
  show Aeneas.Std.IScalar.div a b = _
  unfold Aeneas.Std.IScalar.div
  rw [if_pos (show ((b.val != 0 : Bool)) = true by simpa using hb)]
  rw [if_pos (by
    simp only [Bool.not_eq_true, Bool.and_eq_false_iff]
    right
    simp [hb1])]
  apply congrArg
  apply Aeneas.Std.IScalar.val_eq_imp
  show (Int64.ofBitVec (a.bv.sdiv b.bv)).toInt
      = (Aeneas.Std.IScalar.ofIntCore (a.val.tdiv b.val) (i64_range _ hs.1 hs.2)).val
  rw [Int64.ofBitVec_sdiv]
  rw [Int64.toInt_div_of_ne_right _ _ (by
    intro hcontra
    have h2 := congrArg Int64.toInt hcontra
    have hbv : (Int64.ofBitVec b.bv).toInt = b.val := rfl
    have hneg : (-1 : Int64).toInt = -1 := rfl
    rw [hbv, hneg] at h2
    exact hb1 h2)]
  rw [val_ofIntCore]
  · rfl
  · exact hs

/-- Truncated division by ten keeps values in the I64 range when the dividend is
    a moderate nonnegative integer. -/
theorem tdiv_ten_range (n : ℤ) (h0 : 0 ≤ n) (h1 : n ≤ 105) :
    -2 ^ 63 ≤ n.tdiv 10 ∧ n.tdiv 10 < 2 ^ 63 := by
  have hnn : 0 ≤ n.tdiv 10 := Int.tdiv_nonneg h0 (by norm_num)
  have hle : n.tdiv 10 ≤ n := Int.tdiv_le_self 10 h0
  constructor <;> omega

set_option maxHeartbeats 4000000 in
/-- Whenever the function returns a result r on an input satisfying the precondition, r = 100 if and only if 0 <= purchaseAmount <= 4.
  Preconditions: 0 <= purchaseAmount <= 100, where purchaseAmount denotes the mathematical integer value of the I64 argument. -/
theorem spec_7 (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100) :
    ∀ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r →
        (r.val = 100 ↔ 0 ≤ purchaseAmount.val ∧ purchaseAmount.val ≤ 4) := by
  intro r hr
  -- literal values
  have h5 : (5#i64 : Aeneas.Std.I64).val = 5 := rfl
  have h10 : (10#i64 : Aeneas.Std.I64).val = 10 := rfl
  have h100 : (100#i64 : Aeneas.Std.I64).val = 100 := rfl
  -- Step 1: purchaseAmount + 5 = ok (ofIntCore (pv+5))
  unfold Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase at hr
  rw [add_reduce purchaseAmount (5#i64) (by rw [h5]; omega)] at hr
  simp only [bind_ok] at hr
  -- Step 2: divide by 10
  let i : Aeneas.Std.I64 := Aeneas.Std.IScalar.ofIntCore (↑purchaseAmount + ↑5#i64)
    (i64_range _ (by rw [h5]; omega) (by rw [h5]; omega))
  have hiv : i.val = ↑purchaseAmount + ↑5#i64 :=
    val_ofIntCore (↑purchaseAmount + ↑5#i64) (by omega)
  rw [div_reduce i (10#i64) (by rw [h10]; omega) (by rw [h10]; omega) (by
    show -2 ^ 63 ≤ i.val.tdiv (10#i64).val ∧ i.val.tdiv (10#i64).val < 2 ^ 63
    rw [hiv, h10]
    exact tdiv_ten_range (↑purchaseAmount + ↑5#i64) (by omega) (by omega))] at hr
  simp only [bind_ok] at hr
  -- Step 3: multiply by 10
  have htr : -2 ^ 63 ≤ i.val.tdiv (10#i64).val ∧ i.val.tdiv (10#i64).val < 2 ^ 63 := by
    rw [hiv, h10]
    exact tdiv_ten_range (↑purchaseAmount + ↑5#i64) (by omega) (by omega)
  let i1 : Aeneas.Std.I64 :=
    Aeneas.Std.IScalar.ofIntCore (i.val.tdiv (10#i64).val)
      (i64_range _ htr.1 htr.2)
  have hi1v : i1.val = i.val.tdiv (10#i64).val :=
    val_ofIntCore (i.val.tdiv (10#i64).val) htr
  have hub : i.val.tdiv (10#i64).val ≤ i.val := Int.tdiv_le_self 10 (by rw [hiv]; omega)
  have hlb : 0 ≤ i.val.tdiv (10#i64).val := Int.tdiv_nonneg (by rw [hiv]; omega) (by norm_num)
  have hiub : i.val ≤ 105 := by rw [hiv]; omega
  have hq0 : 0 ≤ i.val.tdiv 10 := by rw [← h10]; exact hlb
  have hq1 : i.val.tdiv 10 ≤ 105 := by rw [← h10]; omega
  rw [mul_reduce i1 (10#i64) (by
    show -2 ^ 63 ≤ i1.val * (10#i64).val ∧ i1.val * (10#i64).val < 2 ^ 63
    rw [hi1v, h10]
    constructor <;> omega)] at hr
  simp only [bind_ok] at hr
  -- Step 4: subtract from 100
  have hmulb : -2 ^ 63 ≤ i1.val * (10#i64).val ∧ i1.val * (10#i64).val < 2 ^ 63 := by
    rw [hi1v, h10]; constructor <;> omega
  have hRv : (Aeneas.Std.IScalar.ofIntCore (↑i1 * ↑10#i64)
      (i64_range _ hmulb.1 hmulb.2)).val = i1.val * (10#i64).val :=
    val_ofIntCore (↑i1 * ↑10#i64) hmulb
  rw [sub_reduce (100#i64)
    (Aeneas.Std.IScalar.ofIntCore (↑i1 * ↑10#i64)
      (i64_range _ hmulb.1 hmulb.2)) (by
    rw [hRv, h100, hi1v, h10]
    constructor <;> omega)] at hr
  -- Now hr : ok (ofIntCore (100 - i1.val * 10) ...) = ok r
  simp only [Result.ok.injEq] at hr
  have hrval : r.val = (100#i64).val - i1.val * (10#i64).val := by
    have hv := congrArg (fun z : Aeneas.Std.I64 => z.val) hr.symm
    simpa using hv
  rw [h100, h10] at hrval
  -- name the quotient
  set q : ℤ := ((purchaseAmount : ℤ) + 5).tdiv 10 with hqdef
  -- i1.val = q
  have hi1v' : i1.val = q := by
    rw [hqdef, hi1v, h10, hiv]; norm_num
  rw [hi1v'] at hrval
  -- bounds on q
  have hq0 : 0 ≤ q := by
    rw [hqdef]; exact Int.tdiv_nonneg (by omega) (by norm_num)
  have hqle : q ≤ 10 := by
    rw [hqdef]
    have hmono : ((purchaseAmount : ℤ) + 5).tdiv 10 ≤ (105 : ℤ).tdiv 10 :=
      Int.tdiv_le_tdiv (by norm_num) (by omega)
    have : (105 : ℤ).tdiv 10 = 10 := by decide
    omega
  -- q = 0 ↔ pv ≤ 4
  have hqzero_iff : q = 0 ↔ (purchaseAmount : ℤ) ≤ 4 := by
    constructor
    · intro hq
      by_contra hcon
      push_neg at hcon
      have hge : (10 : ℤ) ≤ (purchaseAmount : ℤ) + 5 := by omega
      have hpos : 1 ≤ q := by
        rw [hqdef]
        have := Int.le_tdiv_of_mul_le (a := (1 : ℤ)) (b := (purchaseAmount : ℤ) + 5)
          (c := (10 : ℤ)) (by norm_num) (by omega)
        omega
      omega
    · intro hle
      rw [hqdef]
      exact Int.tdiv_eq_zero_of_lt (by omega) (by omega)
  constructor
  · intro hr100
    refine ⟨h_lo, ?_⟩
    have hq : q = 0 := by omega
    exact (hqzero_iff.mp hq)
  · intro ⟨_, hle4⟩
    have hq : q = 0 := hqzero_iff.mpr (by exact_mod_cast hle4)
    omega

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
