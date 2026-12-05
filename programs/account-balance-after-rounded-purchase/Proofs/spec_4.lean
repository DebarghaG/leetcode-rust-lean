import Aegis.AccountBalanceAfterPurchase.Code.Funs

/-
Proof of `spec_4` (account-balance-after-rounded-purchase).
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

theorem bv_ofIntCore {ty : IScalarTy} (x : ℤ)
    (hx : -2 ^ (ty.numBits - 1) ≤ x ∧ x < 2 ^ (ty.numBits - 1)) :
    (IScalar.ofIntCore x hx).bv = BitVec.ofNat ty.numBits ((x % 2 ^ ty.numBits).toNat) := by
  simp only [IScalar.ofIntCore]
  exact BitVec.ofFin_eq_ofNat

theorem val_ofIntCore {ty : IScalarTy} (hnb : 1 ≤ ty.numBits) (x : ℤ)
    (hx : -2 ^ (ty.numBits - 1) ≤ x ∧ x < 2 ^ (ty.numBits - 1))
    (hx0 : 0 ≤ x) :
    (IScalar.ofIntCore x hx).bv.toInt = x := by
  obtain ⟨h1, h2⟩ := hx
  rw [bv_ofIntCore, BitVec.toInt_ofNat']
  have hposZ : (0 : ℤ) < (2:ℤ) ^ ty.numBits := by positivity
  have hle : (2:ℤ) ^ (ty.numBits - 1) ≤ 2 ^ ty.numBits := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have hxlm : x < (2:ℤ) ^ ty.numBits := lt_of_lt_of_le h2 hle
  have hmod : x % (2 ^ ty.numBits) = x := Int.emod_eq_of_lt hx0 hxlm
  -- so (x % m).toNat cast back equals x
  have hcast : ((x % (2 ^ ty.numBits)).toNat : ℤ) = x := by
    rw [hmod]; exact Int.toNat_of_nonneg hx0
  rw [hcast]
  -- goal: (x : ℤ).bmod (2^numBits : ℕ) = x, with 0 ≤ x < 2^(numBits-1)
  have hpowN : (2:ℕ) ^ ty.numBits = 2 * 2 ^ (ty.numBits - 1) := by
    conv_lhs => rw [show ty.numBits = (ty.numBits - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hpowZ : (2:ℤ) ^ ty.numBits = 2 * 2 ^ (ty.numBits - 1) := by
    conv_lhs => rw [show ty.numBits = (ty.numBits - 1) + 1 by omega]
    rw [pow_succ]; ring
  apply Int.bmod_eq_of_le
  · -- -(m/2) ≤ x, with 0 ≤ x
    have : (0:ℤ) ≤ ((2 ^ ty.numBits : ℕ) : ℤ) := by positivity
    omega
  · -- x < (m+1)/2
    have hmZ : ((2 ^ ty.numBits : ℕ) : ℤ) = 2 * ((2 ^ (ty.numBits - 1) : ℕ) : ℤ) := by
      exact_mod_cast hpowN
    have hcastN : ((2 ^ (ty.numBits - 1) : ℕ) : ℤ) = (2:ℤ) ^ (ty.numBits - 1) := by
      push_cast; ring
    rw [hcastN] at hmZ
    omega
theorem tryMk_inBounds_ok (n : ℤ) (hn0 : 0 ≤ n)
    (h : IScalar.inBounds IScalarTy.I64 n) :
    ∃ s : IScalar IScalarTy.I64, IScalar.tryMk IScalarTy.I64 n = ok s ∧ s.val = n := by
  have hnb : 1 ≤ IScalarTy.I64.numBits := by decide
  obtain ⟨h1, h2⟩ := h
  have hb : IScalar.check_bounds IScalarTy.I64 n = true :=
    (IScalar.check_bounds_eq_inBounds IScalarTy.I64 n).mpr ⟨h1, h2⟩
  refine ⟨IScalar.ofIntCore n ⟨h1, h2⟩, ?_, ?_⟩
  · unfold IScalar.tryMk IScalar.tryMkOpt
    simp only [hb, dif_pos]
    rfl
  · exact val_ofIntCore hnb n ⟨h1, h2⟩ hn0

theorem mul_eq_tryMk (a b : I64) :
    (a * b : Result I64) = IScalar.tryMk IScalarTy.I64 (↑a * ↑b) := rfl

theorem sub_eq_tryMk (a b : I64) :
    (a - b : Result I64) = IScalar.tryMk IScalarTy.I64 (↑a - ↑b) := rfl

/-- The result of monadic integer division when no overflow/underflow conditions obtain. -/
theorem div_eq_ok (x y : I64) (hy0 : y.val ≠ 0) (hy : y.val ≠ -1) :
    (x / y : Result I64) =
      ok (IScalar.mk (ty := IScalarTy.I64) (BitVec.sdiv x.bv y.bv)) := by
  show (IScalar.div x y : Result I64) = _
  unfold IScalar.div
  have hc2 : ((¬ (decide (x.val = IScalar.min IScalarTy.I64) && decide (y.val = -1)) = Bool.true) :
      Prop) := by
    simp [hy]
  rw [if_pos (show ((y.val != 0) = Bool.true) by simp [hy0]), if_pos hc2]

/-- Value of the result of monadic integer division. -/
theorem div_val (x y : I64) (hy0 : y.val ≠ 0) (hy : y.val ≠ -1)
    (hxnn : 0 ≤ x.val) :
    ∃ s : IScalar IScalarTy.I64,
      (x / y : Result I64) = ok s ∧ s.val = x.val / y.val := by
  refine ⟨IScalar.mk (ty := IScalarTy.I64) (BitVec.sdiv x.bv y.bv),
    div_eq_ok x y hy0 hy, ?_⟩
  -- compute the value of the sdiv result
  have hne : x.bv ≠ BitVec.intMin 64 ∨ y.bv ≠ -1#(64 : ℕ) := by
    right
    intro hyb
    -- y.bv = -1 would make y.val = -1, contradiction
    have : y.val = -1 := by
      show y.bv.toInt = -1
      rw [hyb]; decide
    exact hy this
  have hval : (IScalar.mk (ty := IScalarTy.I64) (BitVec.sdiv x.bv y.bv)).val
      = (x.bv.sdiv y.bv).toInt := rfl
  rw [hval, BitVec.toInt_sdiv_of_ne_or_ne _ _ hne]
  -- now goal: (x.bv.toInt).tdiv (y.bv.toInt) = x.val / y.val
  show x.bv.toInt.tdiv y.bv.toInt = x.val / y.val
  have hxb : x.bv.toInt = x.val := rfl
  have hyb : y.bv.toInt = y.val := rfl
  rw [hxb, hyb]
  -- x.val ≥ 0, so tdiv = div
  exact Int.tdiv_eq_ediv_of_nonneg hxnn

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
  intro r hr
  -- abbreviations
  set pv := purchaseAmount.val with hpv
  have hnb64 : IScalarTy.I64.numBits = 64 := rfl
  have hb63 : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 := by rw [hnb64]
  have hlit5 : (5#i64 : I64).val = 5 := by decide
  have hlit10 : (10#i64 : I64).val = 10 := by decide
  have hlit100 : (100#i64 : I64).val = 100 := by decide
  -- Step 1: purchaseAmount + 5#i64 = ok s1 with s1.val = pv + 5
  obtain ⟨s1, hs1eq, hs1val⟩ := tryMk_inBounds_ok (pv + 5) (by omega)
    ⟨by omega, by omega⟩
  have e1 : (purchaseAmount + 5#i64 : Result I64) = ok s1 := by
    rw [show (purchaseAmount + 5#i64 : Result I64)
        = IScalar.tryMk IScalarTy.I64 (pv + 5) from rfl, hs1eq]
  -- Step 2: s1 / 10 = ok s2 with s2.val = (pv+5)/10
  obtain ⟨s2, hs2eq, hs2val⟩ := div_val s1 (10#i64) (by decide) (by decide) (by omega)
  have hs2v : s2.val = (pv + 5) / 10 := by rw [hs2val, hs1val, hlit10]
  -- Step 3: s2 * 10 = ok s3 with s3.val = ((pv+5)/10)*10
  obtain ⟨s3, hs3eq, hs3val⟩ := tryMk_inBounds_ok (((pv + 5) / 10) * 10) (by omega)
    ⟨by omega, by omega⟩
  have e3 : ((s2 : I64) * 10#i64 : Result I64) = ok s3 := by
    rw [mul_eq_tryMk, show (s2.val * (10#i64 : I64).val : ℤ) = ((pv + 5) / 10) * 10 by
      rw [hs2v, hlit10], hs3eq]
  -- Step 4: 100 - s3 = ok sf with sf.val = 100 - ((pv+5)/10)*10
  obtain ⟨sf, hsfeq, hsfval⟩ := tryMk_inBounds_ok (100 - (((pv + 5) / 10) * 10)) (by omega)
    ⟨by omega, by omega⟩
  have e4 : ((100#i64 - s3 : Result I64)) = ok sf := by
    rw [sub_eq_tryMk, show ((100#i64 : I64).val - s3.val : ℤ)
        = 100 - (((pv + 5) / 10) * 10) by rw [hs3val, hlit100], hsfeq]
  -- Chain the binds to compute the full function value
  have hfun : Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount
      = ok sf := by
    show (((purchaseAmount + 5#i64 : Result I64) >>= fun i =>
        (i / 10#i64 >>= fun i1 =>
          (i1 * 10#i64 >>= fun ra => (100#i64 - ra))))) = ok sf
    rw [e1, bind_tc_ok, hs2eq, bind_tc_ok, e3, bind_tc_ok, e4]
  -- ok injectivity: r = sf
  have hrsf : r = sf := ok_injective (hr.symm.trans hfun)
  -- compute r.val
  have hrval : r.val = 100 - (((pv + 5) / 10) * 10) := by
    rw [hrsf, hsfval]
  rw [hrval]
  omega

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
