import Aegis.AccountBalanceAfterPurchase.Code.Funs

/-
Proof of `spec_6` (account-balance-after-rounded-purchase).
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

/-- `tryMk` of an in-range value is `ok (ofIntCore x h)`. -/
theorem tryMk_eq_some (x : ℤ)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    Aeneas.Std.IScalar.tryMk (IScalarTy.I64) x =
      Result.ok (Aeneas.Std.IScalar.ofIntCore x h) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 x = true := by
    rw [Aeneas.Std.IScalar.check_bounds_eq_inBounds]; exact h
  simp only [hb, dif_pos]
  rfl

/-- The value of `ofIntCore x h` is `x` when in range. -/
theorem ofIntCore_val (x : ℤ)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (Aeneas.Std.IScalar.ofIntCore x h).val = x := by
  show (Aeneas.Std.IScalar.ofIntCore x h).bv.toInt = x
  rw [Aeneas.Std.IScalar.ofIntCore_bv]
  rw [BitVec.toInt_ofInt]
  have hnb : IScalarTy.I64.numBits = 64 := rfl
  obtain ⟨h1, h2⟩ := h
  rw [Int.bmod_eq_of_le]
  · show -(2 ^ IScalarTy.I64.numBits / 2) ≤ x
    rw [hnb] at h1 ⊢; norm_num at h1 ⊢; omega
  · show x < (2 ^ IScalarTy.I64.numBits + 1) / 2
    rw [hnb] at h2 ⊢; norm_num at h2 ⊢; omega

/-- In-range predicate for I64 values. -/
def InRange64 (x : ℤ) : Prop := -2 ^ 63 ≤ x ∧ x < 2 ^ 63

theorem InRange64.numBits : IScalarTy.I64.numBits = 64 := rfl

/-- Value of `a + b` when in range. -/
theorem add_val {a b : I64} (h : InRange64 (a.val + b.val)) :
    ∀ v : I64, (a + b : Result I64) = Result.ok v → v.val = a.val + b.val := by
  intro v hv
  have hbnd : -2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val + b.val ∧
      a.val + b.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [InRange64.numBits]; exact h
  have hmk : (a + b : Result I64) =
      Result.ok (Aeneas.Std.IScalar.ofIntCore (a.val + b.val) hbnd) := by
    show Aeneas.Std.IScalar.add a b = _
    rw [Aeneas.Std.IScalar.add]
    exact tryMk_eq_some _ hbnd
  rw [hmk] at hv
  simp only [Result.ok.injEq] at hv
  have hv2 : v = Aeneas.Std.IScalar.ofIntCore (a.val + b.val) hbnd := hv.symm
  rw [hv2]
  exact ofIntCore_val _ hbnd

theorem min_I64 : Aeneas.Std.IScalar.min IScalarTy.I64 = -2^63 := by
  simp only [Aeneas.Std.IScalar.min]
  norm_num

/-- Value of `a / b` when the division does not hit the overflow case. -/
theorem div_val {a b : I64} (hb : b.val ≠ 0) (ha : a.val ≠ Aeneas.Std.IScalar.min IScalarTy.I64) :
    ∀ v : I64, (a / b : Result I64) = Result.ok v →
      v.val = a.val.tdiv b.val := by
  intro v hv
  -- reduce a / b to a.div b
  have hv' : Aeneas.Std.IScalar.div a b = Result.ok v := hv
  unfold Aeneas.Std.IScalar.div at hv'
  -- condition: b.val ≠ 0  and not overflow
  have hbne : (b.val != 0) = true := by simpa using hb
  have hdfalse : decide (a.val = Aeneas.Std.IScalar.min IScalarTy.I64) = false :=
    decide_eq_false_iff_not.mpr ha
  have hcond : ¬(decide (a.val = Aeneas.Std.IScalar.min IScalarTy.I64) &&
      decide (b.val = -1)) = true := by
    rw [hdfalse]; simp
  rw [if_pos hbne, if_pos hcond] at hv'
  simp only [Result.ok.injEq] at hv'
  -- hv' : a.bv.sdiv b.bv = v
  have hval : v.val = (a.bv.sdiv b.bv).toInt := by
    have := congrArg Aeneas.Std.IScalar.val hv'.symm
    exact this
  rw [hval, BitVec.toInt_sdiv_of_ne_or_ne]
  · rfl
  · left
    intro hcontra
    apply ha
    have hval2 : a.val = (BitVec.intMin 64).toInt := by
      show a.bv.toInt = (BitVec.intMin 64).toInt
      rw [hcontra]
    rw [hval2, BitVec.toInt_intMin_of_pos (by norm_num), min_I64]

/-- Value of `a * b` when in range. -/
theorem mul_val {a b : I64} (h : InRange64 (a.val * b.val)) :
    ∀ v : I64, (a * b : Result I64) = Result.ok v → v.val = a.val * b.val := by
  intro v hv
  have hbnd : -2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val * b.val ∧
      a.val * b.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [InRange64.numBits]; exact h
  have hmk : (a * b : Result I64) =
      Result.ok (Aeneas.Std.IScalar.ofIntCore (a.val * b.val) hbnd) := by
    show Aeneas.Std.IScalar.mul a b = _
    rw [Aeneas.Std.IScalar.mul]
    exact tryMk_eq_some _ hbnd
  rw [hmk] at hv
  simp only [Result.ok.injEq] at hv
  have hv2 : v = Aeneas.Std.IScalar.ofIntCore (a.val * b.val) hbnd := hv.symm
  rw [hv2]
  exact ofIntCore_val _ hbnd

/-- Value of `a - b` when in range. -/
theorem sub_val {a b : I64} (h : InRange64 (a.val - b.val)) :
    ∀ v : I64, (a - b : Result I64) = Result.ok v → v.val = a.val - b.val := by
  intro v hv
  have hbnd : -2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val - b.val ∧
      a.val - b.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [InRange64.numBits]; exact h
  have hmk : (a - b : Result I64) =
      Result.ok (Aeneas.Std.IScalar.ofIntCore (a.val - b.val) hbnd) := by
    show Aeneas.Std.IScalar.sub a b = _
    rw [Aeneas.Std.IScalar.sub]
    exact tryMk_eq_some _ hbnd
  rw [hmk] at hv
  simp only [Result.ok.injEq] at hv
  have hv2 : v = Aeneas.Std.IScalar.ofIntCore (a.val - b.val) hbnd := hv.symm
  rw [hv2]
  exact ofIntCore_val _ hbnd

/-- `add` in `ok` form. -/
theorem add_ok {a b : I64} (h : InRange64 (a.val + b.val)) :
    (a + b : Result I64) = Result.ok (Aeneas.Std.IScalar.ofIntCore (a.val + b.val)
        (by rw [InRange64.numBits]; exact h)) := by
  show Aeneas.Std.IScalar.add a b = _
  rw [Aeneas.Std.IScalar.add]
  exact tryMk_eq_some _ h

/-- `mul` in `ok` form. -/
theorem mul_ok {a b : I64} (h : InRange64 (a.val * b.val)) :
    (a * b : Result I64) = Result.ok (Aeneas.Std.IScalar.ofIntCore (a.val * b.val)
        (by rw [InRange64.numBits]; exact h)) := by
  show Aeneas.Std.IScalar.mul a b = _
  rw [Aeneas.Std.IScalar.mul]
  exact tryMk_eq_some _ h

/-- `sub` in `ok` form. -/
theorem sub_ok {a b : I64} (h : InRange64 (a.val - b.val)) :
    (a - b : Result I64) = Result.ok (Aeneas.Std.IScalar.ofIntCore (a.val - b.val)
        (by rw [InRange64.numBits]; exact h)) := by
  show Aeneas.Std.IScalar.sub a b = _
  rw [Aeneas.Std.IScalar.sub]
  exact tryMk_eq_some _ h

/-- `div` in `ok` form when the conditions hold. -/
theorem div_ok {a b : I64} (hb : b.val ≠ 0) (ha : a.val ≠ Aeneas.Std.IScalar.min IScalarTy.I64)
    (hr : InRange64 (a.val.tdiv b.val)) :
    (a / b : Result I64) = Result.ok (Aeneas.Std.IScalar.ofIntCore (a.val.tdiv b.val)
        (by
          have hnb : IScalarTy.I64.numBits = 64 := rfl
          show -2 ^ (IScalarTy.I64.numBits - 1) ≤ _ ∧ _ < 2 ^ (IScalarTy.I64.numBits - 1)
          rw [hnb]; exact hr)) := by
  show Aeneas.Std.IScalar.div a b = _
  unfold Aeneas.Std.IScalar.div
  have hbne : (b.val != 0) = true := by simpa using hb
  have hdfalse : decide (a.val = Aeneas.Std.IScalar.min IScalarTy.I64) = false :=
    decide_eq_false_iff_not.mpr ha
  have hcond : ¬(decide (a.val = Aeneas.Std.IScalar.min IScalarTy.I64) &&
      decide (b.val = -1)) = true := by rw [hdfalse]; simp
  rw [if_pos hbne, if_pos hcond]
  -- now goal: ok (↑(a.bv.sdiv b.bv)) = ok (ofIntCore (a.val.tdiv b.val) _)
  congr 1
  -- goal: a.bv.sdiv b.bv = ofIntCore (a.val.tdiv b.val) _
  have hne : a.bv ≠ BitVec.intMin 64 := by
    intro hcontra
    apply ha
    have hval2 : a.val = (BitVec.intMin 64).toInt := by
      show a.bv.toInt = (BitVec.intMin 64).toInt
      rw [hcontra]
    rw [hval2, BitVec.toInt_intMin_of_pos (by norm_num), min_I64]
  have hkey : (a.bv.sdiv b.bv).toInt = a.val.tdiv b.val := by
    have := BitVec.toInt_sdiv_of_ne_or_ne (w := 64) a.bv b.bv
    refine this (Or.inl ?_)
    intro hc
    apply hne
    exact hc
  have : (a.bv.sdiv b.bv#iscalar : I64).val = (Aeneas.Std.IScalar.ofIntCore (a.val.tdiv b.val)
      (by rw [InRange64.numBits]; exact hr)).val := by
    rw [ofIntCore_val]
    exact hkey
  exact Aeneas.Std.IScalar.val_eq_imp _ _ this

/-- Binding `ok` through a function reduces definitionally. -/
theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    (Result.ok a) >>= f = f a := by
  simp only [bind_tc_ok]

/-- The function returns the explicit value `100 - ((p+5)/10)*10` when the input is in range. -/
theorem func_eq_ok (p : I64) (h_lo : 0 ≤ p.val) (h_hi : p.val ≤ 100) :
    ∃ v : I64, Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase p =
        Result.ok v ∧ v.val = 100 - ((p.val + 5) / 10) * 10 := by
  -- literal values
  have h5 : (5#i64 : I64).val = 5 := rfl
  have h10 : (10#i64 : I64).val = 10 := rfl
  have h100 : (100#i64 : I64).val = 100 := rfl
  -- arithmetic facts about the truncated division
  have htdiv : (p.val + 5).tdiv 10 = (p.val + 5) / 10 := by
    rw [Int.tdiv_eq_ediv, if_pos (Or.inl (by omega : (0 : ℤ) ≤ p.val + 5))]
    simp
  -- step 1: p + 5 = ok v1, v1.val = p.val + 5
  set v1 : I64 := Aeneas.Std.IScalar.ofIntCore (p.val + 5)
    (by show -2 ^ (IScalarTy.I64.numBits - 1) ≤ _ ∧ _ < _
        rw [InRange64.numBits]; constructor <;> omega) with hv1def
  have hv1val : v1.val = p.val + 5 := ofIntCore_val _ _
  have hs1 : (p + 5#i64 : Result I64) = Result.ok v1 :=
    add_ok (by show -2 ^ 63 ≤ _ ∧ _ < 2 ^ 63; rw [h5]; constructor <;> omega)
  -- step 2: v1 / 10 = ok v2, v2.val = (p.val+5)/10
  set v2 : I64 := Aeneas.Std.IScalar.ofIntCore (v1.val.tdiv (10#i64).val)
    (by show -2 ^ (IScalarTy.I64.numBits - 1) ≤ _ ∧ _ < _
        rw [InRange64.numBits]; rw [hv1val, h10, htdiv]; constructor <;> omega) with hv2def
  have hv2val : v2.val = v1.val.tdiv (10#i64).val := ofIntCore_val _ _
  have hdiv10 : v1.val ≠ Aeneas.Std.IScalar.min IScalarTy.I64 := by
    rw [hv1val, min_I64]; omega
  have hs2 : (v1 / 10#i64 : Result I64) = Result.ok v2 :=
    div_ok (by rw [h10]; norm_num) hdiv10
      (by show -2 ^ 63 ≤ _ ∧ _ < 2 ^ 63; rw [hv1val, h10, htdiv]; constructor <;> omega)
  -- step 3: v2 * 10 = ok v3, v3.val = v2.val * 10
  set v3 : I64 := Aeneas.Std.IScalar.ofIntCore (v2.val * (10#i64).val)
    (by show -2 ^ (IScalarTy.I64.numBits - 1) ≤ _ ∧ _ < _
        rw [InRange64.numBits]; rw [hv2val, hv1val, h10, htdiv]; constructor <;> omega) with hv3def
  have hv3val : v3.val = v2.val * (10#i64).val := ofIntCore_val _ _
  have hs3 : (v2 * 10#i64 : Result I64) = Result.ok v3 :=
    mul_ok (by show -2 ^ 63 ≤ _ ∧ _ < 2 ^ 63; rw [hv2val, hv1val, h10, htdiv]; constructor <;> omega)
  -- step 4: 100 - v3 = ok v4, v4.val = 100 - v3.val
  set v4 : I64 := Aeneas.Std.IScalar.ofIntCore ((100#i64).val - v3.val)
    (by show -2 ^ (IScalarTy.I64.numBits - 1) ≤ _ ∧ _ < _
        rw [InRange64.numBits]; rw [hv3val, hv2val, hv1val, h10, h100, htdiv]; constructor <;> omega) with hv4def
  have hv4val : v4.val = (100#i64).val - v3.val := ofIntCore_val _ _
  have hs4 : (100#i64 - v3 : Result I64) = Result.ok v4 :=
    sub_ok (by show -2 ^ 63 ≤ _ ∧ _ < 2 ^ 63; rw [hv3val, hv2val, hv1val, h10, h100, htdiv]; constructor <;> omega)
  -- assemble
  refine ⟨v4, ?_, ?_⟩
  · show Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase p = _
    unfold Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase
    rw [hs1]
    show ((Result.ok v1 : Result I64) >>= fun i =>
        i / 10#i64 >>= fun i1 => i1 * 10#i64 >>= fun roundedAmount => 100#i64 - roundedAmount)
          = Result.ok v4
    rw [result_bind_ok, hs2, result_bind_ok, hs3, result_bind_ok, hs4]
  · -- value: v4.val = 100 - ((p.val+5)/10)*10
    rw [hv4val, h100, hv3val, hv2val, hv1val, h10, htdiv]

theorem spec_6 (purchaseAmount : I64) (h_lo : 0 ≤ purchaseAmount.val)
    (h_hi : purchaseAmount.val ≤ 100) :
    ∀ r : I64,
      Aegis.AccountBalanceAfterPurchase.account_balance_after_purchase purchaseAmount = ok r →
        |purchaseAmount.val - (100 - r.val)| ≤ 5 := by
  intro r hr
  obtain ⟨v, hv, hvval⟩ := func_eq_ok purchaseAmount h_lo h_hi
  have hr_eq : r = v := by
    have : (Result.ok r : Result I64) = Result.ok v := hr.symm.trans hv
    simpa using this
  rw [hr_eq, hvval]
  -- goal: |p.val - (100 - (100 - ((p.val+5)/10)*10))| ≤ 5
  set q : ℤ := (purchaseAmount.val + 5) / 10 with hq
  set m : ℤ := (purchaseAmount.val + 5) % 10 with hm
  have hmod : m ≥ 0 := Int.emod_nonneg _ (by norm_num)
  have hmod' : m < 10 := Int.emod_lt_of_pos _ (by norm_num)
  have hediv : m + 10 * q = purchaseAmount.val + 5 :=
    Int.emod_add_mul_ediv (purchaseAmount.val + 5) 10
  have hgoal : |purchaseAmount.val - (100 - (100 - q * 10))| = |m - 5| := by
    have : purchaseAmount.val - (100 - (100 - q * 10)) = m - 5 := by omega
    rw [this]
  rw [hgoal]
  rw [abs_le]
  constructor <;> omega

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
