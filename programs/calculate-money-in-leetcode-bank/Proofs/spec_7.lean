import Aegis.TotalMoney.Code.Funs

/-
Proof of `spec_7` (calculate-money-in-leetcode-bank).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.TotalMoneyRecurrence

/-!
# Recurrence for `total_money`

Helper lemmas computing the value of the `total_money` loop and a recurrence
relating `total_money (7*k)` and `total_money (7*(k-1))`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.TotalMoneyRecurrence

/-- The deposit on a given (nonnegative) day, indexed by a natural number. -/
def DepositN (d : ℕ) : ℤ := (d : ℤ).tdiv 7 + (d : ℤ).tmod 7 + 1

/-- Partial sum of deposits from `a` (inclusive) to `b` (exclusive), natural indices. -/
def SsumN (a b : ℕ) : ℤ := ∑ d ∈ Finset.Ico a b, DepositN d

theorem DepositN_nonneg (d : ℕ) : 0 ≤ DepositN d := by
  unfold DepositN
  have h1 : 0 ≤ (d : ℤ).tdiv 7 := Int.tdiv_nonneg (by positivity) (by norm_num)
  have h2 : 0 ≤ (d : ℤ).tmod 7 := Int.tmod_nonneg 7 (by positivity)
  omega

theorem SsumN_nonneg (a b : ℕ) : 0 ≤ SsumN a b := by
  unfold SsumN
  apply Finset.sum_nonneg
  intro d _
  exact DepositN_nonneg d

theorem DepositN_le (d : ℕ) : DepositN d ≤ d + 7 := by
  unfold DepositN
  have h1 : (d : ℤ).tdiv 7 ≤ (d : ℤ) := Int.tdiv_le_self 7 (by positivity)
  have h2 : (d : ℤ).tmod 7 ≤ 6 := by
    have := Int.tmod_lt_of_pos (a := (d : ℤ)) (b := 7) (by norm_num)
    omega
  have h0 : 0 ≤ (d : ℤ).tmod 7 := Int.tmod_nonneg 7 (by positivity)
  omega

theorem SsumN_self (a : ℕ) : SsumN a a = 0 := by
  simp [SsumN]

/-- A crude upper bound on the accumulated deposits up to day `n`. -/
theorem SsumN_le_sum (a b : ℕ) : SsumN a b ≤ ∑ d ∈ Finset.Ico a b, ((d : ℤ) + 7) := by
  unfold SsumN
  apply Finset.sum_le_sum
  intro d _
  exact DepositN_le d

theorem SsumN_bound (n : ℕ) (hn : n ≤ 1000) : SsumN 0 n ≤ 2^63 - 1 := by
  have hle := SsumN_le_sum 0 n
  refine le_trans hle ?_
  -- ∑_{d<n} (d+7) = (∑_{d<n} d) + 7n, and for n ≤ 1000 this is small
  have hcard : (Finset.Ico 0 n).card = n := by rw [Nat.card_Ico]; omega
  have hsplit : ∑ d ∈ Finset.Ico 0 n, ((d : ℤ) + 7) =
      (∑ d ∈ Finset.Ico 0 n, (d : ℤ)) + 7 * n := by
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard]
    push_cast
    ring
  rw [hsplit]
  have hsum : ∑ d ∈ Finset.Ico 0 n, (d : ℤ) ≤ (n : ℤ) * n := by
    calc ∑ d ∈ Finset.Ico 0 n, (d : ℤ) ≤ ∑ d ∈ Finset.Ico 0 n, (n : ℤ) := by
            apply Finset.sum_le_sum
            intro d hd
            simp only [Finset.mem_Ico] at hd
            exact_mod_cast hd.2.le
      _ = (n : ℤ) * n := by
            rw [Finset.sum_const, hcard]; push_cast; ring
  have hn' : (n : ℤ) ≤ 1000 := by exact_mod_cast hn
  have hn0 : (0 : ℤ) ≤ n := by positivity
  nlinarith [hsum, hn', hn0]

-- The number of bits of I64.
theorem numBits_I64 : Std.IScalarTy.I64.numBits = 64 := rfl

theorem val_lt_I64 (a : Std.I64) : a.val < 2^63 := by
  show a.bv.toInt < 2^63
  have := BitVec.toInt_lt (x := a.bv)
  simpa using this

theorem le_val_I64 (a : Std.I64) : -(2^63) ≤ a.val := by
  show -(2^63) ≤ a.bv.toInt
  have := BitVec.le_toInt (x := a.bv)
  simpa using this

/-- Value of a `mk (ofInt 64 x)` recovers `x` when `x` fits in the 63-bit range. -/
theorem mk_ofInt_val (x : ℤ) (h1 : -(2 ^ 63) ≤ x) (h2 : x ≤ 2 ^ 63 - 1) :
    (Std.IScalar.mk (ty := Std.IScalarTy.I64) (BitVec.ofInt 64 x)).val = x := by
  show (BitVec.ofInt 64 x).toInt = x
  exact BitVec.toInt_ofInt_eq_self (by norm_num) h1 (by omega)

theorem check_bounds_I64 (x : ℤ) (h1 : -(2^63) ≤ x) (h2 : x ≤ 2^63 - 1) :
    Std.IScalar.check_bounds Std.IScalarTy.I64 x = true := by
  unfold Std.IScalar.check_bounds
  rw [decide_eq_true_iff]
  refine ⟨?_, ?_⟩
  · simpa [Std.IScalarTy.numBits] using h1
  · have : x < 2^63 := by omega
    simpa [Std.IScalarTy.numBits] using this

theorem tryMkOpt_I64 (x : ℤ) (h1 : -(2^63) ≤ x) (h2 : x ≤ 2^63 - 1) :
    Std.IScalar.tryMkOpt Std.IScalarTy.I64 x =
      some (Std.IScalar.ofIntCore (ty := Std.IScalarTy.I64) x
        (by show -(2^(Std.IScalarTy.I64.numBits - 1)) ≤ x ∧ x < 2^(Std.IScalarTy.I64.numBits - 1);
            rw [numBits_I64]; omega)) := by
  unfold Std.IScalar.tryMkOpt
  rw [dif_pos (check_bounds_I64 x h1 h2)]

theorem tryMk_I64 (x : ℤ) (h1 : -(2^63) ≤ x) (h2 : x ≤ 2^63 - 1) :
    Std.IScalar.tryMk Std.IScalarTy.I64 x =
      Std.Result.ok (Std.IScalar.ofIntCore (ty := Std.IScalarTy.I64) x
        (by show -(2^(Std.IScalarTy.I64.numBits - 1)) ≤ x ∧ x < 2^(Std.IScalarTy.I64.numBits - 1);
            rw [numBits_I64]; omega)) := by
  unfold Std.IScalar.tryMk
  rw [tryMkOpt_I64 x h1 h2]
  rfl

/-- Value of a division by 7. -/
theorem div7_val (x : Std.I64) : ∃ z : Std.I64,
    Std.IScalar.div (ty := Std.IScalarTy.I64) x (7#i64) = ok z ∧ (z : ℤ) = (x : ℤ).tdiv 7 := by
  unfold Std.IScalar.div
  rw [if_pos (by norm_num), if_pos (by norm_num)]
  refine ⟨_, rfl, ?_⟩
  have key := BitVec.toInt_sdiv_of_ne_or_ne (w := 64) x.bv ((7#i64).bv) (Or.inr (by decide))
  rw [show BitVec.toInt ((7#i64).bv) = 7 from rfl] at key
  exact key

/-- Value of a mod by 7. -/
theorem rem7_val (x : Std.I64) : ∃ z : Std.I64,
    Std.IScalar.rem (ty := Std.IScalarTy.I64) x (7#i64) = ok z ∧ (z : ℤ) = (x : ℤ).tmod 7 := by
  unfold Std.IScalar.rem
  rw [if_pos (by norm_num)]
  refine ⟨_, rfl, ?_⟩
  have key := BitVec.toInt_srem (w := 64) x.bv ((7#i64).bv)
  rw [show BitVec.toInt ((7#i64).bv) = 7 from rfl] at key
  exact key

/-- Value of an addition, when the sum is in range. -/
theorem add7_val (x y : Std.I64) (h1 : -(2^63) ≤ (x:ℤ) + (y:ℤ)) (h2 : (x:ℤ) + (y:ℤ) ≤ 2^63 - 1) :
    ∃ z : Std.I64, Std.IScalar.add (ty := Std.IScalarTy.I64) x y = ok z ∧
      (z : ℤ) = (x : ℤ) + (y : ℤ) := by
  rw [show Std.IScalar.add (ty := Std.IScalarTy.I64) x y =
      Std.IScalar.tryMk (ty := Std.IScalarTy.I64) ((x:ℤ)+(y:ℤ)) from rfl,
      tryMk_I64 ((x:ℤ)+(y:ℤ)) h1 h2]
  exact ⟨_, rfl, Aeneas.Std.IScalar.ofInt_val_eq (ty := Std.IScalarTy.I64)
    ⟨by rw [numBits_I64]; omega, by rw [numBits_I64]; omega⟩⟩

/-- One iteration of the loop body: when `day < n`, it produces the next total and day. -/
theorem body_step (n total day : Std.I64) (h : day < n)
    (htv : 0 ≤ total.val) (hdv : 0 ≤ day.val) (hdayub : day.val ≤ 1000)
    (hbd : total.val + day.val.tdiv 7 + day.val.tmod 7 + 1 ≤ 2^63 - 1) :
    ∃ t1 d1 : Std.I64,
      Aegis.TotalMoney.total_money_loop.body n total day = ok (cont (t1, d1)) ∧
      t1.val = total.val + day.val.tdiv 7 + day.val.tmod 7 + 1 ∧
      d1.val = day.val + 1 := by
  have hb : Aegis.TotalMoney.total_money_loop.body n total day =
      (do
        let week ← Std.IScalar.div (ty := Std.IScalarTy.I64) day (7#i64)
        let weekday ← Std.IScalar.rem (ty := Std.IScalarTy.I64) day (7#i64)
        let i ← Std.IScalar.add (ty := Std.IScalarTy.I64) total week
        let i1 ← Std.IScalar.add (ty := Std.IScalarTy.I64) i weekday
        let total1 ← Std.IScalar.add (ty := Std.IScalarTy.I64) i1 (1#i64)
        let day1 ← Std.IScalar.add (ty := Std.IScalarTy.I64) day (1#i64)
        ok (cont (total1, day1))) := by
    unfold Aegis.TotalMoney.total_money_loop.body
    rw [if_pos h]
    rfl
  obtain ⟨w, hw, hwv⟩ := div7_val day
  obtain ⟨wd, hwd, hwdv⟩ := rem7_val day
  -- value facts
  have hone : ((1#i64 : Std.I64) : ℤ) = 1 := rfl
  have hw0 : (0:ℤ) ≤ w.val := by rw [hwv]; exact Int.tdiv_nonneg hdv (by norm_num)
  have hwd0 : (0:ℤ) ≤ wd.val := by rw [hwdv]; exact Int.tmod_nonneg 7 hdv
  have honev : ((1#i64 : Std.I64)).val = 1 := rfl
  obtain ⟨i, hi, hiv⟩ := add7_val total w (by rw [hwv]; omega) (by rw [hwv]; omega)
  obtain ⟨i1, hi1, hi1v⟩ := add7_val i wd (by rw [hiv, hwdv]; omega) (by rw [hiv, hwdv]; omega)
  obtain ⟨t1, ht1, ht1v⟩ := add7_val i1 (1#i64) (by rw [hi1v, honev]; omega) (by rw [hi1v, honev]; omega)
  obtain ⟨d1, hd1, hd1v⟩ := add7_val day (1#i64) (by rw [honev]; omega) (by rw [honev]; omega)
  rw [hw, hwd] at hb
  simp only [Std.pure_bind, hi, hi1, ht1, hd1] at hb
  refine ⟨t1, d1, hb, ?_, ?_⟩
  · simp only [ht1v, hi1v, hiv, hwv, hwdv, honev]
  · rw [hd1v, honev]

/-- Peel the bottom term from an `SsumN` sum. -/
theorem SsumN_succ_bot (a b : ℕ) (hab : a < b) :
    SsumN a b = DepositN a + SsumN (a + 1) b := by
  unfold SsumN
  exact Finset.sum_eq_sum_Ico_succ_bot hab DepositN

/-- One unfolding step of the loop. -/
theorem loop_step (n total day t1 d1 : Std.I64)
    (h : Aegis.TotalMoney.total_money_loop.body n total day = ok (cont (t1, d1))) :
    Aegis.TotalMoney.total_money_loop n total day =
      Aegis.TotalMoney.total_money_loop n t1 d1 := by
  conv_lhs => unfold Aegis.TotalMoney.total_money_loop Aeneas.Std.loop
  simp only [h, Std.pure_bind]
  conv_rhs => unfold Aegis.TotalMoney.total_money_loop Aeneas.Std.loop
  simp only [Std.pure_bind]
  conv_lhs => unfold Aeneas.Std.loop

/-- Characterization of the loop: the result value is the accumulated deposits
from `day` up to `n`. -/
theorem loop_eq (n : Std.I64) :
    ∀ (m : ℕ) (total day : Std.I64),
      (n.val - day.val).toNat = m → 0 ≤ total.val → 0 ≤ day.val → day.val ≤ n.val →
      n.val ≤ 1000 → day.val ≤ 1000 →
      total.val + SsumN day.val.toNat n.val.toNat ≤ 2^63 - 1 →
      Aegis.TotalMoney.total_money_loop n total day =
        ok (Std.IScalar.mk (ty := Std.IScalarTy.I64)
          (BitVec.ofInt 64 (total.val + SsumN day.val.toNat n.val.toNat))) := by
  intro m
  induction m with
  | zero =>
    intro total day hm htot hday0 hday hn hdayub hbd
    -- here n.val - day.val = 0 and day ≤ n, so day = n
    have hdn : day.val = n.val := by omega
    have hdle : n ≤ day := (IScalar.le_equiv n day).mpr (by omega)
    -- body returns done total
    have hb : Aegis.TotalMoney.total_money_loop.body n total day = ok (done total) := by
      unfold Aegis.TotalMoney.total_money_loop.body
      rw [if_neg (not_lt.mpr hdle)]
    -- unfold loop once
    have hloop : Aegis.TotalMoney.total_money_loop n total day = ok total := by
      conv_lhs => unfold Aegis.TotalMoney.total_money_loop Aeneas.Std.loop
      simp only [hb, Std.pure_bind]
    rw [hloop]
    -- result value: SsumN n n = 0
    have hzero : SsumN day.val.toNat n.val.toNat = 0 := by
      rw [hdn]; simp [SsumN]
    rw [hzero]
    congr 1
    apply IScalar.val_eq_imp
    show total.val = (BitVec.ofInt 64 (total.val + 0)).toInt
    rw [BitVec.toInt_ofInt_eq_self (by norm_num)
      (by have := le_val_I64 total; have := val_lt_I64 total; omega)
      (by have := le_val_I64 total; have := val_lt_I64 total; omega)]
    ring
  | succ k ih =>
    intro total day hm htot hday0 hday hn hdayub hbd
    -- day < n since (n.val - day.val).toNat = k+1 > 0
    have hdln : day < n := by
      apply IScalar.lt_imp
      have : 0 < (n.val - day.val).toNat := by omega
      omega
    have hdnv : day.val < n.val := (IScalar.lt_equiv day n).mp hdln
    have hlt : day.val.toNat < n.val.toNat := by omega
    have htdiv : 0 ≤ day.val.tdiv 7 := Int.tdiv_nonneg hday0 (by norm_num)
    have htmod : 0 ≤ day.val.tmod 7 := Int.tmod_nonneg 7 hday0
    -- the invariant in the shape body_step expects
    have hbd_old : total.val + day.val.tdiv 7 + day.val.tmod 7 + 1 ≤ 2^63 - 1 := by
      have hsplit := SsumN_succ_bot day.val.toNat n.val.toNat hlt
      have hnn := SsumN_nonneg (day.val.toNat + 1) n.val.toNat
      have hdep : DepositN day.val.toNat = day.val.tdiv 7 + day.val.tmod 7 + 1 := by
        unfold DepositN
        congr 2
        · rw [Int.toNat_of_nonneg hday0]
        · rw [Int.toNat_of_nonneg hday0]
      -- total + SsumN day n = total + DepositN day + SsumN (day+1) n
      have : total.val + SsumN day.val.toNat n.val.toNat =
          total.val + (day.val.tdiv 7 + day.val.tmod 7 + 1) + SsumN (day.val.toNat + 1) n.val.toNat := by
        rw [← hdep]; rw [hsplit]; ring
      omega
    -- one body step
    obtain ⟨t1, d1, hbody, ht1v, hd1v⟩ :=
      body_step n total day hdln htot hday0 hdayub hbd_old
    -- unfold loop once
    have hloop : Aegis.TotalMoney.total_money_loop n total day =
        Aegis.TotalMoney.total_money_loop n t1 d1 := loop_step n total day t1 d1 hbody
    rw [hloop]
    -- apply ih at (t1, d1) with m = k
    have hm' : (n.val - d1.val).toNat = k := by rw [hd1v]; omega
    have hd1n : (d1.val).toNat = (day.val).toNat + 1 := by
      have h0 : 0 ≤ day.val := by omega
      omega
    have hd1_ub : d1.val ≤ 1000 := by rw [hd1v]; omega
    -- the invariant value is preserved across the step
    have heq : t1.val + SsumN d1.val.toNat n.val.toNat =
        total.val + SsumN day.val.toNat n.val.toNat := by
      rw [ht1v, hd1n]
      have hlt : day.val.toNat < n.val.toNat := by omega
      rw [SsumN_succ_bot day.val.toNat n.val.toNat hlt]
      unfold DepositN
      rw [Int.toNat_of_nonneg hday0]
      ring
    have hbd' : t1.val + SsumN d1.val.toNat n.val.toNat ≤ 2^63 - 1 := by
      rw [heq]; exact hbd
    have key := ih t1 d1 hm' (by rw [ht1v]; omega) (by rw [hd1v]; omega)
      (by rw [hd1v]; omega) hn hd1_ub hbd'
    rw [key]
    congr 2
    exact congrArg (BitVec.ofInt 64) heq

theorem zero_val_I64 : (0#i64 : Std.I64).val = 0 := rfl

/-- Deposit on a day `7*w + i` with `i < 7`. -/
theorem DepositN_add_mul (w i : ℕ) (hi : i < 7) :
    DepositN (7 * w + i) = w + i + 1 := by
  unfold DepositN
  have hcast : ((7 * w + i : ℕ) : ℤ) = 7 * (w : ℤ) + (i : ℤ) := by push_cast; ring
  rw [hcast]
  have hkey := (Int.tdiv_tmod_unique (a := 7 * (w : ℤ) + (i : ℤ)) (b := 7)
    (r := (i : ℤ)) (q := (w : ℤ)) (by positivity) (by norm_num)).mpr
  have hval : (i : ℤ) + 7 * (w : ℤ) = 7 * (w : ℤ) + (i : ℤ) := by ring
  have hrange : (0 : ℤ) ≤ (i : ℤ) ∧ (i : ℤ) < (7 : ℤ).natAbs := by
    constructor
    · positivity
    · simpa using hi
  obtain ⟨hdiv, hmod⟩ := hkey ⟨by linarith [hval], hrange.1, hrange.2⟩
  rw [hdiv, hmod]

/-- Characterization of `total_money` at any `n` with `0 ≤ n.val ≤ 1000`. -/
theorem total_money_value (n : Std.I64) (hn0 : 0 ≤ n.val) (hn : n.val ≤ 1000) :
    Aegis.TotalMoney.total_money n =
      ok (Std.IScalar.mk (ty := Std.IScalarTy.I64)
        (BitVec.ofInt 64 (SsumN 0 n.val.toNat))) := by
  unfold Aegis.TotalMoney.total_money
  have hbnd : (0#i64 : Std.I64).val + SsumN (0#i64 : Std.I64).val.toNat n.val.toNat ≤ 2^63 - 1 := by
    rw [zero_val_I64]
    have hb := SsumN_bound n.val.toNat (by omega)
    simpa [zero_val_I64] using hb
  have key := loop_eq n n.val.toNat (0#i64) (0#i64)
    (by rw [zero_val_I64]; simp)
    (by rw [zero_val_I64]) (by rw [zero_val_I64])
    (by rw [zero_val_I64]; exact hn0) hn
    (by rw [zero_val_I64]; norm_num) hbnd
  rw [key]
  congr 1
  apply IScalar.val_eq_imp
  rw [zero_val_I64, zero_add]
  norm_num

/-- The sum of deposits over one calendar week starting at day `7*w`. -/
theorem SsumN_week (w : ℕ) : SsumN (7 * w) (7 * w + 7) = 7 * w + 28 := by
  have h0 : 7 * w < 7 * w + 7 := by omega
  rw [SsumN_succ_bot (7 * w) (7 * w + 7) h0]
  have h1 : 7 * w + 1 < 7 * w + 7 := by omega
  rw [SsumN_succ_bot (7 * w + 1) (7 * w + 7) h1]
  have h2 : 7 * w + 2 < 7 * w + 7 := by omega
  rw [SsumN_succ_bot (7 * w + 2) (7 * w + 7) h2]
  have h3 : 7 * w + 3 < 7 * w + 7 := by omega
  rw [SsumN_succ_bot (7 * w + 3) (7 * w + 7) h3]
  have h4 : 7 * w + 4 < 7 * w + 7 := by omega
  rw [SsumN_succ_bot (7 * w + 4) (7 * w + 7) h4]
  have h5 : 7 * w + 5 < 7 * w + 7 := by omega
  rw [SsumN_succ_bot (7 * w + 5) (7 * w + 7) h5]
  have h6 : 7 * w + 6 < 7 * w + 7 := by omega
  rw [SsumN_succ_bot (7 * w + 6) (7 * w + 7) h6]
  have e0 : DepositN (7 * w) = w + 0 + 1 := by
    have := DepositN_add_mul w 0 (by omega); simpa using this
  have e1 : DepositN (7 * w + 1) = w + 1 + 1 := by
    have := DepositN_add_mul w 1 (by omega); simpa using this
  have e2 : DepositN (7 * w + 2) = w + 2 + 1 := by
    have := DepositN_add_mul w 2 (by omega); simpa using this
  have e3 : DepositN (7 * w + 3) = w + 3 + 1 := by
    have := DepositN_add_mul w 3 (by omega); simpa using this
  have e4 : DepositN (7 * w + 4) = w + 4 + 1 := by
    have := DepositN_add_mul w 4 (by omega); simpa using this
  have e5 : DepositN (7 * w + 5) = w + 5 + 1 := by
    have := DepositN_add_mul w 5 (by omega); simpa using this
  have e6 : DepositN (7 * w + 6) = w + 6 + 1 := by
    have := DepositN_add_mul w 6 (by omega); simpa using this
  rw [e0, e1, e2, e3, e4, e5, e6]
  have hself : SsumN (7 * w + 6 + 1) (7 * w + 7) = 0 := by
    norm_num [SsumN_self]
  rw [hself]
  push_cast
  ring

end Aegis.TotalMoneyRecurrence

end -- Aegis.TotalMoneyRecurrence

/-!
# Specifications of `Aegis.TotalMoney.total_money`

LeetCode problem `calculate-money-in-leetcode-bank`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.TotalMoney

def i64OfInt (x : ℤ) : Aeneas.Std.I64 := ⟨BitVec.ofInt 64 x⟩

/-- The function returns a result r and r = Σ_{d=1}^{n} ( ((d-1) / 7) + 1 + ((d-1) mod 7) ), where / is integer division (floor) and mod is the remainder, so 0 <= (d-1) mod 7 < 7.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_1 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧
      r.val = ∑ d ∈ Finset.Icc (1 : ℕ) n.val.toNat,
        (((d : ℤ) - 1) / 7 + 1 + ((d : ℤ) - 1) % 7) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧
      r.val = ∑ d ∈ Finset.Icc (1 : ℕ) n.val.toNat,
        (((d : ℤ) - 1) / 7 + 1 + ((d : ℤ) - 1) % 7)) := by
  sorry

/-- Let q = n / 7 and rem = n mod 7, where / is integer division (floor) and mod is the remainder (0 <= rem < 7). The function returns a result r and r = 7*q*(q+1)/2 + 21*q + rem*(q+1) + rem*(rem-1)/2. The divisions by 2 are exact.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_2 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧
      r.val = (let q := n.val / 7
               let rem := n.val % 7
               7 * q * (q + 1) / 2 + 21 * q + rem * (q + 1) + rem * (rem - 1) / 2) := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧
      r.val = (let q := n.val / 7
               let rem := n.val % 7
               7 * q * (q + 1) / 2 + 21 * q + rem * (q + 1) + rem * (rem - 1) / 2)) := by
  sorry

/-- The function returns a result r and r >= n.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_3 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧ n.val ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧ n.val ≤ r.val) := by
  sorry

/-- The function returns a result r and r <= 74926.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_4 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧ r.val ≤ 74926 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧ r.val ≤ 74926) := by
  sorry

/-- Let r_n be the result returned by total_money(n) and r_{n-1} be the result returned by total_money(n-1). Then r_n - r_{n-1} = ((n-1) / 7) + 1 + ((n-1) mod 7), with / and mod as integer division and remainder.
  Preconditions: 2 <= n <= 1000. -/
theorem spec_5 (n : Aeneas.Std.I64) (hn1 : 2 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ rn rprev : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money n = ok rn ∧
      Aegis.TotalMoney.total_money (i64OfInt (n.val - 1)) = ok rprev ∧
      rn.val - rprev.val = (n.val - 1) / 7 + 1 + (n.val - 1) % 7 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 2 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ rn rprev : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money n = ok rn ∧
      Aegis.TotalMoney.total_money (i64OfInt (n.val - 1)) = ok rprev ∧
      rn.val - rprev.val = (n.val - 1) / 7 + 1 + (n.val - 1) % 7) := by
  sorry

/-- Let r_n = total_money(n) and r_m = total_money(m). Then r_m > r_n.
  Preconditions: 1 <= n < m <= 1000. -/
theorem spec_6 (n m : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hnm : n.val < m.val)
    (hm : m.val ≤ 1000) :
    ∃ rn rm : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money n = ok rn ∧
      Aegis.TotalMoney.total_money m = ok rm ∧
      rn.val < rm.val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (n m : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hnm : n.val < m.val)
    (hm : m.val ≤ 1000), ∃ rn rm : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money n = ok rn ∧
      Aegis.TotalMoney.total_money m = ok rm ∧
      rn.val < rm.val) := by
  sorry

/-- Let r = total_money(7*k) and r' = total_money(7*(k-1)). Then r - r' = 7*k + 21.
  Preconditions: 2 <= k and 7*k <= 1000. -/
theorem spec_7 (k : ℤ) (hk1 : 2 ≤ k) (hk2 : 7 * k ≤ 1000) :
    ∃ r r' : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money (i64OfInt (7 * k)) = ok r ∧
      Aegis.TotalMoney.total_money (i64OfInt (7 * (k - 1))) = ok r' ∧
      r.val - r'.val = 7 * k + 21 := by
  -- nonnegativity of the two indices
  have h7k0 : (0 : ℤ) ≤ 7 * k := by omega
  have h7k10 : (0 : ℤ) ≤ 7 * (k - 1) := by omega
  -- values of the indices
  have hv1 : (i64OfInt (7 * k)).val = 7 * k := by
    show (BitVec.ofInt 64 (7 * k)).toInt = 7 * k
    exact BitVec.toInt_ofInt_eq_self (by norm_num) (by omega) (by omega)
  have hv2 : (i64OfInt (7 * (k - 1))).val = 7 * (k - 1) := by
    show (BitVec.ofInt 64 (7 * (k - 1))).toInt = 7 * (k - 1)
    exact BitVec.toInt_ofInt_eq_self (by norm_num) (by omega) (by omega)
  -- bounds
  have hb1 : (i64OfInt (7 * k)).val ≤ 1000 := by rw [hv1]; exact hk2
  have hb2 : (i64OfInt (7 * (k - 1))).val ≤ 1000 := by rw [hv2]; omega
  have h01 : (0 : ℤ) ≤ (i64OfInt (7 * k)).val := by rw [hv1]; exact h7k0
  have h02 : (0 : ℤ) ≤ (i64OfInt (7 * (k - 1))).val := by rw [hv2]; exact h7k10
  -- evaluate the two monies: pick the witnesses given by the value lemma
  refine ⟨Std.IScalar.mk (ty := Std.IScalarTy.I64)
      (BitVec.ofInt 64 (Aegis.TotalMoneyRecurrence.SsumN 0 (i64OfInt (7 * k)).val.toNat)),
    Std.IScalar.mk (ty := Std.IScalarTy.I64)
      (BitVec.ofInt 64 (Aegis.TotalMoneyRecurrence.SsumN 0 (i64OfInt (7 * (k - 1))).val.toNat)),
    Aegis.TotalMoneyRecurrence.total_money_value (i64OfInt (7 * k)) h01 hb1,
    Aegis.TotalMoneyRecurrence.total_money_value (i64OfInt (7 * (k - 1))) h02 hb2, ?_⟩
  -- nat index of the lower bound: m = (k - 1) as a natural number
  set m : ℕ := (k - 1).toNat with hm
  have hmk : (m : ℤ) = k - 1 := by rw [hm, Int.toNat_of_nonneg (by omega)]
  -- nat indices of the two monies: 7*k = 7*m+7 and 7*(k-1) = 7*m
  have hn1 : (i64OfInt (7 * k)).val.toNat = 7 * m + 7 := by
    rw [hv1]
    have h : ((7 * k).toNat : ℤ) = ((7 * m + 7 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h7k0]; push_cast; rw [hmk]; ring
    exact_mod_cast h
  have hn2 : (i64OfInt (7 * (k - 1))).val.toNat = 7 * m := by
    rw [hv2]
    have h : ((7 * (k - 1)).toNat : ℤ) = ((7 * m : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h7k10]; push_cast; rw [hmk]
    exact_mod_cast h
  -- bounds for the two cumulative sums
  have hbnd1 : Aegis.TotalMoneyRecurrence.SsumN 0 (i64OfInt (7 * k)).val.toNat ≤ 2 ^ 63 - 1 :=
    Aegis.TotalMoneyRecurrence.SsumN_bound _ (by rw [hv1]; omega)
  have hbnd2 : Aegis.TotalMoneyRecurrence.SsumN 0 (i64OfInt (7 * (k - 1))).val.toNat ≤ 2 ^ 63 - 1 :=
    Aegis.TotalMoneyRecurrence.SsumN_bound _ (by rw [hv2]; omega)
  -- values of the two witnesses
  have hrval : (Std.IScalar.mk (ty := Std.IScalarTy.I64)
      (BitVec.ofInt 64 (Aegis.TotalMoneyRecurrence.SsumN 0 (i64OfInt (7 * k)).val.toNat))).val
      = Aegis.TotalMoneyRecurrence.SsumN 0 (i64OfInt (7 * k)).val.toNat :=
    Aegis.TotalMoneyRecurrence.mk_ofInt_val _
      (le_trans (by norm_num) (Aegis.TotalMoneyRecurrence.SsumN_nonneg 0 _)) hbnd1
  have hr'val : (Std.IScalar.mk (ty := Std.IScalarTy.I64)
      (BitVec.ofInt 64 (Aegis.TotalMoneyRecurrence.SsumN 0 (i64OfInt (7 * (k - 1))).val.toNat))).val
      = Aegis.TotalMoneyRecurrence.SsumN 0 (i64OfInt (7 * (k - 1))).val.toNat :=
    Aegis.TotalMoneyRecurrence.mk_ofInt_val _
      (le_trans (by norm_num) (Aegis.TotalMoneyRecurrence.SsumN_nonneg 0 _)) hbnd2
  -- telescoping: SsumN 0 (7m) + SsumN (7m) (7m+7) = SsumN 0 (7m+7)
  have htel : Aegis.TotalMoneyRecurrence.SsumN 0 (7 * m + 7) =
      Aegis.TotalMoneyRecurrence.SsumN 0 (7 * m)
        + Aegis.TotalMoneyRecurrence.SsumN (7 * m) (7 * m + 7) := by
    unfold Aegis.TotalMoneyRecurrence.SsumN
    exact (Finset.sum_Ico_consecutive Aegis.TotalMoneyRecurrence.DepositN (by omega) (by omega)).symm
  -- the week from day 7*m to 7*m+7 has total 7*m+28
  have hweek : Aegis.TotalMoneyRecurrence.SsumN (7 * m) (7 * m + 7) = 7 * (m : ℤ) + 28 :=
    Aegis.TotalMoneyRecurrence.SsumN_week m
  rw [hrval, hr'val, hn1, hn2]
  -- conclude numerically: difference = SsumN (7m) (7m+7) = 7m+28 = 7(k-1)+28 = 7k+21
  have key : Aegis.TotalMoneyRecurrence.SsumN 0 (7 * m + 7)
      - Aegis.TotalMoneyRecurrence.SsumN 0 (7 * m)
      = 7 * (m : ℤ) + 28 := by rw [htel, hweek]; ring
  rw [key, hmk]; ring

theorem spec_7_neg :
    ¬ (∀ (k : ℤ) (hk1 : 2 ≤ k) (hk2 : 7 * k ≤ 1000), ∃ r r' : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money (i64OfInt (7 * k)) = ok r ∧
      Aegis.TotalMoney.total_money (i64OfInt (7 * (k - 1))) = ok r' ∧
      r.val - r'.val = 7 * k + 21) := by
  sorry

/-- Let r = total_money(n+7) and r' = total_money(n). Then r - r' = 7*(n/7) + 28 + (n mod 7), where / is integer division and mod is remainder.
  Preconditions: 1 <= n and n+7 <= 1000. -/
theorem spec_8 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn7 : n.val + 7 ≤ 1000) :
    ∃ r r' : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money (i64OfInt (n.val + 7)) = ok r ∧
      Aegis.TotalMoney.total_money n = ok r' ∧
      r.val - r'.val = 7 * (n.val / 7) + 28 + n.val % 7 := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn7 : n.val + 7 ≤ 1000), ∃ r r' : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money (i64OfInt (n.val + 7)) = ok r ∧
      Aegis.TotalMoney.total_money n = ok r' ∧
      r.val - r'.val = 7 * (n.val / 7) + 28 + n.val % 7) := by
  sorry

/-- The function returns a result (it does not fail).
  Preconditions: 1 <= n <= 1000. -/
theorem spec_9 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r) := by
  sorry

end AegisSpec.TotalMoney
