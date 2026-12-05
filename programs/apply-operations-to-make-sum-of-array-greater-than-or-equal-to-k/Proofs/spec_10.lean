import Aegis.MinOperations.Code.Funs

/-
Proof of `spec_10` (apply-operations-to-make-sum-of-array-greater-than-or-equal-to-k).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MinOperations.DevHelpers

/-!
# Helper lemmas for `Aegis.MinOperations.min_operations`

The loop `min_operations_loop k best x` iterates `x` from its initial value up
to `k`, maintaining the minimum of `operations(x) = (x-1) + ⌊(k-1)/x⌋` seen so
far in `best`.  It terminates when `x > k`, returning `best`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.MinOperations

/-- One-step unfolding of the loop. -/
theorem min_operations_loop.step (k best x : Std.I64) :
    min_operations_loop k best x =
      (do let r ← min_operations_loop.body k best x
          match r with
          | cont (best1, x1) => min_operations_loop k best1 x1
          | done v => ok v) := by
  conv_lhs => rw [min_operations_loop.eq_def, Aeneas.Std.loop.eq_def]
  congr 1
  funext r
  cases r with
  | cont p => rfl
  | done v => rfl

/-! ## Value lemmas for `Std.I64` arithmetic -/

/-- The `BitVec` of `ofIntCore` is `BitVec.ofInt 64 z`. -/
theorem bv_ofIntCore (z : ℤ) (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ z ∧ z < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (IScalar.ofIntCore (ty := IScalarTy.I64) z h).bv = BitVec.ofInt 64 z := by
  show (IScalar.ofIntCore (ty := IScalarTy.I64) z h).bv = BitVec.ofInt 64 z
  unfold IScalar.ofIntCore BitVec.ofInt
  congr 1

/-- The integer value of `ofIntCore` recovers the input when it is in range. -/
theorem val_ofIntCore (z : ℤ) (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ z ∧ z < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (IScalar.ofIntCore (ty := IScalarTy.I64) z h).val = z := by
  show (IScalar.ofIntCore (ty := IScalarTy.I64) z h).bv.toInt = z
  have hw : IScalarTy.I64.numBits = 64 := rfl
  have hz : (IScalar.ofIntCore (ty := IScalarTy.I64) z h).bv = BitVec.ofInt 64 z := by
    unfold IScalar.ofIntCore BitVec.ofInt; congr 1
  rw [hz]
  exact BitVec.toInt_ofInt_eq_self (by norm_num) h.1 h.2

/-- `tryMk` on a value in range yields `ok (ofIntCore z h)`. -/
theorem tryMk_ok_of_range (z : ℤ)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ z ∧ z < 2 ^ (IScalarTy.I64.numBits - 1)) :
    IScalar.tryMk IScalarTy.I64 z = ok (IScalar.ofIntCore (ty := IScalarTy.I64) z h) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · simp only [IScalar.check_bounds, decide_eq_true_eq]; exact h

/-- Value of `add` bound through the monad. -/
theorem add_bind_val (x y : Std.I64)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val + y.val ∧ x.val + y.val < 2 ^ (IScalarTy.I64.numBits - 1)) :
    Aeneas.Std.bind (IScalar.add (ty := IScalarTy.I64) x y) (fun v => ok v.val) = ok (x.val + y.val) := by
  show Aeneas.Std.bind (IScalar.tryMk IScalarTy.I64 (x.val + y.val)) (fun v => ok v.val) = _
  rw [tryMk_ok_of_range _ h, bind_ok, val_ofIntCore]

/-- Value of `sub` bound through the monad. -/
theorem sub_bind_val (x y : Std.I64)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val - y.val ∧ x.val - y.val < 2 ^ (IScalarTy.I64.numBits - 1)) :
    Aeneas.Std.bind (IScalar.sub (ty := IScalarTy.I64) x y) (fun v => ok v.val) = ok (x.val - y.val) := by
  show Aeneas.Std.bind (IScalar.tryMk IScalarTy.I64 (x.val - y.val)) (fun v => ok v.val) = _
  rw [tryMk_ok_of_range _ h, bind_ok, val_ofIntCore]

/-- Value of `div` bound through the monad, in the non-overflow, nonzero-divisor case. -/
theorem div_bind_val (x y : Std.I64)
    (hy : ((y.val : ℤ) != 0) = true) (hov : ¬ (decide (x.val = IScalar.min IScalarTy.I64) && decide (y.val = -1)) = true) :
    Aeneas.Std.bind (IScalar.div (ty := IScalarTy.I64) x y) (fun v => ok v.val) =
      ok ((x.bv.sdiv y.bv).toInt) := by
  unfold IScalar.div
  rw [if_pos hy, if_pos hov, bind_ok]
  rfl

/-- `add` as a Result equality (value in range). -/
theorem add_eq (x y : Std.I64)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val + y.val ∧ x.val + y.val < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (x + y : Result (Std.I64)) = ok (IScalar.ofIntCore (ty := IScalarTy.I64) (x.val + y.val) h) := by
  show IScalar.add (ty := IScalarTy.I64) x y = _
  exact tryMk_ok_of_range _ h

/-- `sub` as a Result equality (value in range). -/
theorem sub_eq (x y : Std.I64)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val - y.val ∧ x.val - y.val < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (x - y : Result (Std.I64)) = ok (IScalar.ofIntCore (ty := IScalarTy.I64) (x.val - y.val) h) := by
  show IScalar.sub (ty := IScalarTy.I64) x y = _
  exact tryMk_ok_of_range _ h

/-- `div` as a Result equality (nonzero divisor, no overflow). -/
theorem div_eq (x y : Std.I64)
    (hy : ((y.val : ℤ) != 0) = true) (hov : ¬ (decide (x.val = IScalar.min IScalarTy.I64) && decide (y.val = -1)) = true)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (x.bv.sdiv y.bv).toInt ∧ (x.bv.sdiv y.bv).toInt < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (x / y : Result (Std.I64)) =
      ok (IScalar.ofIntCore (ty := IScalarTy.I64) ((x.bv.sdiv y.bv).toInt) h) := by
  show IScalar.div (ty := IScalarTy.I64) x y = _
  unfold IScalar.div
  rw [if_pos hy, if_pos hov]
  congr 1
  have hz : (IScalar.ofIntCore (ty := IScalarTy.I64) ((x.bv.sdiv y.bv).toInt) h).bv = BitVec.ofInt 64 ((x.bv.sdiv y.bv).toInt) := by
    unfold IScalar.ofIntCore BitVec.ofInt; congr 1
  have hw : (0 : ℕ) < 64 := by norm_num
  apply I64.bv_eq_imp_eq_iff.mpr
  rw [IScalar.bv_mk_apply]
  apply BitVec.eq_of_toInt_eq
  rw [hz]; exact (BitVec.toInt_ofInt_eq_self hw (BitVec.le_toInt _) (BitVec.toInt_lt)).symm

/-! ## The integer-side minimisation function -/

/-- The integer value of the minimum computed by the loop. -/
def loopMin (k best x : ℤ) : ℤ :=
  if x > k then best
  else loopMin k (min best ((x - 1) + ((k + x - 1).tdiv x - 1))) (x + 1)
termination_by (k - x + 1).toNat
decreasing_by
  rename_i h
  simp only [not_lt] at h
  omega

/-- The operations count at a single `x`. -/
def opsZ (k x : ℤ) : ℤ := (x - 1) + ((k + x - 1).tdiv x - 1)

/-- Ceiling division: for `t ≥ 1` and `k ≥ 1`, `t * ⌈k/t⌉ ≥ k`. -/
theorem ceil_div_ge (k t : ℤ) (ht : 1 ≤ t) (hk : 1 ≤ k) :
    k ≤ t * ((k + t - 1).tdiv t) := by
  have hsum := Int.mul_tdiv_add_tmod (k + t - 1) t
  have hr0 : 0 ≤ (k + t - 1).tmod t := Int.tmod_nonneg _ (by omega)
  have hr1 : (k + t - 1).tmod t < t := Int.tmod_lt_of_pos _ (by omega)
  nlinarith [hsum, hr0, hr1]

/-- Value of a signed BitVec division of two integers in range, as integers. -/
theorem sdiv_ofInt_val (a b : ℤ)
    (ha : 0 ≤ a ∧ a < 2 ^ 63) (hb : -2 ^ 63 ≤ b ∧ b < 2 ^ 63) :
    ((BitVec.ofInt 64 a).sdiv (BitVec.ofInt 64 b)).toInt = a.tdiv b := by
  have ha0 : (BitVec.ofInt 64 a) ≠ BitVec.intMin 64 := by
    intro hcontra
    have hval : (BitVec.ofInt 64 a).toInt = (BitVec.intMin 64).toInt := by rw [hcontra]
    rw [BitVec.toInt_ofInt_eq_self (by norm_num : (0:ℕ) < 64) (by omega : (-2:ℤ) ^ (64-1) ≤ a) ha.2, BitVec.toInt_intMin] at hval
    omega
  rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inl ha0),
    BitVec.toInt_ofInt_eq_self (by norm_num : (0:ℕ) < 64) (by omega : (-2:ℤ) ^ (64-1) ≤ a) ha.2,
    BitVec.toInt_ofInt_eq_self (by norm_num : (0:ℕ) < 64) hb.1 hb.2]

/-! ## The loop body value -/

/-- Helper: a small nonnegative integer is in the I64 range. -/
theorem in_range_small (z : ℤ) (hz : 0 ≤ z) (h2 : z ≤ 100000) :
    -2 ^ (IScalarTy.I64.numBits - 1) ≤ z ∧ z < 2 ^ (IScalarTy.I64.numBits - 1) := by
  have hw : IScalarTy.I64.numBits = 64 := rfl
  rw [hw]
  have h2 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
  omega

/-- The tail of the loop body, with the copies value `copies` abstracted,
    evaluated when `x ≤ k`. -/
theorem body_tail (k best x copies : Std.I64) (hk2 : k.val ≤ 100000)
    (hxk : x.val ≤ k.val) (hx1 : 1 ≤ x.val)
    (hcopies : copies.val = (k.val + x.val - 1).tdiv x.val) :
    ∃ b1 x1 : Std.I64,
      ((do
        let i2 ← x - 1#i64
        let i3 ← copies - 1#i64
        let operations ← i2 + i3
        let best1 ← if operations < best then ok operations else ok best
        let x1 ← x + 1#i64
        ok (cont (best1, x1))) : Result (ControlFlow (Std.I64 × Std.I64) Std.I64))
        = ok (cont (b1, x1)) ∧
      b1.val = min best.val ((x.val - 1) + ((k.val + x.val - 1).tdiv x.val - 1)) ∧
      x1.val = x.val + 1 := by
  have hx1I64 : (1#i64 : Std.I64).val = 1 := rfl
  have hbig : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
    have hw : IScalarTy.I64.numBits = 64 := rfl
    rw [hw]; norm_num
  have hx1range : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val - 1 ∧ x.val - 1 < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hbig]; omega
  have hdiv_nonneg : (0 : ℤ) ≤ (k.val + x.val - 1).tdiv x.val := by
    apply Int.tdiv_nonneg <;> omega
  have hdiv_le : (k.val + x.val - 1).tdiv x.val ≤ k.val + x.val := by
    have hle : (k.val + x.val - 1).tdiv x.val ≤ k.val + x.val - 1 :=
      Int.tdiv_le_self _ (by omega)
    omega
  have hcopiesrange : -2 ^ (IScalarTy.I64.numBits - 1) ≤ copies.val - (1#i64).val ∧
      copies.val - (1#i64).val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hcopies, hx1I64, hbig]
    omega
  have hopsC_range : -2 ^ (IScalarTy.I64.numBits - 1) ≤
      (IScalar.ofIntCore (ty := IScalarTy.I64) (x.val - (1#i64).val) hx1range).val
        + (IScalar.ofIntCore (ty := IScalarTy.I64) (copies.val - (1#i64).val) hcopiesrange).val ∧
      (IScalar.ofIntCore (ty := IScalarTy.I64) (x.val - (1#i64).val) hx1range).val
        + (IScalar.ofIntCore (ty := IScalarTy.I64) (copies.val - (1#i64).val) hcopiesrange).val
        < 2 ^ (IScalarTy.I64.numBits - 1) := by
    simp only [val_ofIntCore]; rw [hbig]; omega
  have hx1range' : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val + (1#i64).val ∧
      x.val + (1#i64).val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hx1I64, hbig]; omega
  have hopsC : (x.val - (1#i64).val) + (copies.val - (1#i64).val)
      = (x.val - 1) + ((k.val + x.val - 1).tdiv x.val - 1) := by
    rw [hcopies, hx1I64]
  rw [sub_eq x (1#i64) hx1range, bind_ok, sub_eq copies (1#i64) hcopiesrange, bind_ok,
    add_eq (IScalar.ofIntCore (ty := IScalarTy.I64) (x.val - (1#i64).val) hx1range)
      (IScalar.ofIntCore (ty := IScalarTy.I64) (copies.val - (1#i64).val) hcopiesrange) hopsC_range,
    add_eq x (1#i64) hx1range', bind_ok]
  set S : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64)
      ((IScalar.ofIntCore (ty := IScalarTy.I64) (x.val - (1#i64).val) hx1range).val
        + (IScalar.ofIntCore (ty := IScalarTy.I64) (copies.val - (1#i64).val) hcopiesrange).val)
      hopsC_range with hSdef
  have hSval : S.val = (x.val - 1) + ((k.val + x.val - 1).tdiv x.val - 1) := by
    rw [hSdef]; simp only [val_ofIntCore]; rw [hcopies]
  by_cases hcond : S < best
  · have hlt : S.val < best.val := hcond
    rw [if_pos hcond]
    refine ⟨S, IScalar.ofIntCore (ty := IScalarTy.I64) (x.val + (1#i64).val) hx1range',
      by rw [bind_ok, bind_ok], ?_, ?_⟩
    · rw [hSval]; omega
    · rw [val_ofIntCore, hx1I64]
  · have hge : best.val ≤ S.val := not_lt.mp hcond
    rw [if_neg hcond]
    refine ⟨best, IScalar.ofIntCore (ty := IScalarTy.I64) (x.val + (1#i64).val) hx1range',
      by rw [bind_ok, bind_ok], ?_, ?_⟩
    · rw [hSval] at hge; omega
    · rw [val_ofIntCore, hx1I64]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- Value of the loop body when `x ≤ k`, giving the integer value of the
    maintained minimum. -/
theorem body_val (k best x : Std.I64) (hk2 : k.val ≤ 100000) (hxk : x.val ≤ k.val)
    (hx1 : 1 ≤ x.val) :
    ∃ b1 x1 : Std.I64,
      min_operations_loop.body k best x = ok (ControlFlow.cont (b1, x1)) ∧
      b1.val = min best.val ((x.val - 1) + ((k.val + x.val - 1).tdiv x.val - 1)) ∧
      x1.val = x.val + 1 := by
  have hxne0 : (x.val : ℤ) ≠ 0 := by omega
  have hxne : ((x.val : ℤ) != 0) = true := decide_eq_true_eq.mpr hxne0
  have hxlt : ((x.val : ℤ) < 2 ^ 63) := by
    have h : (2:ℤ)^63 = 9223372036854775808 := by norm_num
    omega
  have hxkI64 : x ≤ k := (IScalar.le_equiv x k).mpr hxk
  have hx1I64 : (1#i64 : Std.I64).val = 1 := rfl
  -- range facts
  have hbig : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
    have hw : IScalarTy.I64.numBits = 64 := rfl
    rw [hw]; norm_num
  have rkx : -2 ^ (IScalarTy.I64.numBits - 1) ≤ k.val + x.val ∧ k.val + x.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hbig]; omega
  have ri1 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (k.val + x.val) - 1 ∧ (k.val + x.val) - 1 < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hbig]; omega
  have hxne' : ((x.val : ℤ) != 0) = true := hxne
  have hov : ¬ (decide ((k.val + x.val - 1 : ℤ) = IScalar.min IScalarTy.I64) && decide (x.val = -1)) = true := by
    have h2 : decide ((x.val : ℤ) = -1) = false := by
      rw [decide_eq_false_iff_not]; omega
    rw [h2]
    simp
  -- bounds for copies, etc are derived after
  -- bound for x - 1
  have hx1range : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val - 1 ∧ x.val - 1 < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hbig]; omega
  -- bound for copies value
  have hcopiesrange : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (k.val + x.val - 1).tdiv x.val ∧
      (k.val + x.val - 1).tdiv x.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hbig]
    have hnn : (0 : ℤ) ≤ k.val + x.val - 1 := by omega
    have hpos : (0 : ℤ) ≤ x.val := by omega
    have hle : (k.val + x.val - 1).tdiv x.val ≤ k.val + x.val - 1 :=
      Int.tdiv_le_self _ hnn
    have hge : (0 : ℤ) ≤ (k.val + x.val - 1).tdiv x.val :=
      Int.tdiv_nonneg hnn hpos
    omega
  -- bound for operations value
  have hopsrange : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (x.val - 1) + ((k.val + x.val - 1).tdiv x.val - 1) ∧
      (x.val - 1) + ((k.val + x.val - 1).tdiv x.val - 1) < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hbig]
    have hnn : (0 : ℤ) ≤ k.val + x.val - 1 := by omega
    have hpos : (0 : ℤ) ≤ x.val := by omega
    have hle : (k.val + x.val - 1).tdiv x.val ≤ k.val + x.val - 1 :=
      Int.tdiv_le_self _ hnn
    have hge : (0 : ℤ) ≤ (k.val + x.val - 1).tdiv x.val :=
      Int.tdiv_nonneg hnn hpos
    omega
  -- the value of copies as an integer
  have hcval : ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val - 1) ri1).bv.sdiv
      x.bv).toInt = (k.val + x.val - 1).tdiv x.val := by
    have hxb : BitVec.ofInt 64 x.val = x.bv := I64.BitVec_ofInt_val x
    have hof : (IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val - 1) ri1).bv
        = BitVec.ofInt 64 (k.val + x.val - 1) := by
      unfold IScalar.ofIntCore BitVec.ofInt; congr 1
    rw [hof, ← hxb]
    exact sdiv_ofInt_val _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  -- range for the copies value (as the sdiv expression div_eq expects)
  have hcopiesrange' : -2 ^ (IScalarTy.I64.numBits - 1) ≤
      ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val - 1) ri1).bv.sdiv x.bv).toInt ∧
      ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val - 1) ri1).bv.sdiv x.bv).toInt
        < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hcval]; exact hcopiesrange
  -- bound for x + 1
  have hx2range : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val + 1 ∧ x.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hbig]; omega
  -- the value of the `i - 1` intermediate
  have hi1val : (IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val - 1) ri1).val
      = k.val + x.val - 1 := val_ofIntCore _ ri1
  -- hov stated for the ofIntCore divisor argument
  have hov' : ¬ (decide ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val - 1) ri1).val
      = IScalar.min IScalarTy.I64) && decide (x.val = -1)) = true := by
    rw [hi1val]; exact hov
  -- range for (ofIntCore (k+x) rkx) - 1#i64
  have hsubrange : -2 ^ (IScalarTy.I64.numBits - 1) ≤
      (IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx).val - (1#i64).val ∧
      (IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx).val - (1#i64).val
        < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [val_ofIntCore, hx1I64, hbig]; omega
  unfold min_operations_loop.body
  rw [if_pos hxkI64]
  -- collapse the binds one layer at a time
  rw [add_eq k x rkx, bind_ok]
  rw [sub_eq (IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx) (1#i64) hsubrange, bind_ok]
  -- the divisor first argument, exactly as it appears
  have hdval : (IScalar.ofIntCore (ty := IScalarTy.I64)
      ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx).val - (1#i64).val) hsubrange).val
      = k.val + x.val - 1 := by
    rw [val_ofIntCore, val_ofIntCore, hx1I64]
  have hd_ne : (((IScalar.ofIntCore (ty := IScalarTy.I64)
      ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx).val - (1#i64).val) hsubrange).val : ℤ) != 0) = true := by
    rw [hdval]
    have : (k.val + x.val - 1 : ℤ) ≠ 0 := by omega
    exact decide_eq_true_eq.mpr this
  have hd_hov : ¬ (decide ((IScalar.ofIntCore (ty := IScalarTy.I64)
      ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx).val - (1#i64).val) hsubrange).val
      = IScalar.min IScalarTy.I64) && decide (x.val = -1)) = true := by
    rw [hdval]
    have h2 : decide ((x.val : ℤ) = -1) = false := by rw [decide_eq_false_iff_not]; omega
    rw [h2]; simp
  have hd_sdiv : ((IScalar.ofIntCore (ty := IScalarTy.I64)
      ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx).val - (1#i64).val) hsubrange).bv.sdiv
      x.bv).toInt = (k.val + x.val - 1).tdiv x.val := by
    have hxb : BitVec.ofInt 64 x.val = x.bv := I64.BitVec_ofInt_val x
    have hof : (IScalar.ofIntCore (ty := IScalarTy.I64)
        ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx).val - (1#i64).val) hsubrange).bv
        = BitVec.ofInt 64 (k.val + x.val - 1) := by
      rw [bv_ofIntCore]
      congr 1
      rw [val_ofIntCore, hx1I64]
    rw [hof, ← hxb]
    exact sdiv_ofInt_val _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hd_range : -2 ^ (IScalarTy.I64.numBits - 1) ≤
      ((IScalar.ofIntCore (ty := IScalarTy.I64)
        ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx).val - (1#i64).val) hsubrange).bv.sdiv
        x.bv).toInt ∧
      ((IScalar.ofIntCore (ty := IScalarTy.I64)
        ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx).val - (1#i64).val) hsubrange).bv.sdiv
        x.bv).toInt < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hd_sdiv]; exact hcopiesrange
  rw [div_eq (IScalar.ofIntCore (ty := IScalarTy.I64)
      ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx).val - (1#i64).val) hsubrange)
      x hxne hd_hov hd_range, bind_ok]
  -- remaining ops: i2 = x - 1, i3 = copies - 1, ops = i2+i3, best1 = if, x1 = x+1
  -- range facts
  have hi2range : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val - (1#i64).val ∧
      x.val - (1#i64).val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hx1I64, hbig]; omega
  have hi3range : -2 ^ (IScalarTy.I64.numBits - 1) ≤
      ((IScalar.ofIntCore (ty := IScalarTy.I64)
        ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx).val - (1#i64).val) hsubrange).bv.sdiv
        x.bv).toInt - (1#i64).val ∧
      ((IScalar.ofIntCore (ty := IScalarTy.I64)
        ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx).val - (1#i64).val) hsubrange).bv.sdiv
        x.bv).toInt - (1#i64).val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hd_sdiv, hx1I64, hbig]
    have hnn : (0 : ℤ) ≤ k.val + x.val - 1 := by omega
    have hpos : (0 : ℤ) ≤ x.val := by omega
    have hle : (k.val + x.val - 1).tdiv x.val ≤ k.val + x.val - 1 := Int.tdiv_le_self _ hnn
    have hge : (0 : ℤ) ≤ (k.val + x.val - 1).tdiv x.val := Int.tdiv_nonneg hnn hpos
    omega
  have hopsrange2 : -2 ^ (IScalarTy.I64.numBits - 1) ≤
      (x.val - (1#i64).val) + (((IScalar.ofIntCore (ty := IScalarTy.I64)
        ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx).val - (1#i64).val) hsubrange).bv.sdiv
        x.bv).toInt - (1#i64).val) ∧
      (x.val - (1#i64).val) + (((IScalar.ofIntCore (ty := IScalarTy.I64)
        ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx).val - (1#i64).val) hsubrange).bv.sdiv
        x.bv).toInt - (1#i64).val) < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hd_sdiv, hx1I64, hbig]
    have hnn : (0 : ℤ) ≤ k.val + x.val - 1 := by omega
    have hpos : (0 : ℤ) ≤ x.val := by omega
    have hle : (k.val + x.val - 1).tdiv x.val ≤ k.val + x.val - 1 := Int.tdiv_le_self _ hnn
    have hge : (0 : ℤ) ≤ (k.val + x.val - 1).tdiv x.val := Int.tdiv_nonneg hnn hpos
    omega
  have hx1range' : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val + (1#i64).val ∧
      x.val + (1#i64).val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hx1I64, hbig]; omega
  -- abstract the copies value and finish via `body_tail`
  exact body_tail k best x
    (IScalar.ofIntCore (ty := IScalarTy.I64)
      (((I64.bv (IScalar.ofIntCore (ty := IScalarTy.I64)
        ((IScalar.ofIntCore (ty := IScalarTy.I64) (k.val + x.val) rkx).val - (1#i64).val) hsubrange)).sdiv
        x.bv).toInt) hd_range) hk2 hxk hx1
    (by rw [val_ofIntCore, hd_sdiv])

/-! ## Characterisation of `loopMin` -/

/-- Unfolding of `loopMin` when `x ≤ k`. -/
theorem loopMin_step (k best x : ℤ) (hxk : ¬ x > k) :
    loopMin k best x = loopMin k (min best (opsZ k x)) (x + 1) := by
  conv_lhs => rw [loopMin.eq_def]
  rw [if_neg hxk]
  rfl

/-- When `x > k`, `loopMin` returns `best`. -/
theorem loopMin_done (k best x : ℤ) (hx : x > k) :
    loopMin k best x = best := by
  conv_lhs => rw [loopMin.eq_def]
  rw [if_pos hx]

/-- There is an argument `t` on the path achieving the value, when starting from
    `x` with `1 ≤ x`.  If `x > k` the result is `best`; otherwise the result is
    `min best (opsZ t)` for some `t` with `x ≤ t ≤ k`. -/
theorem loopMin_argmin (k : ℤ) :
    ∀ (n : ℕ) (best x : ℤ), (k - x + 1).toNat ≤ n → 1 ≤ x →
      (x > k ∧ loopMin k best x = best) ∨
      (∃ t : ℤ, x ≤ t ∧ t ≤ k ∧ loopMin k best x = min best (opsZ k t)) := by
  intro n
  induction n with
  | zero =>
    intro best x hmeas hx1
    left
    have hx : x > k := by
      have hz : (k - x + 1).toNat = 0 := Nat.le_zero.mp hmeas
      omega
    exact ⟨hx, loopMin_done k best x hx⟩
  | succ m ih =>
    intro best x hmeas hx1
    by_cases hxk : x > k
    · left; exact ⟨hxk, loopMin_done k best x hxk⟩
    · right
      rw [loopMin_step k best x hxk]
      by_cases hxk' : x + 1 > k
      · -- x = k, so the recursive call returns best' = min best (opsZ k x)
        refine ⟨x, le_refl x, by omega, ?_⟩
        have hrec : loopMin k (min best (opsZ k x)) (x + 1) = min best (opsZ k x) := by
          rw [loopMin_done k (min best (opsZ k x)) (x + 1) hxk']
        rw [hrec]
      · -- recurse
        have hsub : (k - (x + 1) + 1).toNat ≤ m := by
          have h1 : (k - x + 1).toNat = (k - (x + 1) + 1).toNat + 1 := by
            have hge : k - x + 1 ≥ 1 := by omega
            omega
          omega
        have h1x : 1 ≤ x + 1 := by omega
        rcases ih (min best (opsZ k x)) (x + 1) hsub h1x with ⟨hbad, hrec⟩ | ⟨t, ht1, ht2, hrec⟩
        · exact absurd hrec (by omega)
        · -- t ∈ [x+1, k]; combine with x to get t' ∈ [x,k] achieving min best (opsZ t')
          rw [hrec]
          -- goal: min (min best (opsZ k x)) (opsZ k t) = min best (opsZ t')
          rcases le_total (opsZ k x) (opsZ k t) with hle | hle
          · -- opsZ x smaller; take t' = x
            refine ⟨x, le_refl x, by omega, ?_⟩
            omega
          · -- opsZ t smaller; take t' = t
            refine ⟨t, by omega, ht2, ?_⟩
            omega

/-! ## The loop value equals `loopMin` -/

/-- The loop computes `loopMin` on the integer values, for `1 ≤ x.val`. -/
theorem loop_eq (k : Std.I64) (hk2 : k.val ≤ 100000) :
    ∀ (n : ℕ) (best x : Std.I64), (k.val - x.val + 1).toNat ≤ n → 1 ≤ x.val →
      ∃ r : Std.I64, min_operations_loop k best x = ok r ∧
        r.val = loopMin k best.val x.val := by
  intro n
  induction n with
  | zero =>
    intro best x hmeas hx1
    -- measure zero ⇒ x.val > k.val ⇒ loop terminates with best
    have hxk : k.val < x.val := by
      have hz : (k.val - x.val + 1).toNat = 0 := Nat.le_zero.mp hmeas
      omega
    -- unfolding: body returns ok (done best) when x > k
    have hxkI64 : ¬ x ≤ k := by
      intro h; exact absurd ((IScalar.le_equiv x k).mp h) (by omega)
    have hstep := min_operations_loop.step k best x
    have hbody : min_operations_loop.body k best x = ok (ControlFlow.done best) := by
      unfold min_operations_loop.body
      rw [if_neg hxkI64]
    refine ⟨best, ?_, ?_⟩
    · rw [hstep, hbody]; simp only [bind_ok]
    · rw [loopMin_done k best.val x.val (by omega)]
  | succ m ih =>
    intro best x hmeas hx1
    by_cases hxk : k.val < x.val
    · -- terminates immediately
      have hxkI64 : ¬ x ≤ k := by
        intro h; exact absurd ((IScalar.le_equiv x k).mp h) (by omega)
      have hstep := min_operations_loop.step k best x
      have hbody : min_operations_loop.body k best x = ok (ControlFlow.done best) := by
        unfold min_operations_loop.body
        rw [if_neg hxkI64]
      refine ⟨best, ?_, ?_⟩
      · rw [hstep, hbody]; simp only [bind_ok]
      · rw [loopMin_done k best.val x.val (by omega)]
    · -- one iteration
      push_neg at hxk
      have hxkI64 : x ≤ k := (IScalar.le_equiv x k).mpr hxk
      obtain ⟨b1, x1, hbody_eq, hb1, hx1val⟩ :=
        body_val k best x hk2 hxk hx1
      -- unfold the loop step and inline the body
      have hstep := min_operations_loop.step k best x
      rw [hstep, hbody_eq]
      simp only [bind_ok]
      -- recurse on x1 via the induction hypothesis
      have hmeasure : (k.val - x1.val + 1).toNat ≤ m := by
        have hge : k.val - x.val + 1 ≥ 1 := by omega
        have hxe : k.val - x.val + 1 = (k.val - x1.val + 1) + 1 := by
          rw [hx1val]; omega
        omega
      have hx1pos : 1 ≤ x1.val := by rw [hx1val]; omega
      obtain ⟨r', hr'_eq, hr'_val⟩ := ih b1 x1 hmeasure hx1pos
      refine ⟨r', hr'_eq, ?_⟩
      -- r'.val = loopMin k b1.val x1.val = loopMin k best.val x.val
      rw [hr'_val]
      -- loopMin k best.val x.val = loopMin k (min best.val opsZ) (x.val+1)
      have hstepL : loopMin k best.val x.val
          = loopMin k (min best.val (opsZ k.val x.val)) (x.val + 1) :=
        loopMin_step k best.val x.val (by omega)
      rw [hstepL, opsZ, ← hb1, ← hx1val]

/-- The value of `min_operations k` for `1 ≤ k.val` and `k.val ≤ 100000`. -/
theorem min_operations_eq_loopMin (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) :
    ∃ r : Std.I64, min_operations k = ok r ∧ r.val = loopMin k.val (k.val - 1) 1 := by
  unfold min_operations
  have hx1I64 : (1#i64 : Std.I64).val = 1 := rfl
  have hbig : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
    have hw : IScalarTy.I64.numBits = 64 := rfl
    rw [hw]; norm_num
  have hkrange : -2 ^ (IScalarTy.I64.numBits - 1) ≤ k.val - (1#i64).val ∧
      k.val - (1#i64).val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hx1I64, hbig]; omega
  rw [sub_eq k (1#i64) hkrange, bind_ok]
  -- now goal about min_operations_loop k (ofIntCore (k.val - 1)) 1#i64
  obtain ⟨r, heq, hrval⟩ := loop_eq k hk2 (k.val - (1#i64).val + 1).toNat
    (IScalar.ofIntCore (ty := IScalarTy.I64) (k.val - (1#i64).val) hkrange) (1#i64)
    (by rw [hx1I64]) (by rw [hx1I64])
  refine ⟨r, ?_, ?_⟩
  · rw [heq]
  · rw [hrval, val_ofIntCore, hx1I64]

end Aegis.MinOperations

end -- Aegis.MinOperations.DevHelpers

/-!
# Specifications of `Aegis.MinOperations.min_operations`

LeetCode problem `apply-operations-to-make-sum-of-array-greater-than-or-equal-to-k`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.MinOperations

  def operations_values (k : ℤ) : Set ℤ :=
    { r | ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ k ≤ a * b ∧ a + b - 2 = r }

  def IsLeastSqrtCeil (k s : ℤ) : Prop :=
    0 < s ∧ k ≤ s * s ∧ ∀ t : ℤ, 0 < t → k ≤ t * t → s ≤ t

  def IsGreatestSqrtFloor (k s : ℤ) : Prop :=
    0 ≤ s ∧ s * s ≤ k ∧ ∀ t : ℤ, 0 ≤ t → t * t ≤ k → t ≤ s

  /-- The function returns a result r (it does not fail), and r = min { a + b - 2 | a and b are positive integers and a * b >= k }.
    Preconditions: 1 <= k <= 100000 (k is the value of the parameter k). -/
  theorem spec_1 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) :
      ∃ r : Std.I64,
        Aegis.MinOperations.min_operations k = ok r ∧
          IsLeast (operations_values k.val) r.val := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000), ∃ r : Std.I64,
          Aegis.MinOperations.min_operations k = ok r ∧
            IsLeast (operations_values k.val) r.val) := by
    sorry

  /-- For every k with 1 <= k <= 100000, the function returns a result r; it does not fail (no overflow, out-of-bounds, panic, or other run-time failure).
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_2 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) :
      ∃ r : Std.I64, Aegis.MinOperations.min_operations k = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000), ∃ r : Std.I64, Aegis.MinOperations.min_operations k = ok r) := by
    sorry

  /-- Whenever the function returns a result r on input k, 0 <= r.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_3 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      0 ≤ r.val := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), 0 ≤ r.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, (r + 2) * (r + 2) >= 4 * k.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_4 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      (r.val + 2) * (r.val + 2) ≥ 4 * k.val := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), (r.val + 2) * (r.val + 2) ≥ 4 * k.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, if r > 0 then (r + 1) * (r + 1) < 4 * k.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_5 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) (hr0 : r.val > 0) :
      (r.val + 1) * (r.val + 1) < 4 * k.val := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r) (hr0 : r.val > 0), (r.val + 1) * (r.val + 1) < 4 * k.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, r = 0 if and only if k = 1.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_6 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      r.val = 0 ↔ k.val = 1 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), r.val = 0 ↔ k.val = 1) := by
    sorry

  /-- Whenever the function returns a result r on input k, r <= k - 1.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_7 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      r.val ≤ k.val - 1 := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), r.val ≤ k.val - 1) := by
    sorry

  /-- Let s be the least positive integer such that s * s >= k. Whenever the function returns a result r on input k, r <= 2 * s - 2.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_8 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
      (hs : IsLeastSqrtCeil k.val s) :
      r.val ≤ 2 * s - 2 := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
        (hs : IsLeastSqrtCeil k.val s), r.val ≤ 2 * s - 2) := by
    sorry

  /-- Let s be the greatest integer such that 0 <= s and s * s <= k. Whenever the function returns a result r on input k, r >= 2 * s - 2.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_9 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
      (hs : IsGreatestSqrtFloor k.val s) :
      r.val ≥ 2 * s - 2 := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
        (hs : IsGreatestSqrtFloor k.val s), r.val ≥ 2 * s - 2) := by
    sorry

  /-- Whenever the function returns a result r on input k, there exist positive integers a and b such that a * b >= k and a + b - 2 = r.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_10 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ k.val ≤ a * b ∧ a + b - 2 = r.val := by
    -- r.val = loopMin k.val (k.val - 1) 1
    obtain ⟨r', heq, hrval⟩ :=
      Aegis.MinOperations.min_operations_eq_loopMin k hk1 hk2
    have hr' : r = r' := by
      have h : (ok r : Result Std.I64) = ok r' := hr.symm.trans heq
      exact Result.ok.injEq.mp h
    rw [← hr'] at hrval
    -- apply the argmin characterisation
    have harg := Aegis.MinOperations.loopMin_argmin k.val (k.val - 1 + 1).toNat
      (k.val - 1) 1 (by omega) (le_refl 1)
    -- x = 1 is not > k
    have hnot : ¬ ((1 : ℤ) > k.val) := by omega
    rcases harg with ⟨hbad, _⟩ | ⟨t, ht1, ht2, htmin⟩
    · exact absurd hbad hnot
    · -- loopMin k.val (k.val - 1) 1 = min (k.val - 1) (opsZ k.val t)
      have hrv : r.val = min (k.val - 1) (Aegis.MinOperations.opsZ k.val t) := by
        rw [hrval, htmin]
      by_cases hcase : Aegis.MinOperations.opsZ k.val t ≤ k.val - 1
      · -- use a = t, b = ⌈k/t⌉
        refine ⟨t, (k.val + t - 1).tdiv t, ht1, ?_, ?_, ?_⟩
        · -- b ≥ 1
          by_contra hb
          push_neg at hb
          have hge := Aegis.MinOperations.ceil_div_ge k.val t ht1 hk1
          nlinarith [hge, hb, ht1]
        · -- k ≤ a * b
          exact Aegis.MinOperations.ceil_div_ge k.val t ht1 hk1
        · -- a + b - 2 = r.val
          rw [hrv, min_eq_right hcase]
          unfold Aegis.MinOperations.opsZ
          ring
      · -- use a = 1, b = k
        refine ⟨1, k.val, le_refl 1, by omega, by omega, ?_⟩
        rw [hrv, min_eq_left (by omega : k.val - 1 ≤ Aegis.MinOperations.opsZ k.val t)]
        ring

  theorem spec_10_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ k.val ≤ a * b ∧ a + b - 2 = r.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, for every pair of positive integers a and b with a * b >= k, we have r <= a + b - 2.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_11 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → k.val ≤ a * b → r.val ≤ a + b - 2 := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → k.val ≤ a * b → r.val ≤ a + b - 2) := by
    sorry

  /-- If min_operations(k1) returns r1 and min_operations(k2) returns r2, then r1 <= r2.
    Preconditions: 1 <= k1 <= k2 <= 100000. -/
  theorem spec_12 (k1 k2 : Std.I64) (hk1 : 1 ≤ k1.val) (hk12 : k1.val ≤ k2.val)
      (hk2 : k2.val ≤ 100000) (r1 r2 : Std.I64)
      (hr1 : Aegis.MinOperations.min_operations k1 = ok r1)
      (hr2 : Aegis.MinOperations.min_operations k2 = ok r2) :
      r1.val ≤ r2.val := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (k1 k2 : Std.I64) (hk1 : 1 ≤ k1.val) (hk12 : k1.val ≤ k2.val)
        (hk2 : k2.val ≤ 100000) (r1 r2 : Std.I64)
        (hr1 : Aegis.MinOperations.min_operations k1 = ok r1)
        (hr2 : Aegis.MinOperations.min_operations k2 = ok r2), r1.val ≤ r2.val) := by
    sorry

  /-- If min_operations(k) returns r and min_operations(k + 1) returns r', then r <= r' <= r + 1.
    Preconditions: 1 <= k < 100000. -/
  theorem spec_13 (k k' : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val < 100000)
      (hsucc : k'.val = k.val + 1) (r r' : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r)
      (hr' : Aegis.MinOperations.min_operations k' = ok r') :
      r.val ≤ r'.val ∧ r'.val ≤ r.val + 1 := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (k k' : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val < 100000)
        (hsucc : k'.val = k.val + 1) (r r' : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r)
        (hr' : Aegis.MinOperations.min_operations k' = ok r'), r.val ≤ r'.val ∧ r'.val ≤ r.val + 1) := by
    sorry

  end AegisSpec.MinOperations
