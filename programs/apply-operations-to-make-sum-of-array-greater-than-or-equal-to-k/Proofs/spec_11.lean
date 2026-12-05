import Aegis.MinOperations.Code.Funs

/-
Proof of `spec_11` (apply-operations-to-make-sum-of-array-greater-than-or-equal-to-k).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MinOperations.Bridge

/-!
# Reasoning helpers for `Aegis.MinOperations.min_operations`

This module develops the bridge between `Std.I64` arithmetic and integer
arithmetic, used to verify the specification.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace Aegis.MinOperations

namespace MinOpBridge

/-- The number of bits of the `I64` scalar type. -/
theorem numBits_I64 : IScalarTy.I64.numBits = 64 := rfl



/-- Bounds proof for a nonnegative integer below `2^63`. -/
theorem bounds_I64 (v : ℤ) (h0 : 0 ≤ v) (h2 : v < 2 ^ 63) :
    (-2 ^ (IScalarTy.I64.numBits - 1) ≤ v ∧ v < 2 ^ (IScalarTy.I64.numBits - 1)) := by
  refine ⟨?_, h2⟩
  have hpos : (0:ℤ) < 2 ^ (IScalarTy.I64.numBits - 1) := by positivity
  have : (0:ℤ) ≤ v := h0
  linarith

/-- Bounds proof suitable for small constants like `1`. -/
theorem bounds_small (v : ℤ) (h0 : -2 ^ 63 ≤ v) (h2 : v ≤ 2 ^ 63 - 1) :
    (IScalar.cMin IScalarTy.I64 ≤ v ∧ v ≤ IScalar.cMax IScalarTy.I64) := by
  show (-2 ^ 63 ≤ v ∧ v ≤ 2 ^ 63 - 1)
  exact ⟨h0, h2⟩

/-- The value of `ofIntCore` on a nonnegative integer below `2^63`. -/
theorem ofIntCore_val (v : ℤ) (h0 : 0 ≤ v) (h2 : v < 2 ^ 63) :
    (IScalar.ofIntCore v (bounds_I64 v h0 h2)).val = v := by
  show (IScalar.ofIntCore v _).bv.toInt = v
  unfold IScalar.ofIntCore BitVec.toInt
  show (if 2 * (v % 2 ^ IScalarTy.I64.numBits).toNat < 2 ^ IScalarTy.I64.numBits
        then ((↑(v % 2 ^ IScalarTy.I64.numBits).toNat : ℤ))
        else ((↑(v % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) - ↑(2 ^ IScalarTy.I64.numBits))) = v
  have heq : v % 2 ^ IScalarTy.I64.numBits = v := by
    apply Int.emod_eq_of_lt (by positivity)
    rw [numBits_I64]; nlinarith [h0, h2]
  have hmod : (v % 2 ^ IScalarTy.I64.numBits).toNat = v := by
    rw [heq, Int.toNat_of_nonneg h0]
  rw [hmod]
  have hvn : (v.toNat : ℤ) = v := Int.toNat_of_nonneg h0
  rw [if_pos (by
    rw [numBits_I64]
    have hlt64 : v < 2 ^ 64 := by
      have : (2:ℤ) ^ 63 ≤ 2 ^ 64 := by norm_num
      linarith [h2]
    have hemod : v % 2 ^ 64 = v := Int.emod_eq_of_lt (by positivity) (by linarith [hlt64])
    have he : (v % 2 ^ 64).toNat = v.toNat := by rw [hemod]
    rw [he]
    have h64 : (2:ℤ) * (v.toNat : ℤ) < 2 ^ 64 := by
      rw [hvn]; nlinarith [h0, h2]
    exact_mod_cast h64)]

/-- `tryMk` produces `ok` of the underlying element when the value is in range. -/
theorem tryMk_eq_ok (v : ℤ) (h0 : 0 ≤ v) (h2 : v < 2 ^ 63) :
    IScalar.tryMk IScalarTy.I64 v = Result.ok (IScalar.ofIntCore v (bounds_I64 v h0 h2)) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos (by
    simp only [IScalar.check_bounds, numBits_I64, decide_eq_true_eq]
    exact bounds_I64 v h0 h2)]
  rfl

/-- `IScalar.add` on nonnegative operands whose sum is below `2^63`. -/
theorem add_eq (x y : Std.I64) (hx : 0 ≤ x.val) (hy : 0 ≤ y.val)
    (hsum : x.val + y.val < 2 ^ 63) :
    IScalar.add x y =
      Result.ok (IScalar.ofIntCore (x.val + y.val) (bounds_I64 _ (by linarith) hsum)) := by
  unfold IScalar.add
  rw [tryMk_eq_ok _ (by linarith) hsum]

/-- `IScalar.mul` on nonnegative operands whose product is below `2^63`. -/
theorem mul_eq (x y : Std.I64) (hx : 0 ≤ x.val) (hy : 0 ≤ y.val)
    (hprod : x.val * y.val < 2 ^ 63) :
    IScalar.mul x y =
      Result.ok (IScalar.ofIntCore (x.val * y.val) (bounds_I64 _ (by positivity) hprod)) := by
  unfold IScalar.mul
  rw [tryMk_eq_ok _ (by positivity) hprod]

/-- `IScalar.div` on nonnegative operands with positive divisor below `2^63`. -/
theorem div_eq (x y : Std.I64) (hx : 0 ≤ x.val) (hy : 0 < y.val)
    (hlt : x.val / y.val < 2 ^ 63) :
    IScalar.div x y =
      Result.ok (IScalar.ofIntCore (x.val / y.val) (bounds_I64 _ (by positivity) hlt)) := by
  unfold IScalar.div
  have hy0 : ((y.val : ℤ) != 0) = true := by
    have : (y.val : ℤ) ≠ 0 := by omega
    simpa using this
  have hov : ¬((y.val : ℤ) = -1) := by omega
  rw [if_pos hy0, if_pos (by
    simp only [decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro _ hy1; exact hov hy1)]
  congr 1
  apply IScalar.val_eq_imp
  have hkey : (x.bv.sdiv y.bv#iscalar : Std.I64).val = x.val / y.val := by
    show (x.bv.sdiv y.bv#iscalar : Std.I64).bv.toInt = x.val / y.val
    have hxbv : (0:ℤ) ≤ x.bv.toInt := hx
    rw [show (x.bv.sdiv y.bv#iscalar : Std.I64).bv.toInt = (x.bv.sdiv y.bv).toInt from rfl,
        BitVec.toInt_sdiv, Int.tdiv_eq_ediv_of_nonneg hxbv]
    have hybv : (0:ℤ) ≤ y.bv.toInt := by exact hy.le
    have hpos : (0:ℤ) ≤ x.bv.toInt / y.bv.toInt := Int.ediv_nonneg hxbv hybv
    have hlt' : x.bv.toInt / y.bv.toInt < 2 ^ 63 := hlt
    have hcast : ((2^64 : Nat) : ℤ) = 2^64 := by norm_num
    have e1 : ((2:ℤ)^64) / 2 = 2^63 := by norm_num
    have e2 : (((2:ℤ)^64) + 1) / 2 = 2^63 := by norm_num
    rw [Int.bmod_eq_of_le (by rw [hcast, e1]; linarith [hpos]) (by
      rw [hcast, e2]; linarith [hlt'])]
    rfl
  rw [hkey, ofIntCore_val _ (by positivity) hlt]

/-- `IScalar.sub` on operands whose difference is nonnegative and below `2^63`. -/
theorem sub_eq (x y : Std.I64) (h0 : 0 ≤ x.val - y.val)
    (h2 : x.val - y.val < 2 ^ 63) :
    IScalar.sub x y =
      Result.ok (IScalar.ofIntCore (x.val - y.val) (bounds_I64 _ h0 h2)) := by
  unfold IScalar.sub
  rw [tryMk_eq_ok _ h0 h2]

/-- `1#i64` has value `1`. -/
theorem one_val : (Aeneas.Std.I64.ofInt (1 : Int) (bounds_small 1 (by norm_num) (by norm_num))).val = 1 := rfl

/-- The body of one loop iteration, evaluated at a step `x ≤ k`. -/
theorem body_eq (k best x : Std.I64) (hx1 : 1 ≤ x.val) (hk1 : 1 ≤ k.val) (hxk : x.val ≤ k.val)
    (hkle : k.val ≤ 100000) (hb0 : 0 ≤ best.val) (hbest2 : best.val < 2 ^ 63) :
    ∃ c d : Std.I64, min_operations_loop.body k best x = ok (cont (c, d)) ∧
      d.val = x.val + 1 ∧
      c.val = (if (x.val - 1) + ((k.val + x.val - 1) / x.val - 1) < best.val
              then (x.val - 1) + ((k.val + x.val - 1) / x.val - 1) else best.val) := by
  have hpos_x : (0:ℤ) < x.val := hx1
  have hpos_k : (0:ℤ) < k.val := hk1
  have hcopies0 : (0:ℤ) ≤ (k.val + x.val - 1) / x.val := Int.ediv_nonneg (by linarith) (by omega)
  have hcopies_lt : (k.val + x.val - 1) / x.val < 2 ^ 63 := by
    apply Int.ediv_lt_of_lt_mul (by positivity)
    nlinarith [hpos_x, hk1, hkle]
  have hcopies_ge1 : (1:ℤ) ≤ (k.val + x.val - 1) / x.val := by
    apply Int.le_ediv_of_mul_le (by omega)
    nlinarith [hpos_x, hk1]
  have hcopies_le : (k.val + x.val - 1) / x.val ≤ k.val + x.val := by
    have h := Int.ediv_le_self (a := k.val + x.val - 1) x.val (by omega)
    omega
  have hxk' : x ≤ k := by exact_mod_cast hxk
  unfold min_operations_loop.body
  rw [if_pos hxk']
  set cv : ℤ := (k.val + x.val - 1) / x.val with hcv
  set ov : ℤ := (x.val - 1) + (cv - 1) with hov
  have s1 : (@HAdd.hAdd.{0,0,0} Std.I64 Std.I64 (Result Std.I64)
      (@Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalarTy.I64) k x)
      = ok (IScalar.ofIntCore (k.val + x.val) (bounds_I64 _ (by positivity) (by nlinarith))) :=
    add_eq k x (by omega) (by omega) (by nlinarith)
  rw [s1]
  simp only [Std.pure_bind]
  have hone : (1#i64 : Std.I64) = Aeneas.Std.I64.ofInt (1 : Int) (bounds_small 1 (by norm_num) (by norm_num)) := rfl
  set a0 : Std.I64 := IScalar.ofIntCore (k.val + x.val) (bounds_I64 _ (by positivity) (by nlinarith)) with ha0
  have ha0val : a0.val = k.val + x.val := ofIntCore_val _ (by positivity) (by nlinarith)
  set b0 : Std.I64 := Aeneas.Std.I64.ofInt (1 : Int) (bounds_small 1 (by norm_num) (by norm_num)) with hb0def
  have hb0val : b0.val = 1 := one_val
  have s2 : (@HSub.hSub.{0,0,0} Std.I64 Std.I64 (Result Std.I64)
      (@Aeneas.Std.instHSubIScalarResult Aeneas.Std.IScalarTy.I64) a0 b0)
      = ok (IScalar.ofIntCore (k.val + x.val - 1) (bounds_I64 _ (by omega) (by nlinarith))) := by
    have hsub := sub_eq a0 b0 (by rw [ha0val, hb0val]; omega) (by rw [ha0val, hb0val]; nlinarith)
    have hv1 : (0:ℤ) ≤ k.val + x.val - 1 := by omega
    have hv2 : k.val + x.val - 1 < 2 ^ 63 := by nlinarith
    have hv3 : (0:ℤ) ≤ a0.val - b0.val := by rw [ha0val, hb0val]; omega
    have hv4 : a0.val - b0.val < 2 ^ 63 := by rw [ha0val, hb0val]; nlinarith
    have heq : IScalar.ofIntCore (k.val + x.val - 1) (bounds_I64 _ hv1 hv2)
        = IScalar.ofIntCore (a0.val - b0.val) (bounds_I64 _ hv3 hv4) := by
      apply IScalar.val_eq_imp
      rw [ofIntCore_val _ hv1 hv2, ofIntCore_val _ hv3 hv4, ha0val, hb0val]
    have : (@HSub.hSub.{0,0,0} Std.I64 Std.I64 (Result Std.I64)
        (@Aeneas.Std.instHSubIScalarResult Aeneas.Std.IScalarTy.I64) a0 b0)
        = ok (IScalar.ofIntCore (a0.val - b0.val) (bounds_I64 _ hv3 hv4)) := hsub
    rw [this, heq]
  rw [s2]
  simp only [Std.pure_bind]
  set i1 : Std.I64 := IScalar.ofIntCore (k.val + x.val - 1) (bounds_I64 _ (by omega) (by nlinarith)) with hi1
  have hi1val : i1.val = k.val + x.val - 1 := ofIntCore_val _ (by omega) (by nlinarith)
  have hdivnn : (0:ℤ) ≤ (k.val + x.val - 1) / x.val := Int.ediv_nonneg (by omega) (by omega)
  have s3 : (@HDiv.hDiv.{0,0,0} Std.I64 Std.I64 (Result Std.I64)
      (@Aeneas.Std.instHDivIScalarResult Aeneas.Std.IScalarTy.I64) i1 x)
      = ok (IScalar.ofIntCore ((k.val + x.val - 1) / x.val) (bounds_I64 _ hdivnn hcopies_lt)) := by
    have hdiv := div_eq i1 x (by rw [hi1val]; omega) hpos_x (by rw [hi1val]; exact hcopies_lt)
    have he : (@HDiv.hDiv.{0,0,0} Std.I64 Std.I64 (Result Std.I64)
        (@Aeneas.Std.instHDivIScalarResult Aeneas.Std.IScalarTy.I64) i1 x)
        = ok (IScalar.ofIntCore (i1.val / x.val) (bounds_I64 _ (by rw [hi1val]; exact hdivnn) (by rw [hi1val]; exact hcopies_lt))) := hdiv
    rw [he]
    congr 1
    apply IScalar.val_eq_imp
    rw [ofIntCore_val _ (by rw [hi1val]; exact hdivnn) (by rw [hi1val]; exact hcopies_lt), ofIntCore_val _ hdivnn hcopies_lt, hi1val]
  rw [s3]
  simp only [Std.pure_bind]
  set c1 : Std.I64 := IScalar.ofIntCore ((k.val + x.val - 1) / x.val) (bounds_I64 _ hdivnn hcopies_lt) with hc1
  have hc1val : c1.val = (k.val + x.val - 1) / x.val := ofIntCore_val _ hdivnn hcopies_lt
  have s4 : (@HSub.hSub.{0,0,0} Std.I64 Std.I64 (Result Std.I64)
      (@Aeneas.Std.instHSubIScalarResult Aeneas.Std.IScalarTy.I64) x b0)
      = ok (IScalar.ofIntCore (x.val - 1) (bounds_I64 _ (by omega) (by nlinarith))) := by
    have hsub := sub_eq x b0 (by rw [hb0val]; omega) (by rw [hb0val]; nlinarith)
    have hv5 : (0:ℤ) ≤ x.val - 1 := by omega
    have hv6 : x.val - 1 < 2 ^ 63 := by nlinarith
    have heq : IScalar.ofIntCore (x.val - 1) (bounds_I64 _ hv5 hv6)
        = IScalar.ofIntCore (x.val - b0.val) (bounds_I64 _ (by rw [hb0val]; omega) (by rw [hb0val]; nlinarith)) := by
      apply IScalar.val_eq_imp
      rw [ofIntCore_val _ hv5 hv6, ofIntCore_val _ (by rw [hb0val]; omega) (by rw [hb0val]; nlinarith), hb0val]
    have : (@HSub.hSub.{0,0,0} Std.I64 Std.I64 (Result Std.I64)
        (@Aeneas.Std.instHSubIScalarResult Aeneas.Std.IScalarTy.I64) x b0)
        = ok (IScalar.ofIntCore (x.val - b0.val) (bounds_I64 _ (by rw [hb0val]; omega) (by rw [hb0val]; nlinarith))) := hsub
    rw [this, heq]
  have s5 : (@HSub.hSub.{0,0,0} Std.I64 Std.I64 (Result Std.I64)
      (@Aeneas.Std.instHSubIScalarResult Aeneas.Std.IScalarTy.I64) c1 b0)
      = ok (IScalar.ofIntCore ((k.val + x.val - 1) / x.val - 1) (bounds_I64 _ (by omega) (by nlinarith))) := by
    have hsub := sub_eq c1 b0 (by rw [hc1val, hb0val]; omega) (by rw [hc1val, hb0val]; nlinarith)
    have hv7 : (0:ℤ) ≤ (k.val + x.val - 1) / x.val - 1 := by omega
    have hv8 : (k.val + x.val - 1) / x.val - 1 < 2 ^ 63 := by nlinarith
    have hcb0 : (0:ℤ) ≤ c1.val - b0.val := by rw [hc1val, hb0val]; omega
    have hcb0' : c1.val - b0.val < 2 ^ 63 := by rw [hc1val, hb0val]; nlinarith
    have heq : IScalar.ofIntCore ((k.val + x.val - 1) / x.val - 1) (bounds_I64 _ hv7 hv8)
        = IScalar.ofIntCore (c1.val - b0.val) (bounds_I64 _ hcb0 hcb0') := by
      apply IScalar.val_eq_imp
      rw [ofIntCore_val _ hv7 hv8, ofIntCore_val _ hcb0 hcb0', hc1val, hb0val]
    have : (@HSub.hSub.{0,0,0} Std.I64 Std.I64 (Result Std.I64)
        (@Aeneas.Std.instHSubIScalarResult Aeneas.Std.IScalarTy.I64) c1 b0)
        = ok (IScalar.ofIntCore (c1.val - b0.val) (bounds_I64 _ hcb0 hcb0')) := hsub
    rw [this, heq]
  rw [s4, s5]
  simp only [Std.pure_bind]
  set p0 : Std.I64 := IScalar.ofIntCore (x.val - 1) (bounds_I64 _ (by omega) (by nlinarith)) with hp0
  have hp0val : p0.val = x.val - 1 := ofIntCore_val _ (by omega) (by nlinarith)
  set q0 : Std.I64 := IScalar.ofIntCore ((k.val + x.val - 1) / x.val - 1) (bounds_I64 _ (by omega) (by nlinarith)) with hq0
  have hq0val : q0.val = (k.val + x.val - 1) / x.val - 1 := ofIntCore_val _ (by omega) (by nlinarith)
  have hsum_nn : (0:ℤ) ≤ (x.val - 1) + ((k.val + x.val - 1) / x.val - 1) := by omega
  have hsum_lt : (x.val - 1) + ((k.val + x.val - 1) / x.val - 1) < 2 ^ 63 := by omega
  have s6 : (@HAdd.hAdd.{0,0,0} Std.I64 Std.I64 (Result Std.I64)
      (@Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalarTy.I64) p0 q0)
      = ok (IScalar.ofIntCore ((x.val - 1) + ((k.val + x.val - 1) / x.val - 1)) (bounds_I64 _ hsum_nn hsum_lt)) := by
    have hadd := add_eq p0 q0 (by rw [hp0val]; omega) (by rw [hq0val]; omega) (by rw [hp0val, hq0val]; nlinarith)
    have heq : IScalar.ofIntCore ((x.val - 1) + ((k.val + x.val - 1) / x.val - 1)) (bounds_I64 _ hsum_nn hsum_lt)
        = IScalar.ofIntCore (p0.val + q0.val) (bounds_I64 _ (by rw [hp0val, hq0val]; omega) (by rw [hp0val, hq0val]; nlinarith)) := by
      apply IScalar.val_eq_imp
      rw [ofIntCore_val _ hsum_nn hsum_lt, ofIntCore_val _ (by rw [hp0val, hq0val]; omega) (by rw [hp0val, hq0val]; nlinarith), hp0val, hq0val]
    have : (@HAdd.hAdd.{0,0,0} Std.I64 Std.I64 (Result Std.I64)
        (@Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalarTy.I64) p0 q0)
        = ok (IScalar.ofIntCore (p0.val + q0.val) (bounds_I64 _ (by rw [hp0val, hq0val]; omega) (by rw [hp0val, hq0val]; nlinarith))) := hadd
    rw [this, heq]
  rw [s6]
  simp only [Std.pure_bind]
  set r0 : Std.I64 := IScalar.ofIntCore ((x.val - 1) + ((k.val + x.val - 1) / x.val - 1)) (bounds_I64 _ hsum_nn hsum_lt) with hr0
  have hr0val : r0.val = (x.val - 1) + ((k.val + x.val - 1) / x.val - 1) := ofIntCore_val _ hsum_nn hsum_lt
  by_cases hcmp : r0.val < best.val
  · have s7 : (if r0 < best then ok r0 else ok best) = ok r0 := by
      rw [if_pos (by exact_mod_cast hcmp)]
    rw [s7]
    simp only [Std.pure_bind]
    have hx1nn : (0:ℤ) ≤ x.val + b0.val := by omega
    have hx1lt : x.val + b0.val < 2 ^ 63 := by rw [hb0val]; nlinarith
    have s8 : (@HAdd.hAdd.{0,0,0} Std.I64 Std.I64 (Result Std.I64)
        (@Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalarTy.I64) x b0)
        = ok (IScalar.ofIntCore (x.val + b0.val) (bounds_I64 _ hx1nn hx1lt)) := by
      have hadd := add_eq x b0 (by omega) (by rw [hb0val]; omega) hx1lt
      exact hadd
    rw [s8]
    simp only [Std.pure_bind]
    refine ⟨r0, IScalar.ofIntCore (x.val + b0.val) (bounds_I64 _ hx1nn hx1lt), rfl, ?_, ?_⟩
    · show (IScalar.ofIntCore (x.val + b0.val) _).val = x.val + 1
      rw [ofIntCore_val _ hx1nn hx1lt, hb0val]
    · show r0.val = _
      have hcmp' : (x.val - 1) + ((k.val + x.val - 1) / x.val - 1) < best.val := by
        rw [← hr0val]; exact hcmp
      rw [hr0val, if_pos hcmp']
  · have s7 : (if r0 < best then ok r0 else ok best) = ok best := by
      rw [if_neg (by exact_mod_cast hcmp)]
    rw [s7]
    simp only [Std.pure_bind]
    have hx1nn : (0:ℤ) ≤ x.val + b0.val := by omega
    have hx1lt : x.val + b0.val < 2 ^ 63 := by rw [hb0val]; nlinarith
    have s8 : (@HAdd.hAdd.{0,0,0} Std.I64 Std.I64 (Result Std.I64)
        (@Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalarTy.I64) x b0)
        = ok (IScalar.ofIntCore (x.val + b0.val) (bounds_I64 _ hx1nn hx1lt)) := by
      have hadd := add_eq x b0 (by omega) (by rw [hb0val]; omega) hx1lt
      exact hadd
    rw [s8]
    simp only [Std.pure_bind]
    refine ⟨best, IScalar.ofIntCore (x.val + b0.val) (bounds_I64 _ hx1nn hx1lt), rfl, ?_, ?_⟩
    · show (IScalar.ofIntCore (x.val + b0.val) _).val = x.val + 1
      rw [ofIntCore_val _ hx1nn hx1lt, hb0val]
    · show best.val = _
      have hcmp' : ¬ ((x.val - 1) + ((k.val + x.val - 1) / x.val - 1) < best.val) := by
        rw [← hr0val]; exact hcmp
      rw [if_neg hcmp']

/-- Arithmetic cost of a single candidate value `w` (number of operations). -/
def opsCost (k w : ℤ) : ℤ := (w - 1) + ((k + w - 1) / w - 1)

/-- Minimum property of the loop: starting from step `x` with current best `best`,
the returned value is at most `best`, and is at most the cost of every candidate
value `a` in `[x, k]`. -/
theorem loop_min_prop (k : Std.I64) (hk1 : 1 ≤ k.val) (hkle : k.val ≤ 100000) :
    ∀ n : ℕ, ∀ best x : Std.I64, (k.val - x.val + 1).toNat = n →
      1 ≤ x.val → 0 ≤ best.val → best.val < 2 ^ 63 →
      (min_operations_loop k best x = ok v →
        v.val ≤ best.val ∧
        ∀ a : Std.I64, x ≤ a → 1 ≤ a.val → a.val ≤ k.val →
          v.val ≤ opsCost k.val a.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro best x hn hx1 hb0 hb2 heq
    -- unfold one loop step inside heq
    have heq2 : (loop (fun (best1, x1) => min_operations_loop.body k best1 x1) (best, x)) = ok v := heq
    rw [Aeneas.Std.loop.eq_def] at heq2
    dsimp only at heq2
    by_cases hxk : x.val ≤ k.val
    · -- step: body returns cont (best1, x1)
      obtain ⟨c, d, hbody, hd, hc⟩ :=
        body_eq k best x hx1 hk1 hxk hkle hb0 hb2
      rw [hbody] at heq2
      simp only [Std.pure_bind] at heq2
      -- best1 = c, x1 = d
      -- value of c
      have hcval : c.val = (if (x.val - 1) + ((k.val + x.val - 1) / x.val - 1) < best.val
              then (x.val - 1) + ((k.val + x.val - 1) / x.val - 1) else best.val) := hc
      have hdval : d.val = x.val + 1 := hd
      -- division bounds for cost at x
      have hpos_x : (0:ℤ) < x.val := hx1
      have hpos_k : (0:ℤ) < k.val := hk1
      have hcopies_ge1 : (1:ℤ) ≤ (k.val + x.val - 1) / x.val := by
        apply Int.le_ediv_of_mul_le (by omega)
        nlinarith [hpos_x, hk1]
      have hcopies_le : (k.val + x.val - 1) / x.val ≤ k.val + x.val := by
        have h := Int.ediv_le_self (a := k.val + x.val - 1) x.val (by omega)
        omega
      -- recurse on (c, d)
      have hmeasure : (k.val - d.val + 1).toNat < n := by
        rw [← hn, hdval]
        omega
      have hcost_nn : (0:ℤ) ≤ (x.val - 1) + ((k.val + x.val - 1) / x.val - 1) := by omega
      have hcost_lt : (x.val - 1) + ((k.val + x.val - 1) / x.val - 1) < 2 ^ 63 := by omega
      have hc0 : (0:ℤ) ≤ c.val := by
        rw [hcval]
        split_ifs with hcond
        · exact hcost_nn
        · exact hb0
      have hc2 : c.val < 2 ^ 63 := by
        rw [hcval]
        split_ifs with hcond
        · exact hcost_lt
        · exact hb2
      obtain ⟨hrec1, hrec2⟩ := ih (k.val - d.val + 1).toNat hmeasure c d rfl (by omega) hc0 hc2 heq2
      -- the body's cost at x equals opsCost k x.val
      have hcost : opsCost k.val x.val =
          (x.val - 1) + ((k.val + x.val - 1) / x.val - 1) := rfl
      constructor
      · -- v.val ≤ c.val ≤ best.val
        calc v.val ≤ c.val := hrec1
          _ ≤ best.val := by rw [hcval]; split_ifs <;> omega
      · intro a hxa ha1 hak
        have hxaval : x.val ≤ a.val := hxa
        rcases eq_or_lt_of_le hxaval with hax | hax
        · -- a = x : use hrec1 and c.val ≤ opsCost(x)
          have haeq : a.val = x.val := hax.symm
          have hcostx : c.val ≤ opsCost k.val a.val := by
            rw [haeq, hcost, hcval]; split_ifs <;> omega
          calc v.val ≤ c.val := hrec1
            _ ≤ opsCost k.val a.val := hcostx
        · -- x < a : so d ≤ a, use hrec2
          have hda : d.val ≤ a.val := by rw [hdval]; omega
          have := hrec2 a (by exact hda) ha1 hak
          exact this
    · -- base: x > k, body returns done best
      have hxk' : ¬ (x ≤ k) := by
        intro h; exact hxk (by exact_mod_cast h)
      have hbody : min_operations_loop.body k best x = ok (done best) := by
        unfold min_operations_loop.body
        rw [if_neg hxk']
      rw [hbody] at heq2
      simp only [Std.pure_bind] at heq2
      have hvbest : v = best := by
        have h := @Result.ok.injEq Std.I64 best v
        exact (h.mp heq2).symm
      constructor
      · rw [hvbest]
      · intro a hxa ha1 hak
        -- x ≤ a ≤ k but x > k : impossible
        have hxa' : x.val ≤ a.val := hxa
        omega

/-- The first step `k - 1#i64` yields a value with `.val = k.val - 1`. -/
theorem first_step_val (k : Std.I64) (hk1 : 1 ≤ k.val) (hkle : k.val ≤ 100000) :
    (k - 1#i64) = Result.ok (IScalar.ofIntCore (k.val - 1) (bounds_I64 _ (by omega) (by
      have hb : (100000:ℤ) < 2 ^ 63 := by norm_num
      omega))) := by
  have hsub := sub_eq k (Aeneas.Std.I64.ofInt (1 : Int) (bounds_small 1 (by norm_num) (by norm_num)))
    (by rw [one_val]; omega) (by rw [one_val]; nlinarith)
  have he : (k - 1#i64)
      = Result.ok (IScalar.ofIntCore (k.val - (Aeneas.Std.I64.ofInt (1 : Int) (bounds_small 1 (by norm_num) (by norm_num))).val)
          (bounds_I64 _ (by rw [one_val]; omega) (by rw [one_val]; nlinarith))) := hsub
  rw [he]
  have hv : (Aeneas.Std.I64.ofInt (1 : Int) (bounds_small 1 (by norm_num) (by norm_num))).val = 1 := one_val
  congr 1

/-- Bridge: if `min_operations k = ok r`, then `r.val ≤ k.val - 1`, and for every
candidate `a` with `1 ≤ a.val ≤ k.val`, `r.val ≤ opsCost k.val a.val`. -/
theorem min_operations_prop (k : Std.I64) (hk1 : 1 ≤ k.val) (hkle : k.val ≤ 100000)
    (r : Std.I64) (hr : min_operations k = Result.ok r) :
    r.val ≤ k.val - 1 ∧
      ∀ a : Std.I64, 1 ≤ a.val → a.val ≤ k.val → r.val ≤ opsCost k.val a.val := by
  have hbig : (100000:ℤ) < 2 ^ 63 := by norm_num
  -- unfold the first step
  have hstep : min_operations k
      = (do let best ← k - 1#i64; min_operations_loop k best 1#i64) := rfl
  rw [hstep] at hr
  rw [show (k - 1#i64) = Result.ok (IScalar.ofIntCore (k.val - 1) (bounds_I64 _ (by omega) (by omega))) from
      first_step_val k hk1 hkle] at hr
  simp only [Std.pure_bind] at hr
  set best : Std.I64 := IScalar.ofIntCore (k.val - 1) (bounds_I64 _ (by omega) (by omega)) with hbestdef
  have hbestval : best.val = k.val - 1 := ofIntCore_val _ (by omega) (by omega)
  have hb0 : 0 ≤ best.val := by rw [hbestval]; omega
  have hb2 : best.val < 2 ^ 63 := by rw [hbestval]; omega
  -- apply loop_min_prop with x = 1, measure = k.val
  have hloop : min_operations_loop k best (1#i64) = Result.ok r := hr
  have hmp := loop_min_prop k hk1 hkle (best := best) (x := (1#i64))
    (n := (k.val - (1#i64 : Std.I64).val + 1).toNat) rfl
    (by rw [one_val]) hb0 hb2 hloop
  obtain ⟨hle, hquant⟩ := hmp
  constructor
  · -- r.val ≤ best.val = k.val - 1
    have : r.val ≤ best.val := hle
    rw [hbestval] at this; exact this
  · intro a ha1 hak
    have h1a : (1#i64 : Std.I64) ≤ a := (IScalar.le_equiv 1#i64 a).mpr ha1
    exact hquant a h1a ha1 hak

end MinOpBridge

end Aegis.MinOperations

end -- Aegis.MinOperations.Bridge

/-!
# Specifications of `Aegis.MinOperations.min_operations`

LeetCode problem `apply-operations-to-make-sum-of-array-greater-than-or-equal-to-k`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result Aegis.MinOperations.MinOpBridge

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
    sorry

  theorem spec_10_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ k.val ≤ a * b ∧ a + b - 2 = r.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, for every pair of positive integers a and b with a * b >= k, we have r <= a + b - 2.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_11 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → k.val ≤ a * b → r.val ≤ a + b - 2 := by
    intro a b ha hb hab
    have hbig : (100000:ℤ) < 2 ^ 63 := by norm_num
    obtain ⟨hrbound, hquant⟩ :=
      Aegis.MinOperations.MinOpBridge.min_operations_prop k hk1 hk2 r hr
    -- Case split on whether a (as a natural) is ≤ k.val
    by_cases hak : a.toNat ≤ k.val
    · -- build I64 from a
      have ha_nn : (0:ℤ) ≤ a := by omega
      have ha_lt : (a.toNat : ℤ) < 2 ^ 63 := by
        have : a.toNat ≤ 100000 := by omega
        push_cast
        omega
      set aI : Std.I64 := IScalar.ofIntCore a.toNat (bounds_I64 a.toNat (by positivity) ha_lt) with haI
      have haIval : aI.val = a.toNat :=
        Aegis.MinOperations.MinOpBridge.ofIntCore_val a.toNat (by positivity) ha_lt
      have haI1 : 1 ≤ aI.val := by rw [haIval]; omega
      have haIk : aI.val ≤ k.val := by rw [haIval]; exact hak
      have h1aI : (1#i64 : Std.I64) ≤ aI := (IScalar.le_equiv 1#i64 aI).mpr haI1
      have hcost := hquant aI haI1 haIk
      -- hcost : r.val ≤ opsCost k.val aI.val
      have hcost_eq : Aegis.MinOperations.MinOpBridge.opsCost k.val aI.val
          = (aI.val - 1) + ((k.val + aI.val - 1) / aI.val - 1) := rfl
      have ha_eq : (aI.val : ℤ) = a := by rw [haIval]; exact Int.toNat_of_nonneg ha_nn
      have hka : (k.val : ℤ) ≤ a * b := by exact_mod_cast hab
      -- division bound (ℤ division)
      have hdivZ : ((k.val + aI.val - 1) / aI.val : ℤ) ≤ b := by
        rw [Int.ediv_le_iff_le_mul (k := aI.val) (by rw [ha_eq]; omega)]
        rw [ha_eq]; nlinarith [hka]
      -- combine
      have hfinal : (r.val : ℤ) ≤ a + b - 2 := by
        have h1 : (r.val : ℤ) ≤ (aI.val - 1) + ((k.val + aI.val - 1) / aI.val - 1) := by
          have := hcost
          rw [hcost_eq] at this
          exact_mod_cast this
        rw [ha_eq] at h1
        nlinarith [h1, hdivZ]
      exact_mod_cast hfinal
    · -- a.toNat > k.val : use r ≤ k.val - 1, and a + b - 2 ≥ k.val
      have ha_ge : k.val < a.toNat := by omega
      have ha1 : (1:ℤ) ≤ a := ha
      have hb1 : (1:ℤ) ≤ b := hb
      have hat : (k.val : ℤ) < a := by
        have : (k.val : ℤ) < (a.toNat : ℤ) := by exact_mod_cast ha_ge
        rwa [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ a)] at this
      have hbig2 : (k.val : ℤ) - 1 < a + b - 2 := by omega
      have : (r.val : ℤ) ≤ k.val - 1 := by exact_mod_cast hrbound
      have hfinal : (r.val : ℤ) ≤ a + b - 2 := by linarith
      exact_mod_cast hfinal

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
