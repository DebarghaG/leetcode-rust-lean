import Aegis.IsArmstrong.Code.Funs

/-
Proof of `spec_1` (armstrong-number).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsArmstrong.Code.ArmstrongHelper

/-!
Helper lemmas for reasoning about the `Aegis.IsArmstrong.is_armstrong` computation.
-/

open Aegis.IsArmstrong Aeneas.Std Aeneas.Std.ControlFlow

namespace Dev.IsArmstrong

/-- The natural-number value of a 64-bit scalar. -/
def val (x : Aeneas.Std.I64) : ℕ := x.bv.toNat

@[simp] lemma val_zero : val (0#i64) = 0 := by decide
@[simp] lemma val_one : val (1#i64) = 1 := by decide
@[simp] lemma val_ten : val (10#i64) = 10 := by decide

/-- Value of `ofIntCore` in terms of `Int.toNat`, for small nonnegative `z`. -/
lemma val_ofIntCore (z : ℤ) (hz : 0 ≤ z) (hub : z < 2 ^ 63)
    (h : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ z ∧ z < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
    val (Aeneas.Std.IScalar.ofIntCore z h) = z.toNat := by
  have hnumbits : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  show ((z % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat) = z.toNat
  rw [hnumbits]
  have hlt : z < (2:ℤ) ^ 64 := by
    have : (2:ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
    omega
  have : z % (2:ℤ) ^ 64 = z := Int.emod_eq_of_lt hz hlt
  rw [this]

/-- If a scalar operation produces `tryMk` of a nonnegative small integer, the result is
`ok w` with `val w = z.toNat`. -/
lemma tryMk_eq_ok {z : ℤ} (hz : 0 ≤ z) (hub : z < 2 ^ 63) :
    ∃ w : Aeneas.Std.I64, Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 z = Aeneas.Std.Result.ok w ∧ val w = z.toNat := by
  have hbnd : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ z ∧ z < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) := by
    have hnumbits : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
    rw [hnumbits]; constructor <;> · push_cast; omega
  have hbound : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 z = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    simp only [decide_eq_true_eq]
    have hnumbits : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
    rw [hnumbits]; push_cast; omega
  refine ⟨Aeneas.Std.IScalar.ofIntCore z hbnd, ?_, ?_⟩
  · unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.Result.ofOption
    dsimp only [Aeneas.Std.IScalar.tryMkOpt]
    rw [dif_pos hbound]
  · show val (Aeneas.Std.IScalar.ofIntCore z hbnd) = z.toNat
    rw [val_ofIntCore z hz hub hbnd]

/-- Integer value of a nonnegative I64 equals its toNat. -/
lemma toNat_eq {x : Aeneas.Std.I64} (hx : 0 ≤ (x : ℤ)) (hub : val x < 2 ^ 63) :
    (x : ℤ) = (val x : ℤ) := by
  show x.bv.toInt = _
  apply BitVec.toInt_eq_toNat_of_lt
  show 2 * x.bv.toNat < 2 ^ 64
  have : x.bv.toNat = val x := rfl
  omega

/-- Signed division by 10 on a nonnegative I64, in terms of Nat division. -/
lemma div_ten_eq {x : Aeneas.Std.I64} (hx : 0 ≤ (x : ℤ)) (hub : val x < 2 ^ 63) :
    ∃ z : Aeneas.Std.I64, x / 10#i64 = Aeneas.Std.Result.ok z ∧ val z = val x / 10 ∧
      0 ≤ (z : ℤ) := by
  have hmin : Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64 = (-2 ^ 63 : ℤ) := by
    rw [Aeneas.Std.IScalar.min_I64_eq]; norm_num
  have hxmin : ((10#i64 : Aeneas.Std.I64) : ℤ) ≠ -1 := by decide
  have hdiv_eq : Aeneas.Std.IScalar.div x (10#i64)
      = Aeneas.Std.Result.ok
          (Aeneas.Std.IScalar.mk (x.bv.sdiv (10#i64 : Aeneas.Std.I64).bv) : Aeneas.Std.I64) := by
    show Aeneas.Std.IScalar.div x (10#i64) = _
    unfold Aeneas.Std.IScalar.div
    have h1 : (((10#i64 : Aeneas.Std.I64) : ℤ) != 0) = true := by decide
    have h2 : ¬ (decide (((x : Aeneas.Std.I64) : ℤ) = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64) &&
        decide (((10#i64 : Aeneas.Std.I64) : ℤ) = -1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      push_neg
      intro hc
      rw [hmin] at hc; omega
    rw [if_pos h1, if_pos h2]
  have hnn : (0:ℤ) ≤ ((Aeneas.Std.IScalar.mk (x.bv.sdiv (10#i64 : Aeneas.Std.I64).bv)
      : Aeneas.Std.I64) : ℤ) := by
    show (0:ℤ) ≤ (x.bv.sdiv (10#i64 : Aeneas.Std.I64).bv).toInt
    have hsd : (x.bv.sdiv (10#i64 : Aeneas.Std.I64).bv).toInt
        = x.bv.toInt.tdiv (10#i64 : Aeneas.Std.I64).bv.toInt :=
      BitVec.toInt_sdiv_of_ne_or_ne x.bv (10#i64 : Aeneas.Std.I64).bv (Or.inr (by decide))
    have h10 : ((10#i64 : Aeneas.Std.I64).bv).toInt = 10 := by decide
    have heq : (x.bv.sdiv (10#i64 : Aeneas.Std.I64).bv).toInt = (val x : ℤ).tdiv 10 := by
      rw [hsd, h10]; congr 1; exact toNat_eq hx hub
    rw [heq]; exact Int.tdiv_nonneg (by positivity) (by norm_num)
  have hval_eq : val (Aeneas.Std.IScalar.mk (x.bv.sdiv (10#i64 : Aeneas.Std.I64).bv)) = val x / 10 := by
    show (x.bv.sdiv (10#i64 : Aeneas.Std.I64).bv).toNat = val x / 10
    have hsd : (x.bv.sdiv (10#i64 : Aeneas.Std.I64).bv).toInt
        = x.bv.toInt.tdiv (10#i64 : Aeneas.Std.I64).bv.toInt :=
      BitVec.toInt_sdiv_of_ne_or_ne x.bv (10#i64 : Aeneas.Std.I64).bv (Or.inr (by decide))
    have h10 : ((10#i64 : Aeneas.Std.I64).bv).toInt = 10 := by decide
    have heq : (x.bv.sdiv (10#i64 : Aeneas.Std.I64).bv).toInt = (val x : ℤ).tdiv 10 := by
      rw [hsd, h10]; congr 1; exact toNat_eq hx hub
    have hnni : (0:ℤ) ≤ (x.bv.sdiv (10#i64 : Aeneas.Std.I64).bv).toInt := by
      rw [heq]; exact Int.tdiv_nonneg (by positivity) (by norm_num)
    have hmsb : (x.bv.sdiv (10#i64 : Aeneas.Std.I64).bv).msb = false := by
      rw [BitVec.msb_eq_toInt]; simp only [decide_eq_false_iff_not]; omega
    have htn : ((x.bv.sdiv (10#i64 : Aeneas.Std.I64).bv).toInt).toNat
        = (x.bv.sdiv (10#i64 : Aeneas.Std.I64).bv).toNat :=
      BitVec.toNat_toInt_of_msb _ hmsb
    rw [heq] at htn
    have hdiv : ((val x : ℤ).tdiv 10).toNat = val x / 10 := by norm_cast
    rw [hdiv] at htn
    exact htn.symm
  exact ⟨Aeneas.Std.IScalar.mk (x.bv.sdiv (10#i64 : Aeneas.Std.I64).bv), hdiv_eq, hval_eq, hnn⟩

-- add reduces to ok with value sum, when no overflow
lemma add_eq {x y : Aeneas.Std.I64} (h : val x + val y < 2^63) :
    ∃ z : Aeneas.Std.I64, x + y = Aeneas.Std.Result.ok z ∧ val z = val x + val y := by
  have hvx : val x = x.bv.toNat := rfl
  have hvy : val y = y.bv.toNat := rfl
  have hx : ((x : ℤ)) = (val x : ℤ) := by
    show x.bv.toInt = _
    apply BitVec.toInt_eq_toNat_of_lt; rw [← hvx]; omega
  have hy : ((y : ℤ)) = (val y : ℤ) := by
    show y.bv.toInt = _
    apply BitVec.toInt_eq_toNat_of_lt; rw [← hvy]; omega
  have hznn : (0:ℤ) ≤ (x : ℤ) + (y : ℤ) := by
    have : (0:ℤ) ≤ (val x : ℤ) := by positivity
    have : (0:ℤ) ≤ (val y : ℤ) := by positivity
    omega
  have hzlt : (x : ℤ) + (y : ℤ) < 2 ^ 63 := by
    rw [hx, hy]; push_cast; omega
  have hbnd : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ (x : ℤ) + (y : ℤ) ∧
      (x : ℤ) + (y : ℤ) < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) := by
    have hnumbits : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
    rw [hnumbits]; constructor <;> · rw [hx, hy]; push_cast; omega
  have hbound : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 ((x : ℤ) + (y : ℤ)) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    simp only [decide_eq_true_eq]
    have hnumbits : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
    rw [hnumbits]; constructor <;> · rw [hx, hy]; push_cast; omega
  refine ⟨Aeneas.Std.IScalar.ofIntCore ((x : ℤ) + (y : ℤ)) hbnd, ?_, ?_⟩
  · show x.add y = _
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.Result.ofOption
    dsimp only [Aeneas.Std.IScalar.tryMkOpt]
    rw [dif_pos hbound]
  · show val (Aeneas.Std.IScalar.ofIntCore ((x : ℤ) + (y : ℤ)) hbnd) = val x + val y
    rw [val_ofIntCore _ hznn hzlt hbnd, hx, hy]
    omega

/-- Comparison on I64 is comparison of toInt. -/
@[simp] lemma gt_iff (x y : Aeneas.Std.I64) : (x > y) ↔ (x.bv.toInt > y.bv.toInt) := Iff.rfl

/-- A nonnegative I64 has `val < 2^63`. -/
lemma val_lt_of_nonneg {x : Aeneas.Std.I64} (hx : 0 ≤ (x : ℤ)) : val x < 2 ^ 63 := by
  show x.bv.toNat < 2 ^ 63
  have hmsb : x.bv.msb = false := by
    rw [BitVec.msb_eq_toInt]; simp only [decide_eq_false_iff_not]
    show ¬ (x.bv.toInt < 0)
    have : (x : ℤ) = x.bv.toInt := rfl; omega
  have h2 : 2 * x.bv.toNat < 2 ^ 64 := BitVec.msb_eq_false_iff_two_mul_lt.mp hmsb
  omega

/-- Conversely, a small `val` forces the top bit to be false, so `x` is nonnegative. -/
lemma nonneg_of_val_lt {x : Aeneas.Std.I64} (hub : val x < 2 ^ 63) :
    0 ≤ (x : ℤ) := by
  have hmsb : x.bv.msb = false := by
    rw [BitVec.msb_eq_toInt]; simp only [decide_eq_false_iff_not]
    show ¬ (x.bv.toInt < 0)
    intro hc
    -- x negative: msb is true, so the iff gives ¬(2*toNat < 2^64)
    have hmsbtrue : x.bv.msb = true := by
      rw [BitVec.msb_eq_toInt, decide_eq_true_eq]; exact hc
    have hnot : ¬ (2 * x.bv.toNat < 2 ^ 64) := by
      intro hlt
      exact absurd ((BitVec.msb_eq_false_iff_two_mul_lt).mpr hlt) (by rw [hmsbtrue]; decide)
    have : val x = x.bv.toNat := rfl
    omega
  have htoNat : (x : ℤ) = (val x : ℤ) := by
    show x.bv.toInt = _
    apply BitVec.toInt_eq_toNat_of_lt
    show 2 * x.bv.toNat < 2 ^ 64
    have : val x = x.bv.toNat := rfl
    omega
  rw [htoNat]; positivity

/-- `x < y` on I64 iff `val x < val y`, for nonnegative `x`, `y`. -/
lemma val_lt_iff {x y : Aeneas.Std.I64} (hx : 0 ≤ (x : ℤ)) (hy : 0 ≤ (y : ℤ)) :
    (x < y) ↔ (val x < val y) := by
  have hxl : val x < 2 ^ 63 := val_lt_of_nonneg hx
  have hyl : val y < 2 ^ 63 := val_lt_of_nonneg hy
  have hxt : (x : ℤ) = (val x : ℤ) := by
    show x.bv.toInt = _
    apply BitVec.toInt_eq_toNat_of_lt
    show 2 * x.bv.toNat < 2 ^ 64
    have : x.bv.toNat = val x := rfl
    omega
  have hyt : (y : ℤ) = (val y : ℤ) := by
    show y.bv.toInt = _
    apply BitVec.toInt_eq_toNat_of_lt
    show 2 * y.bv.toNat < 2 ^ 64
    have : y.bv.toNat = val y := rfl
    omega
  constructor
  · intro h
    have : (x : ℤ) < (y : ℤ) := h
    rw [hxt, hyt] at this
    exact_mod_cast this
  · intro h
    have : (x : ℤ) < (y : ℤ) := by rw [hxt, hyt]; exact_mod_cast h
    exact this

/-- `x ≤ y` on I64 iff `val x ≤ val y`, for nonnegative `x`, `y`. -/
lemma val_le_iff {x y : Aeneas.Std.I64} (hx : 0 ≤ (x : ℤ)) (hy : 0 ≤ (y : ℤ)) :
    (x ≤ y) ↔ (val x ≤ val y) := by
  rw [show (x ≤ y) ↔ ¬ (y < x) from not_lt.symm,
      val_lt_iff hy hx, not_lt]

/-- `0#i64` as integer is 0. -/
@[simp] lemma zero_int_eq (x : Aeneas.Std.I64) : ((0#i64 : Aeneas.Std.I64) : ℤ) = 0 := by decide

/-- mod by 10 on a nonnegative I64, in terms of Nat mod. -/
lemma mod_ten_eq {x : Aeneas.Std.I64} (hx : 0 ≤ (x : ℤ)) (hub : val x < 2 ^ 63) :
    ∃ z : Aeneas.Std.I64, x % 10#i64 = Aeneas.Std.Result.ok z ∧ val z = val x % 10 := by
  refine ⟨Aeneas.Std.IScalar.mk (x.bv.srem (10#i64 : Aeneas.Std.I64).bv), ?_, ?_⟩
  · show Aeneas.Std.Result.ok _ = _
    have h10ne : (((10#i64 : Aeneas.Std.I64) : ℤ) != 0) = true := by decide
    show Aeneas.Std.IScalar.rem x (10#i64) = _
    unfold Aeneas.Std.IScalar.rem
    rw [if_pos h10ne]
  · show (x.bv.srem (10#i64 : Aeneas.Std.I64).bv).toNat = val x % 10
    have hsd : (x.bv.srem (10#i64 : Aeneas.Std.I64).bv).toInt = x.bv.toInt.tmod (10#i64 : Aeneas.Std.I64).bv.toInt :=
      BitVec.toInt_srem _ _
    have h10 : ((10#i64 : Aeneas.Std.I64).bv).toInt = 10 := by decide
    have heq : (x.bv.srem (10#i64 : Aeneas.Std.I64).bv).toInt = (val x : ℤ).tmod 10 := by
      rw [hsd, h10]; congr 1; exact toNat_eq hx hub
    -- srem result nonneg
    have hnn : (0:ℤ) ≤ (x.bv.srem (10#i64 : Aeneas.Std.I64).bv).toInt := by
      rw [heq]; exact Int.tmod_nonneg 10 (by positivity)
    have hmsb : (x.bv.srem (10#i64 : Aeneas.Std.I64).bv).msb = false := by
      rw [BitVec.msb_eq_toInt]; simp only [decide_eq_false_iff_not]; omega
    have htn : ((x.bv.srem (10#i64 : Aeneas.Std.I64).bv).toInt).toNat
        = (x.bv.srem (10#i64 : Aeneas.Std.I64).bv).toNat :=
      BitVec.toNat_toInt_of_msb _ hmsb
    rw [heq] at htn
    -- htn : ((val x).tmod 10).toNat = (srem).toNat
    have hmod : ((val x : ℤ).tmod 10).toNat = val x % 10 := by norm_cast
    rw [hmod] at htn
    exact htn.symm

/-- The result of mod by 10 (as `ok z`) is nonnegative. -/
lemma mod_ten_nonneg {x : Aeneas.Std.I64} (hx : 0 ≤ (x : ℤ)) (hub : val x < 2 ^ 63)
    {z : Aeneas.Std.I64} (hz_eq : x % 10#i64 = Aeneas.Std.Result.ok z) :
    0 ≤ (z : ℤ) := by
  obtain ⟨w, hw_eq, hw_v⟩ := mod_ten_eq hx hub
  have hzw : z = w := by
    have h : Aeneas.Std.Result.ok z = Aeneas.Std.Result.ok w := hz_eq.symm.trans hw_eq
    exact Result.ok.injEq.mp h
  subst hzw
  have hzv : (z : ℤ) = (val z : ℤ) := by
    show z.bv.toInt = _
    apply BitVec.toInt_eq_toNat_of_lt
    show 2 * z.bv.toNat < 2 ^ 64
    have : z.bv.toNat = val z := rfl
    have : val z < 2 ^ 63 := by rw [hw_v]; omega
    omega
  rw [hzv]; positivity

/-- Multiplication by a nonnegative I64, in terms of Nat multiplication. -/
lemma mul_eq {x y : Aeneas.Std.I64} (hx : 0 ≤ (x : ℤ)) (hy : 0 ≤ (y : ℤ))
    (hub : val x * val y < 2^63) :
    ∃ z : Aeneas.Std.I64, x * y = Aeneas.Std.Result.ok z ∧ val z = val x * val y := by
  have hxv : ((x : ℤ)) = (val x : ℤ) := by
    show x.bv.toInt = _
    apply BitVec.toInt_eq_toNat_of_lt
    show 2 * x.bv.toNat < 2 ^ 64
    have hmsb : x.bv.msb = false := by
      rw [BitVec.msb_eq_toInt]; simp only [decide_eq_false_iff_not]
      show ¬ (x.bv.toInt < 0)
      have : (x : ℤ) = x.bv.toInt := rfl
      omega
    exact BitVec.msb_eq_false_iff_two_mul_lt.mp hmsb
  have hyv : ((y : ℤ)) = (val y : ℤ) := by
    show y.bv.toInt = _
    apply BitVec.toInt_eq_toNat_of_lt
    show 2 * y.bv.toNat < 2 ^ 64
    have hmsb : y.bv.msb = false := by
      rw [BitVec.msb_eq_toInt]; simp only [decide_eq_false_iff_not]
      show ¬ (y.bv.toInt < 0)
      have : (y : ℤ) = y.bv.toInt := rfl
      omega
    exact BitVec.msb_eq_false_iff_two_mul_lt.mp hmsb
  have hprod : (0:ℤ) ≤ (x : ℤ) * (y : ℤ) := by rw [hxv, hyv]; positivity
  have hplt : (x : ℤ) * (y : ℤ) < 2 ^ 63 := by rw [hxv, hyv]; push_cast; omega
  obtain ⟨w, hw, hwv⟩ := tryMk_eq_ok hprod hplt
  refine ⟨w, ?_, ?_⟩
  · show Aeneas.Std.IScalar.mul x y = _
    show Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 ((x:ℤ) * (y:ℤ)) = _
    exact hw
  · show val w = val x * val y
    rw [hwv]; rw [hxv, hyv] at hprod ⊢; push_cast; omega

/-- General unfolding of the Aeneas `loop` combinator (one iteration). -/
theorem loop_unfold {α β : Type} (f : α → Result (ControlFlow α β)) (p : α) :
    Aeneas.Std.loop f p =
      Aeneas.Std.bind (f p) (fun r => match r with
        | ControlFlow.cont x => loop f x
        | ControlFlow.done d => Aeneas.Std.Result.ok d) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-- The decimal digit count of a natural number. -/
def digitCount (m : ℕ) : ℕ := if m = 0 then 0 else Nat.log 10 m + 1

lemma digitCount_zero : digitCount 0 = 0 := by simp [digitCount]

lemma digitCount_succ {m : ℕ} (hm : 1 ≤ m) :
    digitCount m = digitCount (m / 10) + 1 := by
  have hLHS : digitCount m = Nat.log 10 m + 1 := by
    unfold digitCount; rw [if_neg (by omega)]
  rcases Nat.eq_zero_or_pos (m / 10) with h | h
  · -- m ∈ [1,9], log 10 m = 0
    have hlog0 : Nat.log 10 m = 0 := by
      rw [Nat.log_eq_zero_iff]; left; omega
    rw [hLHS, h, digitCount_zero, hlog0]
  · have hge : 1 ≤ Nat.log 10 m := by
      rw [Nat.one_le_iff_ne_zero]
      intro hc
      rw [Nat.log_eq_zero_iff] at hc
      rcases hc with h' | h'
      · omega
      · omega
    have hlog : Nat.log 10 m = Nat.log 10 (m / 10) + 1 := by
      have hdiv := Nat.log_div_base 10 m; omega
    have hRHS : digitCount (m / 10) = Nat.log 10 (m / 10) + 1 := by
      unfold digitCount; rw [if_neg (by omega)]
    rw [hLHS, hRHS, hlog]

/-- loop0 with accumulator `acc` on nonnegative `t` returns `ok z` with
    `val z = val acc + digitCount (val t)`. -/
lemma loop0_spec :
    ∀ (acc t : Aeneas.Std.I64), val acc + digitCount (val t) < 2 ^ 63 →
      0 ≤ (t : ℤ) → val t < 2 ^ 63 →
      ∃ z : Aeneas.Std.I64, is_armstrong_loop0 acc t = Aeneas.Std.Result.ok z ∧
        val z = val acc + digitCount (val t) := by
  -- strong induction on the value of `t`
  intro acc t hub ht hbound
  induction hn : val t using Nat.strong_induction_on generalizing acc t with
  | _ n ih =>
    by_cases hz : val t = 0
    · -- val t = 0, so t = 0#i64
      have ht0 : t = (0#i64 : Aeneas.Std.I64) := by
        have hvn : t.bv.toNat = (0#i64 : Aeneas.Std.I64).bv.toNat := by
          rw [← val, ← val, hz, val_zero]
        have hbv : t.bv = (0#i64 : Aeneas.Std.I64).bv := BitVec.toNat_inj.mp hvn
        exact congrArg Aeneas.Std.IScalar.mk hbv
      refine ⟨acc, ?_, ?_⟩
      · subst ht0
        unfold is_armstrong_loop0
        rw [loop_unfold]
        show Aeneas.Std.bind (is_armstrong_loop0.body acc 0#i64) _ = _
        unfold is_armstrong_loop0.body
        have hgt : ¬ ((0#i64 : Aeneas.Std.I64) > 0#i64) := by decide
        rw [if_neg hgt]
        exact Aeneas.Std.pure_bind _ _
      · show val acc = val acc + digitCount n
        rw [← hn, hz, digitCount_zero]; simp
    · -- val t ≥ 1
      have hpos : 1 ≤ val t := Nat.one_le_iff_ne_zero.mpr hz
      have hgt0 : (t > (0#i64 : Aeneas.Std.I64)) := by
        rw [gt_iff]
        show t.bv.toInt > (0#i64 : Aeneas.Std.I64).bv.toInt
        have : ((0#i64 : Aeneas.Std.I64)).bv.toInt = 0 := by decide
        rw [this]
        have htv : t.bv.toInt = (val t : ℤ) := by
          have hmsb : t.bv.msb = false := by
            rw [BitVec.msb_eq_toInt]; simp only [decide_eq_false_iff_not]
            show ¬ (t.bv.toInt < 0)
            have : (t : ℤ) = t.bv.toInt := rfl; omega
          have hnt := BitVec.toNat_toInt_of_msb t.bv hmsb
          have hv : val t = t.bv.toNat := rfl
          omega
        rw [htv]; positivity
      -- the I64 value of t / 10
      obtain ⟨zd, hzd_eq, hzd_v, hzd_nn⟩ := div_ten_eq ht hbound
      have hdc1 : 1 ≤ digitCount (val t) := by
        rw [digitCount_succ hpos]; omega
      -- the I64 value of acc + 1
      obtain ⟨za, hza_eq, hza_v⟩ := add_eq (x := acc) (y := (1#i64))
        (by simp only [val_one]; have := hub; omega)
      -- val of zd is smaller than val t
      have hval_lt : val zd < val t := by
        rw [hzd_v]
        exact Nat.div_lt_self hpos (by norm_num)
      -- zd is nonnegative
      have htdiv_nonneg : (0:ℤ) ≤ ((zd : Aeneas.Std.I64)) := hzd_nn
      -- reduce one iteration
      have hiter : is_armstrong_loop0 acc t
          = is_armstrong_loop0 za zd := by
        unfold is_armstrong_loop0
        rw [loop_unfold]
        show Aeneas.Std.bind (is_armstrong_loop0.body acc t) _ = _
        unfold is_armstrong_loop0.body
        rw [if_pos hgt0, hza_eq, hzd_eq]
        simp only [Aeneas.Std.pure_bind]
      rw [hiter]
      have hbound_zd : val zd < 2 ^ 63 := by omega
      -- the invariant for the recursive call: val za + digitCount (val zd) < 2^63
      have hinv : val za + digitCount (val zd) < 2 ^ 63 := by
        have hdc : digitCount (val t) = digitCount (val zd) + 1 := by
          rw [hzd_v, digitCount_succ hpos]
        -- hub : val acc + digitCount (val t) < 2^63
        have hva : val za = val acc + 1 := by rw [hza_v]; simp [val_one]
        have hvz : val zd = val t / 10 := hzd_v
        omega
      have hval_lt_n : val zd < n := by rw [← hn]; exact hval_lt
      obtain ⟨z, hz, hzv⟩ := ih (val zd) hval_lt_n za zd hinv htdiv_nonneg hbound_zd rfl
      refine ⟨z, hz, ?_⟩
      rw [hzv]
      -- val za = val acc + 1, digitCount(val t) = digitCount(val zd) + 1
      have hvadd : val za = val acc + 1 := by rw [hza_v]; simp [val_one]
      have hdc : digitCount n = digitCount (val zd) + 1 := by
        rw [← hn, hzd_v, digitCount_succ hpos]
      rw [hvadd, hdc]; ring

/-- The power loop computes `power * digit ^ (digits - i)` starting from index `i`. -/
lemma loop1_loop0_spec :
    ∀ (n : ℕ) (digits digit power i : Aeneas.Std.I64),
      val digits - val i = n → 0 ≤ (i : ℤ) → 0 ≤ (digit : ℤ) → val digit ≤ 9 →
      0 ≤ (digits : ℤ) → val digits < 2 ^ 63 → 0 ≤ (power : ℤ) →
      ((val power : ℕ) * (val digit : ℕ) ^ (val digits - val i) < 2 ^ 63) →
      ∃ p : Aeneas.Std.I64,
        is_armstrong_loop1_loop0 digits digit power i = Aeneas.Std.Result.ok p ∧
        val p = val power * val digit ^ (val digits - val i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro digits digit power i hmeas hii hdn0 hd9 hdig hdub hpn hbound
    by_cases hlt : (i < digits)
    · -- iterate: power1 = power * digit, i1 = i + 1
      have hi_lt : val i < val digits := (val_lt_iff hii hdig).mp hlt
      have hivlt : val i < 2 ^ 63 := lt_trans hi_lt hdub
      -- reduce power * digit
      have hub_pd : val power * val digit < 2 ^ 63 := by
        rcases Nat.eq_zero_or_pos (val digit) with h0 | hpos
        · rw [h0]; simp
        · have hpow1 : val digit ≤ val digit ^ (val digits - val i) := by
            calc val digit = val digit ^ 1 := (pow_one _).symm
              _ ≤ val digit ^ (val digits - val i) :=
                  Nat.pow_le_pow_right hpos (by omega)
          nlinarith [Nat.zero_le (val power), hpow1]
      obtain ⟨pv, hpv_eq, hpv_v⟩ := mul_eq hpn hdn0 hub_pd
      -- reduce i + 1
      have hub_i1 : val i + val (1#i64) < 2 ^ 63 := by
        simp only [val_one]; omega
      obtain ⟨iv, hiv_eq, hiv_v⟩ := add_eq (x := i) (y := (1#i64)) hub_i1
      have hiv_nn : (0:ℤ) ≤ (iv : ℤ) := by
        have hivlt : val iv < 2 ^ 63 := by rw [hiv_v]; simp only [val_one]; omega
        have hint : (iv : ℤ) = (val iv : ℤ) := by
          show iv.bv.toInt = _
          apply BitVec.toInt_eq_toNat_of_lt
          show 2 * iv.bv.toNat < 2 ^ 64
          have : iv.bv.toNat = val iv := rfl
          omega
        rw [hint]; positivity
      -- measure for recursive call
      have hiv_val : val iv = val i + 1 := by
        rw [hiv_v]; simp only [val_one]
      have hmeas' : val digits - val iv = n - 1 := by
        rw [hiv_val]; omega
      have hlt_lt : val digits - val iv < n := by
        rw [← hmeas]; rw [hiv_val]; omega
      -- bound for recursive call
      have hbound_rec : val pv * val digit ^ (val digits - val iv) < 2 ^ 63 := by
        have hi_lt : val i < val digits := (val_lt_iff hii hdig).mp hlt
        have hsucc : val digits - val i = (val digits - val iv) + 1 := by rw [hiv_val]; omega
        have hpow : val digit ^ (val digits - val i)
            = val digit ^ (val digits - val iv) * val digit := by rw [hsucc]; ring
        have hh : val power * (val digit ^ (val digits - val i))
            = val pv * val digit ^ (val digits - val iv) := by
          rw [hpow]; rw [hpv_v]; ring
        rw [← hh]; exact hbound
      -- reduce the body one iteration
      have hiter : is_armstrong_loop1_loop0 digits digit power i
          = is_armstrong_loop1_loop0 digits digit pv iv := by
        unfold is_armstrong_loop1_loop0
        rw [loop_unfold]
        show Aeneas.Std.bind (is_armstrong_loop1_loop0.body digits digit power i) _ = _
        unfold is_armstrong_loop1_loop0.body
        rw [if_pos hlt, hpv_eq, hiv_eq]
        simp only [Aeneas.Std.pure_bind]
      have hpv_nn : (0:ℤ) ≤ (pv : ℤ) := by
        have hpvlt : val pv < 2 ^ 63 := by rw [hpv_v]; exact hub_pd
        have hint : (pv : ℤ) = (val pv : ℤ) := by
          show pv.bv.toInt = _
          apply BitVec.toInt_eq_toNat_of_lt
          show 2 * pv.bv.toNat < 2 ^ 64
          have : pv.bv.toNat = val pv := rfl
          omega
        rw [hint]; positivity
      rw [hiter]
      -- apply induction hypothesis
      obtain ⟨p, hp, hpv⟩ := ih (val digits - val iv) hlt_lt digits digit pv iv rfl hiv_nn hdn0 hd9 hdig hdub hpv_nn hbound_rec
      refine ⟨p, ?_, ?_⟩
      · rw [hp]
      · rw [hpv, hpv_v]
        have hsucc : val digits - val i = (val digits - val iv) + 1 := by rw [hiv_val]; omega
        have hpow : val digit ^ (val digits - val i)
            = val digit ^ (val digits - val iv) * val digit := by rw [hsucc]; ring
        rw [hpow]; ring
    · -- i ≥ digits: returns power
      have hge : val digits ≤ val i := (val_le_iff hdig hii).mp (not_lt.mp hlt)
      have hd0 : val digits - val i = 0 := by omega
      -- reduce one step: body gives else branch
      have hiter : is_armstrong_loop1_loop0 digits digit power i = Aeneas.Std.Result.ok power := by
        unfold is_armstrong_loop1_loop0
        rw [loop_unfold]
        show Aeneas.Std.bind (is_armstrong_loop1_loop0.body digits digit power i) _ = _
        unfold is_armstrong_loop1_loop0.body
        rw [if_neg hlt]
        exact Aeneas.Std.pure_bind _ _
      refine ⟨power, hiter, ?_⟩
      rw [hd0]; simp

/-- Recurrence for the digit-power sum (multi-digit case, `m ≥ 10`). -/
lemma sumDigit_recurrence (m k : ℕ) (hm : 10 ≤ m) :
    ((List.range (Nat.log 10 m + 1)).map (fun i => ((m / 10 ^ i) % 10) ^ k)).sum
      = ((m % 10) ^ k)
        + ((List.range (Nat.log 10 (m / 10) + 1)).map (fun i => ((m / 10 / 10 ^ i) % 10) ^ k)).sum := by
  have hlog : Nat.log 10 m = Nat.log 10 (m / 10) + 1 := by
    have hdiv := Nat.log_div_base 10 m
    have hge : 1 ≤ Nat.log 10 m := by
      rw [Nat.one_le_iff_ne_zero]
      intro hc
      rw [Nat.log_eq_zero_iff] at hc
      rcases hc with h' | h'
      · omega
      · omega
    omega
  rw [hlog]
  rw [List.sum_range_succ']
  congr 1
  · simp
  · congr 1
    apply List.map_congr_left
    intro i _
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- The sum loop computes the digit-power sum over the top digit count of `m`. -/
lemma loop1_spec :
    ∀ (m : ℕ) (digits remaining total : Aeneas.Std.I64),
      val remaining = m → 0 ≤ (total : ℤ) →
      0 ≤ (remaining : ℤ) → val remaining < 2 ^ 63 →
      0 ≤ (digits : ℤ) → val digits ≤ 9 → 1 ≤ m →
      val total + ((List.range (Nat.log 10 m + 1)).map
          (fun i => ((m / 10 ^ i) % 10) ^ (val digits))).sum < 2 ^ 63 →
      ∃ res : Aeneas.Std.I64,
        is_armstrong_loop1 digits remaining total = Aeneas.Std.Result.ok res ∧
        val res = val total + ((List.range (Nat.log 10 m + 1)).map
          (fun i => ((m / 10 ^ i) % 10) ^ (val digits))).sum := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro digits remaining total hrem htot_nn hrnn hrbound hdig0 hdigub9 hm1 hbound
    by_cases hz : val remaining = 0
    · -- remaining = 0, so it is 0#i64; returns total = 0, sum is empty
      have hr0 : remaining = (0#i64 : Aeneas.Std.I64) := by
        have hvn : remaining.bv.toNat = (0#i64 : Aeneas.Std.I64).bv.toNat := by
          rw [← val, ← val, hz, val_zero]
        have hbv : remaining.bv = (0#i64 : Aeneas.Std.I64).bv := BitVec.toNat_inj.mp hvn
        exact congrArg Aeneas.Std.IScalar.mk hbv
      refine ⟨total, ?_, ?_⟩
      · subst hr0
        unfold is_armstrong_loop1
        rw [loop_unfold]
        show Aeneas.Std.bind (is_armstrong_loop1.body digits 0#i64 total) _ = _
        unfold is_armstrong_loop1.body
        have hgt : ¬ ((0#i64 : Aeneas.Std.I64) > 0#i64) := by decide
        rw [if_neg hgt]
        exact Aeneas.Std.pure_bind _ _
      · -- vacuous: val remaining = m = 0 contradicts 1 ≤ m
        exfalso; omega

    · -- remaining > 0, so m ≥ 1
      have hpos : 1 ≤ val remaining := Nat.one_le_iff_ne_zero.mpr hz
      have hrpos : (remaining > (0#i64 : Aeneas.Std.I64)) := by
        rw [gt_iff]
        show remaining.bv.toInt > (0#i64 : Aeneas.Std.I64).bv.toInt
        have h0 : ((0#i64 : Aeneas.Std.I64)).bv.toInt = 0 := by decide
        rw [h0]
        have htv : remaining.bv.toInt = (val remaining : ℤ) := by
          have hmsb : remaining.bv.msb = false := by
            rw [BitVec.msb_eq_toInt]; simp only [decide_eq_false_iff_not]
            show ¬ (remaining.bv.toInt < 0)
            have : (remaining : ℤ) = remaining.bv.toInt := rfl; omega
          have hnt := BitVec.toNat_toInt_of_msb remaining.bv hmsb
          have hv : val remaining = remaining.bv.toNat := rfl
          omega
        rw [htv]; positivity
      -- extract digit
      obtain ⟨dz, hdz_eq, hdz_v⟩ := mod_ten_eq hrnn hrbound
      -- divide by ten
      obtain ⟨rem1, hrem1_eq, hrem1_v, hrem1_nn⟩ := div_ten_eq hrnn hrbound
      -- power for this digit
      have hpow_spec : ∃ pw : Aeneas.Std.I64,
          is_armstrong_loop1_loop0 digits dz (1#i64) (0#i64)
            = Aeneas.Std.Result.ok pw ∧
            val pw = val (1#i64) * val dz ^ (val digits - val (0#i64)) := by
        apply loop1_loop0_spec (val digits) digits dz (1#i64) (0#i64)
        · simp only [val_zero]; omega
        · decide
        · exact mod_ten_nonneg hrnn hrbound hdz_eq
        · rw [hdz_v]; omega
        · exact hdig0
        · exact val_lt_of_nonneg hdig0
        · decide
        · -- bound: val 1 * val dz ^ (val digits - val 0) < 2^63
          have hdz9 : val dz ≤ 9 := by rw [hdz_v]; omega
          simp only [val_one, val_zero, Nat.sub_zero, Nat.one_mul]
          calc val dz ^ val digits ≤ 9 ^ val digits := Nat.pow_le_pow_left hdz9 _
            _ ≤ 9 ^ 9 := Nat.pow_le_pow_right (by norm_num) hdigub9
            _ < 2 ^ 63 := by norm_num
      obtain ⟨pw, hpw_eq, hpv_v⟩ := hpow_spec
      -- total + power (no overflow: total=0, power < 2^63)
      have hpw_lt : val pw < 2 ^ 63 := by
        rw [hpv_v]
        simp only [val_one, val_zero, Nat.sub_zero, Nat.one_mul]
        calc val dz ^ val digits ≤ 9 ^ val digits := Nat.pow_le_pow_left (by rw [hdz_v]; omega) _
          _ ≤ 9 ^ 9 := Nat.pow_le_pow_right (by norm_num) hdigub9
          _ < 2 ^ 63 := by norm_num
      have hpw_le_sum : val pw ≤ ((List.range (Nat.log 10 (val remaining) + 1)).map
          (fun i => ((val remaining / 10 ^ i) % 10) ^ (val digits))).sum := by
        rcases Nat.lt_or_ge (val remaining) 10 with hlt | hge
        · -- single digit: range 1, sum = (val remaining % 10)^k = val pw
          have hlog0 : Nat.log 10 (val remaining) = 0 := by
            rw [Nat.log_eq_zero_iff]; left; omega
          rw [hlog0]
          show val pw ≤ ((List.range 1).map
            (fun i => ((val remaining / 10 ^ i) % 10) ^ (val digits))).sum
          have hsum1 : ((List.range 1).map
            (fun i => ((val remaining / 10 ^ i) % 10) ^ (val digits))).sum
            = (val remaining % 10) ^ val digits := by
            simp
          rw [hsum1, hpv_v]
          simp only [val_one, val_zero, Nat.sub_zero, Nat.one_mul, hdz_v]
          exact le_refl _
        · -- multi digit: sum = (m%10)^k + Σ_{m/10}, ≥ (m%10)^k = val pw
          rw [sumDigit_recurrence (val remaining) (val digits) hge]
          have hpw_eq_term : val pw = ((val remaining % 10) ^ (val digits)) := by
            rw [hpv_v]; simp only [val_one, val_zero, Nat.sub_zero, Nat.one_mul, hdz_v]
          rw [hpw_eq_term]
          have : 0 ≤ ((List.range (Nat.log 10 (val remaining / 10) + 1)).map
              (fun i => ((val remaining / 10 / 10 ^ i) % 10) ^ (val digits))).sum :=
            Nat.zero_le _
          omega
      have hpw_bound : val total + val pw < 2 ^ 63 := by
        rw [← hrem] at hbound
        omega
      obtain ⟨tl, htl_eq, htl_v⟩ := add_eq (x := total) (y := pw) hpw_bound
      have hpwval : val tl = val total + (val remaining % 10) ^ val digits := by
        rw [htl_v, hpv_v]
        simp only [val_one, val_zero, Nat.sub_zero, Nat.one_mul]; rw [hdz_v]
      -- reduce the body one step
      have hiter : is_armstrong_loop1 digits remaining total
          = is_armstrong_loop1 digits rem1 tl := by
        unfold is_armstrong_loop1
        rw [loop_unfold]
        show Aeneas.Std.bind (is_armstrong_loop1.body digits remaining total) _ = _
        unfold is_armstrong_loop1.body
        rw [if_pos hrpos]
        simp only [hdz_eq, hpw_eq, htl_eq, hrem1_eq, Aeneas.Std.pure_bind]
      rw [hiter]
      -- case on whether rem1 = 0 (single-digit m) or rem1 ≥ 1 (recurse)
      by_cases hr1 : val rem1 = 0
      · -- m ∈ [1,9]: one iteration, result = tl, sum over range 1
        -- val remaining < 10 so Nat.log 10 val remaining = 0, range 1
        have hmlt : val remaining < 10 := by
          have : val rem1 = val remaining / 10 := hrem1_v
          rw [hr1] at this
          omega
        have hlog0 : Nat.log 10 (val remaining) = 0 := by
          rw [Nat.log_eq_zero_iff]; left; omega
        refine ⟨tl, ?_, ?_⟩
        · -- reduce loop1 digits rem1 tl with rem1 = 0
          have hr10 : rem1 = (0#i64 : Aeneas.Std.I64) := by
            have hvn : rem1.bv.toNat = (0#i64 : Aeneas.Std.I64).bv.toNat := by
              rw [← val, ← val, hr1, val_zero]
            have hbv : rem1.bv = (0#i64 : Aeneas.Std.I64).bv := BitVec.toNat_inj.mp hvn
            exact congrArg Aeneas.Std.IScalar.mk hbv
          subst hr10
          unfold is_armstrong_loop1
          rw [loop_unfold]
          show Aeneas.Std.bind (is_armstrong_loop1.body digits 0#i64 tl) _ = _
          unfold is_armstrong_loop1.body
          have hgt : ¬ ((0#i64 : Aeneas.Std.I64) > 0#i64) := by decide
          rw [if_neg hgt]
          exact Aeneas.Std.pure_bind _ _
        · -- sum over range (Nat.log 10 m + 1) = range 1
          rw [← hrem, hlog0]
          rw [hpwval]
          show val total + (val remaining % 10) ^ val digits = _
          congr 1
          have hrange : ((List.range (0 + 1)).map
              (fun i => ((val remaining / 10 ^ i) % 10) ^ (val digits))).sum
              = (val remaining % 10) ^ val digits := by
            simp
          rw [hrange]
      · -- m ≥ 10: apply IH on rem1
        have hrem1_pos : 1 ≤ val rem1 := Nat.one_le_iff_ne_zero.mpr hr1
        have hrem1_nn' : (0:ℤ) ≤ (rem1 : ℤ) := hrem1_nn
        have hrem1_bound : val rem1 < 2 ^ 63 := by
          rw [hrem1_v]
          calc val remaining / 10 < val remaining := Nat.div_lt_self hpos (by norm_num)
            _ < 2 ^ 63 := hrbound
        have hrem1_lt : val rem1 < m := by
          rw [hrem1_v, ← hrem]; exact Nat.div_lt_self hpos (by norm_num)
        have hnn_of_val : ∀ y : Aeneas.Std.I64, val y < 2 ^ 63 → 0 ≤ (y : ℤ) := by
          intro y hy
          have hyt : (y : ℤ) = (val y : ℤ) := by
            show y.bv.toInt = _
            apply BitVec.toInt_eq_toNat_of_lt
            show 2 * y.bv.toNat < 2 ^ 64
            have : y.bv.toNat = val y := rfl
            omega
          rw [hyt]; exact Int.natCast_nonneg _
        have hpw_nn : (0:ℤ) ≤ (pw : ℤ) := hnn_of_val pw hpw_lt
        have htl_lt : val tl < 2 ^ 63 := by
          rw [htl_v]
          omega
        have htl_nn : (0:ℤ) ≤ (tl : ℤ) := by
          have : (tl : ℤ) = (val tl : ℤ) := by
            show tl.bv.toInt = _
            apply BitVec.toInt_eq_toNat_of_lt
            show 2 * tl.bv.toNat < 2 ^ 64
            have : tl.bv.toNat = val tl := rfl
            omega
          rw [this]; positivity
        have hm10 : 10 ≤ val remaining := by
          by_contra hc
          push_neg at hc
          have : val remaining < 10 := hc
          have hd : val remaining / 10 = 0 := Nat.div_eq_of_lt this
          rw [hrem1_v] at hr1
          omega
        have hbound_rec : val tl + ((List.range (Nat.log 10 (val rem1) + 1)).map
            (fun i => ((val rem1 / 10 ^ i) % 10) ^ (val digits))).sum < 2 ^ 63 := by
          have hrec := sumDigit_recurrence (val remaining) (val digits) hm10
          rw [← hrem] at hbound
          rw [hrec] at hbound
          rw [show val rem1 = val remaining / 10 from hrem1_v, hpwval]
          omega
        obtain ⟨res, hres, hres_v⟩ := ih (val rem1) hrem1_lt digits rem1 tl
          rfl htl_nn hrem1_nn' hrem1_bound hdig0 hdigub9 hrem1_pos hbound_rec
        refine ⟨res, hres, ?_⟩
        rw [hres_v, hpwval]
        -- goal: (val total + (val remaining % 10)^k) + Σ_{val rem1}
        --      = val total + Σ_{val remaining}
        have hm10 : 10 ≤ val remaining := by
          by_contra hc
          push_neg at hc
          have : val remaining < 10 := hc
          have hd : val remaining / 10 = 0 := Nat.div_eq_of_lt this
          rw [hrem1_v] at hr1
          omega
        have hrec := sumDigit_recurrence (val remaining) (val digits) hm10
        -- Σ_{val remaining} = (val remaining % 10)^k + Σ_{val remaining / 10}
        rw [← hrem, hrec, show val rem1 = val remaining / 10 from hrem1_v]
        ring

end Dev.IsArmstrong

end -- Aegis.IsArmstrong.Code.ArmstrongHelper

/-!
# Specifications of `Aegis.IsArmstrong.is_armstrong`

LeetCode problem `armstrong-number`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Dev.IsArmstrong

  set_option autoImplicit false

  namespace AegisSpec.IsArmstrong

  def IsArmstrong (m : Nat) : Prop :=
    ∃ k : Nat, 1 ≤ k ∧ 10 ^ (k - 1) ≤ m ∧ m < 10 ^ k ∧
      m = ((List.range k).map (fun i => ((m / 10 ^ i) % 10) ^ k)).sum

  def numDigits (m : Nat) : Nat := if m = 0 then 0 else Nat.log 10 m + 1

  def knownArmstrongs : List Int :=
    [1, 2, 3, 4, 5, 6, 7, 8, 9,
      153, 370, 371, 407,
      1634, 8208, 9474,
      54748, 92727, 93084,
      548834,
      1741725, 4210818, 9800817, 9926315,
      24678050, 24678051, 88593477]

  /-- The function returns a result r and does not fail; moreover, r is true if and only if n is an Armstrong number. Here n is an Armstrong number exactly when, letting k be the unique positive integer with 10^(k-1) <= n < 10^k and defining d_i = (n / 10^i) mod 10 for 0 <= i < k using integer division, one has n = sum_{i=0}^{k-1} d_i^k. In particular, r is false exactly when this equality does not hold.
    Preconditions: 1 <= n <= 100000000. -/
  theorem spec_1 (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000) :
      ∃ r : Bool, Aegis.IsArmstrong.is_armstrong n = ok r ∧
        (r = true ↔ IsArmstrong n.val.toNat) ∧
        (r = false ↔ ¬ IsArmstrong n.val.toNat) := by
    -- abbreviations
    set m : ℕ := n.val.toNat with hm_def
    -- n is nonnegative
    have hn_nn : 0 ≤ (n : ℤ) := by omega
    -- `val n < 2^63` since n is nonnegative
    have hval_lt : val n < 2 ^ 63 := val_lt_of_nonneg hn_nn
    -- `val n = m` definitionally
    have hvaln : val n = m := by
      rw [hm_def]
      have h := toNat_eq hn_nn hval_lt
      omega
    have hm1 : 1 ≤ m := by rw [hm_def]; omega
    have hm_le : m ≤ 100000000 := by rw [hm_def]; omega
    -- digit count bound: log 10 m ≤ 8, hence digitCount m ≤ 9
    have hlog_le : Nat.log 10 m ≤ 8 := by
      have hmono := Nat.log_mono_right (b := 10) (n := m) (m := 10 ^ 8) (by omega)
      rw [Nat.log_pow (by norm_num) 8] at hmono
      exact hmono
    have hdc_le : digitCount m ≤ 9 := by
      have : digitCount m = Nat.log 10 m + 1 := by
        unfold digitCount; rw [if_neg (by omega)]
      omega
    -- the unique digit count k
    have hk_eq : digitCount m = Nat.log 10 m + 1 := by
      unfold digitCount; rw [if_neg (by omega)]
    -- apply loop0 to compute the digit list
    obtain ⟨digits, hd_eq, hd_v⟩ := loop0_spec 0#i64 n
      (by simp only [val_zero]; rw [hvaln]; omega) hn_nn hval_lt
    have hdigits_val : val digits = digitCount m := by
      rw [hd_v, hvaln]; simp only [val_zero, Nat.zero_add]
    have hdigits_ub : val digits ≤ 9 := by rw [hdigits_val]; exact hdc_le
    have hdigits_nn : 0 ≤ (digits : ℤ) := nonneg_of_val_lt (by rw [hdigits_val]; omega)
    -- apply loop1 to compute the digit-power sum
    obtain ⟨res, hres_eq, hres_v⟩ := loop1_spec m digits n 0#i64
      hvaln (by simp) hn_nn hval_lt hdigits_nn hdigits_ub hm1
      (by
        simp only [val_zero, Nat.zero_add]
        -- sum bound: k • 9^k ≤ 9 * 9^9 < 2^63
        have hbound := List.sum_le_length_nsmul
          ((List.range (Nat.log 10 m + 1)).map (fun i => ((m / 10 ^ i) % 10) ^ (val digits)))
          (9 ^ (val digits)) (by
            intro x hx
            simp only [List.mem_map] at hx
            obtain ⟨i, _, rfl⟩ := hx
            calc ((m / 10 ^ i) % 10) ^ (val digits) ≤ 9 ^ (val digits) :=
                  Nat.pow_le_pow_left (by omega) _
          )
        simp only [List.length_map, List.length_range, smul_eq_mul] at hbound
        have hvd : val digits = Nat.log 10 m + 1 := by rw [hdigits_val, hk_eq]
        rw [hvd] at hbound ⊢
        have hle9 : Nat.log 10 m + 1 ≤ 9 := by rw [← hk_eq]; exact hdc_le
        calc ((List.range (Nat.log 10 m + 1)).map
              (fun i => ((m / 10 ^ i) % 10) ^ (Nat.log 10 m + 1))).sum
            ≤ (Nat.log 10 m + 1) * 9 ^ (Nat.log 10 m + 1) := hbound
          _ ≤ 9 * 9 ^ 9 := by
              apply Nat.mul_le_mul
              · exact hle9
              · exact Nat.pow_le_pow_right (by norm_num) (by omega)
          _ < 2 ^ 63 := by norm_num)
    -- value of res equals the digit-power sum
    have hres_val : val res = ((List.range (Nat.log 10 m + 1)).map
        (fun i => ((m / 10 ^ i) % 10) ^ (val digits))).sum := by
      rw [hres_v]; simp only [val_zero, Nat.zero_add]
    -- value of res is m iff res = n
    have hres_n_iff : (res = n) ↔ (val res = m) := by
      constructor
      · intro h; rw [h, hvaln]
      · intro h
        have hres_lt : val res < 2 ^ 63 := by rw [h]; omega
        have hrnn : 0 ≤ (res : ℤ) := nonneg_of_val_lt hres_lt
        have hrt : (res : ℤ) = (val res : ℤ) := by
          show res.bv.toInt = _
          apply BitVec.toInt_eq_toNat_of_lt
          show 2 * res.bv.toNat < 2 ^ 64
          have hvr : val res = res.bv.toNat := rfl
          omega
        have hnt : (n : ℤ) = (val n : ℤ) := by
          show n.bv.toInt = _
          apply BitVec.toInt_eq_toNat_of_lt
          show 2 * n.bv.toNat < 2 ^ 64
          have hnv : val n = n.bv.toNat := rfl
          omega
        have heq : (res : ℤ) = (n : ℤ) := by
          rw [hrt, hnt, h, hvaln]
        have hbv : res.bv.toInt = n.bv.toInt := heq
        have hbveq : res.bv = n.bv := BitVec.toInt_inj.mp hbv
        exact congrArg Aeneas.Std.IScalar.mk hbveq
    -- unfold the function to connect with res
    have hfa : Aegis.IsArmstrong.is_armstrong n = ok (decide (res = n)) := by
      unfold Aegis.IsArmstrong.is_armstrong
      simp only [hd_eq, hres_eq, Aeneas.Std.pure_bind]
    -- key equivalence: m is an Armstrong number iff the computed sum equals m
    have hkey : IsArmstrong m ↔
        m = ((List.range (Nat.log 10 m + 1)).map
          (fun i => ((m / 10 ^ i) % 10) ^ (Nat.log 10 m + 1))).sum := by
      constructor
      · rintro ⟨k, hk1, hk2, hk3, hk4⟩
        -- the bounds force k = log 10 m + 1
        have hlogk : Nat.log 10 m = k - 1 := by
          apply Nat.log_eq_of_pow_le_of_lt_pow hk2
          have hkk : k - 1 + 1 = k := by omega
          rw [hkk]; exact hk3
        have hkeq : k = Nat.log 10 m + 1 := by omega
        rw [hkeq] at hk4
        exact hk4
      · intro hm
        exact ⟨Nat.log 10 m + 1, by omega, Nat.pow_log_le_self 10 (by omega),
          Nat.lt_pow_succ_log_self (by norm_num) m, hm⟩
    -- res value equals m iff the sum (with exponent log10m+1) equals m
    have hval_eq_sum : val res = m ↔
        m = ((List.range (Nat.log 10 m + 1)).map
          (fun i => ((m / 10 ^ i) % 10) ^ (Nat.log 10 m + 1))).sum := by
      rw [hres_val, hdigits_val, hk_eq]
      constructor <;> intro h <;> exact h.symm
    refine ⟨decide (res = n), hfa, ?_, ?_⟩
    · rw [decide_eq_true_eq, hres_n_iff, hval_eq_sum, hkey]
    · rw [decide_eq_false_iff_not, hres_n_iff, hval_eq_sum, hkey]

  theorem spec_1_neg :
      ¬ (∀ (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000), ∃ r : Bool, Aegis.IsArmstrong.is_armstrong n = ok r ∧
          (r = true ↔ IsArmstrong n.val.toNat) ∧
          (r = false ↔ ¬ IsArmstrong n.val.toNat)) := by
    sorry

  /-- The function returns a result, either true or false, and does not fail through panic, arithmetic overflow, or out-of-bounds access.
    Preconditions: 1 <= n <= 100000000. -/
  theorem spec_2 (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000) :
      ∃ r : Bool, Aegis.IsArmstrong.is_armstrong n = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000), ∃ r : Bool, Aegis.IsArmstrong.is_armstrong n = ok r) := by
    sorry

  /-- The function returns true.
    Preconditions: 1 <= n <= 9. -/
  theorem spec_3 (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 9) :
      Aegis.IsArmstrong.is_armstrong n = ok true := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 9), Aegis.IsArmstrong.is_armstrong n = ok true) := by
    sorry

  /-- The function returns false.
    Preconditions: There exists an integer k with 1 <= k <= 8 such that n = 10^k. -/
  theorem spec_4 (n : I64) (h : ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ n.val = 10 ^ k) :
      Aegis.IsArmstrong.is_armstrong n = ok false := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (n : I64) (h : ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ n.val = 10 ^ k), Aegis.IsArmstrong.is_armstrong n = ok false) := by
    sorry

  /-- Whenever the function returns true, n is one of the following integers: 1, 2, 3, 4, 5, 6, 7, 8, 9, 153, 370, 371, 407, 1634, 8208, 9474, 54748, 92727, 93084, 548834, 1741725, 4210818, 9800817, 9926315, 24678050, 24678051, 88593477.
    Preconditions: 1 <= n <= 100000000. -/
  theorem spec_5 (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000) :
      Aegis.IsArmstrong.is_armstrong n = ok true → n.val ∈ knownArmstrongs := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000), Aegis.IsArmstrong.is_armstrong n = ok true → n.val ∈ knownArmstrongs) := by
    sorry

  /-- Whenever the function returns true, letting k be the number of decimal digits of n, one has n <= k * 9^k.
    Preconditions: 1 <= n <= 100000000. -/
  theorem spec_6 (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000) :
      Aegis.IsArmstrong.is_armstrong n = ok true →
        n.val ≤ (numDigits n.val.toNat : Int) * 9 ^ numDigits n.val.toNat := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000), Aegis.IsArmstrong.is_armstrong n = ok true →
          n.val ≤ (numDigits n.val.toNat : Int) * 9 ^ numDigits n.val.toNat) := by
    sorry

  end AegisSpec.IsArmstrong
