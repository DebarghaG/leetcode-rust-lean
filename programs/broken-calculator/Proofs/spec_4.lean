import Aegis.BrokenCalc.Code.Funs

/-
Proof of `spec_4` (broken-calculator).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BrokenCalc.Dev.BrokenCalcLoop

/-!
# Helper lemmas for `Aegis.BrokenCalc.broken_calc`

Value lemmas for scalar arithmetic on `Std.I64`, plus the loop invariant
used to prove `spec_4`.
-/

set_option maxRecDepth 4000

open Aeneas Aeneas Std Aegis.BrokenCalc Result ControlFlow

namespace Aegis.BrokenCalc.Dev

/-- Value of the remainder by two. -/
theorem rem_two_val (t : Std.I64) (ht : 0 ≤ t.val) :
    ∃ b : Std.I64, t % 2#i64 = ok b ∧ b.val = t.val % 2 := by
  refine ⟨Std.IScalar.mk (ty := Std.IScalarTy.I64) (t.bv.srem ((2#i64).bv)), ?_, ?_⟩
  · show Std.IScalar.rem t (2#i64) = ok _
    unfold Std.IScalar.rem
    rw [if_pos (by decide)]
  · show (t.bv.srem ((2#i64).bv)).toInt = t.val % 2
    rw [BitVec.toInt_srem]
    have hd : ((2#i64).bv.toInt : ℤ) = 2 := by decide
    rw [hd, Int.tmod_eq_emod]
    simp [ht]

/-- Value of division by two (for nonnegative operands). -/
theorem div_two_val (t : Std.I64) (ht : 0 ≤ t.val) :
    ∃ b : Std.I64, t / 2#i64 = ok b ∧ b.val = t.val / 2 := by
  refine ⟨Std.IScalar.mk (ty := Std.IScalarTy.I64) (t.bv.sdiv ((2#i64).bv)), ?_, ?_⟩
  · show Std.IScalar.div t (2#i64) = ok _
    unfold Std.IScalar.div
    rw [if_pos (by decide : ((↑(2#i64):ℤ) != 0) = true)]
    rw [if_pos (by
      have h2 : ((↑(2#i64):ℤ) = -1) = false := by decide
      simp [h2])]
  · show (t.bv.sdiv ((2#i64).bv)).toInt = t.val / 2
    rw [BitVec.toInt_sdiv]
    have hd : ((2#i64).bv.toInt : ℤ) = 2 := by decide
    rw [hd, Int.tdiv_eq_ediv, if_pos (Or.inl (show (0:ℤ) ≤ t.bv.toInt from ht)), add_zero]
    have hub : t.val < 2 ^ 63 := by
      have := BitVec.toInt_lt (x := t.bv)
      simpa using this
    have he : t.bv.toInt = t.val := rfl
    rw [he]
    have hlo : (0:ℤ) ≤ t.val / 2 := by omega
    show (t.val / 2).bmod (2 ^ 64) = t.val / 2
    rw [Int.bmod_eq_of_le (by omega) (by omega)]

/-- Value of `ofIntCore` for a nonnegative integer in range. -/
theorem ofIntCore_val (z : ℤ) (hz0 : 0 ≤ z)
    (h : -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ z ∧ z < 2 ^ (Std.IScalarTy.I64.numBits - 1)) :
    (Std.IScalar.ofIntCore z h).val = z := by
  have hnum : Std.IScalarTy.I64.numBits = 64 := rfl
  have hb1 : (2:ℤ) ^ (Std.IScalarTy.I64.numBits - 1) = 2 ^ 63 := by rw [hnum]
  rw [hb1] at h
  obtain ⟨hle, hlt⟩ := h
  have hzlt : z < 2 ^ 64 := by norm_num; omega
  unfold Std.IScalar.val Std.IScalar.ofIntCore
  rw [BitVec.toInt_eq_toNat_bmod]
  simp only [BitVec.toNat_ofFin]
  rw [hnum]
  have hmod : z % 2 ^ 64 = z := by
    rw [Int.emod_eq_of_lt hz0 hzlt]
  rw [hmod, Int.toNat_of_nonneg hz0]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

/-- There exists a 64-bit integer with any given nonnegative value below overflow. -/
theorem exists_val_eq (z : ℤ) (hz0 : 0 ≤ z) (hlt : z < 2 ^ 63) :
    ∃ b : Std.I64, b.val = z := by
  have hnum : Std.IScalarTy.I64.numBits = 64 := rfl
  have hbounds : -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ z ∧ z < 2 ^ (Std.IScalarTy.I64.numBits - 1) := by
    rw [hnum]; norm_num; exact ⟨by omega, by omega⟩
  exact ⟨Std.IScalar.ofIntCore z hbounds, ofIntCore_val z hz0 hbounds⟩

/-- Value of addition (for nonnegative operands staying below overflow). -/
theorem add_val (x y : Std.I64) (hx : 0 ≤ x.val) (hy : 0 ≤ y.val)
    (hxy : x.val + y.val < 2 ^ 63) :
    ∃ b : Std.I64, x + y = ok b ∧ b.val = x.val + y.val := by
  have hz0 : (0:ℤ) ≤ x.val + y.val := by omega
  have hnum : Std.IScalarTy.I64.numBits = 64 := rfl
  have hbounds : -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ x.val + y.val ∧
      x.val + y.val < 2 ^ (Std.IScalarTy.I64.numBits - 1) := by
    rw [hnum]; norm_num; constructor <;> omega
  refine ⟨Std.IScalar.mk (ty := Std.IScalarTy.I64)
    (Std.IScalar.ofIntCore (x.val + y.val) hbounds).bv, ?_, ?_⟩
  · show Std.IScalar.add x y = ok _
    unfold Std.IScalar.add
    show Std.IScalar.tryMk Std.IScalarTy.I64 (x.val + y.val) = ok _
    unfold Std.IScalar.tryMk Std.IScalar.tryMkOpt
    have hb : Std.IScalar.check_bounds Std.IScalarTy.I64 (x.val + y.val) = true := by
      unfold Std.IScalar.check_bounds
      rw [hnum]; norm_num; exact ⟨by omega, by omega⟩
    rw [dif_pos hb]
    rfl
  · show ((Std.IScalar.ofIntCore (x.val + y.val) hbounds).bv).toInt = x.val + y.val
    exact ofIntCore_val (x.val + y.val) hz0 hbounds

/-- Subtracting an element from itself yields `ok 0`. -/
theorem sub_self_eq (x : Std.I64) : ∃ b : Std.I64, x - x = ok b ∧ b.val = 0 := by
  have hnum : Std.IScalarTy.I64.numBits = 64 := rfl
  have hz : x.val - x.val = (0:ℤ) := by ring
  have hbounds : -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ (0:ℤ) ∧
      (0:ℤ) < 2 ^ (Std.IScalarTy.I64.numBits - 1) := by
    rw [hnum]; norm_num
  refine ⟨Std.IScalar.mk (ty := Std.IScalarTy.I64)
    (Std.IScalar.ofIntCore (0:ℤ) hbounds).bv, ?_, ?_⟩
  · show Std.IScalar.sub x x = ok _
    unfold Std.IScalar.sub
    show Std.IScalar.tryMk Std.IScalarTy.I64 (x.val - x.val) = ok _
    rw [hz]
    unfold Std.IScalar.tryMk Std.IScalar.tryMkOpt
    have hb : Std.IScalar.check_bounds Std.IScalarTy.I64 (0:ℤ) = true := by
      unfold Std.IScalar.check_bounds
      rw [hnum]; norm_num
    rw [dif_pos hb]
    rfl
  · exact ofIntCore_val (0:ℤ) (by norm_num) hbounds

/-- One iteration of the loop on an even value `t > start` reduces the problem
to value `t1` (with `t1.val = t.val / 2`) with one extra operation. -/
theorem broken_calc_loop_step (start t ops t1 ops1 : Std.I64)
    (hstart : 0 ≤ start.val) (ht : start.val < t.val) (hops : 0 ≤ ops.val)
    (hops_lt : ops.val + 1 < 2 ^ 63) (heven : t.val % 2 = 0)
    (ht1 : t1.val = t.val / 2) (hops1 : ops1.val = ops.val + 1) :
    broken_calc_loop start t ops = broken_calc_loop start t1 ops1 := by
  unfold broken_calc_loop
  rw [Aeneas.Std.loop.eq_1]
  simp only []
  -- compute the body
  have hbody : broken_calc_loop.body start t ops =
      (t % 2#i64) >>= fun i =>
        ((if i = 0#i64 then t / 2#i64 else t + 1#i64) >>= fun t1' =>
          (ops + 1#i64) >>= fun ops1' => ok (cont (t1', ops1'))) := by
    unfold broken_calc_loop.body
    rw [if_pos (by rw [gt_iff_lt, Std.IScalar.lt_equiv] at *; exact ht)]
    rfl
  rw [hbody]
  -- t % 2 = ok 0
  obtain ⟨b0, hb0, hb0v⟩ := rem_two_val t (by omega)
  rw [hb0, bind_tc_ok]
  -- now i = 0
  have hb0eq : b0 = (0#i64 : Std.I64) := by
    apply Std.IScalar.val_eq_imp; simp [hb0v, heven]
  rw [hb0eq, if_pos rfl]
  -- t / 2 = ok bdiv
  obtain ⟨bdiv, hbdiv, hbdivv⟩ := div_two_val t (by omega)
  rw [hbdiv, bind_tc_ok]
  -- ops + 1 = ok ops1
  obtain ⟨bops, hbops, hbopsv⟩ := add_val ops (1#i64) hops (by decide) (by
    have h1 : (1#i64).val = 1 := by decide
    rw [h1]; exact hops_lt)
  rw [hbops, bind_tc_ok]
  -- reduce the outer ok bind definitionally
  have heqt : bdiv = t1 := Std.IScalar.val_eq_imp bdiv t1 (by rw [hbdivv, ht1])
  have heqp : bops = ops1 := Std.IScalar.val_eq_imp bops ops1 (by
    rw [hbopsv]
    have h1 : (1#i64).val = 1 := by decide
    rw [h1]; exact hops1.symm)
  subst heqt heqp
  simp

/-- Loop invariant: starting the loop at `startValue * 2^j` terminates at
`done (startValue, ops + j)`. -/
theorem broken_calc_loop_pow (start ops opsGoal : Std.I64) (hstart : 1 ≤ start.val)
    (j : Nat) (tv : Std.I64) (htv : tv.val = start.val * (2 : ℤ) ^ j)
    (hops : 0 ≤ ops.val) (hopsGoal : opsGoal.val = ops.val + (j : ℤ))
    (hops_lt : ops.val + (j : ℤ) < 2 ^ 63) :
    broken_calc_loop start tv ops = ok (start, opsGoal) := by
  induction j generalizing tv ops opsGoal with
  | zero =>
    -- tv.val = start.val, so tv = start
    have htv_eq : tv.val = start.val := by simpa using htv
    have htvstart : tv = start := Std.IScalar.val_eq_imp tv start htv_eq
    -- opsGoal.val = ops.val, so opsGoal = ops
    have hog_eq : opsGoal.val = ops.val := by simpa using hopsGoal
    have hogstart : opsGoal = ops := Std.IScalar.val_eq_imp opsGoal ops hog_eq
    -- body: tv > start is false
    have hnot : ¬ (tv > start) := by
      rw [gt_iff_lt, Std.IScalar.lt_equiv]; omega
    have hbody : broken_calc_loop.body start tv ops =
        ok (done (tv, ops)) := by
      unfold broken_calc_loop.body
      rw [if_neg hnot]
    unfold broken_calc_loop
    rw [Aeneas.Std.loop.eq_1]
    simp only []
    rw [show broken_calc_loop.body start tv ops = ok (done (tv, ops)) from hbody]
    simp
    exact ⟨htvstart, hogstart.symm⟩
  | succ n ih =>
    -- tv.val = start * 2^(n+1) > start, and even
    have hstartnn : 0 ≤ start.val := by omega
    have htval : tv.val = start.val * (2 : ℤ) ^ (n + 1) := htv
    have hpow_ge : (2 : ℤ) ^ (n + 1) ≥ 2 := by
      have h1 : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      calc (2:ℤ) ^ (n+1) = 2 ^ n * 2 := by ring
        _ ≥ 1 * 2 := by apply mul_le_mul_of_nonneg_right h1 (by norm_num)
        _ = 2 := by ring
    have hgt : start.val < tv.val := by
      rw [htval]; nlinarith [hstart, hpow_ge]
    have heven : tv.val % 2 = 0 := by
      rw [htval]
      have he : start.val * (2 : ℤ) ^ (n + 1) = (start.val * 2 ^ n) * 2 := by ring
      rw [he]; omega
    have htvalnn : (0:ℤ) ≤ tv.val := by omega
    -- extract the division result
    obtain ⟨bdiv, hbdiv, hbdivv⟩ := div_two_val tv htvalnn
    obtain ⟨bops, hbops, hbopsv⟩ := add_val ops (1#i64) hops (by decide) (by
      have h1 : (1#i64).val = 1 := by decide
      rw [h1]; omega)
    -- bdiv.val = tv.val / 2 = start * 2^n
    have hdiv_val : bdiv.val = start.val * (2 : ℤ) ^ n := by
      rw [hbdivv, htval]
      have he2 : start.val * (2 : ℤ) ^ (n + 1) = (start.val * 2 ^ n) * 2 := by ring
      rw [he2, Int.mul_ediv_cancel _ (by norm_num)]
    -- ops1 := ops + 1 has val = ops + 1
    have hops1_val : bops.val = ops.val + 1 := by
      have h1 : (1#i64).val = 1 := by decide
      rw [hbopsv, h1]
    have hbops_nn : (0:ℤ) ≤ bops.val := by omega
    -- opsGoal.val = ops.val + (n+1)
    have hGoal : opsGoal.val = ops.val + ((n : ℤ) + 1) := by
      have := hopsGoal; push_cast at this; omega
    -- bound: ops.val + (n+1) < 2^63
    have hbound : ops.val + ((n : ℤ) + 1) < 2 ^ 63 := by
      have := hops_lt; push_cast at this ⊢; omega
    -- apply the step lemma
    have hstep := broken_calc_loop_step start tv ops bdiv bops hstartnn hgt hops
      (by omega) heven hbdivv hops1_val
    rw [hstep]
    -- apply IH: new tv = bdiv, new ops = bops, new opsGoal = opsGoal
    have hih := ih bops opsGoal bdiv hdiv_val hbops_nn (by omega) (by omega)
    rw [hih]

/-- After the loop returns `ok (startValue, opsGoal)`, the `else` branch of
`broken_calc` reduces to the bind `(startValue - startValue) >>= fun i => opsGoal + i`. -/
theorem broken_calc_else_reduce (startValue target : Std.I64) (opsGoal : Std.I64)
    (hloop : broken_calc_loop startValue target 0#i64 = ok (startValue, opsGoal))
    (hnotge : ¬ startValue >= target) :
    broken_calc startValue target
      = ((startValue - startValue) >>= fun i => opsGoal + i) := by
  unfold broken_calc
  rw [if_neg hnotge, hloop]
  exact bind_tc_ok (startValue, opsGoal)
    (fun y => match y with | (t, ops) => ((startValue - t) >>= fun i => ops + i))

end Aegis.BrokenCalc.Dev

end -- Aegis.BrokenCalc.Dev.BrokenCalcLoop

/-!
# Specifications of `Aegis.BrokenCalc.broken_calc`

LeetCode problem `broken-calculator`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.BrokenCalc

def Allowed (x y : Int) : Prop := y = 2 * x ∨ y = x - 1

def RevAllowed (y z : Int) : Prop := z = y + 1 ∨ (y % 2 = 0 ∧ z = y / 2)

def Reach (R : Int → Int → Prop) (n : Nat) (a b : Int) : Prop :=
  ∃ p : Nat → Int, p 0 = a ∧ p n = b ∧ ∀ i, i < n → R (p i) (p (i + 1))

def IsMinLen (R : Int → Int → Prop) (r : Nat) (a b : Int) : Prop :=
  Reach R r a b ∧ ∀ m : Nat, Reach R m a b → r ≤ m

noncomputable def least (P : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ n, P n then Nat.find h else 0

noncomputable def d (a b : Int) : Nat := least (fun n => Reach Allowed n a b)

noncomputable def leastK (s t : Int) : Nat := least (fun k => t ≤ s * (2 : Int) ^ k)

/-- Whenever the function returns a result r, r is the minimum length of a finite sequence of allowed operations that starts with startValue and ends with target, where an allowed operation on an integer x is either replacing x by 2*x or replacing x by x-1. Empty sequences are allowed, so if startValue = target the minimum length is 0.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9 and 1 <= target <= 10^9. -/
theorem spec_1 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      IsMinLen Allowed r.val.toNat startValue.val target.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      IsMinLen Allowed r.val.toNat startValue.val target.val) := by
  sorry

/-- For every startValue and target satisfying the preconditions, the function returns a result r (it does not overflow, panic, or get stuck).
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9 and 1 <= target <= 10^9. -/
theorem spec_2 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9) :
    ∃ r, Aegis.BrokenCalc.broken_calc startValue target = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9), ∃ r, Aegis.BrokenCalc.broken_calc startValue target = ok r) := by
  sorry

/-- Whenever the function returns a result r, r = startValue - target.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9, 1 <= target <= 10^9, and startValue >= target. -/
theorem spec_3 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hge : target.val ≤ startValue.val) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = startValue.val - target.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hge : target.val ≤ startValue.val), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = startValue.val - target.val) := by
  sorry

/-- Whenever the function returns a result r, r = k.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9, 1 <= target <= 10^9, and there exists an integer k >= 0 such that target = startValue * 2^k. -/
theorem spec_4 (startValue target : Std.I64) (k : Nat)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hk : target.val = startValue.val * (2 : Int) ^ k) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = (k : Int) := by
  intro r heq
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · -- k = 0 : target = startValue, result is startValue - target = 0
    subst hk0
    have htgt : target.val = startValue.val := by simpa using hk
    have hteq : target = startValue := Std.IScalar.val_eq_imp target startValue htgt
    -- eliminate `target`, keeping `startValue`
    subst target
    -- broken_calc takes the `>=` branch
    have hge : startValue >= startValue := le_refl _
    have hbody : Aegis.BrokenCalc.broken_calc startValue startValue
        = startValue - startValue := by
      unfold Aegis.BrokenCalc.broken_calc
      rw [if_pos hge]
    rw [hbody] at heq
    obtain ⟨b, hb, hbv⟩ := Aegis.BrokenCalc.Dev.sub_self_eq startValue
    rw [hb] at heq
    -- heq : ok b = ok r
    have hrb : r = b := Result.ok_injective heq.symm
    rw [hrb, hbv]; norm_num
  · -- k ≥ 1 : target > startValue, loop path
    have hstartnn : (0:ℤ) ≤ startValue.val := by omega
    -- 2^k ≤ 10^9 hence k < 30
    have hpow_le : (2:ℤ) ^ k ≤ 10 ^ 9 := by
      have h1 : startValue.val * (2:ℤ) ^ k = target.val := hk.symm
      have hle : target.val ≤ 10 ^ 9 := by exact_mod_cast htarget_hi
      nlinarith [hstart_lo, h1, hle]
    have hk30 : k < 30 := by
      by_contra hge
      push_neg at hge
      have : (2:ℤ) ^ 30 ≤ 2 ^ k := by
        apply pow_le_pow_right₀ (by norm_num) hge
      have h30 : (2:ℤ) ^ 30 > 10 ^ 9 := by norm_num
      nlinarith [hpow_le, this, h30]
    have hlt : startValue.val < target.val := by
      rw [hk]
      have hpow_ge : (2:ℤ) ^ k ≥ 2 := by
        have h1 : (1:ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        have h2 : (2:ℤ) ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hkpos
        simpa using h2
      nlinarith [hstart_lo, hpow_ge]
    -- choose the goal value opsGoal with val = k
    have hknn : (0:ℤ) ≤ (k:ℤ) := by positivity
    have hklT : (k:ℤ) < 2 ^ 63 := by
      have : (k:ℤ) < 30 := by exact_mod_cast hk30
      have h2 : (30:ℤ) < 2 ^ 63 := by norm_num
      omega
    obtain ⟨opsGoal, hopsGoal_val⟩ :=
      Aegis.BrokenCalc.Dev.exists_val_eq (k:ℤ) hknn hklT
    -- run the loop invariant
    have hloop := Aegis.BrokenCalc.Dev.broken_calc_loop_pow
      startValue 0#i64 opsGoal hstart_lo k target hk
      (by decide) (by
        have h0 : (0#i64 : Std.I64).val = 0 := by decide
        rw [h0]; simpa using hopsGoal_val)
      (by
        have h0 : (0#i64 : Std.I64).val = 0 := by decide
        rw [h0]; simpa using hklT)
    -- broken_calc takes the else branch
    have hnotge : ¬ (startValue >= target) := by
      rw [ge_iff_le, Std.IScalar.le_equiv]; omega
    -- reduce the else branch
    have helse := Aegis.BrokenCalc.Dev.broken_calc_else_reduce
      startValue target opsGoal hloop hnotge
    rw [helse] at heq
    -- heq : ((startValue - startValue) >>= fun i => opsGoal + i) = ok r
    obtain ⟨b, hb, hbv⟩ := Aegis.BrokenCalc.Dev.sub_self_eq startValue
    rw [hb] at heq
    -- heq : (ok b >>= fun i => opsGoal + i) = ok r
    rw [bind_tc_ok] at heq
    -- heq : opsGoal + b = ok r
    -- opsGoal + b has val = opsGoal.val + 0 = k
    obtain ⟨c, hc, hcv⟩ := Aegis.BrokenCalc.Dev.add_val opsGoal b
      (by omega) (by omega) (by
        have : opsGoal.val + b.val = (k:ℤ) := by rw [hopsGoal_val, hbv]; ring
        rw [this]; exact hklT)
    -- hc : opsGoal + b = ok c ; heq : opsGoal + b = ok r
    have hrc : ok c = ok r := hc.symm.trans heq
    have hr : c = r := Result.ok_injective hrc
    rw [← hr, hcv, hopsGoal_val, hbv]; ring

theorem spec_4_neg :
    ¬ (∀ (startValue target : Std.I64) (k : Nat)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hk : target.val = startValue.val * (2 : Int) ^ k), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = (k : Int)) := by
  sorry

/-- Whenever the function returns a result r, there exists a finite sequence of exactly r allowed operations that starts with startValue and ends with target, where an allowed operation on an integer x is either replacing x by 2*x or replacing x by x-1.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9 and 1 <= target <= 10^9. -/
theorem spec_5 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      Reach Allowed r.val.toNat startValue.val target.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      Reach Allowed r.val.toNat startValue.val target.val) := by
  sorry

/-- Whenever the function returns a result r, there is no finite sequence of allowed operations of length less than r that starts with startValue and ends with target, where an allowed operation on an integer x is either replacing x by 2*x or replacing x by x-1.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9 and 1 <= target <= 10^9. -/
theorem spec_6 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      ∀ m : Nat, m < r.val.toNat → ¬ Reach Allowed m startValue.val target.val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      ∀ m : Nat, m < r.val.toNat → ¬ Reach Allowed m startValue.val target.val) := by
  sorry

/-- Whenever the function returns a result r, r = 1 + d(startValue, target + 1), where d(a,b) is the minimum length of a finite sequence of allowed operations from the integer a to the integer b, and an allowed operation on an integer x is either replacing x by 2*x or replacing x by x-1.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9, 1 <= target <= 10^9, startValue < target, and target is odd. -/
theorem spec_7 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val) (hodd : target.val % 2 = 1) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = 1 + (d startValue.val (target.val + 1) : Int) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val) (hodd : target.val % 2 = 1), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = 1 + (d startValue.val (target.val + 1) : Int)) := by
  sorry

/-- Whenever the function returns a result r, r = 1 + min(d(startValue, target / 2), d(startValue, target + 1)), where target / 2 is exact integer division (target is even), d(a,b) is the minimum length of a finite sequence of allowed operations from the integer a to the integer b, and an allowed operation on an integer x is either replacing x by 2*x or replacing x by x-1.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9, 1 <= target <= 10^9, startValue < target, and target is even. -/
theorem spec_8 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val) (heven : target.val % 2 = 0) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = 1 + ((min (d startValue.val (target.val / 2))
        (d startValue.val (target.val + 1)) : Nat) : Int) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val) (heven : target.val % 2 = 0), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = 1 + ((min (d startValue.val (target.val / 2))
        (d startValue.val (target.val + 1)) : Nat) : Int)) := by
  sorry

/-- Whenever the function returns a result r, startValue * 2^r >= target, where 2^r is the mathematical integer power and the multiplication is mathematical integer multiplication, not machine arithmetic.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9, 1 <= target <= 10^9, and startValue < target. -/
theorem spec_9 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      target.val ≤ startValue.val * (2 : Int) ^ r.val.toNat := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      target.val ≤ startValue.val * (2 : Int) ^ r.val.toNat) := by
  sorry

/-- Let k be the least nonnegative integer such that startValue * 2^k >= target. Whenever the function returns a result r, r <= k + startValue * 2^k - target, where all arithmetic in this expression is mathematical integer arithmetic.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9, 1 <= target <= 10^9, and startValue < target. -/
theorem spec_10 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val ≤ (leastK startValue.val target.val : Int) +
        (startValue.val * (2 : Int) ^ leastK startValue.val target.val - target.val) := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val ≤ (leastK startValue.val target.val : Int) +
        (startValue.val * (2 : Int) ^ leastK startValue.val target.val - target.val)) := by
  sorry

/-- Whenever the function returns a result r, r is the minimum length of a finite sequence of reverse operations that starts at target and ends at startValue, where a reverse operation on an integer y is either replacing y by y+1 or, when y is even, replacing y by y/2 (integer division).
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9 and 1 <= target <= 10^9. -/
theorem spec_11 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      IsMinLen RevAllowed r.val.toNat target.val startValue.val := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      IsMinLen RevAllowed r.val.toNat target.val startValue.val) := by
  sorry

/-- Whenever the function returns a result r, every sequence of exactly r allowed operations that starts with startValue and ends with target uses only decrement operations (it contains no doubling operation).
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9, 1 <= target <= 10^9, and startValue > target. -/
theorem spec_12 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hgt : target.val < startValue.val) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      ∀ (p : Nat → Int), p 0 = startValue.val → p r.val.toNat = target.val →
        (∀ i, i < r.val.toNat → Allowed (p i) (p (i + 1))) →
        ∀ i, i < r.val.toNat → p (i + 1) = p i - 1 := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hgt : target.val < startValue.val), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      ∀ (p : Nat → Int), p 0 = startValue.val → p r.val.toNat = target.val →
        (∀ i, i < r.val.toNat → Allowed (p i) (p (i + 1))) →
        ∀ i, i < r.val.toNat → p (i + 1) = p i - 1) := by
  sorry

end AegisSpec.BrokenCalc
