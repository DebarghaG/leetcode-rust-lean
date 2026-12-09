import Aegis.RangeBitwiseAnd.Code.Funs
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Num.Lemmas

/-
Proof of `spec_9` (bitwise-and-of-numbers-range).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.RangeBitwiseAnd.RBandChar

open Aeneas Aeneas.Std Result ControlFlow

namespace Dev.RBandChar



open Aegis.RangeBitwiseAnd

/-- Recursive characterization of the loop value (over `Nat`). -/
def rbandN (a b shift : Nat) : Nat :=
  if a = b then a <<< shift
  else rbandN (a >>> 1) (b >>> 1) (shift + 1)
termination_by a + b
decreasing_by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hda : a / 2 ≤ a := Nat.div_le_self a 2
  have hdb : b / 2 ≤ b := Nat.div_le_self b 2
  rcases Nat.eq_zero_or_pos a with ha | ha
  · have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · exact absurd (ha.trans hb.symm) ‹a ≠ b›
      · exact hb
    simp only [ha]; omega
  · have : a / 2 < a := Nat.div_lt_self ha (by norm_num)
    omega

/-- Bit position `j` of a natural number. -/
def nbit (n : Nat) (j : Nat) : Nat := (n / 2 ^ j) % 2

/-- Unfolding equation for `rbandN`. -/
theorem rbandN_eq (a b s : Nat) :
    rbandN a b s = if a = b then a <<< s else rbandN (a >>> 1) (b >>> 1) (s + 1) := by
  rw [rbandN]

/-- The shift parameter only shifts the final value. -/
theorem rbandN_shift (a b s : Nat) : rbandN a b s = rbandN a b 0 <<< s := by
  -- strong induction on a + b
  generalize hm : a + b = m
  induction m using Nat.strong_induction_on generalizing a b s with
  | _ n ih =>
    rw [rbandN_eq]
    by_cases hab : a = b
    · subst hab; simp [rbandN_eq]
    · rw [if_neg hab]
      have hlt : (a >>> 1) + (b >>> 1) < n := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ← hm]
        rcases Nat.eq_zero_or_pos a with ha | ha
        · rcases Nat.eq_zero_or_pos b with hb | hb
          · subst ha; subst hb; simp at hab
          · simp [ha]; omega
        · have : a / 2 < a := Nat.div_lt_self ha (by norm_num)
          have hb2 : b / 2 ≤ b := Nat.div_le_self b 2
          rcases Nat.eq_zero_or_pos b with hb | hb
          · subst hb; omega
          · have : b / 2 < b := Nat.div_lt_self hb (by norm_num)
            omega
      have h1 := ih ((a >>> 1) + (b >>> 1)) hlt (a >>> 1) (b >>> 1) (s + 1) rfl
      have h0 := ih ((a >>> 1) + (b >>> 1)) hlt (a >>> 1) (b >>> 1) 1 rfl
      rw [h1]
      rw [rbandN_eq a b 0, if_neg hab, h0]
      rw [show s + 1 = 1 + s from by omega, Nat.shiftLeft_add]

/-- Higher bit of `x` equals bit below of `x / 2`. -/
theorem nbit_div (x j : Nat) (hj : 1 ≤ j) :
    nbit x j = nbit (x / 2) (j - 1) := by
  unfold nbit
  rw [Nat.div_div_eq_div_mul]
  congr 1
  have : 2 ^ j = 2 * 2 ^ (j - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [this]

/-- Image of the halving map over an interval is the interval of halves. -/
theorem nbit_range_iff (a b : Nat) (hab : a ≤ b) (P : Nat → Prop) :
    (∀ y, a / 2 ≤ y → y ≤ b / 2 → P y) ↔ (∀ x, a ≤ x → x ≤ b → P (x / 2)) := by
  constructor
  · intro h x hax hxb
    exact h (x / 2) (Nat.div_le_div_right hax)
      (Nat.div_le_div_right hxb)
  · intro h y hya hyb
    by_cases h2y : a ≤ 2 * y
    · have hxb : 2 * y ≤ b := by
        rw [Nat.le_div_iff_mul_le (by norm_num)] at hyb
        omega
      have := h (2 * y) h2y hxb
      rwa [Nat.mul_div_cancel_left y (by norm_num)] at this
    · have hxa : a ≤ 2 * y + 1 := by omega
      have hxb : 2 * y + 1 ≤ b := by
        rw [Nat.le_div_iff_mul_le (by norm_num)] at hyb
        omega
      have := h (2 * y + 1) hxa hxb
      have heq : (2 * y + 1) / 2 = y := by omega
      rwa [heq] at this

/-- Bitwise characterization of the range-and value (shift 0). -/
theorem rbandN_char (a b : Nat) (hab : a ≤ b) (j : Nat) :
    nbit (rbandN a b 0) j = 1 ↔ ∀ x : Nat, a ≤ x → x ≤ b → nbit x j = 1 := by
  -- strong induction on a + b
  generalize hm : a + b = m
  induction m using Nat.strong_induction_on generalizing a b j with
  | _ n ih =>
    by_cases hab' : a = b
    · -- base case a = b
      subst hab'
      rw [rbandN_eq, if_pos rfl]
      constructor
      · intro h x hax hxb
        have : x = a := le_antisymm hxb hax
        rw [this]; exact h
      · intro h
        exact h a le_rfl le_rfl
    · -- recursive case a < b
      have hlt : (a >>> 1) + (b >>> 1) < n := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ← hm]
        have ha2 : a / 2 ≤ a := Nat.div_le_self a 2
        have hb2 : b / 2 ≤ b := Nat.div_le_self b 2
        rcases Nat.eq_zero_or_pos a with ha | ha
        · rcases Nat.eq_zero_or_pos b with hb | hb
          · exact absurd (ha.trans hb.symm) hab'
          · simp only [ha]; omega
        · have haa : a / 2 < a := Nat.div_lt_self ha (by norm_num)
          have hb : 0 < b := by omega
          have : b / 2 < b := Nat.div_lt_self hb (by norm_num)
          omega
      have halv : a >>> 1 = a / 2 := Nat.shiftRight_eq_div_pow a 1
      have hball : b >>> 1 = b / 2 := Nat.shiftRight_eq_div_pow b 1
      have hab1 : a >>> 1 ≤ b >>> 1 := by rw [halv, hball]; exact Nat.div_le_div_right hab
      -- rewrite the value
      have hval : rbandN a b 0 = rbandN (a >>> 1) (b >>> 1) 0 <<< 1 := by
        rw [rbandN_eq, if_neg hab', rbandN_shift]
      rw [hval]
      rcases Nat.eq_zero_or_pos j with hj | hj
      · -- j = 0 : LHS is false
        subst hj
        have : nbit (rbandN (a >>> 1) (b >>> 1) 0 <<< 1) 0 = 0 := by
          unfold nbit
          rw [Nat.shiftLeft_eq]
          simp
        rw [this]
        constructor
        · intro h; exact absurd h (by norm_num)
        · intro h
          -- there is an even number in [a,b]
          rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact absurd (h a le_rfl hab) (by unfold nbit; omega)
          · refine absurd (h (a + 1) (by omega) (by omega)) ?_
            unfold nbit; omega
      · -- j ≥ 1
        have hjeq : nbit (rbandN (a >>> 1) (b >>> 1) 0 <<< 1) j
            = nbit (rbandN (a >>> 1) (b >>> 1) 0) (j - 1) := by
          unfold nbit
          rw [Nat.shiftLeft_eq]
          have hj12 : j = (j - 1) + 1 := by omega
          have hpow : (2 : Nat) ^ j = 2 ^ (j - 1) * 2 := by
            conv_lhs => rw [hj12]
            rw [pow_succ]
          rw [hpow]
          have hV : rbandN (a >>> 1) (b >>> 1) 0 * 2 ^ 1
              = rbandN (a >>> 1) (b >>> 1) 0 * 2 := by ring
          rw [hV, Nat.mul_div_mul_right _ _ (by norm_num : (0:Nat) < 2)]
        rw [hjeq]
        rw [ih ((a >>> 1) + (b >>> 1)) hlt (a >>> 1) (b >>> 1) hab1 (j - 1) rfl]
        rw [halv, hball]
        rw [nbit_range_iff a b hab (fun y => nbit y (j - 1) = 1)]
        simp_rw [← nbit_div _ _ hj]

/-- `nbit` equals the Boolean `testBit`. -/
theorem nbit_eq_testBit (n j : Nat) : nbit n j = 1 ↔ n.testBit j = true := by
  unfold nbit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  constructor
  · intro h; rw [h]; rfl
  · intro h; rw [decide_eq_true_eq] at h; exact h

/-- The range-and value is bounded above by the left endpoint. -/
theorem rbandN_le_left (a b : Nat) (hab : a ≤ b) : rbandN a b 0 ≤ a := by
  apply Nat.le_of_testBit
  intro j hj
  rw [← nbit_eq_testBit] at hj ⊢
  rw [rbandN_char a b hab j] at hj
  exact hj a le_rfl hab

/-- `nbit` is bounded by `1`. -/
theorem nbit_le_one (n j : Nat) : nbit n j ≤ 1 := by
  unfold nbit; omega

theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      body x >>= fun r =>
        match r with
          | ControlFlow.cont x' => Aeneas.Std.loop body x'
          | ControlFlow.done x => ok x := by
    rw [loop.eq_1]
    rfl

/-- Evaluation of the scalar arithmetic right-shift by one, for a nonnegative I64. -/
theorem eval_shift_right_one (l : Std.I64) (hl : 0 ≤ l.val) :
    (l >>> 1#i32 : Result (Std.IScalar Std.IScalarTy.I64))
      = ok ⟨l.val.toNat >>> 1, by
          have hlt : l.val.toNat < 2 ^ Std.IScalarTy.I64.numBits := by
            have h1 : l.bv.toNat < 2 ^ Std.IScalarTy.I64.numBits := l.bv.isLt
            have h2 : l.bv.toNat = l.val.toNat := by
              simp only [Aeneas.Std.IScalar.val]
              exact (BitVec.toNat_toInt_of_msb l.bv (by
                rw [← BitVec.zero_sle_iff_msb_eq_false, BitVec.sle_iff_toInt_le]
                simpa using hl)).symm
            rw [← h2]; exact h1
          have hle : l.val.toNat >>> 1 ≤ l.val.toNat := Nat.shiftRight_le _ _
          omega⟩ := by
  show (l.shiftRight_IScalar (⟨1, by norm_num⟩ : Std.IScalar Std.IScalarTy.I32)) = _
  unfold Aeneas.Std.IScalar.shiftRight_IScalar Aeneas.Std.IScalar.shiftRight
  have hval : ((⟨1, by norm_num⟩ : Std.IScalar Std.IScalarTy.I32)).toNat = 1 := rfl
  have hcoe : ((⟨1, by norm_num⟩ : Std.IScalar Std.IScalarTy.I32) : ℤ) = 1 := rfl
  simp only [ge_iff_le, hval, hcoe]
  have h1 : (0:ℤ) ≤ (1:ℤ) := by norm_num
  rw [if_pos h1, if_pos (by show (1:ℕ) < Std.IScalarTy.I64.numBits; decide)]
  -- now goal: ok (l.bv.sshiftRight 1#iscalar) = ok ⟨l.val.toNat >>> 1, _⟩
  congr 1
  -- value equality via BitVec.toNat_sshiftRight, msb = false for nonneg
  have hmsb : l.bv.msb = false := by
    rw [← BitVec.zero_sle_iff_msb_eq_false, BitVec.sle_iff_toInt_le]
    simpa using hl
  have htoNat : l.bv.toNat = l.val.toNat := by
    simp only [Aeneas.Std.IScalar.val]
    exact (BitVec.toNat_toInt_of_msb l.bv hmsb).symm
  have hlt : l.val.toNat < 2 ^ Std.IScalarTy.I64.numBits := by
    have h2 : l.bv.toNat = l.val.toNat := by
      simp only [Aeneas.Std.IScalar.val]
      exact (BitVec.toNat_toInt_of_msb l.bv hmsb).symm
    rw [← h2]; exact l.bv.isLt
  have heq : (l.bv.sshiftRight (1 : ℕ)).toNat
      = ((⟨l.val.toNat >>> 1, by
            have hle : l.val.toNat >>> 1 ≤ l.val.toNat := Nat.shiftRight_le _ _
            omega⟩ : BitVec Std.IScalarTy.I64.numBits)).toNat := by
    rw [BitVec.toNat_sshiftRight, if_neg (by rw [hmsb]; simp), htoNat]
    rfl
  congr 1
  exact BitVec.toNat_injective heq

/-- Evaluation of the scalar addition of one, for an I64 within range. -/
theorem eval_add_one (shift : Std.I64) (hpos : 0 ≤ shift.val)
    (hlt : shift.val + 1 < 2 ^ 63) :
    (shift + 1#i64 : Result (Std.IScalar Std.IScalarTy.I64))
      = ok ⟨shift.val.toNat + 1, by
          have hlt2 : shift.val + 1 < 2 ^ 64 := by
            have : (2:ℤ) ^ 63 ≤ 2 ^ 64 := by
              apply pow_le_pow_right₀ (by norm_num); norm_num
            omega
          have : shift.val.toNat + 1 < 2 ^ Std.IScalarTy.I64.numBits := by
            have hnum : Std.IScalarTy.I64.numBits = 64 := rfl
            rw [hnum]; omega
          exact this⟩ := by
  show (Aeneas.Std.IScalar.add shift (1#i64)) = _
  show Aeneas.Std.IScalar.tryMk Std.IScalarTy.I64 (shift.val + 1) = _
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hbound : Aeneas.Std.IScalar.check_bounds Std.IScalarTy.I64 (shift.val + 1) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    have : (-2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ shift.val + 1
        ∧ shift.val + 1 < 2 ^ (Std.IScalarTy.I64.numBits - 1)) := by
      constructor
      · have : (0:ℤ) ≤ shift.val + 1 := by omega
        have hneg : (-2 ^ (Std.IScalarTy.I64.numBits - 1) : ℤ) ≤ 0 := by
          have : (0:ℤ) ≤ 2 ^ (Std.IScalarTy.I64.numBits - 1) := by positivity
          omega
        omega
      · show shift.val + 1 < 2 ^ (Std.IScalarTy.I64.numBits - 1)
        have : Std.IScalarTy.I64.numBits - 1 = 63 := rfl
        rw [this]; exact hlt
    simp only [decide_eq_true_eq]
    exact this
  rw [dif_pos hbound]
  show ok (Aeneas.Std.IScalar.ofIntCore (shift.val + 1) _) = _
  congr 1
  -- goal: ofIntCore (shift.val+1) _ = { toFin := ⟨shift.val.toNat+1, _⟩ }
  have hnum : Std.IScalarTy.I64.numBits = 64 := rfl
  have hlt2 : shift.val + 1 < 2 ^ 64 := by
    have : (2:ℤ) ^ 63 ≤ 2 ^ 64 := by
      apply pow_le_pow_right₀ (by norm_num); norm_num
    omega
  have hmod : (shift.val + 1) % 2 ^ Std.IScalarTy.I64.numBits = shift.val + 1 := by
    rw [hnum]
    exact Int.emod_eq_of_lt (by omega) hlt2
  have hval : ((shift.val + 1) % 2 ^ Std.IScalarTy.I64.numBits).toNat = shift.val.toNat + 1 := by
    rw [hmod]
    omega
  dsimp only [Aeneas.Std.IScalar.ofIntCore]
  apply (Aeneas.Std.IScalar.mk.injEq _ _).mpr
  apply BitVec.toNat_injective
  exact hval

theorem i64_shiftLeft_val (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x <<< y = ((x.toNat <<< y.toNat : Nat) : ℤ) := by
  conv_lhs => rw [← Int.toNat_of_nonneg hx, ← Int.toNat_of_nonneg hy]
  rw [Int.shiftLeft_natCast]

/-- For a nonnegative I64, its `toNat` equals the underlying `BitVec.toNat`. -/
theorem i64_toNat_eq_bv_toNat (x : Std.I64) (hx : 0 ≤ x.val) :
    x.val.toNat = x.bv.toNat := by
  have hmsb : x.bv.msb = false := by
    rw [← BitVec.zero_sle_iff_msb_eq_false, BitVec.sle_iff_toInt_le]
    simpa using hx
  simp only [Aeneas.Std.IScalar.val]
  exact BitVec.toNat_toInt_of_msb x.bv hmsb

/-- A nonnegative I64 fits in `numBits` bits. -/
theorem i64_lt_two_pow_numBits (x : Std.I64) (hx : 0 ≤ x.val) :
    x.val.toNat < 2 ^ Std.IScalarTy.I64.numBits := by
  have heq : x.val.toNat = x.bv.toNat := i64_toNat_eq_bv_toNat x hx
  rw [heq]; exact x.bv.isLt

/-- A nonnegative I64 fits in 63 bits. -/
theorem i64_lt_two_pow_sixty_three (x : Std.I64) (hx : 0 ≤ x.val) :
    x.val < 2 ^ 63 := by
  have hmsb : x.bv.msb = false := by
    rw [← BitVec.zero_sle_iff_msb_eq_false, BitVec.sle_iff_toInt_le]
    simpa using hx
  have hnum : Std.IScalarTy.I64.numBits - 1 = 63 := rfl
  have key : x.bv.msb = decide (x.bv.toNat ≥ 2 ^ (Std.IScalarTy.I64.numBits - 1)) :=
    BitVec.msb_eq_toNat
  rw [hnum] at key
  rw [hmsb] at key
  have hlt : ¬ (x.bv.toNat ≥ 2 ^ 63) := by simpa using key
  have heq : x.val.toNat = x.bv.toNat := i64_toNat_eq_bv_toNat x hx
  have hcast : x.val = (x.val.toNat : ℤ) := (Int.toNat_of_nonneg hx).symm
  omega

/-- The `toNat` of the underlying value of a constructed I64. -/
theorem i64_val_toNat_mk (v : Nat) (h : v < 2 ^ Std.IScalarTy.I64.numBits)
    (h63 : v < 2 ^ 63) :
    ((⟨v, h⟩ : Std.I64)).val.toNat = v := by
  show ((⟨v, h⟩ : Std.I64).bv.toInt).toNat = v
  have hvtn : ((⟨v, h⟩ : Std.I64).bv).toNat = v := rfl
  have hmsb : (⟨v, h⟩ : Std.I64).bv.msb = false := by
    rw [BitVec.msb_eq_toNat, hvtn]
    have hnum : Std.IScalarTy.I64.numBits - 1 = 63 := rfl
    rw [hnum]
    simp only [decide_eq_false_iff_not]
    exact fun hge => by omega
  rw [BitVec.toNat_toInt_of_msb _ hmsb]
  rfl

theorem i64_val_mk (v : Nat) (h : v < 2 ^ Std.IScalarTy.I64.numBits)
    (h63 : v < 2 ^ 63) :
    ((⟨v, h⟩ : Std.I64)).val = (v : ℤ) := by
  have hnat : ((⟨v, h⟩ : Std.I64)).val.toNat = v := i64_val_toNat_mk v h h63
  have hvtn : ((⟨v, h⟩ : Std.I64).bv).toNat = v := rfl
  have hmsb : ((⟨v, h⟩ : Std.I64).bv).msb = false := by
    rw [BitVec.msb_eq_toNat, hvtn]
    have hnum : Std.IScalarTy.I64.numBits - 1 = 63 := rfl
    rw [hnum]
    simp only [decide_eq_false_iff_not]
    exact fun hge => by omega
  have hnn : (0:ℤ) ≤ ((⟨v, h⟩ : Std.I64)).val :=
    BitVec.toInt_nonneg_of_msb_false hmsb
  have := Int.toNat_of_nonneg hnn
  rw [hnat] at this
  exact this.symm

/-- The value of the IScalar left-shift equals the integer left-shift of the values. -/
theorem i64_shiftLeft_val2 (a s : Std.I64) (ha : 0 ≤ a.val) (hs : 0 ≤ s.val)
    (hs_bd : s.val.toNat < 64)
    (hov : a.val.toNat <<< s.val.toNat < 2 ^ 63)
    (v : Std.I64) (hv : (a <<< s : Result (Std.IScalar Std.IScalarTy.I64)) = ok v) :
    v.val = a.val <<< s.val := by
  have hnum : Std.IScalarTy.I64.numBits = 64 := rfl
  -- reduce `a <<< s` to the BitVec shift result
  have hdef : (a <<< s : Result (Std.IScalar Std.IScalarTy.I64))
      = Aeneas.Std.IScalar.shiftLeft_IScalar a s := rfl
  rw [hdef] at hv
  unfold Aeneas.Std.IScalar.shiftLeft_IScalar at hv
  rw [if_pos hs] at hv
  -- now hv : ok (a.shiftLeft s.val.toNat) = ok v
  rw [show (a.shiftLeft s.val.toNat : Result (Std.IScalar Std.IScalarTy.I64))
        = Aeneas.Std.IScalar.shiftLeft a s.val.toNat from rfl] at hv
  unfold Aeneas.Std.IScalar.shiftLeft at hv
  rw [if_pos (by rw [hnum]; exact hs_bd)] at hv
  -- hv : ok (IScalar.mk (a.bv.shiftLeft s.val.toNat)) = ok v
  set w : BitVec 64 := a.bv.shiftLeft (s.val.toNat : ℕ) with hw
  have hvval : v = Aeneas.Std.IScalar.mk (ty := Std.IScalarTy.I64) w :=
    ((Result.ok.injEq).mp hv).symm
  -- compute the value
  have hvval2 : v.val = w.toInt := by
    rw [hvval]; rfl
  -- the underlying nat equals the integer-shifted nat (no truncation, no overflow)
  have haflt : a.val.toNat = a.bv.toNat := i64_toNat_eq_bv_toNat a ha
  have heq : w.toNat = (a.bv.toNat <<< s.val.toNat) % 2 ^ 64 := BitVec.toNat_shiftLeft
  have hov' : a.bv.toNat <<< s.val.toNat < 2 ^ 63 := by rw [← haflt]; exact hov
  have hwtn : w.toNat = a.val.toNat <<< s.val.toNat := by
    have hlt64 : a.bv.toNat <<< s.val.toNat < 2 ^ 64 := by
      have : (2:ℕ) ^ 63 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega
    rw [heq, Nat.mod_eq_of_lt hlt64, haflt]
  -- msb = false since the value fits in 63 bits
  have hmsb : w.msb = false := by
    rw [BitVec.msb_eq_toNat]
    simp only [decide_eq_false_iff_not]
    rw [hwtn]
    omega
  have hnn : (0:ℤ) ≤ w.toInt := BitVec.toInt_nonneg_of_msb_false hmsb
  -- now relate to integer shift
  rw [hvval2, i64_shiftLeft_val a.val s.val ha hs]
  -- both sides equal to the same natural number cast
  have hwtnZ : (w.toNat : ℤ) = ((a.val.toNat <<< s.val.toNat : Nat) : ℤ) := by
    exact_mod_cast hwtn
  have hZ1 : (w.toInt.toNat : ℤ) = w.toInt := Int.toNat_of_nonneg hnn
  have hwnat : w.toInt.toNat = w.toNat := BitVec.toNat_toInt_of_msb w hmsb
  rw [hwnat] at hZ1
  omega

/-- Evaluation of the range-and loop, for nonnegative endpoints. -/
theorem loop_eval (l r shift : Std.I64)
    (hl : 0 ≤ l.val) (hr : 0 ≤ r.val) (hlr : l.val ≤ r.val) (hshift : 0 ≤ shift.val)
    (hshiftbd : shift.val < 2 ^ 62)
    (hr_lt : r.val.toNat < 2 ^ (64 - shift.val.toNat))
    (hr_bd : r.val.toNat < 2 ^ (63 - shift.val.toNat))
    (hshift_le : shift.val.toNat ≤ 63) :
    ∃ a s : Std.I64, range_bitwise_and_loop l r shift = ok (a, s) ∧
      0 ≤ a.val ∧ 0 ≤ s.val ∧ s.val.toNat < 64 ∧
      a.val <<< s.val = rbandN l.val.toNat r.val.toNat shift.val.toNat := by
  -- strong induction on l.val.toNat + r.val.toNat
  generalize hmeas : l.val.toNat + r.val.toNat = m
  induction m using Nat.strong_induction_on generalizing l r shift with
  | _ n ih =>
    by_cases hlt : l < r
    · -- recursive case: l < r, so the loop continues
      have hltval : l.val < r.val := by simpa using hlt
      have hltNat : l.val.toNat < r.val.toNat := by omega
      have hr_pos : 0 < r.val.toNat := by omega
      -- since r > 0, the exponent 64 - shift.val is ≥ 1, so shift.val ≤ 63
      have hshift_le63 : shift.val.toNat ≤ 63 := by
        by_contra hcon
        push_neg at hcon
        -- shift.val.toNat ≥ 64 means 64 - shift.val.toNat = 0, so 2^0 = 1, contradicting r ≥ 1
        have h0 : 64 - shift.val.toNat = 0 := by omega
        rw [h0] at hr_lt
        simp at hr_lt
        omega
      -- shift1 stays below 2^62
      have hs1bound2 : shift.val.toNat + 1 < 2 ^ 62 := by
        have hcast : shift.val = (shift.val.toNat : ℤ) := (Int.toNat_of_nonneg hshift).symm
        omega
      -- the loop body evaluates, shifting right both endpoints and incrementing shift
      have hshiftlt : shift.val + 1 < 2 ^ 63 := by
        have hbig : (2:ℤ) ^ 62 < 2 ^ 63 := by
          apply pow_lt_pow_right₀ (by norm_num); norm_num
        omega
      -- measure decreases
      have hmeasure : (l.val.toNat >>> 1) + (r.val.toNat >>> 1) < n := by
        have hdiv : r.val.toNat >>> 1 = r.val.toNat / 2 := Nat.shiftRight_eq_div_pow _ 1
        have h1 : r.val.toNat >>> 1 < r.val.toNat := by
          rw [hdiv]
          exact Nat.div_lt_self hr_pos (by norm_num)
        have h2 : l.val.toNat >>> 1 ≤ l.val.toNat := Nat.shiftRight_le _ _
        have hsum : l.val.toNat + r.val.toNat = n := hmeas
        omega
      -- the three scalar operations evaluate to ok
      have hsr := eval_shift_right_one l hl
      have hrr := eval_shift_right_one r hr
      have hadd := eval_add_one shift hshift hshiftlt
      -- bounds for the halved / incremented values
      have hnumbits : Std.IScalarTy.I64.numBits = 64 := rfl
      have hl1bound : l.val.toNat >>> 1 < 2 ^ Std.IScalarTy.I64.numBits := by
        have hub : l.val.toNat < 2 ^ 63 := by
          have := i64_lt_two_pow_sixty_three l hl
          omega
        have hle : l.val.toNat >>> 1 ≤ l.val.toNat := Nat.shiftRight_le _ _
        rw [hnumbits]; omega
      have hr1bound : r.val.toNat >>> 1 < 2 ^ Std.IScalarTy.I64.numBits := by
        have hub : r.val.toNat < 2 ^ 63 := by
          have := i64_lt_two_pow_sixty_three r hr
          omega
        have hle : r.val.toNat >>> 1 ≤ r.val.toNat := Nat.shiftRight_le _ _
        rw [hnumbits]; omega
      have hs1bound : shift.val.toNat + 1 < 2 ^ Std.IScalarTy.I64.numBits := by
        have hub : shift.val.toNat < 2 ^ 62 := by
          have := i64_lt_two_pow_sixty_three shift hshift
          have hcast : shift.val = (shift.val.toNat : ℤ) := (Int.toNat_of_nonneg hshift).symm
          omega
        rw [hnumbits]; omega
      -- strict bounds below 2^63 (needed for nonneg value lemmas)
      have hl1u63 : l.val.toNat < 2 ^ 63 := by
        have := i64_lt_two_pow_sixty_three l hl; omega
      have hr1u63 : r.val.toNat < 2 ^ 63 := by
        have := i64_lt_two_pow_sixty_three r hr; omega
      have hl1bound63 : l.val.toNat >>> 1 < 2 ^ 63 := by
        have hle : l.val.toNat >>> 1 ≤ l.val.toNat := Nat.shiftRight_le _ _
        omega
      have hr1bound63 : r.val.toNat >>> 1 < 2 ^ 63 := by
        have hle : r.val.toNat >>> 1 ≤ r.val.toNat := Nat.shiftRight_le _ _
        omega
      have hs1bound63 : shift.val.toNat + 1 < 2 ^ 63 := by omega
      -- the halved endpoints as I64 values
      set l1 : Std.I64 := ⟨l.val.toNat >>> 1, hl1bound⟩ with hl1def
      set r1 : Std.I64 := ⟨r.val.toNat >>> 1, hr1bound⟩ with hr1def
      set shift1 : Std.I64 := ⟨shift.val.toNat + 1, hs1bound⟩ with hshift1def
      -- the exponential bound carried into the recursive call
      have hr1_lt : r1.val.toNat < 2 ^ (64 - shift1.val.toNat) := by
        rw [hr1def, hshift1def, i64_val_toNat_mk _ hr1bound hr1bound63,
          i64_val_toNat_mk _ hs1bound hs1bound63]
        -- r1.val.toNat = r.val.toNat >>> 1, shift1.val.toNat = shift.val.toNat + 1
        have hexp : 64 - (shift.val.toNat + 1) = (64 - shift.val.toNat) - 1 := by omega
        rw [hexp]
        have hpow : 2 ^ (64 - shift.val.toNat) = 2 * 2 ^ ((64 - shift.val.toNat) - 1) := by
          conv_lhs => rw [show 64 - shift.val.toNat = ((64 - shift.val.toNat) - 1) + 1 from by omega]
          rw [pow_succ]; ring
        rw [hpow] at hr_lt
        have hdiv : r.val.toNat >>> 1 = r.val.toNat / 2 := Nat.shiftRight_eq_div_pow _ 1
        rw [hdiv]
        omega
      -- recursive hypothesis applied to the halved endpoints
      have hl1val : (0:ℤ) ≤ l1.val := by
        rw [hl1def, i64_val_mk _ hl1bound hl1bound63]; positivity
      have hr1val : (0:ℤ) ≤ r1.val := by
        rw [hr1def, i64_val_mk _ hr1bound hr1bound63]; positivity
      have hs1val : (0:ℤ) ≤ shift1.val := by
        rw [hshift1def, i64_val_mk _ hs1bound hs1bound63]; positivity
      have hlr1 : l1.val ≤ r1.val := by
        rw [hl1def, hr1def, i64_val_mk _ hl1bound hl1bound63,
          i64_val_mk _ hr1bound hr1bound63]
        have : l.val.toNat >>> 1 ≤ r.val.toNat >>> 1 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          exact Nat.div_le_div_right (by omega)
        exact_mod_cast this
      have hs1bd : shift1.val < 2 ^ 62 := by
        rw [hshift1def, i64_val_mk _ hs1bound hs1bound63]
        have hcast : shift.val = (shift.val.toNat : ℤ) := (Int.toNat_of_nonneg hshift).symm
        omega
      have hmeq : l1.val.toNat + r1.val.toNat = (l.val.toNat >>> 1) + (r.val.toNat >>> 1) := by
        rw [hl1def, hr1def, i64_val_toNat_mk _ hl1bound hl1bound63,
          i64_val_toNat_mk _ hr1bound hr1bound63]
      -- in the recursive case shift ≤ 62, so shift1 ≤ 63
      have hshift_le62 : shift.val.toNat ≤ 62 := by
        by_contra hcon
        push_neg at hcon
        -- shift = 63: then 63 - shift = 0, so r < 2^0 = 1, hence r = 0, hence l = r = 0
        have h63 : shift.val.toNat = 63 := by omega
        rw [h63] at hr_bd
        simp at hr_bd
        -- r.val.toNat = 0, so r.val = 0; l.val ≤ r.val and l.val ≥ 0 give l = r
        have hr0 : r.val.toNat = 0 := by omega
        have hlr' : l.val.toNat = 0 := by omega
        have hltval' : l.val.toNat < r.val.toNat := by omega
        omega
      have hs1_le : shift1.val.toNat ≤ 63 := by
        rw [hshift1def, i64_val_mk _ hs1bound hs1bound63]
        have hcast : shift.val = (shift.val.toNat : ℤ) := (Int.toNat_of_nonneg hshift).symm
        omega
      -- tight bound for the recursive call
      have hr1_bd : r1.val.toNat < 2 ^ (63 - shift1.val.toNat) := by
        rw [hr1def, hshift1def, i64_val_toNat_mk _ hr1bound hr1bound63,
          i64_val_toNat_mk _ hs1bound hs1bound63]
        have hexp : 63 - (shift.val.toNat + 1) = (63 - shift.val.toNat) - 1 := by omega
        rw [hexp]
        have hpow : 2 ^ (63 - shift.val.toNat) = 2 * 2 ^ ((63 - shift.val.toNat) - 1) := by
          conv_lhs => rw [show 63 - shift.val.toNat = ((63 - shift.val.toNat) - 1) + 1 from by omega]
          rw [pow_succ]; ring
        rw [hpow] at hr_bd
        have hdiv : r.val.toNat >>> 1 = r.val.toNat / 2 := Nat.shiftRight_eq_div_pow _ 1
        rw [hdiv]
        omega
      have hih := ih ((l.val.toNat >>> 1) + (r.val.toNat >>> 1)) hmeasure
        l1 r1 shift1 hl1val hr1val hlr1 hs1val hs1bd hr1_lt hr1_bd hs1_le hmeq
      -- unfold one iteration of the loop
      obtain ⟨a, s, hloop, ha_nn, hs_nn, hs_bd, hval⟩ := hih
      refine ⟨a, s, ?_, ?_, ?_, hs_bd, ?_⟩
      · -- the loop reduces to the recursive call
        show range_bitwise_and_loop l r shift = ok (a, s)
        have hbody : range_bitwise_and_loop.body l r shift
            = ok (ControlFlow.cont (l1, r1, shift1)) := by
          unfold range_bitwise_and_loop.body
          rw [if_pos hlt, hsr, hrr, hadd]
          simp only [bind_ok]
        have key : range_bitwise_and_loop l r shift
            = range_bitwise_and_loop l1 r1 shift1 := by
          unfold range_bitwise_and_loop
          rw [loop_unfold]
          show (range_bitwise_and_loop.body l r shift) >>= _ = _
          rw [hbody]; simp
        rw [key]
        exact hloop
      · exact ha_nn
      · exact hs_nn
      · -- value equation
        rw [rbandN_eq, if_neg (by omega : l.val.toNat ≠ r.val.toNat)]
        rw [hval, hl1def, hr1def, hshift1def,
          i64_val_toNat_mk _ hl1bound hl1bound63,
          i64_val_toNat_mk _ hr1bound hr1bound63,
          i64_val_toNat_mk _ hs1bound hs1bound63]
    · -- base case: l = r
      have heq : l.val = r.val := by
        have : ¬ (l.val < r.val) := by simpa using hlt
        omega
      have htoNat : l.val.toNat = r.val.toNat := by rw [heq]
      refine ⟨l, shift, ?_, ?_, ?_, ?_, ?_⟩
      · -- loop terminates immediately
        unfold range_bitwise_and_loop
        rw [loop_unfold]
        show (range_bitwise_and_loop.body l r shift) >>= _ = _
        unfold range_bitwise_and_loop.body
        rw [if_neg hlt]
        simp
      · exact hl
      · exact hshift
      · -- shift bound
        omega
      · -- value equation
        rw [rbandN_eq, if_pos htoNat]
        exact i64_shiftLeft_val l.val shift.val hl hshift

/-- The value returned by `range_bitwise_and` is the range-and of the endpoints. -/
theorem range_bitwise_and_value (left right : Std.I64)
    (h_left : 0 ≤ left.val) (h_right : 0 ≤ right.val) (hlr : left.val ≤ right.val)
    (h_res : range_bitwise_and left right = ok right_result) :
    right_result.val = rbandN left.val.toNat right.val.toNat 0 := by
  -- apply the loop evaluation at shift = 0
  have hzero : (0#i64 : Std.I64).val = 0 := rfl
  have hzero_nn : (0 : ℤ) ≤ (0#i64 : Std.I64).val := by rw [hzero]
  have hshiftbd : (0#i64 : Std.I64).val < 2 ^ 62 := by
    show (0 : ℤ) < 2 ^ 62; positivity
  have hr_lt : right.val.toNat < 2 ^ (64 - (0#i64 : Std.I64).val.toNat) := by
    show right.val.toNat < 2 ^ 64
    have := i64_lt_two_pow_numBits right h_right
    have hnum : Std.IScalarTy.I64.numBits = 64 := rfl
    rw [hnum] at this; omega
  have hr_bd : right.val.toNat < 2 ^ (63 - (0#i64 : Std.I64).val.toNat) := by
    show right.val.toNat < 2 ^ 63
    have := i64_lt_two_pow_sixty_three right h_right
    omega
  have hshift_le : (0#i64 : Std.I64).val.toNat ≤ 63 := by
    show (0 : ℕ) ≤ 63; exact Nat.zero_le _
  obtain ⟨a, s, hloop, ha_nn, hs_nn, hs_bd, hval⟩ :=
    loop_eval left right (0#i64) h_left h_right hlr hzero_nn hshiftbd hr_lt hr_bd hshift_le
  -- unfold the outer bind in range_bitwise_and: it reduces to `a <<< s`
  have hres' : range_bitwise_and left right = (a <<< s : Result (Std.IScalar Std.IScalarTy.I64)) := by
    unfold range_bitwise_and
    rw [hloop]
    simp
  rw [hres'] at h_res
  -- derive the overflow hypothesis from `hval` (the result fits in 64 bits)
  have hov : a.val.toNat <<< s.val.toNat < 2 ^ 63 := by
    have hsl := i64_shiftLeft_val a.val s.val ha_nn hs_nn
    -- hsl : a.val <<< s.val = ((a.val.toNat <<< s.val.toNat : Nat) : ℤ)
    rw [hsl] at hval
    -- hval : (↑(a.val.toNat <<< s.val.toNat) : ℤ) = rbandN L R 0
    have hrb : rbandN left.val.toNat right.val.toNat 0 < 2 ^ 63 := by
      have hubI : left.val < 2 ^ 63 := i64_lt_two_pow_sixty_three left h_left
      have hub : left.val.toNat < 2 ^ 63 := by
        have h := Int.toNat_of_nonneg h_left
        omega
      have hlrN : left.val.toNat ≤ right.val.toNat := by omega
      have hle : rbandN left.val.toNat right.val.toNat 0 ≤ left.val.toNat :=
        rbandN_le_left left.val.toNat right.val.toNat hlrN
      exact lt_of_le_of_lt hle hub
    have : ((a.val.toNat <<< s.val.toNat : Nat) : ℤ) = (rbandN left.val.toNat right.val.toNat 0 : ℤ) := hval
    have hnat : a.val.toNat <<< s.val.toNat = rbandN left.val.toNat right.val.toNat 0 := by
      exact_mod_cast this
    rw [hnat]; exact hrb
  have hval2 := i64_shiftLeft_val2 a s ha_nn hs_nn hs_bd hov right_result h_res
  -- hval gives a.val <<< s.val = rbandN L R 0 (shift.toNat = 0)
  have hsnat : (0#i64 : Std.I64).val.toNat = 0 := rfl
  rw [hsnat] at hval
  rw [hval2, hval]

/-- Bitwise land of natural-number casts equals the cast of the natural land. -/
theorem int_land_natCast (B C : Nat) :
    Int.land (↑B : ℤ) (↑C : ℤ) = (↑(B &&& C) : ℤ) := by
  rw [Int.land.eq_def]

end Dev.RBandChar

end -- Aegis.RangeBitwiseAnd.RBandChar

/-!
# Specifications of `Aegis.RangeBitwiseAnd.range_bitwise_and`

LeetCode problem `bitwise-and-of-numbers-range`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.RangeBitwiseAnd

open Aegis.RangeBitwiseAnd (range_bitwise_and)

open ControlFlow in
#print loop

example (a b shift : Std.I64) : True := by
  trivial

-- probe monotone
#check @Lean.Order.fix_eq

def bit (b : Nat) (y : Int) : Int := (y / (2 : Int) ^ b) % 2

def IsBitwiseAndOfRange (l r v : Int) : Prop :=
  ∀ b : Nat, bit b v = 1 ↔ ∀ x : Int, l ≤ x → x ≤ r → bit b x = 1

/-- Whenever the function returns a result r, r is the unique non-negative integer such that, for every integer b >= 0, bit_b(r) = 1 if and only if bit_b(x) = 1 for every integer x with left <= x <= right, where bit_b(y) = (y div 2^b) mod 2 for y >= 0. Equivalently, r is the bitwise AND of all integers in the inclusive range [left, right].
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_1 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) :
    0 ≤ r.val ∧ IsBitwiseAndOfRange left.val right.val r.val ∧
      ∀ v : Int, 0 ≤ v → IsBitwiseAndOfRange left.val right.val v → v = r.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r), 0 ≤ r.val ∧ IsBitwiseAndOfRange left.val right.val r.val ∧
      ∀ v : Int, 0 ≤ v → IsBitwiseAndOfRange left.val right.val v → v = r.val) := by
  sorry

/-- For every pair (left, right) satisfying the preconditions, the function returns a result r; it does not fail, panic, or overflow.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_2 (left right : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647) :
    ∃ r : Std.I64, range_bitwise_and left right = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (left right : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647), ∃ r : Std.I64, range_bitwise_and left right = ok r) := by
  sorry

/-- Whenever the function returns a result r, 0 <= r <= left, and therefore r <= right.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_3 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) :
    0 ≤ r.val ∧ r.val ≤ left.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r), 0 ≤ r.val ∧ r.val ≤ left.val) := by
  sorry

/-- Whenever the function returns a result r and left = right, r = left.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_4 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (h_eq : left = right) :
    r = left := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (h_eq : left = right), r = left) := by
  sorry

/-- Whenever the function returns a result r and there exists an integer k >= 0 such that left = 2^k and right < 2^(k+1), then r = left.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_5 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (k : Nat)
    (h_pow : left.val = (2 : Int) ^ k) (h_lt : right.val < (2 : Int) ^ (k + 1)) :
    r = left := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (k : Nat)
    (h_pow : left.val = (2 : Int) ^ k) (h_lt : right.val < (2 : Int) ^ (k + 1)), r = left) := by
  sorry

/-- Whenever the function returns a result r, there exists an integer k >= 0 such that r = (left div 2^k) * 2^k; that is, r is obtained from left by clearing all bits below some bit position.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_6 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) :
    ∃ k : Nat, r.val = (left.val / (2 : Int) ^ k) * (2 : Int) ^ k := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r), ∃ k : Nat, r.val = (left.val / (2 : Int) ^ k) * (2 : Int) ^ k) := by
  sorry

/-- Whenever the function returns a result r, r is a bitwise subset of both endpoints: (r bitwise AND left) = r and (r bitwise AND right) = r.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_7 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) :
    Int.land r.val left.val = r.val ∧ Int.land r.val right.val = r.val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r), Int.land r.val left.val = r.val ∧ Int.land r.val right.val = r.val) := by
  sorry

/-- Whenever the function returns a result r and left < right, let h be the largest bit position at which left and right differ, i.e. bit_h(left) != bit_h(right) and bit_b(left) = bit_b(right) for every b > h, where bit_b(y) = (y div 2^b) mod 2. Then bit_b(r) = bit_b(left) for every b > h, and bit_b(r) = 0 for every b <= h.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_8 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (h_lt : left.val < right.val) (h : Nat)
    (h_diff : bit h left.val ≠ bit h right.val)
    (h_max : ∀ b : Nat, h < b → bit b left.val = bit b right.val) :
    (∀ b : Nat, h < b → bit b r.val = bit b left.val) ∧
      ∀ b : Nat, b ≤ h → bit b r.val = 0 := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (h_lt : left.val < right.val) (h : Nat)
    (h_diff : bit h left.val ≠ bit h right.val)
    (h_max : ∀ b : Nat, h < b → bit b left.val = bit b right.val), (∀ b : Nat, h < b → bit b r.val = bit b left.val) ∧
      ∀ b : Nat, b ≤ h → bit b r.val = 0) := by
  sorry

/-- For every integer m with left <= m < right, whenever the function returns r on (left, right), r1 on (left, m), and r2 on (m+1, right), it holds that r = r1 bitwise AND r2.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_9 (left right m m1 r r1 r2 : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_m_left : left.val ≤ m.val) (h_m_right : m.val < right.val)
    (h_m1 : m1.val = m.val + 1)
    (h_res : range_bitwise_and left right = ok r)
    (h_res1 : range_bitwise_and left m = ok r1)
    (h_res2 : range_bitwise_and m1 right = ok r2) :
    r.val = Int.land r1.val r2.val := by
  -- nonnegativity of endpoints
  have hLnn : (0:ℤ) ≤ left.val := h_left
  have hMnn : (0:ℤ) ≤ m.val := le_trans h_left h_m_left
  have hRnn : (0:ℤ) ≤ right.val := le_trans h_left h_order
  have hM1nn : (0:ℤ) ≤ m1.val := by rw [h_m1]; omega
  have hM1R : m1.val ≤ right.val := by rw [h_m1]; omega
  -- value characterisations: each result is the range-and of its sub-range
  have hvR : r.val = (↑(Dev.RBandChar.rbandN left.val.toNat right.val.toNat 0) : ℤ) :=
    Dev.RBandChar.range_bitwise_and_value left right hLnn hRnn h_order h_res
  have hvR1 : r1.val = (↑(Dev.RBandChar.rbandN left.val.toNat m.val.toNat 0) : ℤ) :=
    Dev.RBandChar.range_bitwise_and_value left m hLnn hMnn h_m_left h_res1
  have hvR2 : r2.val = (↑(Dev.RBandChar.rbandN m1.val.toNat right.val.toNat 0) : ℤ) :=
    Dev.RBandChar.range_bitwise_and_value m1 right hM1nn hRnn hM1R h_res2
  -- abbreviations over ℕ
  set L := left.val.toNat with hLdef
  set R := right.val.toNat with hRdef
  set M := m.val.toNat with hMdef
  have hM1Nat : m1.val.toNat = M + 1 := by
    have hcast : m1.val = (M + 1 : ℕ) := by
      rw [h_m1]
      have : m.val = (M : ℤ) := by rw [hMdef]; exact (Int.toNat_of_nonneg hMnn).symm
      omega
    omega
  -- interval bounds over ℕ
  have hLM : L ≤ M := by
    rw [hLdef, hMdef]; omega
  have hMR : M + 1 ≤ R := by
    have hMR' : m.val.toNat < right.val.toNat := by omega
    rw [hMdef, hRdef]; omega
  have hLR : L ≤ R := le_trans hLM (Nat.le_of_succ_le hMR)
  -- interval-split logical helper
  have hsplit : ∀ j : Nat, (∀ x : Nat, L ≤ x → x ≤ R → Dev.RBandChar.nbit x j = 1)
      ↔ ((∀ x : Nat, L ≤ x → x ≤ M → Dev.RBandChar.nbit x j = 1)
          ∧ (∀ x : Nat, M + 1 ≤ x → x ≤ R → Dev.RBandChar.nbit x j = 1)) := by
    intro j
    constructor
    · intro h
      refine ⟨fun x hx1 hx2 => h x hx1 (by omega),
        fun x hx1 hx2 => h x (by omega) hx2⟩
    · rintro ⟨h1, h2⟩ x hxL hxR
      rcases Nat.lt_or_ge x (M + 1) with hx | hx
      · exact h1 x hxL (by omega)
      · exact h2 x (by omega) hxR
  -- reduce to a Nat equality
  have hgoalNat : Dev.RBandChar.rbandN L R 0
      = Dev.RBandChar.rbandN L M 0 &&& Dev.RBandChar.rbandN (M + 1) R 0 := by
    rw [Nat.eq_iff_testBit_eq]
    intro j
    -- convert the Bool equality to a Prop equivalence centred on `= true`
    rw [Bool.eq_iff_iff]
    -- LHS: testBit (rbandN L R 0) j ; RHS: (testBit (rbandN L M 0) j && testBit (rbandN (M+1) R 0) j)
    rw [Nat.testBit_land]
    rw [Bool.and_eq_true, ← Dev.RBandChar.nbit_eq_testBit (Dev.RBandChar.rbandN L M 0) j,
      ← Dev.RBandChar.nbit_eq_testBit (Dev.RBandChar.rbandN (M + 1) R 0) j]
    have hLHS : ((Dev.RBandChar.rbandN L R 0).testBit j = true)
        ↔ (Dev.RBandChar.nbit (Dev.RBandChar.rbandN L R 0) j = 1) := by
      rw [Dev.RBandChar.nbit_eq_testBit]
    rw [hLHS, Dev.RBandChar.rbandN_char L R hLR j,
      Dev.RBandChar.rbandN_char L M hLM j,
      Dev.RBandChar.rbandN_char (M + 1) R hMR j]
    exact hsplit j
  -- cast the Nat equality back to ℤ
  rw [hvR, hvR1, hvR2, hM1Nat]
  -- goal: ↑(rbandN L R 0) = Int.land ↑(rbandN L M 0) ↑(rbandN (M+1) R 0)
  have hland : Int.land (↑(Dev.RBandChar.rbandN L M 0) : ℤ)
      (↑(Dev.RBandChar.rbandN (M + 1) R 0) : ℤ)
      = (↑(Dev.RBandChar.rbandN L M 0 &&& Dev.RBandChar.rbandN (M + 1) R 0) : ℤ) :=
    Dev.RBandChar.int_land_natCast (Dev.RBandChar.rbandN L M 0) (Dev.RBandChar.rbandN (M + 1) R 0)
  rw [hland, hgoalNat]

theorem spec_9_neg :
    ¬ (∀ (left right m m1 r r1 r2 : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_m_left : left.val ≤ m.val) (h_m_right : m.val < right.val)
    (h_m1 : m1.val = m.val + 1)
    (h_res : range_bitwise_and left right = ok r)
    (h_res1 : range_bitwise_and left m = ok r1)
    (h_res2 : range_bitwise_and m1 right = ok r2), r.val = Int.land r1.val r2.val) := by
  sorry

/-- For all integers a and b with left <= a <= b <= right, whenever the function returns r on (left, right) and s on (a, b), it holds that (r bitwise AND s) = r; in particular r <= s.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_10 (left right a b r s : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_a : left.val ≤ a.val) (h_ab : a.val ≤ b.val) (h_b : b.val ≤ right.val)
    (h_res : range_bitwise_and left right = ok r)
    (h_res' : range_bitwise_and a b = ok s) :
    Int.land r.val s.val = r.val ∧ r.val ≤ s.val := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (left right a b r s : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_a : left.val ≤ a.val) (h_ab : a.val ≤ b.val) (h_b : b.val ≤ right.val)
    (h_res : range_bitwise_and left right = ok r)
    (h_res' : range_bitwise_and a b = ok s), Int.land r.val s.val = r.val ∧ r.val ≤ s.val) := by
  sorry

/-- Whenever the function returns a result r, for every bit position b >= 0, if bit_b(r) = 0 then there exists an integer x with left <= x <= right such that bit_b(x) = 0, where bit_b(y) = (y div 2^b) mod 2.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_11 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) :
    ∀ b : Nat, bit b r.val = 0 → ∃ x : Int, left.val ≤ x ∧ x ≤ right.val ∧ bit b x = 0 := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r), ∀ b : Nat, bit b r.val = 0 → ∃ x : Int, left.val ≤ x ∧ x ≤ right.val ∧ bit b x = 0) := by
  sorry

end AegisSpec.RangeBitwiseAnd
