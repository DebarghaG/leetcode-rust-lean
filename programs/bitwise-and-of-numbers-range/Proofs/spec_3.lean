import Aegis.RangeBitwiseAnd.Code.Funs
import Mathlib.Data.Int.Bitwise

/-
Proof of `spec_3` (bitwise-and-of-numbers-range).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.RangeBitwiseAnd.LoopChar

/-!
# Loop characterisation and value lemmas for `range_bitwise_and`

Reusable, library-shaped helper lemmas supporting the proof of the
specifications of `Aegis.RangeBitwiseAnd.range_bitwise_and`.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.RangeBitwiseAnd

/-- One unfolding step of `range_bitwise_and_loop`. -/
theorem range_bitwise_and_loop_step (l r shift : Std.I64) :
    range_bitwise_and_loop l r shift =
      (range_bitwise_and_loop.body l r shift) >>= (fun r1 =>
        match r1 with
          | ControlFlow.cont x => range_bitwise_and_loop x.1 x.2.1 x.2.2
          | ControlFlow.done x => ok x) := by
  conv_lhs => rw [range_bitwise_and_loop.eq_def]
  unfold Aeneas.Std.loop
  dsimp only
  congr 1
  funext r1
  cases r1 with
  | cont x => rfl
  | done x => rfl

/-- Evaluation of the loop body. -/
theorem range_bitwise_and_loop_body_eq (l r shift : Std.I64) :
    range_bitwise_and_loop.body l r shift =
      (if l < r then
        (l >>> 1#i32) >>= (fun l1 => (r >>> 1#i32) >>= (fun r1 =>
          (shift + 1#i64) >>= (fun shift1 => ok (ControlFlow.cont (l1, r1, shift1)))))
      else ok (ControlFlow.done (l, shift))) := by
  rw [range_bitwise_and_loop.body.eq_def]
  by_cases h : l < r
  · simp only [h, if_true]
    rfl
  · simp only [h, if_false]

/-- Value of a right-shift operation when the shift amount is valid. -/
theorem val_shiftRight (x : Std.I64) (s : Std.I64) (hs : 0 ≤ s.val) (hs64 : s.toNat < 64)
    (v : Std.I64) (hv : x >>> s = ok v) : v.val = x.val >>> s.toNat := by
  unfold Aeneas.Std.instHShiftRightIScalarResult Aeneas.Std.IScalar.shiftRight_IScalar
    Aeneas.Std.IScalar.shiftRight at hv
  simp only [show ((s.val : ℤ) ≥ 0) = True from by simp [hs],
    show (IScalar.toNat s < IScalarTy.I64.numBits) = True from by
      simp [hs64, IScalarTy.numBits]] at hv
  simp only [if_true] at hv
  have hv3 := ok.injEq.mp hv
  subst hv3
  show (x.bv.sshiftRight (IScalar.toNat s)).toInt = x.val >>> s.toNat
  exact BitVec.toInt_sshiftRight

/-- A one-bit right-shift on `I64` always succeeds. -/
theorem shiftRight_one_ok (x : Std.I64) :
    ∃ v, x >>> (1#i32) = ok v := by
  unfold Aeneas.Std.instHShiftRightIScalarResult Aeneas.Std.IScalar.shiftRight_IScalar
    Aeneas.Std.IScalar.shiftRight
  have hge : ((1#i32 : IScalar IScalarTy.I32).val : ℤ) ≥ 0 := by decide
  have hlt : (1#i32 : IScalar IScalarTy.I32).toNat < IScalarTy.I64.numBits := by decide
  simp only [show (((1#i32 : IScalar IScalarTy.I32).val : ℤ) ≥ 0) = True from by simp [hge],
    show ((1#i32 : IScalar IScalarTy.I32).toNat < IScalarTy.I64.numBits) = True from by simp [hlt]]
    at *
  simp only [if_true]
  exact ⟨_, rfl⟩

/-- Value of a one-bit right-shift on `I64`. -/
theorem val_shiftRight_one (x : Std.I64) (v : Std.I64) (hv : x >>> (1#i32) = ok v) :
    v.val = x.val >>> (1 : ℕ) := by
  unfold Aeneas.Std.instHShiftRightIScalarResult Aeneas.Std.IScalar.shiftRight_IScalar
    Aeneas.Std.IScalar.shiftRight at hv
  have hge : ((1#i32 : IScalar IScalarTy.I32).val : ℤ) ≥ 0 := by decide
  have hlt : (1#i32 : IScalar IScalarTy.I32).toNat < IScalarTy.I64.numBits := by decide
  simp only [show (((1#i32 : IScalar IScalarTy.I32).val : ℤ) ≥ 0) = True from by simp [hge],
    show ((1#i32 : IScalar IScalarTy.I32).toNat < IScalarTy.I64.numBits) = True from by simp [hlt]]
    at hv
  simp only [if_true] at hv
  have hv3 := ok.injEq.mp hv
  subst hv3
  have htn : ((1#i32 : IScalar IScalarTy.I32).toNat) = 1 := by decide
  rw [htn]
  exact BitVec.toInt_sshiftRight

/-- Binding `ok` with a function applies the function. -/
theorem ok_bind_eq {α : Type} (a : α) (f : α → Result α) :
    (ok a >>= f) = f a := bind_tc_ok a f

/-- Right shift by zero is the identity (for the Mathlib `ShiftRight ℤ` instance). -/
theorem int_shiftRight_zero_eq (m : ℤ) : m >>> (0 : ℤ) = m := by
  have h1 : m >>> (0 : ℤ) = m <<< ((0 : ℕ) : ℤ) := by
    show m <<< (-(0 : ℤ)) = m <<< ((0 : ℕ) : ℤ)
    norm_num
  rw [h1, Int.shiftLeft_eq_mul_pow]
  norm_num

/-- `IScalar.val` of an `ofFin` literal recovers the natural number (when in signed range). -/
theorem val_ofFin (k : ℕ) (h : k < 2 ^ IScalarTy.I64.numBits) (hk : k < 2 ^ 63) :
    (Aeneas.Std.IScalar.val
        ({ toFin := ⟨k, h⟩ }#iscalar : Std.I64)) = (k : ℤ) := by
  show ((BitVec.ofFin (w := IScalarTy.I64.numBits) ⟨k, h⟩ : BitVec _).toInt) = (k : ℤ)
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofFin]
  rw [show ((⟨k, h⟩ : Fin (2 ^ IScalarTy.I64.numBits)).val : ℤ) = (k : ℤ) from rfl]
  have hmnat : (2 ^ IScalarTy.I64.numBits : ℕ) = 2 ^ 64 := by
    rw [show IScalarTy.I64.numBits = 64 from rfl]
  have hmz : (((2 ^ IScalarTy.I64.numBits : ℕ)) : ℤ) = (2 : ℤ) ^ 64 := by
    rw [hmnat]; norm_num
  have hkz : ((k : ℤ)) < (2 : ℤ) ^ 63 := by exact_mod_cast hk
  apply Int.bmod_eq_of_le
  · rw [hmz]; norm_num
  · rw [hmz]; norm_num; linarith

/-- Value of a left-shift operation when no overflow. -/
theorem val_shiftLeft (x : Std.I64) (s : Std.I64) (v : Std.I64)
    (hs : 0 ≤ s.val) (hv : x <<< s = ok v)
    (hov : 0 ≤ x.val ∧ x.val * 2 ^ s.toNat < 2 ^ 63) :
    v.val = x.val * 2 ^ s.toNat := by
  have hsl : x.shiftLeft_IScalar s = ok v := hv
  unfold Aeneas.Std.IScalar.shiftLeft_IScalar Aeneas.Std.IScalar.shiftLeft at hsl
  rw [if_pos hs] at hsl
  -- inner condition: s.toNat < 64 ; derive from success
  have hs64 : s.toNat < IScalarTy.I64.numBits := by
    by_contra hge
    push_neg at hge
    rw [if_neg (not_lt.mpr hge)] at hsl
    exact absurd hsl (by simp)
  rw [if_pos hs64] at hsl
  have hv3 := ok.injEq.mp hsl
  -- v is the BitVec left shift of x by s.toNat
  subst hv3
  -- value of the shifted BitVec
  show ((x.bv.shiftLeft s.toNat).toInt) = x.val * 2 ^ s.toNat
  rw [show x.bv.shiftLeft s.toNat = x.bv <<< s.toNat from BitVec.shiftLeft_eq _ _]
  rw [BitVec.toInt_shiftLeft]
  -- goal: ((x.bv.toNat <<< s.toNat : ℕ) : ℤ).bmod (2 ^ numBits) = x.val * 2 ^ s.toNat
  rw [Nat.shiftLeft_eq_mul_pow]
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  have hlt : 2 * x.bv.toNat < 2 ^ 64 := by
    by_contra hge
    push_neg at hge
    have hcond : x.bv.toInt = (x.bv.toNat : ℤ) - (2 ^ 64 : Nat) := by
      rw [BitVec.toInt_eq_toNat_cond]; split
      · have hnb : (2 : ℕ) ^ IScalarTy.I64.numBits = 2 ^ 64 := rfl
        rw [hnb] at *; omega
      · rfl
    have hval : x.val = x.bv.toInt := rfl
    have hnn : (0 : ℤ) ≤ x.bv.toInt := hov.1
    push_cast at hcond
    omega
  have htn : ((x.bv.toNat : ℤ)) = x.val := by
    show (x.bv.toNat : ℤ) = x.bv.toInt
    exact (BitVec.toInt_eq_toNat_of_lt hlt).symm
  rw [Nat.cast_mul, Nat.cast_pow, htn]
  have h2 : (((2 : ℕ) : ℤ)) = (2 : ℤ) := by norm_num
  rw [h2]
  apply Int.bmod_eq_of_le
  · have hpos : (0 : ℤ) ≤ x.val * 2 ^ s.toNat := mul_nonneg hov.1 (by positivity)
    have hcast : (((2 ^ 64 : ℕ)) : ℤ) = (2 : ℤ) ^ 64 := by push_cast
    rw [hcast]
    omega
  · have hbound : x.val * 2 ^ s.toNat < (2 : ℤ) ^ 63 := hov.2
    have hcast : (((2 ^ 64 : ℕ)) : ℤ) = (2 : ℤ) ^ 64 := by push_cast
    have hrel : (2 : ℤ) ^ 64 = 2 * 2 ^ 63 := by ring
    rw [hcast, hrel]
    omega

/-- `IScalar.val` of an `ofFin` literal as a balanced modulo of the natural number. -/
theorem val_ofFin_bmod (k : ℕ) (h : k < 2 ^ IScalarTy.I64.numBits) :
    (Aeneas.Std.IScalar.val
        ({ toFin := ⟨k, h⟩ }#iscalar : Std.I64)) = (k : ℤ).bmod (2 ^ IScalarTy.I64.numBits) := by
  show ((BitVec.ofFin (w := IScalarTy.I64.numBits) ⟨k, h⟩ : BitVec _).toInt) = _
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofFin]

/-- Balanced modulus reconstruction for in-range integers. -/
theorem bmod_emod_in_range (s : ℤ) (h1 : -2 ^ 63 ≤ s) (h2 : s < 2 ^ 63) :
    (s % (2 : ℤ) ^ 64).bmod (2 ^ 64) = s := by
  have hpow : (0 : ℤ) < 2 ^ 64 := by positivity
  set a : ℤ := s % 2 ^ 64 with ha
  have hlb : (0 : ℤ) ≤ a := Int.emod_nonneg _ (by positivity)
  have hub : a < 2 ^ 64 := Int.emod_lt_of_pos _ (by positivity)
  have hsplit : s = a + 2 ^ 64 * (s / 2 ^ 64) := by
    have := Int.emod_add_ediv_mul s (2 ^ 64); omega
  -- determine the quotient
  have hquot : s / 2 ^ 64 = -1 ∨ s / 2 ^ 64 = 0 := by
    rcases lt_or_ge (s / 2 ^ 64) 0 with hq | hq
    · left
      rw [Int.ediv_eq_iff_of_pos hpow]
      constructor
      · nlinarith [h1, hpow]
      · nlinarith [hq, hpow]
    · right
      rw [Int.ediv_eq_iff_of_pos hpow]
      constructor
      · nlinarith [hq, hpow]
      · nlinarith [h2, hpow]
  have hself : a % (2 ^ 64) = a := Int.emod_eq_of_lt hlb hub
  have hcast : (((2 : ℕ) ^ 64 : ℕ) : ℤ) = (2 : ℤ) ^ 64 := by push_cast
  rw [Int.bmod_eq_emod]
  simp only [hcast]
  -- now goal uses `a % 2^64` and condition on `2^64`
  rcases hquot with hq | hq
  · -- quotient -1: a = s + 2^64, so a ≥ 2^63
    have hasum : a = s + 2 ^ 64 := by rw [hq] at hsplit; omega
    have hge : a % (2 ^ 64) ≥ (2 ^ 64 + 1) / 2 := by
      rw [hself]; norm_num; omega
    rw [if_pos hge, hself]; omega
  · -- quotient 0: a = s, so a < 2^63
    have hasum : a = s := by rw [hq] at hsplit; omega
    have hlt : a % (2 ^ 64) < (2 ^ 64 + 1) / 2 := by
      rw [hself]; norm_num; omega
    rw [if_neg (not_le.mpr hlt), hself]; omega

/-- Value of an add operation when no overflow. -/
theorem val_add (x y : Std.I64) (v : Std.I64)
    (hv : x + y = ok v) (hbound : -2^63 ≤ x.val + y.val ∧ x.val + y.val < 2^63) :
    v.val = x.val + y.val := by
  rw [show x + y = Aeneas.Std.IScalar.add x y from rfl] at hv
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.IScalar.ofIntCore at hv
  have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (x.val + y.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [show IScalarTy.I64.numBits = 64 from rfl]
    rw [decide_eq_true_eq]
    exact hbound
  rw [dif_pos hb] at hv
  simp only [bind_tc_ok] at hv
  have hv3 := ok.injEq.mp hv
  subst hv3
  -- the goal's LHS is `IScalar.val (ofFin k)` with k = sum % 2^64 toNat
  rw [val_ofFin_bmod]
  -- now goal: ((k : ℤ).bmod 2^numBits) = x.val + y.val
  set k : ℕ := ((x.val + y.val) % 2 ^ IScalarTy.I64.numBits).toNat with hk
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  have hmod_lb : (0 : ℤ) ≤ (x.val + y.val) % 2 ^ 64 := Int.emod_nonneg _ (by positivity)
  have hmod_ub : (x.val + y.val) % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by positivity)
  have hcast : ((k : ℤ)) = (x.val + y.val) % 2 ^ 64 := by
    rw [hk, show IScalarTy.I64.numBits = 64 from rfl, Int.toNat_of_nonneg hmod_lb]
  rw [hcast, show IScalarTy.I64.numBits = 64 from rfl]
  -- goal: ((sum % ↑(2^64)).bmod ↑(2^64)) = sum
  have := bmod_emod_in_range (x.val + y.val) hbound.1 hbound.2
  convert this using 2 <;> norm_num

/-- Adding one succeeds when the result stays in the signed range. -/
theorem shiftAdd_one_ok (s : Std.I64) (hs0 : 0 ≤ s.val) (hs : s.val + 1 < 2 ^ 63) :
    ∃ v, s + (1#i64) = ok v := by
  have hone : (1#i64 : Std.I64).val = 1 := by decide
  have hbound : -2^63 ≤ s.val + (1#i64 : Std.I64).val ∧
      s.val + (1#i64 : Std.I64).val < 2^63 := by
    rw [hone]; constructor <;> omega
  rw [show s + (1#i64) = Aeneas.Std.IScalar.add s (1#i64) from rfl]
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.IScalar.ofIntCore
  have hcb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (s.val + (1#i64 : Std.I64).val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [show IScalarTy.I64.numBits = 64 from rfl]
    rw [decide_eq_true_eq]; exact hbound
  rw [dif_pos hcb]
  exact ⟨_, rfl⟩

/-- For a nonnegative integer `m` and a nonnegative integer shift amount `j`,
  `(m >>> j) * 2 ^ j.toNat ≤ m`. -/
theorem shiftRight_mul_pow_le (m j : ℤ) (hj : 0 ≤ j) :
    (m >>> j) * 2 ^ j.toNat ≤ m := by
  -- convert the ℤ-shift by `j` to a ℤ-shift by the Nat `j.toNat`
  have hjcast : j = ((j.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hj).symm
  rw [hjcast, Int.shiftRight_natCast_right]
  rw [Int.shiftRight_eq_div_pow]
  have hcast : ((2 ^ j.toNat : ℕ) : ℤ) = (2 : ℤ) ^ j.toNat := by push_cast; ring
  rw [hcast]
  exact Int.ediv_mul_le m (b := (2 : ℤ) ^ j.toNat) (by positivity)

/-- Characterization of the loop by fuel induction. -/
theorem range_bitwise_and_loop_char (n : Nat) (l r s : Std.I64)
    (hl : 0 ≤ l.val) (hr : 0 ≤ r.val) (hs0 : 0 ≤ s.val) (hrn : r.toNat ≤ n)
    (hsb : s.val + n < 2 ^ 63) :
    ∃ a sret : Std.I64, range_bitwise_and_loop l r s = ok (a, sret) ∧
      0 ≤ a.val ∧ a.val ≤ l.val ∧ s.val ≤ sret.val ∧
      a.val = l.val >>> (sret.val - s.val) := by
  induction n generalizing l r s with
  | zero =>
    -- r.toNat ≤ 0 means r = 0, so ¬(l < r) since l ≥ 0
    have hrtn : (r.toNat : ℤ) = r.val := Int.toNat_of_nonneg hr
    have hr0 : r.val = 0 := by omega
    have hnot : ¬ l < r := by
      show ¬ l.val < r.val; omega
    rw [range_bitwise_and_loop_step, range_bitwise_and_loop_body_eq, if_neg hnot]
    refine ⟨l, s, ?_, hl, le_refl _, le_refl _, ?_⟩
    · simp only [bind_tc_ok]
    · rw [sub_self, int_shiftRight_zero_eq]
  | succ n ih =>
    rw [range_bitwise_and_loop_step, range_bitwise_and_loop_body_eq]
    by_cases hlt : l < r
    · -- recurse
      rw [if_pos hlt]
      -- names for the results of the three operations
      obtain ⟨l1, hl1⟩ : ∃ v, l >>> (1#i32) = ok v := shiftRight_one_ok l
      obtain ⟨r1, hr1⟩ : ∃ v, r >>> (1#i32) = ok v := shiftRight_one_ok r
      obtain ⟨s1, hs1⟩ : ∃ v, s + (1#i64) = ok v :=
        shiftAdd_one_ok s hs0 (by omega)
      -- value facts
      have hvl1 : l1.val = l.val >>> (1 : ℕ) := val_shiftRight_one l l1 hl1
      have hvr1 : r1.val = r.val >>> (1 : ℕ) := val_shiftRight_one r r1 hr1
      have hone : (1#i64 : Std.I64).val = 1 := by decide
      have hvs1 : s1.val = s.val + 1 := by
        have hb : -2^63 ≤ s.val + (1#i64 : Std.I64).val ∧
            s.val + (1#i64 : Std.I64).val < 2^63 := by
          rw [hone]; constructor <;> omega
        have hvadd := val_add s (1#i64) s1 hs1 hb
        rw [hvadd, hone]
      -- collapse the binds introduced by the three successful operations
      rw [hl1, hr1, hs1]
      simp only [bind_tc_ok]
      -- the match on `cont` reduces to the recursive call
      -- apply the induction hypothesis to the shifted values
      have hl1nn : 0 ≤ l1.val := by rw [hvl1]; exact Int.le_shiftRight_of_nonneg hl
      have hr1nn : 0 ≤ r1.val := by rw [hvr1]; exact Int.le_shiftRight_of_nonneg hr
      have hr1tn : r1.toNat = r.val / 2 := by
        rw [Int.toNat_of_nonneg hr1nn, hvr1, Int.shiftRight_eq_div_pow]; norm_num
      obtain ⟨a, sret, hloop, ha0, hale, hsretge, hare⟩ :=
        ih l1 r1 s1 (by rw [hvl1]; exact Int.le_shiftRight_of_nonneg hl)
          (by rw [hvr1]; exact Int.le_shiftRight_of_nonneg hr)
          (by rw [hvs1]; omega)
          (by
            have hr1eq : (r1.toNat : ℤ) = r.val / 2 := by
              rw [Int.toNat_of_nonneg hr1nn, hvr1, Int.shiftRight_eq_div_pow]; norm_num
            have hrval : (r.toNat : ℤ) = r.val := Int.toNat_of_nonneg hr
            have hgoal : (r1.toNat : ℤ) ≤ (n : ℤ) := by
              rw [hr1eq, ← hrval]; omega
            exact_mod_cast hgoal)
          (by rw [hvs1]; omega)
      -- a.val ≤ l.val : from a.val ≤ l1.val and l1.val = l.val >>> 1 ≤ l.val
      have hale' : a.val ≤ l.val := by
        have hle : l1.val ≤ l.val := by rw [hvl1]; exact Int.shiftRight_le_of_nonneg hl
        omega
      refine ⟨a, sret, ?_, ha0, hale', ?_, ?_⟩
      · exact hloop
      · -- s.val ≤ sret.val : from IH s1.val ≤ sret.val and s1.val = s.val+1
        have : s1.val ≤ sret.val := hsretge
        omega
      · -- relate the two shift amounts (both ℤ-amount shifts)
        have hsret1 : s1.val ≤ sret.val := hsretge
        -- Nat representatives of the two shift amounts
        set k1 : ℕ := (sret.val - s1.val).toNat with hk1def
        set k2 : ℕ := (sret.val - s.val).toNat with hk2def
        have hk1 : ((k1 : ℕ) : ℤ) = sret.val - s1.val := by
          rw [hk1def]; exact Int.toNat_of_nonneg (by omega)
        have hk2 : ((k2 : ℕ) : ℤ) = sret.val - s.val := by
          rw [hk2def]; exact Int.toNat_of_nonneg (by omega)
        have hk2eq : k2 = k1 + 1 := by omega
        rw [hare, hvl1, ← hk1, ← hk2, Int.shiftRight_natCast_right, Int.shiftRight_natCast_right]
        -- goal: (l.val >>> 1) >>> k1 = l.val >>> k2  (all Nat amounts)
        rw [hk2eq, show k1 + 1 = 1 + k1 from by omega, Int.shiftRight_add l.val 1 k1]
    · rw [if_neg hlt]
      refine ⟨l, s, ?_, hl, le_refl _, le_refl _, ?_⟩
      · simp only [bind_tc_ok]
      · rw [sub_self, int_shiftRight_zero_eq]

end Aegis.RangeBitwiseAnd

end -- Aegis.RangeBitwiseAnd.LoopChar

/-!
# Specifications of `Aegis.RangeBitwiseAnd.range_bitwise_and`

LeetCode problem `bitwise-and-of-numbers-range`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.RangeBitwiseAnd

open Aegis.RangeBitwiseAnd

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
  -- nonnegativity of the endpoints
  have hr_nn : 0 ≤ right.val := le_trans h_left h_order
  -- the loop characterisation applied with fuel `n = right.val.toNat`, start shift `0`
  have hzero : (0#i64 : Std.I64).val = 0 := by decide
  have hsb : (0#i64 : Std.I64).val + (right.val.toNat : ℤ) < 2 ^ 63 := by
    rw [hzero]
    have htn : (right.val.toNat : ℤ) = right.val := Int.toNat_of_nonneg hr_nn
    rw [htn]
    have : (0 : ℤ) ≤ right.val := hr_nn
    have h2 : (2 : ℤ) ^ 63 > 2147483647 := by norm_num
    linarith
  obtain ⟨a, sret, hloop, ha0, hale, hsret_ge, hare⟩ :=
    range_bitwise_and_loop_char right.val.toNat left right (0#i64)
      h_left hr_nn (by rw [hzero]) (le_refl _) hsb
  -- evaluate `range_bitwise_and` on this pair
  have hval0 : (0#i64 : Std.I64).val = 0 := hzero
  -- collapse the outer bind
  have hfun : range_bitwise_and left right = a <<< sret := by
    unfold range_bitwise_and
    rw [hloop]
    exact bind_tc_ok (a, sret) (fun x => x.1 <<< x.2)
  -- extract `a <<< sret = ok r`
  have hr_eq : a <<< sret = ok r := (h_res.symm.trans hfun).symm
  -- bounds needed for `val_shiftLeft`
  -- a.val ≤ left.val and sret.val ≥ 0
  have hsret_nn : 0 ≤ sret.val := le_trans (by rw [hzero]) hsret_ge
  -- the shift amount as a Nat
  -- bound on a.val * 2^sret.val : it equals (left.val >>> sret.val) * 2^sret.val ≤ left.val
  have hsret_sub : (sret.val - (0#i64 : Std.I64).val) = sret.val := by rw [hzero]; ring
  have hkey : a.val * 2 ^ sret.toNat ≤ left.val := by
    rw [hare]
    have hjnn : (0 : ℤ) ≤ sret.val - (0#i64 : Std.I64).val := by rw [hsret_sub]; exact hsret_nn
    have hjtn : (sret.val - (0#i64 : Std.I64).val).toNat = sret.toNat := by
      rw [hsret_sub]
    have := shiftRight_mul_pow_le left.val (sret.val - (0#i64 : Std.I64).val) hjnn
    rw [hjtn] at this
    exact this
  have hleft_lt : left.val < (2 : ℤ) ^ 63 := by
    have : left.val ≤ 2147483647 := le_trans h_order h_right
    have h2 : (2 : ℤ) ^ 63 > 2147483647 := by norm_num
    linarith
  have hov2 : a.val * 2 ^ sret.toNat < (2 : ℤ) ^ 63 :=
    lt_of_le_of_lt hkey hleft_lt
  -- value of r
  have hrval : r.val = a.val * 2 ^ sret.toNat :=
    val_shiftLeft a sret r hsret_nn hr_eq ⟨ha0, hov2⟩
  refine ⟨?_, ?_⟩
  · rw [hrval]; positivity
  · rw [hrval]; exact hkey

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
  sorry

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
