import Aegis.RangeBitwiseAnd.Code.Funs
import Mathlib.Data.Int.Bitwise

/-
Proof of `spec_6` (bitwise-and-of-numbers-range).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.RangeBitwiseAnd.LoopChar

open Aeneas Aeneas.Std Result

namespace Aegis.RangeBitwiseAnd

/-- numBits of I64 is 64. -/
theorem numBits_I64 : Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 := by decide

/-- value of `(1#i32 : IScalar IScalarTy.I32)` as an integer is 1. -/
theorem val_one_i32 : (1#i32 : IScalar IScalarTy.I32).val = 1 := by decide

/-- toNat of `(1#i32 : IScalar IScalarTy.I32)` is 1. -/
theorem toNat_one_i32 : (1#i32 : IScalar IScalarTy.I32).toNat = 1 := by decide

/-- Right shift by one on I64, in the no-overflow case, yields the BitVec arithmetic shift. -/
theorem shiftRight_one (x : Std.I64) :
    (x >>> (1#i32)) = ok (IScalar.mk (BitVec.sshiftRight (IScalar.bv (ty := Aeneas.Std.IScalarTy.I64) x) 1)) := by
  show Aeneas.Std.IScalar.shiftRight_IScalar x (1#i32) = _
  unfold Aeneas.Std.IScalar.shiftRight_IScalar Aeneas.Std.IScalar.shiftRight
  simp only [numBits_I64, val_one_i32, toNat_one_i32]
  norm_num

/-- The integer value of the right-shift-by-one result equals x.val / 2. -/
theorem val_shiftRight_one (x : Std.I64) :
    ∃ y : Std.I64, (x >>> (1#i32)) = ok y ∧ y.val = x.val / 2 := by
  refine ⟨IScalar.mk (BitVec.sshiftRight (IScalar.bv (ty := Aeneas.Std.IScalarTy.I64) x) 1), ?_, ?_⟩
  · exact shiftRight_one x
  · show BitVec.toInt
        (BitVec.sshiftRight (IScalar.bv (ty := Aeneas.Std.IScalarTy.I64) x) 1) = x.val / 2
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rfl

/-- Left shift by an amount `e` on I64, when `e ≥ 0` and `e.toNat < 64`, yields the BitVec left shift. -/
theorem shiftLeft_of (x : Std.I64) (e : Std.I64) (he : 0 ≤ e.val) (hlt : e.toNat < 64) :
    (x <<< e) = ok (IScalar.mk (BitVec.shiftLeft (IScalar.bv (ty := Aeneas.Std.IScalarTy.I64) x) e.toNat)) := by
  show Aeneas.Std.IScalar.shiftLeft_IScalar x e = _
  unfold Aeneas.Std.IScalar.shiftLeft_IScalar Aeneas.Std.IScalar.shiftLeft
  simp only [numBits_I64]
  rw [if_pos he, if_pos hlt]

/-- The integer value of a left-shift result. -/
theorem val_shiftLeft_of (x e : Std.I64) (he : 0 ≤ e.val) (hlt : e.toNat < 64) :
    ∃ y : Std.I64, (x <<< e) = ok y ∧
      y.val = (x.val * (2 : Int) ^ e.toNat).bmod (2 ^ 64) := by
  refine ⟨IScalar.mk (BitVec.shiftLeft (IScalar.bv (ty := Aeneas.Std.IScalarTy.I64) x) e.toNat), ?_, ?_⟩
  · exact shiftLeft_of x e he hlt
  · show BitVec.toInt
        (BitVec.shiftLeft (IScalar.bv (ty := Aeneas.Std.IScalarTy.I64) x) e.toNat) = _
    have h := BitVec.toInt_shiftLeft_eq_toInt_shiftLeft_bmod
      (IScalar.bv (ty := Aeneas.Std.IScalarTy.I64) x) e.toNat
    show BitVec.toInt (BitVec.shiftLeft (IScalar.bv (ty := Aeneas.Std.IScalarTy.I64) x) e.toNat) = _
    rw [show (BitVec.shiftLeft (IScalar.bv (ty := Aeneas.Std.IScalarTy.I64) x) e.toNat)
          = (IScalar.bv (ty := Aeneas.Std.IScalarTy.I64) x) <<< e.toNat from rfl, h]
    rw [show (IScalar.bv (ty := Aeneas.Std.IScalarTy.I64) x).toInt = x.val from rfl,
        show (x.val : Int) <<< e.toNat = x.val * (2 : Int) ^ e.toNat from by
          rw [Int.shiftLeft_eq]]
    congr 1

/-- Unfolding one iteration of the loop when `l < r`. -/
theorem loop_step (l r s : Std.I64) (h : l < r) :
    range_bitwise_and_loop l r s =
      (l >>> 1#i32) >>= fun l1 =>
        (r >>> 1#i32) >>= fun r1 =>
          (s + 1#i64) >>= fun shift1 =>
            range_bitwise_and_loop l1 r1 shift1 := by
  conv_lhs => rw [range_bitwise_and_loop.eq_def]
  rw [loop.eq_1]
  simp only [range_bitwise_and_loop.body, if_pos h]
  show Bind.bind (Bind.bind (l >>> 1#i32) _) _ = _
  rw [bind_assoc]
  show Bind.bind (l >>> 1#i32) (fun l1 => _) = _
  congr 1
  funext l1
  show _ = (r >>> 1#i32) >>= fun r1 => (s + 1#i64) >>= fun shift1 =>
    range_bitwise_and_loop l1 r1 shift1
  show Bind.bind (Bind.bind (r >>> 1#i32) (fun r1 => (s + 1#i64) >>= fun shift1 =>
      ok (ControlFlow.cont (l1, r1, shift1)))) _ = _
  rw [bind_assoc]
  show Bind.bind (r >>> 1#i32) (fun r1 => Bind.bind ((s + 1#i64) >>= fun shift1 =>
      ok (ControlFlow.cont (l1, r1, shift1))) _) = _
  congr 1
  funext r1
  show _ = (s + 1#i64) >>= fun shift1 => range_bitwise_and_loop l1 r1 shift1
  show Bind.bind ((s + 1#i64) >>= fun shift1 =>
      ok (ControlFlow.cont (l1, r1, shift1))) _ = _
  rw [bind_assoc]
  simp only [bind_tc_ok]
  rfl

theorem val_one_i64 : ((1#i64 : Std.I64) : ℤ) = 1 := by decide

theorem val_ofIntCore (x : ℤ) (hp : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ x ∧
    x < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) (hx0 : 0 ≤ x) (hx : x < 2 ^ 63) :
    (Aeneas.Std.IScalar.ofIntCore x hp).val = x := by
  show BitVec.toInt (BitVec.ofFin _) = _
  rw [BitVec.toInt_ofFin]
  have hN : Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 := numBits_I64
  have hpow63 : (2 : ℤ) ^ 63 ≤ 2 ^ 64 := by
    apply pow_le_pow_right₀ (by norm_num) (by norm_num)
  -- the Fin's value is (x % 2^numBits).toNat; rewrite numBits = 64
  change (((x % 2 ^ Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64).toNat : ℤ)).bmod
      (2 ^ Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64) = x
  rw [hN]
  have hxmod : (x % 2 ^ 64).toNat = x.toNat := by
    have hlt64 : x < 2 ^ 64 := by omega
    rw [Int.emod_eq_of_lt hx0 hlt64]
  rw [hxmod, Int.toNat_of_nonneg hx0]
  have hlt : x < (2 ^ 64 + 1) / 2 := by omega
  have hge2 : -((2 ^ 64 : ℕ) / 2 : ℤ) ≤ x := by
    have : ((2 ^ 64 : ℕ) / 2 : ℤ) = 2 ^ 63 := by norm_num
    rw [this]; omega
  rw [Int.bmod_eq_of_le hge2 hlt]

/-- The addition `s + 1` on I64 succeeds (no overflow) when `s ≥ 0` and `s + 1 < 2^63`. -/
theorem add_one_ok (s : Std.I64) (h : 0 ≤ s.val) (hlt : s.val + 1 < 2 ^ 63) :
    ∃ w : Std.I64, s + 1#i64 = ok w ∧ w.val = s.val + 1 := by
  have hadd : s + 1#i64 = Aeneas.Std.IScalar.add s (1#i64) := rfl
  set x : ℤ := (s : ℤ) + ((1#i64 : Std.I64) : ℤ) with hx
  have hxval : x = (s.val + 1 : ℤ) := by rw [hx, val_one_i64]
  have hbounds : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
    rw [hxval]
    simp only [Aeneas.Std.IScalar.check_bounds, numBits_I64]
    have h1 : (-2 : ℤ) ^ (64 - 1) ≤ s.val + 1 := by
      have he : (-2 : ℤ) ^ (64 - 1) = -(2 ^ 63) := by norm_num
      rw [he]
      have h0 : (0 : ℤ) ≤ s.val := h
      have : (0 : ℤ) ≤ 2 ^ 63 := by positivity
      omega
    have h2 : (s.val + 1 : ℤ) < 2 ^ (64 - 1) := by
      have hpow : (2 : ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
      rw [hpow]; omega
    exact decide_eq_true_eq.mpr ⟨h1, h2⟩
  have hp : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ x ∧
      x < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) := decide_eq_true_eq.mp hbounds
  have hx0 : (0 : ℤ) ≤ x := by rw [hxval]; omega
  have hxlt : x < 2 ^ 63 := by rw [hxval]; exact hlt
  have hval : (Aeneas.Std.IScalar.ofIntCore x hp).val = s.val + 1 := by
    rw [val_ofIntCore x hp hx0 hxlt, hxval]
  refine ⟨Aeneas.Std.IScalar.ofIntCore x hp, ?_, hval⟩
  · rw [hadd]
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos hbounds]
    rfl

/-- Characterization of the loop: after `k ≤ B` iterations it terminates with a value
`v` whose integer value is `l.val / 2^k`, and the accumulated shift is `s + k`. -/
theorem loop_char (B : Nat) : ∀ l r s : Std.I64, 0 ≤ l.val → l.val ≤ r.val →
    0 ≤ s.val → r.val < 2 ^ B → s.val + (B : ℤ) < 2 ^ 63 →
    ∃ k ≤ B, ∃ v w : Std.I64,
      range_bitwise_and_loop l r s = ok (v, w) ∧ w.val = s.val + k ∧
        v.val = l.val / (2 : ℤ) ^ k := by
  induction B with
  | zero =>
    intro l r s hl hlr hs hrb hsb
    -- r.val < 1, r.val ≥ 0 ⇒ r = 0; l.val = 0
    have hr0 : r.val = 0 := by
      have : (0 : ℤ) ≤ r.val := le_trans hl hlr
      omega
    have hl0 : l.val = 0 := by omega
    have hnot : ¬ (l < r) := by
      intro hlt
      have : l.val < r.val := hlt
      omega
    refine ⟨0, le_refl 0, l, s, ?_, ?_, ?_⟩
    · -- loop with ¬(l<r) returns ok (done (l, s))
      show range_bitwise_and_loop l r s = ok (l, s)
      conv_lhs => rw [range_bitwise_and_loop.eq_def]
      rw [loop.eq_1]
      simp only [range_bitwise_and_loop.body, if_neg hnot]
      simp
    · simp
    · show l.val = l.val / (2 : ℤ) ^ (0 : Nat)
      norm_num
  | succ B ih =>
    intro l r s hl hlr hs hrb hsb
    by_cases hlt : l < r
    · -- iterate
      obtain ⟨lm, hlm, hlmval⟩ := val_shiftRight_one l
      obtain ⟨rm, hrm, hrmval⟩ := val_shiftRight_one r
      have hs1 : s.val + 1 < 2 ^ 63 := by
        have : (0 : ℤ) ≤ (B : ℤ) := by positivity
        omega
      obtain ⟨sm, hsm, hsmval⟩ := add_one_ok s hs hs1
      -- reduce the loop one step
      have hstep : range_bitwise_and_loop l r s = range_bitwise_and_loop lm rm sm := by
        rw [loop_step l r s hlt, hlm, hrm, hsm]
        simp only [bind_tc_ok]
      -- bounds for recursion
      have hlm_nonneg : 0 ≤ lm.val := by rw [hlmval]; positivity
      have hlm_le_rm : lm.val ≤ rm.val := by
        rw [hlmval, hrmval]
        exact Int.ediv_le_ediv (by norm_num) hlr
      have hrm_lt : rm.val < 2 ^ B := by
        rw [hrmval]
        have h2 : (2 : ℤ) ^ (B + 1) = 2 * 2 ^ B := by ring
        rw [h2] at hrb
        omega
      have hsm_nonneg : 0 ≤ sm.val := by rw [hsmval]; omega
      have hsm_bound : sm.val + (B : ℤ) < 2 ^ 63 := by
        rw [hsmval]; omega
      obtain ⟨k', hk'le, v, w, hvw, hwval, hvval⟩ := ih lm rm sm hlm_nonneg hlm_le_rm
        hsm_nonneg hrm_lt hsm_bound
      refine ⟨k' + 1, Nat.add_le_add_right hk'le 1, v, w, ?_, ?_, ?_⟩
      · rw [hstep]; exact hvw
      · rw [hwval, hsmval]; push_cast; ring
      · -- v.val = l.val / 2^(k'+1)
        rw [hvval, hlmval]
        rw [Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2),
            show (2 : ℤ) * 2 ^ k' = 2 ^ (k' + 1) by ring]
    · -- l = r, terminate immediately
      have hle : l.val ≤ r.val := hlr
      have heq : l.val = r.val := by
        rcases lt_or_eq_of_le hle with h | h
        · exact absurd h hlt
        · exact h
      have hnot : ¬ (l < r) := fun h => absurd (h : l.val < r.val) (by omega)
      refine ⟨0, Nat.zero_le _, l, s, ?_, ?_, ?_⟩
      · show range_bitwise_and_loop l r s = ok (l, s)
        conv_lhs => rw [range_bitwise_and_loop.eq_def]
        rw [loop.eq_1]
        simp only [range_bitwise_and_loop.body, if_neg hnot]
        simp
      · simp
      · show l.val = l.val / (2 : ℤ) ^ (0 : Nat)
        norm_num

end Aegis.RangeBitwiseAnd

end -- Aegis.RangeBitwiseAnd.LoopChar

/-!
# Specifications of `Aegis.RangeBitwiseAnd.range_bitwise_and`

LeetCode problem `bitwise-and-of-numbers-range`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.RangeBitwiseAnd

open Aegis.RangeBitwiseAnd (range_bitwise_and)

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
  -- apply the loop characterization with bound B = 32
  have hr_lt : right.val < 2 ^ 32 := by
    have : (2 : ℤ) ^ 32 = 4294967296 := by norm_num
    omega
  have hs_zero : (0#i64 : Std.I64).val = 0 := by decide
  have hs_bound : (0#i64 : Std.I64).val + (32 : ℤ) < 2 ^ 63 := by
    rw [hs_zero]; norm_num
  obtain ⟨k, hkle, v, w, hvw, hwval, hvval⟩ :=
    Aegis.RangeBitwiseAnd.loop_char 32 left right 0#i64 h_left h_order (by rw [hs_zero])
      hr_lt hs_bound
  refine ⟨k, ?_⟩
  -- the whole function computes the shift, which succeeds with value y
  have hw_nonneg : (0 : ℤ) ≤ w.val := by rw [hwval]; positivity
  have hw_lt : w.toNat < 64 := by
    have hk_lt : k ≤ 32 := hkle
    have hwk : w.val = (k : ℤ) := by rw [hwval]; simp
    have hnn : (0 : ℤ) ≤ w.val := hw_nonneg
    have hlt : w.val < 64 := by omega
    have htn : ((w.toNat : ℤ)) = w.val := Int.toNat_of_nonneg hnn
    omega
  obtain ⟨y, hyeq, hyval⟩ :=
    Aegis.RangeBitwiseAnd.val_shiftLeft_of v w hw_nonneg hw_lt
  -- r equals y, since the result monad reduces along the loop characterization
  have hr_eq : r = y := by
    have hchain : (ok r : Result (Std.I64)) = v <<< w := by
      rw [← h_res]
      show ((Aegis.RangeBitwiseAnd.range_bitwise_and_loop left right 0#i64)
          >>= fun p => p.1 <<< p.2) = v <<< w
      rw [hvw]
      simp only [bind_tc_ok]
    rw [hyeq] at hchain
    simpa using hchain
  -- r.val computed via the shift
  have hrval : r.val = (v.val * (2 : Int) ^ w.toNat).bmod (2 ^ 64) := by
    rw [hr_eq, hyval]
  -- w.val = k, so w.toNat = k
  have hwtoNat : w.toNat = k := by
    have hwk : w.val = (k : ℤ) := by rw [hwval]; simp
    have hnn : (0 : ℤ) ≤ w.val := hw_nonneg
    have htn : (w.toNat : ℤ) = w.val := Int.toNat_of_nonneg hnn
    omega
  rw [hrval, hvval, hwtoNat]
  -- now ((left/2^k)*2^k) mod 2^64 = itself since ≤ left < 2^64
  have hle : (left.val / (2 : Int) ^ k) * (2 : Int) ^ k ≤ left.val := by
    have hpos : (2 : Int) ^ k ≠ 0 := by positivity
    exact Int.ediv_mul_le left.val hpos
  have hleft_lt : left.val < 2 ^ 64 := by
    have : (2 : ℤ) ^ 32 ≤ 2 ^ 64 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    omega
  have hnn : (0 : ℤ) ≤ (left.val / (2 : Int) ^ k) * (2 : Int) ^ k := by
    apply mul_nonneg
    · exact Int.ediv_nonneg h_left (by positivity)
    · positivity
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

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
