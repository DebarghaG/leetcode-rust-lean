import Aegis.HasAlternatingBits.Code.Funs

/-
Proof of `spec_6` (binary-number-with-alternating-bits).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.HasAlternatingBits.HasAltBitsHelpers

/-!
# Characterization of `has_alternating_bits_loop`

Unfolding lemmas relating the Aeneas-compiled loop to integer arithmetic on `.val`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.HasAlternatingBits

/-- One-step unfolding of `Aeneas.Std.loop`. -/
theorem loop_unfold {α : Type} {β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x
          match r with
            | cont x => Aeneas.Std.loop body x
            | done x => ok x) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-- Reduction of `has_alternating_bits` once the mod and div have known results. -/
theorem altbits_reduce (n a b : Aeneas.Std.I64)
    (hm : n % 2#i64 = ok a) (hd : n / 2#i64 = ok b) :
    Aegis.HasAlternatingBits.has_alternating_bits n =
      Aegis.HasAlternatingBits.has_alternating_bits_loop b a := by
  conv_lhs => rw [show Aegis.HasAlternatingBits.has_alternating_bits n
      = (ok a >>= fun prev => (ok b >>= fun x => has_alternating_bits_loop x prev))
        from by rw [← hm, ← hd]; rfl]
  rw [bind_tc_ok, bind_tc_ok]

/-- `>` on I64 compared via `.val`. -/
theorem gt_iff_val (x y : Aeneas.Std.I64) : (x > y) ↔ (y.val < x.val) := by
  rw [gt_iff_lt]; exact IScalar.lt_equiv y x

/-- `=` on I64 compared via `.val`. -/
theorem eq_iff_val (x y : Aeneas.Std.I64) : (x = y) ↔ (x.val = y.val) :=
  IScalar.val_eq_imp_iff

/-- Positive, non-matching step of the loop. -/
theorem altbits_step_pos (x prev c d : Aeneas.Std.I64) (hx : 0 < x.val)
    (hm : x % 2#i64 = ok c) (hd : x / 2#i64 = ok d)
    (hc : c.val = x.val % 2) (hprev : c.val ≠ prev.val) :
    Aegis.HasAlternatingBits.has_alternating_bits_loop x prev =
      Aeneas.Std.loop (fun p => Aegis.HasAlternatingBits.has_alternating_bits_loop.body p.1 p.2)
        (d, c) := by
  show Aeneas.Std.loop (fun p => Aegis.HasAlternatingBits.has_alternating_bits_loop.body p.1 p.2) (x, prev) = _
  conv_lhs => rw [loop_unfold]
  have hgt : x > 0#i64 := by rw [gt_iff_val]; simpa using hx
  have hbody : Aegis.HasAlternatingBits.has_alternating_bits_loop.body x prev
      = ok (cont (d, c)) := by
    unfold Aegis.HasAlternatingBits.has_alternating_bits_loop.body
    rw [if_pos (by rw [gt_iff_val]; simpa using hx)]
    simp only [hm, hd, bind_ok]
    rw [if_neg (by rw [eq_iff_val]; exact fun he => hprev he)]
  rw [hbody]
  simp only [bind_ok]

end Aegis.HasAlternatingBits

namespace AegisSpec

/-- Helper: an `I64` built from an integer with an explicit bound proof. -/
def i64mk (k : ℤ) (h : IScalar.cMin IScalarTy.I64 ≤ k ∧
    k ≤ IScalar.cMax IScalarTy.I64) : Aeneas.Std.I64 :=
  Aeneas.Std.I64.ofInt k h

/-- `i64mk` depends only on the value. -/
lemma i64mk_congr {k1 k2 : ℤ}
    (h1 : IScalar.cMin IScalarTy.I64 ≤ k1 ∧ k1 ≤ IScalar.cMax IScalarTy.I64)
    (h2 : IScalar.cMin IScalarTy.I64 ≤ k2 ∧ k2 ≤ IScalar.cMax IScalarTy.I64)
    (hk : k1 = k2) : i64mk k1 h1 = i64mk k2 h2 := by
  subst hk; rfl

/-- The `.val` of `i64mk k h` is `k`. -/
lemma i64mk_val (k : ℤ) (h : IScalar.cMin IScalarTy.I64 ≤ k ∧
    k ≤ IScalar.cMax IScalarTy.I64) :
    (i64mk k h).val = k := by
  unfold i64mk
  apply Aeneas.Std.IScalar.ofInt_val_eq

/-- Reduce `x % i64mk k` to integer `%`. -/
lemma mod_reduce_core (x : Aeneas.Std.I64) (k : ℤ)
    (hk0 : k ≠ 0)
    (hkm : IScalar.cMin IScalarTy.I64 ≤ k ∧
      k ≤ IScalar.cMax IScalarTy.I64)
    (hxm : IScalar.cMin IScalarTy.I64 ≤ x.val % k ∧
      x.val % k ≤ IScalar.cMax IScalarTy.I64)
    (hxnn : 0 ≤ x.val) :
    x % i64mk k hkm = ok (i64mk (x.val % k) hxm) := by
  show Aeneas.Std.IScalar.rem x (i64mk k hkm) = _
  rw [Aeneas.Std.IScalar.rem]
  have hcond : (((i64mk k hkm : Aeneas.Std.I64).val != (0 : ℤ))) = true := by
    rw [i64mk_val]; exact decide_eq_true_eq.mpr hk0
  rw [if_pos hcond]
  congr 1
  apply IScalar.val_eq_imp_iff.mpr
  show (x.bv.srem (i64mk k hkm).bv).toInt = (i64mk (x.val % k) hxm).bv.toInt
  rw [BitVec.toInt_srem]
  have hkval : (i64mk k hkm).bv.toInt = k := by
    show (i64mk k hkm).val = k; exact i64mk_val k hkm
  have hmval : (i64mk (x.val % k) hxm).bv.toInt = x.val % k := by
    show (i64mk (x.val % k) hxm).val = x.val % k; exact i64mk_val _ hxm
  rw [hkval, hmval]
  show x.bv.toInt.tmod k = x.val % k
  have hxv : x.bv.toInt = x.val := rfl
  rw [hxv, Int.tmod_eq_emod_of_nonneg hxnn]

/-- Reduce `x / i64mk 2` to integer `/`. -/
lemma div_reduce_core (x : Aeneas.Std.I64)
    (hkm : IScalar.cMin IScalarTy.I64 ≤ (2 : ℤ) ∧
      (2 : ℤ) ≤ IScalar.cMax IScalarTy.I64)
    (hxm : IScalar.cMin IScalarTy.I64 ≤ x.val / 2 ∧
      x.val / 2 ≤ IScalar.cMax IScalarTy.I64)
    (hxnn : 0 ≤ x.val) :
    x / i64mk 2 hkm = ok (i64mk (x.val / 2) hxm) := by
  show Aeneas.Std.IScalar.div x (i64mk 2 hkm) = _
  rw [Aeneas.Std.IScalar.div]
  have hcond : (((i64mk 2 hkm : Aeneas.Std.I64).val != (0 : ℤ))) = true := by
    rw [i64mk_val]; decide
  rw [if_pos hcond]
  have hguard : ¬(decide ((x.val : ℤ) = IScalar.min IScalarTy.I64) &&
      decide ((i64mk 2 hkm : Aeneas.Std.I64).val = -1)) = true := by
    have h2 : decide ((i64mk 2 hkm : Aeneas.Std.I64).val = -1) = false := by
      simp only [i64mk_val]; decide
    rw [h2]; simp
  rw [if_pos hguard]
  congr 1
  apply IScalar.val_eq_imp_iff.mpr
  show (x.bv.sdiv (i64mk 2 hkm).bv).toInt = (i64mk (x.val / 2) hxm).bv.toInt
  rw [BitVec.toInt_sdiv_of_ne_or_ne]
  · have hkval : (i64mk 2 hkm).bv.toInt = 2 := by
      show (i64mk 2 hkm).val = 2; exact i64mk_val 2 hkm
    have hmval : (i64mk (x.val / 2) hxm).bv.toInt = x.val / 2 := by
      show (i64mk (x.val / 2) hxm).val = x.val / 2; exact i64mk_val _ hxm
    rw [hkval, hmval]
    show x.bv.toInt.tdiv 2 = x.val / 2
    have hxv : x.bv.toInt = x.val := rfl
    rw [hxv, Int.tdiv_eq_ediv_of_nonneg hxnn]
  · right
    show (i64mk 2 hkm).bv ≠ (-1 : BitVec 64)
    intro hbad
    have hh : (i64mk 2 hkm).val = (-1 : BitVec 64).toInt := by
      show (i64mk 2 hkm).bv.toInt = (-1 : BitVec 64).toInt; rw [hbad]
    rw [i64mk_val] at hh
    revert hh; decide

/-- The bounds predicate for `2` holds. -/
lemma bound_two :
    IScalar.cMin IScalarTy.I64 ≤ (2 : ℤ) ∧
      (2 : ℤ) ≤ IScalar.cMax IScalarTy.I64 := by
  have hmin : IScalar.cMin IScalarTy.I64 = -2 ^ 63 := by decide
  have hmax : IScalar.cMax IScalarTy.I64 = 2 ^ 63 - 1 := by decide
  rw [hmin, hmax]; norm_num

/-- The numeral `2#i64` equals `i64mk 2 bound_two`. -/
lemma two_eq_i64mk :
    (2#i64) = i64mk 2 bound_two := by
  rfl

end AegisSpec

end -- Aegis.HasAlternatingBits.HasAltBitsHelpers

/-!
# Specifications of `Aegis.HasAlternatingBits.has_alternating_bits`

LeetCode problem `binary-number-with-alternating-bits`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

  namespace AegisSpec.HasAlternatingBits

def i64mkTest (k : ℤ)
    (h : IScalar.cMin IScalarTy.I64 ≤ k ∧
      k ≤ IScalar.cMax IScalarTy.I64) : Aeneas.Std.I64 :=
  Aeneas.Std.I64.ofInt k h

  def bitAt (m : ℤ) (i : ℕ) : ℤ := (m / (2 : ℤ) ^ i) % 2

  def IsBitLength (m : ℤ) (k : ℕ) : Prop :=
    0 < k ∧ (2 : ℤ) ^ (k - 1) ≤ m ∧ m < (2 : ℤ) ^ k

  def AlternatesUpTo (m : ℤ) (k : ℕ) : Prop :=
    ∀ i : ℕ, i + 1 < k → bitAt m i ≠ bitAt m (i + 1)

  def HasAlternatingDigits (m : ℤ) : Prop :=
    ∀ k : ℕ, IsBitLength m k → AlternatesUpTo m k

  def pow2DivThree (k : ℕ) : ℤ := ((2 : ℤ) ^ (k + 1)) / 3

lemma i64_val_bounds (n : Aeneas.Std.I64) : -2 ^ 63 ≤ n.val ∧ n.val ≤ 2 ^ 63 - 1 := by
    have h1 := @BitVec.le_toInt 64 n.bv
    have h2 := @BitVec.toInt_lt 64 n.bv
    simp only [Aeneas.Std.IScalar.val] at h1 h2 ⊢
    norm_num at h1 h2 ⊢
    omega

  def i64OfInt (x : ℤ) (h : -2 ^ 63 ≤ x ∧ x ≤ 2 ^ 63 - 1) : Aeneas.Std.I64 :=
    Aeneas.Std.I64.ofInt x (by
      have hmin : IScalar.cMin IScalarTy.I64 = -2 ^ 63 := by decide
      have hmax : IScalar.cMax IScalarTy.I64 = 2 ^ 63 - 1 := by decide
      omega)

  def halfI64 (n : Aeneas.Std.I64) : Aeneas.Std.I64 :=
    i64OfInt (n.val / 2) (by
      have hb := i64_val_bounds n
      omega)

  def doubleI64 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : 2 * n.val ≤ 2 ^ 31 - 1) :
      Aeneas.Std.I64 :=
    i64OfInt (2 * n.val) (by omega)

  /-- The call has_alternating_bits n returns a result r (it does not fail), and r = true if and only if the following holds: let k be the unique positive integer with 2^(k-1) <= n < 2^k, and for 0 <= i < k let bit_i = (n / 2^i) mod 2 (integer division and remainder). Then for every i with 0 <= i < k-1, bit_i != bit_{i+1}.
    Preconditions: 1 <= n <= 2^31 - 1. -/
  theorem spec_1 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1) :
      ∃ r, Aegis.HasAlternatingBits.has_alternating_bits n = ok r ∧
        (r = true ↔ HasAlternatingDigits n.val) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1), ∃ r, Aegis.HasAlternatingBits.has_alternating_bits n = ok r ∧
          (r = true ↔ HasAlternatingDigits n.val)) := by
    sorry

  /-- The call has_alternating_bits n returns a result of type Bool; it does not fail.
    Preconditions: 1 <= n <= 2^31 - 1. -/
  theorem spec_2 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1) :
      ∃ r, Aegis.HasAlternatingBits.has_alternating_bits n = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1), ∃ r, Aegis.HasAlternatingBits.has_alternating_bits n = ok r) := by
    sorry

  /-- The call has_alternating_bits n returns true.
    Preconditions: n = 1. -/
  theorem spec_3 (n : Aeneas.Std.I64) (hn : n.val = 1) :
      Aegis.HasAlternatingBits.has_alternating_bits n = ok true := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (hn : n.val = 1), Aegis.HasAlternatingBits.has_alternating_bits n = ok true) := by
    sorry

  /-- The call has_alternating_bits n returns false.
    Preconditions: n = 3. -/
  theorem spec_4 (n : Aeneas.Std.I64) (hn : n.val = 3) :
      Aegis.HasAlternatingBits.has_alternating_bits n = ok false := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (hn : n.val = 3), Aegis.HasAlternatingBits.has_alternating_bits n = ok false) := by
    sorry

  /-- If has_alternating_bits n returns true, then has_alternating_bits (n / 2) returns a result equal to true, where n / 2 is integer division.
    Preconditions: 2 <= n <= 2^31 - 1. -/
  theorem spec_5 (n : Aeneas.Std.I64) (h1 : 2 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
      (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true) :
      ∃ r, Aegis.HasAlternatingBits.has_alternating_bits (halfI64 n) = ok r ∧ r = true := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 2 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
        (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true), ∃ r, Aegis.HasAlternatingBits.has_alternating_bits (halfI64 n) = ok r ∧ r = true) := by
    sorry

  /-- If has_alternating_bits n returns true, then has_alternating_bits (2*n) returns a result equal to true.
    Preconditions: 1 <= n, n is odd, and 2*n <= 2^31 - 1. -/
  lemma doubleI64_val (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : 2 * n.val ≤ 2 ^ 31 - 1) :
      (doubleI64 n h1 h2).val = 2 * n.val := by
    unfold doubleI64 i64OfInt
    apply Aeneas.Std.IScalar.ofInt_val_eq

  theorem spec_6 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val)
      (hodd : ∃ q : ℤ, n.val = 2 * q + 1) (h2 : 2 * n.val ≤ 2 ^ 31 - 1)
      (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true) :
      ∃ r, Aegis.HasAlternatingBits.has_alternating_bits (doubleI64 n h1 h2) = ok r ∧
        r = true := by
    obtain ⟨q, hq⟩ := hodd
    have hq0 : 0 ≤ q := by omega
    set m := doubleI64 n h1 h2 with hm
    have hmval : m.val = 2 * n.val := doubleI64_val n h1 h2
    have hmnn : 0 ≤ m.val := by omega
    clear_value m
    -- bounds facts
    have hmin : IScalar.cMin IScalarTy.I64 = -2 ^ 63 := by decide
    have hmax : IScalar.cMax IScalarTy.I64 = 2 ^ 63 - 1 := by decide
    -- mod and div of m by 2
    have hpos2 : (0:ℤ) ≤ m.val % 2 := Int.emod_nonneg m.val (by norm_num)
    have hlt2 : m.val % 2 < 2 := Int.emod_lt_of_pos m.val (by norm_num)
    have hxm2 : IScalar.cMin IScalarTy.I64 ≤ (m.val % 2 : ℤ) ∧
        (m.val % 2 : ℤ) ≤ IScalar.cMax IScalarTy.I64 :=
      ⟨by rw [hmin]; omega, by rw [hmax]; omega⟩
    have hm2 : m % (2#i64) = ok (AegisSpec.i64mk (m.val % 2 : ℤ) hxm2) := by
      have := AegisSpec.mod_reduce_core m 2 (by norm_num) AegisSpec.bound_two hxm2 hmnn
      rw [AegisSpec.two_eq_i64mk]
      exact this
    have hd2 : m / (2#i64) = ok (AegisSpec.i64mk (m.val / 2)
        ⟨by have hnn : (0:ℤ) ≤ m.val := hmnn; rw [hmin]; omega,
            by have hnn : (0:ℤ) ≤ m.val := hmnn; rw [hmax]; omega⟩) := by
      have := AegisSpec.div_reduce_core m
        ⟨by rw [hmin]; norm_num, by rw [hmax]; norm_num⟩
        ⟨by have hnn : (0:ℤ) ≤ m.val := hmnn; rw [hmin]; omega,
            by have hnn : (0:ℤ) ≤ m.val := hmnn; rw [hmax]; omega⟩ hmnn
      rw [AegisSpec.two_eq_i64mk]
      exact this
    -- reduce has_alternating_bits m
    have hred : Aegis.HasAlternatingBits.has_alternating_bits m =
        Aegis.HasAlternatingBits.has_alternating_bits_loop
          (AegisSpec.i64mk (m.val / 2) ⟨by rw [hmin]; omega, by rw [hmax]; omega⟩)
          (AegisSpec.i64mk (m.val % 2) hxm2) := by
      rw [Aegis.HasAlternatingBits.altbits_reduce m _ _ hm2 hd2]
    -- step the loop once
    have hstep : Aegis.HasAlternatingBits.has_alternating_bits_loop
        (AegisSpec.i64mk (m.val / 2) ⟨by rw [hmin]; omega, by rw [hmax]; omega⟩)
        (AegisSpec.i64mk (m.val % 2) hxm2) =
        Aeneas.Std.loop (fun p => Aegis.HasAlternatingBits.has_alternating_bits_loop.body p.1 p.2)
          (AegisSpec.i64mk q ⟨by rw [hmin]; omega, by rw [hmax]; omega⟩,
            AegisSpec.i64mk 1 ⟨by rw [hmin]; norm_num, by rw [hmax]; norm_num⟩) := by
      apply Aegis.HasAlternatingBits.altbits_step_pos
      · show 0 < (AegisSpec.i64mk (m.val / 2) _).val; rw [AegisSpec.i64mk_val]; omega
      · -- mod of i64mk (m.val/2) by 2 = i64mk 1
        have hbd : IScalar.cMin IScalarTy.I64 ≤ (m.val / 2 : ℤ) ∧
            (m.val / 2 : ℤ) ≤ IScalar.cMax IScalarTy.I64 :=
          ⟨by rw [hmin]; omega, by rw [hmax]; omega⟩
        have := AegisSpec.mod_reduce_core (AegisSpec.i64mk (m.val / 2) hbd) 2 (by norm_num)
          AegisSpec.bound_two
          ⟨by rw [AegisSpec.i64mk_val, hmin]; omega, by rw [AegisSpec.i64mk_val, hmax]; omega⟩ (by
            rw [AegisSpec.i64mk_val]; omega)
        rw [AegisSpec.two_eq_i64mk]
        rw [this]
        exact congrArg ok (AegisSpec.i64mk_congr _ _ (by rw [AegisSpec.i64mk_val]; omega))
      · -- div of i64mk (m.val/2) by 2 = i64mk q
        have hbd : IScalar.cMin IScalarTy.I64 ≤ (m.val / 2 : ℤ) ∧
            (m.val / 2 : ℤ) ≤ IScalar.cMax IScalarTy.I64 :=
          ⟨by rw [hmin]; omega, by rw [hmax]; omega⟩
        have := AegisSpec.div_reduce_core (AegisSpec.i64mk (m.val / 2) hbd)
          AegisSpec.bound_two
          ⟨by rw [AegisSpec.i64mk_val, hmin]; omega,
              by rw [AegisSpec.i64mk_val, hmax]; omega⟩ (by
            rw [AegisSpec.i64mk_val]; omega)
        rw [AegisSpec.two_eq_i64mk]
        rw [this]
        exact congrArg ok (AegisSpec.i64mk_congr _ _ (by rw [AegisSpec.i64mk_val]; omega))
      · show (AegisSpec.i64mk 1 _).val = (AegisSpec.i64mk (m.val / 2) _).val % 2
        rw [AegisSpec.i64mk_val, AegisSpec.i64mk_val]; omega
      · show (AegisSpec.i64mk 1 _).val ≠ (AegisSpec.i64mk (m.val % 2) _).val
        rw [AegisSpec.i64mk_val, AegisSpec.i64mk_val]; omega
    -- separately, reduce has_alternating_bits n
    have hnmod : n % (2#i64) = ok (AegisSpec.i64mk 1
        ⟨by rw [hmin]; norm_num, by rw [hmax]; norm_num⟩) := by
      have := AegisSpec.mod_reduce_core n 2 (by norm_num) AegisSpec.bound_two
        ⟨by rw [hmin]; omega, by rw [hmax]; omega⟩ (by omega)
      rw [AegisSpec.two_eq_i64mk]
      rw [this]
      exact congrArg ok (AegisSpec.i64mk_congr _ _ (by omega))
    have hndiv : n / (2#i64) = ok (AegisSpec.i64mk q
        ⟨by rw [hmin]; omega, by rw [hmax]; omega⟩) := by
      have := AegisSpec.div_reduce_core n
        ⟨by rw [hmin]; norm_num, by rw [hmax]; norm_num⟩
        ⟨by rw [hmin]; omega, by rw [hmax]; omega⟩ (by omega)
      rw [AegisSpec.two_eq_i64mk]
      rw [this]
      exact congrArg ok (AegisSpec.i64mk_congr _ _ (by omega))
    have hredn : Aegis.HasAlternatingBits.has_alternating_bits n =
        Aegis.HasAlternatingBits.has_alternating_bits_loop
          (AegisSpec.i64mk q ⟨by rw [hmin]; omega, by rw [hmax]; omega⟩)
          (AegisSpec.i64mk 1 ⟨by rw [hmin]; norm_num, by rw [hmax]; norm_num⟩) := by
      rw [Aegis.HasAlternatingBits.altbits_reduce n _ _ hnmod hndiv]
    -- combine: h says has_alternating_bits n = ok true
    have hloop : Aegis.HasAlternatingBits.has_alternating_bits_loop
        (AegisSpec.i64mk q ⟨by rw [hmin]; omega, by rw [hmax]; omega⟩)
        (AegisSpec.i64mk 1 ⟨by rw [hmin]; norm_num, by rw [hmax]; norm_num⟩) = ok true := by
      rw [← hredn]; exact h
    refine ⟨true, ?_, rfl⟩
    rw [hred, hstep, ← hloop]
    rfl

  theorem spec_6_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val)
        (hodd : ∃ q : ℤ, n.val = 2 * q + 1) (h2 : 2 * n.val ≤ 2 ^ 31 - 1)
        (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true), ∃ r, Aegis.HasAlternatingBits.has_alternating_bits (doubleI64 n h1 h2) = ok r ∧
          r = true) := by
    sorry

  /-- If has_alternating_bits n returns true, then for every i with 0 <= i <= k-3, where k is the unique positive integer with 2^(k-1) <= n < 2^k, we have ((n / 2^i) mod 2) = ((n / 2^(i+2)) mod 2).
    Preconditions: 1 <= n <= 2^31 - 1. -/
  theorem spec_7 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
      (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true) :
      ∀ k : ℕ, IsBitLength n.val k → ∀ i : ℕ, i + 3 ≤ k → bitAt n.val i = bitAt n.val (i + 2) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
        (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true), ∀ k : ℕ, IsBitLength n.val k → ∀ i : ℕ, i + 3 ≤ k → bitAt n.val i = bitAt n.val (i + 2)) := by
    sorry

  /-- If has_alternating_bits n returns true, then there exists an integer k with 1 <= k <= 31 such that 2^(k-1) <= n < 2^k and n = floor(2^(k+1) / 3), where floor is the greatest integer not exceeding the rational value.
    Preconditions: 1 <= n <= 2^31 - 1. -/
  theorem spec_8 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
      (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true) :
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 31 ∧ IsBitLength n.val k ∧ n.val = pow2DivThree k := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
        (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true), ∃ k : ℕ, 1 ≤ k ∧ k ≤ 31 ∧ IsBitLength n.val k ∧ n.val = pow2DivThree k) := by
    sorry

  /-- If has_alternating_bits n returns true, then n <= 1431655765.
    Preconditions: 1 <= n <= 2^31 - 1. -/
  theorem spec_9 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
      (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true) :
      n.val ≤ 1431655765 := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
        (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true), n.val ≤ 1431655765) := by
    sorry

  end AegisSpec.HasAlternatingBits
