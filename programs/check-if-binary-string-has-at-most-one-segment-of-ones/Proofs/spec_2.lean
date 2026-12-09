import Aegis.CheckOnesSegment.Code.Funs

/-
Proof of `spec_2` (check-if-binary-string-has-at-most-one-segment-of-ones).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckOnesSegment.Terminates

open Aeneas Aeneas.Std Result

namespace AegisSpec.CheckOnesSegment

open Aegis.CheckOnesSegment

theorem uscalar_val_eq_zero {i : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize}
    (h : i.val = 0) : i = 0#usize := UScalar.val_eq_imp_iff.mpr h

/-- If the index is in bounds, `index_usize` returns `ok`. -/
theorem index_usize_ok {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok (s[i]) := by
  unfold Slice.index_usize
  have hs : s[i]? = some s[i] := by
    simp [Slice.getElem?_Usize_eq, Slice.getElem_Usize_eq]
  rw [hs]

/-- The number of bits of the `I64` scalar type is `64`. -/
theorem numBits_I64 : (Aeneas.Std.IScalarTy.I64).numBits = 64 := by decide

/-- The number of bits of the `Usize` scalar type is at least `32`. -/
theorem numBits_Usize_ge : 32 ≤ (Aeneas.Std.UScalarTy.Usize).numBits := by
  have h : (Aeneas.Std.UScalarTy.Usize).numBits = System.Platform.numBits := rfl
  rw [h]
  exact System.Platform.le_numBits

/-- If an integer is within the `I64` range, `tryMk` returns `ok`. -/
theorem iScalar_tryMk_ok (x : ℤ)
    (h1 : -2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) ≤ x)
    (h2 : x < 2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1)) :
    ∃ v, Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x = ok v := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [decide_eq_true_eq]
    exact ⟨h1, h2⟩
  rw [dif_pos hb]
  exact ⟨_, rfl⟩

/-- If a natural is below the bound, `tryMk` returns `ok`. -/
theorem uScalar_tryMk_ok (x : ℕ)
    (h : x < 2 ^ ((Aeneas.Std.UScalarTy.Usize).numBits)) :
    ∃ v, Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize x = ok v := by
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize x = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [decide_eq_true_eq]
    exact h
  rw [dif_pos hb]
  exact ⟨_, rfl⟩

/-- The value of `ofIntCore a h` as an integer is `(a % 2^numBits).toNat`. -/
theorem iScalar_val_ofIntCore (a : ℤ)
    (h0 : 0 ≤ a)
    (h1 : -2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) ≤ a)
    (h2 : a < 2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1)) :
    ((Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) a ⟨h1, h2⟩).val : ℤ)
      = (((a % 2 ^ (Aeneas.Std.IScalarTy.I64).numBits).toNat : ℕ) : ℤ) := by
  set nb := (Aeneas.Std.IScalarTy.I64).numBits with hnb
  have hnb64 : nb = 64 := by rw [hnb, numBits_I64]
  have hnb1 : 1 ≤ nb := by omega
  have hpowpos : (0:ℤ) < 2 ^ nb := by positivity
  have hle_nb : (2:ℤ) ^ (nb - 1) ≤ 2 ^ nb := by
    apply pow_le_pow_right₀ (by norm_num); omega
  set x' := ((a % 2 ^ nb).toNat : ℕ) with hx'
  have hamod : a % 2 ^ nb = a := by
    apply Int.emod_eq_of_lt (by omega) (by omega)
  have ha0 : (0:ℤ) ≤ a := by omega
  have hx'eq : (x' : ℤ) = a := by rw [hx', hamod]; exact Int.toNat_of_nonneg ha0
  have hx'lt : x' < 2 ^ (nb - 1) := by
    have hlt : (x' : ℤ) < 2 ^ (nb - 1) := by rw [hx'eq]; exact h2
    exact_mod_cast hlt
  -- compute the scalar value
  have hb1 : -2 ^ (nb - 1) ≤ a := h1
  have hb2 : a < 2 ^ (nb - 1) := h2
  have hval_eq : (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) a
      ⟨hb1, hb2⟩).val = ((x' : ℕ) : ℤ) := by
    show (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) a _).bv.toInt
      = ((x' : ℕ) : ℤ)
    have htoNat_val : (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) a
        ⟨hb1, hb2⟩).bv.toNat = x' := by
      show ((⟨x', _⟩ : BitVec nb).toNat) = x'
      exact BitVec.val_toFin _
    have hlt2 : 2 * (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) a
        ⟨hb1, hb2⟩).bv.toNat < 2 ^ nb := by
      rw [htoNat_val]
      calc 2 * x' < 2 ^ (nb - 1) + 2 ^ (nb - 1) := by omega
        _ = 2 ^ nb := by
            rw [← two_mul, ← pow_succ']; congr 1
    have := BitVec.toInt_eq_toNat_of_lt hlt2
    rw [this, htoNat_val]
  rw [hval_eq, hx'eq]

/-- If an integer is within the `I64` range, `IScalar.add` on scalars returns `ok`. -/
theorem iScalar_add_ok (x y : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)
    (h0 : 0 ≤ Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) x
        + Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) y)
    (h2 : Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) x
        + Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) y < 2 ^ (64 - 1)) :
    ∃ v, x + y = ok v ∧ Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) v
        = Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) x
          + Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) y := by
  have hapos : 0 ≤ Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) x
      + Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) y := h0
  have haub : Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) x
      + Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) y < 2 ^ (64 - 1) := h2
  -- the value produced by tryMk
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
      (Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) x
        + Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) y)
      ⟨by rw [numBits_I64]; omega, by rw [numBits_I64]; omega⟩, ?_, ?_⟩
  · show Aeneas.Std.IScalar.add x y = _
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos (by
      unfold Aeneas.Std.IScalar.check_bounds
      rw [decide_eq_true_eq]
      exact ⟨by rw [numBits_I64]; omega, by rw [numBits_I64]; omega⟩)]
    rfl
  · have hval := iScalar_val_ofIntCore
        (Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) x
          + Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) y)
        hapos (by rw [numBits_I64]; omega) (by rw [numBits_I64]; omega)
    rw [hval, numBits_I64]
    have hmod : (Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) x
        + Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) y) % 2 ^ 64
        = Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) x
          + Aeneas.Std.IScalar.val (ty := Aeneas.Std.IScalarTy.I64) y := by
      apply Int.emod_eq_of_lt <;> omega
    rw [hmod]
    exact Int.toNat_of_nonneg hapos

/-- If naturals are within range, `UScalar.add` on scalars returns `ok`. -/
theorem uScalar_add_ok (x y : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize)
    (h : x.val + y.val < 2 ^ (Aeneas.Std.UScalarTy.Usize).numBits) :
    ∃ v, x + y = ok v ∧ v.val = x.val + y.val := by
  refine ⟨Aeneas.Std.UScalar.ofNatCore (ty := Aeneas.Std.UScalarTy.Usize) (x.val + y.val) h, ?_, ?_⟩
  · show Aeneas.Std.UScalar.add x y = _
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    rw [dif_pos (by
      unfold Aeneas.Std.UScalar.check_bounds
      rw [decide_eq_true_eq]; exact h)]
    rfl
  · rfl

/-- If there is no underflow, `UScalar.sub` on scalars returns `ok`. -/
theorem uScalar_sub_ok (x y : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize)
    (h : ¬ (x.val < y.val)) :
    ∃ v, x - y = ok v ∧ v.val = (x.val - y.val) % 2 ^ (Aeneas.Std.UScalarTy.Usize).numBits := by
  refine ⟨Aeneas.Std.UScalar.mk (ty := Aeneas.Std.UScalarTy.Usize)
      (BitVec.ofNat _ (x.val - y.val)), ?_, ?_⟩
  · show Aeneas.Std.UScalar.sub (ty := Aeneas.Std.UScalarTy.Usize) x y = _
    unfold Aeneas.Std.UScalar.sub
    rw [if_neg h]
  · show (Aeneas.Std.UScalar.mk (ty := Aeneas.Std.UScalarTy.Usize)
        (BitVec.ofNat _ (x.val - y.val))).val = _
    exact BitVec.toNat_ofNat _ _

/-- When `i < len s` and the invariant holds, the loop body returns `ok (cont (segs1, i2))`
    where `i2 = i + 1` and `(segs1, i2)` again satisfies the invariant. -/
theorem body_ok_cont (s : Slice U8) (segs : I64) (i : Usize)
    (hseg0 : 0 ≤ segs.val) (hseg : segs.val ≤ i.val)
    (hlen_le : (Slice.len s).val ≤ 100)
    (h : i.val < (Slice.len s).val) :
    ∃ segs1 i2, check_ones_segment_loop.body s (Slice.len s) segs i
        = ok (ControlFlow.cont (segs1, i2))
      ∧ i2.val = i.val + 1 ∧ 0 ≤ segs1.val ∧ segs1.val ≤ i2.val := by
  have hi_le : i.val ≤ 100 := le_trans (le_of_lt h) hlen_le
  rw [check_ones_segment_loop.body.eq_def, if_pos (by simpa using h)]
  rw [index_usize_ok s i (by simpa using h)]
  simp only [bind_ok]
  have hlit64 : ((1#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)).val = 1 := by decide
  have hlitU8 : ((1#usize : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize)).val = 1 := by decide
  have hpow63 : (2:ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
  have hpowU : (2:ℕ) ^ 32 ≤ 2 ^ (Aeneas.Std.UScalarTy.Usize).numBits :=
    Nat.pow_le_pow_right (by norm_num) numBits_Usize_ge
  split_ifs with hi49 hi0 hi49_1
  · -- branch A: segs + 1, i = 0
    obtain ⟨v1, hv1, hv1val⟩ := iScalar_add_ok segs (1#i64)
      (by rw [hlit64]; omega) (by rw [hlit64, hpow63]; omega)
    rw [hv1]
    simp only [bind_ok]
    obtain ⟨v2, hv2, hv2val⟩ := uScalar_add_ok i (1#usize) (by rw [hlitU8]; omega)
    rw [hv2]
    simp only [bind_ok]
    refine ⟨v1, v2, rfl, ?_, ?_, ?_⟩
    · rw [hv2val, hlitU8]
    · have : v1.val = segs.val + 1 := by rw [hv1val, hlit64]
      omega
    · have : v1.val = segs.val + 1 := by rw [hv1val, hlit64]
      have hi0val : i.val = 0 := by
        have hz : i = 0#usize := hi0
        rw [hz]; decide
      omega
  · -- branch B: i ≠ 0, so i - 1 is well-defined
    have hi1 : ¬ (i.val < (1 : ℕ)) := by
      intro hlt
      exact hi0 (uscalar_val_eq_zero (by omega))
    obtain ⟨w1, hw1, hw1val⟩ := uScalar_sub_ok i (1#usize) hi1
    rw [hw1]
    simp only [bind_ok]
    have hw1lt : w1.val < (Slice.len s).val := by
      have heq : w1.val = (i.val - (1#usize).val) % 2 ^ (Aeneas.Std.UScalarTy.Usize).numBits :=
        hw1val
      rw [hlitU8] at heq
      have hlt : i.val - 1 < 2 ^ (Aeneas.Std.UScalarTy.Usize).numBits := by
        calc i.val - 1 ≤ i.val := by omega
          _ ≤ 100 := hi_le
          _ < 2 ^ 32 := by norm_num
          _ ≤ 2 ^ (Aeneas.Std.UScalarTy.Usize).numBits := hpowU
      rw [heq, Nat.mod_eq_of_lt hlt]
      omega
    rw [index_usize_ok s w1 hw1lt]
    simp only [bind_ok]
    split_ifs with hne hne
    · -- i3 ≠ 49, segs + 1
      obtain ⟨v1, hv1, hv1val⟩ := iScalar_add_ok segs (1#i64)
        (by rw [hlit64]; omega) (by rw [hlit64, hpow63]; omega)
      rw [hv1]
      obtain ⟨v2, hv2, hv2val⟩ := uScalar_add_ok i (1#usize) (by rw [hlitU8]; omega)
      rw [hv2]
      simp only [bind_ok]
      refine ⟨v1, v2, rfl, ?_, ?_, ?_⟩
      · rw [hv2val, hlitU8]
      · have : v1.val = segs.val + 1 := by rw [hv1val, hlit64]
        omega
      · have : v1.val = segs.val + 1 := by rw [hv1val, hlit64]
        omega
    · -- i3 = 49, ok segs
      obtain ⟨v2, hv2, hv2val⟩ := uScalar_add_ok i (1#usize) (by rw [hlitU8]; omega)
      rw [hv2]
      simp only [bind_ok]
      refine ⟨segs, v2, rfl, ?_, hseg0, ?_⟩
      · rw [hv2val, hlitU8]
      · omega
  · -- branch C
    obtain ⟨v2, hv2, hv2val⟩ := uScalar_add_ok i (1#usize) (by rw [hlitU8]; omega)
    rw [hv2]
    simp only [bind_ok]
    refine ⟨segs, v2, rfl, ?_, hseg0, ?_⟩
    · rw [hv2val, hlitU8]
    · omega

/-- The loop terminates and returns `ok v` for any `segs, i` with the invariant
    `0 ≤ segs.val ≤ i.val`, provided `i.val < len s` keeps arithmetic in range.
    We induct on the distance from `i` to `len s`. -/
theorem loop_ok (s : Slice U8) (hlen_le : (Slice.len s).val ≤ 100) :
    ∀ (k : ℕ) (segs : I64) (i : Usize),
      ((Slice.len s).val - i.val = k) → 0 ≤ segs.val → segs.val ≤ i.val →
      ∃ v, check_ones_segment_loop s (Slice.len s) segs i = ok v := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro segs i hk hseg0 hseg
    by_cases hlt : i.val < (Slice.len s).val
    · -- body returns ok (cont (segs1, i2)), recurse at i2 = i+1
      obtain ⟨segs1, i2, hbody, hi2eq, hi2_0, hi2_le⟩ :=
        body_ok_cont s segs i hseg0 hseg hlen_le hlt
      -- distance to len strictly decreases
      have hrec : ∃ v, check_ones_segment_loop s (Slice.len s) segs1 i2 = ok v := by
        apply ih ((Slice.len s).val - i2.val) (by omega) segs1 i2 rfl hi2_0 hi2_le
      obtain ⟨v, hv⟩ := hrec
      -- the loop at (segs, i) reduces to the loop at (segs1, i2)
      refine ⟨v, ?_⟩
      rw [check_ones_segment_loop.eq_def, Aeneas.Std.loop.eq_def]
      simp only []
      rw [hbody]
      simp only [bind_ok]
      exact hv
    · -- i.val ≥ len s, body returns ok (done segs)
      have hbody : check_ones_segment_loop.body s (Slice.len s) segs i
          = ok (ControlFlow.done segs) := by
        rw [check_ones_segment_loop.body.eq_def, if_neg (by omega)]
      refine ⟨segs, ?_⟩
      rw [check_ones_segment_loop.eq_def, Aeneas.Std.loop.eq_def]
      simp only []
      rw [hbody]
      simp only [bind_ok]

end AegisSpec.CheckOnesSegment

end -- Aegis.CheckOnesSegment.Terminates

/-!
# Specifications of `Aegis.CheckOnesSegment.check_ones_segment`

LeetCode problem `check-if-binary-string-has-at-most-one-segment-of-ones`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.CheckOnesSegment

  def byteAt (s : Slice U8) (i : Nat) : Option Nat := (s.val[i]?).map (fun b => b.val)

  def isOne (s : Slice U8) (i : Nat) : Prop := byteAt s i = some 49

  def isZero (s : Slice U8) (i : Nat) : Prop := byteAt s i = some 48

  def isBit (s : Slice U8) (i : Nat) : Prop := byteAt s i = some 48 ∨ byteAt s i = some 49

  instance instDecidableIsOne (s : Slice U8) (i : Nat) : Decidable (isOne s i) := by
    unfold isOne; infer_instance

  instance instDecidableIsZero (s : Slice U8) (i : Nat) : Decidable (isZero s i) := by
    unfold isZero; infer_instance

  instance instDecidableIsBit (s : Slice U8) (i : Nat) : Decidable (isBit s i) := by
    unfold isBit; infer_instance

  def IsMaximalOnesSegment (s : Slice U8) (l r : Nat) : Prop :=
    l ≤ r ∧ r < s.val.length ∧
      (∀ i, l ≤ i → i ≤ r → isOne s i) ∧
      (l = 0 ∨ isZero s (l - 1)) ∧
      (r = s.val.length - 1 ∨ isZero s (r + 1))

  def numOnesSegments (s : Slice U8) : Nat :=
    (List.range s.val.length).countP
      (fun i => decide (isOne s i ∧ (i = 0 ∨ isZero s (i - 1))))

  def numZeroOne (s : Slice U8) : Nat :=
    (List.range (s.val.length - 1)).countP
      (fun i => decide (isZero s i ∧ isOne s (i + 1)))

  def IsInsertZeros (s s' : Slice U8) : Prop :=
    ∃ φ : Nat → Nat,
      s.val.length < s'.val.length ∧
        φ 0 = 0 ∧
        (∀ i, i < s.val.length → φ i < s'.val.length ∧ byteAt s' (φ i) = byteAt s i) ∧
        (∀ i j, i < j → j < s.val.length → φ i < φ j) ∧
        (∀ i, i < s'.val.length → (∃ j, j < s.val.length ∧ φ j = i) ∨ isZero s' i)

  /-- Whenever check_ones_segment returns a result r, r = true if and only if s contains at most one maximal contiguous segment of ones. A maximal contiguous segment of ones is a pair (l, r) with 0 <= l <= r < len(s) such that s[i] = '1' for every i with l <= i <= r, l = 0 or s[l-1] = '0', and r = len(s)-1 or s[r+1] = '0'. Equivalently, r = false exactly when there are two distinct such maximal segments.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; for every i with 0 <= i < len(s), s[i] is the ASCII byte 48 ('0') or 49 ('1'); and s[0] = 49 ('1'). -/
  theorem spec_1 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
        (r = true ↔ numOnesSegments s ≤ 1) ∧
          (r = false ↔
            ∃ l₁ r₁ l₂ r₂,
              IsMaximalOnesSegment s l₁ r₁ ∧ IsMaximalOnesSegment s l₂ r₂ ∧
                (l₁, r₁) ≠ (l₂, r₂)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
          (r = true ↔ numOnesSegments s ≤ 1) ∧
            (r = false ↔
              ∃ l₁ r₁ l₂ r₂,
                IsMaximalOnesSegment s l₁ r₁ ∧ IsMaximalOnesSegment s l₂ r₂ ∧
                  (l₁, r₁) ≠ (l₂, r₂))) := by
    sorry

  /-- The function check_ones_segment returns a result r (it does not fail, overflow, or panic) for every s satisfying the preconditions.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. -/
  theorem spec_2 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0) :
      ∃ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r := by
    obtain ⟨v, hv⟩ := loop_ok s hlen_le ((Slice.len s).val - (0#usize).val)
      0#i64 0#usize rfl (by decide) (by decide)
    refine ⟨v <= 1#i64, ?_⟩
    unfold Aegis.CheckOnesSegment.check_ones_segment
    simp only [hv, bind_ok]

  theorem spec_2_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0), ∃ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r) := by
    sorry

  /-- Whenever check_ones_segment returns true, there exists an integer m with 1 <= m <= len(s) such that s[i] = '1' for every i with 0 <= i < m, and s[i] = '0' for every i with m <= i < len(s).
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. -/
  theorem spec_3 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r → r = true →
        ∃ m, 1 ≤ m ∧ m ≤ s.val.length ∧
          (∀ i, i < m → isOne s i) ∧
          (∀ i, m ≤ i → i < s.val.length → isZero s i) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r → r = true →
          ∃ m, 1 ≤ m ∧ m ≤ s.val.length ∧
            (∀ i, i < m → isOne s i) ∧
            (∀ i, m ≤ i → i < s.val.length → isZero s i)) := by
    sorry

  /-- Whenever check_ones_segment returns false, there exist indices j and k with 0 < j < k < len(s) such that s[j] = '0' and s[k] = '1'.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. -/
  theorem spec_4 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r → r = false →
        ∃ j k, 0 < j ∧ j < k ∧ k < s.val.length ∧ isZero s j ∧ isOne s k := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r → r = false →
          ∃ j k, 0 < j ∧ j < k ∧ k < s.val.length ∧ isZero s j ∧ isOne s k) := by
    sorry

  /-- If there exist indices j and k with 0 < j < k < len(s) such that s[j] = '0' and s[k] = '1', then whenever check_ones_segment returns a result r, r = false.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. -/
  theorem spec_5 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0)
      (hwit : ∃ j k, 0 < j ∧ j < k ∧ k < s.val.length ∧ isZero s j ∧ isOne s k) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r → r = false := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0)
        (hwit : ∃ j k, 0 < j ∧ j < k ∧ k < s.val.length ∧ isZero s j ∧ isOne s k), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r → r = false) := by
    sorry

  /-- Whenever check_ones_segment returns a result r: if no byte of s equals '0', then r = true; otherwise, letting z be the least index with s[z] = '0', r = true if and only if s[i] = '0' for every i with z <= i < len(s).
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. -/
  theorem spec_6 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
        ((∀ i, i < s.val.length → ¬ isZero s i) → r = true) ∧
          (∀ z, isZero s z → (∀ i, i < z → ¬ isZero s i) →
            (r = true ↔ ∀ i, z ≤ i → i < s.val.length → isZero s i)) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
          ((∀ i, i < s.val.length → ¬ isZero s i) → r = true) ∧
            (∀ z, isZero s z → (∀ i, i < z → ¬ isZero s i) →
              (r = true ↔ ∀ i, z ≤ i → i < s.val.length → isZero s i))) := by
    sorry

  /-- Let s' be the string obtained by appending n bytes equal to '0' to s. If check_ones_segment returns r on s and r' on s', then r = r'.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. Let n >= 0 be such that len(s)+n <= 100. -/
  theorem spec_7 (s s' : Slice U8) (n : Nat)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0)
      (hn : s.val.length + n ≤ 100)
      (hs' : s'.val = s.val ++ List.replicate n 48#u8) :
      ∀ r r', Aegis.CheckOnesSegment.check_ones_segment s = ok r →
        Aegis.CheckOnesSegment.check_ones_segment s' = ok r' → r = r' := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (s s' : Slice U8) (n : Nat)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0)
        (hn : s.val.length + n ≤ 100)
        (hs' : s'.val = s.val ++ List.replicate n 48#u8), ∀ r r', Aegis.CheckOnesSegment.check_ones_segment s = ok r →
          Aegis.CheckOnesSegment.check_ones_segment s' = ok r' → r = r') := by
    sorry

  /-- Let s' be the string obtained by prepending one byte equal to '1' to s, so s'[0]='1' and s'[i+1]=s[i] for 0 <= i < len(s). If check_ones_segment returns r on s and r' on s', then r = r'.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. Also len(s) <= 99. -/
  theorem spec_8 (s s' : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0)
      (hlen99 : s.val.length ≤ 99)
      (hs' : s'.val = 49#u8 :: s.val) :
      ∀ r r', Aegis.CheckOnesSegment.check_ones_segment s = ok r →
        Aegis.CheckOnesSegment.check_ones_segment s' = ok r' → r = r' := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (s s' : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0)
        (hlen99 : s.val.length ≤ 99)
        (hs' : s'.val = 49#u8 :: s.val), ∀ r r', Aegis.CheckOnesSegment.check_ones_segment s = ok r →
          Aegis.CheckOnesSegment.check_ones_segment s' = ok r' → r = r') := by
    sorry

  /-- For the concatenation s ++ t, whenever check_ones_segment returns a result r, r = false.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; s[0] = '1'; and check_ones_segment returns false on s. Let t be any byte sequence of length m with every byte '0' or '1' and len(s)+m <= 100. -/
  theorem spec_9 (s s' : Slice U8) (t : List U8) (m : Nat)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0)
      (hfalse : Aegis.CheckOnesSegment.check_ones_segment s = ok false)
      (ht_len : t.length = m)
      (ht_bits : ∀ b, b ∈ t → b.val = 48 ∨ b.val = 49)
      (hlen : s.val.length + m ≤ 100)
      (hs' : s'.val = s.val ++ t) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s' = ok r → r = false := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (s s' : Slice U8) (t : List U8) (m : Nat)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0)
        (hfalse : Aegis.CheckOnesSegment.check_ones_segment s = ok false)
        (ht_len : t.length = m)
        (ht_bits : ∀ b, b ∈ t → b.val = 48 ∨ b.val = 49)
        (hlen : s.val.length + m ≤ 100)
        (hs' : s'.val = s.val ++ t), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s' = ok r → r = false) := by
    sorry

  /-- Whenever check_ones_segment returns a result r on s', r = false.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; s[0] = '1'; and check_ones_segment returns false on s. Let s' be any string obtained from s by inserting one or more bytes equal to '0' at positions strictly greater than 0, with len(s') <= 100. -/
  theorem spec_10 (s s' : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0)
      (hfalse : Aegis.CheckOnesSegment.check_ones_segment s = ok false)
      (hlen' : s'.val.length ≤ 100)
      (hins : IsInsertZeros s s') :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s' = ok r → r = false := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (s s' : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0)
        (hfalse : Aegis.CheckOnesSegment.check_ones_segment s = ok false)
        (hlen' : s'.val.length ≤ 100)
        (hins : IsInsertZeros s s'), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s' = ok r → r = false) := by
    sorry

  /-- Let s0 be the string obtained from s by deleting every byte equal to '0'. Then s0 is nonempty, every byte of s0 is '1', and whenever check_ones_segment returns a result r on s0, r = true.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; s[0] = '1'; and check_ones_segment returns true on s. -/
  theorem spec_11 (s s0 : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0)
      (htrue : Aegis.CheckOnesSegment.check_ones_segment s = ok true)
      (hs0 : s0.val = s.val.filter (fun b => b.val != 48)) :
      1 ≤ s0.val.length ∧
        (∀ i, i < s0.val.length → isOne s0 i) ∧
        (∀ r, Aegis.CheckOnesSegment.check_ones_segment s0 = ok r → r = true) := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (s s0 : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0)
        (htrue : Aegis.CheckOnesSegment.check_ones_segment s = ok true)
        (hs0 : s0.val = s.val.filter (fun b => b.val != 48)), 1 ≤ s0.val.length ∧
          (∀ i, i < s0.val.length → isOne s0 i) ∧
          (∀ r, Aegis.CheckOnesSegment.check_ones_segment s0 = ok r → r = true)) := by
    sorry

  /-- The function check_ones_segment returns true on s.
    Preconditions: m and n are integers with 1 <= m, 0 <= n, and m+n <= 100. s is the binary string of length m+n with s[i] = '1' for 0 <= i < m and s[i] = '0' for m <= i < m+n. -/
  theorem spec_12 (s : Slice U8) (m n : Nat)
      (hm : 1 ≤ m) (hn : 0 ≤ n) (hsum : m + n ≤ 100)
      (hlen : s.val.length = m + n)
      (hones : ∀ i, i < m → isOne s i)
      (hzeros : ∀ i, m ≤ i → i < m + n → isZero s i) :
      Aegis.CheckOnesSegment.check_ones_segment s = ok true := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (s : Slice U8) (m n : Nat)
        (hm : 1 ≤ m) (hn : 0 ≤ n) (hsum : m + n ≤ 100)
        (hlen : s.val.length = m + n)
        (hones : ∀ i, i < m → isOne s i)
        (hzeros : ∀ i, m ≤ i → i < m + n → isZero s i), Aegis.CheckOnesSegment.check_ones_segment s = ok true) := by
    sorry

  /-- The function check_ones_segment returns false on s.
    Preconditions: a, b, c are integers with 1 <= a, 1 <= b, 1 <= c, and a+b+c <= 100. s is the binary string of length a+b+c with s[i] = '1' for 0 <= i < a, s[i] = '0' for a <= i < a+b, and s[i] = '1' for a+b <= i < a+b+c. -/
  theorem spec_13 (s : Slice U8) (a b c : Nat)
      (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hsum : a + b + c ≤ 100)
      (hlen : s.val.length = a + b + c)
      (h₁ : ∀ i, i < a → isOne s i)
      (h₂ : ∀ i, a ≤ i → i < a + b → isZero s i)
      (h₃ : ∀ i, a + b ≤ i → i < a + b + c → isOne s i) :
      Aegis.CheckOnesSegment.check_ones_segment s = ok false := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (s : Slice U8) (a b c : Nat)
        (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hsum : a + b + c ≤ 100)
        (hlen : s.val.length = a + b + c)
        (h₁ : ∀ i, i < a → isOne s i)
        (h₂ : ∀ i, a ≤ i → i < a + b → isZero s i)
        (h₃ : ∀ i, a + b ≤ i → i < a + b + c → isOne s i), Aegis.CheckOnesSegment.check_ones_segment s = ok false) := by
    sorry

  /-- Whenever check_ones_segment returns a result r, the number of maximal contiguous segments of ones in s is exactly 1 if r = true, and is at least 2 if r = false.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. -/
  theorem spec_14 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
        (r = true → numOnesSegments s = 1) ∧ (r = false → 2 ≤ numOnesSegments s) := by
    sorry

  theorem spec_14_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
          (r = true → numOnesSegments s = 1) ∧ (r = false → 2 ≤ numOnesSegments s)) := by
    sorry

  /-- Whenever check_ones_segment returns a result r, the number of maximal contiguous segments of ones in s is 1 + the number of indices i with 0 <= i < len(s)-1, s[i] = '0', and s[i+1] = '1'. In particular, r = true exactly when this number is 1, and r = false exactly when it is at least 2.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. -/
  theorem spec_15 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
        numOnesSegments s = 1 + numZeroOne s ∧
          (r = true ↔ numOnesSegments s = 1) ∧
          (r = false ↔ 2 ≤ numOnesSegments s) := by
    sorry

  theorem spec_15_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
          numOnesSegments s = 1 + numZeroOne s ∧
            (r = true ↔ numOnesSegments s = 1) ∧
            (r = false ↔ 2 ≤ numOnesSegments s)) := by
    sorry

  end AegisSpec.CheckOnesSegment
