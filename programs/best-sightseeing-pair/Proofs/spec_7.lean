import Aegis.MaxScoreSightseeingPair.Code.Funs

/-
Proof of `spec_7` (best-sightseeing-pair).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.MaxScoreSightseeingPair.max_score_sightseeing_pair`

LeetCode problem `best-sightseeing-pair`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
  open Aegis.MaxScoreSightseeingPair

namespace AegisSpec.MaxScoreSightseeingPair




  /-- Whenever the function returns a result r, r is the maximum of the set { values[i] + values[j] + i - j | 0 <= i < j < len(values) }. Equivalently, for every i and j with 0 <= i < j < len(values), values[i] + values[j] + i - j <= r, and there exist i and j with 0 <= i < j < len(values) such that values[i] + values[j] + i - j = r.
    Preconditions: len(values) >= 2 and len(values) <= 50000, and for every i with 0 <= i < len(values), 1 <= values[i] <= 1000. All indices are 0-based. -/
  theorem spec_1 (values : Slice Std.I64)
      (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
      (hval : ∀ (i : ℕ) (hi : i < values.val.length),
        1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000) :
      ∀ r, max_score_sightseeing_pair values = ok r →
        (∀ (i j : ℕ) (hij : i < j) (hj : j < values.val.length),
          (values.val[i]).val + (values.val[j]).val + (i : ℤ) - (j : ℤ) ≤ r) ∧
        (∃ (i j : ℕ) (_hij : i < j) (_hj : j < values.val.length),
          (values.val[i]).val + (values.val[j]).val + (i : ℤ) - (j : ℤ) = r) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (values : Slice Std.I64)
        (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
        (hval : ∀ (i : ℕ) (hi : i < values.val.length),
          1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000), ∀ r, max_score_sightseeing_pair values = ok r →
          (∀ (i j : ℕ) (hij : i < j) (hj : j < values.val.length),
            (values.val[i]).val + (values.val[j]).val + (i : ℤ) - (j : ℤ) ≤ r) ∧
          (∃ (i j : ℕ) (_hij : i < j) (_hj : j < values.val.length),
            (values.val[i]).val + (values.val[j]).val + (i : ℤ) - (j : ℤ) = r)) := by
    sorry

  /-- The function returns a result r for every input satisfying the preconditions; it does not panic, access out of bounds, or overflow.
    Preconditions: len(values) >= 2 and len(values) <= 50000, and for every i with 0 <= i < len(values), 1 <= values[i] <= 1000. -/
  theorem spec_2 (values : Slice Std.I64)
      (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
      (hval : ∀ (i : ℕ) (hi : i < values.val.length),
        1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000) :
      ∃ r, max_score_sightseeing_pair values = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (values : Slice Std.I64)
        (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
        (hval : ∀ (i : ℕ) (hi : i < values.val.length),
          1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000), ∃ r, max_score_sightseeing_pair values = ok r) := by
    sorry

  /-- Whenever the function returns a result r, for every i and j with 0 <= i < j < len(values), values[i] + values[j] + i - j <= r.
    Preconditions: len(values) >= 2 and len(values) <= 50000, and for every i with 0 <= i < len(values), 1 <= values[i] <= 1000. -/
  theorem spec_3 (values : Slice Std.I64)
      (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
      (hval : ∀ (i : ℕ) (hi : i < values.val.length),
        1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000) :
      ∀ r, max_score_sightseeing_pair values = ok r →
        ∀ (i j : ℕ) (hij : i < j) (hj : j < values.val.length),
          (values.val[i]).val + (values.val[j]).val + (i : ℤ) - (j : ℤ) ≤ r := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (values : Slice Std.I64)
        (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
        (hval : ∀ (i : ℕ) (hi : i < values.val.length),
          1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000), ∀ r, max_score_sightseeing_pair values = ok r →
          ∀ (i j : ℕ) (hij : i < j) (hj : j < values.val.length),
            (values.val[i]).val + (values.val[j]).val + (i : ℤ) - (j : ℤ) ≤ r) := by
    sorry

  /-- Whenever the function returns a result r, there exist indices i and j with 0 <= i < j < len(values) such that r = values[i] + values[j] + i - j.
    Preconditions: len(values) >= 2 and len(values) <= 50000, and for every i with 0 <= i < len(values), 1 <= values[i] <= 1000. -/
  theorem spec_4 (values : Slice Std.I64)
      (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
      (hval : ∀ (i : ℕ) (hi : i < values.val.length),
        1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000) :
      ∀ r, max_score_sightseeing_pair values = ok r →
        ∃ (i j : ℕ) (_hij : i < j) (_hj : j < values.val.length),
          r = (values.val[i]).val + (values.val[j]).val + (i : ℤ) - (j : ℤ) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (values : Slice Std.I64)
        (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
        (hval : ∀ (i : ℕ) (hi : i < values.val.length),
          1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000), ∀ r, max_score_sightseeing_pair values = ok r →
          ∃ (i j : ℕ) (_hij : i < j) (_hj : j < values.val.length),
            r = (values.val[i]).val + (values.val[j]).val + (i : ℤ) - (j : ℤ)) := by
    sorry

  /-- Whenever the function returns a result r, r is the least integer upper bound on the set of pair scores: for every i and j with 0 <= i < j < len(values), values[i] + values[j] + i - j <= r; and for every integer B, if values[i] + values[j] + i - j <= B for every i and j with 0 <= i < j < len(values), then r <= B.
    Preconditions: len(values) >= 2 and len(values) <= 50000, and for every i with 0 <= i < len(values), 1 <= values[i] <= 1000. All indices are 0-based. -/
  theorem spec_5 (values : Slice Std.I64)
      (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
      (hval : ∀ (i : ℕ) (hi : i < values.val.length),
        1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000) :
      ∀ r, max_score_sightseeing_pair values = ok r →
        (∀ (i j : ℕ) (hij : i < j) (hj : j < values.val.length),
          (values.val[i]).val + (values.val[j]).val + (i : ℤ) - (j : ℤ) ≤ r) ∧
        (∀ B : ℤ,
          (∀ (i j : ℕ) (hij : i < j) (hj : j < values.val.length),
            (values.val[i]).val + (values.val[j]).val + (i : ℤ) - (j : ℤ) ≤ B) → r ≤ B) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (values : Slice Std.I64)
        (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
        (hval : ∀ (i : ℕ) (hi : i < values.val.length),
          1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000), ∀ r, max_score_sightseeing_pair values = ok r →
          (∀ (i j : ℕ) (hij : i < j) (hj : j < values.val.length),
            (values.val[i]).val + (values.val[j]).val + (i : ℤ) - (j : ℤ) ≤ r) ∧
          (∀ B : ℤ,
            (∀ (i j : ℕ) (hij : i < j) (hj : j < values.val.length),
              (values.val[i]).val + (values.val[j]).val + (i : ℤ) - (j : ℤ) ≤ B) → r ≤ B)) := by
    sorry

  /-- Whenever the function returns a result r, r <= 2 * M - 1, where M = max { values[i] | 0 <= i < len(values) }.
    Preconditions: len(values) >= 2 and len(values) <= 50000, and for every i with 0 <= i < len(values), 1 <= values[i] <= 1000. -/
  theorem spec_6 (values : Slice Std.I64)
      (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
      (hval : ∀ (i : ℕ) (hi : i < values.val.length),
        1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000) :
      ∀ r, max_score_sightseeing_pair values = ok r → ∀ M : ℤ,
        (∀ (i : ℕ) (hi : i < values.val.length), (values.val[i]'hi).val ≤ M) →
        (∃ (i : ℕ) (hi : i < values.val.length), (values.val[i]'hi).val = M) →
        r ≤ 2 * M - 1 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (values : Slice Std.I64)
        (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
        (hval : ∀ (i : ℕ) (hi : i < values.val.length),
          1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000), ∀ r, max_score_sightseeing_pair values = ok r → ∀ M : ℤ,
          (∀ (i : ℕ) (hi : i < values.val.length), (values.val[i]'hi).val ≤ M) →
          (∃ (i : ℕ) (hi : i < values.val.length), (values.val[i]'hi).val = M) →
          r ≤ 2 * M - 1) := by
    sorry

  private theorem index_usize_eq (v : Slice Std.I64) (i : Usize)
      (h : i.val < v.val.length) :
      Slice.index_usize v i = ok (v.val[i.val]) := by
    unfold Slice.index_usize
    have : v[i]? = some (v.val[i.val]) := List.getElem?_eq_getElem h
    rw [this]

  -- numBits of I64 is 64
  private theorem numBits_I64 : (IScalarTy.I64).numBits = 64 := by decide

  -- bounds predicate for I64
  private theorem bounds_I64 (x : ℤ) (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) :
      -2 ^ ((IScalarTy.I64).numBits - 1) ≤ x ∧ x < 2 ^ ((IScalarTy.I64).numBits - 1) := by
    rw [numBits_I64]
    refine ⟨by simpa using h1, by simpa using h2⟩

  -- ofIntCore val for in-range value
  private theorem val_ofIntCore (x : ℤ) (hx0 : 0 ≤ x) (h2 : x < 2 ^ 63) :
      (@IScalar.ofIntCore (IScalarTy.I64) x (bounds_I64 x (by omega) (by omega))).val = x := by
    have hxlt : x < 2 ^ 64 := by
      have h63 : (2 : ℤ) ^ 63 ≤ 2 ^ 64 := by norm_num
      omega
    have hmod : (x % 2 ^ (64 : ℕ)).toNat = x.toNat := by
      rw [Int.emod_eq_of_lt hx0 hxlt]
    have hval : (@IScalar.ofIntCore (IScalarTy.I64) x
        (bounds_I64 x (by omega) (by omega))).val
        = (x % 2 ^ ((IScalarTy.I64).numBits)).toNat := by
      unfold IScalar.ofIntCore IScalar.val
      rw [BitVec.toInt_eq_toNat_of_lt]
      · rfl
      · show 2 * ((x % 2 ^ ((IScalarTy.I64).numBits)).toNat) < 2 ^ 64
        rw [numBits_I64]
        have hxlt : x < 2 ^ 64 := by
          have h63 : (2 : ℤ) ^ 63 ≤ 2 ^ 64 := by norm_num
          omega
        have hpos : (0 : ℤ) ≤ x := hx0
        have hm : (x % 2 ^ (64 : ℕ)).toNat = x.toNat := by
          rw [Int.emod_eq_of_lt hpos hxlt]
        rw [hm]
        have : x.toNat < 2 ^ 63 := by
          have : x < (2 ^ 63 : ℤ) := h2
          omega
        have h2g : (2 : ℕ) ^ 63 ≤ 2 ^ 64 := by norm_num
        omega
    rw [numBits_I64] at hval
    omega

  -- tryMk returns ok for in-range value
  private theorem tryMk_eq_ok (x : ℤ) (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) :
      IScalar.tryMk IScalarTy.I64 x
        = ok (@IScalar.ofIntCore (IScalarTy.I64) x (bounds_I64 x h1 h2)) := by
    unfold IScalar.tryMk IScalar.tryMkOpt
    have hb : IScalar.check_bounds IScalarTy.I64 x = true := by
      simp only [IScalar.check_bounds, numBits_I64]
      rw [decide_eq_true_eq]
      exact ⟨by simpa using h1, by simpa using h2⟩
    simp only [hb, _root_.dite_true]
    rfl

  private theorem len_eq (v : Slice Std.I64) :
      (Slice.len v).val = v.val.length := by
    unfold Slice.len
    rfl

  private theorem two_lt_pow_numBits_Usize :
      (2 : ℕ) < 2 ^ (Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) := by
    have heq : System.Platform.numBits = 32 ∨ System.Platform.numBits = 64 :=
      System.Platform.numBits_eq
    show (2 : ℕ) < 2 ^ System.Platform.numBits
    rcases heq with h | h <;> rw [h] <;> norm_num

  -- UScalar tryMk returns ok for a value below the modulus (UScalarTy.Usize uses 8+ bits)
  private theorem uscalar_tryMk_eq_ok (n : ℕ)
      (h : n < 2 ^ (Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize)) :
      @Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize n
        = ok (@Aeneas.Std.UScalar.ofNatCore Aeneas.Std.UScalarTy.Usize n h) := by
    unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize n = true := by
      simp only [Aeneas.Std.UScalar.check_bounds, decide_eq_true_eq]
      exact h
    simp only [hb, _root_.dite_true]
    rfl

  /-- Whenever the function returns a result r, r = values[0] + values[1] - 1.
    Preconditions: len(values) = 2, and 1 <= values[0] <= 1000 and 1 <= values[1] <= 1000. -/
  theorem spec_7 (values : Slice Std.I64)
      (hlen : values.val.length = 2)
      (hval0 : 1 ≤ (values.val[0]).val ∧ (values.val[0]).val ≤ 1000)
      (hval1 : 1 ≤ (values.val[1]).val ∧ (values.val[1]).val ≤ 1000) :
      ∀ r, max_score_sightseeing_pair values = ok r →
        r = (values.val[0]).val + (values.val[1]).val - 1 := by
    intro r hr
    have hlen2 : (Slice.len values).val = 2 := by rw [len_eq, hlen]
    unfold max_score_sightseeing_pair at hr
    -- the `if n < 2` condition is false
    have hcond : ¬ ((Slice.len values) <
        (Aeneas.Std.Usize.ofNat (nat_lit 2) (by decide))) := by
      intro h
      have h2 : (Slice.len values).val <
          (Aeneas.Std.Usize.ofNat (nat_lit 2) (by decide)).val := h
      have hv2 : (Aeneas.Std.Usize.ofNat (nat_lit 2) (by decide)).val = 2 := rfl
      rw [hv2, hlen2] at h2
      exact absurd h2 (by norm_num)
    rw [if_neg hcond] at hr
    -- index_usize facts
    have hi0 : Slice.index_usize values (Aeneas.Std.Usize.ofNat (nat_lit 0) (by decide))
        = ok (values.val[0]) := by
      apply index_usize_eq
    have hi1 : Slice.index_usize values (Aeneas.Std.Usize.ofNat (nat_lit 1) (by decide))
        = ok (values.val[1]) := by
      apply index_usize_eq
    rw [hi0, hi1] at hr
    simp only [bind_ok] at hr
    -- abbreviations for the two scalar values
    set v0 : Std.I64 := values.val[0] with hv0def
    set v1 : Std.I64 := values.val[1] with hv1def
    obtain ⟨hv0a, hv0b⟩ := hval0
    obtain ⟨hv1a, hv1b⟩ := hval1
    -- bounds for the sum and for (sum - 1)
    have hbsum1 : -2 ^ 63 ≤ v0.val + v1.val := by omega
    have hbsum2 : v0.val + v1.val < 2 ^ 63 := by omega
    have hb1 : -2 ^ 63 ≤ (v0.val + v1.val) - 1 := by omega
    have hb2 : (v0.val + v1.val) - 1 < 2 ^ 63 := by omega
    -- the add `v0 + v1` reduces to tryMk of the integer sum, hence to ok
    have e1 : (v0 + v1 : Result Std.I64)
        = ok (@IScalar.ofIntCore (IScalarTy.I64) (v0.val + v1.val)
            (bounds_I64 (v0.val + v1.val) hbsum1 hbsum2)) :=
      tryMk_eq_ok (v0.val + v1.val) hbsum1 hbsum2
    rw [e1] at hr
    simp only [bind_ok] at hr
    -- the sub reduces to tryMk, hence to ok
    have hval_sum : (@IScalar.ofIntCore (IScalarTy.I64) (v0.val + v1.val)
            (bounds_I64 (v0.val + v1.val) hbsum1 hbsum2)).val = v0.val + v1.val :=
      val_ofIntCore (v0.val + v1.val) (by omega) hbsum2
    have e2 : (@HSub.hSub _ _ _
          (@Aeneas.Std.instHSubIScalarResult IScalarTy.I64)
          (@IScalar.ofIntCore (IScalarTy.I64) (v0.val + v1.val)
            (bounds_I64 (v0.val + v1.val) hbsum1 hbsum2))
          (1#i64))
          = ok (@IScalar.ofIntCore (IScalarTy.I64) ((v0.val + v1.val) - 1)
              (bounds_I64 ((v0.val + v1.val) - 1) hb1 hb2)) := by
      show IScalar.tryMk IScalarTy.I64
        (_ - _) = _
      have harg : (↑(@IScalar.ofIntCore (IScalarTy.I64) (v0.val + v1.val)
            (bounds_I64 (v0.val + v1.val) hbsum1 hbsum2))
          - ↑(1#i64))
          = (v0.val + v1.val) - 1 := by
        rw [hval_sum]; norm_num
      rw [show IScalar.tryMk IScalarTy.I64
            (↑(@IScalar.ofIntCore (IScalarTy.I64) (v0.val + v1.val)
              (bounds_I64 (v0.val + v1.val) hbsum1 hbsum2))
            - ↑(1#i64))
          = IScalar.tryMk IScalarTy.I64 ((v0.val + v1.val) - 1) from by rw [harg]]
      exact tryMk_eq_ok ((v0.val + v1.val) - 1) hb1 hb2
    rw [e2] at hr
    simp only [bind_ok] at hr
    -- name the final answer value
    set ans0 : Std.I64 := @IScalar.ofIntCore (IScalarTy.I64) ((v0.val + v1.val) - 1)
        (bounds_I64 ((v0.val + v1.val) - 1) hb1 hb2) with hans0def
    have hans0val : ans0.val = v0.val + v1.val - 1 :=
      val_ofIntCore ((v0.val + v1.val) - 1) (by omega) hb2
    -- unfold the loop once
    unfold max_score_sightseeing_pair_loop at hr
    unfold Aeneas.Std.loop at hr
    unfold max_score_sightseeing_pair_loop.body at hr
    -- first iteration: the `if 1#usize < values.len` is true
    have hlt1 : (1#usize : Std.Usize) < values.len := by
      have h1 : (1#usize : Std.Usize).val = 1 := rfl
      have h2 : (1#usize : Std.Usize).val < (values.len).val := by rw [h1, hlen2]; norm_num
      exact h2
    dsimp only at hr
    rw [if_pos hlt1, hi1] at hr
    simp only [bind_ok] at hr
    rw [e1] at hr
    simp only [bind_ok] at hr
    rw [e2] at hr
    simp only [bind_ok, ite_self] at hr
    -- reduce the `v1 + 1#i64` add in the inner do block
    have hbsum3 : -2 ^ 63 ≤ v1.val + 1 := by omega
    have hbsum4 : v1.val + 1 < 2 ^ 63 := by omega
    have e3 : (v1 + 1#i64 : Result Std.I64)
        = ok (@IScalar.ofIntCore (IScalarTy.I64) (v1.val + 1)
            (bounds_I64 (v1.val + 1) hbsum3 hbsum4)) :=
      tryMk_eq_ok (v1.val + 1) hbsum3 hbsum4
    rw [e3] at hr
    simp only [bind_ok] at hr
    -- reduce the two scalar literal additions in the inner do block
    have haddU : (1#usize + 1#usize : Result Std.Usize)
        = ok (@Aeneas.Std.UScalar.ofNatCore Aeneas.Std.UScalarTy.Usize 2 two_lt_pow_numBits_Usize) := by
      show @Aeneas.Std.UScalar.add Aeneas.Std.UScalarTy.Usize _ _ = _
      show @Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize _ = _
      have hval1 : (1#usize : Std.Usize).val = 1 := rfl
      rw [show (@Aeneas.Std.UScalar.val Aeneas.Std.UScalarTy.Usize (1#usize))
            + (@Aeneas.Std.UScalar.val Aeneas.Std.UScalarTy.Usize (1#usize)) = 2 from by rw [hval1]]
      exact uscalar_tryMk_eq_ok 2 two_lt_pow_numBits_Usize
    have haddI : (1#i64 + 1#i64 : Result Std.I64)
        = ok (@IScalar.ofIntCore (IScalarTy.I64) 2 (bounds_I64 2 (by norm_num) (by norm_num))) := by
      show @Aeneas.Std.IScalar.add IScalarTy.I64 _ _ = _
      show @Aeneas.Std.IScalar.tryMk IScalarTy.I64 _ = _
      have hval1 : (1#i64 : Std.I64).val = 1 := rfl
      rw [show (↑(@Aeneas.Std.IScalar.val IScalarTy.I64 (1#i64))
            + ↑(@Aeneas.Std.IScalar.val IScalarTy.I64 (1#i64)) : ℤ) = 2 from by rw [hval1]; norm_num]
      exact tryMk_eq_ok 2 (by norm_num) (by norm_num)
    rw [haddU, haddI] at hr
    simp only [bind_ok] at hr
    -- the loop condition `2 < values.len` is false, so loop terminates
    have hcond2 : ¬ ((@Aeneas.Std.UScalar.ofNatCore Aeneas.Std.UScalarTy.Usize 2 two_lt_pow_numBits_Usize)
        < values.len) := by
      intro h
      have hv : (@Aeneas.Std.UScalar.ofNatCore Aeneas.Std.UScalarTy.Usize 2 two_lt_pow_numBits_Usize).val = 2 := rfl
      have h2 : (@Aeneas.Std.UScalar.ofNatCore Aeneas.Std.UScalarTy.Usize 2 two_lt_pow_numBits_Usize).val
          < (values.len).val := h
      rw [hv, hlen2] at h2
      exact absurd h2 (by norm_num)
    -- the remaining `if current > v0` ite produces ok in both branches
    split at hr
    all_goals (simp only [bind_ok] at hr)
    all_goals (
      unfold Aeneas.Std.loop at hr
      rw [if_neg hcond2] at hr
      simp only [bind_ok] at hr
      rw [Result.ok.injEq] at hr
      subst hr
      exact hans0val)

  theorem spec_7_neg :
      ¬ (∀ (values : Slice Std.I64)
        (hlen : values.val.length = 2)
        (hval0 : 1 ≤ (values.val[0]).val ∧ (values.val[0]).val ≤ 1000)
        (hval1 : 1 ≤ (values.val[1]).val ∧ (values.val[1]).val ≤ 1000), ∀ r, max_score_sightseeing_pair values = ok r →
          r = (values.val[0]).val + (values.val[1]).val - 1) := by
    sorry

  /-- Whenever the function returns a result r, r = values[len(values)-2] + values[len(values)-1] - 1.
    Preconditions: len(values) >= 2 and len(values) <= 50000, and for every i with 0 <= i < len(values), 1 <= values[i] <= 1000, and for every i with 0 <= i < len(values) - 1, values[i] <= values[i+1]. -/
  theorem spec_8 (values : Slice Std.I64)
      (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
      (hval : ∀ (i : ℕ) (hi : i < values.val.length),
        1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000)
      (hsorted : ∀ (i : ℕ) (hi : i + 1 < values.val.length),
        (values.val[i]'(by omega)).val ≤ (values.val[i + 1]'hi).val) :
      ∀ r, max_score_sightseeing_pair values = ok r →
        r = (values.val[values.val.length - 2]).val
            + (values.val[values.val.length - 1]).val - 1 := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (values : Slice Std.I64)
        (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
        (hval : ∀ (i : ℕ) (hi : i < values.val.length),
          1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000)
        (hsorted : ∀ (i : ℕ) (hi : i + 1 < values.val.length),
          (values.val[i]'(by omega)).val ≤ (values.val[i + 1]'hi).val), ∀ r, max_score_sightseeing_pair values = ok r →
          r = (values.val[values.val.length - 2]).val
              + (values.val[values.val.length - 1]).val - 1) := by
    sorry

  /-- For every array values satisfying the preconditions, define rev by len(rev) = len(values) and rev[k] = values[len(values)-1-k] for every k with 0 <= k < len(values). If the function returns r on values and returns r_rev on rev, then r_rev = r.
    Preconditions: len(values) >= 2 and len(values) <= 50000, and for every i with 0 <= i < len(values), 1 <= values[i] <= 1000. -/
  theorem spec_9 (values rev : Slice Std.I64)
      (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
      (hval : ∀ (i : ℕ) (hi : i < values.val.length),
        1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000)
      (hrev_len : rev.val.length = values.val.length)
      (hrev : ∀ (k : ℕ) (hk : k < values.val.length),
        (rev.val[k]'(by rw [hrev_len]; exact hk)).val
          = (values.val[values.val.length - 1 - k]'(by omega)).val) :
      ∀ r r_rev, max_score_sightseeing_pair values = ok r →
        max_score_sightseeing_pair rev = ok r_rev → r_rev = r := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (values rev : Slice Std.I64)
        (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
        (hval : ∀ (i : ℕ) (hi : i < values.val.length),
          1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000)
        (hrev_len : rev.val.length = values.val.length)
        (hrev : ∀ (k : ℕ) (hk : k < values.val.length),
          (rev.val[k]'(by rw [hrev_len]; exact hk)).val
            = (values.val[values.val.length - 1 - k]'(by omega)).val), ∀ r r_rev, max_score_sightseeing_pair values = ok r →
          max_score_sightseeing_pair rev = ok r_rev → r_rev = r) := by
    sorry

  /-- Define shifted by len(shifted) = len(values) and shifted[i] = values[i] + c for every i with 0 <= i < len(values). If the function returns r on values and returns r_c on shifted, then r_c = r + 2*c.
    Preconditions: len(values) >= 2 and len(values) <= 50000, and for every i with 0 <= i < len(values), 1 <= values[i] <= 1000. Also c is an integer such that for every i with 0 <= i < len(values), 1 <= values[i] + c <= 1000. -/
  theorem spec_10 (values shifted : Slice Std.I64) (c : ℤ)
      (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
      (hval : ∀ (i : ℕ) (hi : i < values.val.length),
        1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000)
      (hc : ∀ (i : ℕ) (hi : i < values.val.length),
        1 ≤ (values.val[i]'hi).val + c ∧ (values.val[i]'hi).val + c ≤ 1000)
      (hshifted_len : shifted.val.length = values.val.length)
      (hshifted : ∀ (k : ℕ) (hk : k < values.val.length),
        (shifted.val[k]'(by rw [hshifted_len]; exact hk)).val
          = (values.val[k]'hk).val + c) :
      ∀ r r_c, max_score_sightseeing_pair values = ok r →
        max_score_sightseeing_pair shifted = ok r_c → r_c = r + 2 * c := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (values shifted : Slice Std.I64) (c : ℤ)
        (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
        (hval : ∀ (i : ℕ) (hi : i < values.val.length),
          1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000)
        (hc : ∀ (i : ℕ) (hi : i < values.val.length),
          1 ≤ (values.val[i]'hi).val + c ∧ (values.val[i]'hi).val + c ≤ 1000)
        (hshifted_len : shifted.val.length = values.val.length)
        (hshifted : ∀ (k : ℕ) (hk : k < values.val.length),
          (shifted.val[k]'(by rw [hshifted_len]; exact hk)).val
            = (values.val[k]'hk).val + c), ∀ r r_c, max_score_sightseeing_pair values = ok r →
          max_score_sightseeing_pair shifted = ok r_c → r_c = r + 2 * c) := by
    sorry

  end AegisSpec.MaxScoreSightseeingPair
