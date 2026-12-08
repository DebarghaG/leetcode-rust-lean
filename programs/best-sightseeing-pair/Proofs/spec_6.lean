import Aegis.MaxScoreSightseeingPair.Code.Funs
import Aeneas

/-
Proof of `spec_6` (best-sightseeing-pair).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxScoreSightseeingPair.Spec6Helpers

/-!
Helper lemmas for proving spec_6 of `max_score_sightseeing_pair`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.MaxScoreSightseeingPair

namespace Aegis.MaxScoreSightseeingPair.Spec6Helpers

set_option maxHeartbeats 1600000

theorem tryMk_in_range (x : ℤ) (h1 : -2^63 ≤ x) (h2 : x < 2^63) :
    ∃ v : Std.I64, IScalar.tryMk IScalarTy.I64 x = ok v ∧ v.val = x := by
  have hb : IScalar.check_bounds IScalarTy.I64 x = true := by
    simp only [IScalar.check_bounds]
    have hp : (-2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) := by
      refine ⟨?_, ?_⟩
      · show (-2 ^ (64 - 1) ≤ x); norm_num; linarith
      · show (x < 2 ^ (64 - 1)); norm_num; linarith
    rw [decide_eq_true_eq]; exact hp
  have hmod : (x % 2 ^ 64).toNat = if 0 ≤ x then x.toNat else (x + 2^64).toNat := by
    rcases le_or_gt 0 x with hx | hx
    · have heq : x % 2 ^ 64 = x := by omega
      rw [heq, if_pos hx]
    · have heq : x % 2 ^ 64 = x + 2^64 := by omega
      rw [heq, if_neg (not_le.mpr hx)]
  have key : BitVec.toInt ({ toFin := ⟨(x % 2 ^ IScalarTy.I64.numBits).toNat, by
        rw [show IScalarTy.I64.numBits = 64 from rfl]; omega⟩ } : BitVec 64) = x := by
    unfold BitVec.toInt; simp only [BitVec.toNat]
    rw [show IScalarTy.I64.numBits = 64 from rfl, hmod]
    rcases le_or_gt 0 x with hx | hx
    · simp only [if_pos hx, Int.toNat_of_nonneg hx]; rw [if_pos (by push_cast; omega)]
    · simp only [if_neg (not_le.mpr hx)]; have hpos : 0 ≤ x + 2^64 := by linarith
      rw [if_neg (by push_cast; omega)]; rw [Int.toNat_of_nonneg hpos]; push_cast; ring
  rw [IScalar.tryMk]
  simp only [IScalar.tryMkOpt, hb, dif_pos]
  exact ⟨IScalar.ofIntCore x _, rfl, key⟩

theorem uscalar_check_bounds_true (x : ℕ) (hx : x < 2^32) :
    UScalar.check_bounds UScalarTy.Usize x = true := by
  unfold UScalar.check_bounds
  rw [decide_eq_true_eq]
  show x < 2 ^ UScalarTy.Usize.numBits
  have h32 : (32 : ℕ) ≤ UScalarTy.Usize.numBits := System.Platform.le_numBits
  calc x < 2^32 := hx
    _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32

theorem uscalar_tryMk_in_range (x : ℕ) (h2 : x < 2^32) :
    ∃ v : Std.Usize, UScalar.tryMk UScalarTy.Usize x = ok v ∧ v.val = x := by
  refine ⟨UScalar.ofNatCore x ?_, ?_, rfl⟩
  · have h32 : (32 : ℕ) ≤ UScalarTy.Usize.numBits := System.Platform.le_numBits
    exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) h32)
  · unfold UScalar.tryMk UScalar.tryMkOpt
    rw [dif_pos (uscalar_check_bounds_true x h2)]
    rfl

theorem add_reduc (a b : Std.I64) (v : Std.I64) (hv : v.val = a.val + b.val)
    (h1 : -2^63 ≤ v.val) (h2 : v.val < 2^63) : a + b = ok v := by
  rw [show a + b = IScalar.add a b from rfl, IScalar.add]
  obtain ⟨w, hw, hwval⟩ := tryMk_in_range (a.val + b.val)
    (by rw [← hv]; exact h1) (by rw [← hv]; exact h2)
  rw [hw]; exact congrArg ok (IScalar.val_eq_imp w v (by rw [hwval, hv]))

theorem sub_reduc (a b : Std.I64) (v : Std.I64) (hv : v.val = a.val - b.val)
    (h1 : -2^63 ≤ v.val) (h2 : v.val < 2^63) : a - b = ok v := by
  rw [show a - b = IScalar.sub a b from rfl, IScalar.sub]
  obtain ⟨w, hw, hwval⟩ := tryMk_in_range (a.val - b.val)
    (by rw [← hv]; exact h1) (by rw [← hv]; exact h2)
  rw [hw]; exact congrArg ok (IScalar.val_eq_imp w v (by rw [hwval, hv]))

theorem usize_add_reduc (j : Std.Usize) (v : Std.Usize) (hv : v.val = j.val + (1#usize).val)
    (h2 : j.val + (1#usize).val < 2^32) : j + 1#usize = ok v := by
  rw [show j + 1#usize = UScalar.add j (1#usize) from rfl, UScalar.add]
  obtain ⟨w, hw, hwval⟩ := uscalar_tryMk_in_range (j.val + (1#usize).val) (by rw [← hv]; omega)
  rw [hw]; exact congrArg ok (UScalar.val_eq_imp w v (by rw [hwval, hv]))

theorem i64_add_reduc (a : Std.I64) (v : Std.I64) (hv : v.val = a.val + (1#i64).val)
    (h1 : -2^63 ≤ v.val) (h2 : v.val < 2^63) : a + 1#i64 = ok v := by
  rw [show a + 1#i64 = IScalar.add a (1#i64) from rfl, IScalar.add]
  obtain ⟨w, hw, hwval⟩ := tryMk_in_range (a.val + (1#i64).val)
    (by rw [← hv]; exact h1) (by rw [← hv]; exact h2)
  rw [hw]; exact congrArg ok (IScalar.val_eq_imp w v (by rw [hwval, hv]))

/-- In-bounds `index_usize` returns the element. -/
theorem index_usize_ok (values : Slice Std.I64) (j : Std.Usize) (hj : j < values.val.length) :
    values.index_usize j = ok (values.val[j]) := by
  simp only [Slice.index_usize]
  have h : values[j]? = some (values.val[j]) := by
    show (↑values : List Std.I64)[↑j]? = some ((↑values : List Std.I64)[j])
    exact List.getElem?_eq_getElem hj
  rw [h]

/-- When the index has reached the length, the loop terminates. -/
theorem loop_reduce_neg (values : Slice Std.I64) (n : Std.Usize) (best ans : Std.I64)
    (j : Std.Usize) (pos : Std.I64) (hjn : ¬ (j : Std.Usize) < n) :
    max_score_sightseeing_pair_loop values n best ans j pos = ok ans := by
  conv_lhs => rw [max_score_sightseeing_pair_loop, loop.eq_1]
  simp only [max_score_sightseeing_pair_loop.body]
  simp only [hjn, ite_false]
  simp only [bind_ok]

/-- The key invariant-bound: if the loop starts in a state where `best` is attained at some
    index `< j` with value `≤ M`, and `ans ≤ 2*M - 1`, then any returned result is `≤ 2*M - 1`. -/
theorem loop_bound (values : Slice Std.I64) (n : Std.Usize) (M : Std.I64)
    (hlen : n = Slice.len values)
    (hvalM : ∀ (i : ℕ) (hi : i < values.val.length),
      (values.val[i]'hi).val ≤ M) (hval_lo : ∀ (i : ℕ) (hi : i < values.val.length),
      1 ≤ (values.val[i]'hi).val) (hlen_hi : (n : ℕ) ≤ 50000) (hM_hi : M.val ≤ 1000) :
    ∀ (d : ℕ) (best ans : Std.I64) (j : Std.Usize) (pos : Std.I64),
      (n : ℕ) - (j : ℕ) = d →
      pos = (j : ℤ) → 1 ≤ (j : ℕ) →
      (∃ (k : ℕ) (hk : k < values.val.length),
        k < (j : ℕ) ∧ best.val = (values.val[k]'hk).val + (k : ℤ) ∧ (values.val[k]'hk).val ≤ M) →
      ans.val ≤ 2 * M - 1 →
      ∀ r, max_score_sightseeing_pair_loop values n best ans j pos = ok r → r.val ≤ 2 * M - 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
    intro best ans j pos hd hpos hj1 hbest hans r heq
    by_cases hjn : (j : Std.Usize) < n
    · -- continue iteration
      have hjnV : (j : ℕ) < values.val.length := by
        have hjn' : (j : Std.Usize) < Slice.len values := by rw [← hlen]; exact hjn
        have : (j : ℕ) < (Slice.len values : ℕ) := hjn'
        simpa [Slice.len] using this
      have hjnN : (j : ℕ) < (n : ℕ) := by
        have hn : (n : ℕ) = values.val.length := by rw [hlen]; simp [Slice.len]
        omega
      have iu : values.index_usize j = ok (values.val[j]) :=
        index_usize_ok values j hjnV
      rw [max_score_sightseeing_pair_loop, loop.eq_1] at heq
      simp only [max_score_sightseeing_pair_loop.body] at heq
      simp only [hjn, ite_true] at heq
      rw [iu] at heq
      -- facts about the elements
      obtain ⟨k, hk, hkj, hbestval, hkM⟩ := hbest
      have hvkM := hvalM k hk
      have hvjM := hvalM j hjnV
      have hvk1 := hval_lo k hk
      have hvj1 := hval_lo j hjnV
      -- bounds on indices
      have hjlen : (j : ℕ) ≤ values.val.length := le_of_lt hjnV
      have hnlen : (n : ℕ) = values.val.length := by rw [hlen]; simp [Slice.len]
      have hjn50000 : (j : ℕ) ≤ 50000 := by omega
      have hposval : pos.val = (j : ℕ) := by rw [hpos]
      have hjz : ((j : ℕ) : ℤ) ≤ 50000 := by exact_mod_cast hjn50000
      have hkz : (0 : ℤ) ≤ (k : ℤ) := by positivity
      have hkjz : (k : ℤ) ≤ ((j : ℕ) : ℤ) := by exact_mod_cast le_of_lt hkj
      -- clean bounds on best.val and vj.val
      have hbest_lo : (1 : ℤ) ≤ best.val := by rw [hbestval]; linarith
      have hbest_hi : best.val ≤ M.val + 50000 := by rw [hbestval]; linarith
      have hvj_lo : (1 : ℤ) ≤ (values.val[j]'hjnV).val := hvj1
      have hvj_hi : (values.val[j]'hjnV).val ≤ M.val := hvjM
      -- best + vj
      obtain ⟨wj, hwj_eq, hwj_val⟩ := tryMk_in_range (best.val + (values.val[j]'hjnV).val)
        (by omega) (by omega)
      have hwj : best + (values.val[j]'hjnV) = ok wj :=
        add_reduc best (values.val[j]'hjnV) wj (by rw [hwj_val]) (by omega) (by omega)
      -- candidate = wj - pos
      obtain ⟨cand, hcand_eq, hcand_val⟩ := tryMk_in_range (wj.val - pos.val)
        (by omega) (by omega)
      have hcand : wj - pos = ok cand :=
        sub_reduc wj pos cand (by rw [hcand_val]) (by omega) (by omega)
      -- current = vj + pos
      obtain ⟨cur, hcur_eq, hcur_val⟩ := tryMk_in_range ((values.val[j]'hjnV).val + pos.val)
        (by omega) (by omega)
      have hcur : (values.val[j]'hjnV) + pos = ok cur :=
        add_reduc (values.val[j]'hjnV) pos cur (by rw [hcur_val]) (by omega) (by omega)
      -- j1 = j + 1
      have h1usize : (1#usize).val = 1 := rfl
      have hjval : j.val ≤ 50000 := by have := hjn50000; simpa using this
      obtain ⟨j1, hj1_eq, hj1_val⟩ := uscalar_tryMk_in_range (j.val + (1#usize).val)
        (by rw [h1usize]; omega)
      have hj1 : j + 1#usize = ok j1 :=
        usize_add_reduc j j1 (by rw [hj1_val]) (by rw [h1usize]; omega)
      -- pos1 = pos + 1
      have h1i64 : (1#i64).val = 1 := rfl
      have hposvalN : pos.val = (j : ℕ) := hposval
      have hpos_hi : pos.val ≤ 50000 := by omega
      obtain ⟨p1, hp1_eq, hp1_val⟩ := tryMk_in_range (pos.val + (1#i64).val)
        (by rw [h1i64]; omega) (by rw [h1i64]; omega)
      have hp1 : pos + 1#i64 = ok p1 :=
        i64_add_reduc pos p1 (by rw [hp1_val, h1i64]) (by omega) (by omega)
      simp only [bind_ok, hwj, hcand, hcur, hj1, hp1] at heq
      -- the reduced loop equation: heq reduces (bind/match/fix) to the next loop call
      have heq2 : max_score_sightseeing_pair_loop values n
          (if cur > best then cur else best)
          (if cand > ans then cand else ans) j1 p1 = ok r := by
        by_cases hcb : cur > best <;> by_cases hca : cand > ans
        · -- cur>best, cand>ans
          simp only [if_pos hcb, if_pos hca, bind_ok] at heq
          rw [if_pos hcb, if_pos hca]
          exact heq
        · -- cur>best, cand≤ans
          simp only [if_pos hcb, if_neg hca, bind_ok] at heq
          rw [if_pos hcb, if_neg hca]
          exact heq
        · -- cur≤best, cand>ans
          simp only [if_neg hcb, if_pos hca, bind_ok] at heq
          rw [if_neg hcb, if_pos hca]
          exact heq
        · -- cur≤best, cand≤ans
          simp only [if_neg hcb, if_neg hca, bind_ok] at heq
          rw [if_neg hcb, if_neg hca]
          exact heq
      have hj1nat : (j1 : ℕ) = (j : ℕ) + 1 := by rw [hj1_val, h1usize]
      refine IH (d - 1) (by omega)
        (if cur > best then cur else best)
        (if cand > ans then cand else ans)
        j1 p1 (by omega) ?_ ?_ ?_ ?_ r heq2
      · -- pos = j1
        show p1.val = ((j1 : ℕ) : ℤ)
        rw [hp1_val, h1i64, hj1_val, h1usize]
        push_cast
        rw [hposval]
      · -- 1 ≤ j1
        show (1 : ℕ) ≤ (j1 : ℕ)
        omega
      · -- new best attained at some index < j1
        by_cases hcb : cur > best
        · -- best1 = cur, witness k = j
          rw [if_pos hcb]
          refine ⟨j, hjnV, ?_, ?_, ?_⟩
          · show j < (j1 : ℕ)
            omega
          · -- cur.val = values[j].val + j
            show cur.val = (values.val[j]'hjnV).val + ((j : ℕ) : ℤ)
            rw [hcur_val, hposval]
          · exact hvjM
        · -- best1 = best, witness k = k
          rw [if_neg hcb]
          refine ⟨k, hk, ?_, ?_, ?_⟩
          · show k < (j1 : ℕ)
            omega
          · -- best.val = values[k].val + k
            show best.val = (values.val[k]'hk).val + (k : ℤ)
            exact hbestval
          · exact hkM
      · -- new ans bound
        by_cases hca : cand > ans
        · -- ans1 = cand
          rw [if_pos hca]
          show cand.val ≤ 2 * M - 1
          -- cand.val = wj.val - pos.val = best.val + vj.val - j
          rw [hcand_val, hwj_val]
          -- best.val = values[k].val + k, pos = j
          rw [hbestval, hposval]
          -- values[k].val + k + values[j].val - j ≤ 2M - 1, since k < j, both ≤ M
          have hkjlt : (k : ℤ) ≤ ((j : ℕ) : ℤ) - 1 := by omega
          nlinarith [hvkM, hvjM, hkz, hkjz, hvj_hi, hbestval]
        · -- ans1 = ans
          rw [if_neg hca]
          show ans.val ≤ 2 * M - 1
          exact hans
    · -- terminate
      have hterm := loop_reduce_neg values n best ans j pos hjn
      rw [hterm] at heq
      have hr : r = ans := by
        simpa [eq_comm] using heq
      rw [hr]; exact hans

end Aegis.MaxScoreSightseeingPair.Spec6Helpers

end -- Aegis.MaxScoreSightseeingPair.Spec6Helpers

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
    intro r hr M hM_hi hM_max
    -- basic bounds on M
    obtain ⟨iM, hiM, hiMeq⟩ := hM_max
    have hM_ge : (1 : ℤ) ≤ M := by rw [← hiMeq]; exact (hval iM hiM).1
    have hM_le : M ≤ 1000 := by rw [← hiMeq]; exact (hval iM hiM).2
    -- build an I64 whose value is M
    obtain ⟨Mv, hMv_eq, hMv_val⟩ :=
      Aegis.MaxScoreSightseeingPair.Spec6Helpers.tryMk_in_range M
        (by linarith) (by linarith)
    -- index bounds
    have h0 : (0 : ℕ) < values.val.length := by omega
    have h1 : (1 : ℕ) < values.val.length := by omega
    -- value bounds of the first two elements
    have hv0 : 1 ≤ (values.val[0]'h0).val ∧ (values.val[0]'h0).val ≤ 1000 := hval 0 h0
    have hv1 : 1 ≤ (values.val[1]'h1).val ∧ (values.val[1]'h1).val ≤ 1000 := hval 1 h1
    -- the I64 value of M
    set Mz : Std.I64 := Mv with hMz
    have hMzval : Mz.val = M := hMv_val
    have hlen : (Slice.len values : ℕ) = values.val.length := by simp [Slice.len]
    -- the starting `ans` value of the loop: cand with cand.val = v0 + v1 - 1
    obtain ⟨cand, hcand_eq, hcand_val⟩ :=
      Aegis.MaxScoreSightseeingPair.Spec6Helpers.tryMk_in_range
        ((values.val[0]'h0).val + (values.val[1]'h1).val - 1) (by omega) (by omega)
    obtain ⟨w01, hw01_eq, hw01_val⟩ :=
      Aegis.MaxScoreSightseeingPair.Spec6Helpers.tryMk_in_range
        ((values.val[0]'h0).val + (values.val[1]'h1).val) (by omega) (by omega)
    -- the sum `values[0] + values[1]` as an ok-wrapped I64
    have hsum : (values.val[0]'h0) + (values.val[1]'h1) = ok w01 := by
      refine Aegis.MaxScoreSightseeingPair.Spec6Helpers.add_reduc _ _ w01 hw01_val ?_ ?_
      · omega
      · omega
    -- subtract 1
    have hcand_val' : cand.val = w01.val - (1#i64).val := by
      rw [hw01_val, hcand_val]; rfl
    have hsub : w01 - 1#i64 = ok cand := by
      refine Aegis.MaxScoreSightseeingPair.Spec6Helpers.sub_reduc _ _ cand hcand_val' ?_ ?_
      · omega
      · omega
    -- unfold the outer function to the loop form
    have hfun : max_score_sightseeing_pair values
        = max_score_sightseeing_pair_loop values (Slice.len values)
            (values.val[0]'h0) cand 1#usize 1#i64 := by
      rw [max_score_sightseeing_pair]
      have hnlt : ¬ (Slice.len values < 2#usize) := by
        have : (2 : ℕ) ≤ (Slice.len values : ℕ) := by rw [hlen]; exact hlen_lo
        intro h
        have : (Slice.len values : ℕ) < 2 := by exact_mod_cast h
        omega
      rw [if_neg hnlt]
      have hi0 : values.index_usize 0#usize = ok (values.val[0]'h0) :=
        Aegis.MaxScoreSightseeingPair.Spec6Helpers.index_usize_ok values 0#usize h0
      have hi1 : values.index_usize 1#usize = ok (values.val[1]'h1) :=
        Aegis.MaxScoreSightseeingPair.Spec6Helpers.index_usize_ok values 1#usize h1
      simp only [bind_ok, hi0, hi1]
      -- now reduce the arithmetic binds
      rw [hsum]
      simp only [bind_ok]
      rw [hsub]
      simp only [bind_ok]
    rw [hfun] at hr
    -- bounds on M
    have hM_hi' : Mz.val ≤ 1000 := by rw [hMzval]; exact hM_le
    -- value upper bound hypothesis as needed by loop_bound
    have hvalM : ∀ (i : ℕ) (hi : i < values.val.length),
        (values.val[i]'hi).val ≤ Mz := by
      intro i hi; rw [hMzval]; exact hM_hi i hi
    have hval_lo : ∀ (i : ℕ) (hi : i < values.val.length),
        1 ≤ (values.val[i]'hi).val := fun i hi => (hval i hi).1
    -- apply loop_bound with d = n - 1
    have hlen_eq : (Slice.len values) = Slice.len values := rfl
    have key := Aegis.MaxScoreSightseeingPair.Spec6Helpers.loop_bound
      values (Slice.len values) Mz hlen_eq hvalM hval_lo
      (by rw [hlen]; exact hlen_hi) hM_hi'
      ((Slice.len values : ℕ) - 1)
      (values.val[0]'h0) cand
      1#usize 1#i64
      (by simp [hlen]) (by norm_num) (by norm_num)
      ⟨0, h0, by norm_num, by simp, hvalM 0 h0⟩
      (by
        -- cand.val = values[0].val + values[1].val - 1 ≤ 2Mz - 1
        show cand.val ≤ 2 * Mz - 1
        rw [hcand_val]
        have hv0 := hvalM 0 h0
        have hv1 := hvalM 1 h1
        have hv0' : (values.val[0]'h0).val ≤ Mz := hv0
        have hv1' : (values.val[1]'h1).val ≤ Mz := hv1
        linarith)
      r hr
    rw [hMzval] at key
    exact key


  theorem spec_6_neg :
      ¬ (∀ (values : Slice Std.I64)
        (hlen_lo : 2 ≤ values.val.length) (hlen_hi : values.val.length ≤ 50000)
        (hval : ∀ (i : ℕ) (hi : i < values.val.length),
          1 ≤ (values.val[i]'hi).val ∧ (values.val[i]'hi).val ≤ 1000), ∀ r, max_score_sightseeing_pair values = ok r → ∀ M : ℤ,
          (∀ (i : ℕ) (hi : i < values.val.length), (values.val[i]'hi).val ≤ M) →
          (∃ (i : ℕ) (hi : i < values.val.length), (values.val[i]'hi).val = M) →
          r ≤ 2 * M - 1) := by
    sorry

  /-- Whenever the function returns a result r, r = values[0] + values[1] - 1.
    Preconditions: len(values) = 2, and 1 <= values[0] <= 1000 and 1 <= values[1] <= 1000. -/
  theorem spec_7 (values : Slice Std.I64)
      (hlen : values.val.length = 2)
      (hval0 : 1 ≤ (values.val[0]).val ∧ (values.val[0]).val ≤ 1000)
      (hval1 : 1 ≤ (values.val[1]).val ∧ (values.val[1]).val ≤ 1000) :
      ∀ r, max_score_sightseeing_pair values = ok r →
        r = (values.val[0]).val + (values.val[1]).val - 1 := by
    sorry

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
