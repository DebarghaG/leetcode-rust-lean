import Aegis.BinaryGap.Code.Funs

/-
Proof of `spec_3` (binary-gap).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BinaryGap.Bound

/-!
# Value lemmas for `Aeneas.Std.I64` operations and bound for `binary_gap`

This module develops the operational semantics of the `Aeneas.Std.I64` saturated
arithmetic operations used in `Aegis.BinaryGap.binary_gap`, and uses them to prove
that the result of `binary_gap` on an input `n` with `1 ≤ n ≤ 10^9` is bounded
between `0` and `29`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace Aeneas.Std

/-- The value of an `ofInt` literal equals the integer, when in range. -/
theorem val_ofInt (x : ℤ) (h1 : IScalar.cMin IScalarTy.I64 ≤ x)
    (h2 : x ≤ IScalar.cMax IScalarTy.I64) :
    (I64.ofInt x ⟨h1, h2⟩).val = x := by
  show (I64.ofInt x ⟨h1, h2⟩).bv.toInt = x
  have hbv : (I64.ofInt x ⟨h1, h2⟩).bv = BitVec.ofInt 64 x := rfl
  rw [hbv]
  have hmin : IScalar.cMin IScalarTy.I64 = -9223372036854775808 := rfl
  have hmax : IScalar.cMax IScalarTy.I64 = 9223372036854775807 := rfl
  rw [hmin] at h1
  rw [hmax] at h2
  have hbits : IScalarTy.I64.numBits = 64 := rfl
  apply BitVec.toInt_ofInt_eq_self (by norm_num) <;> rw [hbits] <;> omega

/-- The value of an `ofIntCore` value equals the integer, when in range. -/
theorem val_ofIntCore (x : ℤ) (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧
    x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (IScalar.ofIntCore x h).val = x := IScalar.ofInt_val_eq h

/-- A `tryMk` with an in-range value produces `ok`. -/
theorem tryMk_eq_ok (x : ℤ) (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧
    x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    IScalar.tryMk IScalarTy.I64 x = ok (IScalar.ofIntCore x h) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  have hb : IScalar.check_bounds IScalarTy.I64 x = true := by
    simp only [IScalar.check_bounds]
    rw [decide_eq_true_eq]
    exact h
  simp only [hb, dite_eq_left]
  rfl

/-- Range bounds of `I64` as concrete integers. -/
theorem cMin_I64 : IScalar.cMin IScalarTy.I64 = -2 ^ 63 := rfl
theorem cMax_I64 : IScalar.cMax IScalarTy.I64 = 2 ^ 63 - 1 := rfl

/-- Helper: a value in `[-2^63, 2^63)` lies in the I64 range. -/
theorem inBounds_I64 {x : ℤ} (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) :
    -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1) := by
  have hbits : IScalarTy.I64.numBits = 64 := rfl
  rw [hbits]
  constructor <;> [skip; skip] <;> norm_num <;> omega

/-- The value of `a + b` when the sum is in range. -/
theorem val_add (a b : Std.I64) (h : -2 ^ 63 ≤ a.val + b.val ∧ a.val + b.val < 2 ^ 63)
    {c : Std.I64} (hc : a + b = ok c) : c.val = a.val + b.val := by
  have heq : a + b = IScalar.tryMk IScalarTy.I64 (↑a + ↑b) := rfl
  have hb := inBounds_I64 (x := ↑a + ↑b) (by push_cast; omega) (by push_cast; omega)
  rw [heq, tryMk_eq_ok _ hb] at hc
  have hcc : IScalar.ofIntCore (↑a + ↑b) hb = c := by simpa using hc
  calc c.val = (IScalar.ofIntCore (↑a + ↑b) hb).val := by rw [hcc]
    _ = ↑a + ↑b := val_ofIntCore _ hb

/-- The value of `a - b` when the difference is in range. -/
theorem val_sub (a b : Std.I64) (h : -2 ^ 63 ≤ a.val - b.val ∧ a.val - b.val < 2 ^ 63)
    {c : Std.I64} (hc : a - b = ok c) : c.val = a.val - b.val := by
  have heq : a - b = IScalar.tryMk IScalarTy.I64 (↑a - ↑b) := rfl
  have hb := inBounds_I64 (x := ↑a - ↑b) (by push_cast; omega) (by push_cast; omega)
  rw [heq, tryMk_eq_ok _ hb] at hc
  have hcc : IScalar.ofIntCore (↑a - ↑b) hb = c := by simpa using hc
  calc c.val = (IScalar.ofIntCore (↑a - ↑b) hb).val := by rw [hcc]
    _ = ↑a - ↑b := val_ofIntCore _ hb

/-- `m % 2 = ok ⟨srem⟩`. -/
theorem mod_two_eq (m : Std.I64) :
    (m % 2#i64) = ok (⟨m.bv.srem (2#i64).bv⟩ : Std.I64) := by
  show IScalar.rem m 2#i64 = ok (⟨m.bv.srem (2#i64).bv⟩ : Std.I64)
  unfold IScalar.rem
  simp

/-- `m / 2 = ok ⟨sdiv⟩`. -/
theorem div_two_eq (m : Std.I64) :
    (m / 2#i64) = ok (⟨m.bv.sdiv (2#i64).bv⟩ : Std.I64) := by
  show IScalar.div m 2#i64 = ok (⟨m.bv.sdiv (2#i64).bv⟩ : Std.I64)
  unfold IScalar.div
  simp

/-- Value of `m % 2` when `m ≥ 0`. -/
theorem val_mod_two (m : Std.I64) (hm : 0 ≤ m.val) {c : Std.I64}
    (hc : m % 2#i64 = ok c) : c.val = m.val % 2 := by
  have hceq : c = (⟨m.bv.srem (2#i64).bv⟩ : Std.I64) := by
    rw [mod_two_eq] at hc; exact (ok.injEq.mp hc).symm
  have hv : c.val = (m.bv.srem (2#i64).bv).toInt := by rw [hceq]; rfl
  rw [hv, BitVec.toInt_srem]
  have h2 : (2#i64 : Std.I64).bv.toInt = 2 := rfl
  show m.val.tmod 2 = m.val % 2
  rw [Int.tmod_eq_emod_of_nonneg hm]

/-- Value of `m / 2` when `m ≥ 0`. -/
theorem val_div_two (m : Std.I64) (hm : 0 ≤ m.val) {c : Std.I64}
    (hc : m / 2#i64 = ok c) : c.val = m.val / 2 := by
  have hceq : c = (⟨m.bv.sdiv (2#i64).bv⟩ : Std.I64) := by
    rw [div_two_eq] at hc; exact (ok.injEq.mp hc).symm
  have hv : c.val = (m.bv.sdiv (2#i64).bv).toInt := by rw [hceq]; rfl
  rw [hv, BitVec.toInt_sdiv_of_ne_or_ne]
  · have h2 : (2#i64 : Std.I64).bv.toInt = 2 := rfl
    show m.val.tdiv 2 = m.val / 2
    rw [Int.tdiv_eq_ediv_of_nonneg hm]
  · right
    decide

end Aeneas.Std

namespace Aegis.BinaryGap

set_option maxRecDepth 8192 in
/-- One unfolding step of `binary_gap_loop` via the fixpoint equation. -/
theorem binary_gap_step (m pos last best : Std.I64) :
    Aegis.BinaryGap.binary_gap_loop m pos last best =
      Aeneas.Std.bind
        ((fun (m1, pos1, last1, best1) =>
            Aegis.BinaryGap.binary_gap_loop.body m1 pos1 last1 best1)
          (m, pos, last, best))
        (fun r =>
          Aeneas.Std.loop.match_1
            (motive := fun r => Aeneas.Std.Result Std.I64) r
            (fun (x : Std.I64 × Std.I64 × Std.I64 × Std.I64) => Aeneas.Std.loop
              (fun (m1, pos1, last1, best1) =>
                Aegis.BinaryGap.binary_gap_loop.body m1 pos1 last1 best1) x)
            (fun (x : Std.I64) => @Aeneas.Std.Result.ok.{0} Std.I64 x)) :=
  Aeneas.Std.loop.eq_1
    (fun (x : Std.I64 × Std.I64 × Std.I64 × Std.I64) =>
      match x with
        | (m1, pos1, last1, best1) =>
            Aegis.BinaryGap.binary_gap_loop.body m1 pos1 last1 best1)
    (m, pos, last, best)

/-- The invariant predicate. -/
def Inv (m pos last best : Std.I64) : Prop :=
  0 ≤ m.val ∧ m.val < 2 ^ (30 - pos.val.toNat) ∧ 0 ≤ pos.val ∧ pos.val ≤ 30 ∧
    (last.val = -1 ∨ (0 ≤ last.val ∧ last.val < pos.val)) ∧
    0 ≤ best.val ∧ best.val ≤ 29

set_option maxRecDepth 8192 in
/-- Body reduces to the `done` branch when `m ≤ 0`. -/
theorem binary_gap_body_done (m pos last best : Std.I64)
    (h : ¬ (m > 0#i64)) :
    binary_gap_loop.body m pos last best = ok (done best) := by
  unfold binary_gap_loop.body
  rw [if_neg h]

set_option maxRecDepth 8192 in
/-- Body reduces to the `cont` branch when `m > 0`. -/
theorem binary_gap_body_cont (m pos last best : Std.I64)
    (h : m > 0#i64)
    {i0 m0 p1 d0 : Std.I64}
    (hi0 : m % 2#i64 = ok i0) (hm0 : m / 2#i64 = ok m0)
    (hp1 : pos + 1#i64 = ok p1) (hd0 : pos - last = ok d0) :
    binary_gap_loop.body m pos last best =
      ok (cont (m0, p1,
        (if i0 = 1#i64 then pos else last),
        (if i0 = 1#i64 then
            (if last ≥ 0#i64 then
                (if d0 > best then d0 else best) else best)
            else best))) := by
  unfold binary_gap_loop.body
  rw [if_pos h]
  simp only [hi0, hm0, hp1, hd0, bind_ok]
  by_cases hi : i0 = 1#i64 <;> by_cases hl : last ≥ 0#i64 <;>
    simp only [hi, hl, if_true, if_false, bind_ok]
  by_cases hd : d0 > best <;> simp only [hd, if_true, if_false, bind_ok]
  all_goals rfl

/-- Bound on the result of `binary_gap_loop` under the invariant. -/
theorem binary_gap_bound : ∀ (N : ℕ) (m pos last best : Std.I64),
    m.val.toNat = N → Inv m pos last best →
    ∃ r : Std.I64, binary_gap_loop m pos last best = ok r ∧
      0 ≤ r.val ∧ r.val ≤ 29 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro m pos last best hN hInv
    obtain ⟨hmval0, hmlt, hpos0, hpos30, hlast, hbest0, hbest30⟩ := hInv
    by_cases hm : m > 0#i64
    · -- positive branch: m > 0
      -- m ≥ 1
      have hmval : 1 ≤ m.val := by
        have h0 : (0#i64 : Std.I64).val = 0 := rfl
        have hgt : (0#i64 : Std.I64).val < m.val := by
          exact_mod_cast hm
        omega
      -- pos ≤ 29 (else m < 2^0 = 1 contradicts m ≥ 1)
      have hpos29 : pos.val.toNat ≤ 29 := by
        by_contra hcon
        push_neg at hcon
        have h0 : (30 - pos.val.toNat) = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [h0, pow_zero] at hmlt
        omega
      -- power-of-two split
      have hpow : (2:ℤ) ^ (30 - pos.val.toNat) = 2 * 2 ^ (29 - pos.val.toNat) := by
        have he : (30 - pos.val.toNat) = (29 - pos.val.toNat) + 1 := by omega
        rw [he]; ring
      -- ok-result of m % 2
      set i0 : Std.I64 := (⟨m.bv.srem (2#i64).bv⟩ : Std.I64) with hi0def
      have hi0 : m % 2#i64 = ok i0 := Aeneas.Std.mod_two_eq m
      -- ok-result of m / 2
      set m0 : Std.I64 := (⟨m.bv.sdiv (2#i64).bv⟩ : Std.I64) with hm0def
      have hm0 : m / 2#i64 = ok m0 := Aeneas.Std.div_two_eq m
      have h1val : (1#i64 : Std.I64).val = 1 := rfl
      -- ok-result of pos + 1
      have hb1 : (-2:ℤ) ^ (IScalarTy.I64.numBits - 1) ≤ (pos.val + (1#i64 : Std.I64).val) ∧
          (pos.val + (1#i64 : Std.I64).val) < 2 ^ (IScalarTy.I64.numBits - 1) := by
        have hb64 : IScalarTy.I64.numBits = 64 := rfl
        rw [hb64]
        refine ⟨by show (-2:ℤ)^63 ≤ _; push_cast; omega, by show _ < 2^63; push_cast; omega⟩
      set p1 : Std.I64 := IScalar.ofIntCore (pos.val + (1#i64 : Std.I64).val) hb1 with hp1def
      have hp1 : pos + 1#i64 = ok p1 := by
        have heq : pos + 1#i64 = IScalar.tryMk IScalarTy.I64 (↑pos + (1#i64 : Std.I64).val) := rfl
        rw [heq, Aeneas.Std.tryMk_eq_ok _ hb1]
      have hp1val : p1.val = pos.val + 1 := by
        rw [hp1def, Aeneas.Std.val_ofIntCore _ hb1, h1val]
      have hlb : (-1 : ℤ) ≤ last.val :=
        hlast.elim (fun h => by omega) (fun ⟨h, _⟩ => by omega)
      -- ok-result of pos - last
      have hb2 : (-2:ℤ) ^ (IScalarTy.I64.numBits - 1) ≤ (pos.val - last.val) ∧
          (pos.val - last.val) < 2 ^ (IScalarTy.I64.numBits - 1) := by
        have hb64 : IScalarTy.I64.numBits = 64 := rfl
        rw [hb64]
        refine ⟨by show (-2:ℤ)^63 ≤ _; push_cast; omega, by show _ < 2^63; push_cast; omega⟩
      set d0 : Std.I64 := IScalar.ofIntCore (pos.val - last.val) hb2 with hd0def
      have hd0 : pos - last = ok d0 := by
        have heq : pos - last = IScalar.tryMk IScalarTy.I64 (↑pos - ↑last) := rfl
        rw [heq, Aeneas.Std.tryMk_eq_ok _ hb2]
      have hd0val : d0.val = pos.val - last.val := by
        rw [hd0def, Aeneas.Std.val_ofIntCore _ hb2]
      -- reduce the body one step
      have hbody := binary_gap_body_cont m pos last best hm hi0 hm0 hp1 hd0
      -- value facts for the new state
      have hi0val : i0.val = m.val % 2 := Aeneas.Std.val_mod_two m hmval0 hi0
      have hm0val : m0.val = m.val / 2 := Aeneas.Std.val_div_two m hmval0 hm0
      -- m0 < N in strong induction
      have hm0lt : m0.val.toNat < N := by
        rw [← hN, hm0val]
        omega
      -- new invariant
      have hInvNew : Inv m0 p1 (if i0 = 1#i64 then pos else last)
          (if i0 = 1#i64 then (if last ≥ 0#i64 then (if d0 > best then d0 else best) else best) else best) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- 0 ≤ m0.val
          rw [hm0val]; omega
        · -- m0.val < 2^(30 - p1.val.toNat)
          have hpe : (30 - p1.val.toNat) = (29 - pos.val.toNat) := by omega
          show m0.val < 2 ^ (30 - p1.val.toNat)
          rw [hpe, hm0val]
          rw [hpow] at hmlt
          -- hmlt : m.val < 2 * 2^(29-pos);  m0.val = m.val/2, i0.val = m.val%2
          set B : ℤ := (2:ℤ) ^ (29 - pos.val.toNat) with hB
          have hBpos : 1 ≤ B := by
            rw [hB]; exact one_le_pow₀ (by norm_num)
          omega
        · -- 0 ≤ p1.val
          show (0:ℤ) ≤ p1.val; rw [hp1val]; omega
        · -- p1.val ≤ 30
          show p1.val ≤ 30; rw [hp1val]; omega
        · -- last invariant for last1
          by_cases hi : i0 = 1#i64
          · simp only [hi, if_true]
            right
            constructor
            · show (0:ℤ) ≤ pos.val; exact hpos0
            · show pos.val < p1.val; rw [hp1val]; omega
          · simp only [hi, if_false]
            rcases hlast with hl | ⟨hl0, hlp⟩
            · left; exact hl
            · right; refine ⟨hl0, ?_⟩; rw [hp1val]; omega
        · -- 0 ≤ best1.val
          by_cases hi : i0 = 1#i64
          · simp only [hi, if_true]
            by_cases hl : last ≥ 0#i64
            · simp only [hl, if_true]
              by_cases hd : d0 > best
              · simp only [hd, if_true]
                show (0:ℤ) ≤ d0.val; rw [hd0val]; omega
              · simp only [hd, if_false]
                exact hbest0
            · simp only [hl, if_false]
              exact hbest0
          · simp only [hi, if_false]
            exact hbest0
        · -- best1.val ≤ 29
          by_cases hi : i0 = 1#i64
          · simp only [hi, if_true]
            by_cases hl : last ≥ 0#i64
            · simp only [hl, if_true]
              by_cases hd : d0 > best
              · simp only [hd, if_true]
                show d0.val ≤ 29
                rw [hd0val]
                have hlval : (0:ℤ) ≤ last.val := by exact_mod_cast hl
                have hposval : pos.val ≤ 29 := by
                  have := hpos29; omega
                omega
              · simp only [hd, if_false]
                exact hbest30
            · simp only [hl, if_false]
              exact hbest30
          · simp only [hi, if_false]
            exact hbest30
      -- apply the induction hypothesis
      obtain ⟨r, hr_eq, hr0, hr29⟩ := ih m0.val.toNat hm0lt m0 p1 _ _ rfl hInvNew
      refine ⟨r, ?_, hr0, hr29⟩
      -- binary_gap_loop m pos last best = binary_gap_loop m0 p1 last1 best1 = ok r
      have hstep : binary_gap_loop m pos last best =
          binary_gap_loop m0 p1 (if i0 = 1#i64 then pos else last)
            (if i0 = 1#i64 then (if last ≥ 0#i64 then (if d0 > best then d0 else best) else best) else best) := by
        rw [binary_gap_step]
        show Aeneas.Std.bind (binary_gap_loop.body m pos last best) _ = _
        rw [hbody]
        simp only [bind_ok]
        rfl
      rw [hstep, hr_eq]
    · -- negative branch: m ≤ 0, result is best
      refine ⟨best, ?_, hbest0, hbest30⟩
      rw [binary_gap_step]
      show Aeneas.Std.bind (binary_gap_loop.body m pos last best) _ = ok best
      rw [binary_gap_body_done m pos last best hm]
      simp only [bind_ok]

/-- Bound on the result of `binary_gap` for inputs in `[1, 10^9]`. -/
theorem binary_gap_result_bound (n : Std.I64)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (r : Std.I64) (hr : Aegis.BinaryGap.binary_gap n = ok r) :
    0 ≤ r.val ∧ r.val ≤ 29 := by
  -- `0#i64 = I64.ofInt 0` and `-1#i64 = I64.ofInt (-1)`, matching the definition.
  have hb1 : IScalar.cMin IScalarTy.I64 ≤ (-1) ∧ (-1) ≤ IScalar.cMax IScalarTy.I64 := by
    have hmin : IScalar.cMin IScalarTy.I64 = -2 ^ 63 := rfl
    have hmax : IScalar.cMax IScalarTy.I64 = 2 ^ 63 - 1 := rfl
    rw [hmin, hmax]; constructor <;> norm_num
  set lastNeg : Std.I64 := I64.ofInt (-1) hb1 with hLN
  have hLNval : lastNeg.val = -1 := by rw [hLN]; exact val_ofInt (-1) hb1.1 hb1.2
  have hInv : Inv n (0#i64) lastNeg (0#i64) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · show n.val < 2 ^ (30 - ((0#i64 : Std.I64)).val.toNat)
      have h0 : ((0#i64 : Std.I64)).val = 0 := rfl
      rw [h0]; norm_num; omega
    · show (0:ℤ) ≤ ((0#i64 : Std.I64)).val; rfl
    · show ((0#i64 : Std.I64)).val ≤ 30
      have h0 : ((0#i64 : Std.I64)).val = 0 := rfl; omega
    · left; exact hLNval
    · show (0:ℤ) ≤ ((0#i64 : Std.I64)).val; rfl
    · show ((0#i64 : Std.I64)).val ≤ 29
      have h0 : ((0#i64 : Std.I64)).val = 0 := rfl; omega
  obtain ⟨r', hr'_eq, hr'_0, hr'_29⟩ :=
    binary_gap_bound n.val.toNat n (0#i64) lastNeg (0#i64) rfl hInv
  have hbg : Aegis.BinaryGap.binary_gap n
      = binary_gap_loop n (0#i64) lastNeg (0#i64) := rfl
  rw [hbg] at hr
  have heq : r' = r := by
    have h2 : (ok r' : Result Std.I64) = ok r := by rw [← hr'_eq, hr]
    exact (Result.ok.injEq.mp h2)
  rw [heq] at hr'_0 hr'_29
  exact ⟨hr'_0, hr'_29⟩

end Aegis.BinaryGap

end -- Aegis.BinaryGap.Bound

/-!
# Specifications of `Aegis.BinaryGap.binary_gap`

LeetCode problem `binary-gap`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow

  namespace AegisSpec.BinaryGap

  def IsOneBit (N k : ℕ) : Prop := N.testBit k = true

  def oneBitPositions (N : ℕ) : List ℕ := (List.range (N + 1)).filter (fun k => N.testBit k)

  def popCount (N : ℕ) : ℕ := (oneBitPositions N).length

  def adjacentGaps (ps : List ℕ) : List ℕ := (ps.zip (ps.drop 1)).map (fun q => q.2 - q.1)

  def maxGap (ps : List ℕ) : ℕ := (adjacentGaps ps).foldr max 0

  def specGap (N : ℕ) : ℕ := maxGap (oneBitPositions N)

  def IsLeastOneBit (N l : ℕ) : Prop := IsOneBit N l ∧ ∀ k, IsOneBit N k → l ≤ k

  def IsGreatestOneBit (N h : ℕ) : Prop := IsOneBit N h ∧ ∀ k, IsOneBit N k → k ≤ h

  /-- Let p_0 < p_1 < ... < p_{m-1} be the zero-based positions of the 1-bits in the binary representation of n, where position 0 is the least significant bit. Whenever the function returns a result r, the following holds: if m <= 1 then r = 0; if m >= 2 then r = max over 0 <= t < m-1 of (p_{t+1} - p_t).
    Preconditions: 1 <= n <= 1000000000. -/
  theorem spec_1 (n r : Std.I64)
      (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
      (hr : Aegis.BinaryGap.binary_gap n = ok r) :
      (popCount n.val.toNat ≤ 1 → r.val = 0) ∧
        (2 ≤ popCount n.val.toNat → r.val = (specGap n.val.toNat : ℤ)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (n r : Std.I64)
        (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
        (hr : Aegis.BinaryGap.binary_gap n = ok r), (popCount n.val.toNat ≤ 1 → r.val = 0) ∧
          (2 ≤ popCount n.val.toNat → r.val = (specGap n.val.toNat : ℤ))) := by
    sorry

  /-- The function returns a result r; it does not overflow, panic, or perform an out-of-bounds access.
    Preconditions: 1 <= n <= 1000000000. -/
  theorem spec_2 (n : Std.I64)
      (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000) :
      ∃ r : Std.I64, Aegis.BinaryGap.binary_gap n = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (n : Std.I64)
        (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000), ∃ r : Std.I64, Aegis.BinaryGap.binary_gap n = ok r) := by
    sorry

  /-- Whenever the function returns a result r, 0 <= r <= 29.
    Preconditions: 1 <= n <= 1000000000. -/
  theorem spec_3 (n r : Std.I64)
      (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
      (hr : Aegis.BinaryGap.binary_gap n = ok r) :
      0 ≤ r.val ∧ r.val ≤ 29 := by
    exact Aegis.BinaryGap.binary_gap_result_bound n hn_lb hn_ub r hr

  theorem spec_3_neg :
      ¬ (∀ (n r : Std.I64)
        (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
        (hr : Aegis.BinaryGap.binary_gap n = ok r), 0 ≤ r.val ∧ r.val ≤ 29) := by
    sorry

  /-- Whenever the function returns a result r, r > 0.
    Preconditions: 1 <= n <= 1000000000 and the binary representation of n contains at least two digits 1. -/
  theorem spec_4 (n r : Std.I64)
      (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
      (hpop : 2 ≤ popCount n.val.toNat)
      (hr : Aegis.BinaryGap.binary_gap n = ok r) :
      0 < r.val := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (n r : Std.I64)
        (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
        (hpop : 2 ≤ popCount n.val.toNat)
        (hr : Aegis.BinaryGap.binary_gap n = ok r), 0 < r.val) := by
    sorry

  /-- Whenever the function returns a result r with r > 0, there exist zero-based 1-bit positions i < j such that no 1-bit position k satisfies i < k < j, and r = j - i.
    Preconditions: 1 <= n <= 1000000000. -/
  theorem spec_5 (n r : Std.I64)
      (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
      (hr : Aegis.BinaryGap.binary_gap n = ok r) (hpos : 0 < r.val) :
      ∃ i j : ℕ, IsOneBit n.val.toNat i ∧ IsOneBit n.val.toNat j ∧ i < j ∧
        (∀ k : ℕ, i < k → k < j → ¬ IsOneBit n.val.toNat k) ∧
        r.val = (j : ℤ) - (i : ℤ) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (n r : Std.I64)
        (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
        (hr : Aegis.BinaryGap.binary_gap n = ok r) (hpos : 0 < r.val), ∃ i j : ℕ, IsOneBit n.val.toNat i ∧ IsOneBit n.val.toNat j ∧ i < j ∧
          (∀ k : ℕ, i < k → k < j → ¬ IsOneBit n.val.toNat k) ∧
          r.val = (j : ℤ) - (i : ℤ)) := by
    sorry

  /-- Whenever the function returns a result r, for every pair of zero-based 1-bit positions i < j with no 1-bit position k satisfying i < k < j, we have j - i <= r.
    Preconditions: 1 <= n <= 1000000000. -/
  theorem spec_6 (n r : Std.I64)
      (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
      (hr : Aegis.BinaryGap.binary_gap n = ok r) :
      ∀ i j : ℕ, IsOneBit n.val.toNat i → IsOneBit n.val.toNat j → i < j →
        (∀ k : ℕ, i < k → k < j → ¬ IsOneBit n.val.toNat k) →
        (j : ℤ) - (i : ℤ) ≤ r.val := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (n r : Std.I64)
        (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
        (hr : Aegis.BinaryGap.binary_gap n = ok r), ∀ i j : ℕ, IsOneBit n.val.toNat i → IsOneBit n.val.toNat j → i < j →
          (∀ k : ℕ, i < k → k < j → ¬ IsOneBit n.val.toNat k) →
          (j : ℤ) - (i : ℤ) ≤ r.val) := by
    sorry

  /-- Whenever the function returns a result r, if l is the smallest zero-based 1-bit position and h is the largest zero-based 1-bit position, then r <= h - l.
    Preconditions: 1 <= n <= 1000000000 and the binary representation of n contains at least two digits 1. -/
  theorem spec_7 (n r : Std.I64)
      (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
      (hpop : 2 ≤ popCount n.val.toNat)
      (hr : Aegis.BinaryGap.binary_gap n = ok r)
      (l h : ℕ) (hl : IsLeastOneBit n.val.toNat l) (hh : IsGreatestOneBit n.val.toNat h) :
      r.val ≤ (h : ℤ) - (l : ℤ) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (n r : Std.I64)
        (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
        (hpop : 2 ≤ popCount n.val.toNat)
        (hr : Aegis.BinaryGap.binary_gap n = ok r)
        (l h : ℕ) (hl : IsLeastOneBit n.val.toNat l) (hh : IsGreatestOneBit n.val.toNat h), r.val ≤ (h : ℤ) - (l : ℤ)) := by
    sorry

  /-- Whenever the function returns a result r on input n and returns a result s on input 2*n, we have r = s.
    Preconditions: 1 <= n <= 500000000. -/
  theorem spec_8 (n n2 r s : Std.I64)
      (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 500000000)
      (hdouble : n2.val = 2 * n.val)
      (hr : Aegis.BinaryGap.binary_gap n = ok r)
      (hs : Aegis.BinaryGap.binary_gap n2 = ok s) :
      r = s := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (n n2 r s : Std.I64)
        (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 500000000)
        (hdouble : n2.val = 2 * n.val)
        (hr : Aegis.BinaryGap.binary_gap n = ok r)
        (hs : Aegis.BinaryGap.binary_gap n2 = ok s), r = s) := by
    sorry

  end AegisSpec.BinaryGap
