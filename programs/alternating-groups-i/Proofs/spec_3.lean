import Aegis.NumberOfAlternatingGroups.Code.Funs
import Aeneas

/-
Proof of `spec_3` (alternating-groups-i).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.NumberOfAlternatingGroups.Code.LoopBound

open Aeneas Aeneas.Std Result ControlFlow

namespace Aegis.NumberOfAlternatingGroups

theorem uscalar_add_val (a b : Std.Usize)
    (h : a.val + b.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ v : Std.Usize, UScalar.add a b = ok v ∧ v.val = a.val + b.val := by
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  rw [dif_pos (by simpa [UScalar.check_bounds] using h)]
  refine ⟨UScalar.ofNatCore (a.val + b.val) ?_, rfl, ?_⟩
  · simpa [UScalar.cMax] using h
  · rfl

theorem uscalar_sub_val (a b : Std.Usize) (h : b.val ≤ a.val) :
    ∃ v : Std.Usize, UScalar.sub a b = ok v ∧ v.val = a.val - b.val := by
  have ha : a.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax a
  have hlt : a.val - b.val < 2 ^ UScalarTy.Usize.numBits :=
    lt_of_le_of_lt (Nat.sub_le a.val b.val) ha
  refine ⟨⟨BitVec.ofNat UScalarTy.Usize.numBits (a.val - b.val)⟩, ?_, ?_⟩
  · unfold UScalar.sub
    rw [if_neg (by simpa using Nat.not_lt.mpr h)]
  · unfold UScalar.val
    show (BitVec.ofNat UScalarTy.Usize.numBits (a.val - b.val)).toNat = a.val - b.val
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt

theorem literal_i64_one_val : (1#i64 : Std.I64).val = 1 := by norm_num [IScalar.val]

theorem iscalar_add_one_val (count : Std.I64)
    (hlo : (0 : ℤ) ≤ count.val) (hhi : count.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1)) :
    ∃ v : Std.I64, count + 1#i64 = ok v ∧ v.val = count.val + 1 := by
  rw [show (count + 1#i64 : Result Std.I64) = IScalar.add count (1#i64) from rfl]
  unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt
  have h64 : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 := by norm_num [IScalarTy.I64]
  have hlit : ((1#i64 : Std.I64).val : ℤ) = 1 := literal_i64_one_val
  rw [dif_pos (by
    simp only [IScalar.check_bounds, decide_eq_true_eq]
    refine ⟨?_, by simpa using hhi⟩
    rw [h64]; nlinarith [hlo, hlit])]
  refine ⟨IScalar.ofIntCore (count.val + 1) ?_, rfl, ?_⟩
  · refine ⟨?_, by simpa using hhi⟩
    rw [h64]; nlinarith [hlo, hlit]
  · exact IScalar.ofInt_val_eq _

/-- Value of `Slice.index_usize` when the index is in bounds. -/
theorem index_usize_val {α : Type} (v : Slice α) (idx : Std.Usize)
    (h : (idx : ℕ) < (v.val).length) :
    Slice.index_usize v idx = ok ((v.val)[(idx : ℕ)]) := by
  have hb := List.getElem?_eq_getElem (l := v.val) (i := (idx:ℕ)) h
  show (match (v.val)[(idx:ℕ)]? with | none => fail _ | some x => ok x) = ok ((v.val)[(idx:ℕ)])
  rw [hb]

theorem body_step (colors : Slice Std.I64) (n : Std.Usize) (count : Std.I64) (i : Std.Usize)
    (hin : i < n) (hcn : (0:ℤ) ≤ count.val)
    (hcbound : count.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1))
    (hlen : n.val = colors.val.length)
    (h_nbound : n.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (c : Std.I64) (j : Std.Usize),
      number_of_alternating_groups_loop.body colors n count i = ok (cont (c, j)) ∧
      j.val = i.val + 1 ∧ count.val ≤ c.val ∧ c.val ≤ count.val + 1 := by
  have hi_lt : i.val < n.val := (UScalar.lt_equiv i n).mp hin
  have hi_lt' : i.val < colors.val.length := by rw [← hlen]; exact hi_lt
  have hnpos : 0 < n.val := by have := UScalar.hmax n; omega
  have h1 : (1#usize).val = 1 := by norm_num [UScalar.val]
  -- value of i+1
  obtain ⟨w1, hw1eq, hw1val⟩ := uscalar_add_val i (1#usize)
    (by have := UScalar.hmax i; have := UScalar.hmax (1#usize); omega)
  rw [show UScalar.add i (1#usize) = (i + 1#usize : Result Std.Usize) from rfl] at hw1eq
  -- bounds for left_index in each case
  have hi0lt : (0#usize).val = 0 := by norm_num [UScalar.val]
  -- left_index rewrite depending on i = 0
  have hL : ∃ wL : Std.Usize,
      (if i = 0#usize then n - 1#usize else i - 1#usize : Result Std.Usize) = ok wL ∧
      wL.val < colors.val.length := by
    by_cases hi0 : i = 0#usize
    · obtain ⟨v, hv, hvval⟩ := uscalar_sub_val n (1#usize) (by rw [h1]; omega)
      refine ⟨v, by rw [if_pos hi0]; exact hv, ?_⟩
      have hb : v.val = n.val - 1 := by rw [hvval, h1]
      rw [hb, ← hlen]; exact Nat.sub_lt hnpos (by norm_num)
    · have hi1ge : 1 ≤ i.val := by
        rcases Nat.lt_or_ge i.val 1 with h | h
        · exact absurd (UScalar.val_eq_imp_iff.mpr (by simpa using h)) hi0
        · exact h
      obtain ⟨v, hv, hvval⟩ := uscalar_sub_val i (1#usize) (by rw [h1]; omega)
      refine ⟨v, by rw [if_neg hi0]; exact hv, ?_⟩
      have hb : v.val = i.val - 1 := by rw [hvval, h1]
      rw [hb, ← hlen]
      calc i.val - 1 < i.val := Nat.sub_lt hi1ge (by norm_num)
        _ ≤ n.val := le_of_lt hi_lt
  obtain ⟨wL, hLrw, hLlt⟩ := hL
  -- middle index i is in bounds
  have hMid : colors.index_usize i = ok ((colors.val)[(i : ℕ)]) :=
    index_usize_val colors i hi_lt'
  -- right_index value and bound (depends on w1 = i+1)
  obtain ⟨wR, hRrw, hRlt⟩ :
      ∃ v : Std.Usize, ((if w1 = n then (ok 0#usize : Result Std.Usize) else ok w1)) = ok v ∧
        v.val < colors.val.length := by
    by_cases hi1 : w1 = n
    · refine ⟨0#usize, by rw [if_pos hi1], ?_⟩
      have : (0#usize).val = 0 := by norm_num [UScalar.val]
      rw [this]; omega
    · refine ⟨w1, by rw [if_neg hi1], ?_⟩
      have hne : w1.val ≠ n.val := fun h => hi1 (UScalar.val_eq_imp_iff.mpr h)
      rw [hw1val]; omega
  unfold number_of_alternating_groups_loop.body
  rw [if_pos hin, hLrw, hw1eq]
  simp only [bind_ok]
  rw [hRrw]
  simp only [bind_ok]
  -- collapse the two remaining index_usize binds
  rw [hMid]
  rw [index_usize_val colors wL hLlt]
  rw [index_usize_val colors wR hRlt]
  simp only [bind_ok]
  -- handle the nested-if on count, providing c and bounds
  by_cases hA : (((colors.val)[(i:ℕ)] != (colors.val)[(wL:ℕ)]) = true)
  · by_cases hB : (((colors.val)[(i:ℕ)] != (colors.val)[(wR:ℕ)]) = true)
    · -- count + 1 branch
      rw [if_pos hA, if_pos hB]
      obtain ⟨v, hv, hvval⟩ := iscalar_add_one_val count hcn hcbound
      rw [hv]
      simp only [bind_ok]
      refine ⟨v, w1, rfl, hw1val, ?_, ?_⟩
      · omega
      · omega
    · -- count branch (right differs)
      rw [if_pos hA, if_neg hB]
      simp only [bind_ok]
      refine ⟨count, w1, rfl, hw1val, le_refl _, ?_⟩
      omega
  · -- count branch (left differs)
    rw [if_neg hA]
    simp only [bind_ok]
    refine ⟨count, w1, rfl, hw1val, le_refl _, ?_⟩
    omega

set_option maxRecDepth 16000 in
/-- One unfolding step of the loop. -/
theorem loop_step (colors : Slice Std.I64) (n : Std.Usize) (count : Std.I64) (i : Std.Usize) :
    number_of_alternating_groups_loop colors n count i =
      (do let r ← number_of_alternating_groups_loop.body colors n count i
          match r with
            | cont x => number_of_alternating_groups_loop colors n x.1 x.2
            | done x => ok x) := by
  have heta : ∀ x : Std.I64 × Std.Usize,
      Aeneas.Std.loop
        (fun x => number_of_alternating_groups_loop.body colors n x.1 x.2) x =
      Aeneas.Std.loop
        (fun x => number_of_alternating_groups_loop.body colors n x.1 x.2) (x.1, x.2) :=
        fun x => rfl
  conv_lhs => unfold number_of_alternating_groups_loop Aeneas.Std.loop
  dsimp only
  simp only [number_of_alternating_groups_loop]
  congr 1
  funext r
  cases r with
  | cont x => exact heta x
  | done x => rfl

/-- When `i ≥ n`, the body terminates immediately with `done count`. -/
theorem body_done (colors : Slice Std.I64) (n : Std.Usize) (count : Std.I64) (i : Std.Usize)
    (hin : ¬ i < n) :
    number_of_alternating_groups_loop.body colors n count i = ok (done count) := by
  unfold number_of_alternating_groups_loop.body
  rw [if_neg hin]

/-- Main loop bound: starting from any `(count, i)` with `count ≤ i`, the loop
    terminates with a value `v` satisfying `count ≤ v ≤ n`. -/
theorem loop_bound (colors : Slice Std.I64) (n : Std.Usize) (hlen : n.val = colors.val.length)
    (h_nbound : n.val < 2 ^ UScalarTy.Usize.numBits) (h_nsmall : n.val ≤ 100) :
    ∀ (k : ℕ) (count : Std.I64) (i : Std.Usize),
      (0 : ℤ) ≤ count.val → count.val ≤ i.val → i.val + k = n.val →
      ∃ v : Std.I64,
        number_of_alternating_groups_loop colors n count i = ok v ∧
        count.val ≤ v.val ∧ v.val ≤ n.val := by
  intro k
  induction k with
  | zero =>
    intro count i hcn0 hcount hni
    -- here i.val = n.val, so ¬ i < n
    have hin : ¬ i < n := by
      rw [UScalar.lt_equiv]; omega
    refine ⟨count, ?_, le_refl _, ?_⟩
    · rw [loop_step, body_done colors n count i hin]
      simp only [bind_ok]
    · have : i.val = n.val := by omega
      have : (count.val : ℤ) ≤ (i.val : ℤ) := hcount
      omega
  | succ k ih =>
    intro count i hcn0 hcount hni
    by_cases hin : i < n
    · -- body steps forward
      have hcbound : count.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1) := by
        have hmax := IScalar.hmax count
        have h64 : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 := by norm_num [IScalarTy.I64]
        rw [h64]
        have hci : count.val ≤ (i.val : ℤ) := hcount
        have hin : i.val ≤ n.val := le_of_lt ((UScalar.lt_equiv i n).mp hin)
        have hn100 : (n.val : ℤ) ≤ 100 := by exact_mod_cast h_nsmall
        have : count.val ≤ (100 : ℤ) := by
          calc count.val ≤ (i.val : ℤ) := hci
            _ ≤ (n.val : ℤ) := by exact_mod_cast hin
            _ ≤ 100 := hn100
        omega
      obtain ⟨c, j, hbody, hjval, hcge, hcle⟩ :=
        body_step colors n count i hin hcn0 hcbound hlen h_nbound
      rw [loop_step, hbody]
      simp only [bind_ok]
      -- recurse on (c, j)
      have hni' : j.val + k = n.val := by
        rw [hjval, ← hni]; ring
      have hcn0' : (0 : ℤ) ≤ c.val := le_trans hcn0 hcge
      have hjvalZ : (j.val : ℤ) = (i.val : ℤ) + 1 := by exact_mod_cast hjval
      have hci : c.val ≤ (j.val : ℤ) := by
        have : count.val ≤ (i.val : ℤ) := by exact_mod_cast hcount
        rw [hjvalZ]; omega
      have hciN : c.val ≤ j.val := by exact_mod_cast hci
      obtain ⟨v, hveq, hvge, hvle⟩ := ih c j hcn0' hciN hni'
      exact ⟨v, hveq, by omega, hvle⟩
    · -- i.val = n.val since i.val + (k+1) = n.val and i.val ≤ n.val
      have hni2 : ¬ i < n := hin
      refine ⟨count, ?_, le_refl _, ?_⟩
      · rw [loop_step, body_done colors n count i hni2]
        simp only [bind_ok]
      · omega

end Aegis.NumberOfAlternatingGroups

end -- Aegis.NumberOfAlternatingGroups.Code.LoopBound

/-!
# Specifications of `Aegis.NumberOfAlternatingGroups.number_of_alternating_groups`

LeetCode problem `alternating-groups-i`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.NumberOfAlternatingGroups

  attribute [local instance] Classical.propDecidable

  def lenOf (colors : Slice Std.I64) : ℕ := colors.val.length

  def colorAt (colors : Slice Std.I64) (i : ℕ) : ℤ := (colors.val.getD i 0#i64).val

  def entriesAreBits (colors : Slice Std.I64) : Prop :=
    ∀ i, i < lenOf colors → colorAt colors i = 0 ∨ colorAt colors i = 1

  def isAlternatingCenter (colors : Slice Std.I64) (i : ℕ) : Prop :=
    colorAt colors i ≠ colorAt colors ((i + lenOf colors - 1) % lenOf colors) ∧
      colorAt colors i ≠ colorAt colors ((i + 1) % lenOf colors)

  noncomputable def alternatingCount (colors : Slice Std.I64) : ℕ :=
    ((List.range (lenOf colors)).filter (fun i => decide (isAlternatingCenter colors i))).length

  def allColorsEqual (colors : Slice Std.I64) : Prop :=
    ∃ c : ℤ, (c = 0 ∨ c = 1) ∧ ∀ i, i < lenOf colors → colorAt colors i = c

  def isRunStart (colors : Slice Std.I64) (i : ℕ) : Prop :=
    colorAt colors i ≠ colorAt colors ((i + lenOf colors - 1) % lenOf colors)

  noncomputable def runLen (colors : Slice Std.I64) (i : ℕ) : ℕ :=
    ((List.range (lenOf colors + 1)).find?
          (fun k => decide (0 < k ∧ colorAt colors ((i + k) % lenOf colors) ≠ colorAt colors i))).getD
      (lenOf colors)

  noncomputable def numRuns (colors : Slice Std.I64) : ℕ :=
    if allColorsEqual colors then 1
    else ((List.range (lenOf colors)).filter (fun i => decide (isRunStart colors i))).length

  noncomputable def runsOfLength (colors : Slice Std.I64) (k : ℕ) : ℕ :=
    ((List.range (lenOf colors)).filter
        (fun i => decide (isRunStart colors i ∧ runLen colors i = k))).length

  /-- The function returns a result r (it does not fail), and r equals the number of indices i with 0 <= i < n such that colors[i] != colors[(i + n - 1) mod n] and colors[i] != colors[(i + 1) mod n]. Equivalently, r counts the alternating groups, taking the tile with index i as the middle tile of the three contiguous circular tiles (i-1, i, i+1).
    Preconditions: Let n = len(colors). 3 <= n <= 100, and for every i with 0 <= i < n, colors[i] is either 0 or 1. -/
  theorem spec_1 (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
      (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors) :
      ∃ r : Std.I64,
        Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r ∧
          r.val = (alternatingCount colors : ℤ) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
        (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors), ∃ r : Std.I64,
          Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r ∧
            r.val = (alternatingCount colors : ℤ)) := by
    sorry

  /-- The function returns a result (it does not fail or panic) for every input satisfying the preconditions.
    Preconditions: Let n = len(colors). 3 <= n <= 100, and for every i with 0 <= i < n, colors[i] is either 0 or 1. -/
  theorem spec_2 (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
      (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors) :
      ∃ r : Std.I64,
        Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
        (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors), ∃ r : Std.I64,
          Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r) := by
    sorry

  /-- Whenever the function returns a result r, 0 <= r <= len(colors).
    Preconditions: Let n = len(colors). 3 <= n <= 100, and for every i with 0 <= i < n, colors[i] is either 0 or 1. -/
  theorem spec_3 (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
      (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors) :
      ∀ r : Std.I64,
        Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r →
          0 ≤ r.val ∧ r.val ≤ (lenOf colors : ℤ) := by
    intro r hr
    set n : Std.Usize := Slice.len colors with hn
    -- Unfold to the loop invocation.
    have hfun : Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors =
        Aegis.NumberOfAlternatingGroups.number_of_alternating_groups_loop colors
          n 0#i64 0#usize := rfl
    have hlen : n.val = colors.val.length := Slice.len_val colors
    have hlenOf : lenOf colors = colors.val.length := rfl
    have hnsmall : n.val ≤ 100 := by rw [hlen, ← hlenOf]; exact h_le
    have hnpos : 0 < n.val := by rw [hlen, ← hlenOf]; omega
    have hbound : n.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax n
    -- apply the loop bound with k = n.val
    obtain ⟨v, hveq, hvge, hvle⟩ :=
      Aegis.NumberOfAlternatingGroups.loop_bound colors n hlen hbound hnsmall
        n.val 0#i64 0#usize
        (by norm_num [IScalar.val])
        (by norm_num [IScalar.val])
        (by have h0 : ((0#usize : Std.Usize).val) = 0 := by norm_num [UScalar.val]
            rw [h0, Nat.zero_add])
    -- combine
    have hrval : r.val = v.val := by
      have hrv : ok r = ok v := by rw [← hr, hfun, hveq]
      have : r = v := ok_injective hrv
      rw [this]
    have hlenEq : (lenOf colors : ℤ) = (n.val : ℤ) := by rw [hlenOf, ← hlen]
    refine ⟨?_, ?_⟩
    · rw [hrval]; exact hvge
    · rw [hrval, hlenEq]; exact hvle

  theorem spec_3_neg :
      ¬ (∀ (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
        (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors), ∀ r : Std.I64,
          Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r →
            0 ≤ r.val ∧ r.val ≤ (lenOf colors : ℤ)) := by
    sorry

  /-- The function returns a result r, and r = 0.
    Preconditions: Let n = len(colors). 3 <= n <= 100, every colors[i] is either 0 or 1, and there is a value c in {0,1} such that colors[i] = c for every i with 0 <= i < n. -/
  theorem spec_4 (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
      (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors)
      (h_const : allColorsEqual colors) :
      ∃ r : Std.I64,
        Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r ∧ r.val = 0 := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
        (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors)
        (h_const : allColorsEqual colors), ∃ r : Std.I64,
          Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r ∧ r.val = 0) := by
    sorry

  /-- The function returns a result r, and r = 1.
    Preconditions: Let n = len(colors) = 3, every colors[i] is either 0 or 1, and the colors are not all equal, i.e. there exist indices i and j with colors[i] != colors[j]. -/
  theorem spec_5 (colors : Slice Std.I64) (h_len : lenOf colors = 3)
      (h_bits : entriesAreBits colors)
      (h_ne : ∃ i j : ℕ, i < lenOf colors ∧ j < lenOf colors ∧ colorAt colors i ≠ colorAt colors j) :
      ∃ r : Std.I64,
        Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r ∧ r.val = 1 := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (colors : Slice Std.I64) (h_len : lenOf colors = 3)
        (h_bits : entriesAreBits colors)
        (h_ne : ∃ i j : ℕ, i < lenOf colors ∧ j < lenOf colors ∧ colorAt colors i ≠ colorAt colors j), ∃ r : Std.I64,
          Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r ∧ r.val = 1) := by
    sorry

  /-- The function returns a result r, and r = len(colors).
    Preconditions: Let n = len(colors). 3 <= n <= 100, n is even, every colors[i] is either 0 or 1, and for every i with 0 <= i < n, colors[i] != colors[(i + 1) mod n]. -/
  theorem spec_6 (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
      (h_le : lenOf colors ≤ 100) (h_even : lenOf colors % 2 = 0) (h_bits : entriesAreBits colors)
      (h_alt : ∀ i, i < lenOf colors → colorAt colors i ≠ colorAt colors ((i + 1) % lenOf colors)) :
      ∃ r : Std.I64,
        Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r ∧
          r.val = (lenOf colors : ℤ) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
        (h_le : lenOf colors ≤ 100) (h_even : lenOf colors % 2 = 0) (h_bits : entriesAreBits colors)
        (h_alt : ∀ i, i < lenOf colors → colorAt colors i ≠ colorAt colors ((i + 1) % lenOf colors)), ∃ r : Std.I64,
          Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r ∧
            r.val = (lenOf colors : ℤ)) := by
    sorry

  /-- Whenever the function returns a result r and r = len(colors), then len(colors) is even and for every i with 0 <= i < len(colors), colors[i] != colors[(i + 1) mod len(colors)].
    Preconditions: Let n = len(colors). 3 <= n <= 100, and for every i with 0 <= i < n, colors[i] is either 0 or 1. -/
  theorem spec_7 (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
      (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors) :
      ∀ r : Std.I64,
        Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r →
          r.val = (lenOf colors : ℤ) →
            lenOf colors % 2 = 0 ∧
              ∀ i, i < lenOf colors →
                colorAt colors i ≠ colorAt colors ((i + 1) % lenOf colors) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
        (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors), ∀ r : Std.I64,
          Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r →
            r.val = (lenOf colors : ℤ) →
              lenOf colors % 2 = 0 ∧
                ∀ i, i < lenOf colors →
                  colorAt colors i ≠ colorAt colors ((i + 1) % lenOf colors)) := by
    sorry

  /-- Whenever number_of_alternating_groups colors returns r and number_of_alternating_groups colors2 returns r2, r = r2.
    Preconditions: Let n = len(colors). Both colors and colors2 have length n, 3 <= n <= 100, every entry of both is either 0 or 1, and for every i with 0 <= i < n, colors2[i] = 1 - colors[i]. -/
  theorem spec_8 (colors colors2 : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
      (h_le : lenOf colors ≤ 100) (h_len2 : lenOf colors2 = lenOf colors)
      (h_bits : entriesAreBits colors) (h_bits2 : entriesAreBits colors2)
      (h_compl : ∀ i, i < lenOf colors → colorAt colors2 i = 1 - colorAt colors i) :
      ∀ r r2 : Std.I64,
        Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r →
          Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors2 = ok r2 →
            r.val = r2.val := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (colors colors2 : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
        (h_le : lenOf colors ≤ 100) (h_len2 : lenOf colors2 = lenOf colors)
        (h_bits : entriesAreBits colors) (h_bits2 : entriesAreBits colors2)
        (h_compl : ∀ i, i < lenOf colors → colorAt colors2 i = 1 - colorAt colors i), ∀ r r2 : Std.I64,
          Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r →
            Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors2 = ok r2 →
              r.val = r2.val) := by
    sorry

  /-- Whenever the function returns a result r, r equals the number of circular runs of colors whose length is exactly 1. Here a circular run is a maximal set of consecutive indices modulo n on which colors is constant; if all tiles have the same color, the whole circle is one circular run of length n.
    Preconditions: Let n = len(colors). 3 <= n <= 100, and for every i with 0 <= i < n, colors[i] is either 0 or 1. -/
  theorem spec_9 (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
      (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors) :
      ∀ r : Std.I64,
        Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r →
          r.val = (runsOfLength colors 1 : ℤ) := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
        (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors), ∀ r : Std.I64,
          Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r →
            r.val = (runsOfLength colors 1 : ℤ)) := by
    sorry

  /-- Whenever the function returns a result r, r = 0 if and only if every circular run of colors has length at least 2.
    Preconditions: Let n = len(colors). 3 <= n <= 100, every colors[i] is either 0 or 1, and not all colors are equal. -/
  theorem spec_10 (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
      (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors)
      (h_ne : ¬ allColorsEqual colors) :
      ∀ r : Std.I64,
        Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r →
          (r.val = 0 ↔
            ∀ i, i < lenOf colors → isRunStart colors i → 2 ≤ runLen colors i) := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
        (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors)
        (h_ne : ¬ allColorsEqual colors), ∀ r : Std.I64,
          Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r →
            (r.val = 0 ↔
              ∀ i, i < lenOf colors → isRunStart colors i → 2 ≤ runLen colors i)) := by
    sorry

  /-- Whenever the function returns a result r, r > 0 if and only if there exists an index i with 0 <= i < n such that colors[i] != colors[(i + n - 1) mod n] and colors[i] != colors[(i + 1) mod n].
    Preconditions: Let n = len(colors). 3 <= n <= 100, and for every i with 0 <= i < n, colors[i] is either 0 or 1. -/
  theorem spec_11 (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
      (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors) :
      ∀ r : Std.I64,
        Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r →
          (0 < r.val ↔ ∃ i, i < lenOf colors ∧ isAlternatingCenter colors i) := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (colors : Slice Std.I64) (h_ge : 3 ≤ lenOf colors)
        (h_le : lenOf colors ≤ 100) (h_bits : entriesAreBits colors), ∀ r : Std.I64,
          Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors = ok r →
            (0 < r.val ↔ ∃ i, i < lenOf colors ∧ isAlternatingCenter colors i)) := by
    sorry

  end AegisSpec.NumberOfAlternatingGroups
