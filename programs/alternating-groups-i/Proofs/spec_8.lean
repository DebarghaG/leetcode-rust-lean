import Aegis.NumberOfAlternatingGroups.Code.Funs

/-
Proof of `spec_8` (alternating-groups-i).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.NumberOfAlternatingGroups.Code.AltGroupsSpec

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.NumberOfAlternatingGroups

/-- Reduction of `x + 1#usize` when the result stays below the address limit. -/
theorem uscalar_add_ok (x : Std.Usize)
    (h : x.val + 1 < 2 ^ (System.Platform.numBits)) :
    (x + 1#usize : Result Std.Usize) = ok ⟨x.val + 1, h⟩ := by
  show Aeneas.Std.UScalar.tryMk _ _ = _
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  simp only [show ((1#usize : Std.Usize) : ℕ) = 1 from rfl]
  have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize (x.val + 1) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    simp only [decide_eq_true_eq]
    show x.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits
    rw [show Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits from rfl]
    exact h
  rw [dif_pos hb]
  rfl

/-- Reduction of `x - 1#usize` when `x ≥ 1`. -/
theorem uscalar_sub_one_ok (x : Std.Usize)
    (h : 1 ≤ x.val) (h2 : x.val < 2 ^ (System.Platform.numBits)) :
    (x - 1#usize : Result Std.Usize) = ok ⟨x.val - 1, by
      show x.val - 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits
      rw [show Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits from rfl]
      omega⟩ := by
  show Aeneas.Std.UScalar.sub x _ = _
  unfold Aeneas.Std.UScalar.sub
  rw [if_neg]
  · show ok _ = ok _
    simp only [show ((1#usize : Std.Usize) : ℕ) = 1 from rfl]
    congr 1
    apply UScalar.val_eq_imp
    show (BitVec.ofNat UScalarTy.Usize.numBits (x.val - 1)).toNat = x.val - 1
    rw [show (BitVec.ofNat UScalarTy.Usize.numBits (x.val - 1)).toNat
          = (x.val - 1) % 2 ^ UScalarTy.Usize.numBits from rfl]
    apply Nat.mod_eq_of_lt
    show x.val - 1 < 2 ^ UScalarTy.Usize.numBits
    rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl]
    omega
  · show ¬ ((x : ℕ) < ((1#usize : Std.Usize) : ℕ))
    simp only [show ((1#usize : Std.Usize) : ℕ) = 1 from rfl]
    omega

/-- For an in-bounds index, `index_usize` returns the element accessed via the
    underlying list's `getD` with the `Std.I64` default. -/
theorem index_usize_eq (colors : Slice Std.I64) (idx : Std.Usize)
    (h : idx < colors.len) :
    colors.index_usize idx = ok (colors.val.getD (idx : ℕ) 0#i64) := by
  unfold Aeneas.Std.Slice.index_usize
  have hlt : (idx : ℕ) < colors.val.length := by
    simpa [Slice.len] using h
  have hb : colors[idx]? = some (colors.val.getD (idx : ℕ) 0#i64) := by
    show (colors.val)[(idx : ℕ)]? = some (colors.val.getD (idx : ℕ) 0#i64)
    rw [List.getElem?_eq_getElem hlt, List.getElem_eq_getD]
  rw [hb]

/-- The `!=` comparison on `Std.I64` as a Boolean agrees with the comparison on
    the underlying values. -/
theorem i64_ne_bool (a b : Std.I64) :
    ((a != b : Bool)) = decide (a.val ≠ b.val) := by
  rcases Decidable.em (a = b) with h | h
  · subst h; simp
  · have hv : a.val ≠ b.val := fun heq => h (IScalar.val_eq_imp a b heq)
    have hbeq : (a == b : Bool) = false := beq_eq_false_iff_ne.mpr h
    have hbne : (a != b : Bool) = true := by
      rw [bne, hbeq]; rfl
    rw [eq_comm, hbne, decide_eq_true_eq]; exact hv

/-- Under the complement relation on values (each in `{0,1}`), the inequality
    comparison of two elements is preserved. -/
theorem compare_preserved (a b a' b' : Std.I64)
    (ha : a.val = 0 ∨ a.val = 1) (hb : b.val = 0 ∨ b.val = 1)
    (ha' : a'.val = 1 - a.val) (hb' : b'.val = 1 - b.val) :
    ((a != b : Bool)) = (a' != b' : Bool) := by
  rw [i64_ne_bool, i64_ne_bool]
  congr 1
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [ha, hb, ha', hb']

/-- The (possibly updated) counter value depends only on the comparisons of
    `middle`, `left`, `right`, and those comparisons are preserved under the
    complement relation. -/
theorem count1_congr (count : Std.I64)
    (left mid right left2 mid2 right2 : Std.I64)
    (hml : (mid != left : Bool) = (mid2 != left2 : Bool))
    (hmr : (mid != right : Bool) = (mid2 != right2 : Bool)) :
    (if (mid != left) = true then if (mid != right) = true then count + 1#i64 else ok count else ok count) =
    (if (mid2 != left2) = true then if (mid2 != right2) = true then count + 1#i64 else ok count else ok count) := by
  rw [hml, hmr]

/-- The complement relation, phrased on the underlying list `getD` values,
    propagates through the loop body: if every entry of `colors2` is the bit
    complement of the corresponding entry of `colors` (and all entries are bits),
    then the two body functions agree at every state. -/
theorem bodies_agree_of_compl (colors colors2 : Slice Std.I64) (n : Std.Usize)
    (hn : n = colors.len) (hn2 : n = colors2.len)
    (h_bits : ∀ j, j < (n : ℕ) →
        (colors.val.getD j (0#i64)).val = 0 ∨ (colors.val.getD j (0#i64)).val = 1)
    (h_bits2 : ∀ j, j < (n : ℕ) →
        (colors2.val.getD j (0#i64)).val = 0 ∨ (colors2.val.getD j (0#i64)).val = 1)
    (h_compl : ∀ j, j < (n : ℕ) →
        (colors2.val.getD j (0#i64)).val = 1 - (colors.val.getD j (0#i64)).val) :
    ∀ (count : Std.I64) (i : Std.Usize),
      number_of_alternating_groups_loop.body colors n count i =
        number_of_alternating_groups_loop.body colors2 n count i := by
  intro count i
  by_cases hin : i < n
  · -- Nat-level facts about the three indices, uniform across conditionals.
    have hi : (i : ℕ) < (n : ℕ) := hin
    -- a Usize value below `n` is below `colors.len` (= `colors2.len`).
    have toColors : ∀ v : Std.Usize, (v : ℕ) < (n : ℕ) → v < colors.len := by
      intro v hv; rw [← hn]; exact hv
    have toColors2 : ∀ v : Std.Usize, (v : ℕ) < (n : ℕ) → v < colors2.len := by
      intro v hv; rw [← hn2]; exact hv
    have hnb : (n : ℕ) < 2 ^ System.Platform.numBits := by
      have := UScalar.hmax n
      rwa [show Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits from rfl] at this
    have hlb : (i : ℕ) < 2 ^ System.Platform.numBits := by
      have := UScalar.hmax i
      rwa [show Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits from rfl] at this
    have hlb' : (i : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := hlb
    have hpow : (2:ℕ) ^ System.Platform.numBits = 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
      rfl
    -- `n ≥ 1` since the loop is running (`i < n`).
    have hn1 : 1 ≤ (n : ℕ) := Nat.one_le_iff_ne_zero.mpr (by omega)
    -- the concrete value of `i1 = i + 1`.
    have hi1val : ((i + 1#usize : Result Std.Usize)) = ok ⟨(i:ℕ) + 1, by
      show (i:ℕ) + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits
      rw [show Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits from rfl]; omega⟩ :=
      uscalar_add_ok i (by
        show (i:ℕ) + 1 < 2 ^ (System.Platform.numBits)
        omega)
    unfold number_of_alternating_groups_loop.body
    rw [if_pos hin]
    -- bound for `i + 1`.
    have hi1bound : (i:ℕ) + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      rw [← hpow]; omega
    -- bounds for the two possible left indices.
    have hnbound : (n:ℕ) - 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      rw [← hpow]; omega
    by_cases hi0 : i = 0#usize
    · -- left_index = n - 1
      rw [if_pos hi0]
      rw [uscalar_sub_one_ok n hn1 hnb, hi1val]
      simp only [Std.pure_bind]
      -- right_index split: i1.val = i.val + 1
      by_cases hin1 : (⟨(i:ℕ) + 1, hi1bound⟩ : Std.Usize) = n
      · rw [if_pos hin1]
        simp only [Std.pure_bind, if_pos hin]
        -- reduce the three index_usize reads on both sides
        rw [index_usize_eq colors _ (toColors _ (by
          show (n:ℕ) - 1 < (n:ℕ); omega)),
            index_usize_eq colors _ (toColors _ hi),
            index_usize_eq colors _ (toColors _ (by
              show (0:ℕ) < (n:ℕ); omega))]
        rw [index_usize_eq colors2 _ (toColors2 _ (by
          show (n:ℕ) - 1 < (n:ℕ); omega)),
            index_usize_eq colors2 _ (toColors2 _ hi),
            index_usize_eq colors2 _ (toColors2 _ (by
              show (0:ℕ) < (n:ℕ); omega))]
        simp only [Std.pure_bind]
        congr 1
        apply count1_congr
        · exact compare_preserved _ _ _ _ (h_bits _ hi) (h_bits _ (by
            show (n:ℕ) - 1 < (n:ℕ); omega))
            (h_compl _ hi) (h_compl _ (by show (n:ℕ) - 1 < (n:ℕ); omega))
        · exact compare_preserved _ _ _ _ (h_bits _ hi) (h_bits _ (by
            show (0:ℕ) < (n:ℕ); omega))
            (h_compl _ hi) (h_compl _ (by show (0:ℕ) < (n:ℕ); omega))
      · rw [if_neg hin1]
        simp only [Std.pure_bind, if_pos hin]
        have hi1n : (i:ℕ) + 1 < (n:ℕ) := by
          have hne : (i:ℕ) + 1 ≠ (n:ℕ) := by
            intro he; apply hin1; exact UScalar.val_eq_imp _ _ he
          omega
        rw [index_usize_eq colors (⟨(n:ℕ) - 1, hnbound⟩ : Std.Usize) (toColors _ (by
          show (n:ℕ) - 1 < (n:ℕ); omega)),
            index_usize_eq colors i (toColors _ hi),
            index_usize_eq colors (⟨(i:ℕ) + 1, hi1bound⟩ : Std.Usize) (toColors _ hi1n)]
        rw [index_usize_eq colors2 (⟨(n:ℕ) - 1, hnbound⟩ : Std.Usize) (toColors2 _ (by
          show (n:ℕ) - 1 < (n:ℕ); omega)),
            index_usize_eq colors2 i (toColors2 _ hi),
            index_usize_eq colors2 (⟨(i:ℕ) + 1, hi1bound⟩ : Std.Usize) (toColors2 _ hi1n)]
        simp only [Std.pure_bind]
        congr 1
        apply count1_congr
        · exact compare_preserved _ _ _ _ (h_bits _ hi) (h_bits _ (by
            show (n:ℕ) - 1 < (n:ℕ); omega))
            (h_compl _ hi) (h_compl _ (by show (n:ℕ) - 1 < (n:ℕ); omega))
        · exact compare_preserved _ _ _ _ (h_bits _ hi) (h_bits _ hi1n)
            (h_compl _ hi) (h_compl _ hi1n)
    · -- left_index = i - 1
      rw [if_neg hi0]
      rw [uscalar_sub_one_ok i (by
            have hine : (i:ℕ) ≠ 0 := by
              intro h0; apply hi0; exact UScalar.val_eq_imp i (0#usize) (by simp [h0])
            omega) hlb, hi1val]
      simp only [Std.pure_bind]
      -- right_index split
      by_cases hin1 : (⟨(i:ℕ) + 1, hi1bound⟩ : Std.Usize) = n
      · rw [if_pos hin1]
        simp only [Std.pure_bind]
        have hine0 : (i:ℕ) ≠ 0 := by
          intro h0; apply hi0; exact UScalar.val_eq_imp i (0#usize) (by simp [h0])
        have hi1n : (0:ℕ) < (n:ℕ) := by omega
        set li : Std.Usize := ⟨(i:ℕ) - 1, by
              show (i:ℕ) - 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits
              rw [show Aeneas.Std.UScalarTy.Usize.numBits
                    = System.Platform.numBits from rfl]; omega⟩ with hli
        rw [index_usize_eq colors li (toColors _ (by
            show (i:ℕ) - 1 < (n:ℕ); omega)),
            index_usize_eq colors i (toColors _ hi),
            index_usize_eq colors (0#usize) (toColors _ hi1n)]
        rw [index_usize_eq colors2 li (toColors2 _ (by
            show (i:ℕ) - 1 < (n:ℕ); omega)),
            index_usize_eq colors2 i (toColors2 _ hi),
            index_usize_eq colors2 (0#usize) (toColors2 _ hi1n)]
        simp only [Std.pure_bind, if_pos hin]
        congr 1
        apply count1_congr
        · exact compare_preserved _ _ _ _ (h_bits _ hi) (h_bits _ (by
            show (i:ℕ) - 1 < (n:ℕ); omega))
            (h_compl _ hi) (h_compl _ (by show (i:ℕ) - 1 < (n:ℕ); omega))
        · exact compare_preserved _ _ _ _ (h_bits _ hi) (h_bits _ hi1n)
            (h_compl _ hi) (h_compl _ hi1n)
      · rw [if_neg hin1]
        simp only [Std.pure_bind]
        have hine0 : (i:ℕ) ≠ 0 := by
          intro h0; apply hi0; exact UScalar.val_eq_imp i (0#usize) (by simp [h0])
        have hi1n : (i:ℕ) + 1 < (n:ℕ) := by
          have hne : (i:ℕ) + 1 ≠ (n:ℕ) := by
            intro he; apply hin1; exact UScalar.val_eq_imp _ _ he
          omega
        set li : Std.Usize := ⟨(i:ℕ) - 1, by
              show (i:ℕ) - 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits
              rw [show Aeneas.Std.UScalarTy.Usize.numBits
                    = System.Platform.numBits from rfl]; omega⟩ with hli
        rw [index_usize_eq colors li (toColors _ (by
            show (i:ℕ) - 1 < (n:ℕ); omega)),
            index_usize_eq colors i (toColors _ hi),
            index_usize_eq colors (⟨(i:ℕ) + 1, hi1bound⟩ : Std.Usize) (toColors _ hi1n)]
        rw [index_usize_eq colors2 li (toColors2 _ (by
            show (i:ℕ) - 1 < (n:ℕ); omega)),
            index_usize_eq colors2 i (toColors2 _ hi),
            index_usize_eq colors2 (⟨(i:ℕ) + 1, hi1bound⟩ : Std.Usize) (toColors2 _ hi1n)]
        simp only [Std.pure_bind, if_pos hin]
        congr 1
        apply count1_congr
        · exact compare_preserved _ _ _ _ (h_bits _ hi) (h_bits _ (by
            show (i:ℕ) - 1 < (n:ℕ); omega))
            (h_compl _ hi) (h_compl _ (by show (i:ℕ) - 1 < (n:ℕ); omega))
        · exact compare_preserved _ _ _ _ (h_bits _ hi) (h_bits _ hi1n)
            (h_compl _ hi) (h_compl _ hi1n)
  · -- both bodies return ok (done count)
    unfold number_of_alternating_groups_loop.body
    simp only [if_neg hin]

/-- If the two slices produce identical body functions, the whole loops agree. -/
theorem loop_congr (c1 c2 : Slice Std.I64) (n : Std.Usize)
    (H : ∀ (count : Std.I64) (i : Std.Usize),
        number_of_alternating_groups_loop.body c1 n count i =
          number_of_alternating_groups_loop.body c2 n count i) :
    ∀ (count : Std.I64) (i : Std.Usize),
      number_of_alternating_groups_loop c1 n count i =
        number_of_alternating_groups_loop c2 n count i := by
  -- the body functions are equal, so the fixed points agree
  have hbody : (fun s : Std.I64 × Std.Usize =>
        number_of_alternating_groups_loop.body c1 n s.1 s.2) =
      (fun s : Std.I64 × Std.Usize =>
        number_of_alternating_groups_loop.body c2 n s.1 s.2) := by
    funext s
    exact H s.1 s.2
  intro count i
  show Aeneas.Std.loop _ (count, i) = Aeneas.Std.loop _ (count, i)
  rw [hbody]

end Aegis.NumberOfAlternatingGroups

end -- Aegis.NumberOfAlternatingGroups.Code.AltGroupsSpec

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
    sorry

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
    intro r r2 hr hr2
    -- The two slices produce identical loop bodies, hence the same output.
    set n : Std.Usize := Slice.len colors with hn_def
    -- Nat-level length facts.
    have hlen_colors : (n : ℕ) = lenOf colors := rfl
    have hlen_colors2 : (colors2.val.length : ℕ) = lenOf colors2 := rfl
    have hn2 : n = colors2.len := by
      show colors.len = colors2.len
      have hh : ((colors.len : ℕ)) = ((colors2.len : ℕ)) := by
        have hh2 : lenOf colors2 = lenOf colors := h_len2
        unfold lenOf at hh2
        show colors.val.length = colors2.val.length
        exact hh2.symm
      have hco : ∀ a b : Std.Usize, (a : ℕ) = (b : ℕ) → a = b := by
        intro a b hab
        exact UScalar.val_eq_imp_iff.mpr hab
      exact hco _ _ hh
    -- bit and complement hypotheses rephrased on `getD`.
    have hb : ∀ j, j < (n : ℕ) →
        (colors.val.getD j (0#i64)).val = 0 ∨ (colors.val.getD j (0#i64)).val = 1 := by
      intro j hj
      have hjn : j < lenOf colors := by rw [← hlen_colors]; exact hj
      exact h_bits j hjn
    have hb2 : ∀ j, j < (n : ℕ) →
        (colors2.val.getD j (0#i64)).val = 0 ∨ (colors2.val.getD j (0#i64)).val = 1 := by
      intro j hj
      have hjn : j < lenOf colors2 := by
        have : (colors2.val.length : ℕ) = lenOf colors2 := rfl
        omega
      exact h_bits2 j hjn
    have hc : ∀ j, j < (n : ℕ) →
        (colors2.val.getD j (0#i64)).val = 1 - (colors.val.getD j (0#i64)).val := by
      intro j hj
      have hjc : j < lenOf colors := by rw [← hlen_colors]; exact hj
      have := h_compl j hjc
      unfold colorAt at this
      exact this
    -- the bodies agree, so the loops agree
    have hn_colors : n = colors.len := rfl
    have hbody := Aegis.NumberOfAlternatingGroups.bodies_agree_of_compl colors colors2 n hn_colors hn2 hb hb2 hc
    have hloop := Aegis.NumberOfAlternatingGroups.loop_congr colors colors2 n hbody 0#i64 0#usize
    have heq : Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors
        = Aegis.NumberOfAlternatingGroups.number_of_alternating_groups colors2 := by
      show Aegis.NumberOfAlternatingGroups.number_of_alternating_groups_loop colors n 0#i64 0#usize
        = Aegis.NumberOfAlternatingGroups.number_of_alternating_groups_loop colors2 colors2.len 0#i64 0#usize
      rw [← hn2]
      exact hloop
    rw [heq] at hr
    rw [hr] at hr2
    have hr3 : r = r2 := by
      rw [Result.ok.injEq] at hr2
      exact hr2
    exact congrArg (fun x : Std.I64 => x.val) hr3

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
