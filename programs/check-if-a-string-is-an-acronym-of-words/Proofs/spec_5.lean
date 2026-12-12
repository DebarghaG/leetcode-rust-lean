import Aegis.IsAcronym.Code.Funs

/-
Proof of `spec_5` (check-if-a-string-is-an-acronym-of-words).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsAcronym.is_acronym`

LeetCode problem `check-if-a-string-is-an-acronym-of-words`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result



open Aegis.IsAcronym Result in
/-- For a valid `Usize` index, `Slice.index_usize` returns the element. -/
theorem index_usize_eq_ok {α : Type} (v : Slice α) (i : Std.Usize)
    (h : (i : Nat) < v.val.length) :
    Slice.index_usize v i = ok (v.val[i]) := by
  unfold Slice.index_usize
  have hv : v[i]? = some (v[i]) := by simp
  rw [hv]
  rfl

open Aegis.IsAcronym in
theorem is_acronym_loop.step (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Std.Usize) :
    is_acronym_loop words s i =
      (do let r ← is_acronym_loop.body words s i
          match r with
            | ControlFlow.cont x => is_acronym_loop words s x
            | ControlFlow.done x => ok x) := by
  conv_lhs => rw [is_acronym_loop, Aeneas.Std.loop.eq_def]
  simp only [is_acronym_loop]
  congr 1
  funext r
  cases r <;> rfl

namespace AegisSpec.IsAcronym

def byteAt? (s : Slice Std.U8) (i : Nat) : Option Nat :=
  (s.val[i]?).map (fun b => b.val)

def firstByte? (w : alloc.vec.Vec Std.U8) : Option Nat :=
  (w.val.head?).map (fun b => b.val)

def firstByteAt? (words : Slice (alloc.vec.Vec Std.U8)) (i : Nat) : Option Nat :=
  (words.val[i]?).bind firstByte?

def headByte (w : alloc.vec.Vec Std.U8) (h : 0 < w.val.length) : Std.U8 :=
  w.val.get ⟨0, h⟩

def initialsMatch (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) : Prop :=
  ∀ i, i < words.val.length → byteAt? s i = firstByteAt? words i

open Aegis.IsAcronym in
/-- Under `initialsMatch` with the word at `j` nonempty and `j` in range, the first byte of `words[j]` equals byte `j` of `s`. -/
theorem initials_firstByte (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (hmi : initialsMatch words s) (j : Nat) (hj : j < words.val.length)
    (hw : 0 < (words.val[j]).val.length) (hs : j < s.val.length) :
    ((words.val[j]).val.head!.val) = (s.val[j]).val := by
  have hthis := hmi j hj
  simp only [byteAt?, firstByteAt?, firstByte?] at hthis
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hs] at hthis
  -- hthis : some (s[j].val) = (some words[j]).bind firstByte?
  have hne : (words.val[j]).val ≠ [] := by
    intro hnil
    rw [hnil] at hw
    simp at hw
  have hwj : (words.val[j]).val.head? = some ((words.val[j]).val.head!) := by
    obtain ⟨a, rest, hfr⟩ := List.exists_cons_of_ne_nil hne
    rw [hfr]
    simp [List.head!]
  simp only [firstByte?, Option.bind_some] at hthis
  rw [hwj] at hthis
  simp only [Option.map_some] at hthis
  exact (Option.some.injEq _ _ ▸ hthis).symm

def allLower (s : Slice Std.U8) : Prop :=
  ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122

def WordsIn (words : Slice (alloc.vec.Vec Std.U8)) : Prop :=
  1 ≤ words.val.length ∧ words.val.length ≤ 100 ∧
    (∀ w, w ∈ words.val → 1 ≤ w.val.length ∧ w.val.length ≤ 10) ∧
    (∀ w, w ∈ words.val → allLower w.slice)

def BytesIn (s : Slice Std.U8) : Prop :=
  1 ≤ s.val.length ∧ s.val.length ≤ 100 ∧ allLower s

def Pre (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) : Prop :=
  WordsIn words ∧ BytesIn s

def firstn (s : Slice α) (j : Nat) : Slice α :=
  Slice.from (s.val.take j) (by
    have h1 : s.val.length = s.leng := Aeneas.Data.ListN.ListN_length s.list
    have h2 : (s.val.take j).length ≤ s.val.length := by
      rw [List.length_take]
      omega
    have h3 : s.leng ≤ Usize.max := s.bound
    omega)

def snoc (s : Slice α) (x : α) (h : (s.val ++ [x]).length ≤ Usize.max) : Slice α :=
  Slice.from (s.val ++ [x]) h

/-- The `tryMk` of a `Usize` value whose bound holds succeeds. -/
theorem tryMk_eq_ok_of_bound {x : ℕ} (h : x < 2 ^ UScalarTy.Usize.numBits) :
    Aeneas.Std.UScalar.tryMk UScalarTy.Usize x = ok (Aeneas.Std.UScalar.ofNatCore x h) := by
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt Aeneas.Std.Result.ofOption
  rw [dif_pos (by unfold Aeneas.Std.UScalar.check_bounds; rw [decide_eq_true_eq]; exact h)]

/-- `1 ≤ cMax` for a `Usize`. -/
theorem one_le_cMaxUsize : (1 : ℕ) ≤ Aeneas.Std.UScalar.cMax UScalarTy.Usize := by decide

/-- The add `i + 1` in the error-propagating `Usize` arithmetic succeeds when the bound holds. -/
theorem add_one_eq_ok (i : Std.Usize) (hb : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize) = ok (Aeneas.Std.UScalar.ofNatCore ((i : ℕ) + 1) hb) := by
  show Aeneas.Std.UScalar.add i (Aeneas.Std.UScalar.ofNat 1 one_le_cMaxUsize) = _
  show Aeneas.Std.UScalar.tryMk UScalarTy.Usize (↑i + ↑(Aeneas.Std.UScalar.ofNat 1 one_le_cMaxUsize)) = _
  have h1 : ((Aeneas.Std.UScalar.ofNat 1 one_le_cMaxUsize : Std.Usize) : ℕ) = 1 :=
    Aeneas.Std.UScalar.ofNatCore_val_eq (Aeneas.Std.UScalar.bound_suffices UScalarTy.Usize 1 one_le_cMaxUsize)
  have hb' : ((↑i + ↑(Aeneas.Std.UScalar.ofNat 1 one_le_cMaxUsize) : ℕ)) < 2 ^ UScalarTy.Usize.numBits := by
    rw [h1]; exact hb
  rw [tryMk_eq_ok_of_bound hb']
  congr 1

open Aegis.IsAcronym in
/-- For a nonempty word, the `Vec.index` at byte position `0` returns the first byte. -/
theorem vec_index_first_eq_ok (word : alloc.vec.Vec Std.U8)
    (h : 0 < word.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) word 0#usize
      = ok (word.val[0]) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
  show (core.slice.index.SliceIndexUsizeSlice U8).index 0#usize word.slice = _
  simp only [core.slice.index.Usize.index]
  -- goal: word.slice.index_usize 0#usize = ok (word.val[0])
  have h0 : ((0#usize : Std.Usize) : Nat) < word.slice.val.length := h
  have := index_usize_eq_ok word.slice 0#usize h0
  rw [this]
  rfl

open Aegis.IsAcronym in
/-- Body reduction in the in-bounds case: when the first byte of `words[i]` matches byte `i`
of `s` and `words[i]` is nonempty, the body continues with `i+1`. -/
theorem is_acronym_loop.body_inbounds (words : Slice (alloc.vec.Vec Std.U8))
    (s : Slice Std.U8) (i : Std.Usize) (hi : i < Slice.len words)
    (hs : (i : Nat) < s.val.length)
    (hw : 0 < (words.val[(i : Nat)]).val.length)
    (hmatch : (words.val[(i : Nat)]).val.head!.val = (s.val[(i : Nat)]).val)
    (hb : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ v : Std.Usize,
      is_acronym_loop.body words s i = ok (ControlFlow.cont v) ∧
        ((v : Nat) = (i : Nat) + 1) := by
  unfold is_acronym_loop.body
  have hiwords : (i : Nat) < words.val.length := by
    have : (Slice.len words : Nat) = words.val.length := rfl
    rw [← this]; exact hi
  have hi1 : words.index_usize i = ok (words.val[(i : Nat)]) :=
    index_usize_eq_ok words i hiwords
  have hi3 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      words.val[(i : Nat)] 0#usize = ok (words.val[(i : Nat)].val[0]) :=
    vec_index_first_eq_ok _ hw
  have hi4 : s.index_usize i = ok (s.val[(i : Nat)]) :=
    index_usize_eq_ok s i hs
  -- i2 = word.len ≠ 0 since nonempty
  have hi2 : ¬ (alloc.vec.Vec.len words.val[(i : Nat)] = (0#usize : Std.Usize)) := by
    intro hc
    have hlen : (alloc.vec.Vec.len words.val[(i : Nat)] : Nat)
        = (words.val[(i : Nat)].val.length : Nat) := alloc.vec.Vec.len_val _
    have h0 : ((0#usize : Std.Usize) : Nat) = 0 := by rfl
    rw [hc, h0] at hlen
    omega
  -- i3 = word.val[0] = head!.val
  have hhead : words.val[(i : Nat)].val[0] = (words.val[(i : Nat)].val.head!).val := by
    have hne : words.val[(i : Nat)].val ≠ [] := by
      intro hnil
      have : words.val[(i : Nat)].val.length = 0 := by rw [hnil]; rfl
      omega
    obtain ⟨a, rest, hfr⟩ := List.exists_cons_of_ne_nil hne
    simp [hfr, List.head!]
  -- i3 != i4 is false
  rw [if_pos hi]
  simp only [hi1, hi3, hi4, bind_ok]
  rw [if_neg hi2]
  rw [if_neg (by simp [hhead]; exact hmatch)]
  rw [add_one_eq_ok i hb]
  simp only [bind_ok]
  exact ⟨_, rfl, Aeneas.Std.UScalar.ofNatCore_val_eq hb⟩

open Aegis.IsAcronym in
/-- Base case: when the index is past the word list, the loop returns `true`. -/
theorem is_acronym_loop.base (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Std.Usize) (hi : ¬ (i < Slice.len words)) :
    is_acronym_loop.body words s i = ok (ControlFlow.done true) := by
  unfold is_acronym_loop.body
  rw [if_neg hi]

open Aegis.IsAcronym in
/-- The loop body always returns a result (it never errors), and when it continues
the next index is exactly `i + 1`. -/
theorem is_acronym_loop.body_total (words : Slice (alloc.vec.Vec Std.U8))
    (s : Slice Std.U8) (i : Std.Usize) (hsmall : (i : Nat) ≤ 100)
    (hws : words.val.length ≤ s.val.length) :
    ∃ c, is_acronym_loop.body words s i = ok c ∧
      (∀ v, c = ControlFlow.cont v → (i : Nat) < words.val.length ∧ (v : Nat) = (i : Nat) + 1) := by
  unfold is_acronym_loop.body
  by_cases hi : i < Slice.len words
  · rw [if_pos hi]
    have hiwords : (i : Nat) < words.val.length := by
      have : (Slice.len words : Nat) = words.val.length := rfl
      rw [← this]; exact hi
    have hs : (i : Nat) < s.val.length := lt_of_lt_of_le hiwords hws
    have hi1 : words.index_usize i = ok (words.val[(i : Nat)]) :=
      index_usize_eq_ok words i hiwords
    have hi4 : s.index_usize i = ok (s.val[(i : Nat)]) :=
      index_usize_eq_ok s i hs
    simp only [hi1, hi4, bind_ok]
    by_cases hi2 : alloc.vec.Vec.len words.val[(i : Nat)] = (0#usize : Std.Usize)
    · rw [if_pos hi2]
      exact ⟨ControlFlow.done false, rfl, fun v hv => absurd hv (by simp)⟩
    · rw [if_neg hi2]
      have hw : 0 < (words.val[(i : Nat)]).val.length := by
        have hlen : (alloc.vec.Vec.len words.val[(i : Nat)] : Nat)
            = (words.val[(i : Nat)].val.length : Nat) := alloc.vec.Vec.len_val _
        have h0 : ((0#usize : Std.Usize) : Nat) = 0 := by rfl
        have hneN : (alloc.vec.Vec.len words.val[(i : Nat)] : Nat) ≠ 0 := by
          intro hc
          apply hi2
          apply UScalar.val_eq_imp_iff.mpr
          rw [hc, h0]
        omega
      have hi3 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          words.val[(i : Nat)] 0#usize = ok (words.val[(i : Nat)].val[0]) :=
        vec_index_first_eq_ok _ hw
      simp only [hi3, bind_ok]
      split
      · exact ⟨ControlFlow.done false, rfl, fun v hv => absurd hv (by simp)⟩
      · have hb : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have hcle : (Aeneas.Std.UScalar.cMax UScalarTy.Usize : ℕ) = 2 ^ 32 - 1 := by decide
          have hbound := UScalar.bound_suffices UScalarTy.Usize ((i : Nat) + 1)
            (by
              rw [hcle]; omega)
          simpa only [UScalarTy.numBits] using hbound
        rw [add_one_eq_ok i hb]
        simp only [bind_ok]
        refine ⟨_, rfl, fun v hv => ?_⟩
        have hveq : v = Aeneas.Std.UScalar.ofNatCore ((i : Nat) + 1) hb := by
          injection hv with h; exact h.symm
        rw [hveq]
        exact ⟨hiwords, Aeneas.Std.UScalar.ofNatCore_val_eq hb⟩
  · rw [if_neg hi]
    exact ⟨ControlFlow.done true, rfl, fun v hv => absurd hv (by simp)⟩

open Aegis.IsAcronym in
/-- The loop always terminates, returning some boolean result. -/
theorem is_acronym_loop.loop_total (words : Slice (alloc.vec.Vec Std.U8))
    (s : Slice Std.U8) (i : Std.Usize) (hsmall : (i : Nat) ≤ 100)
    (hw100 : words.val.length ≤ 100)
    (hws : words.val.length ≤ s.val.length) :
    ∃ b, is_acronym_loop words s i = ok b := by
  -- strong induction on the number of remaining words
  generalize hk : words.val.length - (i : Nat) = k
  induction k using Nat.strong_induction_on generalizing i words s with
  | _ k IH =>
    obtain ⟨c, hbody, hcont⟩ := is_acronym_loop.body_total words s i hsmall hws
    rw [is_acronym_loop.step, hbody]
    simp only [bind_ok]
    cases c with
    | done b => exact ⟨b, rfl⟩
    | cont x =>
      obtain ⟨hilen, hx⟩ := hcont x rfl
      have hrest : words.val.length - (x : Nat) < k := by
        have := hk; rw [hx]; omega
      have hxsmall : (x : Nat) ≤ 100 := by
        rw [hx]; omega
      exact IH (words.val.length - (x : Nat)) hrest words s x hxsmall hw100 hws rfl

open Aegis.IsAcronym in
/-- The `is_acronym` function always returns a result (it never errors). -/
theorem is_acronym_total (words : Slice (alloc.vec.Vec Std.U8))
    (s : Slice Std.U8) (i : Std.Usize) (hsmall : (i : Nat) ≤ 100)
    (hw100 : words.val.length ≤ 100)
    (hws : words.val.length ≤ s.val.length) :
    ∃ b, Aegis.IsAcronym.is_acronym words s = ok b := by
  unfold Aegis.IsAcronym.is_acronym
  by_cases hlens : Slice.len words = Slice.len s
  · rw [if_neg (by simp [hlens])]
    exact is_acronym_loop.loop_total words s 0#usize (Nat.zero_le _) hw100 hws
  · rw [if_pos (by simp [hlens])]
    exact ⟨false, rfl⟩

open Aegis.IsAcronym in
/-- The `is_acronym` function always returns a result (it never errors), without any
length hypothesis. -/
theorem is_acronym_total' (words : Slice (alloc.vec.Vec Std.U8))
    (s : Slice Std.U8) (hw100 : words.val.length ≤ 100) :
    ∃ b, Aegis.IsAcronym.is_acronym words s = ok b := by
  unfold Aegis.IsAcronym.is_acronym
  by_cases hlens : Slice.len words = Slice.len s
  · have hws : words.val.length ≤ s.val.length := by
      have hwlen : ((Slice.len words : Nat)) = words.val.length := rfl
      have hslen : ((Slice.len s : Nat)) = s.val.length := rfl
      have heq : ((Slice.len words : Nat)) = ((Slice.len s : Nat)) := by
        rw [hlens]
      omega
    exact is_acronym_total words s 0#usize (Nat.zero_le _) hw100 hws
  · rw [if_pos (by simp [hlens])]
    exact ⟨false, rfl⟩

open Aegis.IsAcronym in
/-- The loop terminates and returns `true` when all words from index `i` onward are nonempty
and match the first bytes of `s`, and there are no more words than bytes. -/
theorem is_acronym_loop.terminates (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Std.Usize) (hlen : (i : Nat) ≤ words.val.length)
    (hsmall : (i : Nat) ≤ 100)
    (hword100 : words.val.length ≤ 100)
    (hws : words.val.length ≤ s.val.length)
    (hmatch : ∀ j (hj : j < words.val.length) (hsj : j < s.val.length), (i : Nat) ≤ j →
      (words.val[j]'hj).val.head!.val = (s.val[j]'hsj).val)
    (hne : ∀ j (hj : j < words.val.length), 0 < (words.val[j]'hj).val.length) :
    is_acronym_loop words s i = ok true := by
  -- strong induction on the number of remaining words
  generalize hk : words.val.length - (i : Nat) = k
  induction k using Nat.strong_induction_on generalizing i words s with
  | _ k IH =>
    by_cases hi : i < Slice.len words
    · -- in-bounds step
      have hiwords : (i : Nat) < words.val.length := by
        have : (Slice.len words : Nat) = words.val.length := rfl
        rw [← this]; exact hi
      have hs : (i : Nat) < s.val.length := lt_of_lt_of_le hiwords hws
      have hw : 0 < (words.val[(i : Nat)]).val.length := hne _ hiwords
      have hmatchi : (words.val[(i : Nat)]).val.head!.val = (s.val[(i : Nat)]).val :=
        hmatch (i : Nat) hiwords hs (le_refl _)
      have hb : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have hcle : (Aeneas.Std.UScalar.cMax UScalarTy.Usize : ℕ) = 2 ^ 32 - 1 := by decide
        have hbound := UScalar.bound_suffices UScalarTy.Usize ((i : Nat) + 1)
          (by have := hsmall; rw [hcle]; omega)
        simpa only [UScalarTy.numBits] using hbound
      obtain ⟨v, hbody, hv⟩ := is_acronym_loop.body_inbounds words s i hi hs hw hmatchi hb
      rw [is_acronym_loop.step, hbody]
      simp only [bind_ok]
      have hvt : (v : Nat) = (i : Nat) + 1 := hv
      have hrest : words.val.length - (v : Nat) < k := by
        have := hk; rw [hvt]; omega
      -- hypotheses for the recursive call at index v
      have hlen' : (v : Nat) ≤ words.val.length := by rw [hvt]; omega
      have hws' : words.val.length ≤ s.val.length := hws
      have hmatch' : ∀ j (hj : j < words.val.length) (hsj : j < s.val.length),
          (v : Nat) ≤ j →
          (words.val[j]'hj).val.head!.val = (s.val[j]'hsj).val := by
        intro j hj hsj hjv
        exact hmatch j hj hsj (by omega)
      have hne' : ∀ j (hj : j < words.val.length), 0 < (words.val[j]'hj).val.length := hne
      exact IH (words.val.length - (v : Nat)) hrest words s v hlen' (by omega) hword100 hws' hmatch' hne' rfl
    · -- base case
      have hbase := is_acronym_loop.base words s i hi
      rw [is_acronym_loop.step, hbase]
      simp only [bind_ok]

/-- The function returns a result r, and r = true if and only if len(s) = len(words) and, for every i with 0 <= i < len(words), s[i] = words[i][0] (the first byte of words[i]).
  Preconditions: 1 <= len(words) <= 100; 1 <= len(s) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 10; every byte of every words[i] and of s lies in the inclusive range 97..122 (ASCII lowercase letters). -/
theorem spec_1 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true ↔ s.val.length = words.val.length ∧ initialsMatch words s) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true ↔ s.val.length = words.val.length ∧ initialsMatch words s)) := by
  sorry

/-- For every input satisfying the preconditions, the function returns a result r; it does not fail, panic, overflow, or access memory out of bounds.
  Preconditions: Same as spec_1. -/
theorem spec_2 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r) := by
  sorry

/-- The function returns a result r, and if r = true then len(s) = len(words).
  Preconditions: Same as spec_1. -/
theorem spec_3 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true → s.val.length = words.val.length) := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true → s.val.length = words.val.length)) := by
  sorry

/-- The function returns a result r, and if r = true then, for every i with 0 <= i < len(words), s[i] = words[i][0].
  Preconditions: Same as spec_1. -/
theorem spec_4 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true → initialsMatch words s) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true → initialsMatch words s)) := by
  sorry

/-- The function returns a result r, and if len(s) = len(words) and, for every i with 0 <= i < len(words), s[i] = words[i][0], then r = true.
  Preconditions: Same as spec_1. -/
theorem spec_5 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (s.val.length = words.val.length → initialsMatch words s → r = true) := by
  have hword100 : words.val.length ≤ 100 := h.1.2.1
  obtain ⟨b, hb⟩ := is_acronym_total' words s hword100
  refine ⟨b, hb, fun hlen hmi => ?_⟩
  -- when the lengths agree and initials match, the function runs the loop
  have hlens : Slice.len words = Slice.len s := by
    apply UScalar.val_eq_imp_iff.mpr
    exact hlen.symm
  have hws : words.val.length ≤ s.val.length := le_of_eq hlen.symm
  have hred : Aegis.IsAcronym.is_acronym words s
      = Aegis.IsAcronym.is_acronym_loop words s 0#usize := by
    unfold Aegis.IsAcronym.is_acronym
    rw [if_neg (by simp [hlens])]
  -- bounds extracted from the preconditions
  have hne : ∀ j (hj : j < words.val.length), 0 < (words.val[j]'hj).val.length := by
    intro j hj
    have hmem := List.getElem_mem hj
    have := h.1.2.2.1 (words.val[j]) hmem
    omega
  have hsbound : ∀ j (hj : j < words.val.length), j < s.val.length :=
    fun j hj => lt_of_lt_of_le hj hws
  have hmatch : ∀ j (hj : j < words.val.length) (hsj : j < s.val.length),
      (0 : Nat) ≤ j →
      (words.val[j]'hj).val.head!.val = (s.val[j]'hsj).val := by
    intro j hj hsj _
    exact initials_firstByte words s hmi j hj (hne j hj) (hsbound j hj)
  have hloop := is_acronym_loop.terminates words s 0#usize
    (Nat.zero_le _) (Nat.zero_le _) hword100 hws hmatch hne
  -- both compute the same result, so `b = true`
  have htrue : Aegis.IsAcronym.is_acronym words s = ok true := by
    rw [hred]; exact hloop
  rw [htrue] at hb
  exact (Result.ok.injEq ▸ hb).symm

theorem spec_5_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (s.val.length = words.val.length → initialsMatch words s → r = true)) := by
  sorry

/-- The function returns a result r, and if len(s) != len(words) then r = false.
  Preconditions: Same as spec_1. -/
theorem spec_6 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (s.val.length ≠ words.val.length → r = false) := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (s.val.length ≠ words.val.length → r = false)) := by
  sorry

/-- For every byte string s satisfying the preconditions, if for every i with 0 <= i < len(words), words[i] and words'[i] are nonempty and words[i][0] = words'[i][0], then is_acronym(words, s) and is_acronym(words', s) return the same Boolean value.
  Preconditions: Same as spec_1, and additionally words' is a slice of Vec U8 also satisfying the preconditions with len(words') = len(words). -/
theorem spec_7 (words words' : Slice (alloc.vec.Vec Std.U8))
    (hw : WordsIn words) (hw' : WordsIn words')
    (hlen : words.val.length = words'.val.length)
    (hagree : ∀ i, i < words.val.length → firstByteAt? words i = firstByteAt? words' i) :
    ∀ s, BytesIn s →
      ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
        Aegis.IsAcronym.is_acronym words' s = ok r := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (words words' : Slice (alloc.vec.Vec Std.U8))
    (hw : WordsIn words) (hw' : WordsIn words')
    (hlen : words.val.length = words'.val.length)
    (hagree : ∀ i, i < words.val.length → firstByteAt? words i = firstByteAt? words' i), ∀ s, BytesIn s →
      ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
        Aegis.IsAcronym.is_acronym words' s = ok r) := by
  sorry

/-- The function returns a result r, and if r = true, then the call is_acronym(words ++ [w], s ++ [w[0]]) returns true, where w[0] is the first byte of w and words ++ [w] extends the word list by one word.
  Preconditions: Same as spec_1, and additionally w is a Vec U8 with 1 <= len(w) <= 10 whose bytes all lie in 97..122, and len(words) + 1 <= 100 and len(s) + 1 <= 100. -/
theorem spec_8 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s)
    (w : alloc.vec.Vec Std.U8)
    (hw1 : 1 ≤ w.val.length) (hw2 : w.val.length ≤ 10)
    (hwb : ∀ b, b ∈ w.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwl : words.val.length + 1 ≤ 100) (hsl : s.val.length + 1 ≤ 100)
    (hwu : (words.val ++ [w]).length ≤ Usize.max)
    (hsu : (s.val ++ [headByte w (by omega)]).length ≤ Usize.max) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true →
        Aegis.IsAcronym.is_acronym (snoc words w hwu)
          (snoc s (headByte w (by omega)) hsu) = ok true) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s)
    (w : alloc.vec.Vec Std.U8)
    (hw1 : 1 ≤ w.val.length) (hw2 : w.val.length ≤ 10)
    (hwb : ∀ b, b ∈ w.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwl : words.val.length + 1 ≤ 100) (hsl : s.val.length + 1 ≤ 100)
    (hwu : (words.val ++ [w]).length ≤ Usize.max)
    (hsu : (s.val ++ [headByte w (by omega)]).length ≤ Usize.max), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true →
        Aegis.IsAcronym.is_acronym (snoc words w hwu)
          (snoc s (headByte w (by omega)) hsu) = ok true)) := by
  sorry

/-- The function returns a result r, and if r = true, then the call is_acronym(words, s ++ [c]) returns false, where s ++ [c] is the byte string obtained by appending c to s.
  Preconditions: Same as spec_1, and additionally c is a byte with 97 <= c <= 122 and len(s) + 1 <= 100. -/
theorem spec_9 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s)
    (c : Std.U8) (hc1 : 97 ≤ c.val) (hc2 : c.val ≤ 122)
    (hsl : s.val.length + 1 ≤ 100)
    (hsu : (s.val ++ [c]).length ≤ Usize.max) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true → Aegis.IsAcronym.is_acronym words (snoc s c hsu) = ok false) := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s)
    (c : Std.U8) (hc1 : 97 ≤ c.val) (hc2 : c.val ≤ 122)
    (hsl : s.val.length + 1 ≤ 100)
    (hsu : (s.val ++ [c]).length ≤ Usize.max), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true → Aegis.IsAcronym.is_acronym words (snoc s c hsu) = ok false)) := by
  sorry

/-- If the call is_acronym(words ++ [w], t) returns true, then the call is_acronym(words, t[0:len(words)]) returns true, where t[0:len(words)] denotes the slice consisting of the first len(words) bytes of t (this slice is well-defined because a true result forces len(t) = len(words) + 1).
  Preconditions: words and t satisfy the preconditions, w is a Vec U8 with 1 <= len(w) <= 10 whose bytes all lie in 97..122, and len(words) + 1 <= 100. -/
theorem spec_10 (words : Slice (alloc.vec.Vec Std.U8)) (t : Slice Std.U8)
    (h : Pre words t)
    (w : alloc.vec.Vec Std.U8)
    (hw1 : 1 ≤ w.val.length) (hw2 : w.val.length ≤ 10)
    (hwb : ∀ b, b ∈ w.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwl : words.val.length + 1 ≤ 100)
    (hwu : (words.val ++ [w]).length ≤ Usize.max) :
    Aegis.IsAcronym.is_acronym (snoc words w hwu) t = ok true →
      Aegis.IsAcronym.is_acronym words (firstn t words.val.length) = ok true := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (t : Slice Std.U8)
    (h : Pre words t)
    (w : alloc.vec.Vec Std.U8)
    (hw1 : 1 ≤ w.val.length) (hw2 : w.val.length ≤ 10)
    (hwb : ∀ b, b ∈ w.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwl : words.val.length + 1 ≤ 100)
    (hwu : (words.val ++ [w]).length ≤ Usize.max), Aegis.IsAcronym.is_acronym (snoc words w hwu) t = ok true →
      Aegis.IsAcronym.is_acronym words (firstn t words.val.length) = ok true) := by
  sorry

/-- If the call is_acronym(words, s) returns true, then for every j with 1 <= j <= len(words), the call is_acronym(words[0:j], s[0:j]) returns true, where words[0:j] is the slice of the first j words and s[0:j] is the slice of the first j bytes of s.
  Preconditions: Same as spec_1. -/
theorem spec_11 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    Aegis.IsAcronym.is_acronym words s = ok true →
      ∀ j, 1 ≤ j → j ≤ words.val.length →
        Aegis.IsAcronym.is_acronym (firstn words j) (firstn s j) = ok true := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s), Aegis.IsAcronym.is_acronym words s = ok true →
      ∀ j, 1 ≤ j → j ≤ words.val.length →
        Aegis.IsAcronym.is_acronym (firstn words j) (firstn s j) = ok true) := by
  sorry

end AegisSpec.IsAcronym
