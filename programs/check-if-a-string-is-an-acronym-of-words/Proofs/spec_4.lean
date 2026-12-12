import Aegis.IsAcronym.Code.Funs

/-
Proof of `spec_4` (check-if-a-string-is-an-acronym-of-words).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsAcronym.IsAcronymOps

/-!
# Operational characterization of `Aegis.IsAcronym.is_acronym`

This module proves clean operational lemmas about the Aeneas/Funtype interpreter
definition of `is_acronym`, used to discharge the specifications in `Specs.lean`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.IsAcronym

/-- Unfolding equation for the `loop` combinator. -/
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x = (do let r ← body x; match r with
      | cont x => Aeneas.Std.loop body x
      | done x => ok x) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- In-bounds indexing of a `Slice` via `Usize`. -/
theorem index_usize_in_bounds {α : Type} (w : Slice α) (i : Std.Usize)
    (hi : i.val < w.val.length) :
    Slice.index_usize w i = ok (w.val[i.val]) := by
  unfold Slice.index_usize
  have h : w[i]? = some (w.val[i.val]) := by simp
  rw [h]

/-- Accessing the first byte of a nonempty vector. -/
theorem vec_index_zero_in_bounds (word : alloc.vec.Vec Std.U8)
    (h : 0 < word.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) word 0#usize
      = ok (word.val[0]) := by
  show word.slice.index_usize 0#usize = ok (word.val[0])
  have hb : (0#usize).val < word.slice.val.length := h
  exact index_usize_in_bounds word.slice 0#usize hb

/-- A nonempty vector has nonzero `len`. -/
theorem vec_len_ne_zero (word : alloc.vec.Vec Std.U8) (h : 0 < word.val.length) :
    word.len ≠ 0#usize := by
  intro hc
  unfold alloc.vec.Vec.len at hc
  have := congrArg UScalar.val hc
  rw [Usize.ofNatCore_val_eq, UScalar.ofNatCore_val_eq] at this
  omega

/-- No-overflow value of the monadic `Usize` addition `i + 1`. -/
theorem usize_add_one (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize)
      = ok (Std.UScalar.ofNatCore (i.val + 1) (by omega) : Std.Usize) := by
  show Std.UScalar.add i (Usize.ofNatCore 1 _) = _
  unfold Std.UScalar.add Std.UScalar.tryMk Std.UScalar.tryMkOpt
  simp only [Std.UScalar.check_bounds]
  have h1 : (Usize.ofNatCore 1 (by omega)).val = 1 := Usize.ofNatCore_val_eq _
  rw [h1]
  have hb : decide (i.val + 1 < 2 ^ UScalarTy.Usize.numBits) = true :=
    decide_eq_true_iff.mpr h
  simp only [hb, dif_pos]
  rfl

/-- The body of `is_acronym_loop`, in the in-bounds case where the word is
nonempty and its first byte matches `s[i]`, continues the loop. -/
theorem body_in_bounds_match (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Std.Usize) (hi : i.val < words.val.length) (hi_s : i.val < s.val.length)
    (hne : 0 < (words.val[i.val]).val.length)
    (hmatch : (words.val[i.val]).val[0] = s.val[i.val])
    (hbo : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    is_acronym_loop.body words s i
      = ok (cont (Std.UScalar.ofNatCore (i.val + 1) (by omega) : Std.Usize)) := by
  unfold is_acronym_loop.body
  have hlt : i < words.len := hi
  simp only [hlt, if_true]
  rw [index_usize_in_bounds words i hi]
  simp only [bind_ok]
  have hlen : (words.val[i.val]).len ≠ 0#usize := vec_len_ne_zero _ hne
  split_ifs with c1 c2
  · exact absurd c1 hlen
  · rw [vec_index_zero_in_bounds _ hne, index_usize_in_bounds s i hi_s]
    simp only [bind_ok]
    split_ifs with c2
    · exact absurd c2 (by simp [hmatch])
    · rw [usize_add_one i hbo]
      simp only [bind_ok]

/-- The body returns `done false` when the current word is empty. -/
theorem body_done_false_empty (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Std.Usize) (hi : i.val < words.val.length)
    (hne : (words.val[i.val]).val.length = 0) :
    is_acronym_loop.body words s i = ok (done false) := by
  unfold is_acronym_loop.body
  have hlt : i < words.len := hi
  have hlen : (words.val[i.val]).len = 0#usize := by
    have hv : (words.val[i.val]).len.val = (0#usize).val := by
      rw [Usize.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]
      exact hne
    exact UScalar.val_eq_imp_iff.mpr hv
  simp only [hlt, if_true]
  rw [index_usize_in_bounds words i hi]
  simp only [bind_ok]
  split_ifs with c1
  · rfl
  · exact absurd hlen c1

/-- The body returns `done false` when the first byte of the word mismatches `s[i]`. -/
theorem body_done_false_mismatch (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Std.Usize) (hi : i.val < words.val.length) (hi_s : i.val < s.val.length)
    (hne : 0 < (words.val[i.val]).val.length)
    (hmatch : (words.val[i.val]).val[0] ≠ s.val[i.val]) :
    is_acronym_loop.body words s i = ok (done false) := by
  unfold is_acronym_loop.body
  have hlt : i < words.len := hi
  simp only [hlt, if_true]
  rw [index_usize_in_bounds words i hi]
  simp only [bind_ok]
  have hlen : (words.val[i.val]).len ≠ 0#usize := vec_len_ne_zero _ hne
  split_ifs with c1 c2
  · exact absurd c1 hlen
  · rw [vec_index_zero_in_bounds _ hne, index_usize_in_bounds s i hi_s]
    simp only [bind_ok]
    split_ifs with c2
    · rfl
    · exact absurd c2 (by simp [hmatch])

/-- The body returns `done true` when the index has reached the end of the word list. -/
theorem body_done_true (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Std.Usize) (hi : ¬ i.val < words.val.length) :
    is_acronym_loop.body words s i = ok (done true) := by
  unfold is_acronym_loop.body
  have hlt : ¬ i < words.len := hi
  simp only [hlt, if_false]

/-- The predicate: from index `i` onwards, every word is nonempty and its first byte
matches the corresponding byte of `s`. Stated via `getElem?` so no bounds proofs are
needed. -/
def AcronymPred (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (i : Nat) : Prop :=
  ∀ (k : Nat), i ≤ k → k < words.val.length →
    (s.val[k]?).map (fun b : Std.U8 => b.val)
      = (words.val[k]?).bind (fun w : alloc.vec.Vec Std.U8 => w.val.head?.map (·.val))

instance (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (i : Nat) :
    Decidable (AcronymPred words s i) := by
  unfold AcronymPred
  infer_instance

/-- For a nonempty word, the mapped head equals the first byte. -/
theorem head_map_eq_getElem (w : alloc.vec.Vec Std.U8) (h : 0 < w.val.length) :
    w.val.head?.map (·.val) = w.val[0]'h := by
  rw [List.head?_eq_getElem?]
  rw [List.getElem?_eq_getElem (l := w.val) (i := 0) (by omega)]
  rfl

/-- For a vector, the coerced first element (via `Vec` indexing) equals the first
element of the underlying list. -/
theorem vec_first_eq_getElem (w : alloc.vec.Vec Std.U8) (h : 0 < w.val.length) :
    ((w[0]'(by omega)) : Nat) = (w.val[0]'h : Nat) := by
  rfl

/-- For a vector, the coerced element at index `j` (via `Vec` indexing) equals the
element of the underlying list at `j`. -/
theorem vec_index_eq_getElem (w : alloc.vec.Vec Std.U8) (j : Nat) (hj : j < w.val.length) :
    ((w[j]'hj) : Nat) = (w.val[j]'hj : Nat) := by
  rfl

/-- Unfolding equation for `is_acronym_loop` into the raw `loop` form. -/
theorem is_acronym_loop_unfold (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Std.Usize) :
    is_acronym_loop words s i = Aeneas.Std.loop
      (fun i1 => is_acronym_loop.body words s i1) i := by
  rfl

/-- Operational characterization of the loop: starting from index `i`, the loop
returns `true` exactly when `AcronymPred` holds from `i`. -/
theorem loop_char (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) :
    ∀ (i : Std.Usize) (n : Nat), words.val.length - i.val = n →
      i.val ≤ words.val.length → words.val.length ≤ s.val.length →
      words.val.length ≤ 255 →
      i.val + 1 < 2 ^ UScalarTy.Usize.numBits →
      is_acronym_loop words s i
        = ok (decide (AcronymPred words s i.val)) := by
  intro i n hn hle hsw hlen hbo
  induction n generalizing i with
  | zero =>
    -- i.val = words.val.length, loop terminates immediately
    have hstart : i.val = words.val.length := by omega
    rw [is_acronym_loop_unfold, loop_unfold]
    have hbody : is_acronym_loop.body words s i = ok (done true) := by
      apply body_done_true
      simp only [Nat.not_lt]
      omega
    rw [hbody]
    -- the predicate is vacuously true
    have hP : (decide (AcronymPred words s i.val)) = true := by
      rw [decide_eq_true_iff]
      intro k hk1 hk2
      omega
    rw [hP]
    simp
  | succ m ih =>
    -- i.val < words.val.length
    have hlt : i.val < words.val.length := by omega
    have hi_s : i.val < s.val.length := lt_of_lt_of_le hlt hsw
    -- no-overflow bound for the next index:  i.val + 2 ≤ 256 < 2^numBits
    have hnum : (256 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
      have hsize : USize.size = 2 ^ UScalarTy.Usize.numBits := rfl
      have hlt2 : UInt8.size < USize.size := UInt8.size_lt_usizeSize
      have h256 : (UInt8.size : Nat) = 256 := rfl
      rw [hsize] at hlt2
      omega
    have hjbo : (i.val + 1) + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
    -- in-bounds indexing facts
    have hwk : ∀ (k : Nat) (hk : k < words.val.length), words.val[k]? = some (words.val[k]'hk) := by
      intro k hk
      exact List.getElem?_eq_getElem hk
    have hsk : ∀ (k : Nat) (hk : k < s.val.length), s.val[k]? = some (s.val[k]'hk) := by
      intro k hk
      exact List.getElem?_eq_getElem hk
    -- value of the next Usize index
    have hjval : ((Std.UScalar.ofNatCore (i.val + 1) (by omega) : Std.Usize)).val = i.val + 1 :=
      Usize.ofNatCore_val_eq _
    -- unfold one iteration
    rw [is_acronym_loop_unfold, loop_unfold]
    -- case split on word emptiness and byte match
    by_cases hemp : (words.val[i.val]).val.length = 0
    · -- empty word: body returns done false, predicate false at k = i.val
      have hbody : is_acronym_loop.body words s i = ok (done false) :=
        body_done_false_empty words s i hlt hemp
      rw [hbody]
      simp only [bind_ok]
      have hnot : ¬ AcronymPred words s i.val := by
        intro hP
        have heq := hP i.val (le_refl i.val) hlt
        rw [hwk i.val hlt, hsk i.val hi_s] at heq
        simp only [Option.map_some, Option.bind_some] at heq
        have hhead : (words.val[i.val]).val.head? = none := by
          rw [List.head?_eq_none_iff]; rw [List.length_eq_zero_iff] at hemp; exact hemp
        rw [hhead] at heq
        simp at heq
      rw [decide_eq_false_iff_not.mpr hnot]
    · -- word nonempty
      by_cases hmatch : (words.val[i.val]).val[0] = s.val[i.val]
      · -- match: body returns cont (i+1), recurse via ih
        have hbody : is_acronym_loop.body words s i
            = ok (cont (Std.UScalar.ofNatCore (i.val + 1) (by omega) : Std.Usize)) :=
          body_in_bounds_match words s i hlt hi_s (Nat.pos_of_ne_zero hemp) hmatch hbo
        rw [hbody]
        simp only [bind_ok]
        -- the loop at the next index
        have hnext : is_acronym_loop words s
            (Std.UScalar.ofNatCore (i.val + 1) (by omega) : Std.Usize)
            = ok (decide (AcronymPred words s (i.val + 1))) := by
          apply ih
          · rw [hjval]; omega
          · rw [hjval]; omega
          · rw [hjval]; exact hjbo
        -- the match on `cont j'` reduces to the recursive loop
        rw [← is_acronym_loop_unfold, hnext]
        -- now both sides are `ok (decide ...)`; show the predicates agree
        congr 1
        rw [decide_eq_decide]
        -- AcronymPred words s (i+1) ↔ AcronymPred words s i
        constructor
        · -- predicate at i+1 implies predicate at i
          intro hP k hk1 hk2
          rcases Nat.lt_or_ge i.val k with hgt | hle2
          · exact hP k (by omega) (by omega)
          · -- k = i
            have hkeq : k = i.val := by omega
            subst hkeq
            rw [hwk i.val hlt, hsk i.val hi_s]
            simp only [Option.bind_some, Option.map_some]
            -- word[k].val.head?.map val = word[k].val[0] since nonempty
            rw [head_map_eq_getElem _ (Nat.pos_of_ne_zero hemp)]
            congr 1
            have hcg := congrArg (fun x : Std.U8 => (x.val : Nat)) hmatch
            exact hcg.symm
        · -- predicate at i implies predicate at i+1
          intro hP k hk1 hk2
          exact hP k (by omega) (by omega)
      · -- mismatch: body returns done false, predicate false at k = i.val
        have hbody : is_acronym_loop.body words s i = ok (done false) :=
          body_done_false_mismatch words s i hlt hi_s (Nat.pos_of_ne_zero hemp) hmatch
        rw [hbody]
        simp only [bind_ok]
        have hnot : ¬ AcronymPred words s i.val := by
          intro hP
          have heq := hP i.val (le_refl i.val) hlt
          rw [hwk i.val hlt, hsk i.val hi_s] at heq
          simp only [Option.map_some, Option.bind_some] at heq
          rw [head_map_eq_getElem _ (Nat.pos_of_ne_zero hemp)] at heq
          exact hmatch (UScalar.val_eq_imp_iff.mpr (id (Eq.symm (Option.some_inj.mp heq))))
        rw [decide_eq_false_iff_not.mpr hnot]

end Aegis.IsAcronym

end -- Aegis.IsAcronym.IsAcronymOps

/-!
# Specifications of `Aegis.IsAcronym.is_acronym`

LeetCode problem `check-if-a-string-is-an-acronym-of-words`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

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
  obtain ⟨⟨hw1, hw100, _, _⟩, _⟩ := h
  -- no-overflow bound:  1 ≤ 256 < 2 ^ numBits
  have hnum : (256 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
    have hsize : USize.size = 2 ^ UScalarTy.Usize.numBits := rfl
    have hlt2 : UInt8.size < USize.size := UInt8.size_lt_usizeSize
    have h256 : (UInt8.size : Nat) = 256 := rfl
    rw [hsize] at hlt2
    omega
  by_cases hlen : words.val.length = s.val.length
  · -- lengths equal: the loop runs and decides the predicate
    refine ⟨decide (Aegis.IsAcronym.AcronymPred words s 0), ?_, ?_⟩
    · -- unfold `is_acronym` on the length-equal branch
      show Aegis.IsAcronym.is_acronym words s = ok _
      have hwlen : (words.len : Nat) = words.val.length := rfl
      have hslen : (s.len : Nat) = s.val.length := rfl
      have hlenU : words.len = s.len := by
        apply UScalar.val_eq_imp_iff.mpr
        rw [hwlen, hslen]; exact hlen
      unfold Aegis.IsAcronym.is_acronym
      rw [if_neg (by simp [hlenU])]
      have hbo : (0#usize).val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        simp only [UScalar.ofNatCore_val_eq]
        omega
      have hloop := Aegis.IsAcronym.loop_char words s (0#usize) words.val.length
        (by simp) (Nat.zero_le _) (hlen ▸ le_refl _) (by omega) hbo
      rw [hloop]
      rfl
    · -- if the decision is true, the predicate gives initialsMatch
      intro _
      have hP : Aegis.IsAcronym.AcronymPred words s 0 := by
        rw [decide_eq_true_iff] at *
        assumption
      intro i hi
      exact hP i (Nat.zero_le i) hi
  · -- lengths differ: `is_acronym` returns `false`
    refine ⟨false, ?_, ?_⟩
    · show Aegis.IsAcronym.is_acronym words s = ok _
      have hwlen : (words.len : Nat) = words.val.length := rfl
      have hslen : (s.len : Nat) = s.val.length := rfl
      have hlenU : words.len ≠ s.len := by
        intro hc
        apply hlen
        have := congrArg UScalar.val hc
        rw [hwlen, hslen] at this
        exact this
      unfold Aegis.IsAcronym.is_acronym
      rw [if_pos (by simp [hlenU])]
    · intro hT
      exact absurd hT (by simp)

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
  sorry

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
