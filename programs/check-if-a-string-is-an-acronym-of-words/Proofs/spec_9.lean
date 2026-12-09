import Aegis.IsAcronym.Code.Funs

/-
Proof of `spec_9` (check-if-a-string-is-an-acronym-of-words).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsAcronym.is_acronym`

LeetCode problem `check-if-a-string-is-an-acronym-of-words`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.IsAcronym

theorem UScalar_add_one_eq_ok (i : Std.Usize) (hbi : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize) = ok ({ toFin := ⟨i.val + 1, hbi⟩ }#uscalar) := by
  show Aeneas.Std.UScalar.add i (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hbound : UScalar.check_bounds UScalarTy.Usize (↑i + ↑(1#usize)) = true := by
    simp only [UScalar.check_bounds]
    rw [decide_eq_true_eq]
    exact hbi
  rw [dif_pos hbound]
  rfl

theorem index_usize_eq_ok (β : Type) (w : Slice β) (i : Std.Usize)
    (h : i < w.len) : w.index_usize i = ok (w.val[(i:Nat)]) := by
  simp only [Slice.index_usize]
  have hb : (i:Nat) < (w.val).length := by
    have h1 : ((w.len : Usize) : Nat) = w.val.length := Slice.len_val w
    have h2 : ((i : Usize) : Nat) < ((w.len : Usize) : Nat) := by exact_mod_cast h
    omega
  have key : w[i]? = some (w.val[(i:Nat)]) := by
    have := getElem?_pos (w.val) (i:Nat) hb
    simpa using this
  rw [key]
  rfl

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

/-- If `is_acronym words s` returns `true`, then the lengths agree. -/
theorem is_acronym_true_len_eq (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (hT : Aegis.IsAcronym.is_acronym words s = ok true) :
    (s.val.length : Nat) = words.val.length := by
  unfold Aegis.IsAcronym.is_acronym at hT
  by_cases hne : (Slice.len words : Usize) = (Slice.len s : Usize)
  · -- lengths equal: condition is false, else branch (loop)
    have hcond : ((Slice.len words) != (Slice.len s) : Bool) = false := by
      simp [hne]
    rw [if_neg (by simp [hcond])] at hT
    -- hT : is_acronym_loop words s 0 = ok true ; need length equality, already have hne
    have hnat : ((Slice.len words : Nat)) = ((Slice.len s : Nat)) := by
      have : ((Slice.len words : Usize) : Nat) = ((Slice.len s : Usize) : Nat) := by
        rw [hne]
      simpa using this
    rw [Slice.len_val, Slice.len_val] at hnat
    exact hnat.symm
  · -- lengths differ: condition true, returns ok false
    have hcond : ((Slice.len words) != (Slice.len s) : Bool) = true := by
      simp [hne]
    rw [if_pos (by simp [hcond])] at hT
    exact absurd hT (by simp)

theorem loop_eq_aux {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do
        let r ← body x
        match r with
          | ControlFlow.cont a => Aeneas.Std.loop body a
          | ControlFlow.done a => ok a) :=
  Aeneas.Std.loop.eq_1 body x

/-- Unfold the loop combinator inside `is_acronym_loop`. -/
theorem is_acronym_loop_eq (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Std.Usize) :
    Aegis.IsAcronym.is_acronym_loop words s i =
      Aeneas.Std.loop (fun i1 => Aegis.IsAcronym.is_acronym_loop.body words s i1) i :=
  rfl

/-- The loop body, when the index is within bounds, either terminates with `done false`
or continues with `cont (i+1)`. -/

theorem body_reduce (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Std.Usize) (hi : i < Slice.len words) (hi2 : i < Slice.len s)
    (hbi : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    Aegis.IsAcronym.is_acronym_loop.body words s i = ok (ControlFlow.done false) ∨
      ∃ j : Std.Usize, Aegis.IsAcronym.is_acronym_loop.body words s i = ok (ControlFlow.cont j) ∧
        (j:Nat) = (i:Nat) + 1 := by
  have hw : words.index_usize i = ok (words.val[(i:Nat)]) :=
    index_usize_eq_ok (alloc.vec.Vec Std.U8) words i hi
  -- vecIndex at index 0 on a nonempty word returns its first byte
  have hvec : ∀ (word : alloc.vec.Vec Std.U8) (hne : word.len ≠ (0#usize : Std.Usize)),
      ∃ x : Std.U8, (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) word (0#usize : Std.Usize))
        = ok x := by
    intro word hne
    -- 0 < word.slice.len
    have h1 : ((word.slice.len : Usize) : Nat) = word.val.length := Slice.len_val word.slice
    have hlen_ne : word.slice.len ≠ (0#usize : Std.Usize) := by
      rw [show word.slice.len = word.len from rfl]; exact hne
    have h2 : (0#usize : Std.Usize) < word.slice.len :=
      lt_of_le_of_ne (USize.zero_le) (Ne.symm hlen_ne)
    have key := index_usize_eq_ok Std.U8 word.slice (0#usize : Std.Usize) h2
    exact ⟨_, key⟩
  unfold Aegis.IsAcronym.is_acronym_loop.body
  rw [if_pos hi, hw]
  simp only [Std.pure_bind]
  -- reduce the word index bind
  by_cases h0 : ((words.val[(i:Nat)] : alloc.vec.Vec Std.U8).len) = (0#usize : Std.Usize)
  · -- word empty: body returns done false
    left
    simp only [h0, if_true]
  · -- word nonempty
    set w : alloc.vec.Vec Std.U8 := words.val[(i:Nat)] with hwdef
    obtain ⟨x, hv⟩ := hvec w h0
    have hs : s.index_usize i = ok (s.val[(i:Nat)]) := index_usize_eq_ok Std.U8 s i hi2
    by_cases hne : (x != s.val[(i:Nat)]) = true
    · -- bytes differ: body returns done false
      left
      show (if w.len = (0#usize : Std.Usize) then ok (ControlFlow.done false)
        else do
          let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w (0#usize : Std.Usize)
          let i4 ← s.index_usize i
          if (i3 != i4) = true then ok (ControlFlow.done false)
          else do let i5 ← i + (1#usize : Std.Usize); ok (ControlFlow.cont i5))
        = ok (ControlFlow.done false)
      rw [if_neg h0, hv, hs]
      simp only [Std.pure_bind, hne, if_true]
    · -- bytes match: body continues with cont; extract the successor value
      right
      refine ⟨⟨(i:Nat) + 1, hbi⟩, ?_, ?_⟩
      show (if w.len = (0#usize : Std.Usize) then ok (ControlFlow.done false)
          else do
            let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w (0#usize : Std.Usize)
            let i4 ← s.index_usize i
            if (i3 != i4) = true then ok (ControlFlow.done false)
            else do let i5 ← i + (1#usize : Std.Usize); ok (ControlFlow.cont i5))
          = ok (ControlFlow.cont (⟨(i:Nat) + 1, hbi⟩ : Std.Usize))
      rw [if_neg h0, hv, hs]
      simp only [Std.pure_bind, hne]
      rw [if_neg (by decide)]
      rw [UScalar_add_one_eq_ok i hbi]
      simp only [Std.pure_bind]
      rfl

/-- For equal lengths, the loop starting at any index `i` with `(i:Nat) ≤ len words`
terminates with some boolean result. -/
theorem loop_exists_eq (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (heq : words.val.length = s.val.length) (hbound : words.val.length ≤ 100) :
    ∀ (N : Nat) (i : Std.Usize), (i:Nat) + N = words.val.length →
      ∃ b, Aegis.IsAcronym.is_acronym_loop words s i = ok b := by
  intro N
  induction N with
  | zero =>
    intro i hlen
    have hinot : ¬ (i < Slice.len words) := by
      intro hlt
      have h1 : ((words.len : Usize) : Nat) = words.val.length := Slice.len_val words
      have h2 : ((i : Usize) : Nat) < ((words.len : Usize) : Nat) := by exact_mod_cast hlt
      rw [h1] at h2
      omega
    have hloop := Aeneas.Std.loop.eq_1
      (fun i1 => Aegis.IsAcronym.is_acronym_loop.body words s i1) i
    have hbody : Aegis.IsAcronym.is_acronym_loop.body words s i = ok (ControlFlow.done true) := by
      unfold Aegis.IsAcronym.is_acronym_loop.body
      rw [if_neg hinot]
    refine ⟨true, ?_⟩
    rw [is_acronym_loop_eq, hloop, hbody]
    simp only [Std.pure_bind]
  | succ N ih =>
    intro i hlen
    by_cases hinot : ¬ (i < Slice.len words)
    · have hloop := Aeneas.Std.loop.eq_1
        (fun i1 => Aegis.IsAcronym.is_acronym_loop.body words s i1) i
      have hbody : Aegis.IsAcronym.is_acronym_loop.body words s i = ok (ControlFlow.done true) := by
        unfold Aegis.IsAcronym.is_acronym_loop.body
        rw [if_neg hinot]
      refine ⟨true, ?_⟩
      rw [is_acronym_loop_eq, hloop, hbody]
      simp only [Std.pure_bind]
    · have hi2 : i < Slice.len s := by
        have hw : ((words.len : Usize) : Nat) = words.val.length := Slice.len_val words
        have hs : ((s.len : Usize) : Nat) = s.val.length := Slice.len_val s
        have hinot' : i < Slice.len words := not_not.mp hinot
        have h2 : ((i : Usize) : Nat) < ((words.len : Usize) : Nat) := by
          exact_mod_cast hinot'
        rw [hw, heq] at h2
        have hgoal : ((i : Usize) : Nat) < ((s.len : Usize) : Nat) := by
          rw [hs]; exact h2
        exact_mod_cast hgoal
      have hbi : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have hbits : UScalarTy.Usize.numBits = System.Platform.numBits :=
          UScalarTy.Usize_numBits_eq
        have hlow : 32 ≤ System.Platform.numBits := System.Platform.le_numBits
        have hlen_eq : (i:Nat) + (N + 1) = words.val.length := hlen
        have hle100 : words.val.length ≤ 100 := hbound
        have hbig : (100 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
          rw [hbits]
          calc (100 : Nat) < 2 ^ 7 := by norm_num
            _ ≤ 2 ^ System.Platform.numBits :=
                Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hlow)
        omega
      rcases body_reduce words s i (not_not.mp hinot) hi2 hbi with hbd | ⟨j, hj, hjval⟩
      · have hloop := Aeneas.Std.loop.eq_1
          (fun i1 => Aegis.IsAcronym.is_acronym_loop.body words s i1) i
        refine ⟨false, ?_⟩
        rw [is_acronym_loop_eq, hloop, hbd]
        simp only [Std.pure_bind]
      · have hjnat : (j:Nat) = (i:Nat) + 1 := hjval
        have hrec_eq : (j:Nat) + N = words.val.length := by
          rw [hjnat]; omega
        obtain ⟨b', hb'⟩ := ih j hrec_eq
        refine ⟨b', ?_⟩
        have hloop := Aeneas.Std.loop.eq_1
          (fun i1 => Aegis.IsAcronym.is_acronym_loop.body words s i1) i
        rw [is_acronym_loop_eq, hloop, hj]
        simp only [Std.pure_bind]
        exact hb'

/-- Coercion to `Nat` is injective on `Std.Usize`. -/
theorem Usize_val_inj {a b : Std.Usize} (h : ((a : Nat)) = ((b : Nat))) : a = b :=
  UScalar.val_eq_imp_iff.mpr h

/-- The function returns a result r, and if r = true, then the call is_acronym(words, s ++ [c]) returns false, where s ++ [c] is the byte string obtained by appending c to s.
  Preconditions: Same as spec_1, and additionally c is a byte with 97 <= c <= 122 and len(s) + 1 ≤ 100. -/
theorem spec_9 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s)
    (c : Std.U8) (hc1 : 97 ≤ c.val) (hc2 : c.val ≤ 122)
    (hsl : s.val.length + 1 ≤ 100)
    (hsu : (s.val ++ [c]).length ≤ Usize.max) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true → Aegis.IsAcronym.is_acronym words (snoc s c hsu) = ok false) := by
  -- length of snoc s c
  have hsnoc : ((snoc s c hsu).val.length : Nat) = s.val.length + 1 := by
    have he : (snoc s c hsu).val = s.val ++ [c] := by
      show (Slice.from (s.val ++ [c]) hsu).val = s.val ++ [c]
      simp only [Slice.from_val]
    rw [he]
    simp
  -- helper: val.length inequality implies Usize len inequality
  have hlenne : ∀ (a b : Slice Std.U8), a.val.length ≠ b.val.length →
      (Slice.len a : Usize) ≠ (Slice.len b : Usize) := by
    intro a b hfab heq
    have : ((Slice.len a : Usize) : Nat) = ((Slice.len b : Usize) : Nat) := by rw [heq]
    rw [Slice.len_val, Slice.len_val] at this
    exact hfab this
  by_cases hlen : words.val.length = s.val.length
  · -- lengths equal: the loop runs; obtain its result
    have hloop0 : ∃ b, Aegis.IsAcronym.is_acronym_loop words s (0#usize : Std.Usize)
        = ok b := by
      apply loop_exists_eq words s hlen h.1.2.1 words.val.length (0#usize : Std.Usize)
      simp
    obtain ⟨r, hr⟩ := hloop0
    -- is_acronym words s = ok r since the length condition is false
    have hword : Aegis.IsAcronym.is_acronym words s = ok r := by
      unfold Aegis.IsAcronym.is_acronym
      have hlenU : (Slice.len words : Usize) = (Slice.len s : Usize) := by
        have hn : ((Slice.len words : Usize) : Nat) = ((Slice.len s : Usize) : Nat) := by
          rw [Slice.len_val, Slice.len_val]; exact hlen
        apply Usize_val_inj
        exact hn
      have hcond : ((Slice.len words) != (Slice.len s) : Bool) = false := by
        simp [hlenU]
      rw [if_neg (by simp [hcond])]
      exact hr
    refine ⟨r, hword, ?_⟩
    intro hrtrue
    -- r = true forces length equality, so snoc has different length
    have hT : Aegis.IsAcronym.is_acronym words s = ok true :=
      hword.trans (congrArg ok hrtrue)
    have hleq : (s.val.length : Nat) = words.val.length :=
      is_acronym_true_len_eq words s hT
    have hne : (Slice.len words : Usize) ≠ (Slice.len (snoc s c hsu) : Usize) := by
      intro hcontra
      have hn : ((Slice.len words : Usize) : Nat) = ((Slice.len (snoc s c hsu) : Usize) : Nat) := by
        rw [hcontra]
      rw [Slice.len_val, Slice.len_val] at hn
      -- hn : words.val.length = (snoc s c hsu).val.length
      have hn2 : words.val.length = s.val.length + 1 := hn.trans hsnoc
      omega
    unfold Aegis.IsAcronym.is_acronym
    have hcond : ((Slice.len words) != (Slice.len (snoc s c hsu)) : Bool) = true := by
      simp [hne]
    rw [if_pos (by simp [hcond])]
  · -- lengths differ: result is false, implication vacuous
    refine ⟨false, ?_, ?_⟩
    · unfold Aegis.IsAcronym.is_acronym
      have hcond : ((Slice.len words) != (Slice.len s) : Bool) = true := by
        have hneU : (Slice.len words : Usize) ≠ (Slice.len s : Usize) := by
          intro hcontra
          have hn : ((Slice.len words : Usize) : Nat) = ((Slice.len s : Usize) : Nat) := by
            rw [hcontra]
          rw [Slice.len_val, Slice.len_val] at hn
          exact hlen hn
        simp [hneU]
      rw [if_pos (by simp [hcond])]
    · intro hrtrue
      exact absurd hrtrue (by simp)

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

example (a b : Std.Usize) (h : ((a : Nat)) = ((b : Nat))) : a = b := by
  exact?

end AegisSpec.IsAcronym
