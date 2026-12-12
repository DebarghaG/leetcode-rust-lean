import Aegis.IsAcronym.Code.Funs

/-
Proof of `spec_3` (check-if-a-string-is-an-acronym-of-words).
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

/-- In-bounds `index_usize` returns `ok`. -/
theorem index_usize_eq_ok {α : Type*} (v : Slice α) (i : Std.Usize) (hi : (i : Nat) < v.len) :
    Aeneas.Std.Slice.index_usize v i = ok (v[i]) := by
  unfold Aeneas.Std.Slice.index_usize
  have hb : (i : Nat) < (Slice.val v).length := by
    simpa using hi
  have hget : v[i]? = some (v[i]) := by
    exact List.getElem?_eq_getElem (l := Slice.val v) (i := (i : Nat)) hb
  rw [hget]
  rfl

/-- In-bounds `Vec.index` returns `ok`. -/
theorem vec_index_eq_ok (word : alloc.vec.Vec Std.U8) (j : Std.Usize) (hj : (j : Nat) < word.len) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) word j = ok (word[j]) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
  show word.slice.index_usize j = ok word[j]
  have hb : (j : Nat) < word.slice.len := hj
  exact index_usize_eq_ok word.slice j hb

/-- The monadic `+ 1` on an index, when the successor stays in range, reduces to `ok`
  of the successor index. -/
theorem add_one_eq_ok (i : Std.Usize) (hb : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ v : UScalar UScalarTy.Usize,
      (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok v ∧
        ((v : UScalar UScalarTy.Usize) : Nat) = (i : Nat) + 1 := by
  refine ⟨⟨(i : Nat) + 1, hb⟩, ?_, rfl⟩
  show Aeneas.Std.UScalar.add i (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.check_bounds
  have hcond : decide ((i : Nat) + ((1#usize : Std.Usize) : Nat) < 2 ^ UScalarTy.Usize.numBits) = true := by
    have : ((1#usize : Std.Usize) : Nat) = 1 := rfl
    rw [this]
    rw [decide_eq_true_eq]
    exact hb
  rw [dif_pos hcond]
  rfl

/-- The loop always terminates with a result `ok r`, as long as the start index does not
  exceed `words.len`. We induct on the gap `words.len - i`. -/
theorem loop_ok : ∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (n : ℕ)
    (hlen : words.len = s.len) (hwl : words.val.length ≤ 100),
    ∀ (i : Std.Usize), (i : Nat) + n = words.len → ∃ r, Aegis.IsAcronym.is_acronym_loop words s i = ok r := by
  intro words s n hlen hwl
  induction n with
  | zero =>
    intro i hi
    -- i = words.len, loop body returns done true immediately
    have hge : ¬ (i < (Slice.len words)) := by
      have hv : ((Slice.len words : Usize) : Nat) = words.val.length := Slice.len_val words
      have heq : (i : Nat) = words.val.length := by
        rw [Nat.add_zero] at hi
        rw [hi]; exact hv
      intro hlt
      have : (i : Nat) < ((Slice.len words : Usize) : Nat) := by exact hlt
      omega
    unfold Aegis.IsAcronym.is_acronym_loop Aeneas.Std.loop Aegis.IsAcronym.is_acronym_loop.body
    rw [if_neg hge]
    exact ⟨true, by simp⟩
  | succ m IH =>
    intro i hi
    have hilt : (i : Nat) < words.len := by omega
    have hilt' : i < Slice.len words := by
      have hv : ((Slice.len words : Usize) : Nat) = words.val.length := Slice.len_val words
      have hval : (i : Nat) < ((Slice.len words : Usize) : Nat) := by
        rw [hv]; exact hilt
      exact hval
    -- index_usize words i is in bounds
    have hw := index_usize_eq_ok words i hilt
    -- unfold one loop step
    unfold Aegis.IsAcronym.is_acronym_loop Aeneas.Std.loop Aegis.IsAcronym.is_acronym_loop.body
    rw [if_pos hilt']
    -- now the body binds words.index_usize i
    rw [hw]
    -- abbreviate the word at index i
    set word := words[i] with hword
    by_cases hzero : word.len = (0#usize)
    · -- word is empty: body returns done false
      refine ⟨false, ?_⟩
      simp only [bind_ok, if_pos hzero]
    · -- word nonempty
      -- 0 < word.len (as Nat coercion)
      have hposNat : ((0#usize : Std.Usize) : Nat) < (word.len : Nat) := by
        have hne0 : (word.len : Nat) ≠ 0 := by
          intro hc0
          apply hzero
          exact UScalar.val_eq_imp_iff.mpr hc0
        simpa using Nat.pos_of_ne_zero hne0
      -- vec_index for word at index 0
      have hi3 := vec_index_eq_ok word 0#usize hposNat
      -- index_usize for s i
      have hsilt : i < Slice.len s := by
        have hvw : ((Slice.len words : Usize) : Nat) = words.val.length := Slice.len_val words
        have hvs : ((Slice.len s : Usize) : Nat) = s.val.length := Slice.len_val s
        have hlenN : words.val.length = s.val.length := by
          rw [← hvw, ← hvs]; exact congrArg (fun u => ((u : Usize) : Nat)) hlen
        have hval : (i : Nat) < ((Slice.len s : Usize) : Nat) := by
          have h1 : (i : Nat) < ((Slice.len words : Usize) : Nat) := by rw [hvw]; exact hilt
          omega
        exact hval
      have hi4 := index_usize_eq_ok s i hsilt
      -- reduce the if on word.len = 0
      simp only [bind_ok, if_neg hzero]
      rw [hi3, hi4]
      -- now bind ok i3, ok i4, then if i3 != i4
      simp only [bind_ok]
      split_ifs with hcond
      · -- condition true: word[0] != s[i], result done false
        refine ⟨false, ?_⟩
        simp
      · -- condition false: word[0] = s[i], recurse
        -- the successor index is in range
        have hbound : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have hiN : (i : Nat) < words.val.length := by
            have hvw : ((Slice.len words : Usize) : Nat) = words.val.length := Slice.len_val words
            have : (i : Nat) < ((Slice.len words : Usize) : Nat) := by exact hilt
            omega
          -- numBits is 32 or 64, both give 2^numBits ≥ 2^32 > 101
          have hge32 : 32 ≤ UScalarTy.Usize.numBits := by
            show 32 ≤ System.Platform.numBits
            rcases System.Platform.numBits_eq with h32 | h64 <;> omega
          have hiN' : (i : Nat) + 1 ≤ 101 := by omega
          calc (i : Nat) + 1 ≤ 101 := hiN'
            _ < 2 ^ 32 := by norm_num
            _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hge32
        obtain ⟨v, hv, hvval⟩ := add_one_eq_ok i hbound
        -- reduce the monadic add to ok v, then continue the loop
        rw [hv]
        simp only [bind_ok]
        obtain ⟨r, hr⟩ := IH v (by rw [hvval]; omega)
        exact ⟨r, hr⟩

/-- The function returns a result r, and if r = true then len(s) = len(words).
  Preconditions: Same as spec_1. -/
theorem spec_3 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true → s.val.length = words.val.length) := by
  unfold Aegis.IsAcronym.is_acronym
  by_cases hlen : words.len = s.len
  · -- lengths equal: condition false, run the loop; result is ok r, conclusion holds by hlen
    have hcond : ¬ ((words.len != s.len) = true) := by
      simp [hlen]
    rw [if_neg hcond]
    obtain ⟨r, hr⟩ := loop_ok words s words.val.length hlen h.1.2.1 (0#usize) (by
      have hvw : ((Slice.len words : Usize) : Nat) = words.val.length := Slice.len_val words
      have hz : ((0#usize : Std.Usize) : Nat) = 0 := rfl
      omega)
    refine ⟨r, hr, fun _ => ?_⟩
    -- lengths are equal by hypothesis
    have heq : words.val.length = s.val.length := by
      have hvw : ((Slice.len words : Usize) : Nat) = words.val.length := Slice.len_val words
      have hvs : ((Slice.len s : Usize) : Nat) = s.val.length := Slice.len_val s
      have hcongr : ((words.len : Usize) : Nat) = ((s.len : Usize) : Nat) :=
        congrArg (fun u => ((u : Usize) : Nat)) hlen
      omega
    exact heq.symm
  · -- lengths differ: condition true, function returns ok false
    have hcond : (words.len != s.len) = true := by
      simp [hlen]
    rw [if_pos hcond]
    exact ⟨false, rfl, fun h => absurd h (by simp)⟩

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
