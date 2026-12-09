import Aegis.IsAcronym.Code.Funs

/-
Proof of `spec_2` (check-if-a-string-is-an-acronym-of-words).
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
open Aeneas.Std in
theorem index_usize_of_lt {α : Type*} (v : Slice α) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok (getElem v i h) := by
  unfold Slice.index_usize
  rw [show v[i]? = some (getElem v i h) from by simp]

open Aeneas.Std in
theorem slice_len_val {α : Type*} (v : Slice α) : (Slice.len v).val = v.val.length := rfl

set_option maxRecDepth 10000 in
open Aeneas.Std in
theorem usize_max_lt_two_pow :
    Std.Usize.max < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
  have hdef : Std.Usize.max = 2 ^ Aeneas.Std.UScalarTy.Usize.numBits - 1 := by
    rw [Std.Usize.max_def, Std.Usize.numBits_def]
  rw [hdef]
  have hpos : 0 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := pow_pos (by norm_num) _
  omega

-- Helper: when `i.val < Usize.max`, incrementing `i` by `1#usize` does not wrap.
open Aeneas.Std in
theorem usize_add_one_ok (i : Std.Usize) (hi : i.val < Std.Usize.max) :
    ∃ v : Std.Usize, i + 1#usize = ok v ∧ v.val = i.val + 1 := by
  have hlt : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have := usize_max_lt_two_pow
    omega
  refine ⟨⟨i.val + 1, hlt⟩, ?_, rfl⟩
  show i.add (1#usize) = ok ⟨i.val + 1, hlt⟩
  unfold Aeneas.Std.UScalar.add
  show UScalar.tryMk Aeneas.Std.UScalarTy.Usize (↑i + ↑(1#usize)) = _
  have hone : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
  have hbounds : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize
      (↑i + ↑(1#usize)) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    simp only [hone]
    rw [decide_eq_true_eq]
    omega
  rw [show UScalar.tryMk Aeneas.Std.UScalarTy.Usize (↑i + ↑(1#usize))
      = ofOption (UScalar.tryMkOpt Aeneas.Std.UScalarTy.Usize (↑i + ↑(1#usize)))
          Error.integerOverflow from rfl]
  rw [UScalar.tryMkOpt]
  rw [dif_pos hbounds]
  rfl

-- Termination/shape lemma: starting the acronym loop at any index `i` returns some result.
open Aeneas.Std Aegis.IsAcronym in
theorem is_acronym_loop_returns (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (hlen : words.val.length = s.val.length) :
    ∀ (n : Nat) (i : Std.Usize), words.leng - i.val ≤ n →
      ∃ r, is_acronym_loop words s i = ok r := by
  intro n
  induction n with
  | zero =>
    intro i hn
    -- words.leng ≤ i.val, so the loop body takes the `else` branch
    refine ⟨true, ?_⟩
    have hlen_eq : words.val.length = words.leng := Aeneas.Data.ListN.ListN_length words.list
    have hsl : (Slice.len words).val = words.leng := by
      show words.val.length = words.leng
      exact hlen_eq
    have hnot : ¬ (i < Slice.len words) := by
      rw [UScalar.lt_equiv]
      omega
    have hbody : is_acronym_loop.body words s i = ok (ControlFlow.done true) := by
      unfold is_acronym_loop.body
      simp only [if_neg hnot]
    rw [is_acronym_loop.eq_def, Aeneas.Std.loop.eq_1, hbody]
    simp
  | succ n ih =>
    intro i hn
    by_cases hlt : i < Slice.len words
    · -- in-bounds case
      have hiw : i.val < words.val.length := by
        have hsl : (Slice.len words).val = words.val.length := slice_len_val words
        rw [UScalar.lt_equiv] at hlt
        omega
      have his : i.val < s.val.length := by
        rw [← hlen]; exact hiw
      have hiw_lt_max : i.val < Std.Usize.max := by
        have hbound : words.leng ≤ Std.Usize.max := words.bound
        have hlen_eq : words.val.length = words.leng :=
          Aeneas.Data.ListN.ListN_length words.list
        omega
      -- read facts
      have hwords : Slice.index_usize words i = ok (getElem words i hiw) :=
        index_usize_of_lt words i hiw
      have hs : Slice.index_usize s i = ok (getElem s i his) :=
        index_usize_of_lt s i his
      -- evaluate the body
      show ∃ r, (loop (fun i1 => is_acronym_loop.body words s i1) i) = ok r
      rw [Aeneas.Std.loop.eq_1]
      unfold is_acronym_loop.body
      simp only [bind_ok, hwords, hs, if_pos hlt]
      by_cases h0 : (getElem words i hiw).val.length = 0
      · -- word length 0
        refine ⟨false, ?_⟩
        have h0' : (getElem words i hiw).len = (0#usize) := by
          show alloc.vec.Vec.len (getElem words i hiw) = (0#usize)
          unfold alloc.vec.Vec.len
          simp only [h0]
          rfl
        rw [if_pos h0']
        simp
      · -- word nonempty; first byte read
        have hwlen0 : (0 : Nat) < (getElem words i hiw).val.length := Nat.pos_of_ne_zero h0
        have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) (getElem words i hiw) 0#usize
            = ok (getElem (getElem words i hiw) 0 hwlen0) := by
          show (getElem words i hiw).index_usize (0#usize) = _
          exact index_usize_of_lt _ (0#usize) hwlen0
        -- the outer `if word.len = 0` is false
        have h0' : ¬ ((getElem words i hiw).len = (0#usize)) := by
          intro heq
          apply h0
          have hval := congrArg UScalar.val heq
          simpa using hval
        rw [if_neg h0', hidx]
        -- Now the inner do-block: read first byte `words[i][0]`, compare with `s[i]`.
        by_cases hmatch : (getElem (getElem words i hiw) 0 hwlen0) = getElem s i his
        · -- bytes match: recurse via `ih` at `i + 1`.
          obtain ⟨v, hv_eq, hv_val⟩ := usize_add_one_ok i hiw_lt_max
          have hmeas : words.leng - v.val ≤ n := by
            have hlen_eq : words.val.length = words.leng :=
              Aeneas.Data.ListN.ListN_length words.list
            have hbound : words.leng ≤ Std.Usize.max := words.bound
            omega
          obtain ⟨r, hr⟩ := ih v hmeas
          refine ⟨r, ?_⟩
          have hcond : ¬ (((getElem (getElem words i hiw) 0 hwlen0) != getElem s i his) = true) :=
            fun hc => absurd hmatch (by simpa using hc)
          simp only [bind_ok, if_neg hcond, hv_eq]
          show (loop (fun i1 => is_acronym_loop.body words s i1) v) = ok r
          rw [← is_acronym_loop.eq_def, hr]
        · -- bytes mismatch: return `false` immediately.
          refine ⟨false, ?_⟩
          have hcond : ((getElem (getElem words i hiw) 0 hwlen0) != getElem s i his) = true :=
            Bool.eq_true_of_ne_false (by simpa using hmatch)
          simp only [bind_ok, if_pos hcond]
    · -- out of bounds: same as base
      refine ⟨true, ?_⟩
      have hbody : is_acronym_loop.body words s i = ok (ControlFlow.done true) := by
        unfold is_acronym_loop.body
        simp only [if_neg hlt]
      rw [is_acronym_loop.eq_def, Aeneas.Std.loop.eq_1, hbody]
      simp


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
  unfold Aegis.IsAcronym.is_acronym
  by_cases hlen : words.val.length = s.val.length
  · -- lengths equal: the `if` is false, run the loop
    have hval : (Slice.len words).val = (Slice.len s).val := by
      rw [slice_len_val, slice_len_val, hlen]
    have heq : (Slice.len words) = (Slice.len s) := by
      rcases lt_trichotomy (Slice.len words) (Slice.len s) with hlt | heq | hgt
      · rw [UScalar.lt_equiv] at hlt; omega
      · exact heq
      · rw [UScalar.lt_equiv] at hgt; omega
    have hif : ¬ ((Slice.len words) != (Slice.len s)) := by
      simp [heq]
    rw [if_neg hif]
    exact is_acronym_loop_returns words s hlen words.leng 0#usize (by simp)
  · -- lengths differ: the `if` is true, returns `false`
    have hne : (Slice.len words) ≠ (Slice.len s) := by
      intro hc
      apply hlen
      have := congrArg UScalar.val hc
      rw [slice_len_val, slice_len_val] at this
      exact this
    have hif : ((Slice.len words) != (Slice.len s)) = true :=
      Bool.eq_true_of_ne_false (by simpa using hne)
    exact ⟨false, by rw [if_pos hif]⟩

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
