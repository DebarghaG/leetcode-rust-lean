import Aegis.IsAcronym.Code.Funs

/-
Proof of `spec_6` (check-if-a-string-is-an-acronym-of-words).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsAcronym.is_acronym`

LeetCode problem `check-if-a-string-is-an-acronym-of-words`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

theorem slice_getElem?_usize {α : Type} (v : Slice α) (i : Std.Usize)
    (h : i.val < v.val.length) : v[i]? = some (v.val[i.val]) := by
  show v.val[i.val]? = some (v.val[i.val])
  exact List.getElem?_eq_getElem h

-- loop unfolding equation
theorem is_acronym_loop_eq (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (i : Std.Usize) :
    Aegis.IsAcronym.is_acronym_loop words s i =
      (Aegis.IsAcronym.is_acronym_loop.body words s i >>= fun r =>
        match r with
        | ControlFlow.cont x => Aegis.IsAcronym.is_acronym_loop words s x
        | ControlFlow.done x => ok x) := by
  conv_lhs => rw [Aegis.IsAcronym.is_acronym_loop.eq_def]
  unfold Aeneas.Std.loop
  simp only [Aegis.IsAcronym.is_acronym_loop]
  congr 1
  funext r
  cases r <;> rfl



theorem slice_index_usize_ok {α : Type} (v : Slice α) (i : Std.Usize)
    (h : i.val < v.val.length) : Slice.index_usize v i = ok (v.val[i.val]) := by
  unfold Slice.index_usize
  rw [slice_getElem?_usize v i h]

theorem vecIndex_zero_ok (w : alloc.vec.Vec Std.U8) (h : 0 < w.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w 0#usize
      = ok (w.val[0]) := by
  show w.slice.index_usize (0#usize) = ok (w.val[0])
  have hlen : ((0#usize : Std.Usize) : Nat) < w.slice.val.length := h
  rw [slice_index_usize_ok w.slice (0#usize) hlen]
  rfl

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

/-- The word-size of the target platform is at least 32, so small naturals fit in `Usize`. -/
theorem small_lt_two_pow (n : ℕ) (hn : n ≤ 100) :
    n < 2 ^ UScalarTy.Usize.numBits := by
  have hb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hb]
  rcases System.Platform.numBits_eq with h32 | h64
  · rw [h32]; omega
  · rw [h64]; omega

/-- Monadic addition of two `Usize` values succeeds (no overflow) and gives the
    pointwise sum, provided the sum stays in bounds. -/
theorem UScalar_add_ok {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val < 2 ^ ty.numBits) :
    (x + y : Result (UScalar ty)) = ok (⟨x.val + y.val, h⟩ : UScalar ty) := by
  show Aeneas.Std.UScalar.add x y = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.check_bounds
  have hd : decide (x.val + y.val < 2 ^ ty.numBits) = true := by simp [h]
  simp only [hd, dif_pos]
  rfl

/-- Convergence of the loop: for every starting index it terminates with `ok b`. -/
theorem is_acronym_loop_converges (words : Slice (alloc.vec.Vec Std.U8))
    (s : Slice Std.U8) (i : Std.Usize)
    (h : Pre words s)
    (hle : words.val.length ≤ s.val.length)
    (hi : i.val < words.val.length) (hi2 : i.val < s.val.length) :
    ∃ b, Aegis.IsAcronym.is_acronym_loop words s i = ok b := by
  -- strong induction on the measure words.len - i
  generalize hm : (words.len).val - i.val = n
  induction n using Nat.strong_induction_on generalizing i with
  | _ n IH =>
    rw [is_acronym_loop_eq]
    -- in-bounds hypotheses
    have hi_lt : i < Slice.len words := by
      have hwl : (words.len : Nat) = words.val.length := Slice.len_val words
      show i.val < (words.len : Nat)
      omega
    have hi2_lt : i < Slice.len s := by
      have hsl : (s.len : Nat) = s.val.length := Slice.len_val s
      show i.val < (s.len : Nat)
      omega

    -- condition for the inner byte-match if
    unfold Aegis.IsAcronym.is_acronym_loop.body
    simp only [hi_lt, if_true]
    -- reduce the first bind: fetch the word at index i
    simp only [slice_index_usize_ok words i hi, Std.pure_bind]
    split_ifs with hlen0 hmatch
    · -- word has length 0
      refine ⟨false, ?_⟩
      simp
    · -- word nonempty; fetch its first byte and compare with s[i]
      have hpos : 0 < (words.val[i.val]).val.length := by
        rcases Nat.eq_zero_or_pos (words.val[i.val]).val.length with h0 | hpos
        · exfalso; apply hlen0
          exact UScalar.val_eq_imp_iff.mpr h0
        · exact hpos
      rw [vecIndex_zero_ok (words.val[i.val]) hpos]
      rw [slice_index_usize_ok s i hi2]
      simp only [Std.pure_bind]
      split_ifs with hmatch2
      · refine ⟨false, ?_⟩
        simp
      · -- bytes match: continue at i+1
        have hbound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits :=
          small_lt_two_pow (i.val + 1) (by have := h.1.2.1; omega)
        have hsucc : (i + 1#usize : Result (UScalar UScalarTy.Usize))
            = ok (⟨i.val + 1, hbound⟩ : Std.Usize) := by
          have h1 : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
          have := UScalar_add_ok i (1#usize) (by rw [h1]; exact hbound)
          simpa using this
        -- rewrite the successor and reduce the inner bind
        rw [hsucc]
        simp only [Std.pure_bind]
        -- now the goal is the recursive call at index ⟨i.val + 1, hbound⟩
        set j : Std.Usize := ⟨i.val + 1, hbound⟩ with hj
        have hv : j.val = i.val + 1 := rfl
        have hlen100 : words.val.length ≤ 100 := h.1.2.1
        -- The successor may be out of range for `words` (last valid index case).
        by_cases hjlt : j.val < words.val.length
        · -- recurse: j is in range for words
          have hi2_lt' : j.val < s.val.length := by omega
          have hm' : (words.len).val - j.val < n := by
            have hwl : (words.len : Nat) = words.val.length := Slice.len_val words
            omega
          obtain ⟨b, hb⟩ := IH _ hm' j hjlt hi2_lt' rfl
          refine ⟨b, ?_⟩
          rw [show (ok (ControlFlow.cont j) : Result (ControlFlow Std.Usize Bool))
                = pure (ControlFlow.cont j) from rfl, LawfulMonad.pure_bind]
          exact hb
        · -- j ≥ words.len: body at j returns done true → ok true
          refine ⟨true, ?_⟩
          rw [show (ok (ControlFlow.cont j) : Result (ControlFlow Std.Usize Bool))
                = pure (ControlFlow.cont j) from rfl, LawfulMonad.pure_bind]
          show Aegis.IsAcronym.is_acronym_loop words s j = ok true
          rw [is_acronym_loop_eq]
          unfold Aegis.IsAcronym.is_acronym_loop.body
          have hj_lt : ¬ (j < Slice.len words) := by
            have hwl : (words.len : Nat) = words.val.length := Slice.len_val words
            show ¬ j.val < (words.len : Nat)
            omega
          simp only [hj_lt, if_false]
          rw [show (ok (ControlFlow.done true) : Result (ControlFlow Std.Usize Bool))
                = pure (ControlFlow.done true) from rfl, LawfulMonad.pure_bind]

/-- The function always returns a result (under the precondition). -/
theorem is_acronym_exists (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r := by
  by_cases hlen : s.val.length = words.val.length
  · -- equal lengths: run the loop from i = 0
    have hz : (0#usize : Std.Usize).val = 0 := rfl
    have hw : (0#usize : Std.Usize).val < words.val.length := by
      have := h.1.1; omega
    have hs : (0#usize : Std.Usize).val < s.val.length := by
      have := h.2.1; omega
    have hle : words.val.length ≤ s.val.length := le_of_eq hlen.symm
    obtain ⟨b, hb⟩ := is_acronym_loop_converges words s 0#usize h hle hw hs
    refine ⟨b, ?_⟩
    unfold Aegis.IsAcronym.is_acronym
    have hcl : words.len = s.len := by
      have hwl : (words.len : Nat) = words.val.length := Slice.len_val words
      have hsl : (s.len : Nat) = s.val.length := Slice.len_val s
      have hv : (words.len : Nat) = (s.len : Nat) := by omega
      exact UScalar.val_eq_imp_iff.mpr hv
    have hb3 : (words.len != s.len : Bool) = false := by
      rw [hcl]; simp
    simp only [hb3, Bool.false_eq_true, if_false]
    exact hb
  · -- unequal lengths: immediate ok false
    refine ⟨false, ?_⟩
    unfold Aegis.IsAcronym.is_acronym
    have hcl : words.len ≠ s.len := by
      intro hc
      apply hlen
      have hwl : (words.len : Nat) = words.val.length := Slice.len_val words
      have hsl : (s.len : Nat) = s.val.length := Slice.len_val s
      have : ((words.len : Nat)) = (s.len : Nat) := by rw [hc]
      omega
    have hb3 : (words.len != s.len : Bool) = true := by
      simp [hcl]
    simp only [hb3, if_true]

theorem spec_6 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (s.val.length ≠ words.val.length → r = false) := by
  by_cases hlen : s.val.length = words.val.length
  · -- lengths equal: result is ok of something, implication antecedent false
    obtain ⟨r, hr⟩ := is_acronym_exists words s h
    exact ⟨r, hr, fun hc => absurd hlen hc⟩
  · -- lengths differ: result is ok false
    refine ⟨false, ?_, fun _ => rfl⟩
    have hne : (words.len != s.len) = true := by
      have hw : (words.len : Nat) = words.val.length := Slice.len_val words
      have hs : (s.len : Nat) = s.val.length := Slice.len_val s
      have hne2 : words.len ≠ s.len := by
        intro hc
        have : ((words.len : Nat)) = (s.len : Nat) := by rw [hc]
        omega
      simp [hne2]
    unfold Aegis.IsAcronym.is_acronym
    rw [if_pos hne]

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
