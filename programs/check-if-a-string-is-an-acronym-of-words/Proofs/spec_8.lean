import Aegis.IsAcronym.Code.Funs

/-
Proof of `spec_8` (check-if-a-string-is-an-acronym-of-words).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsAcronym.Code.Helpers

/-!
Helper lemmas characterizing `Aegis.IsAcronym.is_acronym_loop`.
-/

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.IsAcronym

namespace Aegis.IsAcronym.Helpers

/-- The predicate that all words from index `i` onwards are nonempty and their
first byte matches the corresponding character of `s`. -/
def GoodConfig (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (i : Std.Usize) : Prop :=
  ∀ j : Nat, (i : Nat) ≤ j → ∀ hjlen : j < words.val.length,
    (words.val[j]'hjlen).val.length ≠ 0 ∧
      (words.val[j]'hjlen).val.head! = s.val[j]!

/-- `Slice.index_usize` on an in-range index. -/
theorem index_usize_eq {α : Type} (words : Slice α) (i : Std.Usize)
    (hi : (i : Nat) < words.val.length) :
    Slice.index_usize words i = ok (words.val[i]) := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq]
  rw [getElem?_pos words.val (i : Nat) hi]
  rfl

/-- `Vec.index word 0` on a nonempty word. -/
theorem vec_index_zero (word : alloc.vec.Vec Std.U8) (h : 0 < word.val.length) :
    (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) word 0#usize)
      = ok (word.val[0]) := by
  unfold alloc.vec.Vec.index
  simp only [core.slice.index.Usize.index]
  show word.slice.index_usize 0#usize = ok (word.val[0])
  have key : ∀ (t : Slice Std.U8) (ht : (0 : Nat) < t.val.length),
      t.index_usize 0#usize = ok (t.val[0]'ht) := by
    intro t ht
    unfold Slice.index_usize
    rw [Slice.getElem?_Usize_eq]
    rw [getElem?_pos t.val ((0#usize : Std.Usize) : Nat) ht]
    rfl
  have := key word.slice h
  exact this

/-- The successor value of `i + 1#usize` as a `Result Usize`, when the sum is in range. -/
theorem succ_val (i : Std.Usize) (h : ((i : ℕ) + 1) < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize) = ok ⟨(i : ℕ) + 1, h⟩ := by
  show UScalar.tryMk UScalarTy.Usize ((i:ℕ) + 1) = ok ⟨(i:ℕ)+1, h⟩
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hb : UScalar.check_bounds UScalarTy.Usize ((i:ℕ)+1) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    simp only [decide_eq_true_eq]
    exact h
  simp only [hb, dif_pos]
  rfl

/-- A small value bound suffices to land below `2 ^ numBits`. -/
theorem succ_bound (i : Std.Usize) (hi : (i : ℕ) + 1 ≤ 100) :
    ((i : ℕ) + 1) < 2 ^ UScalarTy.Usize.numBits := by
  calc (i:ℕ) + 1 ≤ 100 := hi
    _ < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ UScalarTy.Usize.numBits :=
        Nat.pow_le_pow_right (by norm_num) System.Platform.le_numBits

/-- Characterization of the loop by strong induction on the gap to the word count. -/
theorem loop_iff (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (hs : (words.val.length : Nat) = s.val.length) (hlen : (words.val.length : Nat) ≤ 100)
    (i : Std.Usize)
    (hi : (i : Nat) ≤ words.val.length) :
    Aegis.IsAcronym.is_acronym_loop words s i = ok true ↔ GoodConfig words s i := by
  -- strong induction on the gap
  generalize hn : words.val.length - (i : Nat) = n
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rcases lt_or_eq_of_le hi with hlt | heq
    · -- i < len words
      have hltN : (i : Nat) < words.val.length := by
        have hv : (words.len : Nat) = words.val.length := Slice.len_val words
        have : (i : Nat) < (words.len : Nat) := by exact_mod_cast hlt
        rw [hv] at this; exact this
      -- abbreviations
      set j := (i : Nat) with hj
      -- unfold one loop step
      show (Aeneas.Std.loop (fun i1 => Aegis.IsAcronym.is_acronym_loop.body words s i1) i
          = ok true) ↔ GoodConfig words s i
      rw [loop.eq_def]
      have hltU : i < words.len := by
        have hv : (words.len : Nat) = words.val.length := Slice.len_val words
        have : (i : Nat) < (words.len : Nat) := by rw [hv]; exact hlt
        exact_mod_cast this
      unfold Aegis.IsAcronym.is_acronym_loop.body
      simp only [hltU, if_true]
      rw [index_usize_eq words i hltN]
      simp only [bind_ok]
      split_ifs with hempty hmatch
      · -- word empty: LHS = (ok false = ok true) which is False; GoodConfig also False
        simp only [bind_ok]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro hg
          have hne := (hg i (le_refl _) hltN).1
          have hlen : (words.val[i]).val.length = 0 := by
            have h := congrArg (fun u : Std.Usize => (u : Nat)) hempty
            simp only [alloc.vec.Vec.len_val] at h
            exact h
          exact absurd hlen hne
      · -- word nonempty
        have hwpos : 0 < (words.val[i]).val.length := by
          by_contra hc
          push_neg at hc
          apply hempty
          have hzero : (words.val[i]).val.length = 0 := Nat.le_zero.mp hc
          exact UScalar.val_eq_imp_iff.mpr hzero
        have his : (i : Nat) < s.val.length := by rw [← hs]; exact hltN
        rw [vec_index_zero (words.val[i]) hwpos]
        rw [index_usize_eq s i his]
        simp only [bind_ok]
        -- head! of the nonempty word equals its first byte
        have hhead : (words.val[i]).val.head! = (words.val[i]).val[0] := by
          rw [List.head!_eq_getElem!]
          exact getElem!_pos (words.val[i]).val 0 hwpos
        split_ifs with hmatch hmatch2
        · -- bytes mismatch: LHS = ok false = ok true (False), GoodConfig False at j=i
          constructor
          · intro h
            exact absurd h (by simp)
          · intro hg
            have hconfig := hg (i : Nat) (le_refl _) hltN
            have hval : (words.val[i]).val.head! = s.val[(i : Nat)]! := hconfig.2
            rw [hhead] at hval
            have hge : (i : Nat) < s.val.length := by rw [← hs]; exact hltN
            have hget : s.val[(i : Nat)]! = s.val[(i : Nat)] :=
              getElem!_pos s.val (i : Nat) hge
            rw [hget] at hval
            apply absurd hval
            have hidx : s.val[(i : Nat)] = s.val[i] := rfl
            rw [hidx]
            simpa using hmatch
        · -- bytes equal: the loop advances to the successor index
          have hbound : ((i : Nat) + 1) < 2 ^ UScalarTy.Usize.numBits := by
            apply succ_bound
            omega
          -- the head byte of the current word matches the character of `s`
          have heq : (words.val[i]).val[0] = s.val[i] := by
            have hfalse : ((words.val[i]).val[0] != s.val[i]) = false :=
              Bool.eq_false_iff.mpr hmatch
            simpa using hfalse
          have his : (i : Nat) < s.val.length := by rw [← hs]; exact hltN
          set succ := (⟨(i : Nat) + 1, hbound⟩ : Std.Usize) with hsucc
          have hsuccN : (succ : Nat) = (i : Nat) + 1 := rfl
          have hsub : (words.val.length : Nat) - (succ : Nat) = n - 1 := by
            rw [hsuccN]; omega
          have hle : (succ : Nat) ≤ words.val.length := by rw [hsuccN]; omega
          constructor
          · intro h
            -- reduce the successor bind and recover GoodConfig at succ
            rw [succ_val i hbound] at h
            simp only [bind_ok] at h
            have hgsucc : GoodConfig words s succ :=
              (ih (n - 1) (by omega) succ hle hsub).mp h
            -- build GoodConfig at i
            intro j hij hjlen
            rcases Nat.lt_or_ge (i : Nat) j with hlt | hge
            · -- j > i, so j ≥ succ and we use hgsucc
              exact hgsucc j (by rw [hsuccN]; omega) hjlen
            · -- j = i (since i ≤ j and ¬ i < j)
              have hji : j = (i : Nat) := le_antisymm hge hij
              subst hji
              refine ⟨?_, ?_⟩
              · exact hwpos.ne'
              · -- head! word = word[0] = s.val[i] = s.val[i]!
                have hget : s.val[(i : Nat)]! = s.val[(i : Nat)] :=
                  getElem!_pos s.val (i : Nat) his
                have hstep : (words.val[(i : Nat)]).val.head!
                    = s.val[(i : Nat)] := by
                  show (words.val[i]).val.head! = s.val[(i : Nat)]
                  calc (words.val[i]).val.head!
                      = (words.val[i]).val[0] := hhead
                    _ = s.val[i] := heq
                    _ = s.val[(i : Nat)] := rfl
                rw [hstep, hget]
          · intro hg
            -- extend GoodConfig at i to the successor
            have hg' : GoodConfig words s succ := by
              intro j hij hjlen
              exact hg j (by omega) hjlen
            have hres := (ih (n - 1) (by omega) succ hle hsub).mpr hg'
            rw [succ_val i hbound]
            simp only [bind_ok]
            exact hres
    · -- i = len words, loop terminates immediately
      have hgood : GoodConfig words s i := by
        intro j hij hjlen
        omega
      have hge : ¬ (i < words.len) := by
        intro hlt
        have hv : (words.len : Nat) = words.val.length := Slice.len_val words
        have hval : (i : Nat) < (words.len : Nat) := by exact_mod_cast hlt
        rw [hv] at hval
        omega
      have hloop : Aegis.IsAcronym.is_acronym_loop words s i = ok true := by
        show Aeneas.Std.loop (fun i1 => Aegis.IsAcronym.is_acronym_loop.body words s i1) i
          = ok true
        rw [loop.eq_def]
        unfold Aegis.IsAcronym.is_acronym_loop.body
        simp only [hge, if_false, bind_ok]
      rw [hloop]
      exact ⟨fun _ => hgood, fun _ => rfl⟩

/-- The loop always terminates with an `ok` value (never errors). -/
theorem is_acronym_loop_total (words : Slice (alloc.vec.Vec Std.U8))
    (s : Slice Std.U8) (hlen : words.val.length ≤ 100)
    (hs : (words.val.length : Nat) = s.val.length)
    (i : Std.Usize) (hi : (i : Nat) ≤ words.val.length) :
    ∃ b, is_acronym_loop words s i = ok b := by
  generalize hn : words.val.length - (i : Nat) = n
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rcases lt_or_eq_of_le hi with hlt | heq
    · -- i < len words
      have hltN : (i : Nat) < words.val.length := by
        have hv : (words.len : Nat) = words.val.length := Slice.len_val words
        have : (i : Nat) < (words.len : Nat) := by exact_mod_cast hlt
        rw [hv] at this; exact this
      have hltU : i < words.len := by
        have hv : (words.len : Nat) = words.val.length := Slice.len_val words
        have : (i : Nat) < (words.len : Nat) := by rw [hv]; exact hlt
        exact_mod_cast this
      -- one loop step
      show ∃ b, Aeneas.Std.loop (fun i1 => Aegis.IsAcronym.is_acronym_loop.body words s i1) i = ok b
      rw [loop.eq_def]
      unfold Aegis.IsAcronym.is_acronym_loop.body
      simp only [hltU, if_true]
      rw [index_usize_eq words i hltN]
      simp only [bind_ok]
      split_ifs with hempty hmatch
      · -- word empty: result = ok false
        exact ⟨false, by simp only [bind_ok]⟩
      · -- word nonempty
        have hwpos : 0 < (words.val[i]).val.length := by
          by_contra hc
          push_neg at hc
          apply hempty
          have hzero : (words.val[i]).val.length = 0 := Nat.le_zero.mp hc
          exact UScalar.val_eq_imp_iff.mpr hzero
        have his : (i : Nat) < s.val.length := by rw [← hs]; exact hltN
        rw [vec_index_zero (words.val[i]) hwpos]
        rw [index_usize_eq s i his]
        simp only [bind_ok]
        split_ifs with hmatch2 hmatch3
        · -- bytes mismatch: result = ok false
          exact ⟨false, by simp only [bind_ok]⟩
        · -- bytes equal: recurse on successor
          have hbound : ((i : Nat) + 1) < 2 ^ UScalarTy.Usize.numBits := by
            apply succ_bound
            omega
          set succ := (⟨(i : Nat) + 1, hbound⟩ : Std.Usize) with hsucc
          have hsuccN : (succ : Nat) = (i : Nat) + 1 := rfl
          have hsub : (words.val.length : Nat) - (succ : Nat) = n - 1 := by
            rw [hsuccN]; omega
          have hle : (succ : Nat) ≤ words.val.length := by rw [hsuccN]; omega
          obtain ⟨b, hb⟩ := ih (n - 1) (by omega) succ hle hsub
          refine ⟨b, ?_⟩
          rw [succ_val i hbound]
          simp only [bind_ok]
          exact hb
    · -- i = len words, loop terminates immediately
      have hge : ¬ (i < words.len) := by
        intro hlt
        have hv : (words.len : Nat) = words.val.length := Slice.len_val words
        have hval : (i : Nat) < (words.len : Nat) := by exact_mod_cast hlt
        rw [hv] at hval
        omega
      have hloop : is_acronym_loop words s i = ok true := by
        show Aeneas.Std.loop (fun i1 => Aegis.IsAcronym.is_acronym_loop.body words s i1) i
          = ok true
        rw [loop.eq_def]
        unfold Aegis.IsAcronym.is_acronym_loop.body
        simp only [hge, if_false, bind_ok]
      exact ⟨true, hloop⟩

end Aegis.IsAcronym.Helpers

end -- Aegis.IsAcronym.Code.Helpers

/-!
# Specifications of `Aegis.IsAcronym.is_acronym`

LeetCode problem `check-if-a-string-is-an-acronym-of-words`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.IsAcronym Aegis.IsAcronym.Helpers

example (s : Slice Std.U8) : Slice.len s = s.val.length := by
  exact?

-- probe: Vec.index word 0
example (word : alloc.vec.Vec Std.U8) (h : 0 < word.val.length) :
    (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) word 0#usize)
      = ok (word.val[0]) := by
  sorry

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

/-- Indexing equal lists at equal indices gives equal elements. -/
theorem append_elem {α : Type} (L1 L2 : List α) (e : L1 = L2) (i : Nat)
    (h1 : i < L1.length) : L1[i]'h1 = L2[i]'(by rw [← e]; exact h1) := by
  subst e; rfl

/-- The underlying list of a `snoc` slice is the original list with the element appended. -/
theorem snoc_val {α : Type} (s : Slice α) (x : α) (h : (s.val ++ [x]).length ≤ Usize.max) :
    (snoc s x h).val = s.val ++ [x] := by
  show (Data.ListN.ListN.toList (Data.ListN.ListN.fromList (s.val ++ [x]))) = s.val ++ [x]
  induction (s.val) with
  | nil => rfl
  | cons a t ih =>
      simp only [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, List.cons_append]
      rw [ih]

/-- The length of a `snoc` slice's underlying list. -/
theorem snoc_len {α : Type} (s : Slice α) (x : α) (h : (s.val ++ [x]).length ≤ Usize.max) :
    (snoc s x h).val.length = s.val.length + 1 := by
  unfold snoc; simp

/-- Element of a `snoc` slice at an index within the original list. -/
theorem snoc_getElem_lt {α : Type} (s : Slice α) (x : α)
    (h : (s.val ++ [x]).length ≤ Usize.max) (j : Nat) (hj : j < s.val.length) :
    (snoc s x h).val[j]'(by rw [snoc_len]; omega) = s.val[j]'hj := by
  rw [List.getElem_of_eq (snoc_val s x h) (by rw [snoc_len]; omega),
      List.getElem_append_left hj]

/-- Last element of a concatenated list. -/
theorem append_last {α : Type} (l : List α) (x : α) :
    (l ++ [x])[l.length] = x := by
  rw [List.getElem_append_right (by omega)]; simp

/-- Last element of a `snoc` slice equals the appended element. -/
theorem snoc_getElem_last {α : Type} (s : Slice α) (x : α)
    (h : (s.val ++ [x]).length ≤ Usize.max) :
    (snoc s x h).val[s.val.length]'(by rw [snoc_len]; omega) = x := by
  rw [List.getElem_of_eq (snoc_val s x h) (by rw [snoc_len]; omega)]
  exact append_last s.val x

/-- Round-trip lemma for the private `ListN` encoding of a slice. -/
theorem listN_toList_fromList {α : Type} (l : List α) :
    (Data.ListN.ListN.toList (Data.ListN.ListN.fromList l)) = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [Data.ListN.ListN.fromList, Data.ListN.ListN.toList]; rw [ih]

/-- `headByte w = w.val[0]`. -/
theorem headByte_eq (w : alloc.vec.Vec Std.U8) (h : 0 < w.val.length) :
    headByte w h = w.val[0] := by
  unfold headByte
  rfl

/-- The configuration predicate transfers to the extended word/string list. -/
theorem snoc_goodConfig (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (w : alloc.vec.Vec Std.U8)
    (hwu : (words.val ++ [w]).length ≤ Usize.max)
    (hw1 : 0 < w.val.length)
    (hsu : (s.val ++ [headByte w (by omega)]).length ≤ Usize.max)
    (hs : (words.val.length : Nat) = s.val.length)
    (hg : Aegis.IsAcronym.Helpers.GoodConfig words s (0#usize)) :
    Aegis.IsAcronym.Helpers.GoodConfig (snoc words w hwu)
      (snoc s (headByte w (by omega)) hsu) (0#usize) := by
  intro j hge hjlen
  -- j ranges over 0 .. words.val.length
  have hzero : ((0#usize : Std.Usize) : Nat) = 0 := rfl
  by_cases hjlt : j < words.val.length
  · -- within the original list
    have hslong : j < s.val.length := by rw [← hs]; exact hjlt
    have hWj : (snoc words w hwu).val[j]'(by rw [snoc_len]; omega)
        = words.val[j]'hjlt := snoc_getElem_lt words w hwu j hjlt
    have hSj : (snoc s (headByte w (by omega)) hsu).val[j]'(by rw [snoc_len]; omega)
        = s.val[j]'hslong := snoc_getElem_lt s (headByte w (by omega)) hsu j hslong
    have hconfig := hg j (by rw [hzero]; exact hge) hjlt
    refine ⟨?_, ?_⟩
    · -- nonempty
      have heq : ((snoc words w hwu).val[j]'(by rw [snoc_len]; omega)).val
          = (words.val[j]'hjlt).val := by rw [hWj]
      rw [heq]; exact hconfig.1
    · -- head! matches
      have h1 : ((snoc words w hwu).val[j]'(by rw [snoc_len]; omega)).val.head!
          = (words.val[j]'hjlt).val.head! := by rw [hWj]
      have hsval : (snoc s (headByte w (by omega)) hsu).val[j]! = s.val[j]! := by
        rw [snoc_val, List.getElem!_eq_getElem?_getD, List.getElem?_append_left hslong,
            List.getElem!_eq_getElem?_getD]
      rw [h1, hsval]
      exact hconfig.2
  · -- j = words.val.length, the last word is w
    have hjeq : j = words.val.length := by
      have hj1 : j < words.val.length + 1 := by
        have := hjlen
        rw [snoc_len] at this
        exact this
      omega
    subst hjeq
    have hWlast : (snoc words w hwu).val[words.val.length]'(by rw [snoc_len]; omega) = w :=
      snoc_getElem_last words w hwu
    refine ⟨?_, ?_⟩
    · rw [hWlast]; exact hw1.ne'
    · -- head! w = headByte w = last char of snoc s
      have hhead : ((snoc words w hwu).val[words.val.length]'(by rw [snoc_len]; omega)).val.head!
          = w.val.head! := by rw [hWlast]
      have hsval : (snoc s (headByte w (by omega)) hsu).val[words.val.length]!
          = headByte w (by omega) := by
        rw [snoc_val, List.getElem!_eq_getElem?_getD,
            List.getElem?_append_right (by omega)]
        simp only [hs, Nat.sub_self]
        rfl
      rw [hhead, hsval]
      -- head! w = w[0] = headByte w
      have hw0 : w.val.head! = w.val[0] := by
        rw [List.head!_eq_getElem!]; exact getElem!_pos w.val 0 hw1
      rw [hw0, headByte_eq w hw1]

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
  -- bounds from the precondition
  have hwlen : words.val.length ≤ 100 := h.1.2.1
  have hslength : s.val.length ≤ 100 := h.2.2.1
  have hwlen100 : words.val.length ≤ 100 := h.1.2.1
  have hsl100 : s.val.length ≤ 100 := h.2.2.1
  by_cases hne : Slice.len words = Slice.len s
  · -- lengths equal: result is the loop value
    -- Nat equality of lengths
    have hsN : (words.val.length : Nat) = s.val.length := by
      have h1 : ((Slice.len words : Std.Usize) : Nat) = ((Slice.len s : Std.Usize) : Nat) :=
        congrArg (fun u : Std.Usize => (u : Nat)) hne
      rwa [Slice.len_val, Slice.len_val] at h1
    -- the reduced form of the original call
    have hres : Aegis.IsAcronym.is_acronym words s
        = is_acronym_loop words s 0#usize := by
      unfold Aegis.IsAcronym.is_acronym
      have hcond : ((Slice.len words) != (Slice.len s)) = false := by
        rw [bne_eq_false_iff_eq]; exact hne
      rw [if_neg (by rw [hcond]; simp)]
    -- lengths of extended slices agree
    have hWlen : (snoc words w hwu).val.length = words.val.length + 1 := snoc_len _ _ _
    have hSlen : (snoc s (headByte w (by omega)) hsu).val.length = s.val.length + 1 := snoc_len _ _ _
    have hsN' : ((snoc words w hwu).val.length : Nat)
        = (snoc s (headByte w (by omega)) hsu).val.length := by
      rw [hWlen, hSlen, hsN]
    have hlen_le : (snoc words w hwu).val.length ≤ 100 := by rw [hWlen]; omega
    -- totality: the loop returns some ok b
    obtain ⟨b, hb⟩ := Aegis.IsAcronym.Helpers.is_acronym_loop_total words s hwlen100 hsN 0#usize
      (by simp)
    refine ⟨b, ?_, ?_⟩
    · rw [hres]; exact hb
    intro hbtrue
    -- b = true gives GoodConfig words s 0
    have hloop : is_acronym_loop words s 0#usize = ok true := by
      rw [hb, hbtrue]
    have hgood : Aegis.IsAcronym.Helpers.GoodConfig words s 0#usize := by
      exact (Aegis.IsAcronym.Helpers.loop_iff words s hsN hwlen100 0#usize
        (by simp)).mp hloop
    have hgood' := snoc_goodConfig words s w hwu hw1 hsu hsN hgood
    -- the length condition for the extended call holds
    have hneU : Slice.len (snoc words w hwu)
        = Slice.len (snoc s (headByte w (by omega)) hsu) := by
      have e1 : ((Slice.len (snoc words w hwu) : Std.Usize) : Nat)
          = (snoc words w hwu).val.length := Slice.len_val _
      have e2 : ((Slice.len (snoc s (headByte w (by omega)) hsu) : Std.Usize) : Nat)
          = (snoc s (headByte w (by omega)) hsu).val.length := Slice.len_val _
      have h1 : ((Slice.len (snoc words w hwu) : Std.Usize) : Nat)
          = ((Slice.len (snoc s (headByte w (by omega)) hsu) : Std.Usize) : Nat) := by
        rw [e1, e2, hWlen, hSlen, hsN]
      exact UScalar.val_eq_imp_iff.mpr h1
    unfold Aegis.IsAcronym.is_acronym
    have hcond' : ((Slice.len (snoc words w hwu))
        != (Slice.len (snoc s (headByte w (by omega)) hsu))) = false := by
      rw [bne_eq_false_iff_eq]; exact hneU
    rw [if_neg (by rw [hcond']; simp)]
    have hloop_iff := Aegis.IsAcronym.Helpers.loop_iff (snoc words w hwu)
        (snoc s (headByte w (by omega)) hsu) hsN' hlen_le 0#usize (by simp)
    exact hloop_iff.mpr hgood'
  · -- lengths differ: result is `ok false`, implication vacuous
    refine ⟨false, ?_, ?_⟩
    · unfold Aegis.IsAcronym.is_acronym
      have hcond : ((Slice.len words) != (Slice.len s)) = true := by
        apply Bool.eq_true_of_ne_false
        rw [bne_eq_false_iff_eq]
        exact hne
      rw [if_pos hcond]
    · intro hr; exact absurd hr (by simp)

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
