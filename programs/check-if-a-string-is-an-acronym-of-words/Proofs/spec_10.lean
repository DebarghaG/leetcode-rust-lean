import Aegis.IsAcronym.Code.Funs

/-
Proof of `spec_10` (check-if-a-string-is-an-acronym-of-words).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsAcronym.Check

/-!
# Characterization of `is_acronym = ok true`

Helper lemmas unfolding the Aeneas `is_acronym` loop and characterizing when it
returns `ok true`.  These are placed in their own module so that the file that
states the spec can import them without re-elaborating the heavy loop body each
edit.
-/

open Aeneas Aeneas.Std Result
open scoped Lean.Order

namespace Aegis.IsAcronym.Check

/-- One-step unfolding of the acronym loop. -/
theorem loop_unfold (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (i : Std.Usize) :
    Aegis.IsAcronym.is_acronym_loop words s i =
      (do let r ← Aegis.IsAcronym.is_acronym_loop.body words s i
          match r with
            | ControlFlow.cont x' => Aegis.IsAcronym.is_acronym_loop words s x'
            | ControlFlow.done x => Result.ok x) := by
  conv_lhs =>
    rw [show Aegis.IsAcronym.is_acronym_loop words s i
          = Aeneas.Std.loop (fun i1 => Aegis.IsAcronym.is_acronym_loop.body words s i1) i from rfl,
        Aeneas.Std.loop.eq_1]
  simp only [← Aegis.IsAcronym.is_acronym_loop.eq_1]
  congr 1
  funext r
  cases r <;> rfl

theorem vecLen_zero_of (w : alloc.vec.Vec Std.U8) (h : w.val.length = 0) :
    w.len = (0#usize : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize) := by
  have key : ∀ a b : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize, a.val = b.val → a = b := by
    intro a b hab
    exact UScalar.val_eq_imp_iff.mpr hab
  apply key
  show w.val.length = 0
  exact h

theorem vecLen_zero_imp (w : alloc.vec.Vec Std.U8) (h : w.len = (0#usize : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize)) :
    w.val.length = 0 := by
  have h2 := congrArg (fun z : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize => z.val) h
  simpa [alloc.vec.Vec.len] using h2

/-- The predicate that the check at index `j` passes. -/
def CheckPass (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (j : Nat) : Prop :=
  words.val[j]?.isSome ∧
    (∀ w, words.val[j]? = some w → 0 < w.val.length ∧ w.val.head? = s.val[j]?)

instance (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (j : Nat) :
    Decidable (CheckPass words s j) := by
  unfold CheckPass; infer_instance

/-- Body evaluation when `i < words.len`: it performs the check at index `i`. -/
theorem body_lt (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (i : Std.Usize)
    (hi : i.val < words.val.length) (his : i.val < s.val.length) :
    Aegis.IsAcronym.is_acronym_loop.body words s i =
      (if CheckPass words s i.val then
         (do let i5 ← i + 1#usize; ok (ControlFlow.cont i5))
       else ok (ControlFlow.done false)) := by
  rw [Aegis.IsAcronym.is_acronym_loop.body.eq_1]
  have hwidx : words.index_usize i = ok (words.val[i.val]) := by
    rw [Slice.index_usize]
    have h : words[i]? = some (words.val[i.val]) := by simp
    rw [h]
  have hsidx : s.index_usize i = ok (s.val[i.val]) := by
    rw [Slice.index_usize]
    have h : s[i]? = some (s.val[i.val]) := by simp
    rw [h]
  have hlt : (i < words.len) = true := by
    exact Eq.propIntro (congrFun rfl) fun a => hi
  simp only [hlt, if_true]
  rw [hwidx]
  simp only [bind_ok]
  by_cases hlen : (words.val[i.val]).len = (0#usize : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize)
  · rw [if_pos hlen]
    have hcp : ¬ CheckPass words s i.val := by
      rintro ⟨_, hq⟩
      have hw : words.val[i.val]? = some (words.val[i.val]) := by simp
      have hpos := (hq (words.val[i.val]) hw).1
      have hlenN : (words.val[i.val]).val.length = 0 := vecLen_zero_imp _ hlen
      omega
    rw [if_neg hcp]
  · rw [if_neg hlen]
    have hne0 : 0 < (words.val[i.val]).val.length := by
      apply Nat.pos_of_ne_zero
      intro hc; exact hlen (vecLen_zero_of _ hc)
    have hw0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) (words.val[i.val]) 0#usize
        = ok ((words.val[i.val]).val[0]'hne0) := by
      show (words.val[i.val]).index_usize 0#usize = ok ((words.val[i.val]).val[0]'hne0)
      rw [alloc.vec.Vec.index_usize]
      have h : (words.val[i.val])[(0#usize : Std.Usize).val]? = some ((words.val[i.val]).val[0]'hne0) := by
        simp
      rw [h]
    rw [hsidx, hw0]
    simp only [bind_ok]
    by_cases hmatch : (((words.val[i.val]).val[0]'hne0) != s.val[i.val]) = true
    · rw [if_pos hmatch]
      have hcp : ¬ CheckPass words s i.val := by
        rintro ⟨_, hq⟩
        have hw : words.val[i.val]? = some (words.val[i.val]) := by simp
        have hh := (hq (words.val[i.val]) hw).2
        have hhead : (words.val[i.val]).val.head? = some ((words.val[i.val]).val[0]'hne0) := by
          rw [List.head?_eq_getElem?]; simp
        rw [hhead] at hh
        have hs : s.val[i.val]? = some (s.val[i.val]) := by simp
        rw [hs] at hh
        simp only [Option.some.injEq] at hh
        rw [hh] at hmatch
        simp at hmatch
      rw [if_neg hcp]
    · rw [if_neg hmatch]
      have hcp : CheckPass words s i.val := by
        refine ⟨by simp; exact hi, ?_⟩
        intro w hw
        have hwv : w = words.val[i.val] := by
          have h2 : words.val[i.val]? = some (words.val[i.val]) := by simp
          rw [h2] at hw
          exact (Option.some.injEq _ _).mp hw.symm
        subst hwv
        refine ⟨hne0, ?_⟩
        have hhead : (words.val[i.val]).val.head?
            = some ((words.val[i.val]).val[0]'hne0) := by
          rw [List.head?_eq_getElem?]; simp
        rw [hhead]
        have hs : s.val[i.val]? = some (s.val[i.val]) := by simp
        rw [hs]
        have hgoal : (words.val[i.val]).val[0]'hne0 = s.val[i.val] := by
          by_contra hc
          apply hmatch
          simp [ne_eq, hc]
        rw [Option.some.injEq]; exact hgoal
      rw [if_pos hcp]

/-- Body evaluation when `i >= words.len`: returns done true. -/
theorem body_ge (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (i : Std.Usize)
    (hi : words.val.length ≤ i.val) :
    Aegis.IsAcronym.is_acronym_loop.body words s i = ok (ControlFlow.done true) := by
  rw [Aegis.IsAcronym.is_acronym_loop.body.eq_1]
  have hlt : ¬ (i < words.len) := by
    intro hc
    have : i.val < words.val.length := hc
    omega
  rw [if_neg hlt]

/-- When `i < words.len` but `s` is too short, the loop never returns `ok true`. -/
theorem loop_ne_ok_true_s_short (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (i : Std.Usize)
    (hi : i.val < words.val.length) (hss : s.val.length ≤ i.val) :
    Aegis.IsAcronym.is_acronym_loop words s i ≠ ok true := by
  rw [loop_unfold]
  have hlt : (i < words.len) = true := by
    exact Eq.propIntro (congrFun rfl) fun a => hi
  have hwidx : words.index_usize i = ok (words.val[i.val]) := by
    rw [Slice.index_usize]
    have h : words[i]? = some (words.val[i.val]) := by simp
    rw [h]
  have hsnone : s[i]? = none := by simp; omega
  by_cases hlen : (words.val[i.val]).len = (0#usize : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize)
  · have hbody : Aegis.IsAcronym.is_acronym_loop.body words s i = ok (ControlFlow.done false) := by
      rw [Aegis.IsAcronym.is_acronym_loop.body.eq_1]
      simp only [hlt, if_true, hwidx]
      simp only [bind_ok]
      rw [if_pos hlen]
    rw [hbody]
    simp
  · have hne0 : 0 < (words.val[i.val]).val.length := by
      apply Nat.pos_of_ne_zero
      intro hc; exact hlen (vecLen_zero_of _ hc)
    have hw0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) (words.val[i.val]) 0#usize
        = ok ((words.val[i.val]).val[0]'hne0) := by
      show (words.val[i.val]).index_usize 0#usize = ok ((words.val[i.val]).val[0]'hne0)
      rw [alloc.vec.Vec.index_usize]
      have h : (words.val[i.val])[(0#usize : Std.Usize).val]? = some ((words.val[i.val]).val[0]'hne0) := by
        simp
      rw [h]
    have hsidx : s.index_usize i = fail Error.arrayOutOfBounds := by
      rw [Slice.index_usize, hsnone]
    rw [Aegis.IsAcronym.is_acronym_loop.body.eq_1]
    simp only [hlt, if_true]
    rw [hwidx]
    simp only [bind_ok]
    rw [if_neg hlen]
    rw [hw0, hsidx]
    show (_ : Result Bool) ≠ ok true
    simp

/-- The value of the next loop index `i + 1#usize`, in the no-wraparound case. -/
theorem nextIndex_val (i : Std.Usize) (h : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits) :
    (i + 1#usize : Result (Std.Usize)) = ok ⟨i.val + 1, by omega⟩ := by
  have h1 : (1#usize : Std.Usize).val = 1 := by decide
  show Aeneas.Std.UScalar.add i (1#usize) = _
  show Aeneas.Std.UScalar.tryMk Std.UScalarTy.Usize ((i : ℕ) + (1#usize : Std.Usize).val) = _
  rw [h1]
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.check_bounds
  rw [dif_pos (decide_eq_true_eq.mpr h)]
  rfl

/-- The loop returns `ok true` iff every check from index `i` up to `words.len` passes. -/
theorem loop_char (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (i : Std.Usize)
    (hbound : words.val.length + 2 ≤ 2 ^ Std.UScalarTy.Usize.numBits) :
    Aegis.IsAcronym.is_acronym_loop words s i = ok true ↔
      ∀ j, i.val ≤ j → j < words.val.length → CheckPass words s j := by
  generalize hn : words.val.length - i.val = n
  revert hbound
  induction n using Nat.strong_induction_on generalizing words s i with
  | _ n ih =>
    by_cases hge : words.val.length ≤ i.val
    · intro hbound
      rw [loop_unfold, body_ge words s i hge]
      simp only [bind_ok]
      constructor
      · intro _ j hij hjl
        omega
      · intro _
        trivial
    · push_neg at hge
      by_cases hss : s.val.length ≤ i.val
      · have hne : Aegis.IsAcronym.is_acronym_loop words s i ≠ ok true :=
          loop_ne_ok_true_s_short words s i hge hss
        intro hbound
        constructor
        · intro hcontra; exact absurd hcontra hne
        · intro hforall
          have hcp := hforall i.val le_rfl hge
          have hw : words.val[i.val]? = some (words.val[i.val]) := by simp
          obtain ⟨_, hq⟩ := hcp
          have hhead := hq (words.val[i.val]) hw
          have hsnone : s.val[i.val]? = none := by simp; omega
          rw [hsnone] at hhead
          have hempty : (words.val[i.val]).val.length = 0 := by
            have hh : (words.val[i.val]).val.head? = none := hhead.2
            rw [List.head?_eq_none_iff] at hh
            rw [hh]; rfl
          have hpos := hhead.1
          omega
      · push_neg at hss
        rw [loop_unfold, body_lt words s i hge hss]
        by_cases hcp : CheckPass words s i.val
        · rw [if_pos hcp]
          intro hbound
          let i1 : Std.Usize := ⟨i.val + 1, by omega⟩
          have hi1v : (i1.val : ℕ) = i.val + 1 := rfl
          have hnb : (do let i5 ← i + 1#usize; ok (ControlFlow.cont i5) : Result (ControlFlow Std.Usize Bool))
              = ok (ControlFlow.cont i1 : ControlFlow Std.Usize Bool) := by
            rw [nextIndex_val i (by omega)]
            simp only [bind_ok]
            rfl
          rw [hnb]
          simp only [bind_ok]
          have hmeas : words.val.length - i1.val < n := by
            have : i1.val = i.val + 1 := hi1v
            omega
          have hIH := ih (words.val.length - i1.val) hmeas words s i1 rfl hbound
          rw [hIH]
          constructor
          · intro hfull j hij hjl
            rcases Nat.lt_or_ge i.val j with hlt | hge2
            · exact hfull j (by omega) hjl
            · have : j = i.val := by omega
              subst this; exact hcp
          · intro hfull j hij hjl
            exact hfull j (by have := hi1v; omega) hjl
        · rw [if_neg hcp]
          intro hbound
          constructor
          · intro hcontra
            simp only [bind_ok] at hcontra
            exact absurd hcontra (by simp)
          · intro hforall
            exact absurd (hforall i.val le_rfl hge) hcp

/-- Characterization of `is_acronym words s = ok true`. -/
theorem is_acronym_eq_ok_true_iff (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (hbound : words.val.length + 2 ≤ 2 ^ Std.UScalarTy.Usize.numBits) :
    Aegis.IsAcronym.is_acronym words s = ok true ↔
      s.val.length = words.val.length ∧ ∀ j, j < words.val.length → CheckPass words s j := by
  unfold Aegis.IsAcronym.is_acronym
  by_cases hlen : (Slice.len words) != (Slice.len s)
  · have hlenval : words.len ≠ s.len := by simpa using hlen
    have hne : s.val.length ≠ words.val.length := by
      intro hc
      apply hlenval
      exact UScalar.val_eq_imp_iff.mpr hc.symm
    show ((if (Slice.len words != Slice.len s) = true then ok false
        else Aegis.IsAcronym.is_acronym_loop words s 0#usize) = ok true) ↔ _
    rw [if_pos hlen]
    constructor
    · intro hcontra; exact absurd hcontra (by simp)
    · intro ⟨heq, _⟩; exact absurd heq hne
  · have heq : s.val.length = words.val.length := by
      have hwl : words.len = s.len := by
        by_contra hc; apply hlen; simpa using hc
      have h2 : (Slice.len words).val = (Slice.len s).val := congrArg UScalar.val hwl
      show s.val.length = words.val.length
      exact h2.symm
    show ((if (Slice.len words != Slice.len s) = true then ok false
        else Aegis.IsAcronym.is_acronym_loop words s 0#usize) = ok true) ↔ _
    rw [if_neg (by simpa using hlen)]
    rw [loop_char words s 0#usize (by simpa using hbound)]
    constructor
    · intro hfull; exact ⟨heq, fun j hjl => hfull j (Nat.zero_le j) hjl⟩
    · intro ⟨_, hfull⟩ j _ hijl; exact hfull j hijl

end Aegis.IsAcronym.Check

end -- Aegis.IsAcronym.Check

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

example (words : Slice (alloc.vec.Vec Std.U8)) (w : alloc.vec.Vec Std.U8)
    (hwu : (words.val ++ [w]).length ≤ Usize.max) :
    (snoc words w hwu).val.length = words.val.length + 1 := by
  unfold snoc
  simp

/-- Length of a `snoc` slice. -/
theorem snoc_val_length (words : Slice (alloc.vec.Vec Std.U8)) (w : alloc.vec.Vec Std.U8)
    (hwu : (words.val ++ [w]).length ≤ Usize.max) :
    (snoc words w hwu).val.length = words.val.length + 1 := by
  unfold snoc; simp

/-- Length of a `firstn` slice. -/
theorem firstn_val_length (s : Slice α) (j : Nat) :
    (firstn s j).val.length = min j s.val.length := by
  unfold firstn
  simp [List.length_take]

/-- The bound `L + 2 ≤ 2 ^ numBits` for `L ≤ 100`, available since `numBits ≥ 32`. -/
theorem add_two_le_two_pow_numBits (L : ℕ) (hL : L ≤ 100) :
    L + 2 ≤ 2 ^ Std.UScalarTy.Usize.numBits := by
  have hpb : (32 : ℕ) ≤ Std.UScalarTy.Usize.numBits := by
    show (32 : ℕ) ≤ System.Platform.numBits
    exact System.Platform.le_numBits
  have h1 : (2 : ℕ) ^ 32 ≤ 2 ^ Std.UScalarTy.Usize.numBits :=
    Nat.pow_le_pow_right (by norm_num) hpb
  have h2 : (102 : ℕ) ≤ 2 ^ 32 := by norm_num
  omega

/-- `CheckPass` transfers from the extended word list `snoc words w` back to `words`,
    when the byte string is restricted to its first `words.val.length` bytes. -/
theorem checkPass_snoc_firstn (words : Slice (alloc.vec.Vec Std.U8)) (w : alloc.vec.Vec Std.U8)
    (hwu : (words.val ++ [w]).length ≤ Usize.max) (t : Slice Std.U8)
    (htlen : t.val.length = words.val.length + 1)
    (j : Nat) (hj : j < words.val.length)
    (hpass : Aegis.IsAcronym.Check.CheckPass (snoc words w hwu) t j) :
    Aegis.IsAcronym.Check.CheckPass words (firstn t words.val.length) j := by
  -- index into the word list agrees
  have hvwords : (snoc words w hwu).val = words.val ++ [w] := by unfold snoc; simp
  have hvtake : (firstn t words.val.length).val = t.val.take words.val.length := by
    unfold firstn; simp
  have hidx : (snoc words w hwu).val[j]? = words.val[j]? := by
    rw [hvwords]
    exact List.getElem?_append_left hj
  -- index into the truncated byte string agrees
  have hidxs : (firstn t words.val.length).val[j]? = t.val[j]? := by
    rw [hvtake]
    exact List.getElem?_take_of_lt hj
  obtain ⟨hsome, hhead⟩ := hpass
  refine ⟨?_, ?_⟩
  · rw [← hidx]; exact hsome
  · intro w0 hw0
    have hw0' : (snoc words w hwu).val[j]? = some w0 := by rw [hidx]; exact hw0
    obtain ⟨hpos, hheadt⟩ := hhead w0 hw0'
    refine ⟨hpos, ?_⟩
    rw [hidxs]
    exact hheadt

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
  intro hcontra
  -- bound for the snoc call
  have hbound_s : (snoc words w hwu).val.length + 2 ≤ 2 ^ Std.UScalarTy.Usize.numBits := by
    rw [snoc_val_length]
    exact add_two_le_two_pow_numBits (words.val.length + 1) (by omega)
  -- characterize the hypothesis
  obtain ⟨htlen, hcheck_s⟩ :=
    (Aegis.IsAcronym.Check.is_acronym_eq_ok_true_iff (snoc words w hwu) t hbound_s).mp hcontra
  rw [snoc_val_length] at htlen
  -- bound for the goal call
  have hbound_w : words.val.length + 2 ≤ 2 ^ Std.UScalarTy.Usize.numBits :=
    add_two_le_two_pow_numBits words.val.length (by omega)
  -- characterize the goal
  rw [Aegis.IsAcronym.Check.is_acronym_eq_ok_true_iff words (firstn t words.val.length) hbound_w]
  constructor
  · -- length equality
    rw [firstn_val_length]
    rw [htlen]
    omega
  · -- every check passes
    intro j hj
    exact checkPass_snoc_firstn words w hwu t htlen j hj
      (hcheck_s j (by rw [snoc_val_length]; omega))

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
