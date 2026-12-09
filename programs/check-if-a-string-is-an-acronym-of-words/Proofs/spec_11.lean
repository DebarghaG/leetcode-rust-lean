import Aegis.IsAcronym.Code.Funs

/-
Proof of `spec_11` (check-if-a-string-is-an-acronym-of-words).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsAcronym.is_acronym`

LeetCode problem `check-if-a-string-is-an-acronym-of-words`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.IsAcronym

/-- `Vec.len` equals `0#usize` iff the vector is empty. -/
theorem vec_len_eq_zero_iff (w : alloc.vec.Vec Std.U8) :
    alloc.vec.Vec.len w = 0#usize ↔ w.val.length = 0 := by
  exact?

/-- GetElem? of a slice at an in-bounds Usize index equals the element. -/
theorem getElem?_slice_eq_some {α : Type u} (s : Slice α) (i : Std.Usize)
    (h : i.val < s.val.length) :
    s[i]? = some (s.val[i.val]) := by
  exact List.getElem?_eq_getElem h

/-- `index_usize` at an in-bounds index returns the element. -/
theorem index_usize_eq_ok {α : Type u} (s : Slice α) (i : Std.Usize)
    (h : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]) := by
  unfold Aeneas.Std.Slice.index_usize
  rw [getElem?_slice_eq_some s i h]

/-- `Vec.index` at index 0 returns the first element. -/
theorem vec_index_zero_eq_ok (w : alloc.vec.Vec Std.U8) (h : 0 < w.val.length) :
    @Aeneas.Std.alloc.vec.Vec.index.{0,0,0} _ _ _
      (core.slice.index.SliceIndexUsizeSlice Std.U8) w (0#usize) = ok (w.val[0]) := by
  simp only [Aeneas.Std.alloc.vec.Vec.index, Aeneas.Std.core.slice.index.Usize.index]
  have hlen : (0#usize).val < (w.slice).val.length := by
    show (0 : Nat) < w.val.length
    simpa using h
  have h2 := index_usize_eq_ok (w.slice) (0#usize) hlen
  rw [h2]
  congr 1

/-- A Usize index less than the slice length, pointwise. -/
theorem lt_len_of_val_lt {α : Type u} (s : Slice α) (i : Std.Usize)
    (h : i.val < s.val.length) : i < s.len :=
  UScalar.lt_equiv i s.len |>.mpr (by rw [Slice.len_val]; exact h)

/-- First-byte match predicate for word at index `k` (total). -/
def wordMatch (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (k : Nat) : Prop :=
  (words.val[k]?).map (fun w => w.val.head?.map (fun b => b.val))
    = (s.val[k]?).map (fun b => b.val)

/-- `wordMatch` reduces to a concrete byte equality at an in-bounds, nonempty index. -/
theorem wordMatch_iff_byte (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (k : Nat) (hk : k < words.val.length) (hks : k < s.val.length)
    (hne : (words.val[k]).val.length ≠ 0) :
    wordMatch words s k ↔ (words.val[k]).val[0]'(Nat.pos_of_ne_zero hne) = (s.val[k]).val := by
  unfold wordMatch
  have hwk : words.val[k]? = some (words.val[k]) := List.getElem?_eq_getElem hk
  have hsk : s.val[k]? = some (s.val[k]) := List.getElem?_eq_getElem hks
  rw [hwk, hsk]
  simp only [Option.map_some]
  have hwne : (words.val[k]).val.head? = some ((words.val[k]).val[0]'(Nat.pos_of_ne_zero hne)) := by
    rw [List.head?_eq_getElem?]
    exact List.getElem?_eq_getElem (Nat.pos_of_ne_zero hne)
  rw [hwne]
  simp

open Classical in
/-- First-byte match in terms of the actual byte comparison used by the body. -/
theorem body_reduction (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Std.Usize) (hi : i.val < words.val.length)
    (hlen : s.val.length = words.val.length) :
    is_acronym_loop.body words s i =
      (if (alloc.vec.Vec.len (words.val[i.val])) = 0#usize then ok (ControlFlow.done false)
       else if wordMatch words s i.val
            then (i + 1#usize) >>= (fun i5 => ok (ControlFlow.cont (α := Std.Usize) (β := Bool) i5))
       else ok (ControlFlow.done false)) := by
  have hi' : i < words.len := lt_len_of_val_lt words i hi
  unfold is_acronym_loop.body
  rw [if_pos hi']
  rw [index_usize_eq_ok words i hi]
  simp only [bind_ok]
  have hsb : i.val < s.val.length := by rw [hlen]; exact hi
  by_cases hzero : (words.val[i.val]).val.length = 0
  · rw [if_pos ((vec_len_eq_zero_iff (words.val[i.val])).mpr hzero),
        if_pos ((vec_len_eq_zero_iff (words.val[i.val])).mpr hzero)]
  · rw [if_neg (fun h => hzero ((vec_len_eq_zero_iff (words.val[i.val])).mp h)),
        if_neg (fun h => hzero ((vec_len_eq_zero_iff (words.val[i.val])).mp h))]
    -- nonempty: relate the byte comparison to wordMatch
    have hpos : 0 < (words.val[i.val]).val.length := Nat.pos_of_ne_zero hzero
    rw [vec_index_zero_eq_ok (words.val[i.val]) hpos, index_usize_eq_ok s i hsb]
    simp only [bind_ok]
    -- now: if (word[0] != s[i]) ... else succ >>= cont  = succ >>= cont
    by_cases hm : wordMatch words s i.val
    · rw [if_pos hm]
      -- need: ¬ (word[0] != s[i])
      rw [if_neg]
      · rfl
      · -- wordMatch → word[0].val = s[i].val → not unequal
        have hb := (wordMatch_iff_byte words s i.val hi hsb hzero).mp hm
        intro hcon
        have hU8eq : (words.val[i.val]).val[0]'(Nat.pos_of_ne_zero hzero)
            = (s.val[i.val]) := UScalar.val_eq_imp_iff.mpr hb
        rw [hU8eq] at hcon
        simp at hcon
    · rw [if_neg hm]
      -- ¬wordMatch → word[0] != s[i]
      have hb : ¬ ((words.val[i.val]).val[0]'(Nat.pos_of_ne_zero hzero) = (s.val[i.val]).val) := by
        intro he
        exact hm ((wordMatch_iff_byte words s i.val hi hsb hzero).mpr he)
      rw [if_pos]
      simpa using hb

/-- When `i.val + 1` is in range, the unsigned successor reduces to `ok`. -/
theorem usucc_eq_ok (i : Std.Usize) (h : i.val + 1 < 2 ^ (UScalarTy.Usize).numBits) :
    (i + 1#usize) = ok (⟨i.val + 1, h⟩ : Std.Usize) := by
  show Aeneas.Std.UScalar.add i (1#usize) = _
  rw [Aeneas.Std.UScalar.add]
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have h1 : ((1#usize : Std.Usize) : ℕ) = 1 := by decide
  have hb : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize (↑i + ↑(1#usize)) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [h1, decide_eq_true_eq]
    exact h
  rw [dif_pos hb]
  rfl

/-- `Std.Usize` values satisfy `i.val < 2 ^ numBits`. -/
theorem usize_lt_numBits (i : Std.Usize) : i.val < 2 ^ (UScalarTy.Usize).numBits := by
  exact UScalar.hmax i

/-- When `i.val + 1` is out of range, the unsigned successor fails. -/
theorem usucc_eq_fail (i : Std.Usize) (h : ¬ (i.val + 1 < 2 ^ (UScalarTy.Usize).numBits)) :
    (i + 1#usize) = fail Error.integerOverflow := by
  show Aeneas.Std.UScalar.add i (1#usize) = _
  rw [Aeneas.Std.UScalar.add]
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have h1 : ((1#usize : Std.Usize) : ℕ) = 1 := by decide
  have hb : ¬ (Aeneas.Std.UScalar.check_bounds UScalarTy.Usize (↑i + ↑(1#usize)) = true) := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [h1, decide_eq_true_eq]
    exact h
  rw [dif_neg hb]
  rfl

open Classical in
/-- Forward direction: if the loop starting at `i` returns `ok true`, then every
word from index `i` up to `len` matches. -/
theorem loop_char_forward (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (hlen : s.val.length = words.val.length) (i : Std.Usize)
    (hloop : is_acronym_loop words s i = ok true) :
    ∀ k, i.val ≤ k → k < words.val.length → wordMatch words s k := by
  -- strong induction on the distance to the length
  have key : ∀ n : ℕ, ∀ i : Std.Usize, words.val.length - i.val = n →
      is_acronym_loop words s i = ok true →
      ∀ k, i.val ≤ k → k < words.val.length → wordMatch words s k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hni hloop
      by_cases hi : i.val < words.val.length
      · -- unfold the loop body
        rw [show is_acronym_loop words s i
              = Aeneas.Std.loop (fun i1 => is_acronym_loop.body words s i1) i from rfl,
            Aeneas.Std.loop.eq_1] at hloop
        rw [body_reduction words s i hi hlen] at hloop
        by_cases hzero : alloc.vec.Vec.len (words.val[i.val]) = 0#usize
        · -- empty word → done false → ok false, contradiction
          rw [if_pos hzero] at hloop
          simp only [bind_ok] at hloop
          exact absurd hloop (by simp)
        · by_cases hm : wordMatch words s i.val
          · -- match: successor
            rw [if_neg hzero, if_pos hm] at hloop
            -- case on whether i+1 overflows
            by_cases hrange : i.val + 1 < 2 ^ (UScalarTy.Usize).numBits
            · -- in range: successor reduces to ok ⟨i.val+1, _⟩
              rw [usucc_eq_ok i hrange] at hloop
              -- hloop is defeq to `loop body ⟨i.val+1,_⟩ = ok true`
              set i5 : Std.Usize := ⟨i.val + 1, hrange⟩ with hi5def
              have hi5val : i5.val = i.val + 1 := rfl
              have hloop' : is_acronym_loop words s i5 = ok true := by
                rw [show is_acronym_loop words s i5
                      = Aeneas.Std.loop (fun i1 => is_acronym_loop.body words s i1) i5 from rfl]
                simp at hloop
                exact hloop
              by_cases hi5 : i5.val < words.val.length
              · -- recurse via IH
                have hdist : words.val.length - i5.val < n := by
                  rw [← hni]; omega
                have hmatch_succ := ih (words.val.length - i5.val) hdist i5 rfl hloop'
                intro k hk hkw
                rcases Nat.lt_or_ge i.val k with hlt | hge
                · -- k > i.val ⇒ k ≥ i.val+1 = i5.val
                  have : i5.val ≤ k := by omega
                  exact hmatch_succ k this hkw
                · -- k = i.val
                  have : k = i.val := le_antisymm hge hk
                  rw [this]; exact hm
              · -- i5 ≥ len: any k in range must equal i.val
                intro k hk hkw
                have hkle : k ≤ i.val := by omega
                have : k = i.val := le_antisymm hkle hk
                rw [this]; exact hm
            · -- overflow: successor fails ⇒ loop fails, contradiction
              have hfail : (i + 1#usize) = fail Error.integerOverflow :=
                usucc_eq_fail i hrange
              rw [hfail] at hloop
              exact absurd hloop (by simp)
          · -- ¬ match → done false → ok false, contradiction
            rw [if_neg hzero, if_neg hm] at hloop
            simp only [bind_ok] at hloop
            exact absurd hloop (by simp)
      · -- i.val ≥ len: loop returns ok true immediately; no k in range
        intro k hk hkw
        omega
  exact key (words.val.length - i.val) i rfl hloop

/-- If `is_acronym words s` returns `ok true`, then the lengths agree and every
word matches from index `0`. -/
theorem is_acronym_ok_true (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : is_acronym words s = ok true) :
    s.val.length = words.val.length ∧
      ∀ k, k < words.val.length → wordMatch words s k := by
  unfold is_acronym at h
  simp only [] at h
  by_cases hne : Slice.len words != Slice.len s
  · rw [if_pos hne] at h
    exact absurd h (by simp)
  · rw [if_neg hne] at h
    have hlen' : words.val.length = s.val.length := by simpa using hne
    have hlen : s.val.length = words.val.length := hlen'.symm
    refine ⟨hlen, ?_⟩
    have hloop : is_acronym_loop words s 0#usize = ok true := h
    intro k hk
    have := loop_char_forward words s hlen 0#usize hloop k (by simp) hk
    exact this

/-- A match at index `k` forces the word at `k` to be nonempty. -/
theorem wordMatch_nonempty (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (k : Nat) (hk : k < words.val.length) (hwm : wordMatch words s k) :
    (words.val[k]).val.length ≠ 0 := by
  unfold wordMatch at hwm
  by_contra hzero
  have hwk : words.val[k]? = some (words.val[k]) := List.getElem?_eq_getElem hk
  rw [hwk] at hwm
  simp only [Option.map_some] at hwm
  have hlen : (words.val[k]).val.length = 0 := hzero
  have hnone : (words.val[k]).val.head? = none := by
    rw [List.head?_eq_getElem?]
    rw [List.getElem?_eq_none (by omega)]
  rw [hnone] at hwm
  simp only [Option.map_none] at hwm
  -- hwm : none = (s.val[k]?).map id, contradiction since LHS maps to none
  cases hs : s.val[k]? <;> simp_all

/-- When `i.val + 1` is in range and the word at `i` matches, the loop at `i`
reduces to the loop at the successor. -/
theorem loop_step_succ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (hlen : s.val.length = words.val.length) (i : Std.Usize)
    (hi : i.val < words.val.length)
    (hwm : wordMatch words s i.val)
    (hrange : i.val + 1 < 2 ^ (UScalarTy.Usize).numBits) :
    is_acronym_loop words s i
      = is_acronym_loop words s ⟨i.val + 1, hrange⟩ := by
  rw [show is_acronym_loop words s i
        = Aeneas.Std.loop (fun i1 => is_acronym_loop.body words s i1) i from rfl,
      Aeneas.Std.loop.eq_1, body_reduction words s i hi hlen,
      if_neg (by
        rw [vec_len_eq_zero_iff]
        exact wordMatch_nonempty words s i.val hi hwm),
      if_pos hwm, usucc_eq_ok i hrange]
  rw [show is_acronym_loop words s ⟨i.val + 1, hrange⟩
        = Aeneas.Std.loop (fun i1 => is_acronym_loop.body words s i1) ⟨i.val + 1, hrange⟩
        from rfl]
  simp

/-- The loop starting at an index `≥ len` returns `ok true`. -/
theorem loop_at_ge_len (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Std.Usize) (hi : words.val.length ≤ i.val) :
    is_acronym_loop words s i = ok true := by
  rw [show is_acronym_loop words s i
        = Aeneas.Std.loop (fun i1 => is_acronym_loop.body words s i1) i from rfl,
      Aeneas.Std.loop.eq_1]
  -- the body's first `if` uses `i < len`, which is false
  have hb : is_acronym_loop.body words s i = ok (ControlFlow.done true) := by
    unfold is_acronym_loop.body
    rw [if_neg (by
      show ¬ i < words.len
      intro hcon
      have hlt : i.val < words.len.val := UScalar.lt_equiv i words.len |>.mp hcon
      have heq : words.len.val = words.val.length := Slice.len_val words
      omega)]
  rw [hb]
  simp

open Classical in
/-- Backward direction: if lengths agree and every word matches, the loop
starting at `i` returns `ok true`. -/
theorem loop_char_backward (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (hlen : s.val.length = words.val.length) (i : Std.Usize)
    (hmatches : ∀ k, i.val ≤ k → k < words.val.length → wordMatch words s k) :
    is_acronym_loop words s i = ok true := by
  have key : ∀ n : ℕ, ∀ i : Std.Usize, words.val.length - i.val = n →
      (∀ k, i.val ≤ k → k < words.val.length → wordMatch words s k) →
      is_acronym_loop words s i = ok true := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hni hmatches
      by_cases hi : i.val < words.val.length
      · -- in range: step to successor and recurse
        have hwm : wordMatch words s i.val := hmatches i.val (le_refl _) hi
        have hrange : i.val + 1 < 2 ^ (UScalarTy.Usize).numBits := by
          have hlt : words.val.length < 2 ^ (UScalarTy.Usize).numBits := by
            have h := UScalar.hmax words.len
            rwa [Slice.len_val] at h
          omega
        rw [loop_step_succ words s hlen i hi hwm hrange]
        set i5 : Std.Usize := ⟨i.val + 1, hrange⟩ with hi5def
        have hi5val : i5.val = i.val + 1 := rfl
        by_cases hi5 : i5.val < words.val.length
        · have hdist : words.val.length - i5.val < n := by rw [← hni]; omega
          exact ih (words.val.length - i5.val) hdist i5 rfl (fun k hk hkw =>
            hmatches k (by omega) hkw)
        · exact loop_at_ge_len words s i5 (by omega)
      · exact loop_at_ge_len words s i (not_lt.mp hi)
  exact key (words.val.length - i.val) i rfl hmatches

end Aegis.IsAcronym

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

/-- The underlying list of `firstn` is the prefix take. -/
theorem firstn_val {α : Type u} (s : Slice α) (j : Nat) :
    (firstn s j).val = s.val.take j := by
  simp [firstn]

/-- Length of `firstn s j` when `j ≤ len s`. -/
theorem firstn_length_le {α : Type u} (s : Slice α) (j : Nat) (hj : j ≤ s.val.length) :
    (firstn s j).val.length = j := by
  rw [firstn_val, List.length_take, Nat.min_eq_left hj]

/-- wordMatch on the prefix slice at index `k < j` agrees with the full wordMatch. -/
theorem wordMatch_firstn (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (j : Nat) (k : Nat) (hk : k < j) (hjw : j ≤ words.val.length)
    (hjs : j ≤ s.val.length) :
    Aegis.IsAcronym.wordMatch (firstn words j) (firstn s j) k
      = Aegis.IsAcronym.wordMatch words s k := by
  unfold Aegis.IsAcronym.wordMatch
  have hwk : k < words.val.length := lt_of_lt_of_le hk hjw
  have hks : k < s.val.length := lt_of_lt_of_le hk hjs
  have h1 : (firstn words j).val[k]? = words.val[k]? := by
    rw [firstn_val]; exact List.getElem?_take_of_lt hk
  have h2 : (firstn s j).val[k]? = s.val[k]? := by
    rw [firstn_val]; exact List.getElem?_take_of_lt hk
  rw [h1, h2]

/-- If the call is_acronym(words, s) returns true, then for every j with 1 <= j <= len(words), the call is_acronym(words[0:j], s[0:j]) returns true, where words[0:j] is the slice of the first j words and s[0:j] is the slice of the first j bytes of s.
  Preconditions: Same as spec_1. -/
theorem spec_11 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    Aegis.IsAcronym.is_acronym words s = ok true →
      ∀ j, 1 ≤ j → j ≤ words.val.length →
        Aegis.IsAcronym.is_acronym (firstn words j) (firstn s j) = ok true := by
  intro hacc j hj hjw
  obtain ⟨hlen, hmatch⟩ := Aegis.IsAcronym.is_acronym_ok_true words s hacc
  -- lengths of prefix slices agree
  have hjs : j ≤ s.val.length := by rw [hlen]; exact hjw
  have hwlen : (firstn words j).val.length = j := firstn_length_le words j hjw
  have hslen : (firstn s j).val.length = j := firstn_length_le s j hjs
  -- reduce `is_acronym` of the prefix to the loop at index 0
  unfold Aegis.IsAcronym.is_acronym
  have hleneq : (firstn words j).val.length = (firstn s j).val.length := by
    rw [hwlen, hslen]
  have hne : ¬ (Slice.len (firstn words j) != Slice.len (firstn s j)) := by
    have heq : Slice.len (firstn words j) = Slice.len (firstn s j) := by
      have hv : (Slice.len (firstn words j)).val = (Slice.len (firstn s j)).val := by
        rw [Slice.len_val, Slice.len_val]
        exact hleneq
      exact UScalar.val_eq_imp_iff.mpr hv
    simp [heq]
  rw [if_neg hne]
  apply Aegis.IsAcronym.loop_char_backward
  · -- lengths agree
    rw [hwlen, hslen]
  · -- matches from index 0
    intro k hk0 hk
    have hkj : k < j := by rw [← hwlen]; exact hk
    have := hmatch k (lt_of_lt_of_le hkj hjw)
    have hwm := wordMatch_firstn words s j k hkj hjw hjs
    rw [hwm]
    exact this

theorem spec_11_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s), Aegis.IsAcronym.is_acronym words s = ok true →
      ∀ j, 1 ≤ j → j ≤ words.val.length →
        Aegis.IsAcronym.is_acronym (firstn words j) (firstn s j) = ok true) := by
  sorry

end AegisSpec.IsAcronym
