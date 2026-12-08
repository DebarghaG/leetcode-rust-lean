import Aegis.IsPrefixString.Code.Funs

/-
Proof of `spec_5` (check-if-string-is-a-prefix-of-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsPrefixString.Dev.IsPrefixString

/-!
Helper lemmas for reasoning about the Aeneas-generated loops of
`Aegis.IsPrefixString.is_prefix_string`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048



namespace Aegis.IsPrefixString

theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (do
      let r ← body x
      match r with
      | ControlFlow.cont s => loop body s
      | ControlFlow.done v => ok v) := by
  conv_lhs => unfold loop
  rfl

/-- One unfolding step of the inner loop. -/
theorem inner_loop_step
    (s : Slice Std.U8) (n : Std.Usize) (pos : Std.Usize)
    (w : alloc.vec.Vec Std.U8) (wlen : Std.Usize) (j : Std.Usize)
    (mismatch : Bool) :
    is_prefix_string_loop0_loop0 s n pos w wlen j mismatch =
      loop (fun x => match x with
        | (pos1, j1, mismatch1) => is_prefix_string_loop0_loop0.body s n w wlen pos1 j1 mismatch1)
        (pos, j, mismatch) := by
  rfl

/-- Body reduction when the word index is out of range. -/
theorem body_not_lt (s : Slice Std.U8) (n : Std.Usize) (pos : Std.Usize)
    (w : alloc.vec.Vec Std.U8) (wlen : Std.Usize) (j : Std.Usize) (mismatch : Bool)
    (hj : ¬ j < wlen) :
    is_prefix_string_loop0_loop0.body s n w wlen pos j mismatch =
      ok (ControlFlow.done (pos, mismatch)) := by
  unfold is_prefix_string_loop0_loop0.body
  simp only [hj, Bool.false_eq_true, if_false]

/-- Body reduction when there is a mismatch in range. -/
theorem body_mismatch (s : Slice Std.U8) (n : Std.Usize) (pos : Std.Usize)
    (w : alloc.vec.Vec Std.U8) (wlen : Std.Usize) (j : Std.Usize) (mismatch : Bool)
    (hj : j < wlen) (hm : mismatch = false) (hpos : n ≤ pos) :
    is_prefix_string_loop0_loop0.body s n w wlen pos j mismatch =
      ok (ControlFlow.cont (pos, j, true)) := by
  unfold is_prefix_string_loop0_loop0.body
  subst hm
  simp only [hj, Bool.false_eq_true, if_true, if_false]
  rw [if_pos hpos]

/-- Body reduction in the in-range, byte-comparison case (pos < n). -/
theorem body_pos_lt (s : Slice Std.U8) (n : Std.Usize) (pos : Std.Usize)
    (w : alloc.vec.Vec Std.U8) (wlen : Std.Usize) (j : Std.Usize) (mismatch : Bool)
    (hj : j < wlen) (hm : mismatch = false) (hpos : pos < n) :
    is_prefix_string_loop0_loop0.body s n w wlen pos j mismatch =
      (do
        let i ← s.index_usize pos
        let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w j
        if (i != i1) = true then ok (ControlFlow.cont (pos, j, true))
        else do
          let pos1 ← pos + 1#usize
          let j1 ← j + 1#usize
          ok (ControlFlow.cont (pos1, j1, false))) := by
  unfold is_prefix_string_loop0_loop0.body
  subst hm
  simp only [hj, Bool.false_eq_true, if_true, if_false]
  rw [if_neg (by simpa using hpos)]

/-- The inner loop, started with `mismatch = true`, terminates immediately. -/
theorem inner_loop_done_true
    (s : Slice Std.U8) (n : Std.Usize) (pos : Std.Usize)
    (w : alloc.vec.Vec Std.U8) (wlen : Std.Usize) (j : Std.Usize) (mismatch : Bool)
    (hm : mismatch = true) :
    is_prefix_string_loop0_loop0 s n pos w wlen j mismatch = ok (pos, mismatch) := by
  rw [inner_loop_step, loop_step]
  dsimp only
  have hbody : is_prefix_string_loop0_loop0.body s n w wlen pos j mismatch =
      ok (ControlFlow.done (pos, mismatch)) := by
    unfold is_prefix_string_loop0_loop0.body
    subst hm
    split <;> rfl
  rw [hbody]
  simp only [bind_ok]

/-- In-bounds list read (Nat index) returns `some`. -/
theorem list_getElem_eq_some {α : Type} (l : List α) (pos : Nat)
    (h : pos < l.length) : l[pos]? = some l[pos] :=
  List.getElem?_eq_getElem h

/-- The slice read reduces to `ok` when the bounds check hits. -/
theorem index_usize_some (s : Slice Std.U8) (pos : Std.Usize) (x : Std.U8)
    (h : s[pos]? = some x) : s.index_usize pos = ok x := by
  unfold Slice.index_usize
  rw [h]

/-- The slice read propagates a bounds miss. -/
theorem index_usize_none (s : Slice Std.U8) (pos : Std.Usize)
    (h : s[pos]? = none) : s.index_usize pos = fail Error.arrayOutOfBounds := by
  unfold Slice.index_usize
  rw [h]

/-- Usize-indexed Vec read in bounds returns `some`. -/
theorem vec_getElem_eq_some (w : alloc.vec.Vec Std.U8) (j : Std.Usize)
    (h : (j : Nat) < w.val.length) : w[j]? = some (w.val[(j : Nat)]) := by
  show w.val[(j : Nat)]? = some (w.val[(j : Nat)])
  exact list_getElem_eq_some w.val (j : Nat) h

/-- Usize-indexed Vec read in bounds is not `none`. -/
theorem vec_getElem_ne_none (w : alloc.vec.Vec Std.U8) (j : Std.Usize)
    (h : (j : Nat) < w.val.length) : ¬ (w[j]? = none) := by
  intro hnone
  have : w.val[(j : Nat)]? = some (w.val[(j : Nat)]) :=
    list_getElem_eq_some w.val (j : Nat) h
  rw [show w[j]? = w.val[(j : Nat)]? from rfl] at hnone
  rw [this] at hnone
  exact absurd hnone (by simp)

/-- Usize-indexed slice read in bounds returns `some`. -/
theorem slice_getElem_eq_some (s : Slice Std.U8) (pos : Std.Usize)
    (h : (pos : Nat) < s.val.length) : s.val[pos]? = some (s.val[(pos : Nat)]) := by
  show s.val[(pos : Nat)]? = some (s.val[(pos : Nat)])
  exact list_getElem_eq_some s.val (pos : Nat) h

/-- Usize-indexed slice read in bounds is not `none`. -/
theorem slice_getElem_ne_none (s : Slice Std.U8) (pos : Std.Usize)
    (h : (pos : Nat) < s.val.length) : ¬ (s.val[pos]? = none) := by
  intro hnone
  have : s.val[(pos : Nat)]? = some (s.val[(pos : Nat)]) :=
    list_getElem_eq_some s.val (pos : Nat) h
  rw [show s.val[pos]? = s.val[(pos : Nat)]? from rfl] at hnone
  rw [this] at hnone
  exact absurd hnone (by simp)

/-- The vector read reduces to `ok` when the bounds check hits. -/
theorem vec_index_some (w : alloc.vec.Vec Std.U8) (j : Std.Usize) (x : Std.U8)
    (h : w[j]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w j = ok x := by
  unfold alloc.vec.Vec.index
  exact index_usize_some w.slice j x h

/-- The vector read propagates a bounds miss. -/
theorem vec_index_none (w : alloc.vec.Vec Std.U8) (j : Std.Usize)
    (h : w[j]? = none) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w j =
      fail Error.arrayOutOfBounds := by
  unfold alloc.vec.Vec.index
  exact index_usize_none w.slice j h

/-- The width bound: `2 ^ numBits` exceeds `1002` (numBits is 32 or 64). -/
theorem two_pow_numBits_gt : (1002 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
  have hw : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hw]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num

/-- The value of `pos + 1#usize`, when `pos` is below the width bound, has
    natural value `(pos : Nat) + 1`. -/
theorem succ_usize_eq (pos : Std.Usize) (hlt : (pos : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ pos1 : Std.Usize,
      (pos + 1#usize : Result (UScalar UScalarTy.Usize)) = ok pos1 ∧
        (pos1 : Nat) = (pos : Nat) + 1 := by
  refine ⟨UScalar.ofNatCore ((pos : Nat) + 1) ?_, ?_, ?_⟩
  · show (pos : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits
    exact hlt
  · show UScalar.add pos (1#usize) = ok _
    show UScalar.tryMk UScalarTy.Usize ((pos : Nat) + ((1#usize : Std.Usize) : Nat)) = ok _
    show UScalar.tryMk UScalarTy.Usize ((pos : Nat) + 1) = ok _
    unfold Aeneas.Std.UScalar.tryMk
    show Result.ofOption (UScalar.tryMkOpt UScalarTy.Usize ((pos : Nat) + 1)) _ = ok _
    have hbound : UScalar.check_bounds UScalarTy.Usize ((pos : Nat) + 1) = true := by
      unfold Aeneas.Std.UScalar.check_bounds
      simp only [decide_eq_true_eq]
      exact hlt
    rw [show UScalar.tryMkOpt UScalarTy.Usize ((pos : Nat) + 1)
        = some (UScalar.ofNatCore ((pos : Nat) + 1) hlt) from by
      unfold Aeneas.Std.UScalar.tryMkOpt
      rw [dif_pos hbound]]
    rfl
  · rfl

/-- The inner loop, started with `mismatch = false`, `j ≤ pos`, `pos ≤ n` and
    `n < wlen`, always terminates with a `true` (mismatch) flag. -/
theorem inner_loop_mismatch
    (s : Slice Std.U8) (n : Std.Usize) (w : alloc.vec.Vec Std.U8) (wlen : Std.Usize)
    (hnlen : (n : Nat) ≤ s.val.length) (hwlen : (wlen : Nat) = w.val.length)
    (hsmall : (n : Nat) ≤ 1000) :
    n < wlen →
    ∀ (m : Nat) (pos j : Std.Usize), pos ≤ n → j ≤ pos → (n - pos : Nat) = m →
      ∀ mismatch, mismatch = false →
        ∃ p, is_prefix_string_loop0_loop0 s n pos w wlen j mismatch =
          ok (p, true) := by
  intro hlen m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro pos j hpos hjpos hmismatch mismatch hmis
    -- unfold the loop once
    rw [inner_loop_step, loop_step]
    dsimp only
    have hjlt : j < wlen := lt_of_le_of_lt (le_trans hjpos hpos) hlen
    by_cases hpn : n ≤ pos
    · -- pos = n (since pos ≤ n), body gives mismatch = true
      have hbody : is_prefix_string_loop0_loop0.body s n w wlen pos j mismatch =
          ok (ControlFlow.cont (pos, j, true)) :=
        body_mismatch s n pos w wlen j mismatch hjlt hmis hpn
      rw [hbody, bind_ok]
      exact ⟨pos, inner_loop_done_true s n pos w wlen j true rfl⟩
    · -- pos < n
      have hplt : pos < n := lt_of_le_of_ne hpos (fun h => hpn h.ge)
      have hbody : is_prefix_string_loop0_loop0.body s n w wlen pos j mismatch =
          (do
            let i ← s.index_usize pos
            let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w j
            if (i != i1) = true then ok (ControlFlow.cont (pos, j, true))
            else do
              let pos1 ← pos + 1#usize
              let j1 ← j + 1#usize
              ok (ControlFlow.cont (pos1, j1, false))) :=
        body_pos_lt s n pos w wlen j mismatch hjlt hmis hplt
      rw [hbody]
      -- In this Case `pos < n ≤ len s`, so the slice read is in bounds.
      have hposlt : (pos : Nat) < s.val.length := lt_of_lt_of_le (by exact_mod_cast hplt) hnlen
      -- Case on the underlying Option values of the two reads.
      rcases ho1 : s.val[pos]? with _ | i
      · -- s.val[pos]? = none contradicts the bounds proof
        exact absurd ho1 (slice_getElem_ne_none s pos hposlt)
      · rcases ho2 : w.val[j]? with _ | i1
        · -- w.val[j]? = none: j out of range, but j < wlen so this cannot happen
          have hjlt' : (j : Nat) < w.val.length := by
            rw [← hwlen]; exact_mod_cast hjlt
          exact absurd ho2 (vec_getElem_ne_none w j hjlt')
        · have hi1 : s.index_usize pos = ok i := index_usize_some s pos i ho1
          have hi2 : alloc.vec.Vec.index
              (core.slice.index.SliceIndexUsizeSlice Std.U8) w j = ok i1 :=
            vec_index_some w j i1 ho2
          rw [hi1, hi2]
          by_cases hne : (i != i1) = true
          · simp only [hne, if_true, bind_ok]
            exact ⟨pos, inner_loop_done_true s n pos w wlen j true rfl⟩
          · -- bytes equal: advance pos and j, recurse via IH
            have hbool : (i != i1) = false := Bool.not_eq_true (i != i1) ▸ hne
            simp only [bind_ok, hbool, Bool.false_eq_true, if_false]
            -- Width bound to kill the modular reduction on the successor.
            have hpos_small : (pos : Nat) < 1000 := lt_of_lt_of_le (by exact_mod_cast hplt) hsmall
            have hwidth : (pos : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits :=
              lt_of_lt_of_le (by omega) two_pow_numBits_gt
            have hj_small : (j : Nat) < 1000 := by
              have hjle : (j : Nat) ≤ (pos : Nat) := by exact_mod_cast hjpos
              omega
            have hjwidth : (j : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits :=
              lt_of_lt_of_le (by omega) two_pow_numBits_gt
            obtain ⟨pos1, hpos1eq, hpos1nat⟩ := succ_usize_eq pos hwidth
            obtain ⟨j1, hj1eq, hj1nat⟩ := succ_usize_eq j hjwidth
            -- The inner do-block reduces by these successor values.
            rw [hpos1eq, hj1eq]
            simp only [bind_ok]
            -- Now apply the induction hypothesis at `(pos1, j1)`.
            have hpn1 : pos1 ≤ n := by
              have : (pos1 : Nat) ≤ (n : Nat) := by
                rw [hpos1nat]
                have : (pos : Nat) < (n : Nat) := by exact_mod_cast hplt
                omega
              exact_mod_cast this
            have hj1pos1 : j1 ≤ pos1 := by
              have hjle : (j : Nat) ≤ (pos : Nat) := by exact_mod_cast hjpos
              have : (j1 : Nat) ≤ (pos1 : Nat) := by
                rw [hj1nat, hpos1nat]; omega
              exact_mod_cast this
            have hmeq : (n - pos1 : Nat) = m - 1 := by
              have hpn : (pos : Nat) ≤ (n : Nat) := by exact_mod_cast hpos
              rw [hpos1nat]; omega
            have hmlt : m - 1 < m := by
              have : (pos : Nat) < (n : Nat) := by exact_mod_cast hplt
              omega
            exact IH (m - 1) hmlt pos1 j1 hpn1 hj1pos1 hmeq false rfl

/-- The outer loop, started at word `0` with no progress, no result and not
    finished, returns `false` when the first word is longer than `n`. -/
theorem outer_loop_false
    (s : Slice Std.U8) (words : Slice (alloc.vec.Vec Std.U8)) (n : Std.Usize)
    (hnlen : (n : Nat) ≤ s.val.length)
    (hwords_lo : 1 ≤ words.val.length)
    (hlen0 : (n : Nat) < ((words.val[0]'(by omega)).val.length)) (hsmall : (n : Nat) ≤ 1000) :
    is_prefix_string_loop0 s words n 0#usize 0#usize false false = ok false := by
  set w0 : alloc.vec.Vec Std.U8 := words.val[0]'(by omega) with hw0def
  -- length of w0 in Nat equals its val length
  have hlen_eq : (alloc.vec.Vec.len w0 : Nat) = w0.val.length := rfl
  have hidx0 : ((0#usize : Std.Usize) : Nat) < words.val.length := by
    have : ((0#usize : Std.Usize) : Nat) = 0 := rfl
    omega
  have hi0 : (0#usize : Std.Usize) < Slice.len words := hidx0
  have hz : ((0#usize : Std.Usize) : Nat) = 0 := rfl
  have hw0b : words[0#usize]? = some w0 := by
    show words.val[((0#usize : Std.Usize) : Nat)]? = some w0
    rw [hz]; exact list_getElem_eq_some words.val 0 (by omega)
  have hw : Slice.index_usize words 0#usize = ok w0 := by
    unfold Slice.index_usize
    simp only [hw0b]
  -- inner loop on word 0 returns mismatch = true
  have hlt : n < (alloc.vec.Vec.len w0 : Std.Usize) := by
    have : (n : Nat) < (alloc.vec.Vec.len w0 : Nat) := by
      rw [hlen_eq]; exact hlen0
    exact_mod_cast this
  have hposn : (0#usize : Std.Usize) ≤ n := by
    have : ((0#usize : Std.Usize) : Nat) ≤ (n : Nat) := by
      have h0 : ((0#usize : Std.Usize) : Nat) = 0 := rfl
      rw [h0]; exact Nat.zero_le _
    exact_mod_cast this
  have hinner_ex : ∃ p, is_prefix_string_loop0_loop0 s n 0#usize w0
      (alloc.vec.Vec.len w0) 0#usize false = ok (p, true) := by
    have := inner_loop_mismatch s n w0 (alloc.vec.Vec.len w0)
      hnlen hlen_eq hsmall hlt ((n : Nat) - ((0#usize : Std.Usize) : Nat)) 0#usize 0#usize
      hposn (le_refl _) rfl false rfl
    exact this
  obtain ⟨p, hinner⟩ := hinner_ex
  -- Reduce the first outer body.
  have hbody : is_prefix_string_loop0.body s words n 0#usize 0#usize false false =
      ok (ControlFlow.cont (p, 0#usize, false, true)) := by
    unfold is_prefix_string_loop0.body
    rw [if_pos hi0, if_neg (by simp)]
    rw [hw]
    simp only [bind_ok]
    rw [hinner]
    simp only [bind_ok]
    rfl
  unfold is_prefix_string_loop0
  rw [loop_step]
  dsimp only
  rw [hbody, bind_ok]
  dsimp only
  rw [loop_step]
  -- Next body: finished = true, so returns done result = done false.
  have hbody2 : is_prefix_string_loop0.body s words n p 0#usize false true =
      ok (ControlFlow.done false) := by
    unfold is_prefix_string_loop0.body
    rw [if_pos hi0, if_pos rfl]
  rw [hbody2, bind_ok]

end Aegis.IsPrefixString

end -- Aegis.IsPrefixString.Dev.IsPrefixString

/-!
# Specifications of `Aegis.IsPrefixString.is_prefix_string`

LeetCode problem `check-if-string-is-a-prefix-of-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.IsPrefixString (is_prefix_string)

namespace AegisSpec.IsPrefixString

def concatFrom (words : Slice (alloc.vec.Vec U8)) (lo k : Nat) : List U8 :=
  (((words.val.drop lo).take k).map (fun w => w.val)).flatten

def concatPrefix (words : Slice (alloc.vec.Vec U8)) (k : Nat) : List U8 :=
  concatFrom words 0 k

def concatAll (words : Slice (alloc.vec.Vec U8)) : List U8 :=
  concatPrefix words words.val.length

def sumLensPrefix (words : Slice (alloc.vec.Vec U8)) (k : Nat) : Nat :=
  ((words.val.take k).map (fun w => w.val.length)).sum

def sumLensAll (words : Slice (alloc.vec.Vec U8)) : Nat :=
  sumLensPrefix words words.val.length

/-- The function returns a result r, and r = true if and only if there exists an integer k with 1 <= k <= len(words) such that s equals the byte-sequence concatenation of words[0], words[1], ..., words[k-1]. The concatenation of zero words is the empty byte sequence; the concatenation of words[0..k-1] has length sum_{i=0}^{k-1} len(words[i]) and at each position j (0 <= j < that length) its byte is words[i][j - offset], where i is the unique index with offset <= j < offset + len(words[i]) and offset = sum_{t=0}^{i-1} len(words[t]).
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_1 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122) :
    ∃ r, is_prefix_string s words = ok r ∧
      (r = true ↔ ∃ k, 1 ≤ k ∧ k ≤ words.val.length ∧ s.val = concatPrefix words k) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122), ∃ r, is_prefix_string s words = ok r ∧
      (r = true ↔ ∃ k, 1 ≤ k ∧ k ≤ words.val.length ∧ s.val = concatPrefix words k)) := by
  sorry

/-- The function returns a result r; it does not fail (no panic, no out-of-bounds slice access, no arithmetic overflow) for any inputs satisfying the preconditions.
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_2 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122) :
    ∃ r, is_prefix_string s words = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122), ∃ r, is_prefix_string s words = ok r) := by
  sorry

/-- Whenever the function returns a result r with r = true, there exists an integer k with 1 <= k <= len(words) such that len(s) = sum_{i=0}^{k-1} len(words[i]).
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_3 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true) :
    ∃ k, 1 ≤ k ∧ k ≤ words.val.length ∧ s.val.length = sumLensPrefix words k := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true), ∃ k, 1 ≤ k ∧ k ≤ words.val.length ∧ s.val.length = sumLensPrefix words k) := by
  sorry

/-- Whenever the function returns a result r with r = true, len(words[0]) <= len(s) <= sum_{i=0}^{len(words)-1} len(words[i]).
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_4 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true) :
    (words.val[0]).val.length ≤ s.val.length ∧ s.val.length ≤ sumLensAll words := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true), (words.val[0]).val.length ≤ s.val.length ∧ s.val.length ≤ sumLensAll words) := by
  sorry

/-- Whenever len(s) < len(words[0]), the function returns a result r with r = false.
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_5 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hlen : s.val.length < (words.val[0]).val.length) :
    ∃ r, is_prefix_string s words = ok r ∧ r = false := by
  have hlen_eq : Slice.len s = s.val.length := rfl
  have hnlen : ((Slice.len s : Std.Usize) : Nat) ≤ s.val.length := by
    rw [hlen_eq]
  have hwords_lo : 1 ≤ words.val.length := hwords_len_lo
  have hlen0 : ((Slice.len s : Std.Usize) : Nat) <
      ((words.val[0]'(by omega)).val.length) := by
    rw [hlen_eq]; exact hlen
  have hsmall : ((Slice.len s : Std.Usize) : Nat) ≤ 1000 := by
    rw [hlen_eq]; exact hs_len_hi
  have hmain := Aegis.IsPrefixString.outer_loop_false s words (Slice.len s)
    hnlen hwords_lo hlen0 hsmall
  refine ⟨false, ?_, rfl⟩
  show Aegis.IsPrefixString.is_prefix_string_loop0 s words (Slice.len s) 0#usize 0#usize false false = ok false
  exact hmain

theorem spec_5_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hlen : s.val.length < (words.val[0]).val.length), ∃ r, is_prefix_string s words = ok r ∧ r = false) := by
  sorry

/-- Whenever s equals words[0] as byte sequences (len(s) = len(words[0]) and s[i] = words[0][i] for every i with 0 <= i < len(s)), the function returns a result r with r = true.
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_6 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (heq : s.val = (words.val[0]).val) :
    ∃ r, is_prefix_string s words = ok r ∧ r = true := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (heq : s.val = (words.val[0]).val), ∃ r, is_prefix_string s words = ok r ∧ r = true) := by
  sorry

/-- Whenever len(s) > sum_{i=0}^{len(words)-1} len(words[i]), the function returns a result r with r = false.
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_7 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hlen : sumLensAll words < s.val.length) :
    ∃ r, is_prefix_string s words = ok r ∧ r = false := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hlen : sumLensAll words < s.val.length), ∃ r, is_prefix_string s words = ok r ∧ r = false) := by
  sorry

/-- Whenever s equals the byte-sequence concatenation of all words words[0], words[1], ..., words[len(words)-1], the function returns a result r with r = true.
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_8 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (heq : s.val = concatAll words) :
    ∃ r, is_prefix_string s words = ok r ∧ r = true := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (heq : s.val = concatAll words), ∃ r, is_prefix_string s words = ok r ∧ r = true) := by
  sorry

/-- Whenever len(s) = len(words[0]) and s is not equal to words[0] as byte sequences, the function returns a result r with r = false.
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_9 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hlen : s.val.length = (words.val[0]).val.length)
    (hne : s.val ≠ (words.val[0]).val) :
    ∃ r, is_prefix_string s words = ok r ∧ r = false := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hlen : s.val.length = (words.val[0]).val.length)
    (hne : s.val ≠ (words.val[0]).val), ∃ r, is_prefix_string s words = ok r ∧ r = false) := by
  sorry

/-- Whenever the function returns a result r with r = true, s is a prefix of the concatenation of all words: i.e., len(s) <= sum_{i=0}^{len(words)-1} len(words[i]) and for every j with 0 <= j < len(s), the j-th byte of s equals the j-th byte of the concatenation of words[0], words[1], ..., words[len(words)-1].
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_10 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true) :
    s.val.length ≤ sumLensAll words ∧
      ∀ (j : Nat), j < s.val.length → s.val[j]! = (concatAll words)[j]! := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true), s.val.length ≤ sumLensAll words ∧
      ∀ (j : Nat), j < s.val.length → s.val[j]! = (concatAll words)[j]!) := by
  sorry

/-- Whenever the function returns a result r with r = true and s is not equal to words[0] as byte sequences (which forces len(words) >= 2 and len(s) > len(words[0])), let t be the suffix of s obtained by deleting its first len(words[0]) bytes: len(t) = len(s) - len(words[0]) and t[j] = s[len(words[0]) + j] for every j with 0 <= j < len(t). Then t is a prefix string of the slice consisting of words[1], words[2], ..., words[len(words)-1], i.e. there exists an integer m with 1 <= m <= len(words)-1 such that t equals the byte-sequence concatenation of words[1], words[2], ..., words[m].
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_11 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true)
    (hne : s.val ≠ (words.val[0]).val) :
    ∃ m, 1 ≤ m ∧ m ≤ words.val.length - 1 ∧
      s.val.drop (words.val[0]).val.length = concatFrom words 1 m := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true)
    (hne : s.val ≠ (words.val[0]).val), ∃ m, 1 ≤ m ∧ m ≤ words.val.length - 1 ∧
      s.val.drop (words.val[0]).val.length = concatFrom words 1 m) := by
  sorry

/-- Whenever the function returns a result r with r = true, there exists exactly one integer k with 1 <= k <= len(words) such that s equals the byte-sequence concatenation of words[0], words[1], ..., words[k-1].
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_12 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true) :
    ∃! k, 1 ≤ k ∧ k ≤ words.val.length ∧ s.val = concatPrefix words k := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true), ∃! k, 1 ≤ k ∧ k ≤ words.val.length ∧ s.val = concatPrefix words k) := by
  sorry

/-- Whenever the function returns a result r with r = true, the byte sequence s begins with words[0]: len(words[0]) <= len(s) and for every i with 0 <= i < len(words[0]), s[i] = words[0][i]. Equivalently, if len(s) < len(words[0]) or s[i] != words[0][i] for some 0 <= i < len(words[0]), then r = false.
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_13 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true) :
    (words.val[0]).val.length ≤ s.val.length ∧
      ∀ (i : Nat), i < (words.val[0]).val.length → s.val[i]! = (words.val[0]).val[i]! := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true), (words.val[0]).val.length ≤ s.val.length ∧
      ∀ (i : Nat), i < (words.val[0]).val.length → s.val[i]! = (words.val[0]).val[i]!) := by
  sorry

/-- Whenever the function returns a result r with r = false, for every integer k with 1 <= k <= len(words), s is not equal to the byte-sequence concatenation of words[0], words[1], ..., words[k-1].
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_14 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok false) :
    ∀ k, 1 ≤ k → k ≤ words.val.length → s.val ≠ concatPrefix words k := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok false), ∀ k, 1 ≤ k → k ≤ words.val.length → s.val ≠ concatPrefix words k) := by
  sorry

end AegisSpec.IsPrefixString
