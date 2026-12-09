import Aegis.IsPrefixString.Code.Funs

/-
Proof of `spec_9` (check-if-string-is-a-prefix-of-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsPrefixString.Code.LoopUnfold

/-!
# Unfolding lemmas for the `is_prefix_string` loops

Helper lemmas used to prove the specifications of `is_prefix_string`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.IsPrefixString

/-- Extensionality for two lists of equal length: if all entries agree they
are equal. -/
theorem list_ext_getElem {α : Type} {xs ys : List α} (hlen : xs.length = ys.length)
    (h : ∀ (i : Nat) (hi : i < xs.length) (hi2 : i < ys.length),
      xs[i]'hi = ys[i]'hi2) : xs = ys :=
  List.ext_getElem hlen h

/-- One unfolding step of the `loop` tactic used in `is_prefix_string_loop0_loop0`
and `is_prefix_string_loop0`. -/
theorem aeneas_loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (body x >>= fun r => match r with
        | cont x' => Aeneas.Std.loop body x'
        | done x => ok x) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- Reduction of the slice index operation for a valid `Usize` index. -/
theorem idx_usize_eq {τ : Type} (s : Slice τ) (pos : Usize) (h : (pos:Nat) < s.val.length) :
    Slice.index_usize s pos = ok (s.val[(pos:Nat)]) := by
  unfold Aeneas.Std.Slice.index_usize
  have hs : s[pos]? = some (s.val[(pos:Nat)]) := by
    show s.val[(pos:Nat)]? = some (s.val[(pos:Nat)])
    rw [getElem?_pos s.val (pos:Nat) h]
  rw [hs]

/-- Reduction of the vector index operation used in the inner loop. -/
theorem vec_index_eq (w : alloc.vec.Vec U8) (j : Usize) (h : (j:Nat) < w.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) w j
      = ok (w.val[(j:Nat)]) := by
  show w.slice.index_usize j = ok (w.val[(j:Nat)])
  exact idx_usize_eq w.slice j h

/-- Reduction of the `pos + 1` Usize addition in the inner loop. -/
theorem usize_add_one (pos : Usize) (h : (pos:Nat) + 1 < 2^UScalarTy.Usize.numBits) :
    (pos + 1#usize : Result Usize) = ok ⟨(pos:Nat)+1, h⟩ := by
  show UScalar.add pos (UScalar.ofNat 1 _ : UScalar UScalarTy.Usize) = _
  show UScalar.tryMk UScalarTy.Usize ((pos:Nat) + 1) = _
  unfold UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  rw [dif_pos (by simp [decide_eq_true_eq]; exact h)]
  rfl

/-- One iteration of the inner loop when the current bytes match:
the loop at `(pos, j, false)` equals the loop at `(pos', j', false)`
where `pos'.val = pos.val + 1` and `j'.val = j.val + 1`. -/
theorem inner_step_eq (s : Slice U8) (n : Usize) (w : alloc.vec.Vec U8) (wlen : Usize)
    (pos pos' j j' : Usize)
    (hposv : pos'.val = pos.val + 1) (hjv : j'.val = j.val + 1)
    (hjw : j < wlen) (hpn : pos < n)
    (hb1 : (pos:Nat) < s.val.length) (hb2 : (j:Nat) < w.val.length)
    (hmatch : s.val[(pos:Nat)]'hb1 = w.val[(j:Nat)]'hb2)
    (hnbd : n.val < 2^UScalarTy.Usize.numBits)
    (hwlenbd : wlen.val < 2^UScalarTy.Usize.numBits) :
    is_prefix_string_loop0_loop0 s n pos w wlen j false
      = is_prefix_string_loop0_loop0 s n pos' w wlen j' false := by
  have hposbd : (pos:Nat) + 1 < 2^UScalarTy.Usize.numBits := by
    have : (pos:Nat) < n.val := hpn
    omega
  have hjbd : (j:Nat) + 1 < 2^UScalarTy.Usize.numBits := by
    have : (j:Nat) < wlen.val := hjw
    omega
  have hpe : pos' = (⟨(pos:Nat)+1, hposbd⟩ : Usize) :=
    UScalar.val_eq_imp_iff.mpr hposv
  have hje : j' = (⟨(j:Nat)+1, hjbd⟩ : Usize) :=
    UScalar.val_eq_imp_iff.mpr hjv
  subst hpe hje
  unfold is_prefix_string_loop0_loop0
  rw [aeneas_loop_step]
  dsimp only
  have hbody : is_prefix_string_loop0_loop0.body s n w wlen pos j false
      = ok (cont ((⟨(pos:Nat)+1, hposbd⟩ : Usize), (⟨(j:Nat)+1, hjbd⟩ : Usize), false)) := by
    unfold is_prefix_string_loop0_loop0.body
    simp only [hjw, Bool.false_eq_true, ite_false, ite_true]
    rw [if_neg (not_le.mpr hpn),
        show Slice.index_usize s pos = ok (s.val[(pos:Nat)]) from idx_usize_eq s pos hb1,
        show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) w j
          = ok (w.val[(j:Nat)]) from vec_index_eq w j hb2]
    simp only [bind_ok]
    rw [if_neg (by simpa using not_not.mpr hmatch)]
    rw [show (pos + 1#usize : Result Usize) = ok ⟨(pos:Nat)+1, hposbd⟩
          from usize_add_one pos hposbd,
        show (j + 1#usize : Result Usize) = ok ⟨(j:Nat)+1, hjbd⟩
          from usize_add_one j hjbd]
    simp only [bind_ok]
  rw [hbody, bind_tc_ok]

/-- Base case: if the current bytes differ, the loop returns `ok(pos, true)`. -/
theorem inner_base (s : Slice U8) (n : Usize) (w : alloc.vec.Vec U8) (wlen : Usize)
    (pos : Usize) (j : Usize)
    (hjw : j < wlen) (hpn : pos < n)
    (hb1 : (pos:Nat) < s.val.length) (hb2 : (j:Nat) < w.val.length)
    (hne : s.val[(pos:Nat)]'hb1 ≠ w.val[(j:Nat)]'hb2) :
    is_prefix_string_loop0_loop0 s n pos w wlen j false = ok (pos, true) := by
  have hb1' : is_prefix_string_loop0_loop0.body s n w wlen pos j false
      = ok (cont (pos, j, true)) := by
    unfold is_prefix_string_loop0_loop0.body
    simp only [hjw, Bool.false_eq_true, ite_false, ite_true]
    rw [if_neg (not_le.mpr hpn),
        show Slice.index_usize s pos = ok (s.val[(pos:Nat)]) from idx_usize_eq s pos hb1,
        show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) w j
          = ok (w.val[(j:Nat)]) from vec_index_eq w j hb2]
    simp only [bind_ok]
    rw [if_pos (by simpa using hne)]
  have hb2' : is_prefix_string_loop0_loop0.body s n w wlen pos j true
      = ok (done (pos, true)) := by
    unfold is_prefix_string_loop0_loop0.body
    simp only [hjw, if_true]
  unfold is_prefix_string_loop0_loop0
  rw [aeneas_loop_step]
  dsimp only
  rw [hb1', bind_tc_ok]
  show is_prefix_string_loop0_loop0 s n pos w wlen j true = ok (pos, true)
  unfold is_prefix_string_loop0_loop0
  rw [aeneas_loop_step]
  dsimp only
  rw [hb2', bind_tc_ok]

/-- If a differing byte occurs at offset `t` (within range), the loop returns
`ok(p, true)` for some position p. -/
theorem inner_returns_true (s : Slice U8) (n : Usize) (w : alloc.vec.Vec U8) (wlen : Usize)
    (hn : n.val ≤ s.val.length) (hwlen : wlen.val = w.val.length)
    (hnbd : n.val < 2^UScalarTy.Usize.numBits)
    (hwlenbd : wlen.val < 2^UScalarTy.Usize.numBits) :
    ∀ (t : Nat) (pos j : Usize),
      (j.val + t < wlen.val) → (pos.val + t < n.val) →
      (∀ hps : (pos.val + t) < s.val.length, ∀ hjw : (j.val + t) < w.val.length,
        s.val[(pos.val + t)]'hps ≠ w.val[(j.val + t)]'hjw) →
      ∃ p : Usize, is_prefix_string_loop0_loop0 s n pos w wlen j false = ok (p, true) := by
  intro t
  induction t with
  | zero =>
    intro pos j hjw hposn hdiff
    have hb1 : (pos:Nat) < s.val.length := lt_of_lt_of_le hposn hn
    have hb2 : (j:Nat) < w.val.length := hwlen ▸ hjw
    have hbd : s.val[(pos:Nat)]'hb1 ≠ w.val[(j:Nat)]'hb2 := hdiff hb1 hb2
    exact ⟨pos, inner_base s n w wlen pos j hjw hposn hb1 hb2 hbd⟩
  | succ t ih =>
    intro pos j hjw hposn hdiff
    have hb1_0 : (pos:Nat) < s.val.length := by have := hposn; omega
    have hb2_0 : (j:Nat) < w.val.length := by have := hjw; rw [← hwlen]; omega
    have hjw_lt : j < wlen := by show j.val < wlen.val; omega
    have hpn_lt : pos < n := by show pos.val < n.val; omega
    by_cases heq0 : s.val[(pos:Nat)]'hb1_0 = w.val[(j:Nat)]'hb2_0
    · have hposbd : (pos:Nat) + 1 < 2^UScalarTy.Usize.numBits := by omega
      have hjbd : (j:Nat) + 1 < 2^UScalarTy.Usize.numBits := by omega
      set pos' : Usize := ⟨(pos:Nat)+1, hposbd⟩ with hpos'def
      set j' : Usize := ⟨(j:Nat)+1, hjbd⟩ with hj'def
      have hpos'v : pos'.val = pos.val + 1 := rfl
      have hj'v : j'.val = j.val + 1 := rfl
      have hstep := inner_step_eq s n w wlen pos pos' j j' hpos'v hj'v hjw_lt hpn_lt
        hb1_0 hb2_0 heq0 hnbd hwlenbd
      have hjw_rec : j'.val + t < wlen.val := by rw [hj'v]; omega
      have hposn_rec : pos'.val + t < n.val := by rw [hpos'v]; omega
      have hdiff_rec : ∀ hps : (pos'.val + t) < s.val.length,
          ∀ hjw2 : (j'.val + t) < w.val.length,
          s.val[(pos'.val + t)]'hps ≠ w.val[(j'.val + t)]'hjw2 := by
        intro hps hjw2
        have hps' : (pos.val + (t+1)) < s.val.length := by rw [hpos'v] at hps; omega
        have hjw2' : (j.val + (t+1)) < w.val.length := by rw [hj'v] at hjw2; omega
        have key := hdiff hps' hjw2'
        have he1 : pos'.val + t = pos.val + (t+1) := by rw [hpos'v]; omega
        have he2 : j'.val + t = j.val + (t+1) := by rw [hj'v]; omega
        have hse : s.val[(pos'.val + t)]'hps = s.val[(pos.val + (t+1))]'hps' := by
          congr 1
        have hwe : w.val[(j'.val + t)]'hjw2 = w.val[(j.val + (t+1))]'hjw2' := by
          congr 1
        rw [hse, hwe]
        exact key
      obtain ⟨p, hp⟩ := ih pos' j' hjw_rec hposn_rec hdiff_rec
      refine ⟨p, ?_⟩
      rw [hstep]
      exact hp
    · exact ⟨pos, inner_base s n w wlen pos j hjw_lt hpn_lt hb1_0 hb2_0 heq0⟩

/-- The outer loop, given that the inner loop (always started at (0,0,false))
returns `ok(p, true)`, terminates with `ok false`. -/
theorem outer_returns_false (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (n : Usize) (hnbd : n.val < 2^UScalarTy.Usize.numBits)
    (hwlenbd : (Slice.len words).val < 2^UScalarTy.Usize.numBits)
    (hi0 : (0:Nat) < words.val.length)
    (hinner : ∃ p : Usize,
      is_prefix_string_loop0_loop0 s n (0#usize) (words.val[0])
        (alloc.vec.Vec.len (words.val[0])) 0#usize false = ok (p, true)) :
    is_prefix_string_loop0 s words n 0#usize 0#usize false false = ok false := by
  set w := words.val[0] with hw_def
  have hwlen : (alloc.vec.Vec.len w) = (words.val[0]).val.length := rfl
  have hidx0 : Slice.index_usize words (0#usize) = ok w := by
    have h0 : ((0#usize : Usize)).val < words.val.length := by
      show (0 : Nat) < words.val.length; exact hi0
    have := idx_usize_eq words (0#usize) h0
    simpa [hw_def] using this
  unfold is_prefix_string_loop0
  rw [aeneas_loop_step]
  dsimp only
  obtain ⟨p, hp⟩ := hinner
  have h0lt : (0#usize : Usize) < Slice.len words := by
    show (0#usize : Usize).val < words.val.length
    simp only [show ((0#usize : Usize).val) = 0 from rfl]
    exact hi0
  have hbody : is_prefix_string_loop0.body s words n 0#usize 0#usize false false
      = ok (cont (p, (0#usize : Usize), false, true)) := by
    unfold is_prefix_string_loop0.body
    rw [if_pos h0lt]
    rw [if_neg (by simp)]
    rw [hidx0]
    simp only [bind_ok]
    rw [hp]
    simp only [bind_ok]
    rfl
  rw [hbody, bind_tc_ok]
  unfold Aeneas.Std.loop
  dsimp only
  have hbody2 : is_prefix_string_loop0.body s words n p (0#usize) false true
      = ok (done false) := by
    unfold is_prefix_string_loop0.body
    rw [if_pos h0lt]
    rw [if_pos rfl]
  rw [hbody2, bind_ok]

end -- Aegis.IsPrefixString.Code.LoopUnfold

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
  sorry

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
  -- there is a differing byte at some offset k < len(s)
  have hex : ¬ (∀ (i : Nat) (hi : i < s.val.length) (hi2 : i < (words.val[0]).val.length),
      s.val[i]'hi = (words.val[0]).val[i]'hi2) := by
    intro hall
    apply hne
    exact list_ext_getElem hlen (fun i hi hi2 => hall i hi hi2)
  push_neg at hex
  obtain ⟨k, hk_lt, hk_ne_lt, hk_ne⟩ := hex
  -- length facts
  have hnval : (Slice.len s).val = s.val.length := rfl
  have hwlenval : (alloc.vec.Vec.len (words.val[0])).val = (words.val[0]).val.length := rfl
  -- bounds
  have hnbd : (Slice.len s).val < 2^UScalarTy.Usize.numBits := UScalar.hmax _
  have hwlenbd : (Slice.len words).val < 2^UScalarTy.Usize.numBits := UScalar.hmax _
  have hwlenbd0 : (alloc.vec.Vec.len (words.val[0])).val < 2^UScalarTy.Usize.numBits :=
    UScalar.hmax _
  have hi0 : (0:Nat) < words.val.length := hwords_len_lo
  -- apply the inner-loop lemma at offset k
  have hinner : ∃ p : Usize,
      Aegis.IsPrefixString.is_prefix_string_loop0_loop0 s (Slice.len s) (0#usize)
        (words.val[0])
        (alloc.vec.Vec.len (words.val[0])) 0#usize false = ok (p, true) := by
    apply inner_returns_true s (Slice.len s) (words.val[0])
      (alloc.vec.Vec.len (words.val[0]))
      (le_of_eq hnval) (by rw [hwlenval]) hnbd hwlenbd0 k (0#usize) (0#usize)
    · have h0 : (0#usize).val = 0 := rfl
      rw [h0, hwlenval, ← hlen]
      omega
    · have h0 : (0#usize).val = 0 := rfl
      rw [h0, hnval]
      omega
    · intro hps hjw
      have h0 : (0#usize).val = 0 := rfl
      simp only [h0, Nat.zero_add]
      exact hk_ne
  -- the outer loop returns false
  have houter := outer_returns_false s words (Slice.len s) hnbd hwlenbd hi0 hinner
  refine ⟨false, ?_, rfl⟩
  show Aegis.IsPrefixString.is_prefix_string_loop0 s words (Slice.len s) 0#usize 0#usize
    false false = ok false
  exact houter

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
