import Aegis.IsPrefixString.Code.Funs

/-
Proof of `spec_6` (check-if-string-is-a-prefix-of-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Specs.InnerChar

/-!
# Characterization of the prefix-string loops

We give a fuel-based simulation of the two loops used in
`Aegis.IsPrefixString.is_prefix_string` and prove that they compute the
expected results.  These are used to verify the specification lemmas.
-/

open Aeneas Aeneas.Std Result
open Aegis.IsPrefixString

namespace AegisSpec.InnerChar

/-- Generic one-step unfolding of a `loop`. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (init : α) :
    Aeneas.Std.loop body init =
      Std.bind (body init) (fun r => match r with
        | ControlFlow.cont a => Aeneas.Std.loop body a
        | ControlFlow.done y => ok y) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-! ## Index helpers -/

theorem slice_index_usize_inrange {α : Type} (s : Slice α) (pos : Usize)
    (h : (pos : ℕ) < s.val.length) :
    Slice.index_usize s pos = ok s.val[(pos : ℕ)] := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq, getElem?_pos]

theorem vec_index_inrange (w : alloc.vec.Vec U8) (j : Usize) (h : (j : ℕ) < w.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) w j
      = ok w.val[(j : ℕ)] := by
  show (w.slice).index_usize j = _
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq]
  have hlen : (w.slice).val.length = w.val.length := rfl
  have hr : (w.slice).val[(j : ℕ)]? = some (w.slice).val[(j : ℕ)] :=
    getElem?_pos (w.slice).val (j : ℕ) (by rw [hlen]; exact h)
  rw [hr]
  rfl

/-! ## Inner loop trace -/

/-- Value of the `Usize` successor `x + 1` when no overflow occurs. -/
theorem uscalar_add_one (x : Usize) (h : x.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    UScalar.add x (UScalar.ofNat 1 (by decide))
      = ok (UScalar.ofNat (x.val + 1) h) := by
  have hb1 : (1:ℕ) ≤ UScalar.cMax UScalarTy.Usize := by decide
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  have h1 : (UScalar.ofNat 1 hb1).val = 1 :=
    UScalar.ofNatCore_val_eq (UScalar.bound_suffices UScalarTy.Usize 1 hb1)
  have hcb : UScalar.check_bounds UScalarTy.Usize (x.val + (UScalar.ofNat 1 hb1).val) = true := by
    unfold UScalar.check_bounds
    rw [h1]
    show decide (x.val + 1 < 2 ^ UScalarTy.Usize.numBits) = true
    rw [decide_eq_true_eq]
    have hcm : UScalar.cMax UScalarTy.Usize < 2 ^ UScalarTy.Usize.numBits :=
      UScalar.bound_suffices UScalarTy.Usize _ (le_refl _)
    omega
  simp only [hcb, _root_.dite_true]
  show ok (UScalar.ofNatCore (x.val + 1) _) = ok (UScalar.ofNat (x.val + 1) h)
  rfl

/-- One-step unfolding of the inner loop, exposing the body's control flow. -/
theorem inner_loop_step (s : Slice U8) (n : Usize) (w : alloc.vec.Vec U8) (wlen : Usize)
    (k : Usize) (mm : Bool) :
    is_prefix_string_loop0_loop0 s n k w wlen k mm =
      Std.bind (is_prefix_string_loop0_loop0.body s n w wlen k k mm)
        (fun r => match r with
          | ControlFlow.cont a => is_prefix_string_loop0_loop0 s n a.1 w wlen a.2.1 a.2.2
          | ControlFlow.done y => ok y) := by
  show Aeneas.Std.loop
      (fun (pos1, j1, mismatch1) => is_prefix_string_loop0_loop0.body s n w wlen pos1 j1 mismatch1)
      (k, k, mm) = _
  rw [loop_step
    (fun x => match x with
      | (pos1, j1, mismatch1) => is_prefix_string_loop0_loop0.body s n w wlen pos1 j1 mismatch1)
    (k, k, mm)]
  dsimp only
  unfold is_prefix_string_loop0_loop0
  congr 2
  funext r
  cases r with
  | cont a => rfl
  | done y => rfl

/-- Termination case: when `j = k ≥ wlen`, the loop returns `(k, mm)`. -/
theorem inner_loop_term (s : Slice U8) (n : Usize) (w : alloc.vec.Vec U8) (wlen : Usize)
    (k : Usize) (hk : wlen.val ≤ k.val) (mm : Bool) :
    is_prefix_string_loop0_loop0 s n k w wlen k mm = ok (k, mm) := by
  rw [inner_loop_step]
  unfold is_prefix_string_loop0_loop0.body
  have hkw : ¬ (k < wlen) := by
    rw [UScalar.lt_equiv]; omega
  rw [if_neg hkw]
  simp

/-- The explicit `Usize` successor term used in the body. -/
def uskSucc (k : Usize) (h : k.val + 1 ≤ UScalar.cMax UScalarTy.Usize) : Usize :=
  UScalar.ofNat (k.val + 1) h

theorem uskSucc_val (k : Usize) (h : k.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    (uskSucc k h).val = k.val + 1 := rfl

/-- The body's `pos + 1#usize` reduces to the explicit successor term. -/
theorem uscalar_add_one_eq (k : Usize) (h : k.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    UScalar.add k (UScalar.ofNat 1 (by decide)) = ok (uskSucc k h) := by
  rw [uscalar_add_one k h]
  rfl

/-- Continuing case: one comparison step when `k < wlen`, `k < n`, and the
bytes agree.  The successor state is `uskSucc k h` with value `k.val + 1`. -/
theorem inner_loop_step_body (s : Slice U8) (n : Usize) (w : alloc.vec.Vec U8) (wlen : Usize)
    (k : Usize) (h : k.val + 1 ≤ UScalar.cMax UScalarTy.Usize)
    (hkw : k.val < wlen.val) (hkn : k.val < s.val.length) (hsn : s.val.length = n.val)
    (hwl : wlen.val = w.val.length)
    (hbyte : s.val[k.val] = w.val[k.val]) :
    is_prefix_string_loop0_loop0 s n k w wlen k false =
      is_prefix_string_loop0_loop0 s n (uskSucc k h) w wlen (uskSucc k h) false := by
  rw [inner_loop_step]
  unfold is_prefix_string_loop0_loop0.body
  have h1 : (k < wlen) := by rw [UScalar.lt_equiv]; exact hkw
  have hkn' : k.val < n.val := by rw [← hsn]; exact hkn
  have h2 : ¬ (k ≥ n) := by
    simp only [ge_iff_le, UScalar.le_equiv]; omega
  rw [if_pos h1, if_neg (by decide : ¬ (false = true)), if_neg h2]
  -- now the comparison branch
  have hi : Slice.index_usize s k = ok s.val[k.val] :=
    slice_index_usize_inrange s k hkn
  have hi1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) w k
      = ok w.val[k.val] := vec_index_inrange w k (by rw [← hwl]; exact hkw)
  rw [hi, hi1]
  have hne : (s.val[k.val] != w.val[k.val]) = false := by
    rw [hbyte]; simp
  -- the else branch: reduce binds, the comparison, and the successors
  simp only [Std.pure_bind]
  rw [hne]
  simp only [Bool.false_eq_true, if_false]
  rw [show (k + 1#usize : Result (UScalar UScalarTy.Usize))
      = ok (uskSucc k h) from uscalar_add_one_eq k h]
  simp only [Std.pure_bind]

/-- Specialized trace of the inner loop: when `s.val = w.val` and we compare
`s` against `w` starting at equal positions with no mismatch, the loop
terminates with result `(wlen, false)`. -/
theorem inner_trace (s : Slice U8) (n : Usize) (w : alloc.vec.Vec U8) (wlen : Usize)
    (hsw : s.val = w.val) (hsn : s.val.length = n.val) (hwl : wlen.val = w.val.length)
    (hn : n.val ≤ UScalar.cMax UScalarTy.Usize)
    (hwn : wlen.val ≤ n.val) :
    ∀ (fuel : Nat) (k : Usize),
      k.val ≤ wlen.val → k.val < n.val → wlen.val ≤ k.val + fuel →
      is_prefix_string_loop0_loop0 s n k w wlen k false = ok (wlen, false) := by
  have key : ∀ (fuel : Nat) (k : Usize),
      k.val ≤ wlen.val → k.val < n.val → wlen.val ≤ k.val + fuel →
      is_prefix_string_loop0_loop0 s n k w wlen k false = ok (wlen, false) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k hk1 hk2 hk3
      have hkeq : k.val = wlen.val := by omega
      have hkv : k = wlen := UScalar.val_eq_imp_iff.mpr (by rw [hkeq])
      rw [hkv]
      exact inner_loop_term s n w wlen wlen (le_refl _) false
    | succ fuel ih =>
      intro k hk1 hk2 hk3
      by_cases hkeq : k.val = wlen.val
      · have hkv : k = wlen := UScalar.val_eq_imp_iff.mpr (by rw [hkeq])
        rw [hkv]
        exact inner_loop_term s n w wlen wlen (le_refl _) false
      · have hklt : k.val < wlen.val := by omega
        have hk'hsn : k.val < s.val.length := by rw [hsn]; exact hk2
        have hsucc_le : k.val + 1 ≤ UScalar.cMax UScalarTy.Usize :=
          Nat.succ_le_of_lt (lt_of_lt_of_le hk2 hn)
        by_cases hlast : k.val + 1 = wlen.val
        · -- next state is wlen, terminate
          have hkv : uskSucc k hsucc_le = wlen :=
            UScalar.val_eq_imp_iff.mpr (by rw [uskSucc_val, hlast])
          rw [inner_loop_step_body s n w wlen k hsucc_le hklt hk'hsn hsn hwl
            (by simp only [hsw]), hkv]
          exact inner_loop_term s n w wlen wlen (le_refl _) false
        · -- recurse; here (uskSucc).val < wlen.val ≤ n.val
          have hk'lt : (uskSucc k hsucc_le).val < n.val := by
            rw [uskSucc_val]; omega
          rw [inner_loop_step_body s n w wlen k hsucc_le hklt hk'hsn hsn hwl
            (by simp only [hsw])]
          apply ih (uskSucc k hsucc_le)
          · rw [uskSucc_val]; omega
          · rw [uskSucc_val]; exact hk'lt
          · rw [uskSucc_val]; omega
  exact key

/-! ## Outer loop trace -/

/-- One-step unfolding of the outer loop. -/
theorem outer_loop_step (s : Slice U8) (words : Slice (alloc.vec.Vec U8)) (n : Usize)
    (pos : Usize) (i : Usize) (result : Bool) (finished : Bool) :
    is_prefix_string_loop0 s words n pos i result finished =
      Std.bind (is_prefix_string_loop0.body s words n pos i result finished)
        (fun r => match r with
          | ControlFlow.cont a =>
            is_prefix_string_loop0 s words n a.1 a.2.1 a.2.2.1 a.2.2.2
          | ControlFlow.done y => ok y) := by
  show Aeneas.Std.loop
      (fun (pos1, i1, result1, finished1) =>
        is_prefix_string_loop0.body s words n pos1 i1 result1 finished1)
      (pos, i, result, finished) = _
  rw [loop_step
    (fun x => match x with
      | (pos1, i1, result1, finished1) =>
        is_prefix_string_loop0.body s words n pos1 i1 result1 finished1)
    (pos, i, result, finished)]
  dsimp only
  unfold is_prefix_string_loop0
  congr 2
  funext r
  cases r with
  | cont a => rfl
  | done y => rfl

/-- The outer loop, first iteration: starting from `(pos, 0, result, finished)`
with `pos < n`, one word available, runs the inner loop on `words[0]`. -/
theorem outer_loop_first (s : Slice U8) (words : Slice (alloc.vec.Vec U8)) (n : Usize)
    (pos : Usize) (result : Bool) (finished : Bool)
    (hpos0 : pos = 0#usize)
    (hpos : (0#usize : Usize).val < n.val)
    (hw0 : words.val.length ≥ 1)
    (hn_bound : n.val ≤ UScalar.cMax UScalarTy.Usize)
    (hsn : s.val.length = n.val)
    (hwn : (words.val[0]).val.length = n.val)
    (hfinished : finished = false)
    (hsw : s.val = (words.val[0]).val) :
    is_prefix_string_loop0 s words n pos 0#usize result finished =
      is_prefix_string_loop0 s words n n 0#usize true true := by
  rw [outer_loop_step]
  subst hpos0
  -- words.len = words.val.length ≥ 1, so the first branch fires
  have hwlen : words.len = words.val.length := rfl
  have hzval : (0#usize : Usize).val = 0 := rfl
  have hidx : words.index_usize 0#usize = ok words.val[0] :=
    slice_index_usize_inrange words 0#usize (by rw [hzval, ← hwlen]; omega)
  have hlen_pos : (0#usize < words.len) := by
    rw [UScalar.lt_equiv, hwlen, hzval]; omega
  have hwlen_eq : (words.val[0]).len = n.val := by
    show (words.val[0]).val.length = n.val
    exact hwn
  have hinner : is_prefix_string_loop0_loop0 s n (0#usize) (words.val[0])
      (words.val[0]).len 0#usize false =
      ok ((words.val[0]).len, false) := by
    refine inner_trace s n (words.val[0]) (words.val[0]).len hsw hsn rfl hn_bound
      (by rw [hwlen_eq]) (words.val[0]).len.val (0#usize) ?_ ?_ ?_
    · simp
    · rw [hzval]; exact hpos
    · simp
  have hneq : (words.val[0]).len = n := UScalar.val_eq_imp_iff.mpr hwlen_eq
  -- The outer body computes to `ok (cont (n, 0, true, true))`.
  have hbodyval :
      is_prefix_string_loop0.body s words n (0#usize) (0#usize) result finished
      = ok (ControlFlow.cont (n, 0#usize, true, true) :
        ControlFlow (Usize × Usize × Bool × Bool) Bool) := by
    unfold is_prefix_string_loop0.body
    rw [hidx, if_pos hlen_pos, if_neg (by rw [hfinished]; decide)]
    simp only [Std.pure_bind]
    show (do
        let (pos1, mismatch) ← is_prefix_string_loop0_loop0 s n 0#usize (words.val[0])
          (words.val[0]).len 0#usize false
        if mismatch = true then ok (ControlFlow.cont (pos1, 0#usize, result, true))
          else if pos1 = n then ok (ControlFlow.cont (pos1, 0#usize, true, true))
          else do let i2 ← 0#usize + 1#usize
                  ok (ControlFlow.cont (pos1, i2, result, finished)))
        = ok (ControlFlow.cont (n, 0#usize, true, true) :
          ControlFlow (Usize × Usize × Bool × Bool) Bool)
    rw [hinner]
    simp only [Std.pure_bind]
    show (if (false : Bool) = true then _ else if (words.val[0]).len = n then _ else _) = _
    rw [if_neg (by decide : ¬ ((false : Bool) = true)), if_pos hneq, hneq]
  rw [hbodyval, Std.pure_bind]

/-- The maximum value of a `Usize` is at least 1000 (in fact `2^64 - 1`). -/
theorem cMax_Usize_ge : (1000 : ℕ) ≤ UScalar.cMax UScalarTy.Usize := by decide

end AegisSpec.InnerChar

end -- Specs.InnerChar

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
  refine ⟨true, ?_, rfl⟩
  -- Abbreviate n := Slice.len s.
  set n := Slice.len s with hn_def
  -- n.val = s.val.length
  have hsn : s.val.length = n.val := rfl
  -- n.val ≥ 1 (so 0 < n) and n.val ≤ cMax.
  have hn_bound : n.val ≤ UScalar.cMax UScalarTy.Usize := by
    have : n.val ≤ 1000 := by rw [← hsn]; exact hs_len_hi
    have := AegisSpec.InnerChar.cMax_Usize_ge
    omega
  -- words[0] has length n.
  have hwn : (words.val[0]).val.length = n.val := by
    rw [← heq]; exact hsn.symm
  -- 0 < n.val
  have hpos : (0#usize : Usize).val < n.val := by
    have : (0#usize : Usize).val = 0 := rfl
    rw [this]; omega
  -- First outer iteration.
  show Aegis.IsPrefixString.is_prefix_string_loop0 s words n 0#usize 0#usize false false
    = ok true
  rw [AegisSpec.InnerChar.outer_loop_first s words n 0#usize false false rfl hpos
    (by omega) hn_bound hsn hwn rfl heq]
  -- Now the state is (pos=n, i=0, result=true, finished=true); one more step.
  rw [AegisSpec.InnerChar.outer_loop_step]
  unfold Aegis.IsPrefixString.is_prefix_string_loop0.body
  have hwlen : words.len = words.val.length := rfl
  have hzval : (0#usize : Usize).val = 0 := rfl
  have hidx : words.index_usize 0#usize = ok words.val[0] :=
    AegisSpec.InnerChar.slice_index_usize_inrange words 0#usize (by rw [hzval, ← hwlen]; omega)
  have hlen_pos : (0#usize < words.len) := by
    rw [UScalar.lt_equiv, hwlen, hzval]; omega
  rw [hidx, if_pos hlen_pos, if_pos (by rw [show (true = true) from rfl])]
  simp only [Std.pure_bind]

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
