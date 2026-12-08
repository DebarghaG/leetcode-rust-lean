import Aegis.IsPrefixString.Code.Funs

/-
Proof of `spec_7` (check-if-string-is-a-prefix-of-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsPrefixString.PrefixStringAux

/-!
Helper lemmas for the specification of `is_prefix_string`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.IsPrefixString

namespace Aegis.IsPrefixString.Dev

/-- The Usize value `1`. -/
def oneU : Usize := 1#usize

theorem oneU_val : oneU.val = 1 := by decide

/-- One-step unfolding of the inner loop. -/
theorem inner_step (s : Slice U8) (n : Usize) (pos : Usize) (w : alloc.vec.Vec U8)
    (wlen j : Usize) (mismatch : Bool) :
    is_prefix_string_loop0_loop0 s n pos w wlen j mismatch =
      (do let r ← is_prefix_string_loop0_loop0.body s n w wlen pos j mismatch
          match r with
            | cont x => is_prefix_string_loop0_loop0 s n x.1 w wlen x.2.1 x.2.2
            | done x => ok x) := by
  show loop _ _ = _
  unfold loop is_prefix_string_loop0_loop0
  dsimp only
  congr 1
  funext r
  cases r <;> rfl

/-- Usize addition stays in bounds and computes componentwise. -/
theorem usize_add_eq (a b : Usize) (hab : a.val + b.val < 2 ^ UScalarTy.Usize.numBits) :
    a + b = ok ⟨a.val + b.val, hab⟩ := by
  show UScalar.add a b = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  simp only [UScalar.check_bounds, decide_eq_true_eq]
  rw [dif_pos hab]
  rfl

/-- If `mismatch` is true the loop immediately returns `(pos, true)`. -/
theorem inner_mismatch_true (s : Slice U8) (n : Usize) (pos : Usize) (w : alloc.vec.Vec U8)
    (wlen j : Usize) :
    is_prefix_string_loop0_loop0 s n pos w wlen j true = ok (pos, true) := by
  rw [inner_step]
  unfold is_prefix_string_loop0_loop0.body
  by_cases hjw : j < wlen
  · simp only [hjw, eq_true, if_true, if_false, ite_eq_left]
    simp
  · simp only [hjw, if_false]
    simp

/-- Value of `Slice.index_usize` when the index is in bounds. -/
theorem index_usize_slice_eq {α} (s : Slice α) (pos : Usize) (h : pos.val < s.val.length) :
    s.index_usize pos = ok (s.val[pos.val]) := by
  unfold Slice.index_usize
  simp only [show s[pos]? = some (s[pos]) from by simp]
  rfl

/-- Value of `alloc.vec.Vec.index_usize` when the index is in bounds. -/
theorem index_usize_vec_eq (w : alloc.vec.Vec U8) (j : Usize) (h : j.val < w.val.length) :
    w.index_usize j = ok (w.val[j.val]) := by
  unfold alloc.vec.Vec.index_usize
  simp only [show w[j.val]? = some (w[j.val]) from by simp]
  rfl

/-- The inner loop terminates and returns a position `pos1` with
    `pos1.val ≤ pos.val + (wlen.val - j.val)` (it never advances `pos` beyond matching
    all remaining bytes). -/
theorem inner_bound (s : Slice U8) (n : Usize) (w : alloc.vec.Vec U8) (wlen : Usize)
    (hn : n.val ≤ s.val.length) (hwlen : wlen.val ≤ w.val.length)
    (hnb : n.val < 2 ^ UScalarTy.Usize.numBits)
    (hwb : wlen.val < 2 ^ UScalarTy.Usize.numBits) :
    ∀ (k : Nat) (j : Usize) (hj : wlen.val - j.val ≤ k) (jle : j.val ≤ wlen.val)
      (pos : Usize) (mismatch : Bool),
      ∃ (pos1 : Usize) (m : Bool),
        is_prefix_string_loop0_loop0 s n pos w wlen j mismatch = ok (pos1, m) ∧
          pos1.val ≤ pos.val + (wlen.val - j.val) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j hj jle pos mismatch
    rw [inner_step]
    unfold is_prefix_string_loop0_loop0.body
    by_cases hjw : j.val < wlen.val
    · -- j < wlen
      by_cases hm : mismatch = true
      · -- mismatch true: returns done (pos, mismatch)
        subst hm
        refine ⟨pos, true, ?_, Nat.le_add_right _ _⟩
        simp
      · -- mismatch false
        simp only [hm, if_false]
        rw [if_pos (show j < wlen from hjw)]
        rw [if_neg (by decide : ¬ (false = true))]
        by_cases hpn : pos.val ≥ n.val
        · -- pos ≥ n: returns cont (pos, j, true), then inner_mismatch_true
          rw [if_pos (show pos ≥ n from hpn)]
          refine ⟨pos, true, ?_, Nat.le_add_right _ _⟩
          have := inner_mismatch_true s n pos w wlen j
          simpa using this
        · -- pos < n: byte comparison
          rw [if_neg (show ¬ pos ≥ n from hpn)]
          -- rewrite the two index operations to their in-bounds values
          rw [index_usize_slice_eq s pos (lt_of_lt_of_le (lt_of_not_ge hpn) hn)]
          rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) w j
                = w.index_usize j from alloc.vec.Vec.index_slice_index w j]
          rw [index_usize_vec_eq w j (lt_of_lt_of_le hjw hwlen)]
          -- now the body is: ok (cont ..) bound to match, with the if on bytes
          by_cases hbyte : s.val[pos.val] = w.val[j.val]
          · -- bytes equal: recurse via IH
            have hposlt : pos.val < n.val := lt_of_not_ge hpn
            have hone : (1#usize : Usize).val = 1 := by decide
            have hposbound : pos.val + (1#usize : Usize).val < 2 ^ UScalarTy.Usize.numBits := by
              rw [hone]; omega
            have hjbound : j.val + (1#usize : Usize).val < 2 ^ UScalarTy.Usize.numBits := by
              rw [hone]; omega
            -- the Usize values after incrementing
            let posV : Usize := ⟨pos.val + (1#usize : Usize).val, hposbound⟩
            let jV : Usize := ⟨j.val + (1#usize : Usize).val, hjbound⟩
            have hposadd : pos + (1#usize : Usize) = ok posV :=
              usize_add_eq pos (1#usize) hposbound
            have hjadd : j + (1#usize : Usize) = ok jV :=
              usize_add_eq j (1#usize) hjbound
            rw [hposadd, hjadd]
            -- reduce the inner ok-binds, the if, and the outer match
            simp only [hbyte, eq_false, Bool.false_eq_true, if_false, ne_eq]
            -- now the goal is about the recursion at (posV, jV)
            have hposVval : posV.val = pos.val + 1 := by show pos.val + _ = _; rw [hone]
            have hjVval : jV.val = j.val + 1 := by show j.val + _ = _; rw [hone]
            have hmeasure : wlen.val - jV.val < k := by rw [hjVval]; omega
            have hjVle : jV.val ≤ wlen.val := by rw [hjVval]; omega
            obtain ⟨pos1, m, heq, hbound⟩ :=
              ih (wlen.val - jV.val) hmeasure jV (le_refl _) hjVle posV false
            refine ⟨pos1, m, ?_, ?_⟩
            · simpa using heq
            · -- pos1.val ≤ pos.val + (wlen.val - j.val)
              rw [hposVval] at hbound
              omega
          · -- bytes differ
            -- the if on bytes is false since hbyte fails; returns cont (pos,j,true)
            have hne : ((s.val[pos.val] != w.val[j.val]) = true) := bne_iff_ne.mpr hbyte
            refine ⟨pos, true, ?_, Nat.le_add_right _ _⟩
            have hmm := inner_mismatch_true s n pos w wlen j
            simp only [bind_ok, hne, eq_true, if_true]
            simpa using hmm
    · -- j ≥ wlen: returns done (pos, mismatch)
      refine ⟨pos, mismatch, ?_, Nat.le_add_right _ _⟩
      simp [hjw]

/-- One-step unfolding of the outer loop. -/
theorem outer_step (s : Slice U8) (words : Slice (alloc.vec.Vec U8)) (n : Usize)
    (pos : Usize) (i : Usize) (result finished : Bool) :
    is_prefix_string_loop0 s words n pos i result finished =
      (do let r ← is_prefix_string_loop0.body s words n pos i result finished
          match r with
            | cont x => is_prefix_string_loop0 s words n x.1 x.2.1 x.2.2.1 x.2.2.2
            | done x => ok x) := by
  show loop _ _ = _
  unfold loop is_prefix_string_loop0
  dsimp only
  congr 1
  funext r
  cases r <;> rfl

/-- Prefix-sum of word lengths, matching `sumLensPrefix`. -/
def prefixLens (words : Slice (alloc.vec.Vec U8)) (k : Nat) : Nat :=
  ((words.val.take k).map (fun w => w.val.length)).sum

theorem prefixLens_zero (words : Slice (alloc.vec.Vec U8)) :
    prefixLens words 0 = 0 := by
  simp [prefixLens]

theorem prefixLens_succ (words : Slice (alloc.vec.Vec U8)) (i : Nat)
    (hi : i < words.val.length) :
    prefixLens words (i + 1) = prefixLens words i + (words.val[i]).val.length := by
  simp only [prefixLens]
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]
  simp

theorem prefixLens_mono (words : Slice (alloc.vec.Vec U8)) (i k : Nat)
    (hk : i ≤ k) : prefixLens words i ≤ prefixLens words k := by
  induction k with
  | zero => simp_all
  | succ m ih =>
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · have him : i ≤ m := Nat.lt_succ_iff.mp h
      rcases Nat.lt_or_ge m words.val.length with hmlt | hmge
      · rw [prefixLens_succ words m hmlt]
        have := ih him
        omega
      · -- m ≥ len: take (m+1) = take m = whole list
        have htm : words.val.take (m + 1) = words.val :=
          List.take_of_length_le (by omega)
        have htm2 : words.val.take m = words.val :=
          List.take_of_length_le (by omega)
        have heq : prefixLens words (m + 1) = prefixLens words m := by
          unfold prefixLens; rw [htm, htm2]
        rw [heq]
        have := ih him
        omega
    · have : i = m + 1 := le_antisymm hk h
      subst this; rfl

/-- The outer loop, from a "good" state, terminates with `false`. -/
theorem outer_bound (s : Slice U8) (words : Slice (alloc.vec.Vec U8)) (n : Usize)
    (hn : n.val ≤ s.val.length) (hnb : n.val < 2 ^ UScalarTy.Usize.numBits)
    (hwl : words.val.length < 2 ^ UScalarTy.Usize.numBits)
    (hwb : ∀ i (hi : i < words.val.length),
      (words.val[i]'hi).val.length < 2 ^ UScalarTy.Usize.numBits) :
    ∀ (rem : Nat) (pos : Usize) (i : Usize) (result finished : Bool),
      rem = words.val.length - i.val →
      result = false → finished = false →
      pos.val ≤ prefixLens words i.val →
      prefixLens words words.val.length < n.val →
      is_prefix_string_loop0 s words n pos i result finished = ok false := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro pos i result finished hrem hres hfin hpos hbig
    rw [outer_step]
    unfold is_prefix_string_loop0.body
    by_cases hii : i.val < words.val.length
    · -- i < len(words)
      by_cases hfin' : finished = true
      · -- finished: but hfin says false, contradiction
        rw [hfin'] at hfin; exact absurd hfin (by decide)
      · -- not finished
        rw [if_neg hfin', if_pos (show i < Slice.len words from hii)]
        -- fetch w = words[i]
        rw [index_usize_slice_eq words i hii]
        rw [bind_ok]
        -- wlen = len w (exact term appearing in the body)
        have hwlt : ((words.val[i.val]).len).val < 2 ^ UScalarTy.Usize.numBits := by
          have : ((words.val[i.val]).len).val = (words.val[i.val]).val.length := rfl
          rw [this]; have := hwb i.val hii; exact this
        -- run inner bound; its wlen is the body's own `have wlen := w.len`
        have hwle : ((words.val[i.val]).len).val ≤ (words.val[i.val]).val.length :=
          le_of_eq rfl
        obtain ⟨pos1, m, heq, hbound⟩ :=
          inner_bound s n (words.val[i.val]) (words.val[i.val]).len
            hn hwle hnb hwlt ((words.val[i.val]).len).val 0#usize
            (by simp) (Nat.zero_le _) pos false
        simp only []
        rw [heq]
        -- the destructuring bind of the pair reduces to a plain let; the outer bind
        -- then feeds a match.  Reduce all binds so the ite on `mismatch` surfaces.
        simp only [bind_ok]
        -- now the goal is `let r ← (let (pos1, mismatch) := (pos1, m); ite ...); match r`
        -- Case on `m` to decide the ite, then reduce.
        rcases hm : m with _ | _
        · -- m = false: reduce the pair-let and the decidable ite
          subst hm
          simp
          by_cases hp1 : pos1 = n
          · -- pos1 = n: would require n ≤ total word bytes, contradicting hbig
            exfalso
            have hi1le : i.val + 1 ≤ words.val.length := Nat.succ_le_of_lt hii
            have hsucc := prefixLens_succ words i.val hii
            have hwlen_eq2 : ((words.val[i.val]).len).val = (words.val[i.val]).val.length := rfl
            -- pos1.val ≤ prefixLens words (i+1)
            have hbound1 : pos1.val ≤ prefixLens words (i.val + 1) := by
              rw [hsucc]
              have h0 : ((0#usize : Usize)).val = 0 := by decide
              -- hbound : pos1 ≤ pos + (len.val - (0#usize).val); the subtrahend is 0
              have hsub : (((words.val[i.val]).len).val - (0#usize : Usize).val)
                  = ((words.val[i.val]).len).val := by
                rw [h0]; exact Nat.sub_zero _
              have hlen_eq : ((words.val[i.val]).len).val = (words.val[i.val]).val.length := rfl
              -- rewrite hbound through hsub then hlen_eq
              have hb2 : pos1.val ≤ pos.val + ((words.val[i.val]).len).val := by
                rw [hsub] at hbound; exact hbound
              rw [hlen_eq] at hb2
              exact le_trans hb2 (Nat.add_le_add_right hpos _)
            -- prefixLens words (i+1) ≤ prefixLens words len
            have hmono : prefixLens words (i.val + 1) ≤ prefixLens words words.val.length :=
              prefixLens_mono words (i.val + 1) words.val.length hi1le
            have hposval : pos1.val = n.val := by rw [hp1]
            omega
          · -- recurse
            simp only [if_neg hp1]
            -- INNER_DO = bind (i + 1#usize) (fun i2 => ok (cont ...))
            -- reduce that inner bind
            have hone : (1#usize : Usize).val = 1 := by decide
            have hi1le : i.val + 1 ≤ words.val.length := Nat.succ_le_of_lt hii
            have hbound1 : i.val + (1#usize : Usize).val < 2 ^ UScalarTy.Usize.numBits := by
              rw [hone]; omega
            let i2 : Usize := ⟨i.val + 1, by rw [hone] at hbound1; omega⟩
            have hadd : i + (1#usize : Usize) = ok i2 := by
              show UScalar.add i (1#usize) = _
              unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
              simp only [UScalar.check_bounds, decide_eq_true_eq]
              rw [dif_pos hbound1]
              rfl
            rw [hadd]
            simp only [bind_ok]
            -- now goal: is_prefix_string_loop0 s words n pos1 i2 result finished = ok false
            have hi2val : i2.val = i.val + 1 := rfl
            have hpos1 : pos1.val ≤ prefixLens words i2.val := by
              rw [hi2val]
              have h0 : ((0#usize : Usize)).val = 0 := by decide
              have hwlen_eq2 : ((words.val[i.val]).len).val = (words.val[i.val]).val.length := rfl
              have hsucc := prefixLens_succ words i.val hii
              -- prefixLens words (i+1) = prefixLens words i + len(words[i])
              have hle : pos1.val ≤ pos.val + ((words.val[i.val]).len).val := by
                have hb : pos1.val ≤ pos.val + (((words.val[i.val]).len).val - (0#usize : Usize).val) :=
                  hbound
                rw [h0, Nat.sub_zero] at hb
                omega
              have : pos.val + ((words.val[i.val]).len).val ≤ prefixLens words (i.val + 1) := by
                rw [hsucc, hwlen_eq2]; omega
              omega
            -- rem for recursion
            have hrem' : words.val.length - i2.val < rem := by
              rw [hi2val]
              have : i.val < words.val.length := hii
              omega
            exact ih (words.val.length - i2.val) hrem' pos1 i2 result finished
              rfl hres hfin hpos1 hbig
        · -- m = true: mismatch → next state finished=true → terminates false
          subst hm
          simp
          rw [outer_step]
          unfold is_prefix_string_loop0.body
          rw [if_pos (show i < Slice.len words from hii), if_pos rfl]
          simp only [bind_ok]
          rw [hres]
    · -- i ≥ len(words): done result = false
      have hge : Slice.len words ≤ i.val := Nat.not_lt.mp hii
      have hcond : ¬ (i < Slice.len words) := by
        intro h
        have : i.val < (Slice.len words).val := h
        have hge' : (Slice.len words).val ≤ i.val := hge
        omega
      rw [if_neg hcond]
      simp only [bind_ok]
      rw [hres]

end Aegis.IsPrefixString.Dev

end -- Aegis.IsPrefixString.PrefixStringAux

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
  refine ⟨false, ?_, rfl⟩
  -- unfold to the outer loop invocation
  show Aegis.IsPrefixString.is_prefix_string_loop0 s words (Slice.len s) 0#usize 0#usize false false = ok false
  -- basic bounds on sizes
  have hlenval : (Slice.len s).val = s.val.length := rfl
  have hnumbits : 12 ≤ UScalarTy.Usize.numBits := by
    show 12 ≤ System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> omega
  have hn_le : (Slice.len s).val ≤ s.val.length := le_of_eq hlenval
  have htwo : (1000 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
    calc (1000 : Nat) < 2 ^ 12 := by norm_num
      _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hnumbits
  have hn_lt : (Slice.len s).val < 2 ^ UScalarTy.Usize.numBits := by
    rw [hlenval]; omega
  have hwl_lt : words.val.length < 2 ^ UScalarTy.Usize.numBits := by
    omega
  have hwb : ∀ i (hi : i < words.val.length),
      (words.val[i]'hi).val.length < 2 ^ UScalarTy.Usize.numBits := by
    intro i hi
    have := (hword_len_bounds i hi).2
    omega
  have hbig : Aegis.IsPrefixString.Dev.prefixLens words words.val.length
      < (Slice.len s).val := by
    rw [hlenval]
    exact hlen
  exact Aegis.IsPrefixString.Dev.outer_bound s words (Slice.len s) hn_le hn_lt hwl_lt hwb
    words.val.length 0#usize 0#usize false false rfl rfl rfl (by
      simp [Aegis.IsPrefixString.Dev.prefixLens_zero]) hbig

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
