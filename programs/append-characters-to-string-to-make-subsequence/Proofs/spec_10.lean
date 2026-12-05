import Aegis.AppendCharacters.Code.Funs

/-
Proof of `spec_10` (append-characters-to-string-to-make-subsequence).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.AppendCharacters.append_characters`

LeetCode problem `append-characters-to-string-to-make-subsequence`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result Aegis.AppendCharacters

namespace AegisSpec.AppendCharacters

def isLowerByte (b : Std.U8) : Prop := 97 ≤ b.val ∧ b.val ≤ 122

def allLowerBytes (s : Slice Std.U8) : Prop := ∀ b ∈ s.val, isLowerByte b

def SubseqOf (p s : List Std.U8) : Prop :=
  ∃ f : Fin p.length → Fin s.length, StrictMono f ∧ ∀ j : Fin p.length, s.get (f j) = p.get j

/-- The function returns an I64 result r (it does not fail) and r = len(t) - k, where k is the largest integer with 0 <= k <= len(t) such that the prefix of t of length k is a subsequence of s. Here the prefix of t of length k is the sequence t[0],...,t[k-1] (empty when k=0), and it is a subsequence of s when there exist indices 0 <= i_0 < i_1 < ... < i_{k-1} < len(s) with s[i_j] = t[j] for every 0 <= j < k. Thus r is the minimum number of characters that must be appended to the end of s so that t becomes a subsequence of the extended string.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_1 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∃ r : Std.I64,
      Aegis.AppendCharacters.append_characters s t = ok r ∧
        ∃ k : Nat,
          k ≤ t.val.length ∧
            SubseqOf (t.val.take k) s.val ∧
              (∀ k' : Nat, k' ≤ t.val.length → SubseqOf (t.val.take k') s.val → k' ≤ k) ∧
                r.val = (t.val.length : Int) - (k : Int) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∃ r : Std.I64,
      Aegis.AppendCharacters.append_characters s t = ok r ∧
        ∃ k : Nat,
          k ≤ t.val.length ∧
            SubseqOf (t.val.take k) s.val ∧
              (∀ k' : Nat, k' ≤ t.val.length → SubseqOf (t.val.take k') s.val → k' ≤ k) ∧
                r.val = (t.val.length : Int) - (k : Int)) := by
  sorry

/-- For every input satisfying the preconditions, the call append_characters s t returns some I64 result r and does not fail, in particular without overflow, out-of-bounds access, or panic.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_2 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∃ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∃ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r) := by
  sorry

/-- Whenever the function returns a result r, the integer r satisfies 0 <= r.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_3 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r → 0 ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r → 0 ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, the integer r satisfies r <= len(t), interpreting len(t) as an integer.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_4 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      r.val ≤ (t.val.length : Int) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      r.val ≤ (t.val.length : Int)) := by
  sorry

/-- Whenever the function returns a result r, the integer r satisfies r >= max(0, len(t) - len(s)).
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_5 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      max (0 : Int) ((t.val.length : Int) - (s.val.length : Int)) ≤ r.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      max (0 : Int) ((t.val.length : Int) - (s.val.length : Int)) ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, r = 0 if and only if t is a subsequence of s, that is, if and only if there exist indices 0 <= i_0 < i_1 < ... < i_{len(t)-1} < len(s) with s[i_j] = t[j] for every 0 <= j < len(t).
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_6 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      (r.val = 0 ↔ SubseqOf t.val s.val) := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      (r.val = 0 ↔ SubseqOf t.val s.val)) := by
  sorry

/-- Whenever the function returns a result r, define k = len(t) - r as an integer. Then 0 <= k <= len(t), and the sequence t[0],...,t[k-1] (empty when k=0) is a subsequence of s, meaning there exist indices 0 <= i_0 < i_1 < ... < i_{k-1} < len(s) with s[i_j] = t[j] for every 0 <= j < k.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_7 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∃ k : Nat,
        k ≤ t.val.length ∧
          (k : Int) = (t.val.length : Int) - r.val ∧ SubseqOf (t.val.take k) s.val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∃ k : Nat,
        k ≤ t.val.length ∧
          (k : Int) = (t.val.length : Int) - r.val ∧ SubseqOf (t.val.take k) s.val) := by
  sorry

/-- Whenever the function returns a result r, define k = len(t) - r. Then 0 <= k <= len(t), and t is a subsequence of the concatenation of s with the suffix t[k], t[k+1], ..., t[len(t)-1]; that is, appending that suffix of length r to s makes t a subsequence.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_8 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∃ k : Nat,
        k ≤ t.val.length ∧
          (k : Int) = (t.val.length : Int) - r.val ∧
            SubseqOf t.val (s.val ++ t.val.drop k) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∃ k : Nat,
        k ≤ t.val.length ∧
          (k : Int) = (t.val.length : Int) - r.val ∧
            SubseqOf t.val (s.val ++ t.val.drop k)) := by
  sorry

/-- Whenever the function returns a result r, for every byte array u with len(u) < r, t is not a subsequence of the concatenation of s followed by u; equivalently, there do not exist indices 0 <= i_0 < ... < i_{len(t)-1} < len(s)+len(u) selecting t[0],...,t[len(t)-1] in order from s followed by u.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_9 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∀ u : Slice Std.U8,
        (u.val.length : Int) < r.val → ¬ SubseqOf t.val (s.val ++ u.val) := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∀ u : Slice Std.U8,
        (u.val.length : Int) < r.val → ¬ SubseqOf t.val (s.val ++ u.val)) := by
  sorry

/-! ### Helper lemmas from the greedy-count development -/

theorem small_lt : (100000 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
  have hb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hb]
  rcases System.Platform.numBits_eq with h32 | h64
  · rw [h32]; norm_num
  · rw [h64]; norm_num

theorem cMax_eq : UScalar.cMax Aeneas.Std.UScalarTy.Usize = 4294967295 := by
  show UScalar.rMax Aeneas.Std.UScalarTy.U32 = 4294967295
  decide

theorem cMax_lt : UScalar.cMax Aeneas.Std.UScalarTy.Usize < 2 ^ UScalarTy.Usize.numBits := by
  have hb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hb]
  rcases System.Platform.numBits_eq with h32 | h64
  · rw [h32]; decide
  · rw [h64]; decide

theorem succ_val (j : Aeneas.Std.Usize) (h : j.val + 1 ≤ 100000) :
    (j + 1#usize : Aeneas.Std.Result Aeneas.Std.Usize) =
      Aeneas.Std.Result.ok (UScalar.ofNat (j.val + 1) (by rw [cMax_eq]; omega)) := by
  have hlt : j.val + 1 < 2 ^ UScalarTy.Usize.numBits := lt_of_le_of_lt h small_lt
  have hbound : UScalar.check_bounds Aeneas.Std.UScalarTy.Usize (j.val + (1#usize).val) = true := by
    unfold UScalar.check_bounds
    have hv : (1#usize : Aeneas.Std.Usize).val = 1 := rfl
    rw [hv]; exact decide_eq_true_iff.mpr hlt
  unfold HAdd.hAdd instHAddUScalarResult UScalar.add UScalar.tryMk UScalar.tryMkOpt
  simp only [dif_pos hbound]
  congr 1

theorem index_usize_ok (s : Aeneas.Std.Slice Aeneas.Std.U8) (i : Aeneas.Std.Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i = Aeneas.Std.Result.ok (s[i]'hi) := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, Slice.getElem_Usize_eq]

theorem body_eq (s t : Aeneas.Std.Slice Aeneas.Std.U8) (n m i j : Aeneas.Std.Usize)
    (hi : i.val < s.val.length) (hj : j.val < t.val.length)
    (hinU : i < n) (hjmU : j < m)
    (hib : i.val + 1 ≤ 100000) (hjb : j.val + 1 ≤ 100000) :
    append_characters_loop0.body s t n m i j =
      Aeneas.Std.Result.ok (ControlFlow.cont
        ((UScalar.ofNat (i.val + 1) (by rw [cMax_eq]; omega) : Aeneas.Std.Usize),
        (if s[i]'hi = t[j]'hj then (UScalar.ofNat (j.val + 1) (by rw [cMax_eq]; omega) : Aeneas.Std.Usize) else j))) := by
  unfold append_characters_loop0.body
  rw [if_pos hinU, if_pos hjmU]
  simp only [bind_ok, index_usize_ok s i hi, index_usize_ok t j hj]
  rw [succ_val i hib, succ_val j hjb]
  split <;> simp only [bind_ok]

theorem loop0_step (s t : Aeneas.Std.Slice Aeneas.Std.U8) (n m i j : Aeneas.Std.Usize) :
    append_characters_loop0 s t n m i j =
      (append_characters_loop0.body s t n m i j) >>= (fun r =>
        match r with
        | .cont x => append_characters_loop0 s t n m x.1 x.2
        | .done x => Aeneas.Std.Result.ok x) := by
  conv_lhs => unfold append_characters_loop0 Aeneas.Std.loop Lean.Order.fix
  simp only []
  conv_rhs => unfold append_characters_loop0
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

def uinc (j : Aeneas.Std.Usize) : Aeneas.Std.Usize :=
  ⟨if j.val + 1 ≤ UScalar.cMax Aeneas.Std.UScalarTy.Usize then j.val + 1 else j.val, by
    have hmax := UScalar.hmax j
    split
    · rename_i h; exact lt_of_le_of_lt h cMax_lt
    · exact hmax⟩

def gc (t : Aeneas.Std.Slice Aeneas.Std.U8) : List Aeneas.Std.U8 → Aeneas.Std.Usize → Aeneas.Std.Usize
  | [], j => j
  | b :: bs, j =>
    let j' := if (j.val < t.val.length ∧ t.val[j.val]? = some b) then uinc j else j
    gc t bs j'

theorem uinc_eq (j : Aeneas.Std.Usize) (h : j.val + 1 ≤ UScalar.cMax Aeneas.Std.UScalarTy.Usize) :
    uinc j = ⟨j.val + 1, by
      have := lt_of_le_of_lt h cMax_lt; omega⟩ := by
  apply UScalar.val_eq_imp_iff.mpr
  show (if j.val + 1 ≤ UScalar.cMax Aeneas.Std.UScalarTy.Usize then j.val + 1 else j.val) = j.val + 1
  rw [if_pos h]

theorem gc_le_max (t : Aeneas.Std.Slice Aeneas.Std.U8) (bs : List Aeneas.Std.U8)
    (j : Aeneas.Std.Usize) : (gc t bs j).val ≤ max j.val t.val.length := by
  induction bs generalizing j with
  | nil => exact le_max_left j.val t.val.length
  | cons b bs ih =>
    show (gc t bs (if _ then uinc j else j)).val ≤ max j.val t.val.length
    split
    · rename_i h
      have hj_lt : j.val < t.val.length := h.1
      have huinc_val : (uinc j).val ≤ t.val.length := by
        show (if j.val + 1 ≤ UScalar.cMax Aeneas.Std.UScalarTy.Usize then j.val + 1 else j.val)
          ≤ t.val.length
        split
        · exact Nat.succ_le_of_lt hj_lt
        · exact le_of_lt hj_lt
      have hih := ih (uinc j)
      have hmax_eq : max (uinc j).val t.val.length = t.val.length := by
        rw [max_eq_right (le_trans huinc_val (le_refl _))]
      have hmax_eq2 : max j.val t.val.length = t.val.length := by
        rw [max_eq_right (le_of_lt hj_lt)]
      rw [hmax_eq] at hih
      rw [hmax_eq2]
      exact hih
    · have hih := ih j
      exact hih

theorem gc_eq_of_le (t : Aeneas.Std.Slice Aeneas.Std.U8) (bs : List Aeneas.Std.U8)
    (j : Aeneas.Std.Usize) (hj : t.val.length ≤ j.val) :
    gc t bs j = j := by
  induction bs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    show gc t bs (if _ then uinc j else j) = j
    rw [if_neg (by rintro ⟨hlt, _⟩; omega)]
    exact ih j hj

theorem gc_ge (t : Aeneas.Std.Slice Aeneas.Std.U8) (bs : List Aeneas.Std.U8)
    (j : Aeneas.Std.Usize) : j.val ≤ (gc t bs j).val := by
  induction bs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    show j.val ≤ (gc t bs (if _ then uinc j else j)).val
    split
    · rename_i h
      have hjj : j.val ≤ (uinc j).val := by
        show j.val ≤ (if j.val + 1 ≤ UScalar.cMax Aeneas.Std.UScalarTy.Usize then j.val + 1 else j.val)
        split <;> omega
      exact le_trans hjj (ih (uinc j))
    · exact ih j

theorem gc_maximal (t : Aeneas.Std.Slice Aeneas.Std.U8) (bs : List Aeneas.Std.U8)
    (j : Aeneas.Std.Usize) (a : Nat) (hbound : t.val.length ≤ UScalar.cMax Aeneas.Std.UScalarTy.Usize)
    (ha : a ≤ (t.val.drop j.val).length)
    (hsub : List.Sublist ((t.val.drop j.val).take a) bs) :
    j.val + a ≤ (gc t bs j).val := by
  induction bs generalizing j a with
  | nil =>
    have hnil : (t.val.drop j.val).take a = [] := List.sublist_nil.mp hsub
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · subst ha0; simpa using gc_ge t [] j
    · rw [List.take_eq_nil_iff] at hnil
      rcases hnil with hle | hdrop
      · omega
      · have : (t.val.drop j.val).length = 0 := by rw [hdrop]; rfl
        omega
  | cons b bs' ih =>
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · subst ha0
      simpa using gc_ge t (b :: bs') j
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hapos.ne'
      have hdne : t.val.drop j.val ≠ [] := by
        intro h; rw [h] at ha; simp at ha
      obtain ⟨e, ds, hcons⟩ := List.exists_cons_of_ne_nil hdne
      have hj_lt : j.val < t.val.length := by
        have hlen : (t.val.drop j.val).length = t.val.length - j.val := List.length_drop
        have hpos : 0 < (t.val.drop j.val).length := List.length_pos_of_ne_nil hdne
        omega
      have hhead : t.val[j.val]? = some e := by
        have hsplit : t.val.drop j.val = (t.val)[j.val]'hj_lt :: t.val.drop (j.val + 1) := by
          rw [List.drop_eq_getElem_cons hj_lt]
        rw [hcons] at hsplit
        have he : e = (t.val)[j.val]'hj_lt := (List.cons.injEq _ _ _ _ ▸ hsplit).1
        rw [he]; exact List.getElem?_eq_getElem hj_lt
      have htake : (t.val.drop j.val).take (a' + 1) = e :: (ds.take a') := by
        rw [hcons]; simp
      rw [htake] at hsub
      have hcmax : j.val + 1 ≤ UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
        have hle : j.val + 1 ≤ t.val.length := Nat.succ_le_of_lt hj_lt
        rw [cMax_eq]
        have hb := hbound
        rw [cMax_eq] at hb
        omega
      have huinc_val : (uinc j).val = j.val + 1 := by
        show (if j.val + 1 ≤ UScalar.cMax Aeneas.Std.UScalarTy.Usize then j.val + 1 else j.val) = j.val + 1
        rw [if_pos hcmax]
      have hds : t.val.drop (uinc j).val = ds := by
        rw [huinc_val]
        have hsplit : t.val.drop j.val = (t.val)[j.val]'hj_lt :: t.val.drop (j.val + 1) := by
          rw [List.drop_eq_getElem_cons hj_lt]
        rw [hcons] at hsplit
        exact ((List.cons.injEq _ _ _ _ ▸ hsplit).2).symm
      by_cases hmatch : e = b
      · have hcond : j.val < t.val.length ∧ t.val[j.val]? = some b := by
          refine ⟨hj_lt, ?_⟩
          rw [hhead, ← hmatch]
        show j.val + (a' + 1) ≤ (gc t (b :: bs') j).val
        show j.val + (a' + 1) ≤ (gc t bs' (if _ then uinc j else j)).val
        rw [if_pos hcond]
        have ha' : a' ≤ (t.val.drop (uinc j)).length := by
          have hd2 : (t.val.drop (uinc j)).length = t.val.length - (uinc j).val := List.length_drop
          rw [hd2, huinc_val]
          have hlen2 : (t.val.drop j.val).length = t.val.length - j.val := List.length_drop
          have hdseq : (t.val.drop j.val).length = ds.length + 1 := by
            rw [hcons]; simp
          omega
        have hIH := ih (uinc j) a' ha' (by
          rw [hds]
          exact List.Sublist.of_cons_cons hsub)
        rw [huinc_val] at hIH
        omega
      · have hcond : ¬ (j.val < t.val.length ∧ t.val[j.val]? = some b) := by
          rintro ⟨_, hq⟩
          rw [hhead] at hq
          have heb : e = b := Option.some.injEq _ _ ▸ hq
          exact hmatch heb
        show j.val + (a' + 1) ≤ (gc t (b :: bs') j).val
        show j.val + (a' + 1) ≤ (gc t bs' (if _ then uinc j else j)).val
        rw [if_neg hcond]
        have ha' : a' + 1 ≤ (t.val.drop j).length := ha
        have hIH := ih j (a' + 1) ha' (by
          rw [htake]
          exact List.Sublist.of_cons_of_ne hmatch hsub)
        omega

theorem loop0_eq_gc (s t : Aeneas.Std.Slice Aeneas.Std.U8) (n m i j : Aeneas.Std.Usize)
    (hi : i.val ≤ n) (hn_eq : n.val = s.val.length) (hn_max : n.val ≤ 100000)
    (hm_eq : m.val = t.val.length) (hm_max : m.val ≤ 100000) :
    append_characters_loop0 s t n m i j =
      Aeneas.Std.Result.ok (gc t (s.val.drop i.val) j) := by
  generalize hn : n.val - i.val = N
  induction N using Nat.strong_induction_on generalizing i j with
  | _ N ih =>
    by_cases hin : i.val < n
    · have hiS : i.val < s.val.length := by omega
      by_cases hjmU : j < m
      · have hjm : j.val < m.val := UScalar.lt_equiv j m |>.mp hjmU
        have hjT : j.val < t.val.length := by rw [← hm_eq]; omega
        have hib : i.val + 1 ≤ 100000 := by omega
        have hjb : j.val + 1 ≤ 100000 := by omega
        rw [loop0_step]
        show (append_characters_loop0.body s t n m i j) >>= _ = _
        have hinU : i < n := UScalar.lt_equiv i n |>.mpr hin
        rw [body_eq s t n m i j hiS hjT hinU hjmU hib hjb]
        rw [bind_tc_ok]
        show append_characters_loop0 s t n m _ _ = _
        set jb : Aeneas.Std.Usize :=
          (if s[i]'hiS = t[j]'hjT then
            (UScalar.ofNat (j.val + 1) (by rw [cMax_eq]; omega) : Aeneas.Std.Usize) else j) with hjbdef
        have hih : (i.val + 1) ≤ n := by omega
        have hNlt : n.val - (i.val + 1) < N := by omega
        have hIH := ih (n.val - (i.val + 1)) hNlt
          (UScalar.ofNat (i.val + 1) (by rw [cMax_eq]; omega) : Aeneas.Std.Usize) jb hih rfl
        rw [hIH]
        congr 1
        have hofNat : ((UScalar.ofNat (i.val + 1) (by rw [cMax_eq]; omega) : Aeneas.Std.Usize)).val
            = i.val + 1 := rfl
        rw [hofNat]
        have hcons : s.val.drop i.val = (s.val)[i.val]'hiS :: s.val.drop (i.val + 1) := by
          rw [List.drop_eq_getElem_cons hiS]
        rw [hcons]
        simp only [gc]
        set hb : Aeneas.Std.U8 := (s.val)[i.val]'hiS with hbdef
        have htj : (t.val)[j.val]'hjT = t[j]'hjT := Slice.getElem_Usize_eq t j hjT
        rw [hjbdef]
        congr 1
        by_cases hmatch : s[i]'hiS = t[j]'hjT
        · have hval : t.val[j.val]? = some hb := by
            rw [List.getElem?_eq_getElem hjT, htj]
            exact congrArg some (show t[j]'hjT = hb from hmatch.symm)
          have hcond : j.val < t.val.length ∧ t.val[j.val]? = some hb := ⟨hjT, hval⟩
          rw [if_pos hmatch, if_pos hcond, uinc_eq j (by rw [cMax_eq]; omega)]
          apply UScalar.val_eq_imp_iff.mpr
          rfl
        · have hcond : ¬ (j.val < t.val.length ∧ t.val[j.val]? = some hb) := by
            rintro ⟨_, hq⟩
            rw [List.getElem?_eq_getElem hjT, htj] at hq
            have ht : t[j]'hjT = hb := Option.some.injEq _ _ ▸ hq
            exact hmatch ht.symm
          rw [if_neg hmatch, if_neg hcond]
      · have hinU : i < n := UScalar.lt_equiv i n |>.mpr hin
        rw [loop0_step]
        show (append_characters_loop0.body s t n m i j) >>= _ = _
        unfold append_characters_loop0.body
        rw [if_pos hinU, if_neg hjmU]
        show (Result.ok (ControlFlow.done j)) >>= _ = _
        rw [bind_tc_ok]
        show Result.ok j = Result.ok (gc t (s.val.drop i.val) j)
        have hjm : ¬ j.val < m.val := fun h => hjmU (UScalar.lt_equiv j m |>.mpr h)
        have hjm' : m.val ≤ j.val := by omega
        rw [gc_eq_of_le t (s.val.drop i.val) j (by rw [← hm_eq]; omega)]
    · have heq : i.val = n := le_antisymm hi (by omega)
      have hdrop : s.val.drop i.val = [] := by
        rw [heq]; exact List.drop_eq_nil_of_le (by omega)
      rw [loop0_step]
      show (append_characters_loop0.body s t n m i j) >>= _ = _
      unfold append_characters_loop0.body
      rw [if_neg (fun h => hin (UScalar.lt_equiv i n |>.mp h))]
      rw [hdrop]
      show (Result.ok (ControlFlow.done j)) >>= _ = Result.ok (gc t ([] : List Aeneas.Std.U8) j)
      rw [bind_tc_ok]; rfl

theorem loop1_step (m : Aeneas.Std.Usize) (j : Aeneas.Std.Usize) (result : Aeneas.Std.I64) :
    append_characters_loop1 m j result =
      (append_characters_loop1.body m j result) >>= (fun r =>
        match r with
        | .cont x => append_characters_loop1 m x.1 x.2
        | .done x => Aeneas.Std.Result.ok x) := by
  conv_lhs => unfold append_characters_loop1 Aeneas.Std.loop Lean.Order.fix
  simp only []
  conv_rhs => unfold append_characters_loop1
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

theorem succ_val64 (r : Aeneas.Std.I64)
    (h1 : -2 ^ ((IScalarTy.I64).numBits - 1) ≤ r.val)
    (h2 : r.val + 1 < 2 ^ ((IScalarTy.I64).numBits - 1)) :
    ∃ r' : Aeneas.Std.I64, (r + 1#i64 : Aeneas.Std.Result Aeneas.Std.I64) = Aeneas.Std.Result.ok r'
      ∧ r'.val = r.val + 1 := by
  have hn : (IScalarTy.I64).numBits = 64 := rfl
  have hb1 : ((1#i64 : Aeneas.Std.I64)).val = (1:ℤ) := by rfl
  rw [hn] at h1 h2
  have heq : (r + 1#i64 : Aeneas.Std.Result Aeneas.Std.I64) = IScalar.add r (1#i64) := rfl
  rw [heq]
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (r.val + (1#i64).val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [hb1, hn]
    simp only [decide_eq_true_iff]
    exact ⟨by linarith, by linarith⟩
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos hb]
  refine ⟨Aeneas.Std.IScalar.ofIntCore (r.val + 1) ?_, rfl, ?_⟩
  · rw [hn]; constructor <;> linarith
  · rw [IScalar.ofInt_val_eq]

theorem loop1_eq (m : Aeneas.Std.Usize) (j : Aeneas.Std.Usize) (result : Aeneas.Std.I64)
    (hj : j.val ≤ m.val) (hm_max : m.val ≤ 100000)
    (hr_lo : -2 ^ ((IScalarTy.I64).numBits - 1) ≤ result.val)
    (hr_hi : result.val + (m.val - j.val) < 2 ^ ((IScalarTy.I64).numBits - 1)) :
    ∃ r' : Aeneas.Std.I64, append_characters_loop1 m j result = Aeneas.Std.Result.ok r'
      ∧ r'.val = result.val + (m.val - j.val) := by
  generalize hd : m.val - j.val = D
  induction D using Nat.strong_induction_on generalizing j result with
  | _ D ih =>
    by_cases hjm : j.val < m.val
    · have hjU : j < m := UScalar.lt_equiv j m |>.mpr hjm
      rw [loop1_step]
      unfold append_characters_loop1.body
      rw [if_pos hjU]
      obtain ⟨r1, hr1eq, hr1val⟩ := succ_val64 result hr_lo (by
        have hn : (IScalarTy.I64).numBits = 64 := rfl
        rw [hn] at hr_hi ⊢
        omega)
      rw [hr1eq]
      simp only [bind_ok]
      have hj1eq := succ_val j (by omega)
      rw [hj1eq]
      simp only [bind_ok]
      set j1 : Aeneas.Std.Usize :=
        (UScalar.ofNat (j.val + 1) (by rw [cMax_eq]; omega) : Aeneas.Std.Usize) with hj1def
      have hj1val : j1.val = j.val + 1 := rfl
      have hj1le : j1.val ≤ m.val := by
        rw [hj1val]; omega
      have hr1lo : -2 ^ ((IScalarTy.I64).numBits - 1) ≤ r1.val := by
        rw [hr1val]; linarith
      have hr1hi : r1.val + (m.val - j1.val) < 2 ^ ((IScalarTy.I64).numBits - 1) := by
        rw [hr1val]
        have hj1v : j1.val = j.val + 1 := hj1val
        have hn : (IScalarTy.I64).numBits = 64 := rfl
        rw [hn] at hr_hi ⊢; omega
      obtain ⟨r', hr'eq, hr'val⟩ := ih (m.val - j1.val) (by omega) j1 r1 hj1le hr1lo hr1hi rfl
      refine ⟨r', ?_, ?_⟩
      · rw [bind_tc_ok]
        exact hr'eq
      · rw [hr'val, hr1val, hj1val]; omega
    · have hjU : ¬ j < m := fun h => hjm (UScalar.lt_equiv j m |>.mp h)
      rw [loop1_step]
      unfold append_characters_loop1.body
      rw [if_neg hjU]
      rw [bind_tc_ok]
      refine ⟨result, rfl, ?_⟩
      have : j.val = m.val := le_antisymm hj (by omega)
      rw [this]; simp

theorem append_characters_eq (s t : Aeneas.Std.Slice Aeneas.Std.U8)
    (hn_max : s.val.length ≤ 100000) (ht_max : t.val.length ≤ 100000)
    (htbound : t.val.length ≤ UScalar.cMax Aeneas.Std.UScalarTy.Usize) :
    ∃ r : Aeneas.Std.I64,
      append_characters s t = Aeneas.Std.Result.ok r ∧
        r.val = (t.val.length : ℤ) - (gc t s.val (0#usize)).val := by
  show ∃ r : Aeneas.Std.I64,
      (append_characters_loop0 s t (Slice.len s) (Slice.len t) (0#usize) (0#usize) >>=
        (fun j => append_characters_loop1 (Slice.len t) j (0#i64))) = Aeneas.Std.Result.ok r ∧
        r.val = (t.val.length : ℤ) - (gc t s.val (0#usize)).val
  have hn_eq : (Slice.len s).val = s.val.length := rfl
  have hm_eq : (Slice.len t).val = t.val.length := rfl
  have hm_max : (Slice.len t).val ≤ 100000 := by rw [hm_eq]; exact ht_max
  have hloop0 := loop0_eq_gc s t (Slice.len s) (Slice.len t) (0#usize) (0#usize)
    (by simp) hn_eq hn_max hm_eq hm_max
  have hdrop0 : s.val.drop ((0#usize : Aeneas.Std.Usize).val) = s.val := by simp
  rw [hdrop0] at hloop0
  rw [hloop0]
  set j0 : Aeneas.Std.Usize := gc t s.val (0#usize) with hj0def
  have hj0_le : j0.val ≤ (Slice.len t).val := by
    have h := gc_le_max t s.val (0#usize)
    have hmax : max (0#usize).val t.val.length = t.val.length := by
      simp
    rw [hmax] at h
    rw [hm_eq]
    exact h
  obtain ⟨r', hr'eq, hr'val⟩ := loop1_eq (Slice.len t) j0 (0#i64)
    hj0_le hm_max
    (by simp)
    (by
      have hn : (IScalarTy.I64).numBits = 64 := rfl
      rw [hn]
      have hz : ((0#i64 : Aeneas.Std.I64)).val = 0 := rfl
      rw [hz]
      have hle : j0.val ≤ t.val.length := by rw [← hm_eq]; exact hj0_le
      have hsub : t.val.length - j0.val ≤ t.val.length := Nat.sub_le _ _
      have hb : t.val.length ≤ 100000 := ht_max
      simp only [Nat.cast_zero, zero_add]
      omega)
  refine ⟨r', ?_, ?_⟩
  · rw [bind_tc_ok]; exact hr'eq
  · have hz : ((0#i64 : Aeneas.Std.I64)).val = 0 := rfl
    rw [hr'val, hm_eq, hz]
    simp only [Nat.cast_zero, zero_add]

/-- `SubseqOf` is equivalent to `List.Sublist`. -/
theorem subseqOf_iff_sublist (p s : List Std.U8) :
    SubseqOf p s ↔ p.Sublist s := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  constructor
  · rintro ⟨f, hmono, heq⟩
    exact ⟨OrderEmbedding.ofStrictMono f hmono, fun ix => (heq ix).symm⟩
  · rintro ⟨f, heq⟩
    exact ⟨f, f.strictMono, fun j => (heq j).symm⟩

/-- Whenever the function returns a result r, for every integer k with 0 <= k <= len(t), if the sequence t[0],...,t[k-1] (empty for k=0) is a subsequence of s, then r <= len(t) - k.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_10 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∀ k : Nat, k ≤ t.val.length → SubseqOf (t.val.take k) s.val →
        r.val ≤ (t.val.length : Int) - (k : Int) := by
  intro r hr k hk hsub
  -- the function returns r = len(t) - gc(t, s, 0)
  have htbound : t.val.length ≤ UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
    rw [cMax_eq]; omega
  obtain ⟨r', hr'eq, hr'val⟩ :=
    append_characters_eq s t hs_max ht_max htbound
  -- r = r'
  have hrr : r = r' := by
    have h := hr.symm.trans hr'eq
    exact (Result.ok.injEq ..).mp h
  -- convert subsequence to sublist
  rw [subseqOf_iff_sublist] at hsub
  -- simplify drop 0
  have hdrop0 : t.val.drop ((0#usize : Aeneas.Std.Usize)).val = t.val := by simp
  have htake : (t.val.drop ((0#usize : Aeneas.Std.Usize)).val).take k = t.val.take k := by
    rw [hdrop0]
  have ha : k ≤ (t.val.drop ((0#usize : Aeneas.Std.Usize)).val).length := by
    rw [hdrop0]; exact hk
  -- maximality: 0 + k ≤ gc
  have hmax := gc_maximal t s.val (0#usize) k htbound ha
    (by rw [htake]; exact hsub)
  have hk_le : k ≤ (gc t s.val (0#usize)).val := by simpa using hmax
  -- conclude
  rw [hrr, hr'val]
  have hgc : (gc t s.val (0#usize)).val ≥ k := hk_le
  have hlen : (t.val.length : ℤ) - ((gc t s.val (0#usize)).val : ℤ) ≤
      (t.val.length : ℤ) - (k : ℤ) := by
    have : (k : ℤ) ≤ ((gc t s.val (0#usize)).val : ℤ) := by exact_mod_cast hgc
    omega
  exact hlen

theorem spec_10_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∀ k : Nat, k ≤ t.val.length → SubseqOf (t.val.take k) s.val →
        r.val ≤ (t.val.length : Int) - (k : Int)) := by
  sorry

/-- Whenever the function returns a result r, for every integer k with 0 <= k <= len(t), if the sequence t[0],...,t[k-1] (empty for k=0) is not a subsequence of s, then r > len(t) - k.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_11 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∀ k : Nat, k ≤ t.val.length → ¬ SubseqOf (t.val.take k) s.val →
        (t.val.length : Int) - (k : Int) < r.val := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∀ k : Nat, k ≤ t.val.length → ¬ SubseqOf (t.val.take k) s.val →
        (t.val.length : Int) - (k : Int) < r.val) := by
  sorry

/-- For every byte slice v satisfying 1 <= len(v) <= 100000, every byte of v in 97..122, and such that s is a prefix of v (len(v) >= len(s) and v[i] = s[i] for every 0 <= i < len(s)), if append_characters s t returns r_s and append_characters v t returns r_v, then r_v <= r_s.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_12 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ v : Slice Std.U8,
      1 ≤ v.val.length →
        v.val.length ≤ 100000 →
          allLowerBytes v →
            List.IsPrefix s.val v.val →
              ∀ r_s r_v : Std.I64,
                Aegis.AppendCharacters.append_characters s t = ok r_s →
                  Aegis.AppendCharacters.append_characters v t = ok r_v → r_v.val ≤ r_s.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ v : Slice Std.U8,
      1 ≤ v.val.length →
        v.val.length ≤ 100000 →
          allLowerBytes v →
            List.IsPrefix s.val v.val →
              ∀ r_s r_v : Std.I64,
                Aegis.AppendCharacters.append_characters s t = ok r_s →
                  Aegis.AppendCharacters.append_characters v t = ok r_v → r_v.val ≤ r_s.val) := by
  sorry

end AegisSpec.AppendCharacters
