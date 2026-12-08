import Aegis.AppendCharacters.Code.Funs

/-
Proof of `spec_7` (append-characters-to-string-to-make-subsequence).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AppendCharactersSpec

/-!
# Correctness lemmas for `Aegis.AppendCharacters.append_characters`
-/

open Aeneas.Std Result

namespace Aegis.AppendCharacters

/-- Unfolding equation for `Aeneas.Std.loop`. -/
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      body x >>= (fun r =>
        match r with
          | ControlFlow.cont a => Aeneas.Std.loop body a
          | ControlFlow.done v => Result.ok v) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- The `.val` of `ofIntCore` recovers the integer when it is in range. -/
theorem val_ofIntCore (x : ℤ) (h : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) :
    (Aeneas.Std.IScalar.ofIntCore x ⟨h.1, h.2⟩ : I64).val = x := by
  show (BitVec.ofInt 64 x).toInt = x
  exact BitVec.toInt_ofInt_eq_self (by norm_num) h.1 h.2

/-- Adding `1` to an `I64` whose value is in range gives value `+1`. -/
theorem i64_add_one (x : I64) (h : -2 ^ 63 ≤ x.val ∧ x.val + 1 < 2 ^ 63) :
    ∃ y : I64, x + (1#i64) = Result.ok y ∧ y.val = x.val + 1 := by
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  have hb1 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val + 1 := by rw [hnum]; omega
  have hb2 : x.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1) := by rw [hnum]; omega
  have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (x.val + (1#i64).val) = true := by
    show decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val + (1#i64).val ∧
        x.val + (1#i64).val < 2 ^ (IScalarTy.I64.numBits - 1)) = true
    have hnum : IScalarTy.I64.numBits = 64 := rfl
    have h1val : (1#i64 : I64).val = 1 := rfl
    rw [hnum, h1val]
    simp only [decide_eq_true_eq]
    constructor <;> omega
  refine ⟨Aeneas.Std.IScalar.ofIntCore (x.val + 1) ⟨hb1, hb2⟩, ?_, ?_⟩
  · show Aeneas.Std.IScalar.add x (1#i64) = Result.ok _
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos hb]
    rfl
  · exact val_ofIntCore (x.val + 1) ⟨hb1, hb2⟩

/-- Adding `1` to a `Usize` whose value is in range gives value `+1`. -/
theorem usize_add_one (j : Usize) (h : j.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ y : Usize, j + (1#usize) = Result.ok y ∧ y.val = j.val + 1 := by
  refine ⟨⟨j.val + 1, h⟩, ?_, ?_⟩
  · show Aeneas.Std.UScalar.add j (1#usize) = _
    have hb : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize (j.val + (1#usize).val) = true := by
      show decide (j.val + (1#usize).val < 2 ^ UScalarTy.Usize.numBits) = true
      have h1val : (1#usize : Usize).val = 1 := rfl
      rw [h1val]; simp only [decide_eq_true_eq]; exact h
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    rw [dif_pos hb]
    rfl
  · rfl

/-- `loop1` counts up from `j0` to `m`, starting at `result0`: the result is the I64 whose
value is `r0.val + (m - j0)`. -/
theorem loop1_eq (m : Usize) (j0 : Usize) (r0 : I64) (hj : j0.val ≤ m.val)
    (hr : 0 ≤ r0.val) (hrb : r0.val ≤ j0.val) (hm : m.val < 2 ^ 63) :
    ∃ res : I64,
      append_characters_loop1 m j0 r0 = Result.ok res ∧
        res.val = r0.val + (m.val - j0.val) := by
  -- strong induction on m - j0, carrying the invariant 0 ≤ r0.val ≤ j0.val
  induction hn : (m.val - j0.val) using Nat.strong_induction_on generalizing j0 r0 with
  | _ n ih =>
    rw [append_characters_loop1, loop_unfold]
    dsimp only
    by_cases hlt : j0.val < m.val
    · -- body returns ok (cont (j0+1, r0+1))
      obtain ⟨yi, hyi_eq, hyi_val⟩ := i64_add_one r0 ⟨by omega, by omega⟩
      have hub : j0.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have := UScalar.hmax m
        omega
      obtain ⟨yj, hyj_eq, hyj_val⟩ := usize_add_one j0 hub
      have hltU : j0 < m := by exact_mod_cast hlt
      have hbody : append_characters_loop1.body m j0 r0 =
          Result.ok (ControlFlow.cont (yj, yi)) := by
        unfold append_characters_loop1.body
        rw [if_pos hltU, hyi_eq, hyj_eq]
        have h1 := bind_tc_ok (α := I64) (β := ControlFlow (Usize × I64) I64) yi
          (fun result1 => (Result.ok yj >>= (fun j1 => Result.ok (ControlFlow.cont (j1, result1)))))
        have h2 := bind_tc_ok (α := Usize) (β := ControlFlow (Usize × I64) I64) yj
          (fun j1 => Result.ok (ControlFlow.cont (j1, yi)))
        exact h1.trans h2
      rw [hbody, bind_tc_ok]
      dsimp only
      -- this is loop1 m (j0+1) (r0+1), with new r0-value = yi
      have hjv : (yj : Usize).val = j0.val + 1 := hyj_val
      have hlt2 : (yj : Usize).val ≤ m.val := by rw [hjv]; omega
      have hdiff : (m.val - (yj : Usize).val) < n := by omega
      obtain ⟨res, hres_eq, hres_val⟩ :=
        ih (m.val - (yj : Usize).val) hdiff (yj) yi hlt2 (by omega)
          (by omega) rfl
      refine ⟨res, ?_, ?_⟩
      · show append_characters_loop1 m yj yi = Result.ok res
        exact hres_eq
      · -- res.val = yi.val + (m - yj) = (r0+1) + (m - (j0+1)) = r0 + (m - j0)
        rw [hres_val, hjv, hyi_val]
        have hm : j0.val + 1 ≤ m.val := hlt
        omega
    · -- done case
      have hbody : append_characters_loop1.body m j0 r0 =
          Result.ok (ControlFlow.done r0) := by
        unfold append_characters_loop1.body
        simp [hlt]
      rw [hbody, bind_tc_ok]
      refine ⟨r0, rfl, ?_⟩
      have hjeq : j0.val = m.val := le_antisymm hj (not_lt.mp hlt)
      have : (m.val : ℤ) - (j0.val : ℤ) = 0 := by
        have : (j0.val : ℤ) = (m.val : ℤ) := by exact_mod_cast hjeq
        omega
      omega

end Aegis.AppendCharacters

end -- Aegis.AppendCharactersSpec

/-!
# Specifications of `Aegis.AppendCharacters.append_characters`

LeetCode problem `append-characters-to-string-to-make-subsequence`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result List Aegis.AppendCharacters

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

/-- `SubseqOf` is exactly the list sublist relation. -/
theorem subseqOf_iff_sublist (p s : List Std.U8) :
    SubseqOf p s ↔ p <+ s := by
  constructor
  · rintro ⟨f, hmono, hget⟩
    refine List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
      ⟨OrderEmbedding.ofStrictMono f hmono, ?_⟩
    intro j
    simpa [OrderEmbedding.coe_ofStrictMono] using (hget j).symm
  · intro h
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
    refine ⟨⇑f, f.strictMono, ?_⟩
    intro j
    simpa using (hf j).symm

theorem subseqOf_nil (s : List Std.U8) : SubseqOf ([] : List Std.U8) s := by
  rw [subseqOf_iff_sublist]; exact List.nil_sublist s

theorem subseqOf_mono_right {p s s' : List Std.U8} (h : SubseqOf p s) (hps : s <+ s') :
    SubseqOf p s' := by
  rw [subseqOf_iff_sublist] at h ⊢
  exact h.trans hps

/-- Extending both source and target by a matching last character preserves subsequence. -/
theorem subseqOf_append_last {p q : List Std.U8} {a b : Std.U8} (h : SubseqOf p q)
    (hab : a = b) : SubseqOf (p ++ (a :: [])) (q ++ (b :: [])) := by
  rw [subseqOf_iff_sublist] at h ⊢
  subst hab
  exact (List.append_sublist_append_right (a :: [])).mpr h

/-- When the index is in bounds, `Slice.index_usize` returns the corresponding element. -/
theorem index_usize_eq (s : Slice Std.U8) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = Result.ok s.val[i.val] := by
  unfold Aeneas.Std.Slice.index_usize
  have hval : s[i]? = some s.val[i.val] := by
    show s.val[i.val]? = some s.val[i.val]
    exact List.getElem?_eq_getElem h
  rw [hval]

/-- Characterization of `append_characters_loop0`: starting from `(i, j)`, the loop runs until
`i ≥ n`, maintaining the invariant that `t.take j` is a subsequence of `s.take i` and `j ≤ m`.
It terminates with some result `res ≤ m` such that `t.take res` is a subsequence of `s`. -/
theorem loop0_char (s t : Slice Std.U8) (n m : Usize) (hn : n.val ≤ s.val.length)
    (hm : m.val ≤ t.val.length) :
    ∀ (k : Nat) (i j : Usize), i.val + k = n.val →
      SubseqOf (t.val.take j.val) (s.val.take i.val) → j.val ≤ m.val →
      ∃ res : Usize,
        append_characters_loop0 s t n m i j = Result.ok res ∧
          SubseqOf (t.val.take res.val) s.val ∧ res.val ≤ m.val := by
  intro k
  induction k with
  | zero =>
    intro i j hi hsub hjm
    -- i.val = n.val, so loop terminates immediately
    have hin : ¬ (i < n) := by
      intro hc
      have : i.val < n.val := (Aeneas.Bvify.Usize.lt_bv i n).mp hc
      omega
    have hbody : Aegis.AppendCharacters.append_characters_loop0 s t n m i j
        = Result.ok j := by
      rw [Aegis.AppendCharacters.append_characters_loop0, loop_unfold]
      unfold append_characters_loop0.body
      simp only [if_neg hin]
      exact bind_tc_ok (ControlFlow.done j) _
    refine ⟨j, hbody, ?_, hjm⟩
    -- t.take j is subsequence of s.take i, which is a prefix of s
    exact subseqOf_mono_right hsub (List.take_prefix _ _).sublist
  | succ k ih =>
    intro i j hi hsub hjm
    have hin : i < n := by
      have hlt : i.val < n.val := by omega
      exact (Aeneas.Bvify.Usize.lt_bv i n).mpr hlt
    have hsi : i.val < s.val.length := lt_of_lt_of_le (by omega) hn
    have hub : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have h1 : n.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax n
      have hlt : i.val < n.val := (Aeneas.Bvify.Usize.lt_bv i n).mp hin
      exact lt_of_le_of_lt (Nat.succ_le_of_lt hlt) h1
    obtain ⟨i', hi'_eq, hi'_val⟩ := usize_add_one i hub
    by_cases hjm' : j < m
    · have hub' : j.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have h1 : m.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax m
        exact lt_of_le_of_lt (Nat.succ_le_of_lt hjm') h1
      obtain ⟨j', hj'_eq, hj'_val⟩ := usize_add_one j hub'
      -- body computes a new cont state
      have htj : j.val < t.val.length := lt_of_lt_of_le (by omega) hm
      have hi1 : Slice.index_usize s i = Result.ok s.val[i.val] := index_usize_eq s i hsi
      have hi2 : Slice.index_usize t j = Result.ok t.val[j.val] := index_usize_eq t j htj
      by_cases hc : s.val[i.val] = t.val[j.val]
      · -- match: extend the subsequence
        have hnew : SubseqOf (t.val.take (j.val + 1)) (s.val.take (i.val + 1)) := by
          have htk : t.val.take (j.val + 1) = t.val.take j.val ++ [t.val[j.val]] :=
            List.take_succ_eq_append_getElem htj
          have hsk : s.val.take (i.val + 1) = s.val.take i.val ++ [s.val[i.val]] :=
            List.take_succ_eq_append_getElem hsi
          rw [htk, hsk, hc]
          exact subseqOf_append_last hsub rfl
        have hnew' : SubseqOf (t.val.take j'.val) (s.val.take i'.val) := by
          rw [hi'_val, hj'_val]; exact hnew
        have hjmval : j.val < m.val := (Aeneas.Bvify.Usize.lt_bv j m).mpr hjm'
        have hidx : i'.val + k = n.val := by rw [hi'_val]; omega
        have hjle : j'.val ≤ m.val := by rw [hj'_val]; omega
        have hstep := ih i' j' hidx hnew' hjle
        obtain ⟨res, hres, hres_sub, hres_le⟩ := hstep
        refine ⟨res, ?_, hres_sub, hres_le⟩
        rw [Aegis.AppendCharacters.append_characters_loop0, loop_unfold]
        have hb : Aegis.AppendCharacters.append_characters_loop0.body s t n m i j
            = Result.ok (ControlFlow.cont (i', j')) := by
          unfold append_characters_loop0.body
          simp only [if_pos hin, if_pos hjm', hi1, hi2]
          show (Result.ok s.val[i.val] >>= fun i1 =>
              Result.ok t.val[j.val] >>= fun i2 =>
                (if i1 = i2 then j + 1#usize else ok j) >>= fun j1 =>
                  i + 1#usize >>= fun i3 => Result.ok (ControlFlow.cont (i3, j1))) = _
          rw [hc]
          simp only [bind_tc_ok, if_true]
          rw [hi'_eq, hj'_eq]
          simp only [bind_tc_ok]
        dsimp only
        rw [hb, bind_tc_ok]
        dsimp only
        exact hres
      · -- no match: subsequence unchanged, into larger prefix
        have hnew : SubseqOf (t.val.take j.val) (s.val.take (i.val + 1)) := by
          apply subseqOf_mono_right hsub
          exact (List.take_prefix_take_left (Nat.le_succ i.val)).sublist
        have hnew' : SubseqOf (t.val.take j.val) (s.val.take i'.val) := by
          rw [hi'_val]; exact hnew
        have hstep := ih i' j (by rw [hi'_val]; omega) hnew' hjm
        obtain ⟨res, hres, hres_sub, hres_le⟩ := hstep
        refine ⟨res, ?_, hres_sub, hres_le⟩
        rw [Aegis.AppendCharacters.append_characters_loop0, loop_unfold]
        have hb : Aegis.AppendCharacters.append_characters_loop0.body s t n m i j
            = Result.ok (ControlFlow.cont (i', j)) := by
          unfold append_characters_loop0.body
          simp only [if_pos hin, if_pos hjm', hi1, hi2]
          show (Result.ok s.val[i.val] >>= fun i1 =>
              Result.ok t.val[j.val] >>= fun i2 =>
                (if i1 = i2 then j + 1#usize else ok j) >>= fun j1 =>
                  i + 1#usize >>= fun i3 => Result.ok (ControlFlow.cont (i3, j1))) = _
          simp only [bind_tc_ok, if_neg hc]
          rw [hi'_eq]
          simp only [bind_tc_ok]
        dsimp only
        rw [hb, bind_tc_ok]
        dsimp only
        exact hres
    · -- j = m, loop terminates immediately
      have hjmeq : j.val = m.val := le_antisymm hjm (not_lt.mp hjm')
      have hbody : Aegis.AppendCharacters.append_characters_loop0 s t n m i j
          = Result.ok j := by
        rw [Aegis.AppendCharacters.append_characters_loop0, loop_unfold]
        unfold append_characters_loop0.body
        simp only [if_pos hin, if_neg hjm']
        exact bind_tc_ok (ControlFlow.done j) _
      refine ⟨j, hbody, ?_, hjm⟩
      exact subseqOf_mono_right hsub (List.take_prefix _ _).sublist

/-- Whenever the function returns a result r, define k = len(t) - r as an integer. Then 0 <= k <= len(t), and the sequence t[0],...,t[k-1] (empty when k=0) is a subsequence of s, meaning there exist indices 0 <= i_0 < i_1 < ... < i_{k-1} < len(s) with s[i_j] = t[j] for every 0 <= j < k.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_7 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∃ k : Nat,
        k ≤ t.val.length ∧
          (k : Int) = (t.val.length : Int) - r.val ∧ SubseqOf (t.val.take k) s.val := by
  intro r hr
  -- Unfold the function definition
  have hnval : (Slice.len s).val = s.val.length := by rfl
  have hmval : (Slice.len t).val = t.val.length := by rfl
  set n := Slice.len s with hn_def
  set m := Slice.len t with hm_def
  -- run loop0 from (0,0)
  obtain ⟨j0, hj0_eq, hj0_sub, hj0_le⟩ :=
    loop0_char s t n m (le_of_eq hnval) (le_of_eq hmval) n.val 0#usize 0#usize
      (by simp) (subseqOf_nil _) (by simp)
  -- run loop1
  have hm_lt : m.val < 2 ^ 63 := by
    have : m.val = t.val.length := hmval
    rw [this]; omega
  obtain ⟨res, hres_eq, hres_val⟩ :=
    loop1_eq m j0 0#i64 hj0_le (by simp) (by simp) hm_lt
  -- combine
  have hfull : Aegis.AppendCharacters.append_characters s t = Result.ok res := by
    unfold append_characters
    dsimp only
    rw [hj0_eq]
    exact (bind_tc_ok j0 (fun j => append_characters_loop1 m j (0#i64))).trans hres_eq
  have hr_eq : res.val = r.val := by
    rw [hfull] at hr
    have heq : res = r := by simpa using hr
    rw [heq]
  refine ⟨j0.val, ?_, ?_, hj0_sub⟩
  · have : j0.val ≤ m.val := hj0_le
    have : m.val = t.val.length := hmval
    omega
  · -- (j0.val : Int) = (t.val.length : Int) - r.val
    have hrv : res.val = r.val := hr_eq
    have h0 : ((0#i64 : Std.I64)).val = 0 := rfl
    have hm_eq : m.val = t.val.length := hmval
    have hj0lt : j0.val ≤ m.val := hj0_le
    omega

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

/-- Whenever the function returns a result r, for every integer k with 0 <= k <= len(t), if the sequence t[0],...,t[k-1] (empty for k=0) is a subsequence of s, then r <= len(t) - k.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_10 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∀ k : Nat, k ≤ t.val.length → SubseqOf (t.val.take k) s.val →
        r.val ≤ (t.val.length : Int) - (k : Int) := by
  sorry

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
