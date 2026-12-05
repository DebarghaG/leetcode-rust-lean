import Aegis.AppendCharacters.Code.Funs

/-
Proof of `spec_12` (append-characters-to-string-to-make-subsequence).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AppendCharactersModel

/-!
# Formal model of `append_characters_loop0`

This module develops a clean greedy-matching characterization of the first
loop of `append_characters`, used to prove `spec_12`.
-/

open Aeneas Aeneas.Std Result
open Aegis.AppendCharacters

namespace Aegis.Spec12Model

/-- Greedy match count: processing the text `text` left-to-right, trying to
match the prefix of pattern `t`. `j` is the current match position in `t`
(as a `Nat`; values never exceed `t.length`). -/
def matchCount (t : List Std.U8) : Nat → List Std.U8 → Nat
  | j, [] => j
  | j, c :: rest =>
      matchCount t (if j < t.length ∧ c == (t[j]?).getD ⟨97, by norm_num⟩ then j + 1 else j) rest

/-- `matchCount` never exceeds the pattern length when started at a position
within the pattern. -/
theorem matchCount_le_length (t : List Std.U8) {j : Nat} (hj : j ≤ t.length)
    (L : List Std.U8) : matchCount t j L ≤ t.length := by
  induction L generalizing j with
  | nil => simpa only [matchCount] using hj
  | cons c rest ih =>
      simp only [matchCount]
      by_cases h : j < t.length ∧ c == (t[j]?).getD ⟨97, by norm_num⟩
      · rw [if_pos h]
        have hj' : j + 1 ≤ t.length := h.1
        exact ih hj'
      · rw [if_neg h]; exact ih hj

/-- `matchCount` never decreases the match position. -/
theorem matchCount_ge (t : List Std.U8) (L : List Std.U8) (j : Nat) :
    j ≤ matchCount t j L := by
  induction L generalizing j with
  | nil => simp [matchCount]
  | cons c rest ih =>
      simp only [matchCount]
      by_cases h : j < t.length ∧ c == (t[j]?).getD ⟨97, by norm_num⟩
      · rw [if_pos h]; exact Nat.le_trans (Nat.le_succ j) (ih (j + 1))
      · rw [if_neg h]; exact ih j

/-- Matching over a longer text matches at least as much of the pattern
prefix. -/
theorem matchCount_mono_append (t : List Std.U8) (j : Nat) (L1 L3 : List Std.U8) :
    matchCount t j L1 ≤ matchCount t j (L1 ++ L3) := by
  induction L1 generalizing j with
  | nil => simpa only [matchCount, List.nil_append] using matchCount_ge t L3 j
  | cons c rest ih =>
      show matchCount t _ rest ≤ matchCount t _ (rest ++ L3)
      exact ih _

variable (s t : Aeneas.Std.Slice Std.U8)

/-- Evaluation of `Slice.index_usize` at a valid index returns the element. -/
theorem index_usize_eq_ok {α} (v : Aeneas.Std.Slice α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    Slice.index_usize v i = ok (v.val[i.val]'h) := by
  unfold Slice.index_usize
  cases hv : (v.val[i.val]? : Option α) with
  | none => exact absurd hv (by rw [List.getElem?_eq_getElem h]; exact Option.some_ne_none _)
  | some x =>
      have hx : x = getElem v.val i.val h := by
        have heq := List.getElem?_eq_getElem h
        rw [hv] at heq
        exact (Option.some.injEq _ _ ▸ heq)
      simp only [hx]

/-- Monadic successor addition reduces to the wrapped value. -/
theorem uscalar_add_one_eq (i : Std.Usize)
    (h : (i.val + 1 : Nat) ≤ UScalar.cMax UScalarTy.Usize) :
    (i + 1#usize : Result Std.Usize) = ok (UScalar.ofNat (i.val + 1) h) := by
  show Aeneas.Std.UScalar.add i (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hone : ((1#usize : Std.Usize) : Nat) = 1 := rfl
  have hbnd : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize (i.val + 1) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    have hlt : i.val + 1 < 2 ^ UScalarTy.Usize.numBits :=
      Aeneas.Std.UScalar.bound_suffices UScalarTy.Usize (i.val + 1) h
    rw [decide_eq_true_eq]
    exact hlt
  simp only [hone]
  rw [dif_pos hbnd]
  rfl

/-- Auxiliary induction form of `loop0_eq`, on the remaining text length `d`,
processing `s.val.drop i.val`. -/
theorem loop0_eq_aux (d : Nat) (i : Std.Usize) (j : Std.Usize)
    (hpos : i.val + d = s.val.length)
    (hj : j.val ≤ t.val.length)
    (hlen : t.val.length ≤ UScalar.cMax UScalarTy.Usize)
    (hslen : s.val.length ≤ UScalar.cMax UScalarTy.Usize) :
    ∃ J : Std.Usize, J.val = matchCount t.val j.val (s.val.drop i.val) ∧
      append_characters_loop0 s t (Slice.len s) (Slice.len t) i j = ok J := by
  induction d generalizing i j with
  | zero =>
      -- d = 0, so i.val = s.val.length: loop terminates immediately.
      refine ⟨j, ?_, ?_⟩
      · have : s.val.drop i.val = [] := by
          have hi : i.val = s.val.length := by omega
          rw [List.drop_eq_nil_of_le]; omega
        simp only [this, matchCount]
      · rw [append_characters_loop0.eq_def, Aeneas.Std.loop.eq_def]
        have hlt : ¬ (i < (Slice.len s)) := by
          intro hlt
          have hv : i.val < (Slice.len s).val := by exact hlt
          have hlen' : (Slice.len s).val = s.val.length := rfl
          omega
        simp only [append_characters_loop0.body, if_neg hlt, Std.pure_bind]
  | succ d ih =>
      have hilt : i.val < s.val.length := by omega
      have hlen' : (Slice.len s).val = s.val.length := rfl
      have hdrop : s.val.drop i.val = s.val[i.val]'hilt :: s.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hilt
      have hlt : i < (Slice.len s) := by
        show i.val < (Slice.len s).val; rw [hlen']; exact hilt
      -- one reduction step
      rw [append_characters_loop0.eq_def, Aeneas.Std.loop.eq_def]
      simp only [append_characters_loop0.body, if_pos hlt]
      rcases lt_or_ge j.val (t.val.length) with hjlt | hjge
      · -- j < m: one match step
        have hjlt' : j < (Slice.len t) := by
          show j.val < (Slice.len t).val
          rw [show (Slice.len t).val = t.val.length from rfl]; exact hjlt
        simp only [if_pos hjlt']
        -- reduce the index lookups
        rw [index_usize_eq_ok s i hilt, index_usize_eq_ok t j hjlt]
        simp only [Std.pure_bind]
        by_cases heq : (s.val[i.val]'hilt) = (t.val[j.val]'hjlt)
        · -- characters match: j increments
          simp only [heq, if_true]
          have hp1 : (i.val + 1 : Nat) ≤ UScalar.cMax UScalarTy.Usize := by
            have := hslen; omega
          have hp2 : (j.val + 1 : Nat) ≤ UScalar.cMax UScalarTy.Usize := by
            have := hlen; omega
          -- successor values
          set i' : Std.Usize := UScalar.ofNat (i.val + 1) hp1 with hi'
          set j' : Std.Usize := UScalar.ofNat (j.val + 1) hp2 with hj'
          have hi'val : i'.val = i.val + 1 := rfl
          have hj'val : j'.val = j.val + 1 := rfl
          -- reduce the inner monadic adds
          rw [uscalar_add_one_eq i hp1, uscalar_add_one_eq j hp2]
          -- now the body binds ok values
          simp only [Std.pure_bind]
          have hsucc : i'.val + d = s.val.length := by rw [hi'val]; omega
          obtain ⟨J, hJval, hJloop⟩ := ih i' j' hsucc (by rw [hj'val]; exact hjlt)
          refine ⟨J, ?_, ?_⟩
          · -- matchCount equation: match so j increments
            show J.val = matchCount t.val j.val (s.val.drop i.val)
            rw [hJval]
            have hdropi' : s.val.drop i.val =
                s.val[i.val]'hilt :: s.val.drop (i.val + 1) := hdrop
            conv_lhs => rw [show i'.val = i.val + 1 from hi'val]
            conv_rhs => rw [hdropi']
            show matchCount t.val j'.val (s.val.drop (i.val + 1)) = _
            rw [matchCount]
            have hcond : j.val < t.val.length ∧
                (s.val[i.val]'hilt) == (t.val[j.val]?).getD ⟨97, by norm_num⟩ := by
              refine ⟨hjlt, ?_⟩
              have hget : (t.val[j.val]?).getD ⟨97, by norm_num⟩ = t.val[j.val]'hjlt := by
                rw [List.getElem?_eq_getElem hjlt]; rfl
              rw [hget]; simp [heq]
            rw [if_pos hcond, hj'val]
          · exact hJloop
        · -- characters differ: j stays
          simp only [heq, if_false]
          have hp1 : (i.val + 1 : Nat) ≤ UScalar.cMax UScalarTy.Usize := by
            have := hslen; omega
          have hp2 : (j.val + 1 : Nat) ≤ UScalar.cMax UScalarTy.Usize := by
            have := hlen; omega
          -- successor values
          set i' : Std.Usize := UScalar.ofNat (i.val + 1) hp1 with hi'
          set j' : Std.Usize := UScalar.ofNat (j.val + 1) hp2 with hj'
          have hi'val : i'.val = i.val + 1 := rfl
          have hj'val : j'.val = j.val + 1 := rfl
          -- reduce the inner monadic adds
          rw [uscalar_add_one_eq i hp1]
          -- now the body binds ok values
          simp only [Std.pure_bind]
          have hsucc : i'.val + d = s.val.length := by rw [hi'val]; omega
          obtain ⟨J, hJval, hJloop⟩ := ih i' j hsucc hj
          refine ⟨J, ?_, ?_⟩
          · -- matchCount equation: no match so j unchanged
            have hno : ¬ (j.val < t.val.length ∧
                (s.val[i.val]'hilt) == (t.val[j.val]?).getD ⟨97, by norm_num⟩) := by
              intro hc
              apply heq
              have hget : (t.val[j.val]?).getD ⟨97, by norm_num⟩ = t.val[j.val]'hjlt := by
                rw [List.getElem?_eq_getElem hjlt]; rfl
              rw [hget] at hc
              simpa using hc.2
            -- J.val = matchCount over drop (i+1)
            show J.val = matchCount t.val j.val (s.val.drop i.val)
            rw [hJval]
            -- LHS: drop i' = drop (i+1)
            have hdropi' : s.val.drop i.val =
                s.val[i.val]'hilt :: s.val.drop (i.val + 1) := hdrop
            conv_lhs => rw [show i'.val = i.val + 1 from hi'val]
            conv_rhs => rw [hdropi']
            -- RHS unfolds one matchCount step; condition is false
            show matchCount t.val j.val (s.val.drop (i.val + 1)) = _
            rw [matchCount]
            rw [if_neg hno]
          · exact hJloop
      · -- j ≥ m, so j.val = m: loop terminates with result j
        have hjm : j.val = t.val.length := le_antisymm hj hjge
        refine ⟨j, ?_, ?_⟩
        · -- matchCount stays at m since j ≥ t.length
          rw [hdrop]
          symm
          show matchCount t.val j.val (s.val[i.val]'hilt :: s.val.drop (i.val + 1)) = j.val
          have hconst : ∀ (L : List Std.U8),
              matchCount t.val j.val L = j.val := by
            intro L
            induction L generalizing j with
            | nil => simp only [matchCount]
            | cons c rest ih =>
                simp only [matchCount]
                split
                · rename_i hc
                  exact absurd hc.1 (by omega)
                · exact ih j hj hjge hjm
          exact hconst _
        · have hnlt : ¬ (j < (Slice.len t)) := by
            intro hlt2
            have : j.val < (Slice.len t).val := by exact hlt2
            rw [show (Slice.len t).val = t.val.length from rfl] at this
            omega
          simp only [if_neg hnlt, Std.pure_bind]

/-- The numeric value of `cMax` for `I64`. -/
theorem cMax_I64_eq : IScalar.cMax IScalarTy.I64 = 9223372036854775807 := by
  show Aeneas.Std.I64.rMax = _; rfl

/-- The numeric value of `cMin` for `I64`. -/
theorem cMin_I64_eq : IScalar.cMin IScalarTy.I64 = -9223372036854775808 := by
  show Aeneas.Std.I64.rMin = _; rfl

/-- The numeric value of `cMax` for `Usize`. -/
theorem cMax_Usize_eq : UScalar.cMax UScalarTy.Usize = 4294967295 := by rfl

/-- Monadic successor addition on `I64` reduces to the wrapped value, when the
result stays within the scalar range. -/
theorem isScalar_add_one_eq (result : Std.I64)
    (hmin : IScalar.cMin IScalarTy.I64 ≤ (result.val : ℤ) + 1)
    (hmax : (result.val : ℤ) + 1 ≤ IScalar.cMax IScalarTy.I64) :
    (result + 1#i64 : Result Std.I64)
      = ok (IScalar.ofIntCore ((result.val : ℤ) + 1)
          (IScalar.bound_suffices IScalarTy.I64 _ ⟨hmin, hmax⟩)) := by
  show Aeneas.Std.IScalar.add result (1#i64) = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hone : ((1#i64 : Std.I64).val : ℤ) = 1 :=
    Aeneas.Std.IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 1
      (by rw [cMin_I64_eq, cMax_I64_eq]; constructor <;> norm_num))
  have hbnd : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 ((result.val : ℤ) + 1) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [decide_eq_true_eq]
    exact IScalar.bound_suffices IScalarTy.I64 _ ⟨hmin, hmax⟩
  simp only [hone]
  rw [dif_pos hbnd]
  rfl

/-- Characterization of the second loop: it counts up from `j` towards `m`,
adding one to the result at each step.  Returns the resulting value `r` together
with the description `(r.val : ℤ) = result.val + (m - j)`. -/
theorem loop1_eq (m j : Std.Usize) (result : Std.I64)
    (hj : j.val ≤ m.val) (hm : m.val ≤ UScalar.cMax UScalarTy.Usize)
    (hres : result.val ≤ j.val) (hnn : (0 : ℤ) ≤ result.val) :
    ∃ r : Std.I64, append_characters_loop1 m j result = ok r ∧
      (r.val : ℤ) = (result.val : ℤ) + ((m.val - j.val : ℕ) : ℤ) := by
  generalize hd : m.val - j.val = d
  induction d generalizing j result with
  | zero =>
      have hjm : j.val = m.val := by omega
      refine ⟨result, ?_, ?_⟩
      · rw [append_characters_loop1.eq_def, Aeneas.Std.loop.eq_def]
        have hnlt : ¬ (j < m) := by
          intro hlt; have : j.val < m.val := hlt; omega
        simp only [append_characters_loop1.body, if_neg hnlt, Std.pure_bind]
      · simp
  | succ d ih =>
      have hjval : j.val < m.val := by omega
      have hjm1 : j.val + 1 ≤ m.val := by omega
      have hlt : j < m := (UScalar.lt_equiv j m).mpr hjval
      have hj1 : (j.val + 1 : Nat) ≤ UScalar.cMax UScalarTy.Usize := by
        have := hm; have := hj; omega
      have hmin : IScalar.cMin IScalarTy.I64 ≤ (result.val : ℤ) + 1 := by
        rw [cMin_I64_eq]; linarith
      have hmax : (result.val : ℤ) + 1 ≤ IScalar.cMax IScalarTy.I64 := by
        rw [cMax_I64_eq]
        have hm4 : m.val ≤ 4294967295 := by rw [← cMax_Usize_eq]; exact hm
        have hjm1Z : (j.val : ℤ) + 1 ≤ (m.val : ℤ) := by exact_mod_cast hjm1
        have hmZ : (m.val : ℤ) ≤ 4294967295 := by exact_mod_cast hm4
        have hrZ : (result.val : ℤ) ≤ (j.val : ℤ) := by exact_mod_cast hres
        linarith
      rw [append_characters_loop1.eq_def, Aeneas.Std.loop.eq_def]
      simp only [append_characters_loop1.body, if_pos hlt,
        uscalar_add_one_eq j hj1, isScalar_add_one_eq result hmin hmax,
        Std.pure_bind]
      -- now the goal is append_characters_loop1 m (ofNat (j+1)) (ofIntCore ...) = ...
      set j' : Std.Usize := UScalar.ofNat (j.val + 1) hj1 with hj'def
      set r' : Std.I64 := IScalar.ofIntCore ((result.val : ℤ) + 1)
        (IScalar.bound_suffices IScalarTy.I64 _ ⟨hmin, hmax⟩) with hr'def
      have hj'val : j'.val = j.val + 1 := rfl
      have hr'val : (r'.val : ℤ) = (result.val : ℤ) + 1 :=
        Aeneas.Std.IScalar.ofInt_val_eq _
      obtain ⟨r, hrloop, hrval⟩ := ih j' r' (by rw [hj'val]; omega)
        (by rw [hr'val, hj'val]; omega) (by rw [hr'val]; linarith) (by omega)
      refine ⟨r, hrloop, ?_⟩
      rw [hrval]
      push_cast
      rw [hr'val]; push_cast; ring

/-- Full characterization of `append_characters`: it returns `ok r` with
`(r.val : ℤ) = (len t) - matchCount t 0 s`, provided the lengths fit in a
`Usize`. -/
theorem append_characters_eq (hlen : t.val.length ≤ UScalar.cMax UScalarTy.Usize)
    (hslen : s.val.length ≤ UScalar.cMax UScalarTy.Usize) :
    ∃ r : Std.I64, append_characters s t = ok r ∧
      (r.val : ℤ) = ((t.val.length - matchCount t.val 0 s.val : ℕ) : ℤ) := by
  obtain ⟨Js, hJsval, hJsloop⟩ :=
    loop0_eq_aux s t s.val.length (0#usize) (0#usize) (by simp) (by simp) hlen hslen
  have hJs0 : Js.val = matchCount t.val 0 s.val := by
    rw [hJsval]; simp
  have hzero : (0#i64 : Std.I64).val = 0 := rfl
  obtain ⟨r, hrloop, hrval⟩ :=
    loop1_eq (Slice.len t) Js (0#i64)
      (by rw [hJs0]; exact matchCount_le_length t (Nat.zero_le _) s.val)
      hlen (by rw [hJs0, hzero]; exact Int.natCast_nonneg _) (by rw [hzero])
  refine ⟨r, ?_, ?_⟩
  · have hdef : append_characters s t =
        append_characters_loop0 s t (Slice.len s) (Slice.len t) (0#usize) (0#usize) >>=
          (fun j => append_characters_loop1 (Slice.len t) j (0#i64)) := rfl
    rw [hdef, hJsloop,
      show ((ok Js : Result Std.Usize) >>=
            (fun j => append_characters_loop1 (Slice.len t) j (0#i64)))
          = Std.bind (ok Js)
            (fun j => append_characters_loop1 (Slice.len t) j (0#i64)) from rfl,
      bind_ok]
    exact hrloop
  · rw [hrval]
    have hlenval : (Slice.len t).val = t.val.length := rfl
    have hJsval2 : Js.val = matchCount t.val 0 s.val := hJs0
    simp only [hlenval, hJsval2, hzero]
    push_cast
    ring_nf

end Aegis.Spec12Model

end -- Aegis.AppendCharactersModel

/-!
# Specifications of `Aegis.AppendCharacters.append_characters`

LeetCode problem `append-characters-to-string-to-make-subsequence`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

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
  intro v hv1 hv2 hv_lower hpref r_s r_v hcs hcv
  -- length bounds
  have hlen : t.val.length ≤ UScalar.cMax UScalarTy.Usize := by
    rw [Aegis.Spec12Model.cMax_Usize_eq]; omega
  have hslen : s.val.length ≤ UScalar.cMax UScalarTy.Usize := by
    rw [Aegis.Spec12Model.cMax_Usize_eq]; omega
  have hvlen : v.val.length ≤ UScalar.cMax UScalarTy.Usize := by
    rw [Aegis.Spec12Model.cMax_Usize_eq]; omega
  -- characterize the result for s
  obtain ⟨rs', hrs'_eq, hrs'_val⟩ :=
    Aegis.Spec12Model.append_characters_eq (s := s) t hlen hslen
  -- characterize the result for v
  obtain ⟨rv', hcv'_eq, hcv'_val⟩ :=
    Aegis.Spec12Model.append_characters_eq (s := v) t hlen hvlen
  -- identify the actual results via ok-injectivity
  have hrs : r_s = rs' := by
    have := hcs.symm.trans hrs'_eq
    exact (Result.ok_injective this)
  have hrv : r_v = rv' := by
    have := hcv.symm.trans hcv'_eq
    exact (Result.ok_injective this)
  -- prefix decomposition: s.val ++ extra = v.val
  obtain ⟨extra, hextra⟩ := hpref
  -- matchCount monotonicity
  have hmono :
      Aegis.Spec12Model.matchCount t.val 0 s.val ≤
        Aegis.Spec12Model.matchCount t.val 0 v.val := by
    rw [← hextra]
    exact Aegis.Spec12Model.matchCount_mono_append t.val 0 s.val extra
  -- matchCount ≤ len t
  have hms : Aegis.Spec12Model.matchCount t.val 0 s.val ≤ t.val.length :=
    Aegis.Spec12Model.matchCount_le_length t (Nat.zero_le _) s.val
  have hmv : Aegis.Spec12Model.matchCount t.val 0 v.val ≤ t.val.length :=
    Aegis.Spec12Model.matchCount_le_length t (Nat.zero_le _) v.val
  rw [hrs, hrv]
  -- now compare via the integer formulas
  have hsZ : (rs'.val : ℤ) =
      ((t.val.length - Aegis.Spec12Model.matchCount t.val 0 s.val : ℕ) : ℤ) := hrs'_val
  have hvZ : (rv'.val : ℤ) =
      ((t.val.length - Aegis.Spec12Model.matchCount t.val 0 v.val : ℕ) : ℤ) := hcv'_val
  -- cast the nat-subtractions and use omega
  have key : (rv'.val : ℤ) ≤ (rs'.val : ℤ) := by
    rw [hsZ, hvZ]
    have hmsZ : (Aegis.Spec12Model.matchCount t.val 0 s.val : ℤ) ≤ (t.val.length : ℤ) := by
      exact_mod_cast hms
    have hmvZ : (Aegis.Spec12Model.matchCount t.val 0 v.val : ℤ) ≤ (t.val.length : ℤ) := by
      exact_mod_cast hmv
    have hmonoZ :
        (Aegis.Spec12Model.matchCount t.val 0 s.val : ℤ) ≤
          (Aegis.Spec12Model.matchCount t.val 0 v.val : ℤ) := by
      exact_mod_cast hmono
    push_cast [Nat.cast_sub hms, Nat.cast_sub hmv]
    linarith
  exact key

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
