import Aegis.AppendCharacters.Code.Funs

/-
Proof of `spec_8` (append-characters-to-string-to-make-subsequence).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.AppendCharacters.append_characters`

LeetCode problem `append-characters-to-string-to-make-subsequence`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

set_option linter.deprecated false
set_option linter.unusedVariables false

namespace Dev.AppendChar

open Aegis.AppendCharacters

/-! ## Semantic characterization of `append_characters` -/

/-- The value of `ofNatCore` is the natural number it was built from. -/
theorem val_ofNatCore {ty : UScalarTy} (x : ℕ) (h : x < 2 ^ ty.numBits) :
    (UScalar.ofNatCore x h).val = x := rfl

/-- Any `Usize` value is strictly below `2 ^ numBits`. -/
theorem val_lt_numBits (a : Usize) : a.val < 2 ^ UScalarTy.Usize.numBits :=
  UScalar.hmax a

/-- The value of `UScalar.ofNat 1` is `1`. -/
theorem val_ofNat_one :
    (UScalar.ofNat 1 (by
      decide : (1 : ℕ) ≤ UScalar.cMax UScalarTy.Usize)).val = 1 := rfl

/-- Evaluating `a + 1#usize` in the Result monad yields `ok` of the value
`a.val + 1`, provided no overflow occurs. -/
theorem usucc_val (a : Usize) (h : a.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (a + 1#usize : Result Usize) = ok (UScalar.ofNatCore (a.val + 1) (by omega)) := by
  show UScalar.add a (UScalar.ofNat 1 _) = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  have hb : UScalar.check_bounds UScalarTy.Usize
      (a.val + (UScalar.ofNat 1 (by
        decide : (1 : ℕ) ≤ UScalar.cMax UScalarTy.Usize)).val) = true := by
    unfold UScalar.check_bounds
    simp only [val_ofNat_one]
    simp only [decide_eq_true_eq]
    omega
  rw [dif_pos hb]
  rfl

/-- One-step unfolding of loop 0. -/
theorem loop0_step (s t : Slice U8) (n m i j : Usize) :
    append_characters_loop0 s t n m i j =
      (do
        let r ← append_characters_loop0.body s t n m i j
        match r with
          | ControlFlow.cont x => append_characters_loop0 s t n m x.1 x.2
          | ControlFlow.done x => ok x) := by
  show Aeneas.Std.loop _ (i, j) = _
  unfold Aeneas.Std.loop
  dsimp only
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- In-bounds evaluation of `Slice.index_usize`. -/
theorem index_usize_eq (s : Slice U8) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val.get ⟨i.val, h⟩) := by
  unfold Slice.index_usize
  have key : s[i]? = some (s.val.get ⟨i.val, h⟩) := by
    show (s.val)[i.val]? = some (s.val.get ⟨i.val, h⟩)
    simp [List.get_eq_getElem]
  rw [key]

/-- Greedy count: length of the prefix of `t` matched while scanning `s`
from index `i`, starting the match at index `j` of `t`. -/
def countAux (s : List Std.U8) (i : Nat) (t : List Std.U8) (j : Nat) : Nat :=
  if h : i < s.length then
    if j < t.length ∧ t[j]? = some (s[i]'h) then countAux s (i+1) t (j+1)
    else countAux s (i+1) t j
  else j

/-- If `j` already past the end of `t`, no more characters are matched. -/
theorem countAux_eq_of_le (s : List Std.U8) (i : Nat) (t : List Std.U8) (j : Nat)
    (hj : t.length ≤ j) : countAux s i t j = j := by
  induction hd : (s.length - i) using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    unfold countAux
    by_cases hi : i < s.length
    · rw [dif_pos hi]
      rw [if_neg (by omega)]
      exact ih (s.length - (i+1)) (by omega) (i+1) rfl
    · rw [dif_neg hi]

/-- Recursion step for a matching character. -/
theorem countAux_step_match (s t : List Std.U8) (i j : Nat)
    (hi : i < s.length) (hj : j < t.length)
    (heq : t[j]? = some (s[i]'hi)) :
    countAux s i t j = countAux s (i + 1) t (j + 1) := by
  conv_lhs => rw [countAux]
  rw [dif_pos hi, if_pos ⟨hj, heq⟩]

/-- Recursion step when past the end of `s`. -/
theorem countAux_step_done_s (s t : List Std.U8) (i j : Nat)
    (hi : ¬ i < s.length) :
    countAux s i t j = j := by
  conv_lhs => rw [countAux]
  rw [dif_neg hi]

/-- Recursion step for a non-matching character (within `s`). -/
theorem countAux_step_nomatch (s t : List Std.U8) (i j : Nat)
    (hi : i < s.length) (hj : ¬ (j < t.length ∧ t[j]? = some (s[i]'hi))) :
    countAux s i t j = countAux s (i + 1) t j := by
  conv_lhs => rw [countAux]
  rw [dif_pos hi, if_neg hj]

/-- Loop 0 computes `countAux`. -/
theorem loop0_eq_countAux (s t : Slice U8) (n m i j : Usize)
    (hn : n.val = s.val.length) (hm : m.val = t.val.length)
    (hin : i.val ≤ n.val) (hn_lt : n.val < 2 ^ UScalarTy.Usize.numBits)
    (hm_lt : m.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ jf : Usize, append_characters_loop0 s t n m i j = ok jf ∧ jf.val = countAux s.val i.val t.val j := by
  induction hd : (n.val - i.val) using Nat.strong_induction_on generalizing i j with
  | _ d ih =>
    rw [loop0_step]
    unfold append_characters_loop0.body
    by_cases hln : i.val < n.val
    · -- i < n
      have hi : i < n := by rw [UScalar.lt_equiv]; exact hln
      by_cases hjm : j.val < m.val
      · -- j < m : compare bytes
        have hi_bound : i.val < s.val.length := by rw [← hn]; exact hln
        have hj_bound : j.val < t.val.length := by rw [← hm]; exact hjm
        have hjm_us : j < m := by rw [UScalar.lt_equiv]; exact hjm
        rw [index_usize_eq s i hi_bound, index_usize_eq t j hj_bound]
        rw [if_pos hi, if_pos hjm_us]
        simp only [bind_ok]
        have hget_s : s.val[i.val]'hi_bound = (s.val.get ⟨i.val, hi_bound⟩ : Std.U8) :=
          List.get_eq_getElem
        have hget_t : t.val[j.val]'hj_bound = (t.val.get ⟨j.val, hj_bound⟩ : Std.U8) :=
          List.get_eq_getElem
        by_cases heq : (s.val.get ⟨i.val, hi_bound⟩ : Std.U8)
            = (t.val.get ⟨j.val, hj_bound⟩ : Std.U8)
        · -- match: j increments
          rw [if_pos heq]
          have hi1 : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
          have hj1 : j.val + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
          rw [usucc_val i hi1, usucc_val j hj1]
          simp only [bind_ok]
          have hi3val : (UScalar.ofNatCore (i.val + 1) (by omega)).val = i.val + 1 :=
            val_ofNatCore _ _
          have hj1val : (UScalar.ofNatCore (j.val + 1) (by omega)).val = j.val + 1 :=
            val_ofNatCore _ _
          have hle : (UScalar.ofNatCore (i.val + 1) (by omega)).val ≤ n.val := by
            rw [hi3val]; omega
          have hsub : n.val - (UScalar.ofNatCore (i.val + 1) (by omega)).val
              = n.val - (i.val + 1) := by rw [hi3val]
          have hbd : n.val - (i.val + 1) < d := by omega
          obtain ⟨jf, hj1eq, hjval⟩ :=
            ih (n.val - (i.val + 1)) hbd
              (UScalar.ofNatCore (i.val + 1) (by omega))
              (UScalar.ofNatCore (j.val + 1) (by omega))
              hle hsub
          refine ⟨jf, hj1eq, ?_⟩
          rw [hjval, hi3val, hj1val]
          conv_rhs => rw [countAux]
          rw [dif_pos hi_bound, if_pos ⟨hj_bound, by
            rw [List.getElem?_eq_getElem hj_bound, hget_s, heq, ← hget_t]⟩]
        · -- no match: j stays
          rw [if_neg heq]
          have hi1 : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
          rw [usucc_val i hi1]
          simp only [bind_ok]
          have hi3val : (UScalar.ofNatCore (i.val + 1) (by omega)).val = i.val + 1 :=
            val_ofNatCore _ _
          have hle : (UScalar.ofNatCore (i.val + 1) (by omega)).val ≤ n.val := by
            rw [hi3val]; omega
          have hsub : n.val - (UScalar.ofNatCore (i.val + 1) (by omega)).val
              = n.val - (i.val + 1) := by rw [hi3val]
          obtain ⟨jf, hj1eq, hjval⟩ :=
            ih (n.val - (i.val + 1)) (by omega)
              (UScalar.ofNatCore (i.val + 1) (by omega)) j
              hle hsub
          refine ⟨jf, hj1eq, ?_⟩
          rw [hjval, hi3val]
          conv_rhs => rw [countAux]
          rw [dif_pos hi_bound, if_neg (by
            rintro ⟨_, hmatch⟩
            apply heq
            rw [List.getElem?_eq_getElem hj_bound] at hmatch
            rw [hget_s, hget_t] at hmatch
            exact (Option.some.injEq _ _ ▸ hmatch).symm)]
      · -- j ≥ m : done j
        have hjm' : ¬ j < m := by rw [UScalar.lt_equiv]; omega
        rw [if_pos hi, if_neg hjm']
        have hcount : countAux s.val i.val t.val j = j.val :=
          countAux_eq_of_le s.val i.val t.val j.val (by rw [← hm]; omega)
        refine ⟨j, ?_, ?_⟩
        · simp only [bind_ok]
        · rw [hcount]
    · -- i ≥ n : done j
      have hi : ¬ i < n := by
        rw [UScalar.lt_equiv]; omega
      rw [if_neg hi]
      have hcount : countAux s.val i.val t.val j = j.val := by
        unfold countAux
        rw [dif_neg (by rw [← hn]; omega)]
      refine ⟨j, ?_, ?_⟩
      · simp only [bind_ok]
      · rw [hcount]

/-- The `numBits` of `I64` is `64`. -/
theorem numBits_I64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl

/-- The value of the `I64` one literal is `1`. -/
theorem val_one_i64 : (1#i64 : Std.I64).val = 1 := rfl

/-- The value of an `I64` is bounded above by `2 ^ 63`. -/
theorem val_lt_2_63 (a : Std.I64) : a.val < 2 ^ 63 := by
  have := Aeneas.Std.IScalar.hmax a
  simpa [numBits_I64] using this

/-- Evaluating `a + 1#i64` in the Result monad yields `ok` of the value
`a.val + 1`, provided `a.val ≥ 0` and no overflow occurs. -/
theorem iusucc_val (a : Std.I64) (hpos : 0 ≤ a.val) (h : a.val + 1 < 2 ^ 63) :
    (a + 1#i64 : Result Std.I64) =
      ok (Aeneas.Std.IScalar.ofIntCore (a.val + 1)
        ⟨by simp; omega, by simpa [numBits_I64] using h⟩) := by
  show Aeneas.Std.IScalar.add a (1#i64) = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64
      (a.val + (1#i64 : Std.I64).val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    simp only [decide_eq_true_eq, val_one_i64, numBits_I64]
    constructor <;> omega
  rw [dif_pos hb]
  rfl

/-- One-step unfolding of loop 1. -/
theorem loop1_step (m : Usize) (j : Usize) (result : Std.I64) :
    append_characters_loop1 m j result =
      (do
        let r ← append_characters_loop1.body m j result
        match r with
          | ControlFlow.cont x => append_characters_loop1 m x.1 x.2
          | ControlFlow.done x => ok x) := by
  show Aeneas.Std.loop _ (j, result) = _
  unfold Aeneas.Std.loop
  dsimp only
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- Bounds on an integer value to feed `ofIntCore` for `I64`. -/
theorem i64_bounds (x : ℤ) (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) :
    -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) := by
  rw [numBits_I64]; constructor <;> omega

/-- The value of `ofIntCore x h` is `x`, when `0 ≤ x < 2 ^ 63`. -/
theorem val_ofIntCore_of_lt (x : ℤ) (hx : 0 ≤ x) (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) :
    (Aeneas.Std.IScalar.ofIntCore x
      (i64_bounds x h1 h2)).val = x := by
  have hmod : x % 2 ^ 64 = x := by
    apply Int.emod_eq_of_lt
    · omega
    · have : (2 : ℤ) ^ 63 ≤ 2 ^ 64 := by norm_num
      omega
  have hlt : (x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat < 2 ^ 63 := by
    have : (x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat = x.toNat := by
      rw [numBits_I64, hmod]
    rw [this]
    omega
  have hval : (Aeneas.Std.IScalar.ofIntCore x
      (i64_bounds x h1 h2)).val
      = ((x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat : ℤ) := by
    apply BitVec.toInt_eq_toNat_of_lt
    show 2 * (x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat
      < 2 ^ Aeneas.Std.IScalarTy.I64.numBits
    rw [numBits_I64]
    omega
  rw [hval]
  have : (x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat = x.toNat := by
    rw [numBits_I64, hmod]
  rw [this]
  omega

/-- Loop 1 counts up from `r0` to `m`, starting at index `j0`, and returns
the value `r0.val + (m.val - j0.val)`, provided `j0.val ≤ m.val`. -/
theorem loop1_eq (m : Usize) (j0 : Usize) (r0 : Std.I64)
    (hjm : j0.val ≤ m.val) (hm_lt : m.val < 2 ^ UScalarTy.Usize.numBits)
    (hm63 : m.val < 2 ^ 63) (hr0 : 0 ≤ r0.val)
    (hr0_bound : r0.val + (m.val - j0.val) < 2 ^ 63) :
    ∃ rf : Std.I64, append_characters_loop1 m j0 r0 = ok rf ∧
      rf.val = r0.val + (m.val - j0.val) := by
  induction hd : (m.val - j0.val) using Nat.strong_induction_on generalizing j0 r0 with
  | _ d ih =>
    rw [loop1_step]
    unfold append_characters_loop1.body
    by_cases hjm' : j0.val < m.val
    · -- j0 < m : increment
      have hjm_us : j0 < m := by rw [UScalar.lt_equiv]; exact hjm'
      rw [if_pos hjm_us]
      have hr0pos : 0 ≤ r0.val := hr0
      have hr0lt : r0.val + 1 < 2 ^ 63 := by omega
      rw [iusucc_val r0 hr0pos hr0lt]
      simp only [bind_ok]
      have hj0_lt : j0.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have h1 := hm_lt
        have h2 := hjm'
        omega
      rw [usucc_val j0 hj0_lt]
      simp only [bind_ok]
      have hj01val : (UScalar.ofNatCore (j0.val + 1) hj0_lt).val = j0.val + 1 :=
        val_ofNatCore _ _
      have hle : (UScalar.ofNatCore (j0.val + 1) hj0_lt).val ≤ m.val := by
        rw [hj01val]; omega
      have hlb : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ (r0.val + 1 : ℤ) ∧
          (r0.val + 1 : ℤ) < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) :=
        i64_bounds (r0.val + 1) (by omega) hr0lt
      have hr0new : (0 : ℤ) ≤ (Aeneas.Std.IScalar.ofIntCore (r0.val + 1) hlb).val := by
        rw [val_ofIntCore_of_lt _ (by omega) (by omega) hr0lt]; omega
      obtain ⟨rf, hrfeq, hrfval⟩ :=
        ih (m.val - (j0.val + 1)) (by omega)
          (UScalar.ofNatCore (j0.val + 1) hj0_lt)
          (Aeneas.Std.IScalar.ofIntCore (r0.val + 1) hlb)
          hle hr0new
          (by rw [val_ofIntCore_of_lt _ (by omega) (by omega) hr0lt, hj01val]; omega)
          (by rw [hj01val])
      refine ⟨rf, ?_, ?_⟩
      · exact hrfeq
      · rw [hrfval, val_ofIntCore_of_lt _ (by omega) (by omega) hr0lt]; omega
    · -- j0 ≥ m : done r0
      have hjm' : ¬ j0 < m := by rw [UScalar.lt_equiv]; omega
      rw [if_neg hjm']
      refine ⟨r0, ?_, ?_⟩
      · simp only [bind_ok]
      · omega

/-! ## Subsequence reasoning -/

theorem sublist_of_embedding {p s : List Std.U8}
    (f : Fin p.length → Fin s.length) (hmono : StrictMono f)
    (hget : ∀ j : Fin p.length, s.get (f j) = p.get j) :
    List.Sublist p s := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨OrderEmbedding.ofStrictMono f hmono, ?_⟩
  intro ix
  exact (hget ix).symm

/-- `countAux s i t j` never goes below `j`. -/
theorem le_countAux (s t : List Std.U8) (i j : Nat) :
    j ≤ countAux s i t j := by
  induction hd : (s.length - i) using Nat.strong_induction_on generalizing i j with
  | _ d ih =>
    unfold countAux
    by_cases hi : i < s.length
    · rw [dif_pos hi]
      by_cases hc : j < t.length ∧ t[j]? = some (s[i]'hi)
      · rw [if_pos hc]
        exact le_trans (Nat.le_succ j) (ih (s.length - (i+1)) (by omega) (i+1) (j+1) rfl)
      · rw [if_neg hc]
        exact ih (s.length - (i+1)) (by omega) (i+1) j rfl
    · rw [dif_neg hi]

/-- `countAux s i t j` never exceeds the length of `t`, provided `j ≤ t.length`. -/
theorem countAux_le_length (s t : List Std.U8) (i j : Nat) (hj : j ≤ t.length) :
    countAux s i t j ≤ t.length := by
  induction hd : (s.length - i) using Nat.strong_induction_on generalizing i j with
  | _ d ih =>
    unfold countAux
    by_cases hi : i < s.length
    · rw [dif_pos hi]
      by_cases hc : j < t.length ∧ t[j]? = some (s[i]'hi)
      · rw [if_pos hc]
        have := ih (s.length - (i+1)) (by omega) (i+1) (j+1) (by omega)
        omega
      · rw [if_neg hc]
        exact ih (s.length - (i+1)) (by omega) (i+1) j hj rfl
    · rw [dif_neg hi]; exact hj

/-- The greedy count gives a sublist embedding of the matched prefix of `t`
into the suffix of `s` scanned from index `i`. -/
theorem countAux_sublist (s t : List Std.U8) (i j : Nat) :
    List.Sublist ((t.drop j).take (countAux s i t j - j)) (s.drop i) := by
  induction hd : (s.length - i) using Nat.strong_induction_on generalizing i j with
  | _ d ih =>
    unfold countAux
    by_cases hi : i < s.length
    · rw [dif_pos hi]
      by_cases hc : j < t.length ∧ t[j]? = some (s[i]'hi)
      · -- match: both heads equal, recurse
        rw [if_pos hc]
        obtain ⟨hj, heq⟩ := hc
        set jf := countAux s (i+1) t (j+1) with hjf
        have hjle : j + 1 ≤ jf := le_countAux s t (i+1) (j+1)
        have hdtake : (t.drop j).take (jf - j)
            = t[j]'hj :: ((t.drop (j+1)).take (jf - (j+1))) := by
          have hdrop : t.drop j = t[j]'hj :: t.drop (j+1) :=
            List.drop_eq_getElem_cons hj
          rw [hdrop]
          rw [show jf - j = (jf - (j+1)) + 1 from by omega]
          rw [List.take_cons]
          · congr 1
          · omega
        have hsdrop : s.drop i = s[i]'hi :: s.drop (i+1) :=
          List.drop_eq_getElem_cons hi
        rw [hdtake, hsdrop]
        have hhead : t[j]'hj = s[i]'hi := by
          rw [List.getElem?_eq_getElem hj] at heq
          exact (Option.some.injEq _ _ ▸ heq)
        rw [hhead]
        exact List.Sublist.cons_cons _ (ih (s.length - (i+1)) (by omega) (i+1) (j+1) rfl)
      · -- no match: count unchanged, embedding into drop i s via prepend
        rw [if_neg hc]
        have hrec := ih (s.length - (i+1)) (by omega) (i+1) j rfl
        rw [List.drop_eq_getElem_cons hi]
        exact hrec.cons _
    · rw [dif_neg hi]
      simp only [Nat.sub_self, List.take_zero]
      exact List.nil_sublist _

/-- The full list `t` is a sublist of `s` concatenated with the suffix of `t`
starting at the greedy-match count `countAux s 0 t 0`. -/
theorem countAux_sublist_full (s t : List Std.U8) :
    List.Sublist t (s ++ t.drop (countAux s 0 t 0)) := by
  have hjf : countAux s 0 t 0 - 0 = countAux s 0 t 0 := by omega
  have htake : (t.drop 0).take (countAux s 0 t 0 - 0) = t.take (countAux s 0 t 0) := by
    rw [List.drop_zero, hjf]
  have hsub1 : List.Sublist (t.take (countAux s 0 t 0)) s := by
    have := countAux_sublist s t 0 0
    rwa [List.drop_zero, hjf] at this
  have hsub2 : List.Sublist (t.drop (countAux s 0 t 0)) (t.drop (countAux s 0 t 0)) :=
    List.Sublist.refl _
  have hsplit : t = t.take (countAux s 0 t 0) ++ t.drop (countAux s 0 t 0) :=
    (List.take_append_drop _ _).symm
  conv_lhs => rw [hsplit]
  exact (List.sublist_append_iff.mpr ⟨_, _, rfl, hsub1, hsub2⟩)

/-- Bridge: a Mathlib sublist embedding yields an explicit strictly-monotone
embedding `Fin p.length → Fin s.length` with the get-equation. -/
theorem exists_fin_embedding_of_sublist {p s : List Std.U8}
    (h : List.Sublist p s) :
    ∃ f : Fin p.length → Fin s.length, StrictMono f ∧
      ∀ j : Fin p.length, s.get (f j) = p.get j := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq] at h
  obtain ⟨g, hg⟩ := h
  refine ⟨fun j => g j, g.strictMono, ?_⟩
  intro j
  exact (hg j).symm

end Dev.AppendChar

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
  intro r hr
  have hlen_s : (Slice.len s).val = s.val.length := by rfl
  have hlen_t : (Slice.len t).val = t.val.length := by rfl
  -- bounds
  have hn_lt : (Slice.len s).val < 2 ^ UScalarTy.Usize.numBits := Dev.AppendChar.val_lt_numBits _
  have hm_lt : (Slice.len t).val < 2 ^ UScalarTy.Usize.numBits := Dev.AppendChar.val_lt_numBits _
  have hm63 : (Slice.len t).val < 2 ^ 63 := by
    rw [hlen_t]; have := ht_max; omega
  -- step 0: loop0 computes countAux
  obtain ⟨jf, hjf0, hjfval⟩ :=
    Dev.AppendChar.loop0_eq_countAux s t (Slice.len s) (Slice.len t)
      0#usize 0#usize hlen_s hlen_t (by simp) hn_lt hm_lt
  -- the value jf.val equals the greedy count
  have hjf_count : jf.val = Dev.AppendChar.countAux s.val 0 t.val 0 := by
    simpa using hjfval
  -- rewrite the do-bind in hr
  have hr0 : Aegis.AppendCharacters.append_characters_loop1 (Slice.len t) jf 0#i64 = ok r := by
    have hdef : Aegis.AppendCharacters.append_characters s t =
        (do
          let j ← Aegis.AppendCharacters.append_characters_loop0 s t (Slice.len s) (Slice.len t) 0#usize 0#usize
          Aegis.AppendCharacters.append_characters_loop1 (Slice.len t) j 0#i64) := rfl
    rw [hdef, hjf0] at hr
    simpa using hr
  -- bounds for loop1
  have hjm : jf.val ≤ t.val.length := by
    rw [hjf_count]
    exact Dev.AppendChar.countAux_le_length s.val t.val 0 0 (by omega)
  have hr0val : (0#i64 : Std.I64).val = 0 := rfl
  have hr0_bound : (0#i64 : Std.I64).val + ((Slice.len t).val - jf.val) < 2 ^ 63 := by
    rw [hr0val]; omega
  obtain ⟨rf, hrf1, hrfval⟩ :=
    Dev.AppendChar.loop1_eq (Slice.len t) jf 0#i64 hjm hm_lt hm63 (by rw [hr0val]) hr0_bound
  -- combine: append_characters s t = ok rf, hence r = rf
  have hcombine : Aegis.AppendCharacters.append_characters s t = ok rf := by
    have hdef : Aegis.AppendCharacters.append_characters s t =
        (do
          let j ← Aegis.AppendCharacters.append_characters_loop0 s t (Slice.len s) (Slice.len t) 0#usize 0#usize
          Aegis.AppendCharacters.append_characters_loop1 (Slice.len t) j 0#i64) := rfl
    rw [hdef, hjf0, bind_ok, hrf1]
  have hreq : r = rf := by
    have heq : (ok r : Result Std.I64) = ok rf := by rw [← hr, hcombine]
    simpa using heq
  refine ⟨jf.val, ?_, ?_, ?_⟩
  · -- k ≤ len t
    rw [hjf_count]
    exact Dev.AppendChar.countAux_le_length s.val t.val 0 0 (by omega)
  · -- (k : Int) = len t - r.val
    have hr_val : r.val = (Slice.len t).val - jf.val := by
      rw [hreq, hrfval, hr0val]; omega
    rw [hr_val, hlen_t]
    have hle : jf.val ≤ t.val.length := by
      rw [hjf_count]
      exact Dev.AppendChar.countAux_le_length s.val t.val 0 0 (by omega)
    push_cast
    omega
  · -- SubseqOf
    have hsub : List.Sublist t.val (s.val ++ t.val.drop (Dev.AppendChar.countAux s.val 0 t.val 0)) :=
      Dev.AppendChar.countAux_sublist_full s.val t.val
    rw [← hjf_count] at hsub
    obtain ⟨f, hmono, hget⟩ := Dev.AppendChar.exists_fin_embedding_of_sublist hsub
    exact ⟨f, hmono, hget⟩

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
