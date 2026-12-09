import Aegis.CheckString.Code.Funs

/-
Proof of `spec_3` (check-if-all-as-appears-before-all-bs).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckString.Correctness

/-!
# Correctness of `check_string`

This module characterizes the behaviour of `Aegis.CheckString.check_string_loop`
and derives the specifications used in `Specs.lean`.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.CheckString

#check @bind_ok

/-- The address scalar width is at least `32` bits. -/
theorem usize_numBits_ge : 32 ≤ UScalarTy.Usize.numBits :=
  System.Platform.le_numBits

/-- The "no bad pair" predicate on the suffix of `s` starting at index `i`
(as a natural number), with a carry-in `seen_b` flag.  `NoBad s i seen_b` holds
when, in the suffix `s[i … len-1]`, there is no index `q` with `s[q] = 97` that
is preceded (strictly) by an index `p` with `s[p] = 98`, and additionally, if
`seen_b` is true, there is no `97` at all in the suffix. -/
def NoBad (s : Slice Std.U8) (i : ℕ) (seen_b : Bool) : Prop :=
  (∀ p q : ℕ, i ≤ p → p < q → q < s.val.length →
      (s.val[p]?).map (fun x => x.val) = some 98 → (s.val[q]?).map (fun x => x.val) = some 97 → False) ∧
  (seen_b = true → ∀ q : ℕ, i ≤ q → q < s.val.length → (s.val[q]?).map (fun x => x.val) = some 97 → False)

/-- One unfolding step of a `loop` with the `Result (ControlFlow · Bool)` shape. -/
theorem loop_step_gen {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x = body x >>= fun r => match r with
      | ControlFlow.cont x => Aeneas.Std.loop body x
      | ControlFlow.done x => ok x := by
  conv_lhs => unfold Aeneas.Std.loop
  congr 1

/-- One unfolding step of `check_string_loop`. -/
theorem loop_step (s : Slice Std.U8) (i : Std.Usize) (seen_b : Bool) :
    check_string_loop s i seen_b =
      check_string_loop.body s i seen_b >>= fun x => match x with
        | ControlFlow.cont x => check_string_loop s x.1 x.2
        | ControlFlow.done x => ok x := by
  show Aeneas.Std.loop
    (fun x => match x with
      | (i1, seen_b1) => check_string_loop.body s i1 seen_b1) (i, seen_b) = _
  have key := loop_step_gen
    (fun x => match x with
      | (i1, seen_b1) => check_string_loop.body s i1 seen_b1) (i, seen_b)
  convert key using 2
  funext r
  cases r <;> rfl

/-- Characterisation of the byte value `98` (`'b'`). -/
theorem byte_98_iff (v : Std.U8) : v = (98#u8 : Std.U8) ↔ v.val = 98 := by
  constructor
  · intro h; rw [h]; decide
  · intro h
    exact UScalar.val_eq_imp_iff.mpr (by rw [h]; decide)

/-- Characterisation of the byte value `97` (`'a'`). -/
theorem byte_97_iff (v : Std.U8) : v = (97#u8 : Std.U8) ↔ v.val = 97 := by
  constructor
  · intro h; rw [h]; decide
  · intro h
    exact UScalar.val_eq_imp_iff.mpr (by rw [h]; decide)

/-- Reading a slice element in bounds. -/
theorem index_usize_eq_ok (s : Slice Std.U8) (i : Std.Usize) (h : i < s.len) :
    Slice.index_usize s i = ok (s.val[(i : ℕ)]) := by
  unfold Aeneas.Std.Slice.index_usize
  have hb : (i:ℕ) < s.val.length := by simpa using h
  simp [List.getElem?_eq_getElem hb]
  rfl

/-- Step lemma: when the byte at index `i` is `98`, the predicate is preserved
(with `seen_b` becoming `true`). -/
theorem noBad_98 (s : Slice Std.U8) (i : ℕ) (seen_b : Bool)
    (hv : (s.val[i]?).map (fun x => x.val) = some 98) :
    NoBad s i seen_b ↔ NoBad s (i + 1) true := by
  constructor
  · rintro ⟨C1, _⟩
    refine ⟨?_, ?_⟩
    · intro p q hp hpq hq hvp hvq
      exact C1 p q (by omega) hpq hq hvp hvq
    · intro _ q hq hq2 hvq
      exact C1 i q (le_refl i) (by omega) hq2 hv hvq
  · rintro ⟨C1, C2⟩
    refine ⟨?_, ?_⟩
    · intro p q hp hpq hq hvp hvq
      rcases Nat.lt_or_ge i p with h | h
      · exact C1 p q (by omega) hpq hq hvp hvq
      · -- p = i, byte at i is 98 ≠ 97, so this pair needs q handled by C2
        have hpi : i = p := by omega
        have hiq : i + 1 ≤ q := Nat.succ_le_of_lt (hpi ▸ hpq)
        exact C2 rfl q hiq hq hvq
    · intro hsb q hq hq2 hvq
      rcases Nat.lt_or_ge q (i + 1) with h | h
      · -- q < i + 1, and i ≤ q, so q = i, but byte at i is 98 ≠ 97
        have hqi : q = i := by omega
        have : (s.val[q]?).map (fun x => x.val) = some 98 := hqi ▸ hv
        rw [this] at hvq
        exact absurd hvq (by decide)
      · exact C2 rfl q h hq2 hvq

/-- Step lemma: when the byte at index `i` is `97` and `seen_b` is true,
the predicate fails. -/
theorem noBad_97_true_fail (s : Slice Std.U8) (i : ℕ) (seen_b : Bool)
    (hi : i < s.val.length) (hv : (s.val[i]?).map (fun x => x.val) = some 97)
    (hsb : seen_b = true) : ¬ NoBad s i seen_b := by
  rintro ⟨_, C2⟩
  exact C2 hsb i (le_refl i) hi hv

/-- Step lemma: when the byte at index `i` is `97` and `seen_b` is false,
the predicate is preserved. -/
theorem noBad_97_false (s : Slice Std.U8) (i : ℕ)
    (hv : (s.val[i]?).map (fun x => x.val) = some 97) :
    NoBad s i false ↔ NoBad s (i + 1) false := by
  constructor
  · rintro ⟨C1, _⟩
    exact ⟨fun p q hp hpq hq hvp hvq => C1 p q (by omega) hpq hq hvp hvq, fun h => absurd h (by decide)⟩
  · rintro ⟨C1, _⟩
    refine ⟨fun p q hp hpq hq hvp hvq => ?_, fun h => absurd h (by decide)⟩
    rcases Nat.lt_or_ge i p with hlt | h
    · exact C1 p q (by omega) hpq hq hvp hvq
    · have hpi : p = i := by omega
      subst hpi
      rw [hv] at hvp
      exact absurd hvp (by decide)

/-- Step lemma: when the byte at index `i` is neither `98` nor `97`,
the predicate is preserved unchanged. -/
theorem noBad_other (s : Slice Std.U8) (i : ℕ) (seen_b : Bool)
    (hi : i < s.val.length)
    (hv98 : (s.val[i]?).map (fun x => x.val) ≠ some 98)
    (hv97 : (s.val[i]?).map (fun x => x.val) ≠ some 97) :
    NoBad s i seen_b ↔ NoBad s (i + 1) seen_b := by
  constructor
  · rintro ⟨C1, C2⟩
    refine ⟨?_, ?_⟩
    · intro p q hp hpq hq hvp hvq
      exact C1 p q (by omega) hpq hq hvp hvq
    · intro hsb q hq hq2 hvq
      exact C2 hsb q (by omega) hq2 hvq
  · rintro ⟨C1, C2⟩
    refine ⟨?_, ?_⟩
    · intro p q hp hpq hq hvp hvq
      rcases Nat.lt_or_ge i p with hlt | h
      · exact C1 p q (by omega) hpq hq hvp hvq
      · have hpi : p = i := by omega
        subst hpi
        exact absurd hvp hv98
    · intro hsb q hq hq2 hvq
      rcases Nat.lt_or_ge i q with hlt | h
      · exact C2 hsb q (by omega) hq2 hvq
      · have hqi : q = i := by omega
        subst hqi
        exact absurd hvq hv97

/-- `tryMk` on a value below the bound of a given scalar type succeeds. -/
theorem uscalar_tryMk_small (ty : UScalarTy) (n : ℕ) (h : n < 2 ^ ty.numBits) :
    UScalar.tryMk ty n = ok ⟨n, h⟩ := by
  have hb : UScalar.check_bounds ty n = true := by
    show decide (n < 2 ^ ty.numBits) = true
    rw [decide_eq_true_eq]
    exact h
  unfold UScalar.tryMk
  simp only [UScalar.tryMkOpt, hb]
  rfl

/-- `i + 1#usize` as a `Result Usize`, when `i.val + 1 < 2^64`. -/
theorem usize_add_one_ok (i : Std.Usize)
    (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    i + 1#usize = ok ⟨i.val + 1, h⟩ := by
  show UScalar.add i (1#usize) = _
  unfold UScalar.add
  rw [show ((1#usize : Std.Usize)).val = 1 from rfl]
  exact uscalar_tryMk_small UScalarTy.Usize (i.val + 1) h

/-- Reduction of the loop body when the successor address computation succeeds,
for an arbitrary byte value `v` given as a concrete equation. -/
theorem body_reduce_common (s : Slice Std.U8) (i : Std.Usize) (seen_b : Bool)
    (hlt : i < s.len) (v : Std.U8) (hb : Slice.index_usize s i = ok v)
    (i3 : Std.Usize) (hadd : i + 1#usize = ok i3) :
    check_string_loop.body s i seen_b =
      (if v = 98#u8 then ok (ControlFlow.cont (i3, true))
       else if v = 97#u8 then (if seen_b = true then ok (ControlFlow.done false)
                               else ok (ControlFlow.cont (i3, seen_b)))
       else ok (ControlFlow.cont (i3, seen_b))) := by
  unfold check_string_loop.body
  simp only [hlt, ite_true, hb, hadd]
  simp only [bind_ok]

/-- Reduction of the loop body when the index is out of bounds. -/
theorem body_reduce_eob (s : Slice Std.U8) (i : Std.Usize) (seen_b : Bool)
    (hge : ¬ (i < s.len)) :
    check_string_loop.body s i seen_b = ok (ControlFlow.done true) := by
  unfold check_string_loop.body
  simp only [hge, ite_false]

/-- The base case: when `i ≥ len`, `NoBad s i seen_b` holds vacuously. -/
theorem noBad_of_eob (s : Slice Std.U8) (i : ℕ) (seen_b : Bool)
    (hi : s.val.length ≤ i) : NoBad s i seen_b := by
  refine ⟨?_, ?_⟩
  · intro p q hp hpq hq hvp hvq
    omega
  · intro _ q hq hq2 hvq
    omega

/-- Main characterization of `check_string_loop` by strong induction on the
length of the remaining suffix. -/
theorem check_string_loop_char (s : Slice Std.U8)
    (hlen : s.val.length ≤ 100) :
    ∀ (n : ℕ) (i : Std.Usize) (seen_b : Bool), (i : ℕ) + n = s.val.length →
      ∃ r : Bool, check_string_loop s i seen_b = ok r ∧
        (r = true ↔ NoBad s (i : ℕ) seen_b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i seen_b hi
    by_cases hlt : i < s.len
    · -- in bounds: use the body reduction
      have hidx : Slice.index_usize s i = ok (s.val[(i : ℕ)]) :=
        index_usize_eq_ok s i hlt
      have hi_len : (i : ℕ) < s.val.length := by simpa using hlt
      set i3 : Std.Usize := (⟨(i : ℕ) + 1, by
          show (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits
          have hge : (i : ℕ) + 1 < 2 ^ 32 := by
            have h1 := hi_len
            have h2 := hlen
            calc (i : ℕ) + 1 ≤ 100 := by omega
              _ < 2 ^ 32 := by norm_num
          exact lt_of_lt_of_le hge (Nat.pow_le_pow_right (by norm_num) usize_numBits_ge)⟩ : Std.Usize)
        with hi3def
      have hadd : i + 1#usize = ok i3 := by
        apply usize_add_one_ok
      have hi3_val : (i3 : ℕ) = (i : ℕ) + 1 := rfl
      -- the successor index satisfies the induction hypothesis with `n - 1`,
      -- for any carry-in flag.
      have get_rec : ∀ (sb : Bool), ∃ r : Bool,
          check_string_loop s i3 sb = ok r ∧ (r = true ↔ NoBad s (i3 : ℕ) sb) :=
        fun sb => ih (n - 1) (by omega) i3 sb (by rw [hi3_val]; omega)
      -- reduce the body one step and relate to the recursive call
      have hbody := body_reduce_common s i seen_b hlt (s.val[(i : ℕ)]) hidx i3 hadd
      set v : Std.U8 := s.val[(i : ℕ)] with hvdef
      have hb : (i : ℕ) < s.val.length := hi_len
      -- the value of the byte at index `i`, expressed through `?`-lookup.
      have hvmap : (s.val[(i : ℕ)]?).map (fun x => x.val) = some v.val := by
        rw [List.getElem?_eq_getElem hb]; rfl
      rw [loop_step, hbody]
      -- case split on the byte value at index `i`
      rcases lt_trichotomy ((v.val)) 97 with hlt97 | heq97 | hgt97
      · -- v.val < 97: neither 97 nor 98
        have hv98 : ¬ (v = (98#u8 : Std.U8)) := by rw [byte_98_iff]; omega
        have hv97 : ¬ (v = (97#u8 : Std.U8)) := by rw [byte_97_iff]; omega
        have hvmap98 : (s.val[(i : ℕ)]?).map (fun x => x.val) ≠ some 98 := by
          rw [hvmap]; simp only [ne_eq, Option.some.injEq]; intro h; omega
        have hvmap97 : (s.val[(i : ℕ)]?).map (fun x => x.val) ≠ some 97 := by
          rw [hvmap]; simp only [ne_eq, Option.some.injEq]; intro h; omega
        rw [if_neg hv98, if_neg hv97]
        -- continuation with same seen_b
        obtain ⟨r, hr_eq, hr_iff⟩ := get_rec seen_b
        refine ⟨r, ?_, ?_⟩
        · exact Eq.trans (bind_ok _ _) hr_eq
        · rw [hr_iff, hi3_val]
          exact (noBad_other s i seen_b hi_len hvmap98 hvmap97).symm
      · -- v.val = 97
        have hv97v : v.val = 97 := heq97
        have hv98 : ¬ (v = (98#u8 : Std.U8)) := by rw [byte_98_iff]; omega
        have hv97 : (v = (97#u8 : Std.U8)) := by rw [byte_97_iff]; exact hv97v
        have hvmap97 : (s.val[(i : ℕ)]?).map (fun x => x.val) = some 97 := by
          rw [hvmap]; simp only [hv97v]
        by_cases hsb : seen_b = true
        · rw [if_neg hv98, if_pos hv97, if_pos hsb]
          refine ⟨false, ?_, ?_⟩
          · exact bind_ok _ _
          · exact iff_of_false (by decide) (fun hbad => noBad_97_true_fail s i seen_b hi_len hvmap97 hsb hbad)
        · have hsb' : seen_b = false := by cases seen_b <;> simp_all
          subst hsb'
          rw [if_neg hv98, if_pos hv97, if_neg (by decide : ¬ (false = true))]
          obtain ⟨r, hr_eq, hr_iff⟩ := get_rec false
          refine ⟨r, ?_, ?_⟩
          · exact Eq.trans (bind_ok _ _) hr_eq
          · rw [hr_iff, hi3_val]
            exact (noBad_97_false s i hvmap97).symm
      · -- v.val > 97
        rcases lt_trichotomy (v.val) 98 with hlt98 | heq98 | hgt98
        · -- 97 < v.val < 98: impossible for a value, but treat as "other"
          have hv98 : ¬ (v = (98#u8 : Std.U8)) := by rw [byte_98_iff]; omega
          have hv97 : ¬ (v = (97#u8 : Std.U8)) := by rw [byte_97_iff]; omega
          have hvmap98 : (s.val[(i : ℕ)]?).map (fun x => x.val) ≠ some 98 := by
            rw [hvmap]; simp only [ne_eq]; intro h; omega
          have hvmap97 : (s.val[(i : ℕ)]?).map (fun x => x.val) ≠ some 97 := by
            rw [hvmap]; simp only [ne_eq]; intro h; omega
          rw [if_neg hv98, if_neg hv97]
          obtain ⟨r, hr_eq, hr_iff⟩ := get_rec seen_b
          refine ⟨r, ?_, ?_⟩
          · exact Eq.trans (bind_ok _ _) hr_eq
          · rw [hr_iff, hi3_val]
            exact (noBad_other s i seen_b hi_len hvmap98 hvmap97).symm
        · -- v.val = 98
          have hv98v : v.val = 98 := heq98
          have hv98 : (v = (98#u8 : Std.U8)) := by rw [byte_98_iff]; exact hv98v
          have hv97 : ¬ (v = (97#u8 : Std.U8)) := by rw [byte_97_iff]; omega
          have hvmap98 : (s.val[(i : ℕ)]?).map (fun x => x.val) = some 98 := by
            rw [hvmap]; simp only [hv98v]
          rw [if_pos hv98]
          obtain ⟨r, hr_eq, hr_iff⟩ := get_rec true
          refine ⟨r, ?_, ?_⟩
          · exact Eq.trans (bind_ok _ _) hr_eq
          · rw [hr_iff, hi3_val]
            exact (noBad_98 s i seen_b hvmap98).symm
        · -- v.val > 98: treat as "other"
          have hv98 : ¬ (v = (98#u8 : Std.U8)) := by rw [byte_98_iff]; omega
          have hv97 : ¬ (v = (97#u8 : Std.U8)) := by rw [byte_97_iff]; omega
          have hvmap98 : (s.val[(i : ℕ)]?).map (fun x => x.val) ≠ some 98 := by
            rw [hvmap]; simp only [ne_eq, Option.some.injEq]; intro h; omega
          have hvmap97 : (s.val[(i : ℕ)]?).map (fun x => x.val) ≠ some 97 := by
            rw [hvmap]; simp only [ne_eq, Option.some.injEq]; intro h; omega
          rw [if_neg hv98, if_neg hv97]
          obtain ⟨r, hr_eq, hr_iff⟩ := get_rec seen_b
          refine ⟨r, ?_, ?_⟩
          · exact Eq.trans (bind_ok _ _) hr_eq
          · rw [hr_iff, hi3_val]
            exact (noBad_other s i seen_b hi_len hvmap98 hvmap97).symm
    
    · -- out of bounds: loop terminates with `done true`
      refine ⟨true, ?_, ?_⟩
      · rw [loop_step, body_reduce_eob s i seen_b hlt]
        exact bind_ok _ _
      · refine iff_of_true rfl ?_
        apply noBad_of_eob
        have hge : s.val.length ≤ (i : ℕ) := by
          have : ¬ (i : ℕ) < s.val.length := by
            intro hc; exact hlt (by simpa using hc)
          omega
        exact hge

end Aegis.CheckString

end -- Aegis.CheckString.Correctness

/-!
# Specifications of `Aegis.CheckString.check_string`

LeetCode problem `check-if-all-as-appears-before-all-bs`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.CheckString

  def lastA (s : Slice Std.U8) : Int :=
    match s.val.reverse.findIdx? (fun x => decide (x.val = 97)) with
    | some k => (s.val.length : Int) - 1 - (k : Int)
    | none => -1

  def firstB (s : Slice Std.U8) : Int :=
    match s.val.findIdx? (fun x => decide (x.val = 98)) with
    | some k => (k : Int)
    | none => (s.val.length : Int)

  /-- Whenever check_string(s) returns a result r, r = true if and only if for every i and every j with 0 <= i < len(s) and 0 <= j < len(s), if s[i] = 97 ('a') and s[j] = 98 ('b'), then i < j. Equivalently, r = false if and only if there exist i and j with 0 <= i < j < len(s), s[i] = 98 ('b'), and s[j] = 97 ('a').
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_1 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
        (r = true ↔ ∀ (i j : ℕ) (hi : i < s.val.length) (hj : j < s.val.length),
          s.val[i].val = 97 → s.val[j].val = 98 → i < j) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
          (r = true ↔ ∀ (i j : ℕ) (hi : i < s.val.length) (hj : j < s.val.length),
            s.val[i].val = 97 → s.val[j].val = 98 → i < j)) := by
    sorry

  /-- For every s satisfying the preconditions, check_string(s) returns a result r; it does not fail, panic, or overflow. The returned r is always a Boolean value.
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_2 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∃ (r : Bool), Aegis.CheckString.check_string s = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∃ (r : Bool), Aegis.CheckString.check_string s = ok r) := by
    sorry

  /-- Whenever check_string(s) returns a result r, r = true if and only if for every i and j with 0 <= i < j < len(s), s[i] <= s[j] as numeric byte values. Since the only allowed bytes are 97 ('a') and 98 ('b'), this says s is nondecreasing.
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_3 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
        (r = true ↔ ∀ (i j : ℕ) (hij : i < j) (hj : j < s.val.length),
          s.val[i].val ≤ s.val[j].val) := by
    intro r hr
    -- characterise the loop from index 0 with no carried `seen_b` flag
    have hchar := Aegis.CheckString.check_string_loop_char s hlen2 s.val.length 0#usize false
      (by simp)
    obtain ⟨r', hr'_eq, hr'_iff⟩ := hchar
    -- the two results agree because the loop result is unique
    have hr_eq : r = r' := by
      have h : ok r = ok r' := hr ▸ hr'_eq
      simpa using h
    subst hr_eq
    -- now relate `r' = true` with the monotonicity statement via `NoBad s 0 false`
    rw [hr'_iff]
    constructor
    · -- NoBad → monotone
      intro hno i j hij hj
      -- every byte is 97 or 98
      have hi : s.val[i].val = 97 ∨ s.val[i].val = 98 := hab i (by omega)
      have hj97 : s.val[j].val = 97 ∨ s.val[j].val = 98 := hab j hj
      rcases hi with hi97 | hi98
      · rcases hj97 with hj97 | hj98 <;> omega
      · rcases hj97 with hj97 | hj98
        · -- s[i] = 98, s[j] = 97, i < j: contradiction with NoBad conjunct1
          have hmap_i : (s.val[(i : ℕ)]?).map (fun x => x.val) = some 98 := by
            rw [List.getElem?_eq_getElem (by omega)]; simp [hi98]
          have hmap_j : (s.val[(j : ℕ)]?).map (fun x => x.val) = some 97 := by
            rw [List.getElem?_eq_getElem hj]; simp [hj97]
          have h0 : ((0#usize : Std.Usize) : ℕ) = 0 := rfl
          exact (hno.1 i j (by rw [h0]; omega) hij hj hmap_i hmap_j).elim
        · omega
    · -- monotone → NoBad
      intro hmono
      refine ⟨?_, ?_⟩
      · intro p q hp hpq hq hvp hvq
        -- translate the `?`-lookups into concrete byte values
        have hvpv : s.val[p].val = 98 := by
          have := hvp
          rw [List.getElem?_eq_getElem (by omega)] at this
          simpa using this
        have hvqv : s.val[q].val = 97 := by
          have := hvq
          rw [List.getElem?_eq_getElem hq] at this
          simpa using this
        have := hmono p q hpq hq
        omega
      · intro hsb q hq hq2 hvq
        exact absurd hsb (by decide)

  theorem spec_3_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
          (r = true ↔ ∀ (i j : ℕ) (hij : i < j) (hj : j < s.val.length),
            s.val[i].val ≤ s.val[j].val)) := by
    sorry

  /-- Whenever check_string(s) returns a result r, r = true if and only if for every i with 0 <= i < len(s) - 1, it is not the case that s[i] = 98 ('b') and s[i+1] = 97 ('a').
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_4 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
        (r = true ↔ ∀ (i : ℕ) (hi : i < s.val.length - 1),
          ¬ (s.val[i].val = 98 ∧ s.val[i + 1].val = 97)) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
          (r = true ↔ ∀ (i : ℕ) (hi : i < s.val.length - 1),
            ¬ (s.val[i].val = 98 ∧ s.val[i + 1].val = 97))) := by
    sorry

  /-- Whenever check_string(s) returns a result r, r = true if and only if there exists an integer k with 0 <= k <= len(s) such that (for every i with 0 <= i < k, s[i] = 97 ('a')) and (for every i with k <= i < len(s), s[i] = 98 ('b')).
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_5 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
        (r = true ↔ ∃ (k : ℕ), k ≤ s.val.length ∧
          (∀ (i : ℕ) (hi : i < k) (hlen : i < s.val.length), s.val[i].val = 97) ∧
          (∀ (i : ℕ) (h1 : k ≤ i) (h2 : i < s.val.length), s.val[i].val = 98)) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
          (r = true ↔ ∃ (k : ℕ), k ≤ s.val.length ∧
            (∀ (i : ℕ) (hi : i < k) (hlen : i < s.val.length), s.val[i].val = 97) ∧
            (∀ (i : ℕ) (h1 : k ≤ i) (h2 : i < s.val.length), s.val[i].val = 98))) := by
    sorry

  /-- Whenever check_string(s) returns a result r, r = true if and only if lastA < firstB, where lastA is the largest index i with 0 <= i < len(s) and s[i] = 97 ('a'), or lastA = -1 if there is no such index; and firstB is the smallest index i with 0 <= i < len(s) and s[i] = 98 ('b'), or firstB = len(s) if there is no such index.
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_6 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
        (r = true ↔ lastA s < firstB s) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
          (r = true ↔ lastA s < firstB s)) := by
    sorry

  /-- Whenever check_string(s) returns a result r, r = true if and only if for every i with 0 <= i < len(s) and s[i] = 97 ('a'), every j with 0 <= j < i satisfies s[j] = 97 ('a').
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_7 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
        (r = true ↔ ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 →
          ∀ (j : ℕ) (hj : j < i), s.val[j].val = 97) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
          (r = true ↔ ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 →
            ∀ (j : ℕ) (hj : j < i), s.val[j].val = 97)) := by
    sorry

  /-- Whenever check_string(s) returns a result r, r = true if and only if for every i with 0 <= i < len(s) and s[i] = 98 ('b'), every j with i < j < len(s) satisfies s[j] = 98 ('b').
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_8 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
        (r = true ↔ ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 98 →
          ∀ (j : ℕ) (hij : i < j) (hj : j < s.val.length), s.val[j].val = 98) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
          (r = true ↔ ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 98 →
            ∀ (j : ℕ) (hij : i < j) (hj : j < s.val.length), s.val[j].val = 98)) := by
    sorry

  end AegisSpec.CheckString
