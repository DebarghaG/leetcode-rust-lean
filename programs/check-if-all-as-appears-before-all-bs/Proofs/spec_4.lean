import Aegis.CheckString.Code.Funs

/-
Proof of `spec_4` (check-if-all-as-appears-before-all-bs).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Specs.CheckStringLoop

/-!
Helper lemmas characterizing `Aegis.CheckString.check_string_loop`.
-/

open Aeneas Aeneas.Std Result

namespace Dev.CheckString

open Aegis.CheckString Aeneas.Std in
/-- When `i` is in bounds, `index_usize` returns the corresponding byte. -/
theorem index_usize_eq {α : Type u} (s : Slice α) (i : Std.Usize)
    (h : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]) := by
  show (match s.val[i]? with
      | none => fail Error.arrayOutOfBounds
      | some x => ok x) = ok (s.val[i.val])
  have key : (s.val : List α)[i]? = some (s.val[i.val]) := by
    show (s.val : List α)[i.val]? = some (s.val[i.val])
    rw [List.getElem?_eq_getElem h]
  rw [key]

/-- Two `U8`s are equal if their underlying values agree. -/
theorem u8_eq_of_val_eq (a b : Std.U8) (h : a.val = b.val) : a = b := by
  obtain ⟨av, hav⟩ := a
  obtain ⟨bv, hbv⟩ := b
  subst h
  rfl

/-- In-bounds addition of `1` to a `Usize` in the `Result` monad. -/
theorem usize_add_one_ok (i : Std.Usize)
    (h : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits) :
    (i + 1#usize) = ok (⟨i.val + 1, h⟩ : Std.UScalar (Std.UScalarTy.Usize)) := by
  show Std.UScalar.tryMk _ (i.val + 1) = _
  unfold Std.UScalar.tryMk Std.UScalar.tryMkOpt Std.UScalar.check_bounds
  simp only [decide_eq_true_eq]
  rw [dite_eq_left h]
  rfl

open Aegis.CheckString in
/-- Body reduction when the byte is `98` ('b'): we toggle `seen_b` to `true`
and advance the index. -/
theorem body_step_b (s : Slice Std.U8) (i : Std.Usize) (seen_b : Bool)
    (hi : i < Slice.len s) (hbound : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits)
    (h98 : s.val[i.val].val = 98) :
    check_string_loop.body s i seen_b =
      ok (ControlFlow.cont ((⟨i.val + 1, hbound⟩ : Std.Usize), true)) := by
  unfold check_string_loop.body
  rw [if_pos hi]
  rw [index_usize_eq s i (by simpa [Slice.len] using hi)]
  simp only [bind_ok]
  have hb98 : (s.val[i.val] : Std.U8) = 98#u8 :=
    u8_eq_of_val_eq _ _ (by rw [show (98#u8 : Std.U8).val = 98 from by decide]; exact h98)
  split_ifs with h1 h2 h3
  · rw [usize_add_one_ok i hbound]
    simp only [bind_ok]
  · exact absurd hb98 h1
  · exact absurd hb98 h1
  · exact absurd hb98 h1

open Aegis.CheckString in
/-- Body reduction when the byte is `97` ('a') and we have already seen a `b`:
    the loop terminates with result `false`. -/
theorem body_step_a_seenb (s : Slice Std.U8) (i : Std.Usize) (seen_b : Bool)
    (hi : i < Slice.len s) (hbound : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits)
    (h7 : s.val[i.val].val = 97) (hseen : seen_b = true) :
    check_string_loop.body s i seen_b = ok (ControlFlow.done false) := by
  unfold check_string_loop.body
  rw [if_pos hi]
  rw [index_usize_eq s i (by simpa [Slice.len] using hi)]
  simp only [bind_ok]
  have hb97 : (s.val[i.val] : Std.U8) = 97#u8 :=
    u8_eq_of_val_eq _ _ (by rw [show (97#u8 : Std.U8).val = 97 from by decide]; exact h7)
  have hb98 : (s.val[i.val] : Std.U8) ≠ 98#u8 := by rw [hb97]; decide
  split_ifs <;>
    first
      | exact absurd ‹(s.val[i.val] : Std.U8) = 98#u8› hb98
      | exact absurd hb97 ‹¬ (s.val[i.val] : Std.U8) = 97#u8›
      | exact absurd hseen ‹¬ seen_b = true›
      | rfl

open Aegis.CheckString in
/-- Body reduction when the byte is `97` ('a') but we have not yet seen a `b`:
    we advance the index keeping `seen_b = false`. -/
theorem body_step_a_notseenb (s : Slice Std.U8) (i : Std.Usize) (seen_b : Bool)
    (hi : i < Slice.len s) (hbound : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits)
    (h7 : s.val[i.val].val = 97) (hseen : seen_b = false) :
    check_string_loop.body s i seen_b =
      ok (ControlFlow.cont ((⟨i.val + 1, hbound⟩ : Std.Usize), false)) := by
  subst hseen
  unfold check_string_loop.body
  rw [if_pos hi]
  rw [index_usize_eq s i (by simpa [Slice.len] using hi)]
  simp only [bind_ok, Bool.false_eq_true, if_false, reduceIte]
  have hb97 : (s.val[i.val] : Std.U8) = 97#u8 :=
    u8_eq_of_val_eq _ _ (by rw [show (97#u8 : Std.U8).val = 97 from by decide]; exact h7)
  have hb98 : (s.val[i.val] : Std.U8) ≠ 98#u8 := by rw [hb97]; decide
  split_ifs with h1 h2 <;>
    first
      | exact absurd h1 hb98
      | (rw [usize_add_one_ok i hbound]; simp only [bind_ok])

open Aegis.CheckString in
/-- Body reduction when the byte is neither `98` nor `97`: we advance the index
    keeping `seen_b`. -/
theorem body_step_other (s : Slice Std.U8) (i : Std.Usize) (seen_b : Bool)
    (hi : i < Slice.len s) (hbound : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits)
    (h98 : s.val[i.val].val ≠ 98) (h97 : s.val[i.val].val ≠ 97) :
    check_string_loop.body s i seen_b =
      ok (ControlFlow.cont ((⟨i.val + 1, hbound⟩ : Std.Usize), seen_b)) := by
  unfold check_string_loop.body
  rw [if_pos hi]
  rw [index_usize_eq s i (by simpa [Slice.len] using hi)]
  simp only [bind_ok]
  have hb98 : (s.val[i.val] : Std.U8) ≠ 98#u8 := by
    intro hc; apply h98; rw [hc]; decide
  have hb97 : (s.val[i.val] : Std.U8) ≠ 97#u8 := by
    intro hc; apply h97; rw [hc]; decide
  split_ifs <;>
    first
      | exact absurd ‹(s.val[i.val] : Std.U8) = 98#u8› hb98
      | exact absurd ‹(s.val[i.val] : Std.U8) = 97#u8› hb97
      | (rw [usize_add_one_ok i hbound]; simp only [bind_ok])

/-- "No `a` appears at index `≥ i` after a `b` at index `≥ i`": there is no pair
    `p < q` with `p ≥ i`, `s[p] = 'b'` and `s[q] = 'a'`. -/
def GoodB4A (s : Slice Std.U8) (i : ℕ) : Prop :=
  ∀ (p q : ℕ) (hp : p < s.val.length) (hq : q < s.val.length),
    i ≤ p → p < q → s.val[p].val = 98 → s.val[q].val = 97 → False

/-- "No `a` appears at index `≥ i`". -/
def NoA (s : Slice Std.U8) (i : ℕ) : Prop :=
  ∀ (q : ℕ) (hq : q < s.val.length), i ≤ q → s.val[q].val ≠ 97

/-- Bound: any in-bounds index `i` with `i + 1 < 2^numBits`. -/
theorem bound_usize (s : Slice Std.U8) (i : Std.Usize)
    (hi : i.val < s.val.length) (hlen : s.val.length ≤ 100) :
    i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
  have hbits : System.Platform.numBits ≤ Std.UScalarTy.Usize.numBits := by
    rfl
  have h8 : (8 : ℕ) ≤ System.Platform.numBits := System.Platform.eight_le_numBits
  have hmax : i.val < 2 ^ Std.UScalarTy.Usize.numBits := UScalar.hmax i
  -- i.val + 1 ≤ 100 < 256 = 2^8 ≤ 2^numBits
  have hi1 : i.val + 1 ≤ 100 := by omega
  calc i.val + 1 ≤ 100 := hi1
    _ < 2 ^ 8 := by norm_num
    _ ≤ 2 ^ Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `GoodB4A` from index `i` splits off the head index `i` when `s[i] = 'b'`:
    it is equivalent to "no `a` after `i`" together with `GoodB4A` from `i+1`. -/
theorem goodB4A_head_b (s : Slice Std.U8) (i : ℕ) (hlen : i < s.val.length)
    (hb : s.val[i].val = 98) :
    GoodB4A s i ↔ NoA s (i + 1) ∧ GoodB4A s (i + 1) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro q hq hqi ha
      exact h i q hlen hq (le_refl i) (by omega) hb ha
    · intro p q hp hq hip hpq hbp haq
      exact h p q hp hq (by omega) hpq hbp haq
  · rintro ⟨hno, hgood⟩ p q hp hq hip hpq hbp haq
    rcases eq_or_lt_of_le hip with h | h
    · -- p = i
      subst h
      exact hno q hq (by omega) haq
    · -- p > i
      exact hgood p q hp hq (by omega) hpq hbp haq

/-- `NoA` from index `i` is equivalent to `NoA` from `i+1` when `s[i] ≠ 'a'`. -/
theorem noA_head (s : Slice Std.U8) (i : ℕ) (hlen : i < s.val.length)
    (ha : s.val[i].val ≠ 97) :
    NoA s i ↔ NoA s (i + 1) := by
  constructor
  · intro h q hq hqi
    exact h q hq (by omega)
  · intro h q hq hqi
    rcases eq_or_lt_of_le hqi with h' | h'
    · subst h'; exact ha
    · exact h q hq (by omega)

/-- `GoodB4A` from index `i` is equivalent to `GoodB4A` from `i+1` when `s[i] ≠ 'b'`. -/
theorem goodB4A_head (s : Slice Std.U8) (i : ℕ) (hlen : i < s.val.length)
    (hb : s.val[i].val ≠ 98) :
    GoodB4A s i ↔ GoodB4A s (i + 1) := by
  constructor
  · intro h p q hp hq hip hpq hbp haq
    exact h p q hp hq (by omega) hpq hbp haq
  · intro h p q hp hq hip hpq hbp haq
    rcases eq_or_lt_of_le hip with h' | h'
    · subst h'; exact absurd hbp hb
    · exact h p q hp hq (by omega) hpq hbp haq

open Aegis.CheckString Aeneas.Std in
/-- Characterization of `check_string_loop` by strong induction on the length
    minus the index. -/
theorem loop_char (s : Slice Std.U8) (hlen : s.val.length ≤ 100) :
    ∀ (m : ℕ) (i : Std.Usize) (seen_b : Bool),
      s.val.length - i.val = m →
      (check_string_loop s i seen_b = ok true ↔
        GoodB4A s i.val ∧ (seen_b → NoA s i.val)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i seen_b hm
    by_cases hi : i.val < s.val.length
    · -- in-bounds: one iteration
      have hbound : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits :=
        bound_usize s i hi hlen
      -- unfold one step
      conv_lhs => rw [check_string_loop.eq_1, loop.eq_def]
      simp only []
      have hilt : i < Slice.len s := by simpa [Slice.len] using hi
      have hlenpos : i.val < s.val.length := hi
      -- the next index
      let i' : Std.Usize := (⟨i.val + 1, hbound⟩ : Std.Usize)
      have hi'val : i'.val = i.val + 1 := rfl
      have hmeasure : s.val.length - i'.val < m := by
        rw [hi'val]; omega
      by_cases h98 : s.val[i.val].val = 98
      · -- byte = 98 ('b')
        rw [body_step_b s i seen_b hilt hbound h98]
        simp only [bind_ok]
        rw [← check_string_loop.eq_1]
        -- goal: check_string_loop s i' true = ok true ↔ ...
        rw [ih _ hmeasure i' true rfl, hi'val]
        -- RHS: GoodB4A s (i+1) ∧ NoA s (i+1)
        -- LHS: GoodB4A s i ∧ (seen_b → NoA s i)
        have ha97 : s.val[i.val].val ≠ 97 := by rw [h98]; decide
        rw [goodB4A_head_b s i.val hlenpos h98,
            noA_head s i.val hlenpos ha97]
        constructor
        · rintro ⟨hg, hno⟩
          exact ⟨⟨hno rfl, hg⟩, fun _ => hno rfl⟩
        · rintro ⟨⟨hno, hgood⟩, _hseen⟩
          exact ⟨hgood, fun _ => hno⟩
      · by_cases h97 : s.val[i.val].val = 97
        · -- byte = 97 ('a')
          have ha98 : s.val[i.val].val ≠ 98 := by rw [h97]; decide
          by_cases hsb : seen_b = true
          · -- seen_b = true → done false
            have hNoAfalse : ¬ NoA s i.val := by
              intro hno
              exact hno i.val hlenpos (le_refl _) h97
            have hlhs : check_string_loop s i seen_b = ok false := by
              rw [check_string_loop.eq_1, loop.eq_def]
              simp only []
              rw [body_step_a_seenb s i seen_b hilt hbound h97 hsb]
              simp only [bind_ok]
            apply iff_of_false _ (fun h => hNoAfalse (h.2 hsb))
            intro hc
            rw [body_step_a_seenb s i seen_b hilt hbound h97 hsb] at hc
            simp only [bind_ok] at hc
            exact absurd hc (by simp)
          · -- seen_b = false → cont (i+1, false)
            have hsb' : seen_b = false := by
              cases seen_b <;> simp_all
            subst hsb'
            rw [body_step_a_notseenb s i false hilt hbound h97 rfl]
            simp only [bind_ok]
            rw [← check_string_loop.eq_1]
            rw [ih _ hmeasure i' false rfl, hi'val]
            rw [goodB4A_head s i.val hlenpos (by rw [h97]; decide)]
            constructor
            · rintro ⟨h, _⟩; exact ⟨h, fun hc => absurd hc (by decide)⟩
            · rintro ⟨h, _⟩; exact ⟨h, fun hc => absurd hc (by decide)⟩
        · -- byte is neither 98 nor 97
          rw [body_step_other s i seen_b hilt hbound h98 h97]
          simp only [bind_ok]
          rw [← check_string_loop.eq_1]
          rw [ih _ hmeasure i' seen_b rfl, hi'val]
          rw [goodB4A_head s i.val hlenpos h98,
              noA_head s i.val hlenpos h97]
    · -- out of bounds: loop terminates with `done true`
      have hbody : check_string_loop.body s i seen_b = ok (ControlFlow.done true) := by
        unfold check_string_loop.body
        have hi' : ¬ (i < Slice.len s) := by
          simpa [Slice.len] using hi
        rw [if_neg hi']
      -- both sides are true
      have hgood : GoodB4A s i.val := by
        intro p q hp hq hip hpq hbp haq
        exact absurd hip (by omega)
      have hno : NoA s i.val := by
        intro q hq hqi hc
        exact absurd hqi (by omega)
      have hlhs : check_string_loop s i seen_b = ok true := by
        rw [check_string_loop.eq_1, loop.eq_def]
        simp only [hbody, bind_ok]
      rw [hlhs]
      exact iff_of_true rfl ⟨hgood, fun _ => hno⟩

/-- If there is a `b` at index `p` and an `a` at index `q` with `p < q`, then
    there is an adjacent `b a` pair.  (Alphabet is `{a, b}`.) -/
theorem exists_adjacent_ba (s : Slice Std.U8)
    (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
    ∀ (q p : ℕ) (hq : q < s.val.length) (hp : p < s.val.length) (hpq : p < q)
      (hp98 : s.val[p].val = 98) (hq97 : s.val[q].val = 97),
      ∃ (i : ℕ) (hi : i < s.val.length - 1),
        s.val[i].val = 98 ∧ s.val[i + 1].val = 97 := by
  intro q
  induction q with
  | zero => intro p _ _ _ _ _; omega
  | succ q ih =>
    intro p hq hp hpq hp98 hq97
    rcases hab q (by omega) with haq | hbq
    · -- s[q] = a
      rcases Nat.lt_or_ge p q with hpq' | hpq'
      · -- p < q: recurse on pair (p, q)
        have hq' : q < s.val.length := by omega
        exact ih p hq' hp hpq' hp98 haq
      · -- p ≥ q and p < q+1 ⟹ p = q: adjacent at i = q = p
        have hpe : p = q := by omega
        subst hpe
        refine ⟨p, by omega, hp98, ?_⟩
        exact hq97
    · -- s[q] = b and s[q+1] = a: adjacent pair at i = q
      refine ⟨q, by omega, hbq, ?_⟩
      exact hq97

/-- `GoodB4A` from index `0` is equivalent to the adjacent condition: no
    index `i < len(s) - 1` has `s[i] = 'b'` and `s[i+1] = 'a'`. -/
theorem goodB4A_zero_iff (s : Slice Std.U8)
    (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
    GoodB4A s 0 ↔ ∀ (i : ℕ) (hi : i < s.val.length - 1),
      ¬ (s.val[i].val = 98 ∧ s.val[i + 1].val = 97) := by
  constructor
  · intro h i hi hbad
    obtain ⟨h98, h97⟩ := hbad
    have hi1 : i + 1 < s.val.length := by omega
    exact h i (i + 1) (by omega) hi1 (Nat.zero_le i) (by omega) h98 h97
  · intro h p q hp hq hpp hpq hp98 hq97
    obtain ⟨i, hi, hi98, hi97⟩ :=
      exists_adjacent_ba s hab q p hq hp hpq hp98 hq97
    exact h i hi ⟨hi98, hi97⟩

end Dev.CheckString

end -- Specs.CheckStringLoop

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
    sorry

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
    intro r hr
    -- `check_string s = check_string_loop s 0 false`
    have hcheck : Aegis.CheckString.check_string s
        = Aegis.CheckString.check_string_loop s 0#usize false := rfl
    -- loop_char characterization at index 0
    have hloop := Dev.CheckString.loop_char s hlen2 s.val.length 0#usize false
      (by simp)
    -- (0#usize).val = 0
    have h0 : (0#usize : Std.Usize).val = 0 := rfl
    rw [h0] at hloop
    -- simplify the `(false → NoA)` part and translate to the adjacent condition
    have hiff1 : (Dev.CheckString.GoodB4A s 0 ∧
        (false → Dev.CheckString.NoA s 0))
        ↔ ∀ (i : ℕ) (hi : i < s.val.length - 1),
            ¬ (s.val[i].val = 98 ∧ s.val[i + 1].val = 97) := by
      have h := Dev.CheckString.goodB4A_zero_iff s hab
      constructor
      · exact fun hh => h.1 hh.1
      · exact fun hh => ⟨h.2 hh, fun hc => absurd hc (by decide)⟩
    -- combine: check_string_loop ... = ok true ↔ adjacent condition
    have key : (Aegis.CheckString.check_string_loop s 0#usize false = ok true) ↔
        ∀ (i : ℕ) (hi : i < s.val.length - 1),
            ¬ (s.val[i].val = 98 ∧ s.val[i + 1].val = 97) :=
      hloop.trans hiff1
    -- from hr and hcheck: check_string_loop s 0 false = ok r
    have hrloop : Aegis.CheckString.check_string_loop s 0#usize false = ok r :=
      hcheck ▸ hr
    -- so r = true iff the loop_char result is ok true
    have hrtrue : (Aegis.CheckString.check_string_loop s 0#usize false = ok true)
        ↔ r = true := by
      constructor
      · intro h; rw [hrloop] at h; cases r with
        | true => rfl
        | false => exact absurd h (by simp)
      · intro h; rw [hrloop, h]
    rw [← hrtrue, key]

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
