import Aegis.CheckString.Code.Funs

/-
Proof of `spec_7` (check-if-all-as-appears-before-all-bs).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckString.DevHelper

/-!
Characterization of `Aegis.CheckString.check_string`.
-/

open Aeneas Aeneas.Std Result Aegis.CheckString

namespace Dev.CheckString

/-- `100 < 2 ^ numBits`, so small indices never overflow. -/
theorem hundred_lt_max : (100 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
  have hbits : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 := by
    show (System.Platform.numBits = 32) ∨ (System.Platform.numBits = 64)
    unfold System.Platform.numBits
    obtain ⟨n, hn⟩ := System.Platform.getNumBits ()
    rcases hn with h | h <;> simp only [Subtype.coe_mk] <;> rw [h] <;> tauto
  rcases hbits with h | h <;> rw [h] <;> norm_num

/-- `Slice.len s` coerced to `ℕ` equals the list length. -/
theorem coe_len (s : Slice Std.U8) : ((Slice.len s : Std.Usize) : ℕ) = s.val.length := by
  rfl

/-- `index_usize` on a valid index returns the byte. -/
theorem idx_valid (s : Slice Std.U8) (i : Std.Usize) (hi : (i:ℕ) < s.val.length) :
    Slice.index_usize s i = ok (s.val[(i:ℕ)]) := by
  unfold Slice.index_usize
  simp only [GetElem?.getElem?]
  rw [List.get?Internal_eq_getElem?, List.getElem?_eq_getElem hi]

/-- The increment `i + 1` on a valid index returns the successor. -/
theorem incr_valid (i : Std.Usize) (hi : (i:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize) = ok (Aeneas.Std.Usize.ofNatCore ((i:ℕ)+1) hi) := by
  show i.add (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · unfold Aeneas.Std.UScalar.check_bounds
    simp only [decide_eq_true_eq]
    exact hi

/-- One step of the loop body on a valid index. -/
theorem body_step (s : Slice Std.U8) (i : Std.Usize)
    (seen_b : Bool) (hi : (i:ℕ) < s.val.length) :
    check_string_loop.body s i seen_b =
      (if s.val[(i:ℕ)] = (98#u8 : Std.U8) then
          (do let i3 ← i + 1#usize; ok (ControlFlow.cont (i3, true)))
        else if s.val[(i:ℕ)] = (97#u8 : Std.U8) then
          if seen_b = true then ok (ControlFlow.done false)
          else (do let i3 ← i + 1#usize; ok (ControlFlow.cont (i3, seen_b)))
        else (do let i3 ← i + 1#usize; ok (ControlFlow.cont (i3, seen_b)))) := by
  unfold check_string_loop.body
  have hlt : i < Slice.len s := by
    show (i:ℕ) < s.val.length; exact hi
  rw [if_pos hlt]
  rw [show (s.index_usize i) = ok (s.val[(i:ℕ)]) from idx_valid s i hi]
  show Aeneas.Std.bind _ _ = _
  rw [bind_ok]
  rfl

/-- The unfolding equation for the loop. -/
theorem loop_unfold (s : Slice Std.U8) (i : Std.Usize) (seen_b : Bool) :
    check_string_loop s i seen_b =
      check_string_loop.body s i seen_b >>= fun r =>
        match r with
        | ControlFlow.cont x => check_string_loop s x.1 x.2
        | ControlFlow.done x => ok x := by
  unfold check_string_loop
  rw [Aeneas.Std.loop]
  dsimp only
  congr 1
  funext r
  cases r <;> rfl

/-- The "bad" predicate: starting the scan at index `i` (as a `ℕ`) with flag
    `seen_b`, there is an index `k ≥ i` with `s[k] = 97` and a `98` seen
    before `k` (either via `seen_b` or at some index in `[i, k)`). -/
def hasBad (s : Slice Std.U8) (i : ℕ) (seen_b : Bool) : Prop :=
  ∃ k, i ≤ k ∧ k < s.val.length ∧ s.val[k]? = some (97#u8 : Std.U8) ∧
    (seen_b = true ∨ ∃ m, i ≤ m ∧ m < k ∧ s.val[m]? = some (98#u8 : Std.U8))

noncomputable instance hasBad.instDecidable (s : Slice Std.U8) (i : ℕ) (seen_b : Bool) :
    Decidable (hasBad s i seen_b) := Classical.dec _

/-- When the current byte is `98`, scanning from `i` or from `i+1` (with flag raised)
    detects the same bad patterns. -/
theorem hasBad_step98 (s : Slice Std.U8) (i : ℕ) (hlen : i < s.val.length)
    (hb98 : s.val[i]? = some (98#u8 : Std.U8)) (seen_b : Bool) :
    hasBad s i seen_b ↔ hasBad s (i+1) true := by
  constructor
  · rintro ⟨k, ik, kl, hk97, hflag⟩
    have hkne : k ≠ i := by
      rintro rfl; rw [hb98] at hk97; exact absurd hk97 (by decide)
    exact ⟨k, by omega, kl, hk97, by tauto⟩
  · rintro ⟨k, ik, kl, hk97, _⟩
    have hik : i < k := by omega
    exact ⟨k, by omega, kl, hk97, Or.inr ⟨i, le_refl _, hik, hb98⟩⟩

/-- When the current byte is `97` and nothing was seen before, the bad predicate
    is the same one step later. -/
theorem hasBad_step97 (s : Slice Std.U8) (i : ℕ) (hlen : i < s.val.length)
    (hb97 : s.val[i]? = some (97#u8 : Std.U8)) :
    hasBad s i false ↔ hasBad s (i+1) false := by
  constructor
  · rintro ⟨k, ik, kl, hk97, hflag⟩
    rcases hflag with h | ⟨m, hm1, hm2, hm98⟩
    · exact absurd h (by decide)
    · have hmi : m ≠ i := by
        rintro rfl; rw [hb97] at hm98; exact absurd hm98 (by decide)
      refine ⟨k, by omega, kl, hk97, Or.inr ⟨m, by omega, hm2, hm98⟩⟩
  · rintro ⟨k, ik, kl, hk97, hflag⟩
    rcases hflag with h | ⟨m, hm1, hm2, hm98⟩
    · exact absurd h (by decide)
    · exact ⟨k, by omega, kl, hk97, Or.inr ⟨m, by omega, hm2, hm98⟩⟩

/-- When the current byte is neither `97` nor `98`, the bad predicate is unchanged. -/
theorem hasBad_stepOther (s : Slice Std.U8) (i : ℕ) (hlen : i < s.val.length)
    (hb97 : s.val[i]? ≠ some (97#u8 : Std.U8)) (hb98 : s.val[i]? ≠ some (98#u8 : Std.U8))
    (seen_b : Bool) :
    hasBad s i seen_b ↔ hasBad s (i+1) seen_b := by
  constructor
  · rintro ⟨k, ik, kl, hk97, hflag⟩
    have hkne : k ≠ i := by
      rintro rfl; exact absurd hk97 hb97
    refine ⟨k, by omega, kl, hk97, ?_⟩
    rcases hflag with h | ⟨m, hm1, hm2, hm98⟩
    · exact Or.inl h
    · have hmne : m ≠ i := by
        rintro rfl; exact absurd hm98 hb98
      exact Or.inr ⟨m, by omega, hm2, hm98⟩
  · rintro ⟨k, ik, kl, hk97, hflag⟩
    refine ⟨k, by omega, kl, hk97, ?_⟩
    rcases hflag with h | ⟨m, hm1, hm2, hm98⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, by omega, hm2, hm98⟩

/-- The loop computes `¬ hasBad`, given that every index it touches is valid. -/
theorem loop_char (s : Slice Std.U8) (hlen2 : s.val.length ≤ 100) :
    ∀ (m : ℕ) (i : Std.Usize) (seen_b : Bool),
      (s.val.length : ℕ) ≤ (i:ℕ) + m →
      check_string_loop s i seen_b = ok (decide (¬ hasBad s (i:ℕ) seen_b)) := by
  intro m
  induction m with
  | zero =>
    intro i seen_b hbound
    -- i ≥ length, loop terminates with `done true`
    have hge : (i:ℕ) ≥ s.val.length := by omega
    rw [loop_unfold]
    -- the body checks `i < len` which is false
    have hbody : check_string_loop.body s i seen_b = ok (ControlFlow.done true) := by
      unfold check_string_loop.body
      have hlt : ¬ (i < Slice.len s) := by
        intro hc; exact absurd (show (i:ℕ) < s.val.length from hc) (by omega)
      rw [if_neg hlt]
    rw [hbody]
    show Aeneas.Std.bind _ _ = _
    rw [bind_ok]
    have hd : decide (¬ hasBad s (i:ℕ) seen_b) = true := by
      rw [decide_eq_true_eq]
      rintro ⟨k, hk1, hk2, _, _⟩
      omega
    exact congrArg ok hd.symm
  | succ n ih =>
    intro i seen_b hbound
    by_cases hlt : (i:ℕ) < s.val.length
    · -- process index i, then recurse
      -- the successor index as a `Usize`
      have hmax : (i:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have := hundred_lt_max
        omega
      set i' : Std.Usize := Aeneas.Std.Usize.ofNatCore ((i:ℕ)+1) hmax with hi'
      have hi'val : (i':ℕ) = (i:ℕ) + 1 := rfl
      have hinc : (i + 1#usize) = ok i' := by
        have := incr_valid i hmax
        simpa [hi'] using this
      -- bound for the recursive call
      have hbound' : (s.val.length : ℕ) ≤ (i':ℕ) + n := by
        rw [hi'val]; omega
      rw [loop_unfold, body_step s i seen_b hlt]
      -- the result of the body depends on the byte value at index `i`
      by_cases hb98 : s.val[(i:ℕ)] = (98#u8 : Std.U8)
      · -- byte is 98: recurse with flag true
        rw [if_pos hb98, hinc]
        show Aeneas.Std.bind _ _ = _
        rw [bind_ok, bind_ok]
        show check_string_loop s i' true = _
        -- goal: check_string_loop s i' true = ok (decide ¬hasBad s i seen_b)
        have hrec := ih i' true hbound'
        rw [hrec, hi'val]
        congr 1
        -- hasBad s i seen_b ↔ hasBad s (i+1) true
        have hb98' : s.val[(i:ℕ)]? = some (98#u8 : Std.U8) := by
          rw [List.getElem?_eq_getElem hlt]; exact congrArg some hb98
        rw [decide_eq_decide]
        have hiff := hasBad_step98 s (i:ℕ) hlt hb98' seen_b
        exact not_congr hiff.symm
      · by_cases hb97 : s.val[(i:ℕ)] = (97#u8 : Std.U8)
        · -- byte is 97
          rw [if_neg hb98, if_pos hb97]
          by_cases hsb : seen_b = true
          · -- seen_b = true: done false, hasBad holds
            rw [if_pos hsb]
            show Aeneas.Std.bind _ _ = _
            rw [bind_ok]
            have hbad : hasBad s (i:ℕ) seen_b := by
              refine ⟨(i:ℕ), le_refl _, hlt, ?_, ?_⟩
              · rw [List.getElem?_eq_getElem hlt]; exact congrArg some hb97
              · left; exact hsb
            have hd : decide (¬ hasBad s (i:ℕ) seen_b) = false := by
              simp [decide_eq_false_iff_not, hbad]
            exact congrArg ok hd.symm
          · -- seen_b = false: recurse with false
            rw [if_neg hsb, hinc]
            show Aeneas.Std.bind _ _ = _
            rw [bind_ok, bind_ok]
            show check_string_loop s i' seen_b = _
            have hrec := ih i' seen_b hbound'
            rw [hrec, hi'val]
            congr 1
            have hsb' : seen_b = false := by
              rcases seen_b with _ | _ <;> simp_all
            subst hsb'
            have hb97' : s.val[(i:ℕ)]? = some (97#u8 : Std.U8) := by
              rw [List.getElem?_eq_getElem hlt]; exact congrArg some hb97
            rw [decide_eq_decide]
            exact not_congr (hasBad_step97 s (i:ℕ) hlt hb97').symm
        · -- byte is neither: recurse with seen_b
          rw [if_neg hb98, if_neg hb97, hinc]
          show Aeneas.Std.bind _ _ = _
          rw [bind_ok, bind_ok]
          show check_string_loop s i' seen_b = _
          have hrec := ih i' seen_b hbound'
          rw [hrec, hi'val]
          congr 1
          have hb97' : s.val[(i:ℕ)]? ≠ some (97#u8 : Std.U8) := by
            rw [List.getElem?_eq_getElem hlt]; intro h; exact hb97 (by injection h)
          have hb98' : s.val[(i:ℕ)]? ≠ some (98#u8 : Std.U8) := by
            rw [List.getElem?_eq_getElem hlt]; intro h; exact hb98 (by injection h)
          rw [decide_eq_decide]
          exact not_congr (hasBad_stepOther s (i:ℕ) hlt hb97' hb98' seen_b).symm
    · -- i ≥ length, same as base
      have hge : (i:ℕ) ≥ s.val.length := by omega
      rw [loop_unfold]
      have hbody : check_string_loop.body s i seen_b = ok (ControlFlow.done true) := by
        unfold check_string_loop.body
        rw [if_neg (by intro hc; exact absurd (show (i:ℕ) < s.val.length from hc) (by omega))]
      rw [hbody]
      show Aeneas.Std.bind _ _ = _
      rw [bind_ok]
      have hd : decide (¬ hasBad s (i:ℕ) seen_b) = true := by
        rw [decide_eq_true_eq]
        rintro ⟨k, hk1, hk2, _, _⟩
        omega
      exact congrArg ok hd.symm

end Dev.CheckString

end -- Aegis.CheckString.DevHelper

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
    intro r hr
    -- The loop computes `¬ hasBad s 0 false`.
    have hloop := Dev.CheckString.loop_char s hlen2 s.val.length (0#usize) false (by simp)
    -- `check_string s = check_string_loop s 0 false`
    have hcs : Aegis.CheckString.check_string s
        = Aegis.CheckString.check_string_loop s (0#usize) false := rfl
    have hval : ((0#usize : Std.Usize) : ℕ) = 0 := rfl
    rw [hval] at hloop
    rw [hcs, hloop] at hr
    -- injectivity of `ok`
    have hr_eq : r = decide (¬ Dev.CheckString.hasBad s 0 false) := by
      rw [Result.ok.injEq] at hr
      exact hr.symm
    rw [hr_eq, decide_eq_true_eq]
    -- Now prove `¬ hasBad s 0 false ↔ spec property`.
    constructor
    · intro hnot i hi hi97 j hj
      -- suppose s[j] ≠ 97, then s[j] = 98, giving a bad pattern
      by_contra hne
      have hjlen : j < s.val.length := by omega
      have hj98 : s.val[j].val = 98 := by
        rcases hab j hjlen with h | h
        · exact absurd h hne
        · exact h
      -- apply hnot to get a bad pattern
      apply hnot
      refine ⟨i, by omega, hi, ?_, ?_⟩
      · rw [List.getElem?_eq_getElem hi]
        have : s.val[i] = (97#u8 : Std.U8) := UScalar.val_eq_imp_iff.mpr hi97
        rw [this]
      · right
        refine ⟨j, by omega, hj, ?_⟩
        rw [List.getElem?_eq_getElem hjlen]
        have : s.val[j] = (98#u8 : Std.U8) := UScalar.val_eq_imp_iff.mpr hj98
        rw [this]
    · intro hprop
      rintro ⟨k, hk1, hk2, hk97, hflag⟩
      -- s[k] = 97 with a preceding 98 (or seen_b), contradicts hprop
      rw [List.getElem?_eq_getElem hk2] at hk97
      have hk97val : s.val[k].val = 97 := by
        have h : s.val[k] = (97#u8 : Std.U8) := by injection hk97
        rw [h]; rfl
      rcases hflag with hsb | ⟨m, hm1, hm2, hm98⟩
      · -- seen_b = true means a 98 was seen before k, but with start index 0
        -- actually seen_b here is false, so this branch is impossible
        exact absurd hsb (by decide)
      · -- there is m with a 98 before k
        have hmlen : m < s.val.length := by omega
        rw [List.getElem?_eq_getElem hmlen] at hm98
        have hm98val : s.val[m].val = 98 := by
          have h : s.val[m] = (98#u8 : Std.U8) := by injection hm98
          rw [h]; rfl
        -- use hprop on index k to get s[m] = 97, contradicting = 98
        have := hprop k hk2 hk97val m hm2
        exact absurd this (by rw [hm98val]; decide)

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
