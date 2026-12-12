import Aegis.CheckString.Code.Funs

/-
Proof of `spec_2` (check-if-all-as-appears-before-all-bs).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.CheckString.check_string`

LeetCode problem `check-if-all-as-appears-before-all-bs`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace HelperCheckString

/-- One unfolding step of the Aeneas runtime loop. -/
theorem loop_step {α β : Type*} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x
          match r with
            | cont x => Aeneas.Std.loop body x
            | done x => ok x) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-- When `i < Slice.len s`, `index_usize s i` returns the element. -/
theorem index_usize_eq_ok (s : Slice Std.U8) (i : Std.Usize) (h : i < Slice.len s) :
    Slice.index_usize s i = ok (s[i]) := by
  unfold Aeneas.Std.Slice.index_usize
  have hlt : i.val < s.val.length := by
    simpa [Slice.len] using h
  have hb : s[i]? = some s[i] := by
    rw [show s[i]? = s.val[i.val]? from rfl, List.getElem?_eq_getElem (i := i.val) hlt]
    rfl
  rw [hb]
  rfl

/-- Body when out of bounds: terminates with `done true`. -/
theorem body_eq_done (s : Slice Std.U8) (i : Std.Usize) (seen_b : Bool) (h : ¬ i < Slice.len s) :
    Aegis.CheckString.check_string_loop.body s i seen_b = ok (done true) := by
  unfold Aegis.CheckString.check_string_loop.body
  simp only [h, if_false]

/-- The Result-monad increment succeeds, given the no-wraparound bound. -/
theorem usize_add_one_eq_ok (i : Std.Usize)
    (hb : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result (UScalar UScalarTy.Usize)) =
      ok (UScalar.ofNatCore (i.val + 1) hb) := by
  show UScalar.add i (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.check_bounds
  have h1 : ((1#usize : Std.Usize)).val = 1 := rfl
  have hprop : (↑i + ↑(1#usize : Std.Usize) : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    rw [h1]; exact hb
  split
  · rfl
  · rename_i hfalse
    exact absurd (decide_eq_true_eq.mpr hprop) hfalse

theorem usize_add_one_val (i : Std.Usize)
    (hb : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) (b : Bool) :
    ∃ v : UScalar UScalarTy.Usize,
      (do let i3 ← (i + 1#usize : Result (UScalar UScalarTy.Usize));
          ok (cont (i3, b)) : Result (ControlFlow (UScalar UScalarTy.Usize × Bool) Bool))
        = ok (cont (v, b)) ∧ v.val = i.val + 1 := by
  refine ⟨UScalar.ofNatCore (i.val + 1) hb, ?_, ?_⟩
  · rw [usize_add_one_eq_ok i hb]
    simp only [bind_ok]
  · rfl

/-- When in bounds, the body returns `ok v`, where `v` is either `done _` or `cont (j, _)`
with `j.val = i.val + 1`. -/
theorem body_results (s : Slice Std.U8) (i : Std.Usize) (seen_b : Bool) (h : i < Slice.len s)
    (hb : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (∃ b, Aegis.CheckString.check_string_loop.body s i seen_b = ok (done b)) ∨
    (∃ (j : Std.Usize) (b : Bool), j.val = i.val + 1 ∧
      Aegis.CheckString.check_string_loop.body s i seen_b = ok (cont (j, b))) := by
  unfold Aegis.CheckString.check_string_loop.body
  simp only [if_pos h, index_usize_eq_ok s i h, bind_ok]
  by_cases h98 : s[i] = 98#u8
  · right
    obtain ⟨v, hv_eq, hv_val⟩ := usize_add_one_val i hb true
    refine ⟨v, true, hv_val, ?_⟩
    rw [if_pos h98, hv_eq]
  · by_cases h97 : s[i] = 97#u8
    · by_cases hsb : seen_b
      · left
        exact ⟨false, by rw [if_neg h98, if_pos h97, if_pos hsb]⟩
      · right
        obtain ⟨v, hv_eq, hv_val⟩ := usize_add_one_val i hb seen_b
        refine ⟨v, seen_b, hv_val, ?_⟩
        rw [if_neg h98, if_pos h97, if_neg hsb, hv_eq]
    · right
      obtain ⟨v, hv_eq, hv_val⟩ := usize_add_one_val i hb seen_b
      refine ⟨v, seen_b, hv_val, ?_⟩
      rw [if_neg h98, if_neg h97, hv_eq]

/-- The loop always terminates successfully. -/
theorem check_string_loop_ok (s : Slice Std.U8) (hbig : 100 < 2 ^ UScalarTy.Usize.numBits)
    (hlen : (Slice.len s).val ≤ 100) :
    ∀ (k : ℕ) (i : Std.Usize) (seen_b : Bool),
      (Slice.len s).val ≤ i.val + k →
      Aegis.CheckString.check_string_loop s i seen_b = ok true ∨
      Aegis.CheckString.check_string_loop s i seen_b = ok false := by
  intro k
  induction k with
  | zero =>
    intro i seen_b hk
    have hnlt : ¬ i < Slice.len s := by
      intro hlt
      have hval : i.val < (Slice.len s).val := hlt
      have hlen : (Slice.len s).val = s.val.length := rfl
      have hkk : (Slice.len s).val ≤ i.val := by simpa using hk
      omega
    unfold Aegis.CheckString.check_string_loop
    rw [loop_step]
    dsimp only
    rw [body_eq_done s i seen_b hnlt]
    left
    simp only [bind_ok]
  | succ k ih =>
    intro i seen_b hk
    unfold Aegis.CheckString.check_string_loop
    rw [loop_step]
    dsimp only
    by_cases hlt : i < Slice.len s
    · have hval : i.val < (Slice.len s).val := hlt
      have hlen : (Slice.len s).val = s.val.length := rfl
      have hb : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        omega
      rcases body_results s i seen_b hlt hb with ⟨b, hbeq⟩ | ⟨j, b, hjval, hbeq⟩
      · rw [hbeq]
        simp only [bind_ok]
        cases b <;> simp
      · have hjk : (Slice.len s).val ≤ j.val + k := by
          omega
        have := ih j b hjk
        rw [hbeq]
        simp only [bind_ok]
        exact this
    · rw [body_eq_done s i seen_b hlt]
      left
      simp only [bind_ok]

end HelperCheckString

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
    have hbig : 100 < 2 ^ UScalarTy.Usize.numBits := by
      have hb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
      rw [hb]
      calc 100 < 2 ^ 32 := by norm_num
        _ ≤ 2 ^ System.Platform.numBits :=
            Nat.pow_le_pow_right (by norm_num) System.Platform.le_numBits
    have hlen : (Slice.len s).val ≤ 100 := by
      show s.val.length ≤ 100
      exact hlen2
    have hstart : (Slice.len s).val ≤ (0#usize).val + s.val.length := by
      show s.val.length ≤ 0 + s.val.length
      omega
    have heq : Aegis.CheckString.check_string s =
        Aegis.CheckString.check_string_loop s (0#usize) false := rfl
    have hres := HelperCheckString.check_string_loop_ok s hbig hlen s.val.length (0#usize) false hstart
    rw [heq]
    rcases hres with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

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
