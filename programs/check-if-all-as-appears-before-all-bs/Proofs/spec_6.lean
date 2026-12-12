import Aegis.CheckString.Code.Funs

/-
Proof of `spec_6` (check-if-all-as-appears-before-all-bs).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckString.Code.Helpers

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.CheckString

/-- One unfolding step of `check_string_loop`. -/
theorem check_string_loop_step (s : Slice Std.U8) (i : Std.Usize) (hb : Bool) :
    check_string_loop s i hb =
      Std.bind (check_string_loop.body s i hb) (fun r =>
        match r with
        | (cont y) => check_string_loop s y.1 y.2
        | (done v) => Result.ok v) := by
  rw [check_string_loop.eq_1]
  unfold Aeneas.Std.loop
  simp only []
  congr 1
  funext r
  cases r <;> rfl

/-- The characterizing predicate: from index `i`, with the "b seen before `i`"
flag `hb`, the loop returns `true` iff there is no 'a' (97) at index `p ≥ i`
that is preceded (in `[i, p)`) by a 'b' (98). -/
def Q (s : Slice Std.U8) (i : ℕ) (hb : Bool) : Prop :=
  ∀ (p : ℕ) (_hi : i ≤ p) (_hl : p < s.val.length), s.val[p]'_hl = 97#u8 →
    ¬ (hb ∨ ∃ (q : ℕ) (_qi : i ≤ q) (_ql : q < p) (_hql : q < s.val.length),
        s.val[q]'_hql = 98#u8)

theorem add_one_reduce (s : Slice Std.U8) (i : Std.Usize)
    (hlt : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize) = Result.ok ⟨i.val + 1, hlt⟩ := by
  unfold HAdd.hAdd instHAddUScalarResult
  show (UScalar.add i (1#usize)) = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  simp only [UScalar.ofNatCore]
  split
  · rfl
  · rename_i h; exact absurd (decide_eq_true_eq.mpr hlt) h

theorem index_usize_inbounds (s : Slice Std.U8) (i : Std.Usize)
    (hlt : i.val < s.val.length) : s.index_usize i = Result.ok s.val[i.val] := by
  unfold Slice.index_usize
  have hv : s[i]? = some s.val[i.val] := by
    unfold GetElem?.getElem? instGetElem?SliceUsizeLtNatValLengthVal
    simp only []
    exact List.getElem?_eq_getElem hlt
  rw [hv]

/-- Reduction of the loop body when the index is in bounds. -/
theorem check_string_loop_body_reduce (s : Slice Std.U8) (i : Std.Usize) (hb : Bool)
    (hlt : i.val < s.val.length)
    (hbound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hlen : s.val.length < 2 ^ UScalarTy.Usize.numBits) :
    check_string_loop.body s i hb =
      (if s.val[i.val]'hlt = 98#u8 then Result.ok (ControlFlow.cont (⟨i.val + 1, hbound⟩, true))
       else if s.val[i.val]'hlt = 97#u8 then
         (if hb then Result.ok (ControlFlow.done false)
          else Result.ok (ControlFlow.cont (⟨i.val + 1, hbound⟩, hb)))
       else Result.ok (ControlFlow.cont (⟨i.val + 1, hbound⟩, hb))) := by
  unfold check_string_loop.body
  simp only []
  rw [if_pos (by
    show i < Slice.len s
    rw [Slice.len]; exact Fin.lt_def.mpr hlt)]
  rw [index_usize_inbounds s i hlt]
  rw [add_one_reduce s i hbound]
  simp only [Std.bind_ok]

/-- Shift lemma for byte `97` (`'a'`): the predicate is unchanged when we move
one step forward. -/
theorem Q_step_byte_97 (s : Slice Std.U8) (i : ℕ) (hlen : i < s.val.length)
    (hbyte : s.val[i]'hlen = 97#u8) :
    Q s i false ↔ Q s (i + 1) false := by
  unfold Q
  constructor
  · -- forward: Q s i false → Q s (i+1) false
    intro hQ p _hi _hl hpq hcon
    -- hcon : false=true ∨ ∃ q∈[i+1,p), s[q]=98
    refine hQ p (by omega) _hl hpq ?_
    rcases hcon with hb | ⟨q, _qi, _ql, _hql, hqbyte⟩
    · exact Or.inl hb
    · exact Or.inr ⟨q, by omega, _ql, _hql, hqbyte⟩
  · -- reverse: Q s (i+1) false → Q s i false
    intro hQ p _hi _hl hpq hcon
    -- hcon : false=true ∨ ∃ q∈[i,p), s[q]=98
    rcases hcon with hb | ⟨q, _qi, _ql, _hql, hqbyte⟩
    · exact absurd hb (by decide)
    · -- q ∈ [i,p), s[q]=98. Since q ≥ i and q < p, we have p > i, so p ≥ i+1.
      have hpi : i + 1 ≤ p := by omega
      rcases eq_or_lt_of_le _qi with heq | hlt
      · -- q = i: then s[i] = 98, contradicting hbyte (s[i] = 97)
        subst heq
        have : (97#u8 : Std.U8) = 98#u8 := by rw [← hbyte, hqbyte]
        exact absurd this (by decide)
      · -- q > i, so q ∈ [i+1, p): apply Q s (i+1)
        exact absurd (hQ p hpi _hl hpq (Or.inr ⟨q, hlt, _ql, _hql, hqbyte⟩)) (by simp)

/-- Shift lemma for byte `98` (`'b'`): when we see a 'b' at step `i`, the
predicate with any flag `hb` equals the predicate one step forward with flag
`true`. -/
theorem Q_step_byte_98 (s : Slice Std.U8) (i : ℕ) (hlen : i < s.val.length)
    (hbyte : s.val[i]'hlen = 98#u8) (hb : Bool) :
    Q s i hb ↔ Q s (i + 1) true := by
  constructor
  · -- forward: Q s i hb → Q s (i+1) true
    intro hQ p _hi _hl hpq hcon
    -- p ≥ i+1, s[p]=97. From Q s i, derive contradiction since i ∈ [i,p) with s[i]=98.
    refine hQ p (by omega) _hl hpq ?_
    exact Or.inr ⟨i, le_refl i, by omega, hlen, hbyte⟩
  · -- reverse: Q s (i+1) true → Q s i hb
    intro hQ p _hi _hl hpq hcon
    -- p ≥ i, s[p]=97. Since s[i]=98≠97, p > i, so p ≥ i+1. Then hQ contradicts.
    have hpi : i < p := by
      rcases eq_or_lt_of_le _hi with heq | hlt
      · exfalso
        subst heq
        have : (97#u8 : Std.U8) = 98#u8 := by rw [← hpq, hbyte]
        exact absurd this (by decide)
      · exact hlt
    exact absurd (hQ p (by omega) _hl hpq (Or.inl rfl)) (by simp)

/-- Every slice's length fits below the address space bound. -/
theorem length_lt_two_pow (s : Slice Std.U8) (hlen2 : s.val.length ≤ 100) :
    s.val.length < 2 ^ UScalarTy.Usize.numBits := by
  have hnb : (8 : ℕ) ≤ UScalarTy.Usize.numBits := by
    show (8 : ℕ) ≤ System.Platform.numBits
    exact System.Platform.eight_le_numBits
  calc s.val.length ≤ 100 := hlen2
    _ < 2 ^ 8 := by norm_num
    _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hnb

/-- Base case: when the index is out of bounds, the predicate `Q` is vacuously
true. -/
theorem Q_of_length_le (s : Slice Std.U8) (i : ℕ) (hi : s.val.length ≤ i) :
    Q s i false := by
  intro p _hi _hl _
  exact absurd _hl (by omega)

/-- A byte equal to `97#u8` iff its value is `97`. -/
theorem u8_97_eq (b : Std.U8) : b = 97#u8 ↔ b.val = 97 := by
  constructor
  · intro h; rw [h]; decide
  · intro h
    exact Aeneas.Std.UScalar.val_eq_imp_iff.mpr h

/-- A byte equal to `98#u8` iff its value is `98`. -/
theorem u8_98_eq (b : Std.U8) : b = 98#u8 ↔ b.val = 98 := by
  constructor
  · intro h; rw [h]; decide
  · intro h
    exact Aeneas.Std.UScalar.val_eq_imp_iff.mpr h

/-- When the index is out of bounds, the loop returns `true`. -/
theorem check_string_loop_oob (s : Slice Std.U8) (i : Std.Usize) (hb : Bool)
    (hge : s.val.length ≤ i.val) :
    check_string_loop s i hb = Result.ok true := by
  rw [check_string_loop_step s i hb]
  unfold check_string_loop.body
  simp only []
  rw [if_neg (by
    show ¬ i < Slice.len s
    intro hc
    have : i.val < s.val.length := hc
    omega)]
  simp only [Std.bind_ok]

/-- Main bridge: the loop starting at index `i` with flag `hb` returns `true`
iff the predicate `Q` holds. -/
theorem check_string_loop_true_iff (s : Slice Std.U8)
    (hlen : s.val.length < 2 ^ UScalarTy.Usize.numBits)
    (hab : ∀ (i : ℕ) (_hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
    ∀ (m : ℕ) (i : Std.Usize) (hb : Bool),
      s.val.length - i.val = m → i.val < s.val.length →
      (check_string_loop s i hb = Result.ok true ↔ Q s i.val hb) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hb hmeas hlt
    have hbound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have : i.val + 1 ≤ s.val.length := Nat.lt_iff_add_one_le.mp hlt
      omega
    rw [check_string_loop_step s i hb, check_string_loop_body_reduce s i hb hlt hbound hlen]
    -- case on the byte value
    rcases hab i.val hlt with h97 | h98
    · -- byte = 97
      have h97u8 : s.val[i.val]'hlt = 97#u8 := (u8_97_eq _).mpr h97
      have hnot98 : s.val[i.val]'hlt ≠ 98#u8 := by
        rw [h97u8]; decide
      rw [if_neg hnot98, if_pos h97u8]
      cases hb with
      | true =>
        -- body gives done false → ok false, never ok true; Q s i true is false
        simp only [if_true, Std.bind_ok]
        constructor
        · intro h; rw [Result.ok.injEq] at h; exact absurd h (by decide)
        · intro hQ
          -- Q s i true requires no a at ≥i with b-before; but s[i]=97 with hb=true
          exact absurd (hQ i.val (le_refl i.val) hlt h97u8 (Or.inl rfl)) (by simp)
      | false =>
        -- body gives cont (i+1) false → recurse
        simp only [Bool.false_eq_true, if_false, if_true, Std.bind_ok]
        rw [Q_step_byte_97 s i.val hlt h97u8]
        rcases Nat.lt_or_ge (i.val + 1) s.val.length with hnext | hnext
        · -- in bounds: recurse
          have hiff := ih (s.val.length - (i.val + 1))
            (show s.val.length - (i.val + 1) < m by omega)
            (⟨i.val + 1, hbound⟩ : Std.Usize) false
            (show s.val.length - (⟨i.val + 1, hbound⟩ : Std.Usize).val = s.val.length - (i.val + 1) from rfl)
            hnext
          exact hiff
        · -- out of bounds: next returns ok true; Q s (i+1) false is vacuously true
          have hge : s.val.length ≤ (⟨i.val + 1, hbound⟩ : Std.Usize).val := by
            show s.val.length ≤ i.val + 1; omega
          rw [check_string_loop_oob s (⟨i.val + 1, hbound⟩ : Std.Usize) false hge]
          have hQtrue : Q s (i.val + 1) false := Q_of_length_le s (i.val + 1) hge
          exact iff_of_true rfl hQtrue
    · -- byte = 98
      have h98u8 : s.val[i.val]'hlt = 98#u8 := (u8_98_eq _).mpr h98
      have h97false : s.val[i.val]'hlt ≠ 97#u8 := by
        rw [h98u8]; decide
      rw [if_pos h98u8]
      -- body gives cont (i+1) true → recurse; Q s i hb ↔ Q s (i+1) true
      simp only [if_true, Std.bind_ok]
      rw [Q_step_byte_98 s i.val hlt h98u8 hb]
      rcases Nat.lt_or_ge (i.val + 1) s.val.length with hnext | hnext
      · -- in bounds: recurse
        have hiff := ih (s.val.length - (i.val + 1))
          (show s.val.length - (i.val + 1) < m by omega)
          (⟨i.val + 1, hbound⟩ : Std.Usize) true
          (show s.val.length - (⟨i.val + 1, hbound⟩ : Std.Usize).val = s.val.length - (i.val + 1) from rfl)
          hnext
        exact hiff
      · -- out of bounds: next returns ok true; Q s (i+1) true is vacuously true
        have hge : s.val.length ≤ (⟨i.val + 1, hbound⟩ : Std.Usize).val := by
          show s.val.length ≤ i.val + 1; omega
        rw [check_string_loop_oob s (⟨i.val + 1, hbound⟩ : Std.Usize) true hge]
        have hQtrue : Q s (i.val + 1) true := by
          intro p _hi _hl _; exact absurd _hl (by omega)
        exact iff_of_true rfl hQtrue

/-- Characterization of `findIdx?` returning `some i`: `i` is the least index
whose element satisfies `p`, and it is in bounds. -/
theorem findIdx?_some_is_least {α : Type*} (l : List α) (p : α → Bool) {i : ℕ}
    (h : l.findIdx? p = some i) :
    ∃ (hi : i < l.length), p l[i] ∧ ∀ (j : ℕ) (hj : j < i), ¬ p l[j] := by
  rw [List.findIdx?_eq_some_iff_getElem] at h
  obtain ⟨hi, hpi, hmin⟩ := h
  exact ⟨hi, hpi, hmin⟩

/-- Characterization of the first index in a reversed list satisfying `p` in
terms of the original list: it corresponds to the largest original index. -/
theorem reverse_findIdx?_some_is_max {α : Type*} (l : List α) (p : α → Bool) {k : ℕ}
    (h : l.reverse.findIdx? p = some k) :
    ∃ (hk : k < l.length),
      p l[l.length - 1 - k] ∧ ∀ (m : ℕ) (hm : m < l.length),
        l.length - 1 - k < m → ¬ p l[m] := by
  rw [List.findIdx?_eq_some_iff_getElem] at h
  obtain ⟨hk, hpk, hmin⟩ := h
  have hlen : l.reverse.length = l.length := by simp
  rw [hlen] at hk
  have hge : k < l.reverse.length := by rw [hlen]; exact hk
  have hidxk : l.length - 1 - k < l.length := by omega
  have hrevk : l.reverse[k] = l[l.length - 1 - k]'hidxk := List.getElem_reverse hge
  refine ⟨hk, ?_, ?_⟩
  · -- the element at reverse[k] equals l[len-1-k]
    rw [hrevk] at hpk
    exact hpk
  · intro m hm hmlt
    -- suppose p l[m]; let j be the reverse index of m: j = len-1-m < k
    set j := l.length - 1 - m with hj
    have hjlt : j < k := by omega
    have hjlt' : j < l.reverse.length := by rw [hlen]; omega
    have hidxj : l.length - 1 - j < l.length := by omega
    have hrevj : l.reverse[j] = l[l.length - 1 - j]'hidxj := List.getElem_reverse hjlt'
    have hjm : l.length - 1 - j = m := by omega
    have hpj := hmin j hjlt
    rw [hrevj] at hpj
    -- hpj : ¬ p l[len-1-j]; rewrite index to m
    have hidx_eq : (⟨l.length - 1 - j, hidxj⟩ : Fin l.length) = (⟨m, hm⟩ : Fin l.length) := by
      apply Fin.ext; simp only [Fin.val_mk]; omega
    have heq : l[l.length - 1 - j]'hidxj = l[m]'hm := by
      exact congrArg (fun (x : Fin l.length) => l[x]) hidx_eq
    rw [heq] at hpj
    exact hpj

end Aegis.CheckString

end -- Aegis.CheckString.Code.Helpers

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

  open Aegis.CheckString in
  /-- `Q s 0 false` says: every `'a'` (byte 97) occurs before every `'b'`
    (byte 98). -/
  theorem Q_zero_iff (s : Slice Std.U8) :
      Q s 0 false ↔ ∀ (p q : ℕ) (hp : p < s.val.length) (hq : q < s.val.length),
        s.val[p].val = 97 → s.val[q].val = 98 → p ≤ q := by
    unfold Q
    constructor
    · intro hQ p q hp hq hpa hqb
      by_contra hlt
      push_neg at hlt
      exact hQ p (Nat.zero_le p) hp ((Aegis.CheckString.u8_97_eq _).mpr hpa)
        (Or.inr ⟨q, Nat.zero_le q, hlt, hq, (Aegis.CheckString.u8_98_eq _).mpr hqb⟩)
    · intro hQ p hhi hhl hpa hcon
      refine Or.elim hcon (fun hb => absurd hb (by decide)) ?_
      rintro ⟨q, _qi, _ql, hq, hqb⟩
      have hpa' := (Aegis.CheckString.u8_97_eq _).mp hpa
      have hqb' := (Aegis.CheckString.u8_98_eq _).mp hqb
      have := hQ p q hhl hq hpa' hqb'
      omega

  open Aegis.CheckString in
  /-- The predicate `Q s 0 false` is equivalent to `lastA < firstB`. -/
  theorem Q_zero_iff_lastA_firstB (s : Slice Std.U8)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      Q s 0 false ↔ lastA s < firstB s := by
    rw [Q_zero_iff]
    set l := s.val with hl
    -- value-equality versions of the predicates on bytes
    have hp97 : ∀ (m : ℕ) (hm : m < l.length),
        (decide (l[m].val = 97) = true ↔ l[m].val = 97) := fun _ _ => by simp
    have hp98 : ∀ (m : ℕ) (hm : m < l.length),
        (decide (l[m].val = 98) = true ↔ l[m].val = 98) := fun _ _ => by simp
    -- case split on existence of 'a' (byte 97) and 'b' (byte 98)
    unfold lastA firstB
    cases hA : l.reverse.findIdx? (fun x => decide (x.val = 97)) with
    | none =>
      -- no 'a': lastA = -1, LHS vacuously true since no index has byte 97
      have hnA : ∀ (m : ℕ) (hm : m < l.length), l[m].val ≠ 97 := by
        intro m hm hcontra
        have hmem : l[m] ∈ l.reverse := by
          exact List.mem_reverse.mpr (List.mem_iff_getElem.mpr ⟨m, hm, rfl⟩)
        have := List.findIdx?_eq_none_iff.mp hA (l[m]) hmem
        simp [hcontra] at this
      cases hB : l.findIdx? (fun x => decide (x.val = 98)) with
      | none =>
        -- no 'b': firstB = len, lastA = -1 < len
        have hnB : ∀ (m : ℕ) (hm : m < l.length), l[m].val ≠ 98 := by
          intro m hm hcontra
          have := List.findIdx?_eq_none_iff.mp hB (l[m])
            (List.mem_iff_getElem.mpr ⟨m, hm, rfl⟩)
          simp [hcontra] at this
        simp only [none]
        constructor
        · intro _; omega
        · intro _
          intro p q hp hq hpa hqb
          exact absurd hpa (hnA p hp)
      | some k =>
        -- some 'b' at index k: firstB = k ≥ 0 = lastA's lower bound
        simp only [none]
        constructor
        · intro _; omega
        · intro _
          intro p q hp hq hpa hqb
          exact absurd hpa (hnA p hp)
    | some k' =>
      -- there is an 'a' at largest index a_max = len-1-k'; firstB splits on 'b'
      obtain ⟨hak, hpa_max, hmax_prop⟩ :=
        reverse_findIdx?_some_is_max l (fun x => decide (x.val = 97)) hA
      -- a_max is the largest index with byte 97
      have ha97 : l[l.length - 1 - k'].val = 97 := by simpa using hpa_max
      have ha_max_lt : l.length - 1 - k' < l.length := by omega
      constructor
      · -- forward: from the universal condition, derive a_max < firstB
        intro hQ
        cases hB : l.findIdx? (fun x => decide (x.val = 98)) with
        | none =>
          -- no 'b': firstB = len, and a_max < len
          simp only [none]
          omega
        | some k =>
          -- some 'b' at b_min = k; from hQ applied to a_max and k: a_max ≤ k
          obtain ⟨hkl, hpb_min, hmin_prop⟩ :=
            findIdx?_some_is_least l (fun x => decide (x.val = 98)) hB
          have hb98 : l[k].val = 98 := by simpa using hpb_min
          have hle : l.length - 1 - k' ≤ k := hQ _ k ha_max_lt hkl ha97 hb98
          -- strict: a_max ≠ k since byte at a_max is 97 ≠ 98
          have hne : l.length - 1 - k' ≠ k := by
            intro h
            subst h
            omega
          have h1 : l.length - 1 - k' < k := lt_of_le_of_ne hle hne
          have hcast : (l.length : ℤ) - 1 - (k' : ℤ) = ((l.length - 1 - k' : ℕ) : ℤ) := by
            have := hak; omega
          dsimp only
          rw [hcast]
          exact_mod_cast h1
      · -- backward: from a_max < firstB, derive the universal condition
        intro hlt
        intro p q hp hq hpa hqb
        -- p satisfies byte 97, so p ≤ a_max (maximality)
        have hple : p ≤ l.length - 1 - k' := by
          by_contra hcon
          push_neg at hcon
          have hden := hmax_prop p hp hcon
          apply hden
          simp [hpa]
        -- q satisfies byte 98, so q ≥ b_min (minimality), if any 'b' exists
        cases hB : l.findIdx? (fun x => decide (x.val = 98)) with
        | none =>
          -- no 'b': contradiction since q has byte 98
          exfalso
          have hmem : l[q] ∈ l := List.mem_iff_getElem.mpr ⟨q, hq, rfl⟩
          have := List.findIdx?_eq_none_iff.mp hB (l[q]) hmem
          simp [hqb] at this
        | some k =>
          obtain ⟨hkl, hpb_min, hmin_prop⟩ :=
            findIdx?_some_is_least l (fun x => decide (x.val = 98)) hB
          have hb98 : l[k].val = 98 := by simpa using hpb_min
          have hqge : k ≤ q := by
            by_contra hcon
            push_neg at hcon
            have hden := hmin_prop q hcon
            apply hden
            simp [hqb]
          -- from hlt: a_max < k (firstB); combine p ≤ a_max < k ≤ q
          have hcast : (l.length : ℤ) - 1 - (k' : ℤ) = ((l.length - 1 - k' : ℕ) : ℤ) := by
            have := hak; omega
          have hlt1 : l.length - 1 - k' < k := by
            rw [hB] at hlt
            dsimp only at hlt
            rw [hcast] at hlt; exact_mod_cast hlt
          omega

  /-- Whenever check_string(s) returns a result r, r = true if and only if lastA < firstB, where lastA is the largest index i with 0 <= i < len(s) and s[i] = 97 ('a'), or lastA = -1 if there is no such index; and firstB is the smallest index i with 0 <= i < len(s) and s[i] = 98 ('b'), or firstB = len(s) if there is no such index.
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_6 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
        (r = true ↔ lastA s < firstB s) := by
    intro r hr
    have hlen : s.val.length < 2 ^ UScalarTy.Usize.numBits :=
      Aegis.CheckString.length_lt_two_pow s hlen2
    have hiff := Aegis.CheckString.check_string_loop_true_iff s hlen hab
      s.val.length 0#usize false (by simp) hlen1
    rw [show Aegis.CheckString.check_string s = Aegis.CheckString.check_string_loop s 0#usize false from rfl] at hr
    rw [hr] at hiff
    rw [Result.ok.injEq] at hiff
    rw [hiff]
    exact Q_zero_iff_lastA_firstB s hab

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
