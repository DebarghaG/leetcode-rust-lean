import Aegis.CheckString.Code.Funs

/-
Proof of `spec_1` (check-if-all-as-appears-before-all-bs).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.CheckString.check_string`

LeetCode problem `check-if-all-as-appears-before-all-bs`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.CheckString

/-- The platform word size is at least 7 (hence `2^numBits > 100`). -/
theorem seven_le_numBits : 7 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> omega

/-- The successor index computation: `i + 1#usize` succeeds whenever the result
    fits in 64 bits. -/
theorem usize_add_one_eq_ok (i : Std.Usize)
    (h : (i:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ v : Std.Usize, (i + 1#usize) = ok v ∧ (v:ℕ) = (i:ℕ) + 1 := by
  have hnum : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  have hb : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize ((i:ℕ) + (1#usize : Std.Usize).val) = true := by
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    unfold Aeneas.Std.UScalar.check_bounds
    rw [h1, hnum]
    exact decide_eq_true_iff.mpr h
  refine ⟨⟨(i:ℕ)+1, h⟩, ?_, rfl⟩
  show Aeneas.Std.UScalar.add i (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.check_bounds
  rw [dif_pos hb]
  rfl



  theorem check_string_loop_eq (s : Slice Std.U8) (i : Std.Usize) (seen_b : Bool) :
      Aegis.CheckString.check_string_loop s i seen_b =
        (do let r ← Aegis.CheckString.check_string_loop.body s i seen_b
            match r with
            | ControlFlow.cont x => Aegis.CheckString.check_string_loop s x.1 x.2
            | ControlFlow.done x => ok x) := by
    simp only [Aegis.CheckString.check_string_loop]
    rw [Aeneas.Std.loop]
    dsimp only
    congr 1
    funext r
    cases r with
    | cont x => rfl
    | done x => rfl

  open Aeneas.Std in
  theorem index_usize_eq_ok (s : Slice Std.U8) (i : Std.Usize) (h : (i:ℕ) < s.val.length) :
      s.index_usize i = ok (s.val[(i:ℕ)]) := by
    unfold Slice.index_usize
    have heq : s[i]? = s.val[(i:ℕ)]? := rfl
    rw [heq, List.getElem?_eq_getElem h]

  open Aeneas.Std in
  theorem lt_len_iff (s : Slice Std.U8) (i : Std.Usize) :
      i < s.len ↔ (i:ℕ) < s.val.length := by
    constructor
    · intro h
      exact Nat.lt_of_succ_le h
    · intro h
      exact Nat.lt_of_succ_le (by exact_mod_cast h)

 /-- `Bad s i sb`: starting the scan at index `i` with flag `sb`, there is a "bad"
      pattern: an 'a' (97) at some position `p ≥ i` preceded (before `p`, and either
      before `i` with `sb` or at/after `i`) by a 'b' (98). -/
  def Bad (s : Slice Std.U8) (i : ℕ) (sb : Bool) : Prop :=
    ∃ (p : ℕ) (hp : p < s.val.length), i ≤ p ∧ (s.val[p]'hp).val = 97 ∧
      ∃ (q : ℕ) (hq : q < s.val.length), q < p ∧ ((q < i ∧ sb) ∨ (i ≤ q)) ∧
        (s.val[q]'hq).val = 98

  open Aeneas.Std in
  theorem check_string_loop_char (s : Slice Std.U8)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98)
      (hlen : s.val.length ≤ 100) :
      ∀ (k : ℕ) (i : Std.Usize) (sb : Bool), (i:ℕ) ≤ s.val.length →
        s.val.length - (i:ℕ) ≤ k →
        -- consistency: there is a 'b' before `i` iff the flag is set
        ((∃ (q : ℕ) (hq : q < s.val.length), q < (i:ℕ) ∧ (s.val[q]'hq).val = 98) ↔ sb) →
        ∀ (r : Bool), Aegis.CheckString.check_string_loop s i sb = ok r →
          (r = true ↔ ¬ Bad s (i:ℕ) sb) := by
    intro k
    induction k with
    | zero =>
      intro i sb hi hki hsb r heq
      -- i ≥ n, so loop terminates immediately returning true
      have hin : ¬ ((i:ℕ) < s.val.length) := by omega
      have hnotlen : ¬ (i < s.len) := by
        rw [lt_len_iff]; exact hin
      -- compute the loop body
      rw [check_string_loop_eq] at heq
      simp only [Aegis.CheckString.check_string_loop.body] at heq
      -- the `if i < i1` is false
      rw [if_neg hnotlen] at heq
      simp only [bind_ok] at heq
      have hr : r = true := by
        simpa using heq
      subst hr
      constructor
      · intro _
        rintro ⟨p, hp, hip, _, q, hq, _, _, _⟩
        omega
      · intro _; rfl
    | succ k ih =>
      intro i sb hi hki hcons r heq
      by_cases hilt : (i:ℕ) < s.val.length
      · -- i < len: process one byte
        have hilen : i < s.len := by rw [lt_len_iff]; exact hilt
        rw [check_string_loop_eq] at heq
        simp only [Aegis.CheckString.check_string_loop.body] at heq
        rw [if_pos hilen] at heq
        -- index_usize reduces to ok (s.val[i])
        have hidx : s.index_usize i = ok (s.val[(i:ℕ)]) := index_usize_eq_ok s i hilt
        rw [hidx] at heq
        simp only [bind_ok] at heq
        rcases hab (i:ℕ) hilt with h97 | h98
        · -- byte = 97
          have hc98 : ¬ ((s.val[(i:ℕ)]) = 98#u8) := by
            intro h
            have h2 : (s.val[(i:ℕ)]).val = 98 := UScalar.val_eq_imp_iff.mp h
            omega
          rw [if_neg hc98, if_pos (UScalar.val_eq_imp_iff.mpr h97)] at heq
          -- inner if on (sb = true)
          by_cases hsb : sb = true
          · -- result is `done false`
            rw [if_pos hsb] at heq
            simp only [bind_ok] at heq
            have hr : r = false := by simpa using heq
            -- Bad s ↑i true holds
            have hbad : Bad s (i:ℕ) sb := by
              obtain ⟨q, hq, hqlt, hqb⟩ := (hcons.mpr hsb)
              exact ⟨(i:ℕ), hilt, le_refl _, h97, q, hq, hqlt, Or.inl ⟨hqlt, hsb⟩, hqb⟩
            subst hr
            constructor
            · intro hcontra; exact absurd hcontra (by simp)
            · intro hbadcontra; exact absurd hbad hbadcontra
          · -- sb = false, recurse
            rw [if_neg hsb] at heq
            obtain ⟨x, hx, hxval⟩ := usize_add_one_eq_ok i
              (by
                have h7 := seven_le_numBits
                have hbound : (2:ℕ)^7 ≤ 2 ^ UScalarTy.Usize.numBits :=
                  Nat.pow_le_pow_right (by norm_num) h7
                have hlt : (i:ℕ) + 1 ≤ 101 := by omega
                have : (101:ℕ) < 2^7 := by norm_num
                omega)
            rw [hx] at heq
            simp only [bind_ok] at heq
            have hxle : (x:ℕ) ≤ s.val.length := by omega
            have hxki : s.val.length - (x:ℕ) ≤ k := by omega
            have hxcons : (∃ (q : ℕ) (hq : q < s.val.length), q < (x:ℕ) ∧ (s.val[q]'hq).val = 98) ↔ sb = true := by
              constructor
              · intro hex
                obtain ⟨q, hq, hqlt, hqb⟩ := hex
                -- q < x = i+1, so q ≤ i. q ≠ i since s[i]=97. So q < i, contradicting hcons.
                have hqi : q < (i:ℕ) := by
                  rcases lt_or_ge q (i:ℕ) with h | h
                  · exact h
                  · exfalso
                    have hpe : q = (i:ℕ) := by omega
                    subst hpe
                    omega
                exact absurd (hcons.mp (⟨q, hq, hqi, hqb⟩ :
                  ∃ (q : ℕ) (hq : q < s.val.length), q < (i:ℕ) ∧ (s.val[q]'hq).val = 98)) hsb
              · intro h; exact absurd h hsb
            have hIH := ih x sb hxle hxki hxcons r heq
            have hxval' : (x:ℕ) = (i:ℕ) + 1 := hxval
            -- Bad equivalence: Bad s i sb ↔ Bad s (i+1) sb
            have hbad_iff : Bad s (i:ℕ) sb ↔ Bad s ((i:ℕ)+1) sb := by
              constructor
              · rintro ⟨p, hp, hip, hpa, q, hq, hqp, hcond, hb⟩
                -- hcond with flag sb forces ↑i ≤ q; and q ≠ ↑i since s[i]=97≠98
                have hiq : (i:ℕ) ≤ q := by
                  rcases hcond with ⟨_, hbad⟩ | h
                  · exact absurd hbad hsb
                  · exact h
                have hne : q ≠ (i:ℕ) := by
                  intro hpe; subst hpe
                  omega
                refine ⟨p, hp, by omega, hpa, q, hq, hqp, Or.inr (by omega), hb⟩
              · rintro ⟨p, hp, hip, hpa, q, hq, hqp, hcond, hb⟩
                refine ⟨p, hp, by omega, hpa, q, hq, hqp, ?_, hb⟩
                rcases hcond with ⟨hq_lt, hbool⟩ | hq_ge
                · rcases lt_or_ge q (i:ℕ) with h | h
                  · exact Or.inl ⟨h, hbool⟩
                  · exact Or.inr h
                · exact Or.inr (by omega)
            rw [hIH, hxval']
            exact not_congr hbad_iff.symm
        · -- byte = 98
          rw [if_pos (UScalar.val_eq_imp_iff.mpr h98)] at heq
          -- heq : (do let x ← i + 1#usize; check_string_loop s x true) = ok r
          obtain ⟨x, hx, hxval⟩ := usize_add_one_eq_ok i
            (by
              have h7 := seven_le_numBits
              have hbound : (2:ℕ)^7 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h7
              have hlt : (i:ℕ) + 1 ≤ 101 := by omega
              have : (101:ℕ) < 2^7 := by norm_num
              omega)
          rw [hx] at heq
          simp only [bind_ok] at heq
          -- now heq : check_string_loop s x true = ok r
          have hxle : (x:ℕ) ≤ s.val.length := by omega
          have hxki : s.val.length - (x:ℕ) ≤ k := by omega
          -- consistency at x: ∃ q < x, b ↔ true
          have hxcons : (∃ (q : ℕ) (hq : q < s.val.length), q < (x:ℕ) ∧ (s.val[q]'hq).val = 98) ↔ true := by
            refine iff_of_true ⟨(i:ℕ), hilt, ?_, h98⟩ rfl
            omega
          have hIH := ih x true hxle hxki hxcons r heq
          have hxval' : (x:ℕ) = (i:ℕ) + 1 := hxval
          -- Bad equivalence: Bad s i sb ↔ Bad s (i+1) true
          have hbad_iff : Bad s (i:ℕ) sb ↔ Bad s ((i:ℕ)+1) true := by
            constructor
            · rintro ⟨p, hp, hip, hpa, q, hq, hqp, hcond, hb⟩
              -- since s[i]=98 and s[p]=97, p > i, so p ≥ i+1
              have hpi : (i:ℕ) < p := by
                rcases lt_or_ge (i:ℕ) p with h | h
                · exact h
                · exfalso
                  have hpe : p = (i:ℕ) := by omega
                  subst hpe
                  omega
              refine ⟨p, hp, by omega, hpa, q, hq, hqp, ?_, hb⟩
              rcases lt_or_ge q ((i:ℕ)+1) with h | h
              · exact Or.inl ⟨h, rfl⟩
              · exact Or.inr h
            · rintro ⟨p, hp, hip, hpa, q, hq, hqp, hcond, hb⟩
              -- here hcond : (q < i+1 ∧ true) ∨ (i+1 ≤ q)
              -- need Bad s i sb : use same p (p ≥ i+1 ≥ i), q
              refine ⟨p, hp, by omega, hpa, q, hq, hqp, ?_, hb⟩
              rcases hcond with ⟨hq_lt, _⟩ | hq_ge
              · -- q < i+1 means q ≤ i. If q < i then need sb; from hcons sb=true
                rcases lt_or_ge q (i:ℕ) with h | h
                · exact Or.inl ⟨h, by
                    have : (∃ (qq : ℕ) (hqq : qq < s.val.length), qq < (i:ℕ) ∧ (s.val[qq]'hqq).val = 98) :=
                      ⟨q, hq, h, hb⟩
                    exact (hcons.mp this)⟩
                · exact Or.inr h
              · exact Or.inr (by omega)
          rw [hIH, hxval']
          exact not_congr hbad_iff.symm
      · -- i ≥ n: loop terminates immediately returning true
        have hin : ¬ ((i:ℕ) < s.val.length) := by omega
        have hnotlen : ¬ (i < s.len) := by
          rw [lt_len_iff]; exact hin
        rw [check_string_loop_eq] at heq
        simp only [Aegis.CheckString.check_string_loop.body] at heq
        rw [if_neg hnotlen] at heq
        simp only [bind_ok] at heq
        have hr : r = true := by
          simpa using heq
        subst hr
        constructor
        · intro _
          rintro ⟨p, hp, hip, _, q, hq, _, _, _⟩
          omega
        · intro _; rfl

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
    intro r heq
    have h0 : ((0#usize : Std.Usize):ℕ) = 0 := rfl
    have hcons0 : (∃ (q : ℕ) (hq : q < s.val.length), q < ((0#usize : Std.Usize):ℕ) ∧ (s.val[q]'hq).val = 98) ↔ false := by
      constructor
      · rintro ⟨q, hq, hqlt, _⟩
        omega
      · intro h; exact absurd h (by simp)
    have hmain := check_string_loop_char s hab hlen2 s.val.length (0#usize) false
      (by simp) (by simp) hcons0 r heq
    rw [hmain]
    constructor
    · intro hnotbad i j hi hj ha hb
      -- goal: i < j. Suppose not.
      by_contra hcon
      push_neg at hcon  -- j ≤ i
      rcases lt_or_eq_of_le hcon with hlt | heq
      · -- j < i : bad pattern a at i, b at j
        exact hnotbad ⟨i, hi, by omega, ha, j, hj, hlt, Or.inr (by omega), hb⟩
      · -- j = i : s[i] = 97 and = 98
        subst heq
        omega
    · intro hbad
      -- ¬Bad s 0 false : unfold
      rintro ⟨p, hp, _, hpa, q, hq, hqp, _, hb⟩
      -- p is position of 'a', q < p position of 'b'. RHS says a before b: p < q. Contradiction.
      exact absurd (hbad p q hp hq hpa hb) (by omega)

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
