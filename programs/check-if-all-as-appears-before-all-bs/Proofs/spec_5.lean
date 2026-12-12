import Aegis.CheckString.Code.Funs

/-
Proof of `spec_5` (check-if-all-as-appears-before-all-bs).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckStringSemantics

/-!
# Semantic characterization of `Aegis.CheckString.check_string`

We prove that `check_string_loop s i sb` returns `ok (decide (¬ Bad s i sb))`,
where `Bad` says: from index `i` onward there is an 'a' (97) that has a 'b'
(98) at some earlier index (or the `sb` flag was set).
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.CheckString

/-- The "bad" predicate: starting from index `k`, there is an index `a` with
    `s[a] = 97` ('a') and either the `sb` flag was already true, or there is an
    index `b` with `k ≤ b < a` and `s[b] = 98` ('b'). -/
def Bad (s : Slice Std.U8) (k : ℕ) (sb : Bool) : Prop :=
  ∃ (a : ℕ), a < s.val.length ∧ k ≤ a ∧ s.val[a]!.val = 97 ∧
    (sb ∨ ∃ (b : ℕ), b < a ∧ k ≤ b ∧ s.val[b]!.val = 98)

instance (s : Slice Std.U8) (k : ℕ) (sb : Bool) : Decidable (Bad s k sb) := by
  unfold Bad
  infer_instance

/-- Shorthand to state the byte value at an index. -/
private abbrev byteAt (s : Slice Std.U8) (j : ℕ) := s.val[j]!.val

/-- If the byte at `j` is `98`, then `Bad s j sb` is equivalent to `Bad s (j+1) true`:
    the witness `a = j` is excluded because `s[j] ≠ 97`, and the inner `b` cannot be
    `j` either for the same reason, so everything shifts up by one. -/
theorem bad_step_98 (s : Slice Std.U8) (j : ℕ) (sb : Bool)
    (hj : j < s.val.length) (h98 : byteAt s j = 98) :
    Bad s j sb ↔ Bad s (j + 1) true := by
  constructor
  · rintro ⟨a, ha1, ha2, ha3, -⟩
    -- a ≥ j; if a = j then s[j] = 97 contradicts h98
    have haj : j + 1 ≤ a := by
      by_contra hcon
      have haj' : a = j := by omega
      rw [haj'] at ha3
      simp only [byteAt] at h98
      rw [ha3] at h98
      exact absurd h98 (by decide)
    exact ⟨a, ha1, haj, ha3, Or.inl rfl⟩
  · rintro ⟨a, ha1, ha2, ha3, -⟩
    -- use b = j, since s[j] = 98
    exact ⟨a, ha1, by omega, ha3, Or.inr ⟨j, by omega, by omega, h98⟩⟩

/-- If the byte at `j` is `97` and the flag was already `true`, then `Bad s j true`
    holds (witnessed by `a = j`). -/
theorem bad_97_true_holds (s : Slice Std.U8) (j : ℕ)
    (hj : j < s.val.length) (h97 : byteAt s j = 97) :
    Bad s j true :=
  ⟨j, hj, le_refl j, h97, Or.inl rfl⟩

/-- If the byte at `j` is `97`, then `Bad s j false` is equivalent to `Bad s (j+1) false`. -/
theorem bad_step_97_false (s : Slice Std.U8) (j : ℕ)
    (hj : j < s.val.length) (h97 : byteAt s j = 97) :
    Bad s j false ↔ Bad s (j + 1) false := by
  constructor
  · rintro ⟨a, ha1, ha2, ha3, hdisj⟩
    rcases hdisj with hb | ⟨b, hba, hb2, hb3⟩
    · exact absurd hb (by decide)
    · -- b < a, j ≤ b, s[b] = 98; so a > b ≥ j, and b ≠ j (s[j]=97≠98)
      have hbne : b ≠ j := by
        intro hbj; rw [hbj] at hb3
        simp only [byteAt] at h97 hb3; omega
      have haj : j + 1 ≤ a := by omega
      have hbge : j + 1 ≤ b := by omega
      exact ⟨a, ha1, haj, ha3, Or.inr ⟨b, hba, hbge, hb3⟩⟩
  · rintro ⟨a, ha1, ha2, ha3, hdisj⟩
    rcases hdisj with hb | ⟨b, hba, hb2, hb3⟩
    · exact absurd hb (by decide)
    · exact ⟨a, ha1, by omega, ha3, Or.inr ⟨b, hba, by omega, hb3⟩⟩

/-- If the byte at `j` is neither `97` nor `98`, then `Bad s j sb` is equivalent to
    `Bad s (j+1) sb`. -/
theorem bad_step_neither (s : Slice Std.U8) (j : ℕ) (sb : Bool)
    (hj : j < s.val.length) (hne97 : byteAt s j ≠ 97) (hne98 : byteAt s j ≠ 98) :
    Bad s j sb ↔ Bad s (j + 1) sb := by
  constructor
  · rintro ⟨a, ha1, ha2, ha3, hdisj⟩
    have haj : j + 1 ≤ a := by
      by_contra hcon
      have haj' : a = j := by omega
      rw [haj'] at ha3; exact hne97 ha3
    refine ⟨a, ha1, haj, ha3, ?_⟩
    rcases hdisj with hb | ⟨b, hba, hb2, hb3⟩
    · exact Or.inl hb
    · have hbne : b ≠ j := by
        intro hbj; rw [hbj] at hb3; exact absurd hb3 hne98
      have hbge : j + 1 ≤ b := by omega
      exact Or.inr ⟨b, hba, hbge, hb3⟩
  · rintro ⟨a, ha1, ha2, ha3, hdisj⟩
    refine ⟨a, ha1, by omega, ha3, ?_⟩
    rcases hdisj with hb | ⟨b, hba, hb2, hb3⟩
    · exact Or.inl hb
    · exact Or.inr ⟨b, hba, by omega, hb3⟩

/-- Small natural numbers fit inside a `Usize` address. -/
theorem small_lt_two_pow_numBits (j : ℕ) (hj : j < 100) :
    j + 1 < 2 ^ UScalarTy.Usize.numBits := by
  have h8 : 8 ≤ UScalarTy.Usize.numBits := by
    show 8 ≤ System.Platform.numBits
    exact System.Platform.eight_le_numBits
  have : (2 : ℕ) ^ 8 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h8
  omega

/-- The increment address `i + 1#usize` reduces to a pure value when the bound holds. -/
theorem addr_eq (i : Std.Usize) (hb : ((i : ℕ) + 1) < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result (Std.Usize)) =
      Result.ok (⟨(i : ℕ) + 1, hb⟩ : Std.Usize) := by
  show Aeneas.Std.UScalar.add i (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.ofNatCore
  simp only [Aeneas.Std.UScalar.check_bounds]
  have hcond : decide (((i : ℕ) + ↑(1#usize)) < 2 ^ UScalarTy.Usize.numBits) = true := by
    have he : ((i : ℕ) + ↑(1#usize)) = (i : ℕ) + 1 := by rfl
    rw [he, decide_eq_true_eq]; exact hb
  rw [dif_pos hcond]
  rfl

/-- The "increment" body branch reduces to a pure `cont`. -/
theorem incr_branch (i : Std.Usize) (v : Bool)
    (hb : ((i : ℕ) + 1) < 2 ^ UScalarTy.Usize.numBits) :
    (do let i3 ← i + 1#usize; ok (cont (i3, v)) :
        Result (ControlFlow (Std.Usize × Bool) Bool)) =
      Result.ok (cont ((⟨(i : ℕ) + 1, hb⟩ : Std.Usize), v)) := by
  rw [show (do let i3 ← i + 1#usize; ok (cont (i3, v)) :
        Result (ControlFlow (Std.Usize × Bool) Bool))
        = @Aeneas.Std.bind _ _ (i + 1#usize) (fun i3 => ok (cont (i3, v))) from rfl]
  rw [addr_eq i hb]
  rw [Std.pure_bind]

/-- In-bounds indexing via `index_usize` returns the element. -/
theorem index_usize_eq_ok (s : Slice Std.U8) (i : Std.Usize)
    (h : (i : ℕ) < s.val.length) :
    s.index_usize i = Result.ok (s.val[(i : ℕ)]!) := by
  unfold Aeneas.Std.Slice.index_usize
  simp only [Aeneas.Std.instGetElem?ListUsizeLtNatValLength,
    Aeneas.Std.instGetElemListUsizeLtNatValLength, GetElem?.getElem?]
  rw [List.get?Internal_eq_getElem?, List.getElem?_eq_getElem h]
  dsimp only []
  exact congrArg Result.ok (List.Inhabited_getElem_eq_getElem! s.val (i : ℕ) h)

/-- One-step unfolding of the loop. -/
theorem check_string_loop_step (s : Slice Std.U8) (i : Std.Usize) (sb : Bool) :
    Aegis.CheckString.check_string_loop s i sb =
      @Aeneas.Std.bind _ _ (Aegis.CheckString.check_string_loop.body s i sb)
        (fun r => match r with
          | ControlFlow.cont x => Aegis.CheckString.check_string_loop s x.1 x.2
          | ControlFlow.done v => Result.ok v) := by
  have rec_eq : ∀ (x : Std.Usize × Bool),
      Aeneas.Std.loop
        (fun x => Aegis.CheckString.check_string_loop.body s x.1 x.2) x
        = Aegis.CheckString.check_string_loop s x.1 x.2 := by
    intro x
    rw [Aegis.CheckString.check_string_loop.eq_def]
  conv_lhs => rw [Aegis.CheckString.check_string_loop.eq_def]
  conv_lhs => unfold Aeneas.Std.loop
  dsimp only []
  simp only [rec_eq]
  congr 1
  funext r
  cases r <;> rfl

/-- Semantic equation: the loop returns `ok (decide (¬ Bad s i sb))`. -/
theorem check_string_loop_eq (s : Slice Std.U8) (hlen : s.val.length ≤ 100)
    (i : Std.Usize) (sb : Bool) :
    Aegis.CheckString.check_string_loop s i sb =
      Result.ok (decide (¬ Bad s (i : ℕ) sb)) := by
  -- strong induction on the distance from `i` to the length
  have key : ∀ (n : ℕ), ∀ (i : Std.Usize) (sb : Bool),
      s.val.length - (i : ℕ) ≤ n →
      Aegis.CheckString.check_string_loop s i sb =
        Result.ok (decide (¬ Bad s (i : ℕ) sb)) := by
    intro n
    induction n with
    | zero =>
      intro i sb hn
      -- length - i ≤ 0 means i ≥ length
      have hge : s.val.length ≤ (i : ℕ) := by omega
      rw [check_string_loop_step]
      conv_lhs => unfold Aegis.CheckString.check_string_loop.body
      dsimp only []
      have hlt : ¬ (i < Slice.len s) := by
        intro h; exact absurd h (by simpa [Aeneas.Std.Slice.len] using hge)
      rw [if_neg hlt]
      -- body = ok (done true), so the bind reduces to ok true
      have hbad : ¬ Bad s (i : ℕ) sb := by
        rintro ⟨a, ha1, ha2, -, -⟩
        omega
      rw [Std.pure_bind]
      simp only [decide_eq_true_eq]
      exact congrArg Result.ok (by simpa using hbad)
    | succ n ih =>
      intro i sb hn
      by_cases hlt : i < Slice.len s
      · -- in bounds: compute on the byte at i
        have h98 : (i : ℕ) < s.val.length := by
          simpa [Aeneas.Std.Slice.len] using hlt
        rw [check_string_loop_step]
        conv_lhs => unfold Aegis.CheckString.check_string_loop.body
        dsimp only []
        rw [if_pos hlt]
        rw [show Slice.index_usize s i = Result.ok (s.val[(i : ℕ)]!) from
          index_usize_eq_ok s i h98]
        rw [Std.pure_bind]
        -- reduce the outer match on the byte value
        set j := (i : ℕ) with hj
        by_cases h98eq : s.val[j]! = (98#u8 : Std.U8)
        · -- byte = 98: recurse to (i+1, true)
          rw [if_pos h98eq]
          have hbnd : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits :=
            small_lt_two_pow_numBits j (by omega)
          have h98val : byteAt s j = 98 := by
            show s.val[j]!.val = 98
            rw [h98eq]; rfl
          rw [incr_branch i true hbnd]
          rw [Std.pure_bind]
          dsimp only []
          -- now goal: check_string_loop s addr true = ok (decide ¬Bad s j sb)
          set addr : Std.Usize := ⟨(i : ℕ) + 1, hbnd⟩ with haddr
          have haddr_nat : (addr : ℕ) = (i : ℕ) + 1 := rfl
          have hn' : s.val.length - ((i : ℕ) + 1) ≤ n := by
            have : s.val.length - (i : ℕ) ≤ n + 1 := hn
            omega
          rw [ih addr true (by rw [haddr_nat]; exact hn')]
          congr 1
          -- decide ¬Bad s j sb = decide ¬Bad s (addr) true
          have hiff : Bad s j sb ↔ Bad s (addr : ℕ) true := by
            rw [haddr_nat]
            exact bad_step_98 s (i : ℕ) sb h98 h98val
          simp only [decide_eq_decide, hiff]
        · by_cases h97eq : s.val[j]! = (97#u8 : Std.U8)
          · -- byte = 97
            rw [if_neg h98eq, if_pos h97eq]
            have h97val : byteAt s j = 97 := by
              show s.val[j]!.val = 97
              rw [h97eq]; rfl
            by_cases hsb : sb = true
            · -- sb = true: body terminates with done false
              subst hsb
              rw [if_pos rfl]
              rw [Std.pure_bind]
              -- goal: ok false = ok (decide ¬Bad s j true)
              have hbad : Bad s j true := bad_97_true_holds s j h98 h97val
              have : decide (¬ Bad s j true) = false := by simp [hbad]
              rw [this]
            · -- sb = false: recurse to (i+1, false)
              have hbne : sb = false := by
                cases sb <;> simp_all
              subst hbne
              have hbnd : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits :=
                small_lt_two_pow_numBits j (by omega)
              rw [if_neg (by decide : ¬ (false = true))]
              rw [incr_branch i false hbnd]
              rw [Std.pure_bind]
              dsimp only []
              set addr : Std.Usize := ⟨(i : ℕ) + 1, hbnd⟩ with haddr
              have haddr_nat : (addr : ℕ) = (i : ℕ) + 1 := rfl
              have hn' : s.val.length - ((i : ℕ) + 1) ≤ n := by
                have : s.val.length - (i : ℕ) ≤ n + 1 := hn
                omega
              rw [ih addr false (by rw [haddr_nat]; exact hn')]
              congr 1
              have hiff : Bad s j false ↔ Bad s (addr : ℕ) false := by
                rw [haddr_nat]
                exact bad_step_97_false s (i : ℕ) h98 h97val
              simp only [decide_eq_decide, hiff]
          · -- byte neither 97 nor 98
            rw [if_neg h98eq, if_neg h97eq]
            have hne97 : byteAt s j ≠ 97 := by
              show s.val[j]!.val ≠ 97
              intro hc
              exact h97eq (UScalar.val_eq_imp_iff.mpr hc)
            have hne98 : byteAt s j ≠ 98 := by
              show s.val[j]!.val ≠ 98
              intro hc
              exact h98eq (UScalar.val_eq_imp_iff.mpr hc)
            have hbnd : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits :=
              small_lt_two_pow_numBits j (by omega)
            rw [incr_branch i sb hbnd]
            rw [Std.pure_bind]
            dsimp only []
            set addr : Std.Usize := ⟨(i : ℕ) + 1, hbnd⟩ with haddr
            have haddr_nat : (addr : ℕ) = (i : ℕ) + 1 := rfl
            have hn' : s.val.length - ((i : ℕ) + 1) ≤ n := by
              have : s.val.length - (i : ℕ) ≤ n + 1 := hn
              omega
            rw [ih addr sb (by rw [haddr_nat]; exact hn')]
            congr 1
            have hiff : Bad s j sb ↔ Bad s (addr : ℕ) sb := by
              rw [haddr_nat]
              exact bad_step_neither s (i : ℕ) sb h98 hne97 hne98
            simp only [decide_eq_decide, hiff]
      · -- out of bounds: same as base case
        have hge : s.val.length ≤ (i : ℕ) := by
          rw [← Nat.not_lt]; exact hlt
        rw [check_string_loop_step]
        conv_lhs => unfold Aegis.CheckString.check_string_loop.body
        dsimp only []
        have hlt' : ¬ (i < Slice.len s) := hlt
        rw [if_neg hlt']
        have hbad : ¬ Bad s (i : ℕ) sb := by
          rintro ⟨a, ha1, ha2, -, -⟩
          omega
        rw [Std.pure_bind]
        simp only [decide_eq_true_eq]
        exact congrArg Result.ok (by simpa using hbad)
  exact key (s.val.length) i sb (Nat.sub_le _ _)

/-- The "no bad pair" condition `¬ Bad s 0 false` is equivalent to the threshold
    characterization: there is a split point `k ≤ len` so that everything before
    `k` is `'a'` (97) and everything from `k` on is `'b'` (98). -/
theorem not_bad_iff_threshold (s : Slice Std.U8)
    (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
    ¬ Bad s 0 false ↔ ∃ (k : ℕ), k ≤ s.val.length ∧
      (∀ (i : ℕ) (hi : i < k) (hlen : i < s.val.length), s.val[i].val = 97) ∧
      (∀ (i : ℕ) (h1 : k ≤ i) (h2 : i < s.val.length), s.val[i].val = 98) := by
  constructor
  · -- forward
    intro hbad
    classical
    -- ¬Bad s 0 false unfolds to: no a with s[a]=97 and an earlier b with s[b]=98
    have hno : ∀ (a : ℕ), a < s.val.length → s.val[a]!.val = 97 →
        ¬ ∃ (b : ℕ), b < a ∧ s.val[b]!.val = 98 := by
      rintro a ha h97 ⟨b, hba, hb98⟩
      exact hbad ⟨a, ha, Nat.zero_le _, h97, Or.inr ⟨b, hba, Nat.zero_le _, hb98⟩⟩
    -- from a 'b' onward everything is 'b'
    have hfromb : ∀ (i : ℕ), i < s.val.length → s.val[i]!.val = 98 →
        ∀ (a : ℕ), i < a → a < s.val.length → s.val[a]!.val = 98 := by
      intro i hi h98 a hia ha
      have habr := hab a ha
      rcases habr with h | h
      · -- s[a]=97 contradicts: b = i < a, s[i]=98
        rw [← getElem!_pos] at h
        exact absurd (⟨i, hia, h98⟩) (hno a ha h)
      · rw [← getElem!_pos] at h; exact h
    -- define k = least index with s[k]=98, or len if none
    by_cases hex : ∃ i, i < s.val.length ∧ s.val[i]!.val = 98
    · let k := Nat.find hex
      have hk_spec : k < s.val.length ∧ s.val[k]!.val = 98 := Nat.find_spec hex
      refine ⟨k, le_of_lt hk_spec.1, ?_, ?_⟩
      · -- before k: all 'a'
        intro i hi hlen
        rcases hab i hlen with h | h
        · exact h
        · -- s[i]=98 with i<k contradicts minimality
          rw [← getElem!_pos] at h
          have hnot := Nat.find_min hex (m := i) hi
          exact absurd ⟨hlen, h⟩ hnot
      · -- from k on: all 'b'
        intro i hk_le h2
        rcases eq_or_lt_of_le hk_le with heq | hlt
        · rw [heq] at hk_spec
          have hv := hk_spec.2
          rw [getElem!_pos] at hv; exact hv
        · have hv := hfromb k hk_spec.1 hk_spec.2 i hlt h2
          rw [getElem!_pos] at hv; exact hv
    · -- no 'b' at all: k = len, everything is 'a'
      push_neg at hex
      refine ⟨s.val.length, le_refl _, ?_, ?_⟩
      · intro i hi hlen
        rcases hab i hlen with h | h
        · exact h
        · rw [← getElem!_pos] at h
          exact absurd h (hex i hlen)
      · intro i h1 h2
        omega
  · -- backward
    rintro ⟨k, hk, hbefore, after⟩
    intro hbad
    obtain ⟨a, ha1, _, h97, hdisj⟩ := hbad
    rcases hdisj with hb | ⟨b, hba, _, hb98⟩
    · -- sb = false branch impossible
      exact absurd hb (by decide)
    · -- b < a, s[b]=98, s[a]=97
      -- since s[b] = 98, b ≥ k (before k are all 'a')
      have hbk : k ≤ b := by
        by_contra hbk'
        have hv := hbefore b (by omega) (by omega)
        rw [← getElem!_pos] at hv
        rw [hb98] at hv; exact absurd hv (by decide)
      -- since s[a] = 97, a < k (from k on are all 'b')
      have hak : a < k := by
        by_contra hak'
        have hv := after a (by omega) ha1
        rw [← getElem!_pos] at hv
        rw [h97] at hv; exact absurd hv (by decide)
      omega

end Aegis.CheckString

end -- Aegis.CheckStringSemantics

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
    intro r hr
    -- The loop returns `ok (decide (¬ Bad s 0 false))`.
    have hloop : Aegis.CheckString.check_string_loop s (0#usize) false =
        Result.ok (decide (¬ Aegis.CheckString.Bad s (0#usize : Std.Usize).val false)) :=
      Aegis.CheckString.check_string_loop_eq s hlen2 (0#usize) false
    -- `check_string s` is definitionally the loop started at `0`, `false`.
    have hval : r = decide (¬ Aegis.CheckString.Bad s 0 false) := by
      -- `check_string s` reduces to the loop at `0`, which returns `ok (decide (¬ Bad))`.
      have heq : Result.ok (decide (¬ Aegis.CheckString.Bad s (0#usize : Std.Usize).val false)) =
          Result.ok r := by
        rw [← Aegis.CheckString.check_string_loop_eq s hlen2 (0#usize) false]; exact hr
      -- Injectivity of the (coinductive) `Result.ok` constructor.
      unfold Result at heq
      have h2 := Data.Coinductive.CoInd.mk.inj heq
      have h3 := congrFun h2 1
      dsimp only at h3
      cases h3 <;> rfl
    rw [hval]
    rw [decide_eq_true_eq]
    exact Aegis.CheckString.not_bad_iff_threshold s hab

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
