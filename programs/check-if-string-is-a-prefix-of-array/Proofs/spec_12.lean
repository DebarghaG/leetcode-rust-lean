import Aegis.IsPrefixString.Code.Funs
import Aeneas

/-
Proof of `spec_12` (check-if-string-is-a-prefix-of-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.PrefixString

/-!
Semantic characterization of `is_prefix_string` loops.
-/

set_option linter.all false
set_option maxRecDepth 8000

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.IsPrefixString



namespace Dev.IsPrefixString

/-- The length Usize of a vector has the expected Nat value. -/
theorem vec_len_eq (w : alloc.vec.Vec Std.U8) :
    ((alloc.vec.Vec.len w : Nat)) = w.val.length := rfl

/-- Single unfolding step of the inner loop. -/
theorem inner_step (s : Slice Std.U8) (n : Std.Usize) (pos : Std.Usize)
    (w : alloc.vec.Vec Std.U8) (wlen : Std.Usize) (j : Std.Usize)
    (mismatch : Bool) :
    is_prefix_string_loop0_loop0 s n pos w wlen j mismatch
    = (do
        let r ← is_prefix_string_loop0_loop0.body s n w wlen pos j mismatch
        match r with
          | cont (pos1, j1, mismatch1) =>
              is_prefix_string_loop0_loop0 s n pos1 w wlen j1 mismatch1
          | done x => ok x :
        Result (Std.Usize × Bool)) := by
  conv_lhs => rw [is_prefix_string_loop0_loop0, Aeneas.Std.loop.eq_def]
  dsimp only
  congr 1
  funext r
  cases r <;> rfl

/-- Recursive characterization of the inner loop result, over lists,
    with fuel = wlen - j. -/
def innerRes (s w : List Std.U8) : Nat → Nat → Nat → Bool → Nat × Bool
  | 0, pos, _, _ => (pos, false)
  | fuel+1, pos, j, mismatch =>
      if mismatch then (pos, true)
      else if j ≥ w.length then (pos, false)
      else if pos ≥ s.length then (pos, true)
      else if s.getD pos ⟨0⟩ ≠ w.getD j ⟨0⟩ then (pos, true)
      else innerRes s w fuel (pos+1) (j+1) mismatch

/-- Value of a slice `GetElem?` with a Usize index that is in bounds. -/
theorem slice_getElem?_pos {α : Type} (v : Slice α) (j : Std.Usize)
    (hj : (j : Nat) < v.length) :
    v[j]? = some (v.val[(j : Nat)]) := by
  have h : v[j]? = (v.val)[(j : Nat)]? := rfl
  rw [h]
  exact (List.getElem?_eq_getElem hj)

/-- `index_usize` of a slice in bounds equals `ok` of the element. -/
theorem index_usize_eq {α : Type} (v : Slice α)
    (i : Std.Usize) (hi : (i : Nat) < v.length) :
    Slice.index_usize v i = ok (v.val[(i : Nat)]) := by
  unfold Slice.index_usize
  rw [slice_getElem?_pos v i hi]

/-- `Vec.index` with a Usize index that is in bounds equals `ok` of the element. -/
theorem vec_index_eq (w : alloc.vec.Vec Std.U8) (j : Std.Usize)
    (hj : (j : Nat) < w.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w j
      = ok (w.val[(j : Nat)]) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
    core.slice.index.Usize.index
  show w.slice.index_usize j = ok (w.val[(j : Nat)])
  unfold Slice.index_usize
  have hlen : (j : Nat) < w.slice.length := by
    show (j : Nat) < w.val.length; exact hj
  have h : w.slice[j]? = (w.slice.val)[(j : Nat)]? := rfl
  rw [h, List.getElem?_eq_getElem hlen]
  rfl

/-- When `mismatch = true` the inner loop returns `(pos, true)` immediately. -/
theorem inner_mismatch (s : Slice Std.U8) (n : Std.Usize)
    (pos : Std.Usize) (w : alloc.vec.Vec Std.U8) (wlen j : Std.Usize) :
    is_prefix_string_loop0_loop0 s n pos w wlen j true = ok (pos, true) := by
  rw [inner_step]
  simp only [is_prefix_string_loop0_loop0.body, if_pos (show true = true from rfl)]
  simp

/-- `tryMk` of a `Usize` value that is in bounds equals `ok`. -/
theorem tryMk_usize_eq_ok (x : Nat) (h : x < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.tryMk UScalarTy.Usize x = ok (⟨x, h⟩ : Std.Usize) := by
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  rw [dif_pos (by unfold Aeneas.Std.UScalar.check_bounds; exact decide_eq_true_iff.mpr h)]
  rfl

/-- The Usize successor `pos + 1#usize`, when in bounds, resolves to `ok` of the
    successor value `(pos : Nat) + 1`. -/
theorem usize_succ_eq_ok (pos : Std.Usize)
    (h : (pos : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (pos + 1#usize : Result Std.Usize) = ok ⟨(pos : Nat) + 1, h⟩ := by
  show UScalar.tryMk UScalarTy.Usize ((pos : Nat) + 1) = ok ⟨(pos : Nat) + 1, h⟩
  exact tryMk_usize_eq_ok _ h

/-- Characterization of the inner loop by `innerRes`. -/
theorem inner_sem (s : Slice Std.U8) (n : Std.Usize) (w : alloc.vec.Vec Std.U8)
    (wlen : Std.Usize) (hwlen : (wlen : Nat) = w.val.length)
    (hn : (n : Nat) = s.val.length)
    (hlen : s.val.length ≤ 1000)
    (hwlen20 : w.val.length ≤ 20) :
    ∀ (fuel : Nat) (pos j : Std.Usize) (mismatch : Bool),
      (j : Nat) + fuel = (wlen : Nat) → mismatch = false →
      ∃ (a : Std.Usize) (b : Bool),
        is_prefix_string_loop0_loop0 s n pos w wlen j mismatch = ok (a, b) ∧
        (a : Nat) = (innerRes s.val w.val fuel (pos : Nat) (j : Nat) mismatch).1 ∧
        b = (innerRes s.val w.val fuel (pos : Nat) (j : Nat) mismatch).2 := by
  intro fuel
  induction fuel with
  | zero =>
      intro pos j mismatch hfuel hm
      -- j = wlen, so loop body returns done (pos, mismatch)
      refine ⟨pos, false, ?_, rfl, rfl⟩
      rw [inner_step]
      simp only [is_prefix_string_loop0_loop0.body]
      have hjw' : ¬ ((j : Nat) < (wlen : Nat)) := by omega
      have hjw : ¬ (j < wlen) := by
        intro h; exact hjw' h
      rw [if_neg hjw, hm]
      simp
  | succ fuel ih =>
      intro pos j mismatch hfuel hm
      subst hm
      -- j < wlen since j + (fuel+1) = wlen
      have hjlt : ((j : Nat) < (wlen : Nat)) := by omega
      have hjw : (j < wlen) := hjlt
      have hjlen : ¬ ((j : Nat) ≥ w.val.length) := by
        rw [← hwlen]; omega
      rw [inner_step]
      simp only [is_prefix_string_loop0_loop0.body, if_pos hjw,
        Bool.false_eq_true, if_false]
      by_cases hposnU : (pos : Std.Usize) ≥ n
      · -- out of bounds: body gives cont (pos, j, true), loop returns done (pos, true)
        have hposn : (pos : Nat) ≥ (n : Nat) := hposnU
        have hposn' : (pos : Nat) ≥ s.val.length := by rw [← hn]; exact hposn
        refine ⟨pos, true, ?_, ?_, ?_⟩
        · rw [if_pos hposnU]
          simp only [bind_ok]
          exact inner_mismatch s n pos w wlen j
        · simp only [innerRes, hjlen, if_pos hposn', Bool.false_eq_true, if_false]
        · simp only [innerRes, hjlen, if_pos hposn', Bool.false_eq_true, if_false]
      · have hposn : ¬ ((pos : Nat) ≥ (n : Nat)) := fun h => hposnU h
        by_cases hcmp : s.val.getD (pos : Nat) ⟨0⟩ ≠ w.val.getD (j : Nat) ⟨0⟩
        · -- mismatch on character
          refine ⟨pos, true, ?_, ?_, ?_⟩
          · have hsbound : (pos : Nat) < s.val.length := by
              have : (pos : Nat) < (n : Nat) := lt_of_not_ge hposn
              rwa [hn] at this
            have hjbound : (j : Nat) < w.val.length := by rw [← hwlen]; omega
            have hi : Slice.index_usize s pos = ok (s.val[(pos : Nat)]) :=
              index_usize_eq s pos hsbound
            have hj : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w j
                = ok (w.val[(j : Nat)]) := vec_index_eq w j hjbound
            rw [if_neg hposnU, hi, hj]
            -- characters differ: the inner test `i != i1` is true
            have hne : ((s.val[(pos : Nat)] != w.val[(j : Nat)]) = true) := by
              have : s.val[(pos : Nat)] ≠ w.val[(j : Nat)] := by
                intro he
                exact hcmp (by rw [List.getD_eq_getElem _ _ hsbound,
                  List.getD_eq_getElem _ _ hjbound]; exact he)
              simpa using this
            simp only [bind_ok, if_pos hne]
            exact inner_mismatch s n pos w wlen j
          · simp only [innerRes, hjlen, if_neg hposn, if_pos hcmp,
              Bool.false_eq_true, if_false, ite_self]
          · simp only [innerRes, hjlen, if_neg hposn, if_pos hcmp,
              Bool.false_eq_true, if_false, ite_self]
        · -- characters match: recurse
          have hsbound : (pos : Nat) < s.val.length := by
            have : (pos : Nat) < (n : Nat) := lt_of_not_ge hposn
            rwa [hn] at this
          have hjbound : (j : Nat) < w.val.length := by rw [← hwlen]; omega
          have hi : Slice.index_usize s pos = ok (s.val[(pos : Nat)]) :=
            index_usize_eq s pos hsbound
          have hj : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w j
              = ok (w.val[(j : Nat)]) := vec_index_eq w j hjbound
          -- bound on the successor values (platform word size ≥ 32)
          have hbits : (1024 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
            have h : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
            rw [h]
            rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
          have hposbound : (pos : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
            have h1 : (pos : Nat) + 1 < 1024 := by omega
            exact lt_trans h1 hbits
          have hjbound' : (j : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
            have h1 : (j : Nat) + 1 < 1024 := by omega
            exact lt_trans h1 hbits
          -- the resolved successor values
          set psucc : Std.Usize := ⟨(pos : Nat) + 1, hposbound⟩ with hpsucc
          set jsucc : Std.Usize := ⟨(j : Nat) + 1, hjbound'⟩ with hjsucc
          have hsucc : (pos + 1#usize : Result Std.Usize) = ok psucc :=
            usize_succ_eq_ok pos hposbound
          have jsucc_eq : (j + 1#usize : Result Std.Usize) = ok jsucc :=
            usize_succ_eq_ok j hjbound'
          -- the inner recursion hypothesis applied at the successor indices
          obtain ⟨a, b, heq, ha, hb⟩ := ih psucc jsucc false
            (by show (j : Nat) + 1 + fuel = (wlen : Nat); omega) rfl
          have hposns : ¬ ((pos : Nat) ≥ s.val.length) := by
            rw [← hn]; exact hposn
          refine ⟨a, b, ?_, ?_, ?_⟩
          · rw [if_neg hposnU, hi, hj]
            -- reduce the `i != i1` test (characters match) and the successor binds
            have hmatch : s.val[(pos : Nat)] = w.val[(j : Nat)] := by
              have h0 : s.val.getD (pos : Nat) ⟨0⟩ = w.val.getD (j : Nat) ⟨0⟩ := by
                by_contra hc
                exact hcmp hc
              rw [List.getD_eq_getElem _ _ hsbound, List.getD_eq_getElem _ _ hjbound] at h0
              exact h0
            have hne : ¬ ((s.val[(pos : Nat)] != w.val[(j : Nat)]) = true) := by
              simp [hmatch]
            -- reduce bind/match/ifs
            simp only [bind_ok, if_neg hne]
            rw [hsucc, jsucc_eq]
            simp only [bind_ok]
            exact heq
          · have hres1 : innerRes s.val w.val (fuel + 1) (pos : Nat) (j : Nat) false
                = innerRes s.val w.val fuel ((pos : Nat) + 1) ((j : Nat) + 1) false := by
              simp only [innerRes, hjlen, if_neg hposns, if_neg hcmp,
                Bool.false_eq_true, if_false, ite_self]
            rw [hres1]; exact ha
          · have hres2 : innerRes s.val w.val (fuel + 1) (pos : Nat) (j : Nat) false
                = innerRes s.val w.val fuel ((pos : Nat) + 1) ((j : Nat) + 1) false := by
              simp only [innerRes, hjlen, if_neg hposns, if_neg hcmp,
                Bool.false_eq_true, if_false, ite_self]
            rw [hres2]; exact hb

/-- Word `w` matches `s` starting at position `pos`: every character agrees and
    the whole word fits within `s`. -/
def WordMatch (s w : List Std.U8) (pos : Nat) : Prop :=
  pos + w.length ≤ s.length ∧ ∀ i, i < w.length → s.getD (pos + i) ⟨0⟩ = w.getD i ⟨0⟩

/-- Boolean component of `innerRes`, assuming all characters stay within
    bounds: it is `false` exactly when all `fuel` characters of `w` (starting
    at `j`) agree with `s` at `pos`. -/
theorem innerRes_bool (s w : List Std.U8) :
    ∀ (fuel : Nat) (pos j : Nat),
      (∀ t, t < fuel → j + t < w.length ∧ pos + t < s.length) →
      (innerRes s w fuel pos j false).2
        = (if (∀ t, t < fuel → s.getD (pos + t) ⟨0⟩ = w.getD (j + t) ⟨0⟩) then false else true) := by
  intro fuel
  induction fuel with
  | zero =>
      intro pos j _
      simp only [innerRes, Nat.lt_irrefl, forall_false, if_true, not_false_iff]
      rw [if_pos (by intro t ht; omega)]
  | succ fuel ih =>
      intro pos j hb
      have hb0 := hb 0 (by omega)
      have hb1 : ∀ t, t < fuel → j + 1 + t < w.length ∧ pos + 1 + t < s.length :=
        fun t ht => ⟨by have := hb (t + 1) (by omega); omega,
          by have := hb (t + 1) (by omega); omega⟩
      simp only [innerRes]
      rw [if_neg (show ¬ (false = true) by decide),
          if_neg (show ¬ (j ≥ w.length) by omega),
          if_neg (show ¬ (pos ≥ s.length) by omega)]
      by_cases h0 : s.getD pos ⟨0⟩ ≠ w.getD j ⟨0⟩
      · -- mismatch at offset 0
        rw [if_pos h0]
        rw [if_neg (by intro h; exact h0 (h 0 (by omega)))]
      · -- offset 0 agrees
        push_neg at h0
        rw [if_neg (fun h => h h0)]
        rw [ih (pos + 1) (j + 1) hb1]
        by_cases hall : (∀ t, t < fuel → s.getD (pos + 1 + t) ⟨0⟩ = w.getD (j + 1 + t) ⟨0⟩)
        · rw [if_pos hall, if_pos (by
            intro t ht
            rcases Nat.eq_zero_or_pos t with ht0 | htpos
            · subst ht0; simpa using h0
            · obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero htpos.ne'
              have hh := hall t' (by omega)
              have he : pos + (t' + 1) = pos + 1 + t' := by omega
              have he2 : j + (t' + 1) = j + 1 + t' := by omega
              rw [he, he2]; exact hh)]
        · rw [if_neg hall, if_neg (by
            intro h
            push_neg at hall
            obtain ⟨t0, ht0fuel, ht0diff⟩ := hall
            have hh := h (t0 + 1) (by omega)
            have he : pos + (t0 + 1) = pos + 1 + t0 := by omega
            have he2 : j + (t0 + 1) = j + 1 + t0 := by omega
            rw [he, he2] at hh
            exact ht0diff hh)]

/-- When all `fuel` characters agree and stay in bounds, `innerRes` returns
    `(pos + fuel, false)`. -/
theorem innerRes_eq_of_match (s w : List Std.U8) :
    ∀ (fuel : Nat) (pos j : Nat),
      (∀ t, t < fuel → j + t < w.length ∧ pos + t < s.length) →
      (∀ t, t < fuel → s.getD (pos + t) ⟨0⟩ = w.getD (j + t) ⟨0⟩) →
      innerRes s w fuel pos j false = (pos + fuel, false) := by
  intro fuel
  induction fuel with
  | zero =>
      intro pos j _ _
      simp [innerRes]
  | succ fuel ih =>
      intro pos j hb ha
      have hb0 := hb 0 (by omega)
      have hb1 : ∀ t, t < fuel → j + 1 + t < w.length ∧ pos + 1 + t < s.length :=
        fun t ht => ⟨by have := hb (t + 1) (by omega); omega,
          by have := hb (t + 1) (by omega); omega⟩
      have ha1 : ∀ t, t < fuel →
          s.getD (pos + 1 + t) ⟨0⟩ = w.getD (j + 1 + t) ⟨0⟩ := by
        intro t ht
        have hh := ha (t + 1) (by omega)
        have he : pos + (t + 1) = pos + 1 + t := by omega
        have he2 : j + (t + 1) = j + 1 + t := by omega
        rw [he, he2] at hh
        exact hh
      simp only [innerRes]
      rw [if_neg (show ¬ (false = true) by decide),
          if_neg (show ¬ (j ≥ w.length) by omega),
          if_neg (show ¬ (pos ≥ s.length) by omega),
          if_neg (by
            intro h
            exact h (ha 0 (by omega)))]
      rw [ih (pos + 1) (j + 1) hb1 ha1]
      congr 1
      omega

/-- The boolean component is `true` exactly when some in-range character is
    bad (out of bounds or a mismatch). -/
theorem innerRes_iff_true (s w : List Std.U8) :
    ∀ (fuel : Nat) (pos j : Nat),
      ((innerRes s w fuel pos j false).2 = true) ↔
        (∃ t, t < fuel ∧ j + t < w.length ∧
          (pos + t ≥ s.length ∨ s.getD (pos + t) ⟨0⟩ ≠ w.getD (j + t) ⟨0⟩)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro pos j
      constructor
      · intro h; exact absurd h (by simp [innerRes])
      · rintro ⟨t, ht, -, -⟩; omega
  | succ fuel ih =>
      intro pos j
      by_cases hjw : j ≥ w.length
      · -- word exhausted: returns false; no bad t since every t has j+t ≥ w.length
        have hval : innerRes s w (fuel + 1) pos j false = (pos, false) := by
          simp only [innerRes, if_neg (show ¬ (false = true) by decide), if_pos hjw]
        rw [hval]
        constructor
        · intro h; exact absurd h (by simp)
        · rintro ⟨t, ht, hjt, -⟩; omega
      · by_cases hposn : pos ≥ s.length
        · -- overflow at offset 0: bad t = 0
          have hval : innerRes s w (fuel + 1) pos j false = (pos, true) := by
            simp only [innerRes, if_neg (show ¬ (false = true) by decide),
              if_neg hjw, if_pos hposn]
          rw [hval, eq_self_iff_true, true_iff]
          exact ⟨0, by omega, by omega, Or.inl (by omega)⟩
        · by_cases h0 : s.getD pos ⟨0⟩ ≠ w.getD j ⟨0⟩
          · -- mismatch at offset 0: bad t = 0
            have hval : innerRes s w (fuel + 1) pos j false = (pos, true) := by
              simp only [innerRes, if_neg (show ¬ (false = true) by decide),
                if_neg hjw, if_neg hposn, if_pos h0]
            rw [hval, eq_self_iff_true, true_iff]
            exact ⟨0, by omega, by omega, Or.inr (by simpa using h0)⟩
          · -- offset 0 agrees; recurse to (pos+1, j+1)
            have h0' : ¬ (s.getD pos ⟨0⟩ ≠ w.getD j ⟨0⟩) := h0
            simp only [innerRes, if_neg (show ¬ (false = true) by decide),
              if_neg hjw, if_neg hposn, if_neg h0', Bool.false_eq_true, if_false]
            rw [ih (pos + 1) (j + 1)]
            constructor
            · rintro ⟨t, ht, hjt, hbad⟩
              exact ⟨t + 1, by omega, by omega, by
                rcases hbad with hb | hc
                · exact Or.inl (by omega)
                · exact Or.inr (by
                    have he : pos + (t + 1) = pos + 1 + t := by omega
                    have he2 : j + (t + 1) = j + 1 + t := by omega
                    rw [he, he2]; exact hc)⟩
            · rintro ⟨t, ht, hjt, hbad⟩
              rcases Nat.eq_zero_or_pos t with ht0 | htpos
              · subst ht0
                -- t = 0 would be the offset-0 char, but it agrees
                rcases hbad with hb | hc
                · exact absurd hb hposn
                · exact absurd (by simpa using hc) h0'
              · obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero htpos.ne'
                refine ⟨t', by omega, by omega, ?_⟩
                rcases hbad with hb | hc
                · exact Or.inl (by omega)
                · refine Or.inr ?_
                  have he : pos + (t' + 1) = pos + 1 + t' := by omega
                  have he2 : j + (t' + 1) = j + 1 + t' := by omega
                  rw [he, he2] at hc; exact hc

/-- Inner loop on a single word, called at its start (`j = 0`, fuel = length). -/
theorem inner_single (s : Slice Std.U8) (n : Std.Usize) (w : alloc.vec.Vec Std.U8)
    (hn : (n : Nat) = s.val.length) (hwlen20 : w.val.length ≤ 20)
    (hlen : s.val.length ≤ 1000) (pos : Std.Usize) :
    ∃ (a : Std.Usize) (b : Bool),
      is_prefix_string_loop0_loop0 s n pos w (alloc.vec.Vec.len w) 0#usize false
        = ok (a, b) ∧
      (a : Nat) = (innerRes s.val w.val w.val.length (pos : Nat) 0 false).1 ∧
      b = (innerRes s.val w.val w.val.length (pos : Nat) 0 false).2 := by
  have hfuel : (0#usize : Std.Usize).val + w.val.length = (alloc.vec.Vec.len w : Nat) := by
    rw [vec_len_eq]; simp
  obtain ⟨a, b, heq, ha, hb⟩ :=
    inner_sem s n w (alloc.vec.Vec.len w) (vec_len_eq w) hn hlen hwlen20
      w.val.length (pos : Std.Usize) 0#usize false hfuel rfl
  exact ⟨a, b, heq, ha, hb⟩

/-- When the whole word matches, the inner loop finishes at `pos + length` with
    no mismatch. -/
theorem inner_single_match (s : Slice Std.U8) (n : Std.Usize) (w : alloc.vec.Vec Std.U8)
    (hn : (n : Nat) = s.val.length) (hwlen20 : w.val.length ≤ 20)
    (hlen : s.val.length ≤ 1000) (pos : Std.Usize)
    (hm : WordMatch s.val w.val (pos : Nat)) :
    ∃ (a : Std.Usize) (b : Bool),
      is_prefix_string_loop0_loop0 s n pos w (alloc.vec.Vec.len w) 0#usize false
        = ok (a, b) ∧ b = false ∧ (a : Nat) = (pos : Nat) + w.val.length := by
  obtain ⟨a, b, heq, ha, hb⟩ := inner_single s n w hn hwlen20 hlen pos
  have hbnd : ∀ t, t < w.val.length →
      (0 : Nat) + t < w.val.length ∧ (pos : Nat) + t < s.val.length :=
    fun t ht => ⟨by omega, by have := hm.1; omega⟩
  have hagr : (∀ t, t < w.val.length →
      s.val.getD ((pos : Nat) + t) ⟨0⟩ = w.val.getD (0 + t) ⟨0⟩) := by
    intro t ht
    have := hm.2 t ht
    simpa using this
  have hres := innerRes_eq_of_match s.val w.val w.val.length (pos : Nat) 0 hbnd hagr
  refine ⟨a, b, heq, ?_, ?_⟩
  · rw [hb, hres]
  · rw [ha, hres]

/-- When the word does not match, the inner loop reports a mismatch. -/
theorem inner_single_mismatch (s : Slice Std.U8) (n : Std.Usize) (w : alloc.vec.Vec Std.U8)
    (hn : (n : Nat) = s.val.length) (hwlen1 : 1 ≤ w.val.length) (hwlen20 : w.val.length ≤ 20)
    (hlen : s.val.length ≤ 1000) (pos : Std.Usize)
    (hm : ¬ WordMatch s.val w.val (pos : Nat)) :
    ∃ (a : Std.Usize) (b : Bool),
      is_prefix_string_loop0_loop0 s n pos w (alloc.vec.Vec.len w) 0#usize false
        = ok (a, b) ∧ b = true := by
  obtain ⟨a, b, heq, ha, hb⟩ := inner_single s n w hn hwlen20 hlen pos
  refine ⟨a, b, heq, ?_⟩
  rw [hb]
  rw [innerRes_iff_true s.val w.val w.val.length (pos : Nat) 0]
  -- ¬ WordMatch means either the bound or the agreement fails; produce a bad t
  rw [WordMatch] at hm
  push_neg at hm
  by_cases hbound : (pos : Nat) + w.val.length ≤ s.val.length
  · -- bound holds, so agreement must fail
    have hbad := hm hbound
    obtain ⟨t, ht, hdiff⟩ := hbad
    refine ⟨t, ht, by omega, Or.inr ?_⟩
    simpa using hdiff
  · -- bound fails: there is an in-range overflow position
    push_neg at hbound
    -- some t < w.length with pos + t ≥ s.length
    by_cases hpos : (pos : Nat) ≥ s.val.length
    · refine ⟨0, by omega, by omega, Or.inl hpos⟩
    · refine ⟨s.val.length - (pos : Nat), by omega, by omega, Or.inl (by omega)⟩

/-- If the inner loop returns `false` (no mismatch), then the whole word matches
    `s` at `pos`. -/
theorem inner_single_false_wordMatch (s w : List Std.U8) (pos : Nat)
    (hwlen1 : 1 ≤ w.length)
    (h : (innerRes s w w.length pos 0 false).2 = false) :
    WordMatch s w pos := by
  have hnot : ¬ ((innerRes s w w.length pos 0 false).2 = true) := by
    rw [h]; decide
  rw [innerRes_iff_true] at hnot
  push_neg at hnot
  -- hnot : ∀ t, t < w.length → 0 + t < w.length →
  --        ¬ (pos + t ≥ s.length) ∧ ¬ (s.getD (pos+t) ⟨0⟩ ≠ w.getD (0+t) ⟨0⟩)
  constructor
  · -- bound
    by_contra hcon
    push_neg at hcon
    -- hcon : s.length < pos + w.length
    rcases Nat.lt_or_ge s.length pos with hlt | hge
    · -- pos > s.length: apply at t = 0, contradiction with bound
      have := (hnot 0 (by omega) (by omega)).1
      omega
    · -- pos ≤ s.length: use t = s.length - pos
      have htlt : (0 : Nat) + (s.length - pos) < w.length := by omega
      have := (hnot (s.length - pos) (by omega) htlt).1
      omega
  · intro i hi
    have h := (hnot i hi (by omega)).2
    simpa using h

/-- Abstract computation of the outer loop on a suffix of words starting at
    position `pos`: `true` iff some prefix of the suffix, concatenated, covers
    `s` exactly from `pos`. -/
def OuterOK (s : List Std.U8) : Nat → List (alloc.vec.Vec Std.U8) → Prop
  | _, [] => False
  | pos, w :: ws =>
      WordMatch s w.val pos ∧
        (pos + w.val.length = s.length ∨ OuterOK s (pos + w.val.length) ws)

open Classical in
/-- Abstract computation mirroring the outer loop on a suffix of words. -/
noncomputable def outerComp (s : List Std.U8) (pos : Nat) (ws : List (alloc.vec.Vec Std.U8))
    (r finished : Bool) : Bool :=
  match ws with
  | [] => r
  | w :: ws =>
      if finished then r
      else if WordMatch s w.val pos then
          if pos + w.val.length = s.length then true
          else outerComp s (pos + w.val.length) ws r false
      else outerComp s pos ws r true

/-- `outerComp` on any list with `finished = true` returns `r`. -/
theorem outerComp_finished (s : List Std.U8) (pos : Nat)
    (ws : List (alloc.vec.Vec Std.U8)) (r : Bool) :
    outerComp s pos ws r true = r := by
  cases ws with
  | nil => rfl
  | cons w ws => rfl

/-- `outerComp` on a nonempty list with `finished = true`. -/
theorem outerComp_cons_finished (s : List Std.U8) (pos : Nat)
    (w : alloc.vec.Vec Std.U8) (ws : List (alloc.vec.Vec Std.U8)) (r : Bool) :
    outerComp s pos (w :: ws) r true = r := rfl

/-- `outerComp` on a nonempty list with a non-matching first word. -/
theorem outerComp_cons_nomatch (s : List Std.U8) (pos : Nat)
    (w : alloc.vec.Vec Std.U8) (ws : List (alloc.vec.Vec Std.U8)) (r : Bool)
    (hm : ¬ WordMatch s w.val pos) :
    outerComp s pos (w :: ws) r false = outerComp s pos ws r true := by
  simp only [outerComp]
  rw [if_neg (show ¬ (false = true) by decide), if_neg hm]

/-- `outerComp` on a matching, covering word. -/
theorem outerComp_cons_match_cover (s : List Std.U8) (pos : Nat)
    (w : alloc.vec.Vec Std.U8) (ws : List (alloc.vec.Vec Std.U8)) (r : Bool)
    (hm : WordMatch s w.val pos) (hcov : pos + w.val.length = s.length) :
    outerComp s pos (w :: ws) r false = true := by
  simp only [outerComp]
  rw [if_neg (show ¬ (false = true) by decide), if_pos hm, if_pos hcov]

/-- `outerComp` on a matching, non-covering word. -/
theorem outerComp_cons_match_nocover (s : List Std.U8) (pos : Nat)
    (w : alloc.vec.Vec Std.U8) (ws : List (alloc.vec.Vec Std.U8)) (r : Bool)
    (hm : WordMatch s w.val pos) (hnocov : ¬ (pos + w.val.length = s.length)) :
    outerComp s pos (w :: ws) r false
      = outerComp s (pos + w.val.length) ws r false := by
  simp only [outerComp]
  rw [if_neg (show ¬ (false = true) by decide), if_pos hm, if_neg hnocov]

/-- Single unfolding step of the outer loop. -/
theorem outer_step (s : Slice Std.U8) (words : Slice (alloc.vec.Vec Std.U8))
    (n : Std.Usize) (pos : Std.Usize) (i : Std.Usize) (result : Bool)
    (finished : Bool) :
    is_prefix_string_loop0 s words n pos i result finished
    = (do
        let r ← is_prefix_string_loop0.body s words n pos i result finished
        match r with
          | cont (pos1, i1, result1, finished1) =>
              is_prefix_string_loop0 s words n pos1 i1 result1 finished1
          | done x => ok x :
        Result Bool) := by
  conv_lhs => rw [is_prefix_string_loop0, Aeneas.Std.loop.eq_def]
  dsimp only
  congr 1
  funext r
  cases r <;> rfl

/-- If `w` matches `s` at `pos`, then the first `pos + w.length` bytes of `s`
    are `s.take pos ++ w`. -/
theorem wordMatch_take (s w : List Std.U8) (pos : Nat) (hm : WordMatch s w pos) :
    s.take (pos + w.length) = s.take pos ++ w := by
  obtain ⟨hlen, hagr⟩ := hm
  apply List.ext_getElem
  · have hpos : pos ≤ s.length := by omega
    simp only [List.length_take, List.length_append, List.length_take]
    rw [min_eq_left (by omega), min_eq_left hpos]
  · intro i h1 h2
    simp only [List.length_take] at h1 h2
    have hpos : pos ≤ s.length := by omega
    by_cases hipos : i < pos
    · -- prefix part: both equal s[i]
      have hlt : i < (s.take pos).length := by simp [List.length_take]; omega
      rw [List.getElem_take, List.getElem_append_left hlt, List.getElem_take]
    · -- w part: index i - pos in w
      have hipos' : (s.take pos).length ≤ i := by simp [List.length_take]; omega
      have hiw : i - pos < w.length := by omega
      rw [List.getElem_take, List.getElem_append_right hipos']
      simp only [List.length_take, min_eq_left hpos]
      -- s[i] = s.getD pos (i-pos) = w.getD (i-pos) = w[i-pos]
      have hs_i : s[i] = s.getD (pos + (i - pos)) ⟨0⟩ := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        congr 1
        omega
      have hw_i : w[i - pos] = w.getD (i - pos) ⟨0⟩ := by
        rw [List.getD_eq_getElem _ _ (by omega)]
      rw [hs_i, hagr (i - pos) hiw, hw_i]

/-- `outerComp ... false false` is `true` exactly when `OuterOK` holds. -/
theorem outerComp_eq_true_iff (s : List Std.U8) (pos : Nat)
    (ws : List (alloc.vec.Vec Std.U8)) :
    outerComp s pos ws false false = true ↔ OuterOK s pos ws := by
  induction ws generalizing pos with
  | nil => simp only [outerComp, OuterOK, Bool.false_eq_true, iff_false]
  | cons w ws ih =>
      simp only [outerComp, OuterOK]
      by_cases hm : WordMatch s w.val pos
      · by_cases hcov : pos + w.val.length = s.length
        · rw [if_neg (show ¬ (false = true) by decide), if_pos hm, if_pos hcov]
          constructor
          · intro _; exact ⟨hm, Or.inl hcov⟩
          · intro _; rfl
        · rw [if_neg (show ¬ (false = true) by decide), if_pos hm, if_neg hcov]
          rw [ih]
          constructor
          · intro h; exact ⟨hm, Or.inr h⟩
          · intro h
            exact h.2.resolve_left hcov
      · rw [if_neg (show ¬ (false = true) by decide), if_neg hm]
        have hval : outerComp s pos ws false true = false := by
          rw [outerComp_finished]
        rw [hval]
        constructor
        · intro h; exact absurd h (by decide)
        · intro h
          exact absurd h.1 hm

/-- `OuterOK s pos ws` holds exactly when some prefix `ws.take k` (with
    `1 ≤ k ≤ ws.length`) concatenates with `s.take pos` to give `s`, i.e. the
    first `k` words of `ws` match `s` starting at `pos` and cover it exactly. -/
theorem outerOK_iff_prefix (s : List Std.U8) (pos : Nat)
    (ws : List (alloc.vec.Vec Std.U8)) (hpos : pos ≤ s.length) :
    OuterOK s pos ws ↔
      ∃ k, 1 ≤ k ∧ k ≤ ws.length ∧ s = s.take pos ++ ((ws.take k).map (fun w => w.val)).flatten := by
  induction ws generalizing s pos hpos with
  | nil =>
      simp only [OuterOK, List.length_nil, Nat.le_zero, not_false_iff, iff_false]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨k, hk1, hk2, -⟩; omega
  | cons w ws ih =>
      constructor
      · intro hOK
        obtain ⟨hwm, hcase⟩ := hOK
        obtain ⟨hlen, hagr⟩ := hwm
        rcases hcase with hcov | hrec
        · -- covering: k = 1, s = s.take pos ++ w.val
          have htake : s.take (pos + w.val.length) = s.take pos ++ w.val :=
            wordMatch_take s w.val pos ⟨hlen, hagr⟩
          have hflat : (((w :: ws).take 1).map (fun u => u.val)).flatten = w.val := by
            simp
          refine ⟨1, le_refl 1, ?_⟩
          rw [hflat]
          have hsplit : s = s.take (pos + w.val.length) ++ s.drop (pos + w.val.length) :=
            (List.take_append_drop _ s).symm
          rw [htake] at hsplit
          have hdrop : s.drop (pos + w.val.length) = [] := by
            rw [List.drop_eq_nil_of_le]; omega
          rw [hdrop] at hsplit
          simpa using hsplit
        · -- recursion: k = 1 + k', using IH at pos + w.val.length
          obtain ⟨k', hk'1, hk'2, hk'eq⟩ :=
            (ih s (pos + w.val.length) hlen).mp hrec
          refine ⟨1 + k', by omega, ?_, ?_⟩
          · rw [List.length_cons]; omega
          have hflat : (((w :: ws).take (1 + k')).map (fun u => u.val)).flatten
              = w.val ++ ((ws.take k').map (fun u => u.val)).flatten := by
            simp [List.take_succ_cons, List.map_append, List.flatten_append]
          have htake : s.take (pos + w.val.length) = s.take pos ++ w.val :=
            wordMatch_take s w.val pos ⟨hlen, hagr⟩
          rw [htake] at hk'eq
          rw [hflat, ← List.append_assoc]
          exact hk'eq
      · rintro ⟨k, hk1, hk2, hkeq⟩
        rcases Nat.lt_or_ge k 2 with hk2lt | hk2ge
        · -- k = 1
          have hk1' : k = 1 := by omega
          subst hk1'
          have hflat : (((w :: ws).take 1).map (fun u => u.val)).flatten = w.val := by
            simp
          rw [hflat] at hkeq
          -- hkeq : s = s.take pos ++ w.val
          have hlen_eq : (s.take pos).length = pos := by rw [List.length_take]; omega
          have hposle : pos ≤ s.length := by
            have h : (s.take pos).length ≤ s.length := List.length_take_le' pos s
            omega
          have hmineq : min pos s.length = pos := by rw [← List.length_take]; exact hlen_eq
          have hslen : s.length = pos + w.val.length := by
            have h := hkeq
            rw [h, List.length_append, List.length_take, hmineq]
          have hbound : pos + w.val.length ≤ s.length := by omega
          have hwm : WordMatch s w.val pos := by
            refine ⟨hbound, ?_⟩
            intro i hi
            have hle : (s.take pos).length ≤ pos + i := by rw [hlen_eq]; omega
            rw [hkeq, List.getD_append_right _ _ _ _ hle, hlen_eq]
            congr 1
            omega
          refine ⟨hwm, ?_⟩
          left
          omega
        · -- k ≥ 2, k = 1 + k'
          obtain ⟨k', rfl⟩ : ∃ k', k = 1 + k' := ⟨k - 1, by omega⟩
          have hk'1 : 1 ≤ k' := by omega
          have hk'2 : k' ≤ ws.length := by simp at hk2; omega
          have hflat : (((w :: ws).take (1 + k')).map (fun u => u.val)).flatten
              = w.val ++ ((ws.take k').map (fun u => u.val)).flatten := by
            simp [List.take_succ_cons, List.map_append, List.flatten_append]
          rw [hflat] at hkeq
          -- hkeq : s = s.take pos ++ w.val ++ flatten(ws.take k')
          have hlen_eq : (s.take pos).length = pos := by rw [List.length_take]; omega
          have hposle : pos ≤ s.length := by
            have h : (s.take pos).length ≤ s.length := List.length_take_le' pos s
            omega
          have hmineq : min pos s.length = pos := by rw [← List.length_take]; exact hlen_eq
          have hslen : s.length = pos + w.val.length
              + (((ws.take k').map (fun w => w.val)).flatten).length := by
            have h := hkeq
            rw [h, List.length_append, List.length_take, hmineq,
              List.length_append]
            omega
          have hbound : pos + w.val.length ≤ s.length := by omega
          have hwm : WordMatch s w.val pos := by
            refine ⟨hbound, ?_⟩
            intro i hi
            rw [hkeq]
            -- s.take pos ++ (w.val ++ flatten), index pos+i inside w.val
            have hle : (s.take pos).length ≤ pos + i := by rw [hlen_eq]; omega
            rw [List.getD_append_right _ _ _ _ hle, hlen_eq]
            have hlt : pos + i - pos < w.val.length := by omega
            rw [List.getD_append _ _ _ _ hlt]
            congr 1
            omega
          refine ⟨hwm, ?_⟩
          right
          refine (ih s (pos + w.val.length) hbound).mpr ⟨k', hk'1, hk'2, ?_⟩
          -- goal: s = s.take (pos+wlen) ++ flatten(ws.take k')
          have htake : s.take (pos + w.val.length) = s.take pos ++ w.val :=
            wordMatch_take s w.val pos ⟨hbound, fun i hi => by
              have hle : (s.take pos).length ≤ pos + i := by rw [hlen_eq]; omega
              rw [hkeq, List.getD_append_right _ _ _ _ hle, hlen_eq,
                List.getD_append _ _ _ _ (by omega)]
              congr 1
              omega⟩
          conv_rhs => rw [htake, List.append_assoc]
          exact hkeq

set_option maxRecDepth 10000 in
/-- Characterization of the outer loop by `outerComp`, inducting on the number
    of words still to be processed (`k = words.length - i`). -/
theorem outer_sem (s : Slice Std.U8) (words : Slice (alloc.vec.Vec Std.U8))
    (n : Std.Usize) (hn : (n : Nat) = s.val.length)
    (hlen : s.val.length ≤ 1000)
    (hwlen1 : ∀ i (hi : i < words.val.length), 1 ≤ (words.val[i]).val.length)
    (hwlen20 : ∀ i (hi : i < words.val.length), (words.val[i]).val.length ≤ 20)
    (hwl : words.val.length ≤ 100) :
    ∀ (k : Nat) (i : Std.Usize) (pos : Std.Usize) (r f : Bool),
      (i : Nat) + k = words.val.length →
      is_prefix_string_loop0 s words n pos i r f
        = ok (outerComp s.val (pos : Nat) (words.val.drop (i : Nat)) r f) := by
  intro k
  induction k with
  | zero =>
      intro i pos r f hk
      -- (i:Nat) = words.length, so drop i = []
      have hi : (i : Nat) = words.val.length := by omega
      have hdrop : words.val.drop (i : Nat) = [] := by
        rw [List.drop_eq_nil_of_le]; omega
      -- body returns done r since i < i1 is false
      rw [outer_step]
      have hi1 : ¬ (i < Slice.len words) := by
        intro hlt
        have : (i : Nat) < words.val.length := hlt
        omega
      simp only [is_prefix_string_loop0.body, if_neg hi1, bind_ok]
      rw [hdrop]
      rfl
  | succ k ih =>
      intro i pos r f hk
      have hi : (i : Nat) < words.val.length := by omega
      -- drop i = words.val[i] :: drop (i+1)
      set w := words.val[(i : Nat)] with hw
      have hdrop : words.val.drop (i : Nat) = w :: words.val.drop ((i : Nat) + 1) := by
        rw [List.drop_eq_getElem_cons hi]
      have hwlen1w : 1 ≤ w.val.length := hwlen1 (i : Nat) hi
      have hwlen20w : w.val.length ≤ 20 := hwlen20 (i : Nat) hi
      -- unfold one outer step
      rw [outer_step]
      -- body: i < i1, so read word
      have hi1 : i < Slice.len words := by
        show (i : Nat) < words.val.length; exact hi
      -- the inner loop characterization on this word
      obtain ⟨a, b, hloop, ha, hb⟩ :=
        inner_single s n w hn hwlen20w hlen pos
      by_cases hf : f = true
      · -- finished: body returns done r
        subst hf
        simp only [is_prefix_string_loop0.body, if_pos hi1, if_true, bind_ok]
        rw [hdrop, outerComp_cons_finished]
      · -- not finished: f = false
        have hffalse : f = false := by cases f <;> simp_all
        subst hffalse
        have hidx : Slice.index_usize words i = ok w := by
          have := index_usize_eq words i hi
          rw [← hw] at this; exact this
        simp only [is_prefix_string_loop0.body, if_pos hi1, if_neg hf]
        simp only [hidx, bind_ok]
        -- reduce the inner loop binding
        rw [hloop]
        simp only [bind_ok]
        by_cases hmis : b = true
        · -- mismatch branch: resume word i with finished = true
          subst hmis
          -- ¬ WordMatch since inner reported mismatch
          have hnwm : ¬ WordMatch s.val w.val (pos : Nat) := by
            intro hwm
            obtain ⟨a', b', hloop', hb', _⟩ :=
              inner_single_match s n w hn hwlen20w hlen pos hwm
            have heq : (ok (a, true) : Result (Std.Usize × Bool)) = ok (a', b') :=
              hloop.symm.trans hloop'
            simp only [Result.ok.injEq] at heq
            rw [hb'] at heq
            simp at heq
          -- The LHS do-block reduces to `is_prefix_string_loop0 s words n a i r true`.
          have hLHS : is_prefix_string_loop0 s words n a i r true = ok r := by
            rw [outer_step]
            simp only [is_prefix_string_loop0.body, if_pos hi1, if_true, bind_ok]
          -- RHS: ¬WordMatch ⇒ outerComp pos ws r true = r
          have hR : outerComp s.val (pos : Nat) (w :: words.val.drop ((i : Nat) + 1)) r false = r := by
            rw [outerComp_cons_nomatch _ _ _ _ _ hnwm, outerComp_finished]
          -- reduce the inner term: INNER = ok (cont (a, i, r, true))
          -- The whole LHS do-block is defeq to `is_prefix_string_loop0 s words n a i r true`.
          rw [hdrop, hR]
          norm_num
          rw [hLHS]
        · -- match branch: b = false
          have hbf : b = false := by
            rcases Bool.eq_false_or_eq_true b with h | h
            · exact absurd h hmis
            · exact h
          subst hbf
          have hwm : WordMatch s.val w.val (pos : Nat) := by
            apply inner_single_false_wordMatch s.val w.val (pos : Nat) hwlen1w
            rw [← hb]
          -- inner returned a with (a:Nat) = pos + w.length
          have hafst : (a : Nat) = (pos : Nat) + w.val.length := by
            rw [ha]
            -- innerRes.1 = pos + w.length when matching
            have hbnd : ∀ t, t < w.val.length →
                (0 : Nat) + t < w.val.length ∧ (pos : Nat) + t < s.val.length :=
              fun t ht => ⟨by omega, by have := hwm.1; omega⟩
            have hagr : (∀ t, t < w.val.length →
                s.val.getD ((pos : Nat) + t) ⟨0⟩ = w.val.getD (0 + t) ⟨0⟩) := by
              intro t ht
              have := hwm.2 t ht
              simpa using this
            have hres := innerRes_eq_of_match s.val w.val w.val.length (pos : Nat) 0 hbnd hagr
            rw [hres]
          -- relate a = n to length covering
          have hnlen : (n : Nat) = s.val.length := hn
          by_cases hcov : a = n
          · -- covering exactly: return true
            -- body: if a = n then cont (a, i, true, true); next iteration done true
            have hLHS : is_prefix_string_loop0 s words n a i true true = ok true := by
              rw [outer_step]
              simp only [is_prefix_string_loop0.body, if_pos hi1, if_true, bind_ok]
            have hR : outerComp s.val (pos : Nat) (w :: words.val.drop ((i : Nat) + 1)) r false
                = true := by
              have hcovlen : (pos : Nat) + w.val.length = s.val.length := by
                have han : (a : Nat) = (n : Nat) := by rw [hcov]
                omega
              exact outerComp_cons_match_cover _ _ _ _ _ hwm hcovlen
            rw [hdrop]
            show (do
              let r ← (if false = true then ok (cont (a, i, r, true))
                else if a = n then ok (cont (a, i, true, true))
                else do let i2 ← i + 1#usize; ok (cont (a, i2, r, false)))
              match r with
                | cont (pos1, i1, result1, finished1) =>
                    is_prefix_string_loop0 s words n pos1 i1 result1 finished1
                | done x => ok x) = _
            norm_num
            rw [if_pos hcov]
            norm_num
            rw [hLHS, hR]
          · -- not covering: advance to word i+1
            -- body: else branch cont (a, i+1, r, false)
            norm_num
            rw [if_neg hcov, hdrop]
            -- bound on successor index
            have hbits : (1024 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
              have h : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
              rw [h]
              rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
            have hi1024 : (i : Nat) < 1024 := by
              have : (i : Nat) < words.val.length := hi
              omega
            have hbound : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits :=
              lt_of_le_of_lt (by omega) hbits
            -- the successor value of `i + 1#usize` as a Result
            have hsucc : (i + 1#usize : Result Std.Usize) = ok ⟨(i : Nat) + 1, hbound⟩ :=
              usize_succ_eq_ok i hbound
            rw [hsucc]
            simp only [bind_ok]
            -- now LHS is `is_prefix_string_loop0 s words n a (succ) r false`
            rw [ih (⟨(i : Nat) + 1, hbound⟩ : Std.Usize) a r false
              (by show ((⟨(i : Nat) + 1, hbound⟩ : Std.Usize) : Nat) + k = words.val.length;
                  show (i : Nat) + 1 + k = words.val.length; omega)]
            -- RHS: non-covering ⇒ outerComp recurses
            have hR : outerComp s.val (pos : Nat) (w :: words.val.drop ((i : Nat) + 1)) r false
                = outerComp s.val (a : Nat) (words.val.drop ((i : Nat) + 1)) r false := by
              have hnocov : ¬ (pos : Nat) + w.val.length = s.val.length := by
                intro hlen_eq
                apply hcov
                exact UScalar.val_eq_imp_iff.mpr (by omega)
              have han : (a : Nat) = (pos : Nat) + w.val.length := hafst
              rw [outerComp_cons_match_nocover _ _ _ _ _ hwm hnocov, ← han]
            rw [hR]
            rfl

/-- Full characterization: `is_prefix_string s words = ok (outerComp ...)`
    under the word-length preconditions. -/
theorem is_prefix_string_eq_outerComp (s : Slice Std.U8)
    (words : Slice (alloc.vec.Vec Std.U8))
    (hlen : s.val.length ≤ 1000)
    (hwlen1 : ∀ i (hi : i < words.val.length), 1 ≤ (words.val[i]).val.length)
    (hwlen20 : ∀ i (hi : i < words.val.length), (words.val[i]).val.length ≤ 20)
    (hwl : words.val.length ≤ 100) :
    is_prefix_string s words
      = ok (outerComp s.val 0 words.val false false) := by
  show is_prefix_string_loop0 s words (Slice.len s) 0#usize 0#usize false false
      = ok (outerComp s.val 0 words.val false false)
  have hn : ((Slice.len s : Nat)) = s.val.length := Slice.len_val s
  have key := outer_sem s words (Slice.len s) hn hlen hwlen1 hwlen20 hwl
    words.val.length 0#usize 0#usize false false (by simp)
  rw [key]
  congr 1

/-- Length of `concatFrom words lo k` equals the sum of lengths of the first `k`
    words after skipping `lo` of them. -/
theorem concatFrom_length (words : Slice (alloc.vec.Vec Std.U8)) (lo k : Nat) :
    ((((words.val.drop lo).take k).map (fun w => w.val)).flatten).length
      = (((words.val.drop lo).take k).map (fun w => w.val.length)).sum := by
  rw [List.length_flatten, List.map_map]
  rfl

/-- The prefix-concatenation length is strictly monotone in `k` when every word
    has length at least `1`. -/
theorem concatPrefix_length_lt (words : Slice (alloc.vec.Vec Std.U8))
    (hwlen1 : ∀ i (hi : i < words.val.length), 1 ≤ (words.val[i]).val.length)
    {k1 k2 : Nat} (hk1 : k1 ≤ words.val.length) (hk2 : k2 ≤ words.val.length)
    (hlt : k1 < k2) :
    (((words.val.take k1).map (fun w => w.val)).flatten).length
      < (((words.val.take k2).map (fun w => w.val)).flatten).length := by
  rw [List.length_flatten, List.length_flatten]
  -- sum over take k2 = sum over take k1 + sum over the next words, each ≥ 1
  have htake : words.val.take k2 = words.val.take k1 ++ (words.val.take k2).drop k1 := by
    conv_lhs => rw [← List.take_append_drop k1 (words.val.take k2), List.take_take,
      min_eq_left (Nat.le_of_lt hlt)]
  rw [htake]
  simp only [List.map_append, List.flatten_append, List.sum_append]
  -- the dropped sublist of words is nonempty, so its length-sum is positive
  have hne : (words.val.take k2).drop k1 ≠ [] := by
    intro hnil
    have hlen : ((words.val.take k2).drop k1).length = k2 - k1 := by
      rw [List.length_drop, List.length_take]; omega
    rw [hnil] at hlen
    simp at hlen
    omega
  -- every word in the dropped sublist has length ≥ 1
  have helem_pos : ∀ z, z ∈ ((words.val.take k2).drop k1).map (fun w => w.val) →
      0 < z.length := by
    intro z hz
    simp only [List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [List.mem_drop_iff_getElem] at hw
    obtain ⟨j, hj, hjval⟩ := hw
    have hlenle : (words.val.take k2).length ≤ words.val.length := List.length_take_le' k2 _
    have hjlt : k1 + j < words.val.length := by omega
    have hidx : (words.val.take k2)[k1 + j] = words.val[k1 + j] := by
      rw [List.getElem_take]
    have hwval : w = words.val[k1 + j] := by rw [← hjval, hidx]
    rw [hwval]
    exact hwlen1 (k1 + j) hjlt
  have hpos : 0 < ((((words.val.take k2).drop k1).map (fun w => w.val)).map List.length).sum := by
    apply List.sum_pos
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact helem_pos z hz
    · simpa using hne
  omega

end Dev.IsPrefixString

end -- Aegis.PrefixString

/-!
# Specifications of `Aegis.IsPrefixString.is_prefix_string`

LeetCode problem `check-if-string-is-a-prefix-of-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.IsPrefixString (is_prefix_string)

namespace AegisSpec.IsPrefixString

def concatFrom (words : Slice (alloc.vec.Vec U8)) (lo k : Nat) : List U8 :=
  (((words.val.drop lo).take k).map (fun w => w.val)).flatten

def concatPrefix (words : Slice (alloc.vec.Vec U8)) (k : Nat) : List U8 :=
  concatFrom words 0 k

def concatAll (words : Slice (alloc.vec.Vec U8)) : List U8 :=
  concatPrefix words words.val.length

def sumLensPrefix (words : Slice (alloc.vec.Vec U8)) (k : Nat) : Nat :=
  ((words.val.take k).map (fun w => w.val.length)).sum

def sumLensAll (words : Slice (alloc.vec.Vec U8)) : Nat :=
  sumLensPrefix words words.val.length

/-- The function returns a result r, and r = true if and only if there exists an integer k with 1 <= k <= len(words) such that s equals the byte-sequence concatenation of words[0], words[1], ..., words[k-1]. The concatenation of zero words is the empty byte sequence; the concatenation of words[0..k-1] has length sum_{i=0}^{k-1} len(words[i]) and at each position j (0 <= j < that length) its byte is words[i][j - offset], where i is the unique index with offset <= j < offset + len(words[i]) and offset = sum_{t=0}^{i-1} len(words[t]).
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_1 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122) :
    ∃ r, is_prefix_string s words = ok r ∧
      (r = true ↔ ∃ k, 1 ≤ k ∧ k ≤ words.val.length ∧ s.val = concatPrefix words k) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122), ∃ r, is_prefix_string s words = ok r ∧
      (r = true ↔ ∃ k, 1 ≤ k ∧ k ≤ words.val.length ∧ s.val = concatPrefix words k)) := by
  sorry

/-- The function returns a result r; it does not fail (no panic, no out-of-bounds slice access, no arithmetic overflow) for any inputs satisfying the preconditions.
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_2 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122) :
    ∃ r, is_prefix_string s words = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122), ∃ r, is_prefix_string s words = ok r) := by
  sorry

/-- Whenever the function returns a result r with r = true, there exists an integer k with 1 <= k <= len(words) such that len(s) = sum_{i=0}^{k-1} len(words[i]).
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_3 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true) :
    ∃ k, 1 ≤ k ∧ k ≤ words.val.length ∧ s.val.length = sumLensPrefix words k := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true), ∃ k, 1 ≤ k ∧ k ≤ words.val.length ∧ s.val.length = sumLensPrefix words k) := by
  sorry

/-- Whenever the function returns a result r with r = true, len(words[0]) <= len(s) <= sum_{i=0}^{len(words)-1} len(words[i]).
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_4 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true) :
    (words.val[0]).val.length ≤ s.val.length ∧ s.val.length ≤ sumLensAll words := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true), (words.val[0]).val.length ≤ s.val.length ∧ s.val.length ≤ sumLensAll words) := by
  sorry

/-- Whenever len(s) < len(words[0]), the function returns a result r with r = false.
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_5 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hlen : s.val.length < (words.val[0]).val.length) :
    ∃ r, is_prefix_string s words = ok r ∧ r = false := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hlen : s.val.length < (words.val[0]).val.length), ∃ r, is_prefix_string s words = ok r ∧ r = false) := by
  sorry

/-- Whenever s equals words[0] as byte sequences (len(s) = len(words[0]) and s[i] = words[0][i] for every i with 0 <= i < len(s)), the function returns a result r with r = true.
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_6 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (heq : s.val = (words.val[0]).val) :
    ∃ r, is_prefix_string s words = ok r ∧ r = true := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (heq : s.val = (words.val[0]).val), ∃ r, is_prefix_string s words = ok r ∧ r = true) := by
  sorry

/-- Whenever len(s) > sum_{i=0}^{len(words)-1} len(words[i]), the function returns a result r with r = false.
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_7 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hlen : sumLensAll words < s.val.length) :
    ∃ r, is_prefix_string s words = ok r ∧ r = false := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hlen : sumLensAll words < s.val.length), ∃ r, is_prefix_string s words = ok r ∧ r = false) := by
  sorry

/-- Whenever s equals the byte-sequence concatenation of all words words[0], words[1], ..., words[len(words)-1], the function returns a result r with r = true.
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_8 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (heq : s.val = concatAll words) :
    ∃ r, is_prefix_string s words = ok r ∧ r = true := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (heq : s.val = concatAll words), ∃ r, is_prefix_string s words = ok r ∧ r = true) := by
  sorry

/-- Whenever len(s) = len(words[0]) and s is not equal to words[0] as byte sequences, the function returns a result r with r = false.
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_9 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hlen : s.val.length = (words.val[0]).val.length)
    (hne : s.val ≠ (words.val[0]).val) :
    ∃ r, is_prefix_string s words = ok r ∧ r = false := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hlen : s.val.length = (words.val[0]).val.length)
    (hne : s.val ≠ (words.val[0]).val), ∃ r, is_prefix_string s words = ok r ∧ r = false) := by
  sorry

/-- Whenever the function returns a result r with r = true, s is a prefix of the concatenation of all words: i.e., len(s) <= sum_{i=0}^{len(words)-1} len(words[i]) and for every j with 0 <= j < len(s), the j-th byte of s equals the j-th byte of the concatenation of words[0], words[1], ..., words[len(words)-1].
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_10 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true) :
    s.val.length ≤ sumLensAll words ∧
      ∀ (j : Nat), j < s.val.length → s.val[j]! = (concatAll words)[j]! := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true), s.val.length ≤ sumLensAll words ∧
      ∀ (j : Nat), j < s.val.length → s.val[j]! = (concatAll words)[j]!) := by
  sorry

/-- Whenever the function returns a result r with r = true and s is not equal to words[0] as byte sequences (which forces len(words) >= 2 and len(s) > len(words[0])), let t be the suffix of s obtained by deleting its first len(words[0]) bytes: len(t) = len(s) - len(words[0]) and t[j] = s[len(words[0]) + j] for every j with 0 <= j < len(t). Then t is a prefix string of the slice consisting of words[1], words[2], ..., words[len(words)-1], i.e. there exists an integer m with 1 <= m <= len(words)-1 such that t equals the byte-sequence concatenation of words[1], words[2], ..., words[m].
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_11 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true)
    (hne : s.val ≠ (words.val[0]).val) :
    ∃ m, 1 ≤ m ∧ m ≤ words.val.length - 1 ∧
      s.val.drop (words.val[0]).val.length = concatFrom words 1 m := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true)
    (hne : s.val ≠ (words.val[0]).val), ∃ m, 1 ≤ m ∧ m ≤ words.val.length - 1 ∧
      s.val.drop (words.val[0]).val.length = concatFrom words 1 m) := by
  sorry

/-- Whenever the function returns a result r with r = true, there exists exactly one integer k with 1 <= k <= len(words) such that s equals the byte-sequence concatenation of words[0], words[1], ..., words[k-1].
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_12 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true) :
    ∃! k, 1 ≤ k ∧ k ≤ words.val.length ∧ s.val = concatPrefix words k := by
  have hwlen1 : ∀ i (hi : i < words.val.length), 1 ≤ (words.val[i]).val.length :=
    fun i hi => (hword_len_bounds i hi).1
  -- Obtain the existential from the semantic characterization.
  have houter : Dev.IsPrefixString.outerComp s.val 0 words.val false false = true := by
    have heq := Dev.IsPrefixString.is_prefix_string_eq_outerComp s words hs_len_hi
      hwlen1 (fun i hi => (hword_len_bounds i hi).2) hwords_len_hi
    rw [hres] at heq
    exact (Result.ok.injEq.mp heq).symm
  obtain ⟨k, hk1, hk2, hkeq⟩ :=
    (Dev.IsPrefixString.outerOK_iff_prefix s.val 0 words.val (by omega)).mp
      (Dev.IsPrefixString.outerComp_eq_true_iff s.val 0 words.val |>.mp houter)
  -- simplify the take/drop 0 to get `concatPrefix words k`
  rw [List.take_zero, List.nil_append] at hkeq
  -- concatPrefix words m = ((words.val.take m).map (·.val)).flatten
  have hcp : ∀ m, concatPrefix words m
      = (((words.val.take m).map (fun w => w.val)).flatten) := by
    intro m; simp [concatPrefix, concatFrom, List.drop_zero]
  refine ⟨k, ⟨hk1, hk2, ?_⟩, ?_⟩
  · -- s.val = concatPrefix words k
    exact hkeq
  · -- uniqueness
    rintro k' ⟨hk'1, hk'2, hk'eq⟩
    by_contra hne
    -- both give s.val as the same concatenation, so lengths agree; use monotonicity
    have heq : concatPrefix words k' = concatPrefix words k := by
      rw [← hk'eq, hkeq]; exact (hcp k).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Dev.IsPrefixString.concatPrefix_length_lt words hwlen1
        hk'2 hk2 hlt
      rw [← hcp k', ← hcp k, heq] at this
      exact lt_irrefl _ this
    · have := Dev.IsPrefixString.concatPrefix_length_lt words hwlen1
        hk2 hk'2 hgt
      rw [← hcp k', ← hcp k, heq] at this
      exact lt_irrefl _ this

theorem spec_12_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true), ∃! k, 1 ≤ k ∧ k ≤ words.val.length ∧ s.val = concatPrefix words k) := by
  sorry

/-- Whenever the function returns a result r with r = true, the byte sequence s begins with words[0]: len(words[0]) <= len(s) and for every i with 0 <= i < len(words[0]), s[i] = words[0][i]. Equivalently, if len(s) < len(words[0]) or s[i] != words[0][i] for some 0 <= i < len(words[0]), then r = false.
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_13 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true) :
    (words.val[0]).val.length ≤ s.val.length ∧
      ∀ (i : Nat), i < (words.val[0]).val.length → s.val[i]! = (words.val[0]).val[i]! := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok true), (words.val[0]).val.length ≤ s.val.length ∧
      ∀ (i : Nat), i < (words.val[0]).val.length → s.val[i]! = (words.val[0]).val[i]!) := by
  sorry

/-- Whenever the function returns a result r with r = false, for every integer k with 1 <= k <= len(words), s is not equal to the byte-sequence concatenation of words[0], words[1], ..., words[k-1].
  Preconditions: 1 <= len(words) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 20; 1 <= len(s) <= 1000; every byte of s and of each words[i] is an ASCII code of a lowercase English letter (97 <= byte <= 122). -/
theorem spec_14 (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok false) :
    ∀ k, 1 ≤ k → k ≤ words.val.length → s.val ≠ concatPrefix words k := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (hwords_len_lo : 1 ≤ words.val.length) (hwords_len_hi : words.val.length ≤ 100)
    (hword_len_bounds : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length ∧ (words.val[i]).val.length ≤ 20)
    (hs_len_lo : 1 ≤ s.val.length) (hs_len_hi : s.val.length ≤ 1000)
    (hs_ascii : ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwords_ascii : ∀ i (hi : i < words.val.length),
      ∀ b, b ∈ (words.val[i]).val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hres : is_prefix_string s words = ok false), ∀ k, 1 ≤ k → k ≤ words.val.length → s.val ≠ concatPrefix words k) := by
  sorry

end AegisSpec.IsPrefixString
