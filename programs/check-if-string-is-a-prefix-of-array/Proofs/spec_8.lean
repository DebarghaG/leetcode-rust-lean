import Aegis.IsPrefixString.Code.Funs

/-
Proof of `spec_8` (check-if-string-is-a-prefix-of-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsPrefixString.Explore

open Aeneas Aeneas.Std Result
open Aegis.IsPrefixString

namespace Aegis.IsPrefixString.Dev

theorem slice_length (s : Slice U8) : (Slice.val s).length = s.leng :=
  Data.ListN.ListN_length s.list

theorem slice_getElem?_inbounds (s : Slice U8) (j : Nat) (h : j < s.leng) :
    s[j]? = some (s.val[j]!) := by
  rw [getElem!_pos (Slice.val s) j (by rw [slice_length]; exact h)]
  exact List.getElem?_eq_getElem (by rw [slice_length]; exact h)

theorem slice_length_gen {β} (s : Slice β) : (Slice.val s).length = s.leng :=
  Data.ListN.ListN_length s.list

theorem slice_getElem?_inbounds_gen {β} [Inhabited β] (s : Slice β) (j : Nat)
    (h : j < s.leng) :
    s[j]? = some (s.val[j]!) := by
  rw [getElem!_pos (Slice.val s) j (by rw [slice_length_gen s]; exact h)]
  exact List.getElem?_eq_getElem (by rw [slice_length_gen s]; exact h)

theorem slice_index_usize (s : Slice U8) (j : Usize) (h : j.val < s.leng) :
    Slice.index_usize s j = ok (s.val[j.val]!) := by
  unfold Slice.index_usize
  have hge : (s[j.val]? : Option U8) = some (s.val[j.val]!) :=
    slice_getElem?_inbounds s j.val h
  rw [show s[j]? = s[j.val]? from rfl, hge]

theorem slice_index_usize_gen {β} [Inhabited β] (s : Slice β) (j : Usize)
    (h : j.val < s.leng) :
    Slice.index_usize s j = ok (s.val[j.val]!) := by
  unfold Slice.index_usize
  have hge : (s[j.val]? : Option β) = some (s.val[j.val]!) :=
    slice_getElem?_inbounds_gen s j.val h
  rw [show s[j]? = s[j.val]? from rfl, hge]

theorem vec_index_inbounds (w : alloc.vec.Vec U8) (j : Usize) (h : j.val < w.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) w j
      = ok (w.val[j.val]!) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
  show w.slice.index_usize j = ok (w.val[j.val]!)
  unfold Slice.index_usize
  have hsv : Slice.val w.slice = w.val := rfl
  have hsl : (Slice.val w.slice).length = w.slice.leng := slice_length w.slice
  have hlen : j.val < w.slice.leng := by rw [← hsl, hsv]; exact h
  have hge : (w.slice[j.val]? : Option U8) = some (w.val[j.val]!) :=
    slice_getElem?_inbounds w.slice j.val hlen
  rw [show w.slice[j]? = w.slice[j.val]? from rfl, hge]

theorem uscalar_add_one_eq (a : Usize) (h : a.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ r : Usize, r.val = a.val + 1 ∧ (a + 1#usize : Result Usize) = ok r := by
  refine ⟨UScalar.ofNatCore (a.val + 1) h, rfl, ?_⟩
  show (UScalar.add a (1#usize)) = ok _
  have hone : ((1#usize : Usize)).val = 1 := by rfl
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  have hb : UScalar.check_bounds UScalarTy.Usize (a.val + (1#usize : Usize).val) = true := by
    unfold UScalar.check_bounds
    rw [decide_eq_true_eq, hone]; exact h
  simp only [hb]
  rfl

theorem inner_body_step (s : Slice U8) (n : Usize) (w : alloc.vec.Vec U8)
    (wlen : Usize) (pos : Usize) (j : Usize)
    (hns : n.val = s.leng)
    (hwlen : wlen.val = w.val.length)
    (hjw : j.val < wlen.val) (hpn : pos.val < n.val)
    (hnbits : n.val < 2 ^ UScalarTy.Usize.numBits)
    (hwbits : wlen.val < 2 ^ UScalarTy.Usize.numBits)
    (hbyte : s.val[pos.val]! = w.val[j.val]!) :
    ∃ (pos1 j1 : Usize), pos1.val = pos.val + 1 ∧ j1.val = j.val + 1 ∧
      is_prefix_string_loop0_loop0.body s n w wlen pos j false
        = ok (ControlFlow.cont (pos1, j1, false)) := by
  unfold is_prefix_string_loop0_loop0.body
  have hjlt : (j < wlen) := by rw [UScalar.lt_equiv]; exact hjw
  have hposge : ¬ (pos ≥ n) := by
    rw [ge_iff_le, UScalar.le_equiv]; omega
  have hpn' : pos.val < s.leng := by rw [← hns]; exact hpn
  rw [if_pos hjlt]
  simp only [Bool.false_eq_true, if_false]
  rw [if_neg hposge]
  have hjw' : j.val < w.val.length := by rw [← hwlen]; exact hjw
  rw [slice_index_usize s pos hpn', vec_index_inbounds w j hjw']
  have hne : ¬ ((s.val[pos.val]! != w.val[j.val]!) = true) := by simp [hbyte]
  obtain ⟨rp, hrp, hrpe⟩ := uscalar_add_one_eq pos (by omega)
  obtain ⟨rj, hrj, hrje⟩ := uscalar_add_one_eq j (by omega)
  refine ⟨rp, rj, hrp, hrj, ?_⟩
  rw [hrpe, hrje]
  rw [bind_ok, bind_ok, bind_ok, bind_ok]
  rw [if_neg hne]

/-- General unfolding lemma for any `loop f init`. -/
theorem loop_unfold {γ β : Type} (f : γ → Result (ControlFlow γ β)) (init : γ) :
    loop f init =
      (f init) >>= (fun r => match r with
        | ControlFlow.cont x => loop f x
        | ControlFlow.done x => ok x) := by
  conv_lhs => unfold loop
  rfl

/-- The inner loop, run from state `(pos, j, false)` with all remaining bytes of
    the word matching and enough room, terminates with `ok (pos + d, false)`,
    where `d = wlen.val - j.val` is the number of matching bytes remaining. -/
theorem inner_complete (s : Slice U8) (n : Usize) (w : alloc.vec.Vec U8)
    (wlen : Usize) (pos : Usize)
    (hns : n.val = s.leng)
    (hwlen : wlen.val = w.val.length)
    (hnbits : n.val < 2 ^ UScalarTy.Usize.numBits)
    (hwbits : wlen.val < 2 ^ UScalarTy.Usize.numBits) :
    ∀ (d : Nat) (pos j : Usize), j.val + d = wlen.val →
      pos.val + d ≤ n.val →
      (hbd : pos.val + d < 2 ^ UScalarTy.Usize.numBits) →
      (∀ k, k < d → s.val[(pos.val + k)]! = w.val[(j.val + k)]!) →
      loop (fun x => match x with
            | (pos1, j1, mismatch1) =>
              is_prefix_string_loop0_loop0.body s n w wlen pos1 j1 mismatch1)
            (pos, j, false)
          = ok (UScalar.ofNatCore (pos.val + d) hbd, false) := by
  intro d
  induction d with
  | zero =>
    intro pos j hjd hposd hbd hbyte
    have hjw : ¬ (j.val < wlen.val) := by omega
    have hjlt : ¬ (j < wlen) := by
      rw [UScalar.lt_equiv]; exact hjw
    have hbody : is_prefix_string_loop0_loop0.body s n w wlen pos j false
        = ok (ControlFlow.done (pos, false)) := by
      unfold is_prefix_string_loop0_loop0.body
      rw [if_neg hjlt]
    rw [loop_unfold]
    dsimp only
    rw [hbody, bind_tc_ok]
    rfl
  | succ d ih =>
    intro pos j hjd hposd hbd hbyte
    -- j < wlen, pos < n, byte match at k=0
    have hjw : j.val < wlen.val := by omega
    have hpn : pos.val < n.val := by omega
    have hbyte0 : s.val[pos.val]! = w.val[j.val]! := hbyte 0 (by omega)
    have hnbits' : n.val < 2 ^ UScalarTy.Usize.numBits := hnbits
    have hwbits' : wlen.val < 2 ^ UScalarTy.Usize.numBits := hwbits
    obtain ⟨pos1, j1, hrp, hrj, hbody⟩ :=
      inner_body_step s n w wlen pos j hns hwlen hjw hpn hnbits hwbits hbyte0
    -- reduce the loop one step
    rw [loop_unfold]
    dsimp only
    rw [hbody, bind_tc_ok]
    -- now goal: loop f (pos1, j1, false) = ok (ofNatCore (pos.val + (d+1)) .., false)
    -- apply IH with state (pos1, j1), remaining d bytes
    have hjd' : j1.val + d = wlen.val := by omega
    have hposd' : pos1.val + d ≤ n.val := by omega
    have hbd' : pos1.val + d < 2 ^ UScalarTy.Usize.numBits := by omega
    have hbyte' : ∀ k, k < d → s.val[(pos1.val + k)]! = w.val[(j1.val + k)]! := by
      intro k hk
      have hi : pos1.val + k = pos.val + (k + 1) := by omega
      have hj' : j1.val + k = j.val + (k + 1) := by omega
      rw [hi, hj']
      exact hbyte (k + 1) (by omega)
    have key := ih pos1 j1 hjd' hposd' hbd' hbyte'
    -- reduce the match on cont
    show loop (fun x => match x with
            | (pos1', j1', mismatch1') =>
              is_prefix_string_loop0_loop0.body s n w wlen pos1' j1' mismatch1')
            (pos1, j1, false)
          = ok (UScalar.ofNatCore (pos.val + (d + 1)) hbd, false)
    -- the two ofNatCore values agree
    have hval : pos.val + (d + 1) = pos1.val + d := by omega
    have hcoe : (UScalar.ofNatCore (pos.val + (d + 1)) hbd : Usize)
        = UScalar.ofNatCore (pos1.val + d) hbd' :=
      UScalar.ofNatCore.congr_simp (pos.val + (d + 1)) (pos1.val + d) hval hbd
    rw [hcoe]
    exact key

/-- Concatenation of word bytes from index `i` to the end. -/
def suffixFlatten (words : Slice (alloc.vec.Vec U8)) (i : Nat) : List U8 :=
  ((words.val.drop i).map (fun w => w.val)).flatten

theorem suffixFlatten_succ (words : Slice (alloc.vec.Vec U8)) (i : Nat)
    (hi : i < words.val.length) :
    suffixFlatten words i
      = (words.val[i]).val ++ suffixFlatten words (i + 1) := by
  unfold suffixFlatten
  rw [List.drop_eq_getElem_cons hi]
  rfl

/-- Indexing into the second list of a concatenation with `getElem!`. -/
theorem append_getElem!_right {l₁ l₂ : List U8} {i : Nat}
    (h₁ : l₁.length ≤ i) (h₂ : i < (l₁ ++ l₂).length) :
    (l₁ ++ l₂)[i]! = l₂[i - l₁.length]! := by
  have hget? : ((l₁ ++ l₂)[i]? : Option U8) = l₂[i - l₁.length]? := by
    rw [List.getElem?_append]
    rw [if_neg (by omega)]
  have hi2 : i < (l₁ ++ l₂).length := h₂
  have hpos1 : ((l₁ ++ l₂ : List U8))[i]! = ((l₁ ++ l₂ : List U8))[i]'h₂ :=
    getElem!_pos (l₁ ++ l₂) i h₂
  have hlt2 : i - l₁.length < l₂.length := by rw [List.length_append] at h₂; omega
  have hpos2 : (l₂ : List U8)[i - l₁.length]! = (l₂ : List U8)[i - l₁.length]'hlt2 :=
    getElem!_pos l₂ (i - l₁.length) hlt2
  rw [hpos1, hpos2]
  rw [List.getElem?_eq_getElem h₂, List.getElem?_eq_getElem hlt2] at hget?
  exact Option.some.inj hget?

/-- Indexing into the first list of a concatenation with `getElem!`. -/
theorem append_getElem!_left {l₁ l₂ : List U8} {k : Nat}
    (h₁ : k < l₁.length) :
    (l₁ ++ l₂)[k]! = l₁[k]! := by
  have hget? : ((l₁ ++ l₂)[k]? : Option U8) = l₁[k]? := by
    rw [List.getElem?_append, if_pos h₁]
  have hlt : k < (l₁ ++ l₂).length := by rw [List.length_append]; omega
  have hpos1 : ((l₁ ++ l₂ : List U8))[k]! = ((l₁ ++ l₂ : List U8))[k]'hlt :=
    getElem!_pos (l₁ ++ l₂) k hlt
  have hpos2 : (l₁ : List U8)[k]! = (l₁ : List U8)[k]'h₁ :=
    getElem!_pos l₁ k h₁
  rw [hpos1, hpos2]
  exact Option.some_injective _ (by
    rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem h₁] at hget?
    exact hget?)

theorem slice_length_eq (s : Slice U8) : s.val.length = s.leng := slice_length s

/-- One iteration of the outer loop from a matching state, when the remaining
    suffix starting at `i` matches `s` from `pos`, terminates with `ok true`.
    Proved by induction on the number of words remaining (`len - i`). -/
theorem outer_complete (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (n : Usize)
    (hns : n.val = s.leng)
    (hwbits : (words.val.length : Nat) < 2 ^ UScalarTy.Usize.numBits)
    (hwordbits : ∀ i (hi : i < words.val.length),
      (words.val[i]).val.length < 2 ^ UScalarTy.Usize.numBits) :
    ∀ (d : Nat) (iu : Usize) (pos : Usize) (result : Bool),
      iu.val + d = words.val.length → d ≥ 1 → iu.val < words.val.length →
      (hmatch : s.val = s.val.take pos.val ++ suffixFlatten words iu.val) →
      (hlen : pos.val + (suffixFlatten words iu.val).length = n.val) →
      loop (fun x => match x with
            | (pos1, i1, result1, finished1) =>
              is_prefix_string_loop0.body s words n pos1 i1 result1 finished1)
            (pos, iu, result, false)
          = ok true := by
  -- n fits in Usize
  have hnbits : n.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax n
  intro d
  induction d with
  | zero => intro _; omega
  | succ d ih =>
    intro iu pos result hie hd1 hiu hmatch hlen
    -- the current word
    set w : alloc.vec.Vec U8 := words.val[iu.val] with hw
    -- its length
    have hwlen_lt : w.val.length < 2 ^ UScalarTy.Usize.numBits :=
      hwordbits iu.val hiu
    set wlen : Usize := UScalar.ofNatCore w.val.length hwlen_lt with hwlen_def
    have hwlen_val : wlen.val = w.val.length := rfl
    set d' := wlen.val with hd'_def
    -- suffixFlatten words iu.val = w.val ++ suffixFlatten (iu+1)
    have hsucc : suffixFlatten words iu.val = w.val ++ suffixFlatten words (iu.val + 1) :=
      suffixFlatten_succ words iu.val hiu
    -- bounds for inner complete
    have hjd' : (0#usize : Usize).val + d' = wlen.val := by simp [hd'_def, hwlen_val]
    have hge : w.val.length ≤ (suffixFlatten words iu.val).length := by
      rw [hsucc, List.length_append]; omega
    have hposd' : pos.val + d' ≤ n.val := by omega
    have hn_len : n.val = s.val.length := by rw [hns, slice_length_eq]
    have hpn : pos.val ≤ s.val.length := by omega
    have hbd' : pos.val + d' < 2 ^ UScalarTy.Usize.numBits := by omega
    -- byte matches for inner loop
    have hbyte' : ∀ k, k < d' →
        s.val[(pos.val + k)]! = w.val[((0#usize : Usize).val + k)]! := by
      intro k hk
      have hk_lt : k < w.val.length := by rw [← hwlen_val]; exact hk
      have hlen_take : (s.val.take pos.val).length = pos.val := by
        rw [List.length_take]; omega
      have hge1 : (s.val.take pos.val).length ≤ pos.val + k := by omega
      have hlen_concat : (s.val.take pos.val ++ (w.val ++ suffixFlatten words (iu.val + 1))).length
          = s.val.length := by
        rw [← hsucc, ← hmatch]
      have hbound : pos.val + k < (s.val.take pos.val ++ (w.val ++ suffixFlatten words (iu.val + 1))).length := by
        rw [hlen_concat]; omega
      have hstep := append_getElem!_right (l₁ := s.val.take pos.val)
        (l₂ := w.val ++ suffixFlatten words (iu.val + 1)) hge1 hbound
      have hsplit : s.val.take pos.val ++ (w.val ++ suffixFlatten words (iu.val + 1)) = s.val := by
        rw [← hsucc, ← hmatch]
      rw [hsplit] at hstep
      have hidx2 : pos.val + k - (s.val.take pos.val).length = k := by
        rw [hlen_take]; omega
      rw [hidx2] at hstep
      -- hstep : s.val[pos+k]! = (w ++ suffixFlatten(iu+1))[k]!
      have hk_lt_w : k < w.val.length := hk_lt
      have hstep2 := append_getElem!_left (l₁ := w.val)
        (l₂ := suffixFlatten words (iu.val + 1)) hk_lt_w
      -- hstep2 : (w ++ suffixFlatten)[k]! = w[k]!
      rw [hstep2] at hstep
      simpa using hstep
    -- run inner_complete
    have hinner := inner_complete s n w wlen pos hns hwlen_val hnbits hwlen_lt d' pos (0#usize) hjd' hposd' hbd' hbyte'
    -- unfold outer body once
    rw [loop_unfold]
    dsimp only
    -- compute body at (pos, iu, result, false)
    have hilt : (iu : Usize) < Slice.len words := by
      rw [UScalar.lt_equiv]; exact hiu
    -- abbreviation for the new word index
    set pos1 : Usize := UScalar.ofNatCore (pos.val + d') hbd' with hpos1_def
    have hpos1_val : pos1.val = pos.val + d' := rfl
    -- the inner loop evaluates to ok (pos1, false)
    have hinner_eq : is_prefix_string_loop0_loop0 s n pos w wlen (0#usize) false
        = ok (pos1, false) := by
      show loop (fun x => match x with
            | (pos1', j1', mismatch1') =>
              is_prefix_string_loop0_loop0.body s n w wlen pos1' j1' mismatch1')
            (pos, 0#usize, false) = ok (pos1, false)
      exact hinner
    -- bounds for the `i + 1#usize` addition
    have hadd_lt : iu.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have := UScalar.hmax iu
      omega
    obtain ⟨rIU, hrIU_val, hrIU_eq⟩ := uscalar_add_one_eq iu hadd_lt
    -- the body reduces, after substituting the inner loop result, to a branch on pos1 = n
    have hbody_eq : is_prefix_string_loop0.body s words n pos iu result false
        = (if pos1 = n then ok (ControlFlow.cont (pos1, iu, true, true))
            else (iu + 1#usize) >>= fun i2 =>
              ok (ControlFlow.cont (pos1, i2, result, false))) := by
      have hiu_leng : iu.val < words.leng := by rw [← slice_length_gen words]; exact hiu
      have hiub : iu.val < words.val.length := hiu
      -- the word value used by the body (getElem!) equals `w`
      have ew : (words.val)[iu.val]! = w := by
        rw [hw]; exact getElem!_pos words.val iu.val hiub
      unfold is_prefix_string_loop0.body
      rw [if_pos hilt]
      simp only [Bool.false_eq_true, if_false]
      rw [slice_index_usize_gen words iu hiu_leng]
      simp only [bind_ok]
      -- fold the concrete word value back to `w` and `wlen`
      have ewlen : w.len = wlen := rfl
      rw [ew, ewlen]
      -- substitute the inner loop value
      rw [hinner_eq]
      simp only [bind_ok]
      norm_num
      rfl
    -- now split on whether pos1 = n
    rcases eq_or_ne pos1 n with hpn | hpn
    · -- pos1 = n: next body returns done true
      rw [hbody_eq]
      rw [if_pos hpn]
      -- the outer loop bind on `ok (cont ...)` reduces to one more iteration
      rw [bind_tc_ok]
      -- goal: loop f (pos1, iu, true, true) = ok true
      -- body at (pos1, iu, true, true): i < i1, finished true → done result = done true
      have hilt2 : (iu : Usize) < Slice.len words := hilt
      have hbody2 : is_prefix_string_loop0.body s words n pos1 iu true true
          = ok (ControlFlow.done true) := by
        unfold is_prefix_string_loop0.body
        rw [if_pos hilt2]
        simp only [Bool.false_eq_true, if_false, if_pos trivial]
      show loop (fun x => is_prefix_string_loop0.body s words n x.1 x.2.1 x.2.2.1 x.2.2.2)
          (pos1, iu, true, true) = ok true
      rw [loop_unfold]
      dsimp only
      rw [hbody2, bind_tc_ok]
    · -- pos1 ≠ n: apply IH with word index iu + 1
      rw [hbody_eq]
      rw [if_neg hpn]
      -- reduce the bind on `iu + 1#usize`
      rw [hrIU_eq]
      -- inner bind reduces, then outer matcher bind reduces
      rw [bind_tc_ok, bind_tc_ok]
      -- goal: loop f (pos1, rIU, result, false) = ok true
      have hie' : rIU.val + d = words.val.length := by rw [hrIU_val]; omega
      -- the suffix starting at iu+1
      have hsf1 : suffixFlatten words rIU.val = suffixFlatten words (iu.val + 1) := by
        rw [hrIU_val]
      -- when d = 0, the last word fills exactly, so pos1 = n (POS branch)
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · -- d = 0: suffixFlatten words iu = w.val, pos + wlen = n, so pos1 = n
        exfalso
        apply hpn
        have hlen0 : pos.val + w.val.length = n.val := by
          have hsf_last : suffixFlatten words iu.val = w.val := by
            have hnext : suffixFlatten words (iu.val + 1) = [] := by
              have he : iu.val + 1 = words.val.length := by omega
              unfold suffixFlatten
              rw [he]; simp
            rw [hsucc, hnext, List.append_nil]
          have hh := hlen
          rw [hsf_last] at hh
          omega
        have hposn : pos1.val = n.val := by
          have hw : (wlen.val : ℕ) = w.val.length := hwlen_val
          omega
        exact UScalar.val_eq_imp_iff.mpr hposn
      · -- d ≥ 1: continue via IH
        -- s.val expressed as take pos ++ (w ++ suffixFlatten (iu+1))
        have hsval : s.val = s.val.take pos.val ++ (w.val ++ suffixFlatten words (iu.val + 1)) := by
          conv_lhs => rw [hmatch, hsucc]
        have hlen1 : (s.val.take pos.val).length = pos.val := by
          rw [List.length_take]; omega
        -- take pos1.val = take pos ++ w
        have hsplit1 : s.val.take pos1.val
            = s.val.take pos.val ++ w.val := by
          have hpos1 : pos1.val = pos.val + w.val.length := by
            have hw : (wlen.val : ℕ) = w.val.length := hwlen_val
            omega
          conv_lhs => rw [hsval, hpos1]
          rw [List.take_append, hlen1]
          have hsub : pos.val + w.val.length - pos.val = w.val.length := by omega
          rw [hsub, List.take_append_length]
          rw [List.take_take]
          simp
        -- the new match hypothesis
        have hmatch' : s.val = s.val.take pos1.val ++ suffixFlatten words rIU.val := by
          rw [hsf1, hsplit1, List.append_assoc]
          exact hsval
        -- the new length hypothesis
        have hlen' : pos1.val + (suffixFlatten words rIU.val).length = n.val := by
          rw [hsf1]
          have hlen2 : (w.val ++ suffixFlatten words (iu.val + 1)).length
              = w.val.length + (suffixFlatten words (iu.val + 1)).length := by
            rw [List.length_append]
          have hh := hlen
          rw [hsucc, hlen2] at hh
          have hp : pos1.val = pos.val + w.val.length := by
            have hw : (wlen.val : ℕ) = w.val.length := hwlen_val
            omega
          omega
        have hiu' : rIU.val < words.val.length := by rw [hrIU_val]; omega
        have hd1_ge : d ≥ 1 := by omega
        exact ih rIU pos1 result hie' hd1_ge hiu' hmatch' hlen'

end Aegis.IsPrefixString.Dev

end -- Aegis.IsPrefixString.Explore

/-!
# Specifications of `Aegis.IsPrefixString.is_prefix_string`

LeetCode problem `check-if-string-is-a-prefix-of-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.IsPrefixString (is_prefix_string)

namespace AegisSpec.IsPrefixString

/-- The word size used by `UScalar` is at least `32`, hence `2 ^ numBits` exceeds
    any length bound arising from the preconditions of `spec_8`. -/
theorem two_pow_numBits_gt : (100 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
  have hbits32 : (32 : Nat) ≤ UScalarTy.Usize.numBits := System.Platform.le_numBits
  calc (100 : Nat) < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hbits32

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

/-- `concatAll words` is the suffix-flattening of `words` starting at index `0`. -/
theorem concatAll_eq_suffixFlatten (words : Slice (alloc.vec.Vec U8)) :
    concatAll words = Aegis.IsPrefixString.Dev.suffixFlatten words 0 := by
  unfold concatAll concatPrefix concatFrom Aegis.IsPrefixString.Dev.suffixFlatten
  rw [List.drop_zero]
  congr 1
  rw [List.take_length]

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
  have hbig : (100 : Nat) < 2 ^ UScalarTy.Usize.numBits := two_pow_numBits_gt
  -- bounds on word lengths
  have hwordbits : ∀ i (hi : i < words.val.length),
      (words.val[i]).val.length < 2 ^ UScalarTy.Usize.numBits := by
    intro i hi
    have := (hword_len_bounds i hi).2
    omega
  have hwbits : (words.val.length : Nat) < 2 ^ UScalarTy.Usize.numBits := by
    omega
  -- n is the length of s
  have hns : (Slice.len s).val = s.leng := by
    rw [← Aegis.IsPrefixString.Dev.slice_length_eq s]
    rfl
  -- the suffix-flatten of all words equals s.val
  have hsfeq : Aegis.IsPrefixString.Dev.suffixFlatten words 0 = s.val := by
    have h1 : Aegis.IsPrefixString.Dev.suffixFlatten words 0 = concatAll words :=
      (concatAll_eq_suffixFlatten words).symm
    rw [h1, ← heq]
  have hz : (0#usize : Usize).val = 0 := rfl
  -- unfold is_prefix_string and apply outer_complete
  have hkey := Aegis.IsPrefixString.Dev.outer_complete s words (Slice.len s) hns hwbits hwordbits
    words.val.length 0#usize 0#usize false
    (by rw [hz]; ring)
    (by omega)
    (by omega)
    (by
      show s.val = s.val.take (0#usize).val
        ++ Aegis.IsPrefixString.Dev.suffixFlatten words (0#usize).val
      rw [hz, List.take_zero, hsfeq, List.nil_append])
    (by
      show (0#usize).val
          + (Aegis.IsPrefixString.Dev.suffixFlatten words (0#usize).val).length
          = (Slice.len s).val
      rw [hz, hsfeq, hns, zero_add,
        Aegis.IsPrefixString.Dev.slice_length_eq])
  -- conclude
  refine ⟨true, ?_, rfl⟩
  exact hkey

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
  sorry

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
