import Aegis.IsPrefixString.Code.Funs

/-
Proof of `spec_4` (check-if-string-is-a-prefix-of-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsPrefixString.PrefixStringHelpers

/-!
# Helper lemmas for `Aegis.IsPrefixString.is_prefix_string`

These develop the semantic characterization of the nested-loop definition used to
prove the length bounds (`spec_4`).
-/

set_option linter.deprecated false

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.IsPrefixString

namespace AegisSpec.IsPrefixString

/-- `tryMkOpt` overflows to `some` when the bound check passes. -/
theorem tryMkOpt_eq_some (x : Nat) (h : x < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.tryMkOpt UScalarTy.Usize x
      = some (UScalar.ofNatCore x h) := by
  unfold UScalar.tryMkOpt UScalar.check_bounds
  rw [dif_pos (by rw [decide_eq_true_eq]; exact h)]

/-- The monadic successor of a `Usize` has the expected value. -/
theorem succ_eq (pos : Std.Usize) (hb : pos.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (pos + 1#usize : Result Std.Usize)
      = ok (UScalar.ofNatCore (pos.val + 1) hb) := by
  show (pos + 1#usize : Result Std.Usize)
      = ok (UScalar.ofNatCore (pos.val + 1) hb)
  show @HAdd.hAdd Std.Usize _ _ (@instHAddUScalarResult UScalarTy.Usize) pos (1#usize)
      = ok (UScalar.ofNatCore (pos.val + 1) hb)
  show UScalar.add pos (1#usize)
      = ok (UScalar.ofNatCore (pos.val + 1) hb)
  show UScalar.tryMk UScalarTy.Usize (pos.val + (1#usize).val)
      = ok (UScalar.ofNatCore (pos.val + 1) hb)
  show Result.ofOption (UScalar.tryMkOpt UScalarTy.Usize (pos.val + (1#usize).val)) _
      = ok (UScalar.ofNatCore (pos.val + 1) hb)
  have hval : (1#usize : Std.Usize).val = 1 := rfl
  rw [hval, tryMkOpt_eq_some _ hb]
  rfl

/-- The platform word size gives a huge bound. -/
theorem big_two_pow : (1001 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [h1]
  have h32 : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  have h2 : (2:ℕ) ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by norm_num) h32
  have : (1001:ℕ) < 2 ^ 32 := by norm_num
  omega

-- bridges for index_usize on slices
theorem idx_in {α} (s : Slice α) (pos : Std.Usize) (h : pos.val < s.val.length) :
    Slice.index_usize s pos = ok (s.val[pos.val]) := by
  unfold Aeneas.Std.Slice.index_usize
  rw [show s[pos]? = s.val[pos.val]? from rfl, List.getElem?_eq_getElem h]

theorem idx_out {α} (s : Slice α) (pos : Std.Usize) (h : ¬ pos.val < s.val.length) :
    Slice.index_usize s pos = fail Error.arrayOutOfBounds := by
  unfold Aeneas.Std.Slice.index_usize
  have hnone : s.val[pos.val]? = none := by
    rw [List.getElem?_eq_none_iff]; omega
  rw [show s[pos]? = s.val[pos.val]? from rfl, hnone]

theorem vecidx_in (w : alloc.vec.Vec Std.U8) (j : Std.Usize) (h : j.val < w.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w j
      = ok (w.val[j.val]) := by
  show w.slice.index_usize j = _
  unfold Aeneas.Std.Slice.index_usize
  rw [show w.slice[j]? = w.val[j.val]? from rfl, List.getElem?_eq_getElem h]

theorem vecidx_out (w : alloc.vec.Vec Std.U8) (j : Std.Usize) (h : ¬ j.val < w.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w j
      = fail Error.arrayOutOfBounds := by
  show w.slice.index_usize j = _
  unfold Aeneas.Std.Slice.index_usize
  have hnone : w.val[j.val]? = none := by
    rw [List.getElem?_eq_none_iff]; omega
  rw [show w.slice[j]? = w.val[j.val]? from rfl, hnone]

/-- Abstract inner computation on lists. -/
def innerMatch (s w : List U8) (n : Nat) : Nat → Nat → Bool → Nat × Bool
  | pos, j, mismatch =>
    if mismatch then (pos, true)
    else if j ≥ w.length then (pos, false)
    else if pos ≥ n then (pos, true)
    else if s.getD pos (Std.U8.ofNat 0) ≠ w.getD j (Std.U8.ofNat 0) then (pos, true)
    else match innerMatch s w n (pos+1) (j+1) mismatch with
          | (p, f) => (p, f)
  decreasing_by omega

/-- Inner-loop correctness: the Aeneas inner loop computes `innerMatch`. -/
theorem inner_correct (s : Slice Std.U8) (n : Std.Usize)
    (w : alloc.vec.Vec Std.U8) (wlen : Std.Usize) (hwlen : wlen.val = w.val.length)
    (hn : n.val = s.val.length) (hbig : n.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hwbig : wlen.val < 2 ^ UScalarTy.Usize.numBits) :
    ∀ (pos j : Std.Usize) (mismatch : Bool),
      j.val ≤ wlen.val → pos.val ≤ n.val →
      ∃ (r : Std.Usize) (f : Bool),
        r.val = (innerMatch s.val w.val n.val pos.val j.val mismatch).1 ∧
        f = (innerMatch s.val w.val n.val pos.val j.val mismatch).2 ∧
        r.val ≤ n.val ∧
        is_prefix_string_loop0_loop0 s n pos w wlen j mismatch = ok (r, f) := by
  intro pos j mismatch hle hpn0
  induction hm : (wlen.val - j.val) using Nat.strong_induction_on
    generalizing pos j mismatch with
  | _ m IH =>
    subst hm
    have hstep := Aeneas.Std.loop.eq_def
      (fun (pos1, j1, mismatch1) => is_prefix_string_loop0_loop0.body s n w wlen pos1 j1 mismatch1)
      (pos, j, mismatch)
    rw [show is_prefix_string_loop0_loop0 s n pos w wlen j mismatch
          = loop (fun (pos1, j1, mismatch1) =>
              is_prefix_string_loop0_loop0.body s n w wlen pos1 j1 mismatch1)
              (pos, j, mismatch) from rfl, hstep]
    unfold is_prefix_string_loop0_loop0.body
    simp only []
    by_cases hjw : j < wlen
    · rw [if_pos hjw]
      by_cases hm : mismatch
      · -- mismatch at start: terminates (pos, true)
        rw [if_pos hm]
        refine ⟨pos, true, ?_, ?_, ?_, ?_⟩
        · show pos.val = (innerMatch s.val w.val n.val pos.val j.val mismatch).1
          rw [innerMatch]; simp only [if_pos hm]
        · show true = (innerMatch s.val w.val n.val pos.val j.val mismatch).2
          rw [innerMatch]; simp only [if_pos hm]
        · exact hpn0
        · subst hm; simp
      · rw [if_neg hm]
        have hjw' : j.val < wlen.val := hjw
        by_cases hpn : n ≤ pos
        · -- pos ≥ n: terminates (pos, true)
          rw [if_pos hpn]
          have hjn : ¬ w.val.length ≤ j.val := by omega
          refine ⟨pos, true, ?_, ?_, ?_, ?_⟩
          · show pos.val = (innerMatch s.val w.val n.val pos.val j.val mismatch).1
            rw [innerMatch, if_neg hm, if_neg hjn, if_pos (show (pos.val ≥ n.val) from hpn)]
          · show true = (innerMatch s.val w.val n.val pos.val j.val mismatch).2
            rw [innerMatch, if_neg hm, if_neg hjn, if_pos (show (pos.val ≥ n.val) from hpn)]
          · exact hpn0
          · simp only [bind_ok]
            rw [Aeneas.Std.loop.eq_def]
            simp [hm]
        · -- pos < n: compare bytes
          rw [if_neg hpn]
          have hj_lt : j.val < w.val.length := lt_of_lt_of_eq hjw' hwlen
          have hjwN : ¬ j.val ≥ w.val.length := by rw [← hwlen]; omega
          have hposnU : pos < n := lt_of_not_ge hpn
          have hposn : pos.val < n.val := by exact_mod_cast hposnU
          have hpos_lt : pos.val < s.val.length := by rw [← hn]; omega
          have hi1 := idx_in s pos hpos_lt
          have hi2 := vecidx_in w j hj_lt
          by_cases hbyte : s.val[pos.val] = w.val[j.val]
          · -- bytes equal: recurse
            -- bounds for the successor positions
            have hbpos : pos.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
              have := UScalar.hmax pos; omega
            have hbj : j.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
              omega
            -- the monadic successors reduce to concrete Uvalues
            have hpe := succ_eq pos hbpos
            have hje := succ_eq j hbj
            -- abbreviations for the successor Usize values
            set p' : Std.Usize := UScalar.ofNatCore (pos.val + 1) hbpos with hp'
            set j' : Std.Usize := UScalar.ofNatCore (j.val + 1) hbj with hj'
            have hp'val : p'.val = pos.val + 1 := rfl
            have hj'val : j'.val = j.val + 1 := rfl
            -- apply the induction hypothesis at (p', j', mismatch)
            have hp'n : p'.val ≤ n.val := by rw [hp'val]; omega
            have hj'le : j'.val ≤ wlen.val := by rw [hj'val]; omega
            have hlt : wlen.val - j'.val < wlen.val - j.val := by
              rw [hj'val]; omega
            obtain ⟨r, f, hr, hf, hrn, heq⟩ :=
              IH (wlen.val - j'.val) hlt p' j' mismatch hj'le hp'n rfl
            -- innerMatch at (pos,j) recurses to innerMatch at (p',j').
            have key : innerMatch s.val w.val n.val pos.val j.val mismatch
                = innerMatch s.val w.val n.val p'.val j'.val mismatch := by
              conv_lhs => rw [innerMatch]
              rw [if_neg hm, if_neg (show ¬ j.val ≥ w.val.length by omega),
                if_neg (show ¬ pos.val ≥ n.val by omega),
                if_neg (show ¬ (s.val.getD pos.val (Std.U8.ofNat 0)
                    ≠ w.val.getD j.val (Std.U8.ofNat 0)) from by
                    simp only [not_not, List.getD_eq_getElem _ _ hpos_lt,
                      List.getD_eq_getElem _ _ hj_lt]; exact hbyte)]
              rw [hp'val, hj'val]
            refine ⟨r, f, ?_, ?_, ?_, ?_⟩
            · rw [hr, key]
            · rw [hf, key]
            · exact hrn
            · -- reduce the body at (pos,j) one step to the loop at (p',j',mismatch)
              simp only [if_neg hm, if_neg hpn, hi1, hi2,
                if_neg (show ¬ (s.val[pos.val] != w.val[j.val]) from by simp [hbyte]),
                bind_ok, hpe, hje]
              exact heq
          · -- byte mismatch: terminates (pos, true)
            have hpnN : ¬ pos.val ≥ n.val := by omega
            have hjge : ¬ j.val ≥ w.val.length := by rw [← hwlen]; omega
            simp only [if_neg hm, if_neg hpn, hi1, hi2]
            have hne : (s.val[pos.val] != w.val[j.val]) = true := by simp [hbyte]
            simp only [hne, if_true, bind_ok]
            refine ⟨pos, true, ?_, ?_, ?_, ?_⟩
            · rw [innerMatch]
              rw [if_neg hm, if_neg hjge, if_neg hpnN,
                if_pos (show s.val.getD pos.val (Std.U8.ofNat 0)
                    ≠ w.val.getD j.val (Std.U8.ofNat 0) from by
                    simp only [List.getD_eq_getElem _ _ hpos_lt,
                      List.getD_eq_getElem _ _ hj_lt]; exact hbyte)]
            · rw [innerMatch]
              rw [if_neg hm, if_neg hjge, if_neg hpnN,
                if_pos (show s.val.getD pos.val (Std.U8.ofNat 0)
                    ≠ w.val.getD j.val (Std.U8.ofNat 0) from by
                    simp only [List.getD_eq_getElem _ _ hpos_lt,
                      List.getD_eq_getElem _ _ hj_lt]; exact hbyte)]
            · exact hpn0
            · rw [Aeneas.Std.loop.eq_def]
              simp
    · -- j ≥ wlen: terminates (pos, mismatch)
      have hjwN : j.val ≥ w.val.length := by
        rw [← hwlen]
        have : ¬ j.val < wlen.val := fun h => hjw (by exact h)
        omega
      simp only [if_neg hjw]
      refine ⟨pos, mismatch, ?_, ?_, ?_, ?_⟩
      · show pos.val = (innerMatch s.val w.val n.val pos.val j.val mismatch).1
        rw [innerMatch]
        by_cases hm : mismatch
        · rw [if_pos hm]
        · rw [if_neg hm, if_pos hjwN]
      · show mismatch = (innerMatch s.val w.val n.val pos.val j.val mismatch).2
        rw [innerMatch]
        by_cases hm : mismatch
        · rw [if_pos hm]; exact hm
        · rw [if_neg hm, if_pos hjwN]; exact Bool.eq_false_iff.mpr hm
      · exact hpn0
      · simp only [bind_ok]

/-- If `innerMatch` finishes without a mismatch (and the starting position is
    within the buffer), it advances `pos` by the number of bytes it still had to
    match (`w.length - j`), and the final position stays `≤ n`. -/
theorem innerMatch_val_of_false (s w : List U8) (n : Nat) :
    ∀ (m : Nat) (pos j : Nat) (mismatch : Bool), w.length - j ≤ m → pos ≤ n →
      (innerMatch s w n pos j mismatch).2 = false →
      (innerMatch s w n pos j mismatch).1 = pos + (w.length - j) ∧
        pos + (w.length - j) ≤ n := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro pos j mismatch hme hpn hfalse
    rw [innerMatch] at hfalse ⊢
    by_cases hm : mismatch
    · rw [if_pos hm] at hfalse; exact absurd hfalse (by simp)
    · rw [if_neg hm] at hfalse ⊢
      by_cases hjw : j ≥ w.length
      · rw [if_pos hjw] at hfalse ⊢; constructor <;> omega
      · rw [if_neg hjw] at hfalse ⊢
        by_cases hpn' : pos ≥ n
        · rw [if_pos hpn'] at hfalse; exact absurd hfalse (by simp)
        · rw [if_neg hpn'] at hfalse ⊢
          by_cases hbyte : s.getD pos (Std.U8.ofNat 0) ≠ w.getD j (Std.U8.ofNat 0)
          · rw [if_pos hbyte] at hfalse; exact absurd hfalse (by simp)
          · rw [if_neg hbyte] at hfalse ⊢
            -- recurse at (pos+1, j+1)
            have hjr : w.length - (j + 1) < m := by omega
            have hrec : (innerMatch s w n (pos + 1) (j + 1) mismatch).2 = false := by
              simpa using hfalse
            have hpos1 : pos + 1 ≤ n := by omega
            have hval := IH (w.length - (j + 1)) hjr (pos + 1) (j + 1) mismatch
              (le_refl _) hpos1 hrec
            simp only [hval]
            constructor <;> omega

/-- `Slice.len s` as a `Nat` equals the length of the underlying list. -/
theorem slice_len_val (s : Slice Std.U8) : (Slice.len s).val = s.val.length := by
  rfl

/-- `alloc.vec.Vec.len w` as a `Nat` equals the length of the underlying list. -/
theorem vec_len_val (w : alloc.vec.Vec Std.U8) :
    (alloc.vec.Vec.len w).val = w.val.length := by
  rfl

/-- Length of the concatenation of the first `k` words. -/
def prefixSumLen (words : Slice (alloc.vec.Vec Std.U8)) (k : Nat) : Nat :=
  ((words.val.take k).map (fun w => w.val.length)).sum

/-- `prefixSumLen words (i+1) = prefixSumLen words i + len(words[i])` for `i < length`. -/
theorem prefixSumLen_succ (words : Slice (alloc.vec.Vec Std.U8)) (i : Nat)
    (hi : i < words.val.length) :
    prefixSumLen words (i + 1) = prefixSumLen words i + (words.val[i]).val.length := by
  unfold prefixSumLen
  rw [List.take_succ, List.map_append, List.sum_append]
  congr 1
  rw [List.getElem?_eq_getElem hi]
  simp

/-- `prefixSumLen words 0 = 0`. -/
theorem prefixSumLen_zero (words : Slice (alloc.vec.Vec Std.U8)) :
    prefixSumLen words 0 = 0 := by
  unfold prefixSumLen
  simp

/-- `prefixSumLen words 1 = len(words[0])` when there is at least one word. -/
theorem prefixSumLen_one (words : Slice (alloc.vec.Vec Std.U8))
    (h0 : 0 < words.val.length) :
    prefixSumLen words 1 = (words.val[0]).val.length := by
  unfold prefixSumLen
  have hne : words.val ≠ [] := List.ne_nil_of_length_pos h0
  rw [List.take_one, List.head?_eq_head hne]
  simp [List.head_eq_getElem]

/-- Monotonicity: `prefixSumLen words i ≤ prefixSumLen words j` for `i ≤ j`. -/
theorem prefixSumLen_le (words : Slice (alloc.vec.Vec Std.U8)) {i j : Nat} (h : i ≤ j) :
    prefixSumLen words i ≤ prefixSumLen words j := by
  unfold prefixSumLen
  have hsub : (words.val.take i).Sublist (words.val.take j) :=
    (List.take_prefix_take_left h).sublist
  have hsub' : ((words.val.take i).map (fun w => w.val.length)).Sublist
      ((words.val.take j).map (fun w => w.val.length)) := hsub.map _
  exact hsub'.sum_le_sum (by intro a _; exact Nat.zero_le a)

/-- Characterisation of the outer loop: if it terminates with `true`, then some
    non-empty prefix of `words` concatenates to a string of length `n.val`.

We track states at the start of a lap.  `c` is the number of words already
matched; at a lap start with `finished = false` we have `c = i.val`, and with
`finished = true` we have `c = i.val + 1` (the word at index `i.val` was just
fully matched, filling the buffer to `n`). -/
theorem outer_forward (s : Slice Std.U8) (words : Slice (alloc.vec.Vec Std.U8))
    (n : Std.Usize) (hn : n.val = s.val.length)
    (hbig : n.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hwordbig : ∀ i (hi : i < words.val.length), (words.val[i]).val.length < 2 ^ UScalarTy.Usize.numBits)
    (hlen : 1 ≤ words.val.length)
    (hlen_hi : words.val.length < 2 ^ UScalarTy.Usize.numBits)
    (hwordlen1 : ∀ i (hi : i < words.val.length), 1 ≤ (words.val[i]).val.length) :
    ∀ (pos i : Std.Usize) (result finished : Bool) (c : Nat),
      pos.val = prefixSumLen words c → c ≤ i.val →
      (finished = false → c = i.val) →
      (finished = true → c = i.val + 1 ∧ result = true ∧ pos.val = n) →
      result = false →
      pos.val ≤ n.val →
      is_prefix_string_loop0 s words n pos i result finished = ok true →
      ∃ k, 1 ≤ k ∧ k ≤ words.val.length ∧ s.val.length = prefixSumLen words k := by
  intro pos i result finished c hipos hcle hfin_eq hfinT_eq hresF hposn hres
  induction hmeas : (n.val - pos.val) using Nat.strong_induction_on
    generalizing pos i result finished c with
  | _ m IH =>
    -- one lap of the outer loop
    have hstep := Aeneas.Std.loop.eq_def
      (fun (p, ii, r, fin) => is_prefix_string_loop0.body s words n p ii r fin)
      (pos, i, result, finished)
    rw [show is_prefix_string_loop0 s words n pos i result finished
          = loop (fun (p, ii, r, fin) =>
              is_prefix_string_loop0.body s words n p ii r fin)
              (pos, i, result, finished) from rfl, hstep] at hres
    unfold is_prefix_string_loop0.body at hres
    dsimp only at hres
    by_cases hiw : i.val < words.val.length
    · -- i < length
      have hiw' : i < Slice.len words := hiw
      rw [if_pos hiw'] at hres
      by_cases hfinT : finished = true
      · -- finished at lap start: body returns `done result`, loop terminates.
        rw [if_pos hfinT] at hres
        simp only [bind_ok] at hres
        have hrt : result = true := by simpa using hres
        obtain ⟨hc, hr, hpn⟩ := hfinT_eq hfinT
        refine ⟨i.val + 1, by omega, by omega, ?_⟩
        rw [← hn]
        rw [hc] at hipos
        rw [hpn] at hipos
        -- hipos : n.val = prefixSumLen words (i.val+1)
        omega
      · -- finished = false: run the inner loop on word `i`.
        rw [if_neg hfinT] at hres
        rw [idx_in words i hiw] at hres
        simp only [bind_ok] at hres
        have hwlen_eq : (alloc.vec.Vec.len (words.val[i.val])).val = (words.val[i.val]).val.length :=
          vec_len_val _
        have hzero : (0#usize : Std.Usize).val = 0 := rfl
        have hjle : (0#usize : Std.Usize).val ≤ (alloc.vec.Vec.len (words.val[i.val])).val := by
          rw [hwlen_eq, hzero]; exact Nat.zero_le _
        obtain ⟨r, f, hrval, hfval, hrn_bound, hinner⟩ :=
          inner_correct s n (words.val[i.val]) (alloc.vec.Vec.len (words.val[i.val])) hwlen_eq hn hbig
            (hwordbig i.val hiw) pos (0#usize) false hjle hposn
        rw [show is_prefix_string_loop0_loop0 s n pos (words.val[i.val])
              (alloc.vec.Vec.len (words.val[i.val])) (0#usize) false = ok (r, f) from hinner] at hres
        by_cases hf : f = true
        · -- f = true: inner mismatch; next state (r, i, result, true) terminates.
          subst hf
          -- Reduce the inner do-block to the concrete `ok (cont (r, i, result, true))`.
          have hbody : (do
              let (pos1, mismatch) ← ok ((r, true) : (Std.Usize × Bool))
              if mismatch = true then ok (cont (pos1, i, result, true))
              else
                if pos1 = n then ok (cont (pos1, i, true, true))
                else do
                  let i2 ← i + 1#usize
                  ok (cont (pos1, i2, result, finished)))
              = (ok (cont (r, i, result, true)) :
                  Result (ControlFlow (Std.Usize × Std.Usize × Bool × Bool) Bool)) := by
            simp only [bind_ok]
            rfl
          rw [hbody] at hres
          simp only [bind_ok] at hres
          -- hres : loop (fun x => BODY) (r,i,result,true) = ok true
          -- one step of this loop: finished = true ⇒ `done result`, so the loop = ok result.
          have hloop : loop
              (fun x =>
                if x.2.1 < words.len then
                  if x.2.2.2 = true then ok (done x.2.2.1)
                  else do
                    let w ← words.index_usize x.2.1
                    let (pos1, mismatch) ← is_prefix_string_loop0_loop0 s n x.1 w w.len 0#usize false
                    if mismatch = true then ok (cont (pos1, x.2.1, x.2.2.1, true))
                    else
                      if pos1 = n then ok (cont (pos1, x.2.1, true, true))
                      else do
                        let i2 ← x.2.1 + 1#usize
                        ok (cont (pos1, i2, x.2.2.1, x.2.2.2))
                  else ok (done x.2.2.1))
              (r, i, result, true) = ok result := by
            rw [Aeneas.Std.loop.eq_def]
            dsimp only
            rw [if_pos hiw', if_pos (rfl : (true : Bool) = true)]
            simp only [bind_ok]
          rw [hloop, hresF] at hres
          exact absurd hres (by simp)
        · -- f = false: word i matched without mismatch.
          have hf' : f = false := Bool.eq_false_iff.mpr hf
          subst hf'
          have hwpos : r.val = pos.val + (words.val[i.val]).val.length := by
            have hf2 : (innerMatch s.val (words.val[i.val]).val n.val pos.val
                ((0#usize : Std.Usize).val) false).2 = false := by
              simpa using hfval.symm
            obtain ⟨hr1, hbound⟩ := innerMatch_val_of_false s.val (words.val[i.val]).val
              n.val ((words.val[i.val]).val.length) pos.val ((0#usize : Std.Usize).val) false
              (le_refl _) hposn hf2
            have hz : ((0#usize : Std.Usize)).val = 0 := rfl
            have hgoal : r.val = pos.val + ((words.val[i.val]).val.length - ((0#usize : Std.Usize)).val) := by
              rw [hrval, hr1]
            rw [hgoal, hz]; omega
          have hwlen_ge : 1 ≤ (words.val[i.val]).val.length := hwordlen1 i.val hiw
          have hi_ub : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
            have hi := UScalar.hmax i
            omega
          set i1 : Std.Usize := UScalar.ofNatCore (i.val + 1) hi_ub with hi1def
          have hi_val : i1.val = i.val + 1 := rfl
          have hsucc_i1 : (i + 1#usize : Result Std.Usize) = ok i1 := by
            rw [hi1def]; exact succ_eq i hi_ub
          have hfinFalse : finished = false := Bool.eq_false_iff.mpr hfinT
          have hcle_i : c = i.val := hfin_eq hfinFalse
          have hr_pos : r.val = prefixSumLen words (i.val + 1) := by
            have hsucc : prefixSumLen words (i.val + 1)
                = prefixSumLen words i.val + (words.val[i.val]).val.length :=
              prefixSumLen_succ words i.val hiw
            have hipos' : pos.val = prefixSumLen words i.val := by rw [hcle_i] at hipos; exact hipos
            rw [hsucc, hwpos, hipos']
          by_cases hrn : r.val = n.val
          · -- pos1 = n: next state (r, i, true, true), finished=true, terminates with done.
            have hrnU : r = n := UScalar.val_eq_imp_iff.mpr hrn
            -- reduce hres one step: the outer body computes cont (r,i,true,true),
            -- then the loop at (r,i,true,true) terminates with done true.
            -- Reduce the inner do-block BODY to the concrete `ok (cont (r,i,true,true))`.
            have hbody : (do
                let (pos1, mismatch) ← ok ((r, false) : (Std.Usize × Bool))
                if mismatch = true then ok (cont (pos1, i, result, true))
                else
                  if pos1 = n then ok (cont (pos1, i, true, true))
                  else do
                    let i2 ← i + 1#usize
                    ok (cont (pos1, i2, result, finished)))
                = (ok (cont (r, i, true, true)) :
                    Result (ControlFlow (Std.Usize × Std.Usize × Bool × Bool) Bool)) := by
              simp only [bind_ok, hrnU]
              show (if (false : Bool) = true then ok (cont (n, i, result, true))
                  else if n = n then ok (cont (n, i, true, true))
                  else do let i2 ← i + 1#usize; ok (cont (n, i2, result, finished)))
                  = ok (cont (n, i, true, true))
              rw [if_neg (show ¬ (false = true) from by simp), if_pos (rfl : n = n)]
            rw [hbody] at hres
            simp only [bind_ok] at hres
            -- hres : loop (outer) (r,i,true,true) = ok true ; step it once.
            rw [Aeneas.Std.loop.eq_def] at hres
            dsimp only at hres
            rw [if_pos hiw', if_pos (show (true : Bool) = true from rfl)] at hres
            simp only [bind_ok] at hres
            -- hres : ok true = ok true
            refine ⟨i.val + 1, by omega, by omega, ?_⟩
            rw [← hn, ← hrn, hr_pos]
          · -- pos1 ≠ n: recurse at (pos1, i+1, result, finished=false), c = i.val+1.
            have hrnU : ¬ r = n := by
              intro h; apply hrn; rw [h]
            -- reduce hres one step: the outer body computes cont (r,i1,result,finished),
            -- then the loop continues at (r,i1,result,finished).
            -- Reduce the inner do-block BODY to the concrete `ok (cont (r,i1,result,finished))`.
            have hbody : (do
                let (pos1, mismatch) ← ok ((r, false) : (Std.Usize × Bool))
                if mismatch = true then ok (cont (pos1, i, result, true))
                else
                  if pos1 = n then ok (cont (pos1, i, true, true))
                  else do
                    let i2 ← i + 1#usize
                    ok (cont (pos1, i2, result, finished)))
                = (ok (cont (r, i1, result, finished)) :
                    Result (ControlFlow (Std.Usize × Std.Usize × Bool × Bool) Bool)) := by
              simp only [bind_ok]
              show (if (false : Bool) = true then ok (cont (r, i, result, true))
                  else if r = n then ok (cont (r, i, true, true))
                  else do let i2 ← i + 1#usize; ok (cont (r, i2, result, finished)))
                  = ok (cont (r, i1, result, finished))
              rw [if_neg (show ¬ (false = true) from by simp), if_neg hrnU, hsucc_i1]
              simp only [bind_ok]
            rw [hbody] at hres
            simp only [bind_ok] at hres
            -- hres : loop body (r,i1,result,finished) = ok true
            have hmeasure : n.val - r.val < m := by
              omega
            refine IH (n.val - r.val) hmeasure r i1 result finished (i.val + 1)
              (show r.val = prefixSumLen words (i.val + 1) from hr_pos)
              (by rw [hi_val])
              (fun _ => by omega)
              (by intro h; exact absurd h hfinT)
              hresF
              (show r.val ≤ n.val from hrn_bound)
              hres rfl
    · -- i ≥ length: no more words; body returns done result.
      rw [if_neg (show ¬ i < Slice.len words by
        intro h; exact hiw h)] at hres
      simp only [bind_ok] at hres
      -- hres : ok result = ok true, so result = true; contradicts result = false.
      have hrt : result = true := by simpa using hres
      rw [hresF] at hrt
      exact absurd hrt (by simp)

end AegisSpec.IsPrefixString

end -- Aegis.IsPrefixString.PrefixStringHelpers

/-!
# Specifications of `Aegis.IsPrefixString.is_prefix_string`

LeetCode problem `check-if-string-is-a-prefix-of-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.IsPrefixString (is_prefix_string)
open Aegis.IsPrefixString (is_prefix_string_loop0)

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
  have hz : (0#usize : Std.Usize).val = 0 := rfl
  have hbp : (1001 : Nat) < 2 ^ UScalarTy.Usize.numBits := big_two_pow
  have hres' : is_prefix_string_loop0 s words (Slice.len s) 0#usize 0#usize false false
      = ok true := hres
  have hbig : (Slice.len s).val + 1 < 2 ^ UScalarTy.Usize.numBits := by
    rw [slice_len_val s]; omega
  have hwordbig : ∀ i (hi : i < words.val.length),
      (words.val[i]).val.length < 2 ^ UScalarTy.Usize.numBits := by
    intro i hi
    have := (hword_len_bounds i hi).2
    omega
  have hlen_hi : words.val.length < 2 ^ UScalarTy.Usize.numBits := by omega
  have hwordlen1 : ∀ i (hi : i < words.val.length),
      1 ≤ (words.val[i]).val.length := fun i hi => (hword_len_bounds i hi).1
  obtain ⟨k, hk1, hk2, hklen⟩ :=
    outer_forward s words (Slice.len s) (slice_len_val s) hbig hwordbig
      hwords_len_lo hlen_hi hwordlen1 0#usize 0#usize false false 0
      (by rw [hz, prefixSumLen_zero words]) (Nat.zero_le _)
      (fun _ => rfl) (fun h => absurd h (by decide)) rfl (Nat.zero_le _) hres'
  constructor
  · -- lower bound
    have h1 : prefixSumLen words 1 = (words.val[0]).val.length :=
      prefixSumLen_one words hwords_len_lo
    have hle : prefixSumLen words 1 ≤ prefixSumLen words k := prefixSumLen_le words hk1
    rw [h1, ← hklen] at hle
    exact hle
  · -- upper bound
    have hle : prefixSumLen words k ≤ prefixSumLen words words.val.length :=
      prefixSumLen_le words hk2
    rw [← hklen] at hle
    exact hle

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
