import Aegis.IsPrefixString.Code.Funs

/-
Proof of `spec_14` (check-if-string-is-a-prefix-of-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsPrefixString.Correctness

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.IsPrefixString

namespace Aegis.IsPrefixString.Corner

theorem two_pow_numBits_big : (100 : ℕ) < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
  have h : UScalarTy.numBits UScalarTy.Usize = System.Platform.numBits := by rfl
  rw [h]
  have hb := System.Platform.le_numBits
  calc (100 : ℕ) < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hb

theorem slice_index {α : Type} (s : Slice α) (pos : Std.Usize) (h : pos.val < s.val.length) :
    Slice.index_usize s pos = ok (s.val[pos.val]) := by
  unfold Slice.index_usize
  rcases hres : s[pos]? with _ | x
  · exfalso
    have : s.val[pos.val]? = some (s.val[pos.val]) := List.getElem?_eq_getElem h
    rw [show s.val[pos.val]? = s[pos]? from rfl] at this
    rw [hres] at this
    exact absurd this (by simp)
  · simp only []
    congr 1
    exact ((List.getElem_eq_iff h).mpr hres).symm

theorem vec_index (w : alloc.vec.Vec Std.U8) (j : Std.Usize) (h : j.val < w.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w j =
      ok (w.val[j.val]) := by
  simp only [alloc.vec.Vec.index]
  exact slice_index w.slice j h

/-- The successor of a `Std.Usize` in terms of its val. -/
theorem uscalar_succ (pos : Std.Usize)
    (hbig : pos.val + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize) :
    (pos + 1#usize : Result (Std.Usize)) = ok ⟨pos.val + 1, hbig⟩ := by
  show UScalar.add pos (1#usize) = _
  unfold UScalar.add
  simp only [UScalar.tryMk, UScalar.tryMkOpt]
  rw [dif_pos]
  · rfl
  · show UScalar.check_bounds UScalarTy.Usize (pos.val + (1#usize).val) = true
    unfold UScalar.check_bounds
    rw [decide_eq_true_eq]
    have h1 : (1#usize : Std.UScalar UScalarTy.Usize).val = 1 := rfl
    rw [h1]
    exact hbig

theorem inner_correct (s : Slice Std.U8) (n : Std.Usize) (w : alloc.vec.Vec Std.U8)
    (wlen : Std.Usize) :
    ∀ (k : Nat) (pos j : Std.Usize) (mismatch : Bool),
      j.val + k = wlen.val → mismatch = false →
      (∀ t, t < k → s.val.getD (pos.val + t) default = w.val.getD (j.val + t) default) →
      pos.val + k ≤ n.val → pos.val + k ≤ s.val.length →
      j.val + k ≤ w.val.length →
      ∃ p : Std.Usize, p.val = pos.val + k ∧
        is_prefix_string_loop0_loop0 s n pos w wlen j mismatch = ok (p, false) := by
  intro k
  induction k with
  | zero =>
    intro pos j mismatch hjm hm hmatch hposn hslen hwlen
    have hjw : ¬ (j < wlen) := by
      intro hlt
      have h2 : j.val < wlen.val := hlt
      omega
    refine ⟨⟨pos.val + 0, ?_⟩, rfl, ?_⟩
    · have hn : n.val < 2 ^ UScalarTy.numBits UScalarTy.Usize := UScalar.hmax n
      have : pos.val + 0 ≤ n.val := by simpa using hposn
      omega
    · show is_prefix_string_loop0_loop0 s n pos w wlen j mismatch = _
      unfold is_prefix_string_loop0_loop0 loop
      simp only [is_prefix_string_loop0_loop0.body, if_neg hjw]
      simp
      exact ⟨UScalar.val_eq_imp_iff.mpr rfl, hm⟩
  | succ m ih =>
    intro pos j mismatch hjm hm hmatch hposn hslen hwlen
    have hjw : j < wlen := by
      have h2 : j.val < wlen.val := by omega
      exact h2
    have hpn : ¬ (pos.val ≥ n.val) := by omega
    have hps : pos.val < s.val.length := by omega
    have hjwlen : j.val < w.val.length := by omega
    have hmatch0 : s.val[pos.val] = w.val[j.val] := by
      have h := hmatch 0 (by omega)
      simp only [Nat.add_zero] at h
      rw [List.getD_eq_getElem _ _ hps, List.getD_eq_getElem _ _ hjwlen] at h
      exact h
    -- bounds for the recursive call
    have hbig : pos.val + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
      have hn : n.val < 2 ^ UScalarTy.numBits UScalarTy.Usize := UScalar.hmax n
      omega
    refine ⟨⟨pos.val + (m + 1), ?_⟩, rfl, ?_⟩
    · have hn : n.val < 2 ^ UScalarTy.numBits UScalarTy.Usize := UScalar.hmax n
      omega
    · show is_prefix_string_loop0_loop0 s n pos w wlen j mismatch = _
      have hge : ¬ (pos ≥ n) := by
        intro hcon
        exact hpn hcon
      have hjbig : j.val + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
        have hn : wlen.val < 2 ^ UScalarTy.numBits UScalarTy.Usize := UScalar.hmax wlen
        omega
      -- Next-state values.
      set np : Std.Usize := ⟨pos.val + 1, hbig⟩ with hnp
      set nj : Std.Usize := ⟨j.val + 1, hjbig⟩ with hnj
      have hnpv : np.val = pos.val + 1 := rfl
      have hnjv : nj.val = j.val + 1 := rfl
      -- Bridge: the loop combinator with the body lambda is the function itself.
      have bridge : loop
            (fun x => is_prefix_string_loop0_loop0.body s n w wlen x.1 x.2.1 x.2.2)
            (np, nj, false)
          = is_prefix_string_loop0_loop0 s n np w wlen nj false := rfl
      -- One body step reduces to the recursive loop state.
      have step1 : is_prefix_string_loop0_loop0.body s n w wlen pos j mismatch
          = ok (cont (np, nj, false)) := by
        unfold is_prefix_string_loop0_loop0.body
        rw [slice_index s pos hps, vec_index w j hjwlen, hmatch0]
        simp only [if_pos hjw, hm, if_neg hge, Bool.false_eq_true, if_false]
        simp
        rw [show (pos + 1#usize : Result (Std.Usize)) = ok np from uscalar_succ pos hbig,
          show (j + 1#usize : Result (Std.Usize)) = ok nj from uscalar_succ j hjbig]
        simp
      -- Reduce one loop iteration to the recursive call.
      have iter : is_prefix_string_loop0_loop0 s n pos w wlen j mismatch
          = is_prefix_string_loop0_loop0 s n np w wlen nj false := by
        have hbridge : loop (fun x => is_prefix_string_loop0_loop0.body s n w wlen x.1 x.2.1 x.2.2)
              (np, nj, false) = is_prefix_string_loop0_loop0 s n np w wlen nj false := rfl
        have hstep : is_prefix_string_loop0_loop0 s n pos w wlen j mismatch
            = loop (fun x => is_prefix_string_loop0_loop0.body s n w wlen x.1 x.2.1 x.2.2)
                (np, nj, false) := by
          conv_lhs => unfold is_prefix_string_loop0_loop0 loop
          simp only [step1]
          simp
        rw [hstep, hbridge]
      rw [iter]
      obtain ⟨p, hpval, hpeq⟩ := ih np nj false (by rw [hnjv]; omega) rfl
        (by
          intro t ht
          have h := hmatch (t + 1) (by omega)
          rw [hnpv, hnjv]
          rw [show pos.val + 1 + t = pos.val + (t + 1) by ring,
            show j.val + 1 + t = j.val + (t + 1) by ring]
          exact h)
        (by rw [hnpv]; omega) (by rw [hnpv]; omega) (by rw [hnjv]; omega)
      rw [hpeq]
      have hpval' : p.val = pos.val + (m + 1) := by rw [hnpv] at hpval; omega
      have hpe : p = (⟨pos.val + (m + 1), by
          have hn : n.val < 2 ^ UScalarTy.numBits UScalarTy.Usize := UScalar.hmax n
          omega⟩ : Std.Usize) :=
        UScalar.val_eq_imp_iff.mpr hpval'
      rw [hpe]

/-- The byte of a flattened list at the offset separating the first `i` blocks from
    the rest equals the `t`-th byte of the `i`-th block. -/
theorem flatten_getD (L : List (List Std.U8)) (i t : Nat)
    (hi : i < L.length) (ht : t < L[i].length) :
    L.flatten.getD (((L.map List.length).take i).sum + t) default = L[i][t] := by
  set Si : Nat := ((L.map List.length).take i).sum with hSi
  set Si1 : Nat := ((L.map List.length).take (i + 1)).sum with hSi1
  -- Si1 = Si + length of block i.
  have hsplit : (L.map List.length).take (i + 1)
      = (L.map List.length).take i ++ [L[i].length] := by
    rw [List.take_add_one]
    congr 1
    rw [List.getElem?_eq_getElem (by simpa using hi)]
    simp
  have hSi1eq : Si1 = Si + L[i].length := by
    rw [hSi1, hsplit, List.sum_append]
    simp [hSi]
  -- The chunk from Si to Si1 is exactly block i.
  have hchunk : (L.flatten.take Si1).drop Si = L[i] :=
    List.drop_take_succ_flatten_eq_getElem L i hi
  -- Length of flatten.
  have hflen : L.flatten.length = (L.map List.length).sum := List.length_flatten
  -- Bounds.
  have hSi_le : Si ≤ L.flatten.length := by
    rw [hflen, hSi]
    have := List.sum_take_add_sum_drop (L.map List.length) i
    omega
  have ht_lt : Si + t < L.flatten.length := by
    have hle : Si1 ≤ (L.map List.length).sum := by
      rw [hSi1]
      have := List.sum_take_add_sum_drop (L.map List.length) (i + 1)
      omega
    rw [hSi1eq] at hle
    omega
  -- Convert getD to getElem.
  rw [List.getD_eq_getElem _ _ ht_lt]
  -- lengths
  have hdlen : (L.flatten.drop Si).length = L.flatten.length - Si := List.length_drop
  have hlen : Si1 - Si = L[i].length := by rw [hSi1eq]; omega
  -- t < length of the dropped list
  have ht_lt_drop : t < (L.flatten.drop Si).length := by
    rw [hdlen]; omega
  -- L.flatten[Si + t] = (L.flatten.drop Si)[t].
  rw [← List.getElem_drop (i := Si) (j := t)]
  -- (L.flatten.drop Si)[t] = L[i][t].
  have hchunk2 : L[i] = (L.flatten.drop Si).take (Si1 - Si) := by
    rw [← hchunk, List.drop_take]
  have hidx : t < ((L.flatten.drop Si).take (Si1 - Si)).length := by
    rw [List.length_take]
    have h1 : t < Si1 - Si := by rw [hlen]; exact ht
    omega
  have htake : ((L.flatten.drop Si).take (Si1 - Si))[t] = (L.flatten.drop Si)[t] :=
    List.getElem_take (j := Si1 - Si) (i := t) (h := hidx)
  exact ((List.getElem_of_eq hchunk2 ht).trans htake).symm

/-- If `s` equals the concatenation of the first `k` words, then the byte of `s` at the
    offset separating the first `i` words equals the `t`-th byte of word `i`. -/
theorem prefix_match (s : Slice Std.U8) (words : Slice (alloc.vec.Vec Std.U8))
    (k i t : Nat) (hiw : i < words.val.length) (hi : i < k)
    (ht : t < (words.val[i]).val.length)
    (heq : s.val = ((words.val.take k).map (fun w => w.val)).flatten) :
    s.val.getD (((((words.val.take k).map (fun w => w.val)).map List.length).take i).sum + t)
      default = (words.val[i]).val.getD t default := by
  set L : List (List Std.U8) := (words.val.take k).map (fun w => w.val) with hL
  have hsfl : s.val = L.flatten := heq
  have hik : i < (words.val.take k).length := by rw [List.length_take]; omega
  have hiL : i < L.length := by
    have hlen : L.length = (words.val.take k).length := by rw [hL, List.length_map]
    rw [hlen]; exact hik
  have hbase : (words.val.take k)[i]'hik = words.val[i]'hiw :=
    List.getElem_take (j := k) (i := i) (h := hik)
  have hLi : L[i]'hiL = words.val[i]'hiw := by
    show ((words.val.take k).map (fun w => w.val))[i]'(by rw [List.length_map]; exact hik)
        = words.val[i]'hiw
    rw [List.getElem_map, hbase]
  have htL : t < (L[i]'hiL).length := by rw [hLi]; exact ht
  have hfg := flatten_getD L i t hiL htL
  rw [List.getElem_of_eq hLi htL] at hfg
  rw [hsfl, List.getD_eq_getElem _ _ ht]
  exact hfg

/-- Partial-sum monotonicity: if `i < j` and every word between them has length ≥ 1,
    then the sum of lengths over the first `i` words is strictly less than over
    the first `j` words. -/
theorem sum_lens_lt (words : Slice (alloc.vec.Vec Std.U8))
    (hlen : ∀ j (hj : j < words.val.length), 1 ≤ (words.val[j]).val.length)
    (i j : Nat) (hij : i < j) (hj : j ≤ words.val.length) :
    ((words.val.take i).map (fun w => w.val.length)).sum
      < ((words.val.take j).map (fun w => w.val.length)).sum := by
  have hleni : (words.val.take i).length = i := by rw [List.length_take]; omega
  have hlenj : (words.val.take j).length = j := by rw [List.length_take]; omega
  have htaKE : words.val.take j = words.val.take i ++ (words.val.take j).drop i := by
    have heq : words.val.take i = List.take i (words.val.take j) := by
      rw [List.take_take, min_eq_left (le_of_lt hij)]
    have key : words.val.take i ++ (words.val.take j).drop i = words.val.take j := by
      rw [heq, List.take_append_drop i (words.val.take j)]
    exact key.symm
  
  have hsplit : (words.val.take j).map (fun w => w.val.length)
      = (words.val.take i).map (fun w => w.val.length)
        ++ ((words.val.take j).drop i).map (fun w => w.val.length) := by
    nth_rewrite 1 [htaKE]
    rw [List.map_append]
  rw [hsplit, List.sum_append]
  have hilt : i < (words.val.take j).length := by rw [List.length_take]; omega
  have hdcons : (words.val.take j).drop i
      = (words.val.take j)[i]'hilt :: (words.val.take j).drop (i + 1) :=
    List.drop_eq_getElem_cons hilt
  have hhead : (words.val.take j)[i]'hilt = words.val[i]'(by omega) :=
    List.getElem_take (j := j) (i := i) (h := hilt)
  have hpos : 0 < (((words.val.take j).drop i).map (fun w => w.val.length)).sum := by
    rw [hdcons, List.map_cons, List.sum_cons]
    have hpos1 : 1 ≤ ((words.val.take j)[i]'hilt).val.length := by
      rw [hhead]; exact hlen i (by omega)
    omega
  omega

/-- Offset alignment: the offset expression used by `prefix_match` equals the
    one used in the loop state. -/
theorem offset_align (words : Slice (alloc.vec.Vec Std.U8)) (k i : Nat) (hik : i ≤ k) :
    (((((words.val.take k).map (fun w => w.val)).map List.length).take i).sum)
      = (((words.val.take i).map (fun w => w.val.length)).sum) := by
  rw [List.map_map]
  conv_lhs => rw [← List.map_take]
  rw [List.take_take, min_eq_left hik]
  rfl

/-- Splitting the partial sum at `i+1`. -/
theorem sum_split (words : Slice (alloc.vec.Vec Std.U8)) (hlen : ∀ j (hj : j < words.val.length),
    1 ≤ (words.val[j]).val.length) (i : Nat) (hi : i < words.val.length) :
    ((words.val.take (i + 1)).map (fun w => w.val.length)).sum
      = ((words.val.take i).map (fun w => w.val.length)).sum + (words.val[i]).val.length := by
  rw [List.take_add_one, List.map_append, List.sum_append]
  congr 1
  rw [List.getElem?_eq_getElem hi]
  simp

theorem outer_correct_aux (s : Slice Std.U8) (words : Slice (alloc.vec.Vec Std.U8))
    (n : Std.Usize) (k : Nat)
    (hlen : ∀ j (hj : j < words.val.length), 1 ≤ (words.val[j]).val.length)
    (hkhi : words.val.length ≤ 100)
    (hk : k ≤ words.val.length)
    (hn : n.val = ((words.val.take k).map (fun w => w.val.length)).sum)
    (heq : s.val = ((words.val.take k).map (fun w => w.val)).flatten) :
    ∀ (d : Nat) (iU : Std.Usize) (pos : Std.Usize),
      k - iU.val = d → iU.val < k →
      pos.val = ((words.val.take iU.val).map (fun w => w.val.length)).sum →
      is_prefix_string_loop0 s words n pos iU false false = ok true := by
  -- Length of `s` equals the total length of the first `k` words.
  have hslength : s.val.length = n.val := by
    rw [hn, heq, List.length_flatten]
    congr 1
    rw [List.map_map]
    rfl
  intro d
  induction d with
  | zero =>
    intro iU pos hd hik hpos
    -- k - iU.val = 0 with iU.val < k is impossible.
    omega
  | succ m ih =>
    intro iU pos hd hik hpos
    -- Word being processed now.
    have hiUlen : iU.val < words.val.length := lt_of_lt_of_le hik hk
    set w : alloc.vec.Vec Std.U8 := words.val[iU.val] with hw
    set wlen : Std.Usize := alloc.vec.Vec.len w with hwlen_def
    have hwlen_pos : 0 < (words.val[iU.val]).val.length := hlen iU.val hiUlen
    have hwlen_eq : wlen.val = (words.val[iU.val]).val.length := rfl
    have hwlen_lt : wlen.val < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
      rw [hwlen_eq]; exact UScalar.hmax wlen
    -- prefix match hypothesis for every byte of word `iU.val`.
    have hmatch : ∀ t, t < (words.val[iU.val]).val.length →
        s.val.getD (pos.val + t) default = w.val.getD ((0#usize : Std.Usize).val + t) default := by
      intro t ht
      have h := prefix_match s words k iU.val t hiUlen hik ht heq
      rw [offset_align words k iU.val (le_of_lt hik)] at h
      rw [hpos, h, show ((0#usize : Std.Usize).val + t) = t from by simp]
    -- partial sum at iU+1
    have hsum_iU1 : ((words.val.take (iU.val + 1)).map (fun w => w.val.length)).sum
        = pos.val + (words.val[iU.val]).val.length := by
      rw [sum_split words hlen iU.val hiUlen, hpos]
    -- monotonicity facts
    have hle_n : ((words.val.take (iU.val + 1)).map (fun w => w.val.length)).sum ≤ n.val := by
      rw [hn]
      rcases Nat.lt_or_ge (iU.val + 1) k with hlt | hge
      · exact le_of_lt (sum_lens_lt words hlen (iU.val + 1) k hlt hk)
      · have : iU.val + 1 = k := by omega
        rw [this]
    have hle_s : ((words.val.take (iU.val + 1)).map (fun w => w.val.length)).sum ≤ s.val.length := by
      rw [hslength]; exact hle_n
    -- Apply inner_correct
    obtain ⟨pos1, hpos1val, hinner⟩ :=
      inner_correct s n w w.len (words.val[iU.val]).val.length pos (0#usize) false
        (by show (0#usize : Std.Usize).val + (words.val[iU.val]).val.length = wlen.val
            rw [hwlen_eq]; simp) rfl hmatch
        (show pos.val + (words.val[iU.val]).val.length ≤ n.val by
            rw [← hsum_iU1]; exact hle_n)
        (show pos.val + (words.val[iU.val]).val.length ≤ s.val.length by
            rw [← hsum_iU1]; exact hle_s)
        (by show (0#usize : Std.Usize).val + (words.val[iU.val]).val.length ≤ wlen.val
            rw [hwlen_eq]; simp)
    -- pos1.val = sum take (iU+1)
    have hpos1_sum : pos1.val = ((words.val.take (iU.val + 1)).map (fun w => w.val.length)).sum := by
      rw [hpos1val]; exact hsum_iU1.symm
    -- Reduce the outer loop body once, to the next loop state.
    have hidx : Slice.index_usize words iU = ok w := slice_index words iU hiUlen
    have hbig1 : iU.val + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
      have hbig := two_pow_numBits_big
      omega
    have hstep : is_prefix_string_loop0 s words n pos iU false false
        = if (pos1 = n)
            then is_prefix_string_loop0 s words n pos1 iU true true
            else is_prefix_string_loop0 s words n pos1 ⟨iU.val + 1, hbig1⟩ false false := by
      have hiU_lt : iU < words.len := hiUlen
      conv_lhs => unfold is_prefix_string_loop0 loop
      simp only [is_prefix_string_loop0.body, hiU_lt, if_true, Bool.false_eq_true, if_false]
      rw [hidx]
      -- Reduce the two nested `ok` binds and substitute `hinner`.
      simp [hinner]
      by_cases hcase : pos1 = n
      · simp only [if_pos hcase]
        simp
        rfl
      · simp only [if_neg hcase]
        rw [show (iU + 1#usize : Result (Std.Usize)) = ok ⟨iU.val + 1, hbig1⟩
          from uscalar_succ iU hbig1]
        simp
        rfl
    rw [hstep]
    by_cases hcase : pos1 = n
    · simp only [if_pos hcase]
      -- Next iteration: finished = true → done true.
      conv_lhs => unfold is_prefix_string_loop0 loop
      simp only [is_prefix_string_loop0.body, hcase, if_true]
      simp
    · simp only [if_neg hcase]
      have hiU1_lt : iU.val + 1 < k := by
        by_contra hcon
        push_neg at hcon
        have hik1 : iU.val + 1 = k := by omega
        have hval : pos1.val = n.val := by
          rw [hpos1_sum, hik1, ← hn]
        exact hcase (UScalar.val_eq_imp_iff.mpr hval)
      refine ih ⟨iU.val + 1, hbig1⟩ pos1 ?_ ?_ ?_
      · show k - (iU.val + 1) = m; omega
      · exact hiU1_lt
      · show pos1.val = ((words.val.take (iU.val + 1)).map (fun w => w.val.length)).sum
        exact hpos1_sum

end Aegis.IsPrefixString.Corner

end -- Aegis.IsPrefixString.Correctness

/-!
# Specifications of `Aegis.IsPrefixString.is_prefix_string`

LeetCode problem `check-if-string-is-a-prefix-of-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.IsPrefixString (is_prefix_string)

namespace AegisSpec.IsPrefixString

example (w : alloc.vec.Vec U8) (j : Usize) (h : j.val < w.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) w j = ok (w.val[j.val]) := by
  simp [alloc.vec.Vec.index]
  sorry

example (w : alloc.vec.Vec U8) : alloc.vec.Vec.len w = w.val.length := by
  rfl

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
  intro k hk1 hk2 hkeq
  -- If s equals the prefix concatenation, the function returns `ok true`, contradicting `hres`.
  have hlen : ∀ j (hj : j < words.val.length), 1 ≤ (words.val[j]).val.length :=
    fun j hj => (hword_len_bounds j hj).1
  set n := Slice.len s with hn_def
  -- `n.val` equals the sum of lengths of the first `k` words.
  have hn : n.val = ((words.val.take k).map (fun w => w.val.length)).sum := by
    have hsl : s.val.length = ((words.val.take k).map (fun w => w.val.length)).sum := by
      rw [hkeq, concatPrefix, concatFrom, List.length_flatten]
      congr 1
      rw [List.map_map]
      rfl
    have : n.val = s.val.length := rfl
    rw [this, hsl]
  have hmain :=
    Aegis.IsPrefixString.Corner.outer_correct_aux s words n k hlen hwords_len_hi hk2 hn
      hkeq k 0#usize 0#usize
      (by show k - (0#usize).val = k; simp)
      (by have h0 : (0#usize : Std.Usize).val = 0 := rfl; omega)
      (by simp)
  -- `is_prefix_string s words` unfolds to the loop with `n`, `0`, `0`, `false`, `false`.
  have hfalse : is_prefix_string s words = ok true := hmain
  rw [hres] at hfalse
  exact absurd hfalse (by simp)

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
