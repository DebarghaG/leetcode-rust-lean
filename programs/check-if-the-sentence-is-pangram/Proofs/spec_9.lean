import Aegis.CheckIfPangram.Code.Funs

/-
Proof of `spec_9` (check-if-the-sentence-is-pangram).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckIfPangram.Code.CheckPangramChar

/-!
Characterization lemmas for `Aegis.CheckIfPangram.check_if_pangram`.
-/

namespace Aegis.CheckIfPangram

open Aeneas Aeneas.Std Result

set_option linter.all false

/-- The U8 scalar has 8 bits. -/
theorem u8_numBits : UScalarTy.U8.numBits = 8 := rfl

/-- Two `UScalar` elements with the same underlying value are equal. -/
theorem uscalar_val_inj {T : UScalarTy} {a b : UScalar T} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr 1
  exact BitVec.eq_of_toNat_eq h

/-- Reduction of the `Result`-monad subtraction on `U8` when the bound holds. -/
theorem res_sub_u8 (c : Std.U8) (hlo : 97 ≤ c.val) (hhi : c.val ≤ 122) :
    (c - 97#u8 : Result (UScalar UScalarTy.U8)) =
      ok (⟨c.val - 97, by
        show c.val - 97 < 2 ^ UScalarTy.U8.numBits
        have hb : UScalarTy.U8.numBits = 8 := rfl
        rw [hb]; omega⟩ :
        UScalar UScalarTy.U8) := by
  show UScalar.sub c 97#u8 = _
  rw [UScalar.sub]
  have hcond : ¬ ((c : UScalar UScalarTy.U8).val < (97#u8 : UScalar UScalarTy.U8).val) := by
    have h97 : ((97#u8 : UScalar UScalarTy.U8)).val = 97 := rfl
    rw [h97]; omega
  rw [if_neg hcond]
  congr 1
  apply uscalar_val_inj
  show (BitVec.ofNat UScalarTy.U8.numBits ((c : UScalar UScalarTy.U8).val - (97#u8 : UScalar UScalarTy.U8).val)).toNat = c.val - 97
  have h97 : ((97#u8 : UScalar UScalarTy.U8)).val = 97 := rfl
  rw [h97]
  have hb : UScalarTy.U8.numBits = 8 := rfl
  rw [BitVec.toNat_ofNat, hb]
  have hx : (c : UScalar UScalarTy.U8).val - 97 < 2 ^ 8 := by omega
  omega

/-- Unfolding equation for the Aeneas `loop` combinator. -/
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x = (do
      let r ← body x
      match r with
        | ControlFlow.cont x => Aeneas.Std.loop body x
        | ControlFlow.done x => ok x) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

theorem index_usize_eq {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.length) :
    v.index_usize i = ok (v[i.val]'h) := by
  unfold alloc.vec.Vec.index_usize
  have key : v[(i.val : Nat)]? = some (v[i.val]'h) := List.getElem?_eq_getElem h
  rw [key]

theorem index_mut_usize_eq {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize) (h : i.val < v.length) :
    v.index_mut_usize i = ok (v[i.val]'h, fun newVal => v.set i newVal) := by
  unfold alloc.vec.Vec.index_mut_usize
  rw [index_usize_eq]
  exact bind_tc_ok _ _

/-- One-step unfolding of `check_if_pangram_loop2`. -/
theorem loop2_step (seen : alloc.vec.Vec Bool) (j : Std.Usize) :
    check_if_pangram_loop2 seen j =
      Aeneas.Std.loop (fun j1 => check_if_pangram_loop2.body seen j1) j := by
  rw [check_if_pangram_loop2]

theorem loop2_body_ge (seen : alloc.vec.Vec Bool) (j : Std.Usize) (hj : ¬ j.val < 26) :
    check_if_pangram_loop2.body seen j = ok (ControlFlow.done true) := by
  rw [check_if_pangram_loop2.body]
  have hc : ¬ (j < 26#usize) := by simpa using hj
  rw [if_neg hc]

/-- The number of bits of the `Usize` scalar is at least 32. -/
theorem numBits_big : (27 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
  have h : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  have h32 : (32 : ℕ) ≤ System.Platform.numBits := System.Platform.le_numBits
  rw [h]
  calc (27 : ℕ) < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32

/-- The number of bits of the `Usize` scalar is at least 8. -/
theorem numBits_ge : (8 : ℕ) ≤ UScalarTy.Usize.numBits := by
  have h : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  have h32 : (32 : ℕ) ≤ System.Platform.numBits := System.Platform.le_numBits
  omega

/-- The number of bits of the `Usize` scalar gives a large power of two. -/
theorem numBits_large : (1001 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
  have h : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  have h32 : (32 : ℕ) ≤ System.Platform.numBits := System.Platform.le_numBits
  rw [h]
  calc (1001 : ℕ) < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32

/-- The number of bits of the `Usize` scalar gives a very large power of two. -/
theorem numBits_enorm : (1002 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
  have h : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  have h32 : (32 : ℕ) ≤ System.Platform.numBits := System.Platform.le_numBits
  rw [h]
  calc (1002 : ℕ) < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32

/-- The index read on the underlying slice agrees with the vector `getElem`. -/
theorem vec_index_slice_eq (v : alloc.vec.Vec Bool) (j : Std.Usize)
    (h : j.val < v.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v j
      = ok (v[j.val]'h) := by
  show v.slice.index_usize j = ok (v[j.val]'h)
  unfold Slice.index_usize
  have key : v.slice[j]? = some (v[j.val]'h) := by
    have hnat : v.slice[(j.val : Nat)]? = some (v[j.val]'h) := List.getElem?_eq_getElem h
    exact hnat
  rw [key]

/-- The monadic successor `j + 1#usize` succeeds with value the UScalar of `j.val + 1`. -/
theorem succ_eq (j : Std.Usize) (hj : j.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ s : UScalar UScalarTy.Usize,
      (j + 1#usize : Result (UScalar UScalarTy.Usize)) = ok s ∧ s.val = j.val + 1 := by
  have h1 : (1#usize : UScalar UScalarTy.Usize).val = 1 := rfl
  refine ⟨⟨j.val + 1, ?_⟩, ?_, rfl⟩
  · show j.val + 1 < 2 ^ UScalarTy.Usize.numBits
    omega
  · show UScalar.add j (1#usize) = _
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
    have hb : UScalar.check_bounds UScalarTy.Usize ((j.val : ℕ) + (1#usize).val) = true := by
      unfold UScalar.check_bounds
      rw [h1]
      rw [decide_eq_true_eq]
      omega
    simp only [hb]
    rfl

/-- Characterization of `check_if_pangram_loop2`: it returns `true` iff all entries
    from index `j` up to (but not including) 26 are `true`. -/
theorem loop2_char (seen : alloc.vec.Vec Bool) (j : Std.Usize) (hj : j.val ≤ 26)
    (hlen : 26 ≤ seen.length) :
    ∃ b : Bool, check_if_pangram_loop2 seen j = ok b ∧
      (b = true ↔ ∀ k : Nat, j.val ≤ k → k < 26 →
        ∀ (hk : k < seen.length), seen[k]'hk = true) := by
  -- strong induction on 26 - j.val
  generalize hn : 26 - j.val = n
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    subst hn
    rcases Nat.lt_or_ge j.val 26 with hlt | hge
    · -- j < 26
      have hjlen : j.val < seen.length := by omega
      have hc : (j : Std.Usize) < 26#usize := by simpa using hlt
      obtain ⟨s, hsucc, hsval⟩ := succ_eq j (by have := numBits_big; omega)
      have hbody : check_if_pangram_loop2.body seen j =
          ok (if seen[j.val]'hjlen then ControlFlow.cont s else ControlFlow.done false) := by
        have hstep : check_if_pangram_loop2.body seen j =
            (if seen[j.val]'hjlen then
                (do let j1 ← j + 1#usize; ok (ControlFlow.cont j1))
              else ok (ControlFlow.done false)) := by
          rw [check_if_pangram_loop2.body, if_pos hc, vec_index_slice_eq seen j hjlen]
          exact bind_tc_ok _ _
        rw [hstep]
        rcases Bool.eq_false_or_eq_true (seen[j.val]'hjlen) with hf | ht
        · rw [hf, if_pos rfl, if_pos rfl, hsucc]
          exact bind_tc_ok _ _
        · rw [ht, if_neg (by simp), if_neg (by simp)]
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) seen j
          = ok (seen[j.val]'hjlen) := vec_index_slice_eq seen j hjlen
      rcases Bool.eq_false_or_eq_true (seen[j.val]'hjlen) with htrue | hfalse
      · -- seen[j] = true → recurse on s = j+1
        have hsle : s.val ≤ 26 := by rw [hsval]; omega
        have hrec := ih (26 - s.val) (by omega) s hsle rfl
        obtain ⟨b, hb, hiff⟩ := hrec
        refine ⟨b, ?_, ?_⟩
        · rw [loop2_step, loop_unfold, hbody, htrue, if_pos rfl]
          refine Eq.trans (bind_tc_ok (ControlFlow.cont s) _) ?_
          show Aeneas.Std.loop (fun j1 => check_if_pangram_loop2.body seen j1) s = ok b
          rw [← loop2_step]
          exact hb
        · constructor
          · intro h k hk1 hk2 hk
            rcases Nat.lt_or_ge j.val k with hlt2 | hge2
            · -- k > j.val, so k ≥ s.val
              have hks : s.val ≤ k := by rw [hsval]; omega
              exact (hiff.mp h) k hks hk2 hk
            · -- k = j.val
              have hke : k = j.val := le_antisymm hge2 hk1
              subst hke
              exact htrue
          · intro hall
            apply hiff.mpr
            intro k hk1 hk2 hk
            exact hall k (by omega) hk2 hk
      · -- seen[j] = false → result is done false
        refine ⟨false, ?_, ?_⟩
        · rw [loop2_step, loop_unfold, hbody, hfalse]
          simp
        · constructor
          · intro h; exact absurd h (by simp)
          · intro hall
            have := hall j.val (le_refl _) hlt hjlen
            rw [hfalse] at this
            exact absurd this (by simp)
    · -- j ≥ 26, so j = 26
      have hje : j.val = 26 := by omega
      refine ⟨true, ?_, ?_⟩
      · rw [loop2_step, loop_unfold, loop2_body_ge seen j (not_lt.mpr hge)]
        exact bind_tc_ok _ _
      · constructor
        · intro _ k hjk hk2 hk
          omega
        · intro _; rfl

/-- getElem of a `Vec.set` at a natural index. -/
theorem vec_set_getElem? {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize) (x : T)
    (hi : i.val < v.length) (k : Nat) :
    (v.set i x)[k]? = if i.val = k then some x else v[k]? := by
  have hco : ∀ (l : List T) (h : l.length ≤ Usize.max),
      (↑(alloc.vec.Vec.from l h) : List T) = l := fun _ _ => by simp
  have h1 : (v.set i x)[k]? = ((↑(v.set i x) : List T))[k]? := rfl
  have h2 : (↑(v.set i x) : List T) = (↑v : List T).set i.val x := by
    unfold alloc.vec.Vec.set; exact hco _ _
  have hlen_eq : ((↑v : List T)).length = v.length := rfl
  rw [h1, h2, List.getElem?_set]
  split_ifs
  · rfl
  · rfl

/-- The size-bound guard in `push` always holds. -/
theorem push_guard {T : Type} (v : alloc.vec.Vec T) (x : T)
    (hbound : v.length + 1 ≤ Usize.max) :
    (decide ((v.length + 1) ≤ U32.max) || decide ((v.length + 1) ≤ Usize.max)) = true := by
  have hb : decide ((v.length + 1) ≤ Usize.max) = true := by
    rw [decide_eq_true_eq]; exact hbound
  rw [hb]
  simp

/-- The length bound proof needed by `from (concat ...)`. -/
theorem concat_length_bound {T : Type} (v : alloc.vec.Vec T) (x : T)
    (hbound : v.length + 1 ≤ Usize.max) :
    ((↑v : List T).concat x).length ≤ Usize.max := by
  simp only [List.length_concat, List.length_cons, List.length_nil]
  simpa [alloc.vec.Vec.length] using hbound

/-- `push` unfolds to `ok (from (concat ...))`. -/
theorem push_eq {T : Type} (v : alloc.vec.Vec T) (x : T)
    (hbound : v.length + 1 ≤ Usize.max) :
    (alloc.vec.Vec.push v x : Result (alloc.vec.Vec T)) =
      ok (alloc.vec.Vec.from ((↑v : List T).concat x) (concat_length_bound v x hbound)) := by
  unfold alloc.vec.Vec.push
  simp only []
  rw [dif_pos (push_guard v x hbound)]

/-- Length of the pushed vector. -/
theorem push_length {T : Type} (v : alloc.vec.Vec T) (x : T)
    (hbound : v.length + 1 ≤ Usize.max) :
    ((alloc.vec.Vec.push v x : Result (alloc.vec.Vec T)) >>= fun w => ok w.length) =
      ok (v.length + 1) := by
  rw [push_eq v x hbound]
  simp [alloc.vec.Vec.length]

/-- getElem? of the underlying list of a pushed vector. -/
theorem push_coe_getElem? {T : Type} (v : alloc.vec.Vec T) (x : T) (k : Nat)
    (hbound : v.length + 1 ≤ Usize.max) :
    ((↑(alloc.vec.Vec.from ((↑v : List T).concat x)
        (concat_length_bound v x hbound)) : List T))[k]? =
      if k = v.length then some x else v[k]? := by
  have hco : (↑(alloc.vec.Vec.from ((↑v : List T).concat x)
      (concat_length_bound v x hbound)) : List T) = (↑v : List T).concat x := by simp
  have hvk : ∀ j : Nat, v[j]? = ((↑v : List T))[j]? := fun _ => rfl
  rw [hco, List.concat_eq_append, List.getElem?_append]
  have hlen : ((↑v : List T)).length = v.length := rfl
  rw [hlen]
  rcases Nat.lt_trichotomy k v.length with hlt | heq | hgt
  · -- k < v.length
    rw [if_pos hlt, if_neg (by omega), hvk k, List.getElem?_eq_getElem hlt]
  · -- k = v.length
    rw [if_neg (by omega), if_pos heq]
    have hz : k - v.length = 0 := by omega
    rw [hz]
    simp
  · -- k > v.length
    rw [if_neg (by omega), if_neg (by omega)]
    have hkn : ((↑v : List T)).length ≤ k := by rw [hlen]; omega
    have hkv : v[k]? = none := by rw [hvk k]; exact List.getElem?_eq_none hkn
    rw [hkv]
    apply List.getElem?_eq_none
    simp only [List.length_singleton]
    omega

/-- Characterization of `check_if_pangram_loop0`: starting from `seen` with index `i`
    (where `i ≤ 26`), it terminates with a vector of length `seen.length + (26 - i)`
    whose every entry is `false`. -/
theorem loop0_char (seen : alloc.vec.Vec Bool) (i : Std.Usize) (hi : i.val ≤ 26)
    (h0 : seen.length + (26 - i.val) ≤ Usize.max)
    (hfalse : ∀ (k : Nat) (hk : k < seen.length), seen[k]'hk = false) :
    ∃ W : alloc.vec.Vec Bool, check_if_pangram_loop0 seen i = ok W ∧
      W.length = seen.length + (26 - i.val) ∧
      ∀ (k : Nat) (hk : k < W.length), W[k]'hk = false := by
  -- strong induction on 26 - i.val
  generalize hn : 26 - i.val = n
  induction n using Nat.strong_induction_on generalizing i seen with
  | _ n ih =>
    subst hn
    rcases Nat.lt_or_ge i.val 26 with hlt | hge
    · -- i < 26: push false and recurse
      have hbound : seen.length + 1 ≤ Usize.max := by
        have := h0; omega
      set Wpush : alloc.vec.Vec Bool :=
        alloc.vec.Vec.from ((↑seen : List Bool).concat false) (concat_length_bound seen false hbound)
        with hWpush_def
      have hWpush_len : Wpush.length = seen.length + 1 := by
        show ((↑(alloc.vec.Vec.from ((↑seen : List Bool).concat false)
          (concat_length_bound seen false hbound)) : List Bool)).length = seen.length + 1
        simp [alloc.vec.Vec.length]
      have hWpush_get : ∀ (k : Nat) (hk : k < Wpush.length), Wpush[k]'hk = false := by
        intro k hk
        have hWk : (Wpush)[k]? = some ((Wpush)[k]'hk) := List.getElem?_eq_getElem hk
        have hco : (↑Wpush : List Bool) = (↑seen : List Bool).concat false := by
          rw [hWpush_def]; simp
        have hk' : (Wpush)[k]? = ((↑Wpush : List Bool))[k]? := rfl
        have hpush := push_coe_getElem? seen false k hbound
        rw [show (↑(alloc.vec.Vec.from ((↑seen : List Bool).concat false)
            (concat_length_bound seen false hbound)) : List Bool) = (↑Wpush : List Bool) from rfl]
          at hpush
        rw [← hk', hWk] at hpush
        rcases Nat.lt_trichotomy k seen.length with hlt2 | heq2 | hgt2
        · rw [if_neg (by omega)] at hpush
          have hse : (seen)[k]? = some false := by
            have hsk : (seen)[k]? = some ((seen)[k]'hlt2) := List.getElem?_eq_getElem hlt2
            have : (seen)[k]'hlt2 = false := hfalse k hlt2
            rw [hsk, this]
          rw [hse] at hpush
          exact (Option.some.injEq _ _).mp hpush
        · rw [if_pos heq2] at hpush
          exact (Option.some.injEq _ _).mp hpush
        · exfalso
          rw [if_neg (by omega)] at hpush
          have hkn : seen.length ≤ k := by omega
          have hse : (seen)[k]? = none := List.getElem?_eq_none hkn
          rw [hse] at hpush
          exact absurd hpush (by simp)
      obtain ⟨s, hsucc, hsval⟩ := succ_eq i (by have := numBits_big; omega)
      have hsle : s.val ≤ 26 := by rw [hsval]; omega
      have hbody : check_if_pangram_loop0.body seen i =
          ok (ControlFlow.cont (Wpush, s)) := by
        rw [check_if_pangram_loop0.body]
        have hc : (i : Std.Usize) < 26#usize := by simpa using hlt
        rw [if_pos hc]
        have hpush_eq : alloc.vec.Vec.push seen false = ok Wpush := by
          rw [hWpush_def]; exact push_eq seen false hbound
        rw [hpush_eq, hsucc]
        refine Eq.trans (bind_tc_ok Wpush _) ?_
        exact bind_tc_ok s _
      have h0' : Wpush.length + (26 - s.val) ≤ Usize.max := by
        have h1 := hWpush_len
        have h2 := h0
        have h3 := hsval
        omega
      have hsl : s.val = i.val + 1 := hsval
      have hrec := ih (26 - s.val) (by have := hsval; have := hlt; omega)
        Wpush s hsle h0' hWpush_get rfl
      obtain ⟨W, hW, hWlen, hWfalse⟩ := hrec
      refine ⟨W, ?_, ?_, ?_⟩
      · have hstep : check_if_pangram_loop0 seen i =
            Aeneas.Std.loop (fun (seen1, i1) => check_if_pangram_loop0.body seen1 i1)
              (Wpush, s) := by
          rw [check_if_pangram_loop0, loop_unfold]
          show (check_if_pangram_loop0.body seen i) >>= _ = _
          rw [hbody]
          exact bind_tc_ok _ _
        rw [hstep, ← check_if_pangram_loop0]
        exact hW
      · rw [hWlen, hWpush_len]; omega
      · intro k hk
        exact hWfalse k hk
    · -- i ≥ 26: terminates immediately with seen
      have hbody : check_if_pangram_loop0.body seen i = ok (ControlFlow.done seen) := by
        rw [check_if_pangram_loop0.body]
        have hc : ¬ (i < 26#usize) := by simpa using hge
        rw [if_neg hc]
      refine ⟨seen, ?_, ?_, ?_⟩
      · have hstep : check_if_pangram_loop0 seen i = ok seen := by
          rw [check_if_pangram_loop0, loop_unfold]
          show (check_if_pangram_loop0.body seen i) >>= _ = _
          rw [hbody]
          exact bind_tc_ok _ _
        exact hstep
      · have h00 : 26 - i.val = 0 := by omega
        rw [h00]; omega
      · intro k hk
        exact hfalse k hk

/-- A slice entry agrees with the underlying list entry. -/
theorem slice_getElem_eq {α : Type} (v : Slice α) (i : Nat) (h : i < v.length) :
    v[i]'h = (↑v)[i]'h := rfl

/-- Reading a slice by a `Usize` index through `Slice.index_usize`. -/
theorem slice_index_usize_eq {α : Type} (v : Slice α) (i : Usize) (h : i.val < v.length) :
    Slice.index_usize v i = ok (v[i.val]'h) := by
  unfold Slice.index_usize
  have key : v[i]? = some (v[i.val]'h) := List.getElem?_eq_getElem h
  rw [key]

/-- The length fields agree. -/
theorem slice_len_val {α : Type} (v : Slice α) : (Slice.len v).val = v.length := rfl

/-- The `index_mut` body on a vector, applied at `true`, sets the entry at `pos` to
    `true`. -/
theorem index_mut_body_true (v : alloc.vec.Vec Bool) (pos : Std.Usize)
    (h : pos.val < v.length) :
    (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v pos
        >>= fun (_, back) => ok (back true)) = ok (v.set pos true) := by
  have hslice : pos.val < v.slice.length := h
  have hslice2 : v.slice.index_mut_usize pos
      = ok (v.slice[pos.val]'hslice, v.slice.set pos) := by
    unfold Slice.index_mut_usize
    rw [slice_index_usize_eq v.slice pos hslice]
    exact bind_tc_ok _ _
  have hmut : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v pos
      = ok (v.slice[pos.val]'hslice, fun o' => (⟨v.slice.set pos o'⟩ : alloc.vec.Vec Bool)) := by
    show v.slice.index_mut_usize pos >>= _ = _
    rw [hslice2]
    exact bind_tc_ok _ _
  rw [hmut]
  refine Eq.trans (bind_tc_ok _ _) ?_
  rfl

/-- The length of a `Vec.set` equals the original length. -/
theorem vec_set_length {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize) (x : T) :
    (v.set i x).length = v.length := by
  have hco : ∀ (l : List T) (h : l.length ≤ Usize.max),
      (↑(alloc.vec.Vec.from l h) : List T) = l := fun _ _ => by simp
  show ((↑(v.set i x) : List T)).length = v.length
  have h2 : (↑(v.set i x) : List T) = (↑v : List T).set i.val x := by
    unfold alloc.vec.Vec.set; exact hco _ _
  rw [h2, List.length_set]

/-- Internal characterization of `check_if_pangram_loop1`, parametrized by a fixed lower
    bound `lo` and the invariant describing which entries of `seen` are already `true`
    (those corresponding to letters at positions in `[lo, idx)`). -/
theorem loop1_char_aux (sentence : Slice Std.U8) (lo : Nat) (idx : Std.Usize)
    (seen : alloc.vec.Vec Bool)
    (hlen : seen.length = 26)
    (hbound : sentence.length + 2 < 2 ^ UScalarTy.Usize.numBits)
    (hloidx : lo ≤ idx.val)
    (hidxlen : idx.val ≤ sentence.length)
    (hseen : ∀ (k : Nat) (hk : k < seen.length),
      (seen[k]'hk = true ↔ ∃ (i : Nat) (hi : i < sentence.length),
        lo ≤ i ∧ i < idx.val ∧ (sentence[i]'hi).val = 97 + k)) :
    ∃ W : alloc.vec.Vec Bool, check_if_pangram_loop1 sentence seen idx = ok W ∧
      W.length = 26 ∧
      ∀ (k : Nat) (hk : k < W.length),
        (W[k]'hk = true ↔ ∃ (i : Nat) (hi : i < sentence.length),
          lo ≤ i ∧ i < sentence.length ∧ (sentence[i]'hi).val = 97 + k) := by
  -- strong induction on sentence.length - idx.val
  generalize hn : sentence.length - idx.val = n
  induction n using Nat.strong_induction_on generalizing idx seen with
  | _ n ih =>
    subst hn
    rcases Nat.lt_or_ge idx.val sentence.length with hlt | hge
    · -- idx < len: process position idx
      have hidx_lt : idx.val < sentence.length := hlt
      have hidx_con : idx < Slice.len sentence := by
        have hval : idx.val < (Slice.len sentence).val := hlt
        rw [slice_len_val] at hval; exact hval
      have hc_eq : Slice.index_usize sentence idx = ok (sentence[idx.val]'hidx_lt) :=
        slice_index_usize_eq sentence idx hidx_lt
      obtain ⟨s, hsucc, hsval⟩ := succ_eq idx (by omega)
      set c : Std.U8 := sentence[idx.val]'hidx_lt with hc_def
      have hsval_succ : s.val = idx.val + 1 := hsval
      have hrec_body : ∀ (seen1 : alloc.vec.Vec Bool),
          (check_if_pangram_loop1 sentence seen1 s =
            Aeneas.Std.loop
              (fun (seen2, idx2) => check_if_pangram_loop1.body sentence seen2 idx2)
              (seen1, s)) := by
        intro seen1
        rw [check_if_pangram_loop1, loop_unfold]
      by_cases hrange : 97 ≤ c.val ∧ c.val ≤ 122
      · -- c is an English letter: set position c - 97 to true
        obtain ⟨hc_lo, hc_hi⟩ := hrange
        have hc_ge : c >= 97#u8 := by
          show c.val ≥ (97#u8).val; simpa using hc_lo
        have hc_le : c ≤ 122#u8 := by
          show c.val ≤ (122#u8).val; simpa using hc_hi
        have h1 : c.val - 97 < 2 ^ UScalarTy.U8.numBits := by
          have hb : UScalarTy.U8.numBits = 8 := rfl
          rw [hb]; omega
        set i1 : UScalar UScalarTy.U8 := ⟨c.val - 97, h1⟩ with hi1_def
        have hi1_val : i1.val = c.val - 97 := by
          show (⟨c.val - 97, h1⟩ : UScalar UScalarTy.U8).bv.toNat = c.val - 97
          rfl
        set pos : Std.Usize :=
          UScalar.cast UScalarTy.Usize i1 with hpos_def
        have hpos_val : pos.val = c.val - 97 := by
          show (BitVec.zeroExtend UScalarTy.Usize.numBits i1.bv).toNat = c.val - 97
          rw [BitVec.zeroExtend_eq_setWidth,
            BitVec.toNat_setWidth_of_le (by have := numBits_ge; have : UScalarTy.U8.numBits = 8 := rfl; omega)]
          exact hi1_val
        have hpos_lt : pos.val < seen.length := by
          rw [hpos_val, hlen]; omega
        have hinner : (do
              let i1 ← c - 97#u8
              let pos' ← lift (UScalar.cast UScalarTy.Usize i1)
              let (_, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) seen pos'
              ok (index_mut_back true) :
              Result (alloc.vec.Vec Bool)) =
            ok (seen.set pos true) := by
          show (c - 97#u8 >>= fun i1 => (lift (UScalar.cast UScalarTy.Usize i1) >>= fun pos' =>
            (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) seen pos' >>=
              fun (_, index_mut_back) => ok (index_mut_back true)))) = _
          rw [res_sub_u8 c hc_lo hc_hi]
          rw [bind_tc_ok]
          have hcast : ∀ i1 : UScalar UScalarTy.U8,
              (lift (UScalar.cast UScalarTy.Usize i1) :
                Result (UScalar UScalarTy.Usize)) = ok (UScalar.cast UScalarTy.Usize i1) :=
            fun _ => rfl
          rw [hcast]
          rw [bind_tc_ok]
          exact index_mut_body_true seen pos hpos_lt
        have hbody : check_if_pangram_loop1.body sentence seen idx =
            ok (ControlFlow.cont (seen.set pos true, s)) := by
          rw [check_if_pangram_loop1.body, if_pos hidx_con, hc_eq]
          show (ok c >>= fun c => (if c ≥ 97#u8 then (if c ≤ 122#u8 then
              (do let i1 ← c - 97#u8
                  let pos ← lift (UScalar.cast UScalarTy.Usize i1)
                  let (_, index_mut_back) ←
                    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) seen pos
                  ok (index_mut_back true))
              else ok seen) else ok seen) >>= fun seen1 =>
            (idx + 1#usize >>= fun idx1 => ok (ControlFlow.cont (seen1, idx1)))) = _
          rw [bind_tc_ok]
          rw [if_pos hc_ge, if_pos hc_le]
          rw [hinner, bind_tc_ok]
          show (idx + 1#usize >>= fun idx1 => ok (ControlFlow.cont (seen.set pos true, idx1))) = _
          rw [hsucc]
          exact bind_tc_ok _ _
        have hval_eq : ∀ (k : Nat) (hk : k < (seen.set pos true).length),
            (seen.set pos true)[k]'hk = if pos.val = k then true else seen[k]'(by
              rw [vec_set_length] at hk; exact hk) := by
          intro k hk
          have hge : (seen.set pos true)[k]? = some ((seen.set pos true)[k]'hk) :=
            List.getElem?_eq_getElem hk
          rw [vec_set_getElem? seen pos true hpos_lt k] at hge
          by_cases hkp : pos.val = k
          · rw [if_pos hkp] at hge
            rw [if_pos hkp]
            exact ((Option.some.injEq _ _).mp hge).symm
          · rw [if_neg hkp] at hge
            rw [if_neg hkp]
            have hvk : seen[k]? = some (seen[k]'(by rw [vec_set_length] at hk; exact hk)) :=
              List.getElem?_eq_getElem _
            rw [hvk] at hge
            exact ((Option.some.injEq _ _).mp hge).symm
        have hseen1 : ∀ (k : Nat) (hk : k < (seen.set pos true).length),
            ((seen.set pos true)[k]'hk = true ↔
              ∃ (i : Nat) (hi : i < sentence.length),
                lo ≤ i ∧ i < s.val ∧ (sentence[i]'hi).val = 97 + k) := by
          intro k hk
          have hk' : k < seen.length := by rw [vec_set_length] at hk; exact hk
          by_cases hkp : pos.val = k
          · rw [hval_eq k hk, if_pos hkp]
            constructor
            · intro _
              refine ⟨idx.val, hidx_lt, hloidx, by omega, ?_⟩
              show (sentence[idx.val]'hidx_lt).val = 97 + k
              have hkv : k = c.val - 97 := by rw [← hkp, hpos_val]
              rw [← hc_def]; omega
            · intro _; rfl
          · rw [hval_eq k hk, if_neg hkp]
            rw [hseen k hk']
            have hs1 : idx.val < s.val := by omega
            constructor
            · rintro ⟨i, hi, hloi, hidxi, hval⟩
              exact ⟨i, hi, hloi, hidxi.trans hs1, hval⟩
            · rintro ⟨i, hi, hloi, hsidx, hval⟩
              rcases Nat.lt_or_ge i (idx.val) with hlti | hgei
              · exact ⟨i, hi, hloi, hlti, hval⟩
              · have hieq : i = idx.val := by omega
                subst hieq
                exfalso
                have hkc : (sentence[idx.val]'hidx_lt).val = 97 + k := hval
                rw [← hc_def] at hkc
                have hkv : k = c.val - 97 := by omega
                apply hkp
                rw [hpos_val, hkv]
        have hidxlen_s : s.val ≤ sentence.length := by omega
        have hslo : lo ≤ s.val := by omega
        have hrec := ih (sentence.length - s.val) (by omega) s (seen.set pos true)
          (by rw [vec_set_length, hlen]) hslo hidxlen_s hseen1 rfl
        obtain ⟨W, hW, hWlen, hWiff⟩ := hrec
        refine ⟨W, ?_, hWlen, ?_⟩
        · have hstep : check_if_pangram_loop1 sentence seen idx =
              Aeneas.Std.loop
                (fun (seen2, idx2) => check_if_pangram_loop1.body sentence seen2 idx2)
                (seen.set pos true, s) := by
            rw [check_if_pangram_loop1, loop_unfold]
            show (check_if_pangram_loop1.body sentence seen idx) >>= _ = _
            rw [hbody]
            exact bind_tc_ok _ _
          rw [hstep]
          show Aeneas.Std.loop
            (fun (seen2, idx2) => check_if_pangram_loop1.body sentence seen2 idx2)
            (seen.set pos true, s) = ok W
          rw [← hrec_body (seen.set pos true)]
          exact hW
        · intro k hk
          exact hWiff k hk
      · -- c is not a letter: seen unchanged
        have hbody : check_if_pangram_loop1.body sentence seen idx =
            ok (ControlFlow.cont (seen, s)) := by
          rw [check_if_pangram_loop1.body]
          rw [if_pos hidx_con, hc_eq]
          show (ok c : Result Std.U8) >>= _ = _
          rw [bind_tc_ok]
          rcases Nat.lt_or_ge c.val 97 with hlt97 | hge97
          · have hnot_ge : ¬ (c >= 97#u8) := by
              show ¬ (c.val ≥ (97#u8).val); simpa using hlt97
            rw [if_neg hnot_ge]
            show (ok seen : Result (alloc.vec.Vec Bool)) >>= _ = _
            rw [bind_tc_ok, hsucc]
            exact bind_tc_ok _ _
          · have hnot_le : ¬ (c ≤ 122#u8) := by
              show ¬ (c.val ≤ (122#u8).val)
              have h122 : ((122#u8) : Std.U8).val = 122 := rfl
              rw [h122]; omega
            have hge97u : c >= 97#u8 := by
              show c.val ≥ (97#u8).val; simpa using hge97
            rw [if_pos hge97u, if_neg hnot_le]
            show (ok seen : Result (alloc.vec.Vec Bool)) >>= _ = _
            rw [bind_tc_ok, hsucc]
            exact bind_tc_ok _ _
        have hc_not : ∀ (k : Nat), k < 26 → c.val ≠ 97 + k := by
          intro k hk hcontra
          apply hrange
          constructor <;> omega
        have hseen1 : ∀ (k : Nat) (hk : k < seen.length),
            seen[k]'hk = true ↔
              ∃ (i : Nat) (hi : i < sentence.length),
                lo ≤ i ∧ i < s.val ∧ (sentence[i]'hi).val = 97 + k := by
          intro k hk
          rw [hseen k hk]
          constructor
          · rintro ⟨i, hi, hloi, hidxi, hval⟩
            exact ⟨i, hi, hloi, by omega, hval⟩
          · rintro ⟨i, hi, hloi, hsidx, hval⟩
            rcases Nat.lt_or_ge i (idx.val) with hlti | hgei
            · exact ⟨i, hi, hloi, hlti, hval⟩
            · have hieq : i = idx.val := by omega
              subst hieq
              exact absurd (by rw [← hc_def] at hval; exact hval) (hc_not k (by omega))
        have hidxlen_s : s.val ≤ sentence.length := by omega
        have hslo : lo ≤ s.val := by omega
        have hrec := ih (sentence.length - s.val) (by omega) s seen
          hlen hslo hidxlen_s hseen1 rfl
        obtain ⟨W, hW, hWlen, hWiff⟩ := hrec
        refine ⟨W, ?_, hWlen, ?_⟩
        · have hstep : check_if_pangram_loop1 sentence seen idx =
              Aeneas.Std.loop
                (fun (seen2, idx2) => check_if_pangram_loop1.body sentence seen2 idx2)
                (seen, s) := by
            rw [check_if_pangram_loop1, loop_unfold]
            show (check_if_pangram_loop1.body sentence seen idx) >>= _ = _
            rw [hbody]
            exact bind_tc_ok _ _
          rw [hstep]
          show Aeneas.Std.loop
            (fun (seen2, idx2) => check_if_pangram_loop1.body sentence seen2 idx2)
            (seen, s) = ok W
          rw [← hrec_body seen]
          exact hW
        · intro k hk
          exact hWiff k hk
    · -- idx ≥ len: terminate, return seen
      have hidx_eq : idx.val = sentence.length := le_antisymm hidxlen hge
      have hbody : check_if_pangram_loop1.body sentence seen idx = ok (ControlFlow.done seen) := by
        rw [check_if_pangram_loop1.body]
        have hc : ¬ (idx < Slice.len sentence) := by
          intro hcon
          have hval : idx.val < (Slice.len sentence).val := hcon
          rw [slice_len_val] at hval
          omega
        rw [if_neg hc]
      refine ⟨seen, ?_, hlen, ?_⟩
      · rw [check_if_pangram_loop1, loop_unfold]
        show (check_if_pangram_loop1.body sentence seen idx) >>= _ = _
        rw [hbody]
        exact bind_tc_ok _ _
      · intro k hk
        rw [hseen k hk]
        constructor
        · rintro ⟨i, hi, hloi, hidxi, hval⟩
          exact ⟨i, hi, hloi, by omega, hval⟩
        · rintro ⟨i, hi, hloi, hlens, hval⟩
          exact ⟨i, hi, hloi, by omega, hval⟩

/-- Characterization of `check_if_pangram_loop1`: starting from an all-`false` vector
    `seen` of length 26, processing `sentence` from index `idx` onward sets entry `k` to
    `true` iff the letter `97 + k` occurs in `sentence` at a position `≥ idx`. -/
theorem loop1_char (sentence : Slice Std.U8) (seen : alloc.vec.Vec Bool) (idx : Std.Usize)
    (hlen : seen.length = 26)
    (hbound : sentence.length + 2 < 2 ^ UScalarTy.Usize.numBits)
    (hidxlen : idx.val ≤ sentence.length)
    (hfalse : ∀ (k : Nat) (hk : k < seen.length), seen[k]'hk = false) :
    ∃ W : alloc.vec.Vec Bool, check_if_pangram_loop1 sentence seen idx = ok W ∧
      W.length = 26 ∧
      ∀ (k : Nat) (hk : k < W.length),
        (W[k]'hk = true ↔ ∃ (i : Nat) (hi : i < sentence.length),
          idx.val ≤ i ∧ (sentence[i]'hi).val = 97 + k) := by
  obtain ⟨W, hW, hWlen, hWiff⟩ :=
    loop1_char_aux sentence idx.val idx seen hlen hbound (le_refl _) hidxlen
      (by
        intro k hk
        rw [hfalse k hk]
        constructor
        · intro h; exact absurd h (by simp)
        · rintro ⟨i, hi, hloi, hidxi, hval⟩
          exact absurd hloi (by omega))
  exact ⟨W, hW, hWlen, fun k hk => by
    rw [hWiff k hk]
    constructor
    · rintro ⟨i, hi, hloi, _, hval⟩; exact ⟨i, hi, hloi, hval⟩
    · rintro ⟨i, hi, hloi, hval⟩; exact ⟨i, hi, hloi, hi, hval⟩⟩

/-- Length of the empty vector. -/
theorem vec_new_length : (alloc.vec.Vec.new Bool).length = 0 := rfl

/-- All entries of the empty vector are vacuously anything (statement is about length 0). -/
theorem vec_new_all_false (k : Nat) (hk : k < (alloc.vec.Vec.new Bool).length) :
    (alloc.vec.Vec.new Bool)[k]'hk = false := by
  exact absurd hk (by rw [vec_new_length]; omega)

/-- The maximum value of `Usize` is at least 26 (indeed 2^32 - 1). -/
theorem twenty_six_le_Usize_max : (26 : Nat) ≤ Usize.max := by
  rw [Usize.max_def, Usize.numBits_eq]
  have h32 : (32 : ℕ) ≤ System.Platform.numBits := System.Platform.le_numBits
  have hmono : (2:ℕ) ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by norm_num) h32
  have h32val : (2:ℕ) ^ 32 = 4294967296 := by norm_num
  omega

/-- Full characterization of `check_if_pangram`: under the length and byte bounds,
    the returned boolean is `true` exactly when every lowercase English letter occurs in
    the sentence. -/
theorem check_if_pangram_char (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool)
    (h_run : check_if_pangram sentence = ok r) :
    (r = true ↔ ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 →
      ∃ (i : Nat) (h : i < sentence.val.length), sentence.val.get ⟨i, h⟩ = c) := by
  have hlen0 : (alloc.vec.Vec.new Bool).length = 0 := vec_new_length
  obtain ⟨W0, hW0, hW0len, hW0false⟩ :=
    loop0_char (alloc.vec.Vec.new Bool) 0#usize (by simp)
      (by rw [vec_new_length]; exact twenty_six_le_Usize_max) vec_new_all_false
  have hbound : sentence.val.length + 2 < 2 ^ UScalarTy.Usize.numBits := by
    have := numBits_enorm; omega
  obtain ⟨W1, hW1, hW1len, hW1iff⟩ :=
    loop1_char sentence W0 0#usize hW0len hbound (by simp) hW0false
  obtain ⟨b, hb, hbiff⟩ :=
    loop2_char W1 0#usize (by simp) (by rw [hW1len])
  have hchain : check_if_pangram sentence = ok b := by
    show (check_if_pangram_loop0 (alloc.vec.Vec.new Bool) 0#usize >>= fun seen =>
      check_if_pangram_loop1 sentence seen 0#usize >>= fun seen1 =>
        check_if_pangram_loop2 seen1 0#usize) = ok b
    rw [hW0, bind_tc_ok, hW1, bind_tc_ok, hb]
  have hrb : r = b := by
    have := h_run.symm.trans hchain
    exact Result.ok.injEq.mp this
  subst hrb
  rw [hbiff]
  constructor
  · intro hall c hc_lo hc_hi
    have h0 : (0#usize : Std.Usize).val = 0 := rfl
    have hk26 : c.val - 97 < 26 := by omega
    have hW1true := hall (c.val - 97) (by omega) (by omega) (by rw [hW1len]; omega)
    obtain ⟨i, hi, _, hval⟩ := (hW1iff (c.val - 97) (by rw [hW1len]; omega)).mp hW1true
    refine ⟨i, hi, ?_⟩
    have : (sentence[i]'hi).val = c.val := by omega
    have hgeq : sentence.val.get ⟨i, hi⟩ = c := by
      apply uscalar_val_inj
      exact this
    exact hgeq
  · intro hall k hk hk26 hkWlen
    rw [hW1iff k (by rw [hW1len]; exact hk26)]
    have hlt : 97 + k < 2 ^ UScalarTy.U8.numBits := by
      have hb : UScalarTy.U8.numBits = 8 := rfl
      rw [hb]; omega
    have hval97 : ((⟨97 + k, hlt⟩ : Std.U8)).val = 97 + k := rfl
    obtain ⟨i, hi, hgeq⟩ := hall ⟨97 + k, hlt⟩ (by rw [hval97]; omega) (by rw [hval97]; omega)
    refine ⟨i, hi, ?_, ?_⟩
    · show (0#usize : Std.Usize).val ≤ i
      have h0 : (0#usize : Std.Usize).val = 0 := rfl
      rw [h0]; exact Nat.zero_le i
    · show (sentence[i]'hi).val = 97 + k
      have hcc : (sentence.val.get ⟨i, hi⟩).val = ((⟨97 + k, hlt⟩ : Std.U8)).val := by
        rw [hgeq]
      rw [hval97] at hcc
      exact hcc

end Aegis.CheckIfPangram

end -- Aegis.CheckIfPangram.Code.CheckPangramChar

/-!
# Specifications of `Aegis.CheckIfPangram.check_if_pangram`

LeetCode problem `check-if-the-sentence-is-pangram`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.CheckIfPangram

def OccursIn (s : Slice Std.U8) (c : Std.U8) : Prop :=
  ∃ i : Nat, ∃ h : i < s.val.length, s.val.get ⟨i, h⟩ = c

def lettersOccurring (s : Slice Std.U8) : Finset Nat :=
  (s.val.map (fun b => b.val)).toFinset.filter (fun v => 97 ≤ v ∧ v ≤ 122)

def distinctLetterCount (s : Slice Std.U8) : Nat := (lettersOccurring s).card

/-- The function returns a result r and r = true if and only if, for every byte c with 97 <= c <= 122, there exists an index i with 0 <= i < len(sentence) and sentence[i] = c. Thus r is true exactly when the sentence contains at least one occurrence of each lowercase English letter from 'a' (97) through 'z' (122), and r is false otherwise.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_1 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122) :
    ∃ r : Bool, Aegis.CheckIfPangram.check_if_pangram sentence = ok r ∧
      (r = true ↔ ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 → OccursIn sentence c) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122), ∃ r : Bool, Aegis.CheckIfPangram.check_if_pangram sentence = ok r ∧
      (r = true ↔ ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 → OccursIn sentence c)) := by
  sorry

/-- The function returns a result r: it does not fail, panic, or encounter an out-of-bounds index or arithmetic overflow on any input satisfying the preconditions.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_2 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122) :
    ∃ r : Bool, Aegis.CheckIfPangram.check_if_pangram sentence = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122), ∃ r : Bool, Aegis.CheckIfPangram.check_if_pangram sentence = ok r) := by
  sorry

/-- Whenever the function returns a result r with r = true, for every byte c with 97 <= c <= 122 there exists an index i with 0 <= i < len(sentence) and sentence[i] = c.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_3 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_true : r = true) :
    ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 → OccursIn sentence c := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_true : r = true), ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 → OccursIn sentence c) := by
  sorry

/-- Whenever the function returns a result r with r = false, there exists a byte c with 97 <= c <= 122 such that for every index i with 0 <= i < len(sentence), sentence[i] != c. That is, at least one lowercase English letter does not occur in sentence.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_4 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_false : r = false) :
    ∃ c : Std.U8, 97 ≤ c.val ∧ c.val ≤ 122 ∧
      ∀ (i : Nat) (hi : i < sentence.val.length),
        sentence.val.get ⟨i, hi⟩ ≠ c := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_false : r = false), ∃ c : Std.U8, 97 ≤ c.val ∧ c.val ≤ 122 ∧
      ∀ (i : Nat) (hi : i < sentence.val.length),
        sentence.val.get ⟨i, hi⟩ ≠ c) := by
  sorry

/-- Whenever the function returns a result r with r = true, len(sentence) >= 26.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_5 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_true : r = true) :
    26 ≤ sentence.val.length := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_true : r = true), 26 ≤ sentence.val.length) := by
  sorry

/-- Whenever the function returns a result r and len(sentence) < 26, r = false.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_6 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_short : sentence.val.length < 26) :
    r = false := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_short : sentence.val.length < 26), r = false) := by
  sorry

/-- Whenever the function returns a result r, if there exists a byte c such that for every index i with 0 <= i < len(sentence), sentence[i] = c, then r = false.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_7 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_const : ∃ c : Std.U8, ∀ (i : Nat) (hi : i < sentence.val.length),
      sentence.val.get ⟨i, hi⟩ = c) :
    r = false := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_const : ∃ c : Std.U8, ∀ (i : Nat) (hi : i < sentence.val.length),
      sentence.val.get ⟨i, hi⟩ = c), r = false) := by
  sorry

/-- Whenever the function returns a result r, if for every byte c with 97 <= c <= 122 there exists an index i with 0 <= i < len(sentence) and sentence[i] = c, then r = true.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_8 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_pangram : ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 → OccursIn sentence c) :
    r = true := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_pangram : ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 → OccursIn sentence c), r = true) := by
  sorry

/-- If, for every byte c with 97 <= c <= 122, there exists i with 0 <= i < len(sentence) and sentence[i] = c if and only if there exists j with 0 <= j < len(sentence2) and sentence2[j] = c, then whenever the function returns a result r for sentence and a result r2 for sentence2, r = r2.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122; for the other slice sentence2, 1 <= len(sentence2) <= 1000 and every byte of sentence2 is in 97..122. -/
theorem spec_9 (sentence : Slice Std.U8) (sentence2 : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (h2_len_lo : 1 ≤ sentence2.val.length)
    (h2_len_hi : sentence2.val.length ≤ 1000)
    (h2_lower : ∀ (j : Nat) (hj : j < sentence2.val.length),
      97 ≤ (sentence2.val.get ⟨j, hj⟩).val ∧ (sentence2.val.get ⟨j, hj⟩).val ≤ 122)
    (h_same : ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 →
      (OccursIn sentence c ↔ OccursIn sentence2 c))
    (r : Bool) (r2 : Bool)
    (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_run2 : Aegis.CheckIfPangram.check_if_pangram sentence2 = ok r2) :
    r = r2 := by
  have hs1 := Aegis.CheckIfPangram.check_if_pangram_char sentence h_len_lo h_len_hi h_lower r h_run
  have hs2 := Aegis.CheckIfPangram.check_if_pangram_char sentence2 h2_len_lo h2_len_hi h2_lower r2 h_run2
  -- translate OccursIn to the RHS of check_if_pangram_char
  have heq : (∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 → OccursIn sentence c) ↔
      (∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 → OccursIn sentence2 c) := by
    constructor
    · intro h c hc_lo hc_hi
      exact (h_same c hc_lo hc_hi).mp (h c hc_lo hc_hi)
    · intro h c hc_lo hc_hi
      exact (h_same c hc_lo hc_hi).mpr (h c hc_lo hc_hi)
  have hiff : (r = true) ↔ (r2 = true) := by
    rw [hs1, hs2]
    exact heq
  cases r <;> cases r2 <;> simp_all

theorem spec_9_neg :
    ¬ (∀ (sentence : Slice Std.U8) (sentence2 : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (h2_len_lo : 1 ≤ sentence2.val.length)
    (h2_len_hi : sentence2.val.length ≤ 1000)
    (h2_lower : ∀ (j : Nat) (hj : j < sentence2.val.length),
      97 ≤ (sentence2.val.get ⟨j, hj⟩).val ∧ (sentence2.val.get ⟨j, hj⟩).val ≤ 122)
    (h_same : ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 →
      (OccursIn sentence c ↔ OccursIn sentence2 c))
    (r : Bool) (r2 : Bool)
    (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_run2 : Aegis.CheckIfPangram.check_if_pangram sentence2 = ok r2), r = r2) := by
  sorry

/-- If every lowercase byte that occurs in sentence also occurs in sentence2 (formally, for every c with 97 <= c <= 122, if there exists i with 0 <= i < len(sentence) and sentence[i] = c then there exists j with 0 <= j < len(sentence2) and sentence2[j] = c), then whenever the function returns a result r for sentence and a result r2 for sentence2, r = true implies r2 = true.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122; for the other slice sentence2, 1 <= len(sentence2) <= 1000 and every byte of sentence2 is in 97..122. -/
theorem spec_10 (sentence : Slice Std.U8) (sentence2 : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (h2_len_lo : 1 ≤ sentence2.val.length)
    (h2_len_hi : sentence2.val.length ≤ 1000)
    (h2_lower : ∀ (j : Nat) (hj : j < sentence2.val.length),
      97 ≤ (sentence2.val.get ⟨j, hj⟩).val ∧ (sentence2.val.get ⟨j, hj⟩).val ≤ 122)
    (h_subset : ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 →
      OccursIn sentence c → OccursIn sentence2 c)
    (r : Bool) (r2 : Bool)
    (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_run2 : Aegis.CheckIfPangram.check_if_pangram sentence2 = ok r2)
    (h_true : r = true) :
    r2 = true := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (sentence : Slice Std.U8) (sentence2 : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (h2_len_lo : 1 ≤ sentence2.val.length)
    (h2_len_hi : sentence2.val.length ≤ 1000)
    (h2_lower : ∀ (j : Nat) (hj : j < sentence2.val.length),
      97 ≤ (sentence2.val.get ⟨j, hj⟩).val ∧ (sentence2.val.get ⟨j, hj⟩).val ≤ 122)
    (h_subset : ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 →
      OccursIn sentence c → OccursIn sentence2 c)
    (r : Bool) (r2 : Bool)
    (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_run2 : Aegis.CheckIfPangram.check_if_pangram sentence2 = ok r2)
    (h_true : r = true), r2 = true) := by
  sorry

/-- Let sentence2 be the slice obtained by appending c to the end of sentence. Whenever the function returns a result r for sentence and a result r2 for sentence2, r = r2.
  Preconditions: 1 <= len(sentence) <= 1000; every byte of sentence is in 97..122; c is a byte with 97 <= c <= 122; len(sentence) < 1000; c occurs in sentence (there exists i with 0 <= i < len(sentence) and sentence[i] = c). -/
theorem spec_11 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (c : Std.U8) (hc_lo : 97 ≤ c.val) (hc_hi : c.val ≤ 122)
    (h_len_lt : sentence.val.length < 1000)
    (hc_occ : OccursIn sentence c)
    (sentence2 : Slice Std.U8)
    (h_sentence2 : sentence2.val = sentence.val ++ [c])
    (r : Bool) (r2 : Bool)
    (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_run2 : Aegis.CheckIfPangram.check_if_pangram sentence2 = ok r2) :
    r = r2 := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (c : Std.U8) (hc_lo : 97 ≤ c.val) (hc_hi : c.val ≤ 122)
    (h_len_lt : sentence.val.length < 1000)
    (hc_occ : OccursIn sentence c)
    (sentence2 : Slice Std.U8)
    (h_sentence2 : sentence2.val = sentence.val ++ [c])
    (r : Bool) (r2 : Bool)
    (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_run2 : Aegis.CheckIfPangram.check_if_pangram sentence2 = ok r2), r = r2) := by
  sorry

/-- Whenever the function returns a result r, if exactly 25 distinct byte values c with 97 <= c <= 122 occur in sentence (that is, exactly 25 different lowercase English letters have an occurrence), then r = false.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_12 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_count : distinctLetterCount sentence = 25) :
    r = false := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_count : distinctLetterCount sentence = 25), r = false) := by
  sorry

end AegisSpec.CheckIfPangram
