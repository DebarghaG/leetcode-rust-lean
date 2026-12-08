import Aegis.CheckIfPangram.Code.Funs
import Aeneas.Std

/-
Proof of `spec_8` (check-if-the-sentence-is-pangram).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckIfPangram.Code.Semantics

/-!
# Semantic helper lemmas for `Aegis.CheckIfPangram.check_if_pangram`
-/

open Aeneas.Std Result ControlFlow

namespace Aegis.CheckIfPangram

/-- U8 subtraction where the result does not underflow succeeds. -/
theorem u8_sub_eq_ok (x y : Aeneas.Std.U8) (h : ¬ x.val < y.val) :
    (x - y : Aeneas.Std.Result Aeneas.Std.U8) =
      Result.ok (BitVec.ofNat (UScalarTy.numBits Aeneas.Std.UScalarTy.U8)
        (x.val - y.val)#uscalar) := by
  show Aeneas.Std.UScalar.sub x y = _
  unfold Aeneas.Std.UScalar.sub
  rw [if_neg (by simpa using h)]

/-- Small natural numbers fit below `Usize.max`. -/
theorem small_le_usize_max (n : Nat) (h : n ≤ 255) : n ≤ Usize.max := by
  rw [Usize.max_def, Usize.numBits_eq]
  have hb := System.Platform.eight_le_numBits
  have : (2:ℕ)^8 ≤ 2^System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hb
  omega

/-- The underlying list of `Vec.from` is the given list. -/
theorem vec_from_val {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
    (alloc.vec.Vec.from l h).val = l :=
  Slice.from_val l h

/-- One unfolding step of an Aeneas `loop`. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x; match r with
        | cont a => Aeneas.Std.loop body a
        | done b => Result.ok b) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- `push` always succeeds (in range) and appends. -/
theorem push_eq (v : alloc.vec.Vec Bool) (x : Bool)
    (h : (v.val.length + 1 : Nat) ≤ Usize.max) :
    alloc.vec.Vec.push v x = Result.ok (alloc.vec.Vec.from (v.val.concat x)
        (by simp only [List.length_concat]; exact h)) := by
  unfold Aeneas.Std.alloc.vec.Vec.push
  simp only []
  rw [dif_pos]
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact Or.inr h

/-- `index` at a valid index returns the element (any type). -/
theorem index_eq_ok' {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i =
      Result.ok (v.val.get ⟨i.val, h⟩) := by
  show Aeneas.Std.Slice.index_usize v.slice i = _
  have key : v.slice[i.val]? = Option.some (v.val.get ⟨i.val, h⟩) := by
    show (↑v.slice : List α)[i.val]? = Option.some (v.val.get ⟨i.val, h⟩)
    rw [show (↑v.slice : List α) = v.val from rfl, List.getElem?_eq_getElem h]
    rfl
  unfold Aeneas.Std.Slice.index_usize
  cases hb : v.slice[i.val]? with
  | none => rw [hb] at key; exact absurd key (by simp)
  | some x =>
    rw [key] at hb
    simp only [Option.some.injEq] at hb
    subst hb
    rfl

/-- Reading a `Slice` at a valid index returns the element. -/
theorem slice_index_usize_eq_ok {α : Type} (s : Slice α) (i : Usize)
    (h : i.val < s.val.length) :
    Aeneas.Std.Slice.index_usize s i = Result.ok (s.val.get ⟨i.val, h⟩) := by
  have key : s[i.val]? = Option.some (s.val.get ⟨i.val, h⟩) := by
    show (↑s : List α)[i.val]? = Option.some (s.val.get ⟨i.val, h⟩)
    exact List.getElem?_eq_getElem h
  unfold Aeneas.Std.Slice.index_usize
  cases hb : s[i.val]? with
  | none => rw [hb] at key; exact absurd key (by simp)
  | some x =>
    rw [key] at hb
    simp only [Option.some.injEq] at hb
    subst hb
    rfl

/-- `index` at a valid index returns the element (for `Bool` slices). -/
theorem index_eq_ok (v : alloc.vec.Vec Bool) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v i =
      Result.ok (v.val.get ⟨i.val, h⟩) := by
  show Aeneas.Std.Slice.index_usize v.slice i = _
  have key : v.slice[i.val]? = Option.some (v.val.get ⟨i.val, h⟩) := by
    show (↑v.slice : List Bool)[i.val]? = Option.some (v.val.get ⟨i.val, h⟩)
    rw [show (↑v.slice : List Bool) = v.val from rfl, List.getElem?_eq_getElem h]
    rfl
  unfold Aeneas.Std.Slice.index_usize
  cases hb : v.slice[i.val]? with
  | none => rw [hb] at key; exact absurd key (by simp)
  | some x =>
    rw [key] at hb
    simp only [Option.some.injEq] at hb
    subst hb
    rfl

/-- `i + 1` as a `Usize` result, when in range. -/
theorem uscalar_add_one_eq (i : Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize) = Result.ok (⟨i.val + 1, h⟩ : Usize) := by
  show UScalar.tryMk UScalarTy.Usize (↑i + 1) = _
  unfold UScalar.tryMk UScalar.tryMkOpt
  have hcb : UScalar.check_bounds UScalarTy.Usize (↑i + 1) = true := by
    unfold UScalar.check_bounds; rw [decide_eq_true_eq]; exact h
  simp only [hcb, dif_pos]
  rfl

/-- Specification of `loop0`: it initialises `seen` to a list of `false`s. -/
theorem loop0_spec :
    ∀ (seen : alloc.vec.Vec Bool) (m : Nat) (i : Usize), i.val ≤ 26 → 26 - i.val = m →
      seen.val.length ≤ i.val →
      ∃ w : alloc.vec.Vec Bool, w.val = seen.val ++ List.replicate (26 - i.val) false ∧
        check_if_pangram_loop0 seen i = Result.ok w := by
  intro seen m
  induction m using Nat.strong_induction_on generalizing seen with
  | _ m ih =>
    intro i hi hm hsmall
    unfold check_if_pangram_loop0
    rw [loop_step]
    simp only [check_if_pangram_loop0.body]
    by_cases hlt : i < 26#usize
    · rw [if_pos hlt]
      have hbit : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have hb := System.Platform.eight_le_numBits
        rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl]
        have : (2:ℕ)^8 ≤ 2^System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hb
        omega
      have hpushlen : (seen.val.length + 1 : Nat) ≤ Usize.max := by
        have hbig : (255 : Nat) ≤ Usize.max := small_le_usize_max 255 (le_refl _)
        omega
      rw [push_eq seen false hpushlen, uscalar_add_one_eq i hbit]
      simp only [bind_ok]
      have hi_lt : i.val < 26 := by
        have : i.val < (26#usize).val := by exact hlt
        simpa using this
      have hv : (⟨i.val + 1, hbit⟩ : Usize).val = i.val + 1 := rfl
      obtain ⟨w, hwval, hweq⟩ := ih (seen := alloc.vec.Vec.from (seen.val.concat false) _)
        (26 - (i.val + 1)) (show 26 - (i.val + 1) < m by omega) (⟨i.val + 1, hbit⟩ : Usize)
        (show i.val + 1 ≤ 26 by omega)
        (show 26 - (⟨i.val + 1, hbit⟩ : Usize).val = 26 - (i.val + 1) by rw [hv])
        (by
          rw [hv]
          have hfv : (alloc.vec.Vec.from (seen.val.concat false)
              (by simp only [List.length_concat]; omega)).val = seen.val.concat false :=
            vec_from_val _ _
          rw [hfv] at *
          simp only [List.length_concat]; omega)
      refine ⟨w, ?_, hweq⟩
      rw [hwval, hv]
      have hfv : (alloc.vec.Vec.from (seen.val.concat false)
          (by simp only [List.length_concat]; omega)).val = seen.val.concat false :=
        vec_from_val _ _
      rw [hfv]
      rw [List.concat_eq_append]
      have heq : 26 - i.val = (26 - (i.val + 1)) + 1 := by omega
      rw [heq, List.replicate_succ]
      simp
    · rw [if_neg hlt]
      simp only [bind_ok]
      have hi26 : i.val = 26 := by
        have hlt2 : ¬ i.val < 26 := by intro hc; exact hlt (by exact_mod_cast hc)
        omega
      refine ⟨seen, ?_, rfl⟩
      have h0 : 26 - i.val = 0 := by omega
      rw [h0, List.replicate_zero, List.append_nil]

/-- Mapping over `ok` on the Aeneas Result monad. -/
theorem map_ok_result {α β : Type} (f : α → β) (a : α) :
    (f <$> (Result.ok a : Aeneas.Std.Result α)) = Result.ok (f a) := by
  rw [map_eq_pure_bind]
  exact Aeneas.Std.bind_tc_ok a (fun y => pure (f y))

/-- The underlying list of `Slice.set v i x` is `List.set v.val i x`. -/
theorem set_val_eq {α : Type} (v : Slice α) (i : Nat) (x : α) :
    (Aeneas.Std.Slice.setAtNat v i x).val = List.set v.val i x :=
  Slice.from_val _ _

/-- `index_mut` at a valid index returns the value and a `set` function whose
    underlying list is `List.set v.val pos.val x`. -/
theorem index_mut_eq_ok {α : Type} (v : alloc.vec.Vec α)
    (pos : Usize) (h : pos.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v pos =
      Result.ok (v.val.get ⟨pos.val, h⟩,
        fun x => (⟨Aeneas.Std.Slice.set v.slice pos x⟩ : alloc.vec.Vec α)) := by
  unfold Aeneas.Std.alloc.vec.Vec.index_mut
  show (_ : Result (α × (α → alloc.vec.Vec α))) = _
  have : (core.slice.index.SliceIndexUsizeSlice α).index_mut pos v.slice
      = Aeneas.Std.Slice.index_mut_usize v.slice pos := rfl
  rw [this, Aeneas.Std.Slice.index_mut_usize, slice_index_usize_eq_ok v.slice pos h]
  simp
  rw [map_ok_result]
  rfl

/-- Specification of `loop2`: if every letter position in `seen` is `true`, it
    returns `true`. -/
theorem loop2_all_true :
    ∀ (m : Nat) (seen : alloc.vec.Vec Bool) (j : Usize), 26 - j.val = m →
      seen.val.length = 26 → (∀ (k : Nat) (hk : k < 26), seen.val[k]? = Option.some true) →
      check_if_pangram_loop2 seen j = Result.ok true := by
  intro m seen j hm hlen hall
  induction m using Nat.strong_induction_on generalizing j with
  | _ m ih =>
    unfold check_if_pangram_loop2
    rw [loop_step]
    simp only [check_if_pangram_loop2.body]
    by_cases hlt : j < 26#usize
    · rw [if_pos hlt]
      have hj_lt : j.val < 26 := by
        have : j.val < (26#usize).val := by exact hlt
        simpa using this
      rw [index_eq_ok seen j (by rw [hlen]; exact hj_lt)]
      have hval := hall j.val hj_lt
      have hget : seen.val.get ⟨j.val, by rw [hlen]; exact hj_lt⟩ = true := by
        have := hval
        rw [List.getElem?_eq_getElem (by rw [hlen]; exact hj_lt)] at this
        exact Option.some_inj.mp this
      rw [hget]
      have hbit : j.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have hb := System.Platform.eight_le_numBits
        rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl]
        have : (2:ℕ)^8 ≤ 2^System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hb
        omega
      rw [uscalar_add_one_eq j hbit]
      simp only [bind_ok, reduceDIte, ite_true]
      show check_if_pangram_loop2 seen (⟨j.val + 1, hbit⟩ : Usize) = Result.ok true
      exact ih (26 - (j.val + 1)) (by omega) (⟨j.val + 1, hbit⟩ : Usize)
        (by simp only [show (⟨j.val + 1, hbit⟩ : Usize).val = j.val + 1 from rfl])
    · rw [if_neg hlt]
      simp only [bind_ok]

theorem uscalar_cast_val {src_ty : UScalarTy} (tgt_ty : UScalarTy) (x : UScalar src_ty)
    (hle : UScalarTy.numBits src_ty ≤ UScalarTy.numBits tgt_ty) :
    (UScalar.cast tgt_ty x).val = x.val := by
  show (BitVec.zeroExtend (UScalarTy.numBits tgt_ty)
      (UScalar.bv x)).toNat = x.val
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le hle]
  rfl

/-- `lift` on the Aeneas Result monad succeeds. -/
theorem lift_eq_ok {α : Type} (a : α) :
    (lift a : Aeneas.Std.Result α) = Result.ok a := rfl

/-- Specification of `loop1`: starting from `seen` with prefix `[0, idx)` already
    processed, after processing the suffix `[idx, len)` the result `w` has every
    position `k < 26` set to `true` exactly when the letter `97 + k` occurs in
    the whole sentence. -/
theorem loop1_spec (sentence : Slice Aeneas.Std.U8)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122) :
    ∀ (m : Nat) (seen : alloc.vec.Vec Bool) (idx : Usize), idx.val ≤ sentence.val.length →
      sentence.val.length - idx.val = m → seen.val.length = 26 →
      (∀ (k : Nat) (hk : k < 26),
        (seen.val[k]? = Option.some true ↔
          ∃ (i : Nat) (hi : i < sentence.val.length),
            i < idx.val ∧ (sentence.val.get ⟨i, hi⟩).val = 97 + k)) →
      ∃ w : alloc.vec.Vec Bool,
        w.val.length = 26 ∧
        (∀ (k : Nat) (hk : k < 26),
          (w.val[k]? = Option.some true ↔
            ∃ (i : Nat) (hi : i < sentence.val.length),
              (sentence.val.get ⟨i, hi⟩).val = 97 + k)) ∧
          check_if_pangram_loop1 sentence seen idx = Result.ok w := by
  intro m seen idx hidxle hm hlen hinv
  induction m using Nat.strong_induction_on generalizing seen idx with
  | _ m ih =>
    by_cases hlt : idx < Slice.len sentence
    · -- STEP branch
      have idx_lt : idx.val < sentence.val.length := by
        simpa [Slice.len] using hlt
      obtain ⟨hlo, hhi⟩ := h_lower idx.val idx_lt
      have hc97 : sentence.val.get ⟨idx.val, idx_lt⟩ ≥ 97#u8 := by
        show 97 ≤ (sentence.val.get ⟨idx.val, idx_lt⟩).val
        exact hlo
      have hc122 : sentence.val.get ⟨idx.val, idx_lt⟩ ≤ 122#u8 := by
        show (sentence.val.get ⟨idx.val, idx_lt⟩).val ≤ 122
        exact hhi
      -- The value of `c` processed in this step.
      set c := sentence.val.get ⟨idx.val, idx_lt⟩ with hc_def
      have hp_lt : c.val - 97 < 26 := by omega
      -- reduce the U8 subtraction bind
      have hsub : (c - 97#u8 : Aeneas.Std.Result Aeneas.Std.U8) =
          Result.ok (BitVec.ofNat (UScalarTy.numBits Aeneas.Std.UScalarTy.U8)
            (c.val - 97)#uscalar) := u8_sub_eq_ok c 97#u8 (by simp; omega)
      -- value of the position
      set i1 : Aeneas.Std.U8 := BitVec.ofNat (UScalarTy.numBits Aeneas.Std.UScalarTy.U8)
        (c.val - 97)#uscalar with hi1_def
      have hi1_val : i1.val = c.val - 97 := by
        have h := BitVec.toNat_ofNat (c.val - 97) (UScalarTy.numBits Aeneas.Std.UScalarTy.U8)
        unfold UScalar.val
        show (BitVec.ofNat (UScalarTy.numBits Aeneas.Std.UScalarTy.U8)
          (c.val - 97)#uscalar).bv.toNat = c.val - 97
        rw [h]
        have h8 : UScalarTy.numBits Aeneas.Std.UScalarTy.U8 = 8 := rfl
        rw [h8]
        omega
      have hcast_val : (UScalar.cast Aeneas.Std.UScalarTy.Usize i1).val = c.val - 97 := by
        rw [uscalar_cast_val]
        · exact hi1_val
        · show UScalarTy.numBits Aeneas.Std.UScalarTy.U8 ≤ UScalarTy.numBits Aeneas.Std.UScalarTy.Usize
          rw [show UScalarTy.numBits Aeneas.Std.UScalarTy.U8 = 8 from rfl,
            show UScalarTy.numBits Aeneas.Std.UScalarTy.Usize = System.Platform.numBits from rfl]
          have hb := System.Platform.eight_le_numBits
          omega
      -- position bound
      have hpos_lt : (UScalar.cast Aeneas.Std.UScalarTy.Usize i1).val < seen.val.length := by
        rw [hcast_val, hlen]; omega
      -- bound for `idx + 1`
      have hbit : idx.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have hlenb : sentence.val.length ≤ Usize.max := Slice.property sentence
        rw [Usize.max_def, Usize.numBits_eq] at hlenb
        rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl]
        have : idx.val + 1 ≤ sentence.val.length := by omega
        have hpos2 : 1 ≤ 2 ^ System.Platform.numBits := Nat.one_le_two_pow
        omega
      -- the updated seen and position
      set pos : Usize := UScalar.cast Aeneas.Std.UScalarTy.Usize i1 with hpos_def
      set seen1 : alloc.vec.Vec Bool :=
        (⟨Aeneas.Std.Slice.set seen.slice pos true⟩ : alloc.vec.Vec Bool) with hseen1_def
      -- The single step of loop1 recurses onto `(seen1, idx1)`.
      have hstep : check_if_pangram_loop1 sentence seen idx
          = check_if_pangram_loop1 sentence seen1
              (⟨idx.val + 1, hbit⟩ : Usize) := by
        have hbody : check_if_pangram_loop1.body sentence seen idx
            = Result.ok (cont (seen1, (⟨idx.val + 1, hbit⟩ : Usize))) := by
          unfold check_if_pangram_loop1.body
          rw [if_pos hlt, slice_index_usize_eq_ok sentence idx idx_lt, bind_ok]
          rw [if_pos hc97, if_pos hc122]
          rw [show (sentence.val.get ⟨idx.val, idx_lt⟩ - 97#u8 :
              Aeneas.Std.Result Aeneas.Std.U8) = Result.ok i1 by rw [← hc_def]; exact hsub]
          simp only [bind_ok]
          rw [lift_eq_ok]
          simp only [bind_ok]
          rw [index_mut_eq_ok seen (UScalar.cast Aeneas.Std.UScalarTy.Usize i1) hpos_lt]
          rw [show (idx + 1#usize : Aeneas.Std.Result Usize) =
              Result.ok (⟨idx.val + 1, hbit⟩ : Usize) from uscalar_add_one_eq idx hbit]
          simp
          rfl
        show Aeneas.Std.loop
            (fun (seen1, idx1) => check_if_pangram_loop1.body sentence seen1 idx1)
            (seen, idx) =
          Aeneas.Std.loop
            (fun (seen1, idx1) => check_if_pangram_loop1.body sentence seen1 idx1)
            (seen1, (⟨idx.val + 1, hbit⟩ : Usize))
        rw [loop_step (fun (seen1, idx1) => check_if_pangram_loop1.body sentence seen1 idx1)
            (seen, idx)]
        simp only [hbody]
        simp only [bind_ok]
      have hset_len : seen1.val.length = 26 := by
        show (Aeneas.Std.Slice.set seen.slice pos true).val.length = 26
        rw [show (Aeneas.Std.Slice.set seen.slice pos true).val = List.set seen.val pos.val true
          from set_val_eq seen.slice pos.val true]
        rw [List.length_set]; exact hlen
      -- new invariant for seen1 at idx+1
      have hinv1 : ∀ (k : Nat) (hk : k < 26),
          (seen1.val[k]? = Option.some true ↔
            ∃ (i : Nat) (hi : i < sentence.val.length),
              i < (⟨idx.val + 1, hbit⟩ : Usize).val ∧
                (sentence.val.get ⟨i, hi⟩).val = 97 + k) := by
        intro k hk
        have hseen1val : seen1.val = List.set seen.val pos.val true := by
          rw [hseen1_def]
          exact set_val_eq seen.slice pos.val true
        have hidxval : (⟨idx.val + 1, hbit⟩ : Usize).val = idx.val + 1 := rfl
        constructor
        · intro hget
          -- seen1[k]? = some true
          by_cases hkp : k = pos.val
          · -- position k = pos.val; set to true, witness is idx
            subst hkp
            refine ⟨idx.val, idx_lt, ?_, ?_⟩
            · omega
            · show (sentence.val.get ⟨idx.val, idx_lt⟩).val = 97 + pos.val
              rw [← hc_def, hcast_val]; omega
          · -- k ≠ pos.val; comes from old seen
            have hne : seen1.val[k]? = seen.val[k]? := by
              rw [hseen1val, List.getElem?_set_ne (i := pos.val) (j := k) (Ne.symm hkp)]
            rw [hne] at hget
            rw [hinv k hk] at hget
            obtain ⟨i, hi, hilt, heq⟩ := hget
            refine ⟨i, hi, ?_, heq⟩
            omega
        · rintro ⟨i, hi, hilt, heq⟩
          -- letter 97+k occurs at i < idx+1
          by_cases hkp : k = pos.val
          · -- k = pos.val → set position is true
            subst hkp
            have hseen1val : seen1.val = List.set seen.val pos.val true := by
              rw [hseen1_def]
              exact set_val_eq seen.slice pos.val true
            rw [hseen1val, List.getElem?_set_self hpos_lt]
          · -- k ≠ pos.val → comes from old seen
            have hik : i ≠ idx.val := by
              intro hieq
              apply hkp
              subst hieq
              have hgc : sentence.val.get ⟨idx.val, hi⟩ = c := by rw [← hc_def]
              have hcval : c.val = 97 + k := by rw [← hgc]; exact heq
              rw [hcast_val]; omega
            have hlt_idx : i < idx.val := by
              have hv : (⟨idx.val + 1, hbit⟩ : Usize).val = idx.val + 1 := rfl
              rw [hv] at hilt
              omega
            have hne : seen1.val[k]? = seen.val[k]? := by
              rw [hseen1val, List.getElem?_set_ne (i := pos.val) (j := k) (Ne.symm hkp)]
            rw [hne, hinv k hk]
            exact ⟨i, hi, hlt_idx, heq⟩
      -- apply the induction hypothesis
      obtain ⟨w, hw_len, hw_prop, hweq⟩ := ih (sentence.val.length - (idx.val + 1))
        (show sentence.val.length - (idx.val + 1) < m by omega)
        seen1 (⟨idx.val + 1, hbit⟩ : Usize)
        (show (⟨idx.val + 1, hbit⟩ : Usize).val ≤ sentence.val.length by
          show idx.val + 1 ≤ sentence.val.length; omega)
        (show sentence.val.length - (⟨idx.val + 1, hbit⟩ : Usize).val =
            sentence.val.length - (idx.val + 1) by rfl)
        hset_len
        hinv1
      exact ⟨w, hw_len, hw_prop, hstep.trans hweq⟩
    · -- TERMINATION branch
      unfold check_if_pangram_loop1
      rw [loop_step]
      simp only [check_if_pangram_loop1.body]
      rw [if_neg hlt]
      simp only [bind_ok]
      have hidx_ge : sentence.val.length ≤ idx.val := by
        by_contra hcon
        push_neg at hcon
        exact hlt (by simpa [Slice.len] using hcon)
      have hidx_eq : idx.val = sentence.val.length := le_antisymm hidxle hidx_ge
      refine ⟨seen, hlen, ?_, rfl⟩
      intro k hk
      rw [hinv k hk]
      constructor
      · rintro ⟨i, hi, _, heq⟩
        exact ⟨i, hi, heq⟩
      · rintro ⟨i, hi, heq⟩
        exact ⟨i, hi, lt_of_lt_of_le hi (le_of_eq hidx_eq.symm), heq⟩

end Aegis.CheckIfPangram

end -- Aegis.CheckIfPangram.Code.Semantics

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
  -- Step 1: run loop0 to initialise `seen` to a block of 26 `false`s.
  obtain ⟨w0, hw0_val, hw0_eq⟩ :=
    Aegis.CheckIfPangram.loop0_spec (alloc.vec.Vec.new Bool) 26 (0#usize)
      (by decide) (by decide) (by simp)
  -- `new Bool` has length 0, so `w0` is `replicate 26 false`, length 26.
  have hw0_len : w0.val.length = 26 := by
    rw [hw0_val]; simp
  -- Step 2: run loop1 from index 0. The invariant at index 0 is vacuous.
  obtain ⟨w, hw_len, hw_prop, hw1_eq⟩ :=
    Aegis.CheckIfPangram.loop1_spec sentence h_lower
      (sentence.val.length) w0 (0#usize) (Nat.zero_le _) (by simp) hw0_len (by
        intro k hk
        have hzero : (0#usize : Usize).val = 0 := rfl
        constructor
        · intro hget
          -- w0[k]? = some true, but w0 is all false: contradiction
          rw [hw0_val] at hget
          have hnew : (alloc.vec.Vec.new Bool).val = [] := by simp
          rw [hnew] at hget
          have hval : (([] : List Bool) ++ List.replicate (26 - (0#usize : Usize).val) false)[k]?
              = Option.some false := by
            rw [List.nil_append, List.getElem?_replicate, if_pos (by omega)]
          rw [hval] at hget
          exact absurd hget (by decide)
        · rintro ⟨i, hi, hilt, _⟩
          rw [hzero] at hilt
          exact absurd hilt (by omega))
  -- Step 3: every letter position in `w` is `true` because the sentence is a
  -- pangram.
  have hall : ∀ (k : Nat) (hk : k < 26), w.val[k]? = Option.some true := by
    intro k hk
    -- the letter c = 97 + k, built the same way the loops' subtraction produces it
    set c : Std.U8 := BitVec.ofNat (UScalarTy.numBits UScalarTy.U8) (97 + k) #uscalar with hc_def
    have hc_val : c.val = 97 + k := by
      have h := BitVec.toNat_ofNat (97 + k) (UScalarTy.numBits UScalarTy.U8)
      show (BitVec.ofNat (UScalarTy.numBits UScalarTy.U8) (97 + k) #uscalar).bv.toNat = 97 + k
      rw [h]
      have h8 : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
      rw [h8]
      omega
    have hbnd : c.val < 2 ^ UScalarTy.U8.numBits := by
      rw [hc_val, show UScalarTy.U8.numBits = 8 from rfl]; omega
    obtain ⟨i, hi, hgeq⟩ := h_pangram c (by rw [hc_val]; omega) (by rw [hc_val]; omega)
    have hocc : ∃ (i : Nat) (hi : i < sentence.val.length),
        (sentence.val.get ⟨i, hi⟩).val = 97 + k := by
      refine ⟨i, hi, ?_⟩
      rw [hgeq]; exact hc_val
    exact (hw_prop k hk).mpr hocc
  -- Step 4: run loop2 to conclude the result is `true`.
  have hloop2 :=
    Aegis.CheckIfPangram.loop2_all_true 26 w (0#usize) (by decide) hw_len hall
  -- Combine with the execution: chain the three loops.
  have hr : Aegis.CheckIfPangram.check_if_pangram sentence = Result.ok true := by
    show (Aeneas.Std.bind (Aegis.CheckIfPangram.check_if_pangram_loop0
            (alloc.vec.Vec.new Bool) 0#usize)
          (fun seen => Aeneas.Std.bind (Aegis.CheckIfPangram.check_if_pangram_loop1
              sentence seen 0#usize)
            (fun seen1 => Aegis.CheckIfPangram.check_if_pangram_loop2 seen1 0#usize)))
          = Result.ok true
    rw [hw0_eq]
    simp only [Aeneas.Std.bind_ok]
    rw [hw1_eq]
    simp only [Aeneas.Std.bind_ok]
    rw [hloop2]
  -- Conclude r = true by injectivity of `ok`.
  have hrr : r = true := by
    have htrans : (Result.ok r : Aeneas.Std.Result Bool) = Result.ok true :=
      h_run.symm.trans hr
    exact (Result.ok.injEq .. ▸ htrans)
  exact hrr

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
  sorry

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
