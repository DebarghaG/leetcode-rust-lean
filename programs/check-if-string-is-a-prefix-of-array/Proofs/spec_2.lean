import Aegis.IsPrefixString.Code.Funs
import Aeneas

/-
Proof of `spec_2` (check-if-string-is-a-prefix-of-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsPrefixStringOk

/-!
# Termination (no-failure) of `is_prefix_string`

This module proves that the two loops defining `is_prefix_string` always return
a success value (`ok`), under the size preconditions of the specification.  The
key observation is that every loop body evaluation returns `ok` of some control
value, because all array indexing is provably in bounds, and the well-founded
relations below strictly decrease along every `cont` transition.
-/

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.IsPrefixString

namespace Dev

/-- One unfolding step of `Aeneas.Std.loop`. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x
          match r with
            | cont y => Aeneas.Std.loop body y
            | done y => ok y) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-- If every step of the loop returns a value, and the well-founded relation `R`
decreases along `cont`-transitions, then the loop terminates to a success value. -/
theorem loop_exists_ok {α β : Type} (body : α → Result (ControlFlow α β))
    (R : α → α → Prop) [WellFounded R] (x : α)
    (hbody : ∀ z, ∃ c, body z = ok c)
    (hstep : ∀ z y, body z = ok (cont y) → R y z) :
    ∃ r, Aeneas.Std.loop body x = ok r := by
  induction x using WellFounded.induction with
  | hwf => exact ‹WellFounded R›
  | h x IH =>
    obtain ⟨c, hc⟩ := hbody x
    rw [loop_step body x, hc]
    simp only [bind_ok]
    cases c with
    | cont y =>
      have hR : R y x := hstep x y hc
      exact IH y hR
    | done y => exact ⟨y, rfl⟩

/-- In-bounds characterization of `Slice.index_usize`. -/
theorem index_usize_eq_ok {α : Type} (v : Slice α) (i : Usize) (h : i < v.len) :
    Slice.index_usize v i = ok (v.val[↑i]) := by
  have hb : (↑i : Nat) < v.val.length := h
  unfold Slice.index_usize
  rw [show v[i]? = some (v.val[↑i]) from List.getElem?_eq_getElem hb]
  rfl

/-- Out-of-bounds characterization of `Slice.index_usize`. -/
theorem index_usize_eq_fail {α : Type} (v : Slice α) (i : Usize) (h : ¬ i < v.len) :
    Slice.index_usize v i = fail Error.arrayOutOfBounds := by
  have hb : v.val.length ≤ (↑i : Nat) := not_lt.mp h
  unfold Slice.index_usize
  rw [show v[i]? = none from List.getElem?_eq_none hb]

/-- `UScalar.add a b` returns `ok` of the sum when the sum fits in the scalar. -/
theorem uscalar_add_eq_ok {ty : UScalarTy} (a b : UScalar ty)
    (hb : a.val + b.val < 2 ^ ty.numBits) :
    ∃ v, UScalar.add a b = ok v ∧ v.val = a.val + b.val := by
  have hcb : UScalar.check_bounds ty (a.val + b.val) = true := by
    unfold UScalar.check_bounds; rw [decide_eq_true_eq]; exact hb
  refine ⟨⟨a.val + b.val, by omega⟩, ?_, rfl⟩
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  rw [dif_pos hcb]
  rfl

/-- The inner loop body returns a value on every state, provided `n ≤ s.length`
and `wlen = w.length` (so that all indexing is in bounds). -/
theorem inner_body_eq_ok (s : Slice U8) (n : Usize) (w : alloc.vec.Vec U8)
    (wlen : Usize) (pos : Usize) (j : Usize) (mismatch : Bool)
    (hns : n.val ≤ s.val.length) (hwlen : wlen.val = w.val.length)
    (hslen : s.val.length ≤ 1000) (hwlen_le : wlen.val ≤ 20) :
    ∃ c, is_prefix_string_loop0_loop0.body s n w wlen pos j mismatch = ok c := by
  unfold is_prefix_string_loop0_loop0.body
  split_ifs with hj hm hp
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · have hposn : pos < n := not_le.mp hp
    have hb : (↑pos : Nat) < s.val.length := lt_of_lt_of_le (by exact_mod_cast hposn) hns
    have hx : ∃ x, Slice.index_usize s pos = ok x := by
      have heq : s[pos]? = some (s.val[↑pos]) := List.getElem?_eq_getElem hb
      unfold Slice.index_usize
      rw [heq]; exact ⟨_, rfl⟩
    have hjb : (↑j : Nat) < w.val.length := by
      have : (↑j : Nat) < wlen.val := hj
      omega
    have hy : ∃ y, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) w j = ok y := by
      have heq : w.slice[j]? = some (w.slice.val[↑j]) := List.getElem?_eq_getElem hjb
      refine ⟨w.slice.val[↑j], ?_⟩
      show w.slice.index_usize j = _
      unfold Slice.index_usize
      rw [heq]
    obtain ⟨x, hx⟩ := hx
    obtain ⟨y, hy⟩ := hy
    -- The two scalar additions in the body are in bounds (values stay ≤ 1001).
    have hbits : (32 : Nat) ≤ UScalarTy.Usize.numBits := by
      show (32 : Nat) ≤ System.Platform.numBits
      exact System.Platform.le_numBits
    have hp1 : (1#usize : Usize).val = 1 := rfl
    have hb1 : pos.val + (1#usize : Usize).val < 2 ^ UScalarTy.Usize.numBits := by
      have h8 : pos.val ≤ 1000 := by
        have : pos.val < n.val := hposn
        omega
      have h2 : (1001 : Nat) ≤ 2 ^ 32 := by norm_num
      have : (2 : Nat) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hbits
      omega
    have hb2 : j.val + (1#usize : Usize).val < 2 ^ UScalarTy.Usize.numBits := by
      have hj : j.val ≤ 20 := by omega
      have h2 : (1001 : Nat) ≤ 2 ^ 32 := by norm_num
      have : (2 : Nat) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hbits
      omega
    obtain ⟨v1, hv1, hv1eq⟩ := uscalar_add_eq_ok pos (1#usize) hb1
    obtain ⟨v2, hv2, hv2eq⟩ := uscalar_add_eq_ok j (1#usize) hb2
    rw [hx, hy]
    simp only [bind_ok]
    rw [show (pos + 1#usize : Result Usize) = UScalar.add pos (1#usize) from rfl,
        show (j + 1#usize : Result Usize) = UScalar.add j (1#usize) from rfl, hv1, hv2]
    simp only [bind_ok]
    by_cases hxy : x = y
    · refine ⟨cont (v1, v2, mismatch), ?_⟩
      rw [if_neg (by simp [hxy])]
    · refine ⟨cont (pos, j, true), ?_⟩
      rw [if_pos (by simp [hxy])]
  · exact ⟨_, rfl⟩

/-- The inner loop returns a success value on every state, under the size
preconditions. -/
theorem inner_loop_ok (s : Slice U8) (n : Usize) (w : alloc.vec.Vec U8)
    (wlen : Usize) (pos : Usize) (j : Usize) (mismatch : Bool)
    (hns : n.val ≤ s.val.length) (hwlen : wlen.val = w.val.length)
    (hslen : s.val.length ≤ 1000) (hwlen_le : wlen.val ≤ 20) :
    ∃ r, is_prefix_string_loop0_loop0 s n pos w wlen j mismatch = ok r := by
  -- Measure: if mismatch then 0 else wlen.val - j.val; strictly decreases.
  let μ : (Usize × Usize × Bool) → Nat :=
    fun p => if p.2.2 then 0 else wlen.val - p.2.1.val
  have hwf : WellFounded (fun a b => μ a < μ b) :=
    InvImage.wf μ (wellFounded_lt)
  refine loop_exists_ok
    (fun p => is_prefix_string_loop0_loop0.body s n w wlen p.1 p.2.1 p.2.2)
    (fun a b => μ a < μ b) ⟨pos, j, mismatch⟩ ?_ ?_
  · intro z
    exact inner_body_eq_ok s n w wlen z.1 z.2.1 z.2.2 hns hwlen hslen hwlen_le
  · intro z y hz
    obtain ⟨p1, p2, p3⟩ := z
    -- The body at z returns ok (cont y); analyze the cont-target.
    have key : μ y < μ (p1, p2, p3) := by
      unfold is_prefix_string_loop0_loop0.body at hz
      split_ifs at hz with hj hm hp hxy
      · exact absurd hz (by simp)  -- A: ¬j<wlen, done
      · -- B: cont (p1, p2, true)
        have hy : y = (p1, p2, true) := by
          have h1 := ok.injEq.mp hz
          injection h1 with h2
          exact h2.symm
        subst hy; simp only [μ]; rw [if_neg hm]; simp; omega
      · -- C: indexing branch, inner if present
        have hposn : p1 < n := not_le.mp hp
        have hb : (↑p1 : Nat) < s.val.length :=
          lt_of_lt_of_le (by exact_mod_cast hposn) hns
        have hjb : (↑p2 : Nat) < w.val.length := by
          have : (↑p2 : Nat) < wlen.val := hj
          omega
        have hx : ∃ x, Slice.index_usize s p1 = ok x := by
          have heq : s[p1]? = some (s.val[↑p1]) := List.getElem?_eq_getElem hb
          unfold Slice.index_usize
          rw [heq]; exact ⟨_, rfl⟩
        have hyidx : ∃ y, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) w p2 = ok y := by
          have heq : w.slice[p2]? = some (w.slice.val[↑p2]) := List.getElem?_eq_getElem hjb
          refine ⟨w.slice.val[↑p2], ?_⟩
          show w.slice.index_usize p2 = _
          unfold Slice.index_usize
          rw [heq]
        obtain ⟨x, hx⟩ := hx
        obtain ⟨yy, hyidx⟩ := hyidx
        have hbits : (32 : Nat) ≤ UScalarTy.Usize.numBits := by
          show (32 : Nat) ≤ System.Platform.numBits
          exact System.Platform.le_numBits
        have hp1 : (1#usize : Usize).val = 1 := rfl
        have hb1 : p1.val + (1#usize : Usize).val < 2 ^ UScalarTy.Usize.numBits := by
          have h8 : p1.val ≤ 1000 := by
            have : p1.val < n.val := hposn
            omega
          have h2 : (1001 : Nat) ≤ 2 ^ 32 := by norm_num
          have : (2 : Nat) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
            Nat.pow_le_pow_right (by norm_num) hbits
          omega
        have hb2 : p2.val + (1#usize : Usize).val < 2 ^ UScalarTy.Usize.numBits := by
          have hj2 : p2.val ≤ 20 := by omega
          have h2 : (1001 : Nat) ≤ 2 ^ 32 := by norm_num
          have : (2 : Nat) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
            Nat.pow_le_pow_right (by norm_num) hbits
          omega
        obtain ⟨v1, hv1, hv1eq⟩ := uscalar_add_eq_ok p1 (1#usize) hb1
        obtain ⟨v2, hv2, hv2eq⟩ := uscalar_add_eq_ok p2 (1#usize) hb2
        rw [hx, hyidx] at hz
        simp only [bind_ok] at hz
        rw [show (p1 + 1#usize : Result Usize) = UScalar.add p1 (1#usize) from rfl,
            show (p2 + 1#usize : Result Usize) = UScalar.add p2 (1#usize) from rfl,
            hv1, hv2] at hz
        simp only [bind_ok] at hz
        split_ifs at hz with hxxy
        · -- inner if true: cont (p1, p2, true)
          have hy : y = (p1, p2, true) := by
            have h1 := ok.injEq.mp hz
            injection h1 with h2
            exact h2.symm
          subst hy
          have hm' : ¬ p3 = true := hm
          simp only [μ]; split_ifs with hp3 <;> omega
        · -- inner if false: cont (v1, v2, p3)
          have hy : y = (v1, v2, p3) := by
            have h1 := ok.injEq.mp hz
            injection h1 with h2
            exact h2.symm
          subst hy
          have hm' : ¬ p3 = true := hm
          simp only [μ]; split_ifs with hp3 <;> omega
      · exact absurd hz (by simp)  -- D: impossible fallback
    exact key

/-- The outer loop body returns a value on every state, provided `i < words.len`
and the size preconditions hold. -/
theorem outer_body_eq_ok (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (n : Usize) (pos : Usize) (i : Usize) (result : Bool) (finished : Bool)
    (hns : n.val ≤ s.val.length)
    (hslen : s.val.length ≤ 1000)
    (hwords_len : words.val.length ≤ 100)
    (hword_len : ∀ k (hk : k < words.val.length),
      (words.val[k]).val.length ≤ 20) :
    ∃ c, is_prefix_string_loop0.body s words n pos i result finished = ok c := by
  unfold is_prefix_string_loop0.body
  dsimp only
  by_cases hi : i < words.len
  case pos =>
    -- i < words.len, indexing in bounds
    have hwb : (↑i : Nat) < words.val.length := hi
    have hx : Slice.index_usize words i = ok (words.val[↑i]) := by
      have heq : words[i]? = some (words.val[↑i]) := List.getElem?_eq_getElem hwb
      unfold Slice.index_usize
      rw [heq]
    set w : alloc.vec.Vec U8 := words.val[↑i] with hwdef
    rw [if_pos hi]
    rw [hx]
    simp only [bind_ok]
    -- w = words.val[i]; its length ≤ 20
    have hwlen_le : (alloc.vec.Vec.len w).val ≤ 20 := by
      show w.val.length ≤ 20
      exact hword_len i hi
    -- inner loop always returns ok
    have hinner : ∃ r,
        is_prefix_string_loop0_loop0 s n pos w (alloc.vec.Vec.len w) 0#usize false
          = ok r :=
      inner_loop_ok s n w (alloc.vec.Vec.len w) pos 0#usize false
        hns rfl hslen hwlen_le
    obtain ⟨r, hr⟩ := hinner
    rw [hr]
    simp only [bind_ok]
    by_cases hf : finished = true
    · rw [if_pos hf]; exact ⟨_, rfl⟩
    · rw [if_neg hf]
      have hbits : (32 : Nat) ≤ UScalarTy.Usize.numBits := by
        show (32 : Nat) ≤ System.Platform.numBits
        exact System.Platform.le_numBits
      have hp1' : (1#usize : Usize).val = 1 := rfl
      have hb1 : i.val + (1#usize : Usize).val < 2 ^ UScalarTy.Usize.numBits := by
        have hi20 : i.val ≤ 100 := by
          have hival : i.val < words.val.length := hi
          omega
        have h2 : (1001 : Nat) ≤ 2 ^ 32 := by norm_num
        have : (2 : Nat) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
          Nat.pow_le_pow_right (by norm_num) hbits
        omega
      obtain ⟨i2, hi2, hi2eq⟩ := uscalar_add_eq_ok i (1#usize) hb1
      rw [show (i + 1#usize : Result Usize) = UScalar.add i (1#usize) from rfl,
          hi2]
      simp only [bind_ok]
      rcases r with ⟨pos1, mismatch⟩
      show ∃ c, (if mismatch = true then ok (cont (pos1, i, result, true))
          else if pos1 = n then ok (cont (pos1, i, true, true))
          else ok (cont (pos1, i2, result, finished))) = ok c
      split_ifs with hm hpn
      · exact ⟨_, rfl⟩  -- mismatch true
      · exact ⟨_, rfl⟩  -- pos1 = n
      · exact ⟨_, rfl⟩  -- else
  case neg =>
    rw [if_neg hi]; exact ⟨_, rfl⟩  -- ¬ i < words.len

/-- The outer loop returns a success value on every state, under the size
preconditions. -/
theorem outer_loop_ok (s : Slice U8) (words : Slice (alloc.vec.Vec U8))
    (n : Usize) (pos : Usize) (i : Usize) (result : Bool) (finished : Bool)
    (hin : i < words.len) (hns : n.val ≤ s.val.length)
    (hslen : s.val.length ≤ 1000)
    (hwords_len : words.val.length ≤ 100)
    (hword_len : ∀ k (hk : k < words.val.length),
      (words.val[k]).val.length ≤ 20) :
    ∃ r, is_prefix_string_loop0 s words n pos i result finished = ok r := by
  -- Measure: if finished then 0 else words.val.length - i.val; strictly decreases.
  let μ : (Usize × Usize × Bool × Bool) → Nat :=
    fun p => if p.2.2.2 then 0 else words.val.length - p.2.1.val
  have hwf : WellFounded (fun a b => μ a < μ b) :=
    InvImage.wf μ (wellFounded_lt)
  refine loop_exists_ok
    (fun p => is_prefix_string_loop0.body s words n p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun a b => μ a < μ b) ⟨pos, i, result, finished⟩ ?_ ?_
  · intro z
    exact outer_body_eq_ok s words n z.1 z.2.1 z.2.2.1 z.2.2.2 hns hslen hwords_len hword_len
  · intro z y hz
    obtain ⟨p1, p2, p3, p4⟩ := z
    have key : μ y < μ (p1, p2, p3, p4) := by
      unfold is_prefix_string_loop0.body at hz
      dsimp only at hz
      by_cases hi : p2 < words.len
      · rw [if_pos hi] at hz
        by_cases hf : p4 = true
        · rw [if_pos hf] at hz; exact absurd hz (by simp)  -- finished → done
        · rw [if_neg hf] at hz
          -- Reduce the inner bind so the inner ifs become visible.
          have hwlen_le : (alloc.vec.Vec.len (words.val[↑p2])).val ≤ 20 :=
            hword_len p2 hi
          rw [index_usize_eq_ok words p2 hi] at hz
          simp only [bind_ok] at hz
          have hinner := inner_loop_ok s n (words.val[↑p2])
            (alloc.vec.Vec.len (words.val[↑p2])) p1 0#usize false
            hns rfl hslen hwlen_le
          obtain ⟨r, hr⟩ := hinner
          rcases r with ⟨pv, pm⟩
          rw [hr] at hz
          simp only [bind_ok] at hz
          -- In-bounds fact for the scalar addition `p2 + 1`.
          have hbits : (32 : Nat) ≤ UScalarTy.Usize.numBits := by
            show (32 : Nat) ≤ System.Platform.numBits
            exact System.Platform.le_numBits
          have hp2le : p2.val ≤ 100 := by
            have hival : p2.val < words.val.length := hi
            omega
          have hbadd : p2.val + (1#usize : Usize).val < 2 ^ UScalarTy.Usize.numBits := by
            have h2 : (1001 : Nat) ≤ 2 ^ 32 := by norm_num
            have : (2 : Nat) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
              Nat.pow_le_pow_right (by norm_num) hbits
            have hp1 : (1#usize : Usize).val = 1 := rfl
            omega
          obtain ⟨i2, hi2eq, hi2val⟩ := uscalar_add_eq_ok p2 (1#usize) hbadd
          -- The redundant pair-let `let (pos1, mismatch) := (pv, pm)` carries the
          -- values `pv`, `pm`; the whole expression is defeq to the if-chain on
          -- `pm` / `pv`.  Expose the ifs with a target-typed cast.
          have hz2 :
              (if pm = true then ok (cont (pv, p2, p3, true))
               else if pv = n then ok (cont (pv, p2, true, true))
               else do
                 let i2 ← p2 + 1#usize
                 ok (cont (pv, i2, p3, p4))) = ok (cont y) := hz
          -- Case split on the two inner conditions.
          by_cases hm : pm = true
          · rw [if_pos hm] at hz2
            have hy : y = (pv, p2, p3, true) := by
              have h1 := ok.injEq.mp hz2
              injection h1 with h2
              exact h2.symm
            subst hy
            show μ (pv, p2, p3, true) < μ (p1, p2, p3, p4)
            have hmy : μ (pv, p2, p3, true) = 0 := rfl
            rw [hmy]
            have hstate : μ (p1, p2, p3, p4) = words.val.length - p2.val := by
              simp only [μ]; rw [if_neg hf]
            rw [hstate]
            have hival : p2.val < words.val.length := hi
            omega
          · rw [if_neg hm] at hz2
            by_cases hpn : pv = n
            · rw [if_pos hpn] at hz2
              have hy : y = (pv, p2, true, true) := by
                have h1 := ok.injEq.mp hz2
                injection h1 with h2
                exact h2.symm
              subst hy
              show μ (pv, p2, true, true) < μ (p1, p2, p3, p4)
              have hmy : μ (pv, p2, true, true) = 0 := rfl
              rw [hmy]
              have hstate : μ (p1, p2, p3, p4) = words.val.length - p2.val := by
                simp only [μ]; rw [if_neg hf]
              rw [hstate]
              have hival : p2.val < words.val.length := hi
              omega
            · rw [if_neg hpn] at hz2
              rw [show (p2 + 1#usize : Result Usize) = UScalar.add p2 (1#usize) from rfl,
                  hi2eq] at hz2
              simp only [bind_ok] at hz2
              have hy : y = (pv, i2, p3, p4) := by
                have h1 := ok.injEq.mp hz2
                injection h1 with h2
                exact h2.symm
              subst hy
              by_cases hp4 : p4 = true
              · exact absurd hp4 hf
              · have hl : μ (pv, i2, p3, p4) = words.val.length - i2.val := by
                  simp only [μ]; rw [if_neg hp4]
                have hr : μ (p1, p2, p3, p4) = words.val.length - p2.val := by
                  simp only [μ]; rw [if_neg hp4]
                show μ (pv, i2, p3, p4) < μ (p1, p2, p3, p4)
                rw [hl, hr]
                have hival : p2.val < words.val.length := hi
                have hp1 : (1#usize : Usize).val = 1 := rfl
                omega
      · rw [if_neg hi] at hz; exact absurd hz (by simp)  -- ¬p2<i1 → done
    exact key

end Dev

end -- Aegis.IsPrefixStringOk

/-!
# Specifications of `Aegis.IsPrefixString.is_prefix_string`

LeetCode problem `check-if-string-is-a-prefix-of-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.IsPrefixString (is_prefix_string)

open Aeneas ControlFlow in
#print loop
#check @loop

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
  unfold is_prefix_string
  exact Dev.outer_loop_ok s words (Slice.len s) 0#usize 0#usize false false
    (by exact_mod_cast hwords_len_lo) (le_of_eq rfl) hs_len_hi
    hwords_len_hi (fun k hk => (hword_len_bounds k hk).2)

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
