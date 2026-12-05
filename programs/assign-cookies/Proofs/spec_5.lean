import Aegis.FindContentChildren.Code.Funs

/-
Proof of `spec_5` (assign-cookies).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.FindContentChildren.find_content_children`

LeetCode problem `assign-cookies`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.FindContentChildren

open Aegis.FindContentChildren (find_content_children)

/-- Numeric bound: `30000 ≤ Usize.max`. -/
theorem three_zero_zero_zero_le_Usize_max : (30000 : ℕ) ≤ Aeneas.Std.Usize.max := by
  rw [Aeneas.Std.Usize.max_def]
  have hb : Aeneas.Std.Usize.numBits = System.Platform.numBits :=
    Aeneas.Std.Usize.numBits_eq
  rw [hb]
  have h32 : 32 ≤ System.Platform.numBits := System.Platform.le_numBits
  calc (30000 : ℕ) ≤ 2 ^ 32 - 1 := by norm_num
    _ ≤ 2 ^ System.Platform.numBits - 1 := by
        have : (2:ℕ) ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32
        omega

/-- Numeric bound: `30000 ≤ U32.max`. -/
theorem three_zero_zero_zero_le_U32_max : (30000 : ℕ) ≤ Aeneas.Std.U32.max := by
  rw [Aeneas.Std.U32.max_def, Aeneas.Std.U32.numBits_eq]
  norm_num



open Aegis.FindContentChildren in
/-- When the input slice `g` is empty, loop0 produces the empty vector. -/
theorem find_content_children_loop0_empty (g : Slice Std.I64)
    (hg : g.val.length = 0) :
    find_content_children_loop0 g (alloc.vec.Vec.new Std.I64) 0#usize =
      ok (alloc.vec.Vec.new Std.I64) := by
  unfold find_content_children_loop0
  rw [loop.eq_def]
  dsimp only
  have hbody : find_content_children_loop0.body g (alloc.vec.Vec.new Std.I64) 0#usize
      = ok (ControlFlow.done (alloc.vec.Vec.new Std.I64)) := by
    unfold find_content_children_loop0.body
    dsimp only
    rw [if_neg]
    show ¬ (0#usize < g.val.length)
    omega
  rw [hbody, Std.pure_bind]

open Aegis.FindContentChildren in
/-- When the greed vector is empty, loop2 returns `0`. -/
theorem find_content_children_loop2_empty (greeds cookies : alloc.vec.Vec Std.I64)
    (hg : greeds.val.length = 0) :
    find_content_children_loop2 greeds cookies 0#usize 0#usize 0#i64 = ok (0#i64) := by
  unfold find_content_children_loop2
  rw [loop.eq_def]
  dsimp only
  have hbody : find_content_children_loop2.body greeds cookies 0#usize 0#usize 0#i64
      = ok (ControlFlow.done (0#i64)) := by
    unfold find_content_children_loop2.body
    dsimp only
    rw [if_neg]
    show ¬ (0#usize < greeds.val.length)
    omega
  rw [hbody, Std.pure_bind]

open Aeneas Aeneas.Std in
/-- Sorting a slice whose underlying list is empty yields the empty slice. -/
theorem sort_of_empty {T : Type} [Preorder T] (cmpOrd : core.cmp.Ord T)
    (t : Slice T) (ht : t.val = []) :
    ∃ (h : ([] : List T).length ≤ Usize.max),
      alloc.slice.Slice.sort cmpOrd t = ok (Slice.from ([] : List T) h) := by
  refine ⟨by simp, ?_⟩
  unfold alloc.slice.Slice.sort
  rw [ht]
  simp only [AegisShim.sortList, Std.pure_bind]
  rw [dif_pos (by simp)]

def EntriesInRange (l : List Std.I64) : Prop :=
  ∀ (i : Nat) (hi : i < l.length), 1 ≤ (l[i]).val ∧ (l[i]).val ≤ 2147483647

def Feasible (g s : Slice Std.I64) (C : Finset (Fin g.val.length)) : Prop :=
  ∃ f : {i : Fin g.val.length // i ∈ C} → Fin s.val.length,
    Function.Injective f ∧
      ∀ (i : {i : Fin g.val.length // i ∈ C}),
        (g.val[i.1.val]).val ≤ (s.val[(f i).val]).val

def IsMaxFeasibleCard (g s : Slice Std.I64) (r : Int) : Prop :=
  (∃ C : Finset (Fin g.val.length), Feasible g s C ∧ (C.card : Int) = r) ∧
    ∀ C : Finset (Fin g.val.length), Feasible g s C → (C.card : Int) ≤ r

/-- The function returns a result r, and r is the maximum cardinality of a set C subset of {0,...,len(g)-1} for which there exists an injective function f from C to {0,...,len(s)-1} satisfying s[f(i)] >= g[i] for every i in C. The set C may be empty; f assigns each chosen child a distinct cookie large enough for that child.
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_1 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r ∧ IsMaxFeasibleCard g s r.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r ∧ IsMaxFeasibleCard g s r.val) := by
  sorry

/-- The function returns a result r and 0 <= r <= min(len(g), len(s)).
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_2 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r ∧
      0 ≤ r.val ∧ r.val ≤ ((min g.val.length s.val.length : Nat) : Int) := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r ∧
      0 ≤ r.val ∧ r.val ≤ ((min g.val.length s.val.length : Nat) : Int)) := by
  sorry

/-- The function returns some result r; it does not fail for any g and s satisfying the preconditions.
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_3 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r) := by
  sorry

/-- If len(s) = 0, the function returns r = 0.
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_4 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hs_empty : s.val.length = 0) :
    ∃ r, find_content_children g s = ok r ∧ r.val = 0 := by
  sorry

open Aeneas Aeneas.Std in
/-- When the index is in range, `Slice.index_usize` returns `ok`. -/
theorem slice_index_usize_ok (s : Slice Std.I64) (j : Std.Usize) (hj : j < Slice.len s) :
    ∃ v : Std.I64, Slice.index_usize s j = ok v := by
  have hjn : (↑j : Nat) < s.val.length := by simpa [Slice.len] using hj
  refine ⟨s.val[↑j], ?_⟩
  show Aeneas.Std.Slice.index_usize s j = ok (s.val[↑j])
  unfold Aeneas.Std.Slice.index_usize
  have hget : (s : Slice Std.I64)[j]? = some s.val[↑j] := by
    show s.val[↑j]? = some s.val[↑j]
    exact List.getElem?_eq_getElem hjn
  rw [hget]

open Aeneas Aeneas.Std in
/-- `Vec.push` succeeds when the resulting length stays below `Usize.max`. -/
theorem vec_push_ok_bounded {T : Type} (cookies : alloc.vec.Vec T) (v : T)
    (h : cookies.val.length + 1 ≤ Usize.max) :
    ∃ w : alloc.vec.Vec T, alloc.vec.Vec.push cookies v = ok w ∧
      w.val.length = cookies.val.length + 1 := by
  refine ⟨alloc.vec.Vec.from ((cookies.val).concat v) (by simpa using h), ?_, ?_⟩
  · unfold alloc.vec.Vec.push
    have hb : (decide ((cookies.val.length + 1) ≤ U32.max)
        || decide ((cookies.val.length + 1) ≤ Usize.max)) = true := by
      have hq : decide ((cookies.val.length + 1) ≤ Usize.max) = true := decide_eq_true_eq.mpr h
      rw [hq, Bool.or_true]
    rw [dif_pos hb]
  · show (alloc.vec.Vec.from ((cookies.val).concat v) _).val.length = cookies.val.length + 1
    show (Aeneas.Std.Slice.from ((cookies.val).concat v) _).val.length = cookies.val.length + 1
    rw [Aeneas.Std.Slice.from_val, List.length_concat]

open Aeneas Aeneas.Std in
/-- Adding one to a `Usize` whose value plus one is below the bit limit succeeds. -/
theorem usize_add_one_ok (j : Std.Usize) (h : j.val + 1 < 2 ^ 32) :
    ∃ r : Std.Usize, j + 1#usize = ok r ∧ r.val = j.val + 1 := by
  have hnum : (Aeneas.Std.UScalarTy.Usize).numBits = System.Platform.numBits := by simp
  have h32 : 32 ≤ System.Platform.numBits := System.Platform.le_numBits
  refine ⟨⟨j.val + 1, ?_⟩, ?_, rfl⟩
  · show j.val + 1 < 2 ^ (Aeneas.Std.UScalarTy.Usize).numBits
    rw [hnum]
    calc j.val + 1 < 2 ^ 32 := h
      _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32
  · have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize
        ((↑j : ℕ) + ↑(1#usize : Std.Usize)) = true := by
      unfold Aeneas.Std.UScalar.check_bounds
      rw [decide_eq_true_eq, hnum]
      have hb1 : (↑j : ℕ) + ↑(1#usize : Std.Usize) < 2 ^ System.Platform.numBits := by
        have h1 : (↑(1#usize : Std.Usize) : ℕ) = 1 := rfl
        rw [h1]
        calc (↑j : ℕ) + 1 < 2 ^ 32 := h
          _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32
      exact hb1
    show Aeneas.Std.UScalar.add j (1#usize) = ok ⟨j.val + 1, _⟩
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
      Aeneas.Std.Result.ofOption
    rw [dite_eq_left hb]
    rfl

open Aeneas Aeneas.Std in
/-- Auxiliary: `loop1` returns `ok` for any starting state, proven by bounding the
    number of remaining iterations with `n`. -/
theorem find_content_children_loop1_eq_aux (s : Slice Std.I64) (hs_len : s.val.length ≤ 30000) :
    ∀ (n : Nat) (cookies : alloc.vec.Vec Std.I64) (j : Std.Usize),
      s.val.length - j.val ≤ n → cookies.val.length ≤ j.val →
      ∃ v : alloc.vec.Vec Std.I64,
        Aegis.FindContentChildren.find_content_children_loop1 s cookies j = ok v := by
  intro n
  induction n with
  | zero =>
    intro cookies j hn hlen
    -- when remaining fuel is 0, no iterations remain, so j ≥ len s
    -- the body immediately returns `done cookies`
    refine ⟨cookies, ?_⟩
    unfold Aegis.FindContentChildren.find_content_children_loop1
    rw [loop.eq_def]
    dsimp only
    have hbody : Aegis.FindContentChildren.find_content_children_loop1.body s cookies j
        = ok (ControlFlow.done cookies) := by
      unfold Aegis.FindContentChildren.find_content_children_loop1.body
      dsimp only
      rw [if_neg]
      show ¬ (j < Slice.len s)
      -- j.val ≥ len s since len s - j.val = 0
      have : s.val.length ≤ j.val := by omega
      simpa [Slice.len] using Nat.not_lt.mpr this
    rw [hbody, Std.pure_bind]
  | succ m ih =>
    intro cookies j hn hlen
    unfold Aegis.FindContentChildren.find_content_children_loop1
    rw [loop.eq_def]
    dsimp only
    by_cases hj : j < Slice.len s
    · -- another iteration: push element, recurse with increased j
      have hjn : (↑j : Nat) < s.val.length := by simpa [Slice.len] using hj
      have hidx : ∃ v : Std.I64, Slice.index_usize s j = ok v :=
        slice_index_usize_ok s j hj
      obtain ⟨v, hv⟩ := hidx
      -- bound the cookies length: cookies.val.length ≤ j.val < s.val.length ≤ 30000
      have hbound : cookies.val.length + 1 ≤ Usize.max := by
        have h4 : (30000 : ℕ) ≤ Usize.max := three_zero_zero_zero_le_Usize_max
        omega
      obtain ⟨w, hw, hwlen⟩ := vec_push_ok_bounded cookies v hbound
      -- the next counter value
      have hadd : (j.val + 1) < 2 ^ 32 := by
        have h3 : s.val.length ≤ 30000 := hs_len
        have : j.val < s.val.length := hjn
        omega
      obtain ⟨r, hr, hrval⟩ := usize_add_one_ok j hadd
      have hbody : Aegis.FindContentChildren.find_content_children_loop1.body s cookies j
          = ok (ControlFlow.cont (w, r)) := by
        unfold Aegis.FindContentChildren.find_content_children_loop1.body
        dsimp only
        simp only [if_pos hj, hv, hw, hr, Std.pure_bind]
      rw [hbody, Std.pure_bind]
      -- recurse on the new state with decreased fuel
      refine ih w r ?_ ?_
      · omega
      · rw [hwlen]; omega
    · -- loop terminates
      have hbody : Aegis.FindContentChildren.find_content_children_loop1.body s cookies j
          = ok (ControlFlow.done cookies) := by
        unfold Aegis.FindContentChildren.find_content_children_loop1.body
        dsimp only
        rw [if_neg hj]
      rw [hbody, Std.pure_bind]
      exact ⟨cookies, rfl⟩

open Aeneas Aeneas.Std in
/-- The result of `loop1` has length at most `len s` (and terminates). -/
theorem find_content_children_loop1_eq_bounded (s : Slice Std.I64)
    (hs_len : s.val.length ≤ 30000) :
    ∀ (n : Nat) (cookies : alloc.vec.Vec Std.I64) (j : Std.Usize),
      s.val.length - j.val ≤ n → j.val ≤ s.val.length →
      cookies.val.length ≤ j.val →
      ∃ v : alloc.vec.Vec Std.I64,
        Aegis.FindContentChildren.find_content_children_loop1 s cookies j = ok v ∧
          v.val.length ≤ s.val.length := by
  intro n
  induction n with
  | zero =>
    intro cookies j hn hjle hlen
    refine ⟨cookies, ?_, ?_⟩
    unfold Aegis.FindContentChildren.find_content_children_loop1
    rw [loop.eq_def]
    dsimp only
    have hbody : Aegis.FindContentChildren.find_content_children_loop1.body s cookies j
        = ok (ControlFlow.done cookies) := by
      unfold Aegis.FindContentChildren.find_content_children_loop1.body
      dsimp only
      rw [if_neg]
      show ¬ (j < Slice.len s)
      have : s.val.length ≤ j.val := by omega
      simpa [Slice.len] using Nat.not_lt.mpr this
    rw [hbody, Std.pure_bind]
    show cookies.val.length ≤ s.val.length
    omega
  | succ m ih =>
    intro cookies j hn hjle hlen
    unfold Aegis.FindContentChildren.find_content_children_loop1
    rw [loop.eq_def]
    dsimp only
    by_cases hj : j < Slice.len s
    · have hjn : (↑j : Nat) < s.val.length := by simpa [Slice.len] using hj
      have hidx : ∃ v : Std.I64, Slice.index_usize s j = ok v :=
        slice_index_usize_ok s j hj
      obtain ⟨v, hv⟩ := hidx
      have hbound : cookies.val.length + 1 ≤ Usize.max := by
        have h4 : (30000 : ℕ) ≤ Usize.max := three_zero_zero_zero_le_Usize_max
        omega
      obtain ⟨w, hw, hwlen⟩ := vec_push_ok_bounded cookies v hbound
      have hadd : (j.val + 1) < 2 ^ 32 := by
        have h3 : s.val.length ≤ 30000 := hs_len
        have : j.val < s.val.length := hjn
        omega
      obtain ⟨r, hr, hrval⟩ := usize_add_one_ok j hadd
      have hbody : Aegis.FindContentChildren.find_content_children_loop1.body s cookies j
          = ok (ControlFlow.cont (w, r)) := by
        unfold Aegis.FindContentChildren.find_content_children_loop1.body
        dsimp only
        simp only [if_pos hj, hv, hw, hr, Std.pure_bind]
      rw [hbody, Std.pure_bind]
      obtain ⟨wv, hwv, hwvlen⟩ := ih w r (by omega) (by omega) (by rw [hwlen]; omega)
      exact ⟨wv, hwv, hwvlen⟩
    · have hbody : Aegis.FindContentChildren.find_content_children_loop1.body s cookies j
          = ok (ControlFlow.done cookies) := by
        unfold Aegis.FindContentChildren.find_content_children_loop1.body
        dsimp only
        rw [if_neg hj]
      rw [hbody, Std.pure_bind]
      exact ⟨cookies, rfl, by omega⟩

open Aeneas Aeneas.Std in
theorem find_content_children_loop1_eq (s : Slice Std.I64) (hs_len : s.val.length ≤ 30000) :
    ∃ v : alloc.vec.Vec Std.I64,
      Aegis.FindContentChildren.find_content_children_loop1 s
        (alloc.vec.Vec.new Std.I64) 0#usize = ok v := by
  apply find_content_children_loop1_eq_aux s hs_len s.val.length (alloc.vec.Vec.new Std.I64) 0#usize
  · show s.val.length - (0#usize).val ≤ s.val.length
    show s.val.length - 0 ≤ s.val.length
    omega
  · show (alloc.vec.Vec.new Std.I64).val.length ≤ (0#usize).val
    show (0 : ℕ) ≤ (0 : ℕ)
    exact le_refl _

theorem spec_4_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hs_empty : s.val.length = 0), ∃ r, find_content_children g s = ok r ∧ r.val = 0) := by
  sorry

open Aeneas Aeneas.Std in
/-- `sortInsert` always succeeds provided the comparison never fails. -/
theorem sortInsert_ok {α : Type u} (cmp : α → α → Result Ordering)
    (hcmp : ∀ a b : α, ∃ c, cmp a b = ok c) (x : α) (xs : List α) :
    ∃ ys, AegisShim.sortInsert cmp x xs = ok ys ∧ ys.length = xs.length + 1 := by
  induction xs with
  | nil => exact ⟨[x], by simp [AegisShim.sortInsert], rfl⟩
  | cons y ys ih =>
      obtain ⟨rs, hrs, hrslen⟩ := ih
      obtain ⟨c, hc⟩ := hcmp x y
      have hbody : AegisShim.sortInsert cmp x (y :: ys) =
          ok (if c == Ordering.gt then y :: rs else x :: y :: ys) := by
        unfold AegisShim.sortInsert
        simp only [hc, Std.pure_bind, hrs]
        by_cases hgt : c == Ordering.gt
        · rw [if_pos hgt, if_pos hgt]
        · rw [if_neg hgt, if_neg hgt]
      refine ⟨_, hbody, ?_⟩
      by_cases hgt : c == Ordering.gt
      · rw [if_pos hgt]; simp [hrslen]
      · rw [if_neg hgt]; simp

open Aeneas Aeneas.Std in
/-- `sortList` always succeeds, returning some sorted list. -/
theorem sortList_ok {α : Type u} (cmp : α → α → Result Ordering)
    (hcmp : ∀ a b : α, ∃ c, cmp a b = ok c) (xs : List α) :
    ∃ ys, AegisShim.sortList cmp xs = ok ys ∧ ys.length = xs.length := by
  induction xs with
  | nil => exact ⟨[], by simp [AegisShim.sortList], rfl⟩
  | cons x xs ih =>
      obtain ⟨rs, hrs, hrslen⟩ := ih
      obtain ⟨ys, hys, hyslen⟩ := @sortInsert_ok (α := α) cmp hcmp x rs
      refine ⟨ys, ?_, ?_⟩
      · simp only [AegisShim.sortList, hrs, Std.pure_bind, hys]
      · show ys.length = (x :: xs).length
        rw [hyslen, hrslen]; simp

open Aeneas Aeneas.Std in
/-- The comparison of the `I64` ordering never fails. -/
theorem ord_cmp_ok_I64 (a b : Std.I64) :
    ∃ c, core.cmp.OrdI64.cmp a b = ok c := by
  exact ⟨_, rfl⟩

open Aeneas Aeneas.Std in
/-- Sorting any `I64` slice whose underlying list length is below `Usize.max` succeeds. -/
theorem sort_bounded_ok (t : Slice Std.I64) (ht : t.val.length ≤ Usize.max) :
    ∃ w : Slice Std.I64, alloc.slice.Slice.sort core.cmp.OrdI64 t = ok w := by
  obtain ⟨l, hl, hllen⟩ := sortList_ok core.cmp.OrdI64.cmp (ord_cmp_ok_I64) t.val
  refine ⟨?_, ?_⟩
  show alloc.slice.Slice.sort core.cmp.OrdI64 t = ok _
  unfold alloc.slice.Slice.sort
  rw [hl]
  simp only [Std.pure_bind]
  rw [dif_pos (by rw [hllen]; exact ht)]

/-- If len(g) = 0, the function returns r = 0.
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_5 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hg_empty : g.val.length = 0) :
    ∃ r, find_content_children g s = ok r ∧ r.val = 0 := by
  refine ⟨⟨0⟩, ?_, rfl⟩
  -- first loop over empty g yields the empty vector
  have h0 : Aegis.FindContentChildren.find_content_children_loop0 g
      (alloc.vec.Vec.new Std.I64) 0#usize = ok (alloc.vec.Vec.new Std.I64) :=
    find_content_children_loop0_empty g hg_empty
  -- loop1 over s returns some vector, with length bounded by len s
  have hz : (0#usize : Std.Usize).val = 0 := rfl
  obtain ⟨v, hv, hvlen⟩ := find_content_children_loop1_eq_bounded s hs_len
    s.val.length (alloc.vec.Vec.new Std.I64) 0#usize (by omega) (by omega) (by
      show (alloc.vec.Vec.new Std.I64).val.length ≤ (0#usize : Std.Usize).val
      show (0 : ℕ) ≤ (0 : ℕ)
      exact le_refl _)
  unfold find_content_children
  rw [h0, hv]
  -- reduce the lifts and sorts; the greed slice is empty, so loop2 returns 0
  have hs1 : ((alloc.vec.Vec.deref_mut (alloc.vec.Vec.new Std.I64)).1).val = [] := rfl
  obtain ⟨hempty, hs2eq⟩ :=
    sort_of_empty core.cmp.OrdI64
      ((alloc.vec.Vec.deref_mut (alloc.vec.Vec.new Std.I64)).1) hs1
  -- the greed side after sorting and backing is the empty slice
  have hback : ∀ (w : Slice Std.I64), w.val.length = 0 →
      ((alloc.vec.Vec.deref_mut (alloc.vec.Vec.new Std.I64)).2 w).val.length = 0 := by
    intro w hw
    show w.val.length = 0
    exact hw
  -- now reduce the whole computation
  simp only [lift.eq_def]
  simp only [Std.pure_bind]
  -- the greed side reduces to the empty slice, so loop2 returns 0
  have hlen0 : ((alloc.vec.Vec.deref_mut (alloc.vec.Vec.new Std.I64)).2
      (Slice.from ([] : List Std.I64) hempty)).val.length = 0 := by
    show ((Slice.from ([] : List Std.I64) hempty)).val.length = 0
    rfl
  show ((alloc.slice.Slice.sort core.cmp.OrdI64
            ((alloc.vec.Vec.deref_mut (alloc.vec.Vec.new Std.I64)).1))
          >>= fun s2 =>
            (let (s3, deref_mut_back1) := v.deref_mut;
              (alloc.slice.Slice.sort core.cmp.OrdI64 s3) >>= fun s4 =>
                Aegis.FindContentChildren.find_content_children_loop2
                  ((alloc.vec.Vec.deref_mut (alloc.vec.Vec.new Std.I64)).2 s2)
                  (deref_mut_back1 s4) 0#usize 0#usize 0#i64)) = ok (0#iscalar)
  calc
    _ = ((ok (Slice.from ([] : List Std.I64) hempty))
            >>= fun s2 =>
              (let (s3, deref_mut_back1) := v.deref_mut;
                (alloc.slice.Slice.sort core.cmp.OrdI64 s3) >>= fun s4 =>
                  Aegis.FindContentChildren.find_content_children_loop2
                    ((alloc.vec.Vec.deref_mut (alloc.vec.Vec.new Std.I64)).2 s2)
                    (deref_mut_back1 s4) 0#usize 0#usize 0#i64)) :=
          congrArg (fun t => t >>= fun s2 =>
            (let (s3, deref_mut_back1) := v.deref_mut;
              (alloc.slice.Slice.sort core.cmp.OrdI64 s3) >>= fun s4 =>
                Aegis.FindContentChildren.find_content_children_loop2
                  ((alloc.vec.Vec.deref_mut (alloc.vec.Vec.new Std.I64)).2 s2)
                  (deref_mut_back1 s4) 0#usize 0#usize 0#i64)) hs2eq
    _ = (alloc.slice.Slice.sort core.cmp.OrdI64 v.deref_mut.1) >>= fun s4 =>
          Aegis.FindContentChildren.find_content_children_loop2
            ((alloc.vec.Vec.deref_mut (alloc.vec.Vec.new Std.I64)).2
              (Slice.from ([] : List Std.I64) hempty))
            (v.deref_mut.2 s4) 0#usize 0#usize 0#i64 := by
          simp only [bind_tc_ok]
    _ = ok (0#iscalar) := by
          -- the sort of the (nonempty) cookie slice succeeds, length ≤ Usize.max
          have hvlen0 : (v.deref_mut.1).val.length ≤ Usize.max := by
            have h4 : (30000 : ℕ) ≤ Usize.max := three_zero_zero_zero_le_Usize_max
            have heq : (v.deref_mut.1).val.length = v.val.length := rfl
            rw [heq]
            omega
          obtain ⟨w4, hw4⟩ := sort_bounded_ok (v.deref_mut.1) hvlen0
          have hbody : ∀ s4 : Slice Std.I64,
              Aegis.FindContentChildren.find_content_children_loop2
                ((alloc.vec.Vec.deref_mut (alloc.vec.Vec.new Std.I64)).2
                  (Slice.from ([] : List Std.I64) hempty))
                (v.deref_mut.2 s4) 0#usize 0#usize 0#i64 = ok (0#i64) := by
            intro s4
            exact find_content_children_loop2_empty _ _ hlen0
          rw [hw4]
          simp only [hbody, bind_tc_ok]
          rfl



theorem spec_5_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hg_empty : g.val.length = 0), ∃ r, find_content_children g s = ok r ∧ r.val = 0) := by
  sorry

/-- If for every i with 0 <= i < len(g) and every j with 0 <= j < len(s), s[j] < g[i], then the function returns r = 0.
  Preconditions: len(g) <= 30000, len(s) <= 30000, len(g) > 0, len(s) > 0, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_6 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length) (hs_pos : 0 < s.val.length)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hsmall : ∀ (i : Nat) (hi : i < g.val.length) (j : Nat) (hj : j < s.val.length),
      (s.val[j]).val < (g.val[i]).val) :
    ∃ r, find_content_children g s = ok r ∧ r.val = 0 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length) (hs_pos : 0 < s.val.length)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hsmall : ∀ (i : Nat) (hi : i < g.val.length) (j : Nat) (hj : j < s.val.length),
      (s.val[j]).val < (g.val[i]).val), ∃ r, find_content_children g s = ok r ∧ r.val = 0) := by
  sorry

/-- The function returns r = len(g).
  Preconditions: len(g) <= 30000, len(s) <= 30000, len(g) > 0, len(g) <= len(s), for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647 and g[i] <= s[i], and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_7 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length) (hlen : g.val.length ≤ s.val.length)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hfit : ∀ (i : Nat) (hi : i < g.val.length),
      (g.val[i]).val ≤ (s.val[i]'(by omega)).val) :
    ∃ r, find_content_children g s = ok r ∧ r.val = (g.val.length : Int) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length) (hlen : g.val.length ≤ s.val.length)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hfit : ∀ (i : Nat) (hi : i < g.val.length),
      (g.val[i]).val ≤ (s.val[i]'(by omega)).val), ∃ r, find_content_children g s = ok r ∧ r.val = (g.val.length : Int)) := by
  sorry

/-- If every child has greed factor 1, then the function returns r = min(len(g), len(s)).
  Preconditions: len(g) <= 30000, len(s) <= 30000, len(g) > 0, for every i with 0 <= i < len(g), g[i] = 1, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_8 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length)
    (hg_one : ∀ (i : Nat) (hi : i < g.val.length), (g.val[i]).val = 1)
    (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r ∧
      r.val = ((min g.val.length s.val.length : Nat) : Int) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length)
    (hg_one : ∀ (i : Nat) (hi : i < g.val.length), (g.val[i]).val = 1)
    (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r ∧
      r.val = ((min g.val.length s.val.length : Nat) : Int)) := by
  sorry

/-- If the function returns r for (g,s) and r' for (g',s), then r = r'.
  Preconditions: Both (g,s) and (g',s) satisfy: len(g) <= 30000, len(s) <= 30000, len(g') <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every i with 0 <= i < len(g'), 1 <= g'[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. Also len(g') = len(g) and there is a bijection pi from {0,...,len(g)-1} onto itself such that g'[i] = g[pi(i)] for every i with 0 <= i < len(g). -/
theorem spec_9 (g g' s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len : g'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hlen : g'.val.length = g.val.length)
    (π : Equiv.Perm (Fin g.val.length))
    (hπ : ∀ (i : Fin g.val.length), g'.val[i.val]'(by omega) = g.val[(π i).val]) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r = r' := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (g g' s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len : g'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hlen : g'.val.length = g.val.length)
    (π : Equiv.Perm (Fin g.val.length))
    (hπ : ∀ (i : Fin g.val.length), g'.val[i.val]'(by omega) = g.val[(π i).val]), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r = r') := by
  sorry

/-- If the function returns r for (g,s) and r' for (g,s'), then r = r'.
  Preconditions: Both (g,s) and (g,s') satisfy: len(g) <= 30000, len(s) <= 30000, len(s') <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647, and for every j with 0 <= j < len(s'), 1 <= s'[j] <= 2147483647. Also len(s') = len(s) and there is a bijection pi from {0,...,len(s)-1} onto itself such that s'[j] = s[pi(j)] for every j with 0 <= j < len(s). -/
theorem spec_10 (g s s' : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_len : s'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hlen : s'.val.length = s.val.length)
    (σ : Equiv.Perm (Fin s.val.length))
    (hσ : ∀ (j : Fin s.val.length), s'.val[j.val]'(by omega) = s.val[(σ j).val]) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r = r' := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (g s s' : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_len : s'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hlen : s'.val.length = s.val.length)
    (σ : Equiv.Perm (Fin s.val.length))
    (hσ : ∀ (j : Fin s.val.length), s'.val[j.val]'(by omega) = s.val[(σ j).val]), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r = r') := by
  sorry

/-- If the function returns r for (g,s) and r' for (g,s'), then r <= r' <= r + 1.
  Preconditions: len(g) <= 30000, len(s) <= 30000, len(s') = len(s)+1 <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647, and for every j with 0 <= j < len(s'), 1 <= s'[j] <= 2147483647. Moreover, s' is obtained by appending one value v to s: for 0 <= i < len(s), s'[i] = s[i], and s'[len(s)] = v with 1 <= v <= 2147483647. -/
theorem spec_11 (g s s' : Slice Std.I64) (v : Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_max : s'.val.length ≤ 30000) (hs'_len : s'.val.length = s.val.length + 1)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hprefix : ∀ (i : Nat) (hi : i < s.val.length), s'.val[i]'(by omega) = s.val[i])
    (hlast : s'.val[s.val.length]'(by omega) = v)
    (hv : 1 ≤ v.val ∧ v.val ≤ 2147483647) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r.val ≤ r'.val ∧ r'.val ≤ r.val + 1 := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (g s s' : Slice Std.I64) (v : Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_max : s'.val.length ≤ 30000) (hs'_len : s'.val.length = s.val.length + 1)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hprefix : ∀ (i : Nat) (hi : i < s.val.length), s'.val[i]'(by omega) = s.val[i])
    (hlast : s'.val[s.val.length]'(by omega) = v)
    (hv : 1 ≤ v.val ∧ v.val ≤ 2147483647), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r.val ≤ r'.val ∧ r'.val ≤ r.val + 1) := by
  sorry

/-- If the function returns r for (g,s) and r' for (g,s'), then r <= r'.
  Preconditions: Both (g,s) and (g,s') satisfy len(g) <= 30000, len(s) <= 30000, len(s') <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647, and for every j with 0 <= j < len(s'), 1 <= s'[j] <= 2147483647. Also len(s') = len(s) and for every j with 0 <= j < len(s), s'[j] >= s[j]. -/
theorem spec_12 (g s s' : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_len_max : s'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hlen : s'.val.length = s.val.length)
    (hge : ∀ (j : Nat) (hj : j < s.val.length), (s'.val[j]'(by omega)).val ≥ (s.val[j]).val) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r.val ≤ r'.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (g s s' : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_len_max : s'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hlen : s'.val.length = s.val.length)
    (hge : ∀ (j : Nat) (hj : j < s.val.length), (s'.val[j]'(by omega)).val ≥ (s.val[j]).val), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r.val ≤ r'.val) := by
  sorry

/-- If the function returns r for (g,s) and r' for (g',s), then r <= r' <= r + 1.
  Preconditions: Both (g,s) and (g',s) satisfy len(g) <= 30000, len(s) <= 30000, len(g') <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every i with 0 <= i < len(g'), 1 <= g'[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. Also len(g') = len(g)+1 and there is a value v with 1 <= v <= 2147483647 such that for 0 <= i < len(g), g'[i] = g[i], and g'[len(g)] = v. -/
theorem spec_13 (g g' s : Slice Std.I64) (v : Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len_max : g'.val.length ≤ 30000) (hg'_len : g'.val.length = g.val.length + 1)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hprefix : ∀ (i : Nat) (hi : i < g.val.length), g'.val[i]'(by omega) = g.val[i])
    (hlast : g'.val[g.val.length]'(by omega) = v)
    (hv : 1 ≤ v.val ∧ v.val ≤ 2147483647) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r.val ≤ r'.val ∧ r'.val ≤ r.val + 1 := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (g g' s : Slice Std.I64) (v : Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len_max : g'.val.length ≤ 30000) (hg'_len : g'.val.length = g.val.length + 1)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hprefix : ∀ (i : Nat) (hi : i < g.val.length), g'.val[i]'(by omega) = g.val[i])
    (hlast : g'.val[g.val.length]'(by omega) = v)
    (hv : 1 ≤ v.val ∧ v.val ≤ 2147483647), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r.val ≤ r'.val ∧ r'.val ≤ r.val + 1) := by
  sorry

/-- If the function returns r for (g,s) and r' for (g',s), then r' <= r.
  Preconditions: Both (g,s) and (g',s) satisfy: len(g) <= 30000, len(s) <= 30000, len(g') <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every i with 0 <= i < len(g'), 1 <= g'[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. Also len(g') = len(g) and for every i with 0 <= i < len(g), g'[i] >= g[i]. -/
theorem spec_14 (g g' s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len_max : g'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hlen : g'.val.length = g.val.length)
    (hge : ∀ (i : Nat) (hi : i < g.val.length), (g'.val[i]'(by omega)).val ≥ (g.val[i]).val) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r'.val ≤ r.val := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (g g' s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len_max : g'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hlen : g'.val.length = g.val.length)
    (hge : ∀ (i : Nat) (hi : i < g.val.length), (g'.val[i]'(by omega)).val ≥ (g.val[i]).val), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r'.val ≤ r.val) := by
  sorry

/-- The function returns r = 1 if there exists j with 0 <= j < len(s) and s[j] >= g[0], and returns r = 0 otherwise.
  Preconditions: len(g) = 1, len(s) <= 30000, 1 <= g[0] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_15 (g s : Slice Std.I64)
    (hg_len : g.val.length = 1) (hs_len : s.val.length ≤ 30000)
    (hg0 : 1 ≤ (g.val[0]'(by omega)).val ∧ (g.val[0]'(by omega)).val ≤ 2147483647)
    (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r ∧
      r.val = (if (∃ (j : Nat) (hj : j < s.val.length),
          (g.val[0]'(by omega)).val ≤ (s.val[j]).val) then (1 : Int) else 0) := by
  sorry

theorem spec_15_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length = 1) (hs_len : s.val.length ≤ 30000)
    (hg0 : 1 ≤ (g.val[0]'(by omega)).val ∧ (g.val[0]'(by omega)).val ≤ 2147483647)
    (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r ∧
      r.val = (if (∃ (j : Nat) (hj : j < s.val.length),
          (g.val[0]'(by omega)).val ≤ (s.val[j]).val) then (1 : Int) else 0)) := by
  sorry

/-- The function returns r = 1 if there exists i with 0 <= i < len(g) and g[i] <= s[0], and returns r = 0 otherwise.
  Preconditions: len(s) = 1, len(g) <= 30000, 1 <= s[0] <= 2147483647, and for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647. -/
theorem spec_16 (g s : Slice Std.I64)
    (hs_len : s.val.length = 1) (hg_len : g.val.length ≤ 30000)
    (hs0 : 1 ≤ (s.val[0]'(by omega)).val ∧ (s.val[0]'(by omega)).val ≤ 2147483647)
    (hg : EntriesInRange g.val) :
    ∃ r, find_content_children g s = ok r ∧
      r.val = (if (∃ (i : Nat) (hi : i < g.val.length),
          (g.val[i]).val ≤ (s.val[0]'(by omega)).val) then (1 : Int) else 0) := by
  sorry

theorem spec_16_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hs_len : s.val.length = 1) (hg_len : g.val.length ≤ 30000)
    (hs0 : 1 ≤ (s.val[0]'(by omega)).val ∧ (s.val[0]'(by omega)).val ≤ 2147483647)
    (hg : EntriesInRange g.val), ∃ r, find_content_children g s = ok r ∧
      r.val = (if (∃ (i : Nat) (hi : i < g.val.length),
          (g.val[i]).val ≤ (s.val[0]'(by omega)).val) then (1 : Int) else 0)) := by
  sorry

/-- The function returns r = 0 if and only if there is no pair (i,j) with 0 <= i < len(g), 0 <= j < len(s), and s[j] >= g[i].
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_17 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r ∧
      (r.val = 0 ↔ ¬ ∃ (i : Nat) (hi : i < g.val.length) (j : Nat) (hj : j < s.val.length),
        (g.val[i]).val ≤ (s.val[j]).val) := by
  sorry

theorem spec_17_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r ∧
      (r.val = 0 ↔ ¬ ∃ (i : Nat) (hi : i < g.val.length) (j : Nat) (hj : j < s.val.length),
        (g.val[i]).val ≤ (s.val[j]).val)) := by
  sorry

end AegisSpec.FindContentChildren
