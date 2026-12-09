import Aegis.IsCovered.Code.Funs

/-
Proof of `spec_3` (check-if-all-the-integers-in-a-range-are-covered).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsCovered.is_covered`

LeetCode problem `check-if-all-the-integers-in-a-range-are-covered`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
  open Aegis.IsCovered

  namespace AegisSpec.IsCovered

  def rowInts (row : alloc.vec.Vec Std.I64) : List Int := row.val.map (fun v => v.val)

  /-- Evaluating `Vec.index` on a row at index 0. -/
  lemma vecIndex0_eq (row : alloc.vec.Vec Std.I64) (h : 0 < row.val.length) :
      (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) row 0#usize)
        = ok (row.val[0]) := by
    unfold alloc.vec.Vec.index
    simp only [core.slice.index.Usize.index]
    have hlen : (0#usize).val < row.slice.val.length := by
      show (0:ℕ) < row.val.length
      exact h
    simp only [Slice.index_usize]
    rw [Slice.getElem?_Usize_eq]
    have hge := getElem?_pos row.slice.val (0#usize).val hlen
    rw [hge]
    rfl

  /-- Evaluating `Vec.index` on a row at index 1. -/
  lemma vecIndex1_eq (row : alloc.vec.Vec Std.I64) (h : 1 < row.val.length) :
      (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) row 1#usize)
        = ok (row.val[1]) := by
    unfold alloc.vec.Vec.index
    simp only [core.slice.index.Usize.index]
    have hlen : (1#usize).val < row.slice.val.length := by
      show (1:ℕ) < row.val.length
      exact h
    simp only [Slice.index_usize]
    rw [Slice.getElem?_Usize_eq]
    have hge := getElem?_pos row.slice.val (1#usize).val hlen
    rw [hge]
    rfl

  /-- Evaluating `Slice.index_usize` at a valid index. -/
  lemma sliceIndexUsize_eq {α : Type} (s : Slice α) (j : Std.Usize)
      (h : j.val < s.val.length) :
      Slice.index_usize s j = ok (s.val[j.val]) := by
    simp only [Slice.index_usize]
    rw [Slice.getElem?_Usize_eq]
    have hge := getElem?_pos s.val j.val h
    rw [hge]

  /-- One unfolding step of the Aeneas `loop`. -/
  lemma loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (s : α) :
      loop body s = (do
        let r ← body s
        match r with
          | ControlFlow.cont x => loop body x
          | ControlFlow.done x => ok x : Result β) := by
    conv_lhs => unfold loop
    rfl

  /-- Inner loop body at an out-of-bounds index terminates. -/
  lemma body_done (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64) (covered : Bool)
      (i : Std.Usize) (h : ranges.val.length ≤ i.val) :
      is_covered_loop0_loop0.body ranges x covered i = ok (ControlFlow.done covered) := by
    unfold is_covered_loop0_loop0.body
    have hlt : ¬ (i < ranges.len) := by
      show ¬ (i.val < ranges.val.length)
      omega
    rw [if_neg hlt]

  /-- The maximal `UScalar` value is at least `50`, so small indices never wrap. -/
  lemma cMax_ge_50 : (50 : ℕ) ≤ UScalar.cMax UScalarTy.Usize :=
    Nat.le_of_ble_eq_true rfl

  /-- The value of `1#usize` as a `UScalar` is `1`. -/
  lemma usize_one_val : (UScalar.val (ty := UScalarTy.Usize) (1#usize)) = 1 := by rfl

  /-- Incrementing a `UScalar` index by one, when there is no wraparound. -/
  lemma uscalar_add_one (i : Std.Usize) (h : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
      (i + 1#usize : Result (UScalar UScalarTy.Usize))
        = ok (UScalar.ofNatCore (i.val + 1) (by
            exact Aeneas.Std.UScalar.bound_suffices UScalarTy.Usize (i.val + 1) (by omega))) := by
    show Aeneas.Std.UScalar.add i (1#usize) = _
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk
      Aeneas.Std.UScalar.tryMkOpt Aeneas.Std.Result.ofOption
    have hb : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize (i.val + (1#usize).val) = true := by
      unfold Aeneas.Std.UScalar.check_bounds
      rw [decide_eq_true_iff]
      exact Aeneas.Std.UScalar.bound_suffices UScalarTy.Usize (i.val + 1) (by omega)
    rw [dif_pos hb]
    rfl

  private lemma i64_add_one_bound (x : Std.I64)
      (h : x.val + 1 ≤ IScalar.cMax IScalarTy.I64) :
      -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val + 1 ∧
        x.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1) := by
    have hx := IScalar.hBounds x
    have hnum : IScalarTy.I64.numBits = 64 := by decide
    have hmax : (IScalar.cMax IScalarTy.I64 : ℤ) = 2 ^ 63 - 1 := by decide
    rw [hnum] at hx ⊢
    rw [hmax] at h
    constructor
    · omega
    · omega

  /-- Incrementing a `Std.I64` value by one, when there is no wraparound. -/
  lemma i64_add_one (x : Std.I64) (h : x.val + 1 ≤ IScalar.cMax IScalarTy.I64) :
      (x + 1#i64 : Result Std.I64)
        = ok (IScalar.ofIntCore (x.val + 1) (i64_add_one_bound x h)) := by
    show Aeneas.Std.IScalar.add x (1#i64) = _
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk
      Aeneas.Std.IScalar.tryMkOpt Aeneas.Std.Result.ofOption
    have hnum : IScalarTy.I64.numBits = 64 := by decide
    have h1 : (1#i64).val = 1 := rfl
    have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (x.val + (1#i64).val) = true := by
      unfold Aeneas.Std.IScalar.check_bounds
      rw [decide_eq_true_iff, hnum, h1]
      have hx := IScalar.hBounds x
      rw [hnum] at hx
      have hmax : (IScalar.cMax IScalarTy.I64 : ℤ) = 2 ^ 63 - 1 := by decide
      rw [hmax] at h
      constructor
      · omega
      · omega
    rw [dif_pos hb]
    rfl

  /-- Inner loop body at a valid index continues. -/
  def newCov (covered : Bool) (r0 r1 x : Std.I64) : Bool :=
    if r0 ≤ x then (if x ≤ r1 then true else covered) else covered

  lemma body_cont (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64) (covered : Bool)
      (i : Std.Usize) (h : i.val < ranges.val.length) (hlen : ranges.val.length ≤ 50)
      (r0 r1 : Std.I64) (hr : ranges.val[i.val].val = [r0, r1]) :
      ∃ next : Std.Usize, next.val = i.val + 1 ∧
        is_covered_loop0_loop0.body ranges x covered i
          = ok (ControlFlow.cont (newCov covered r0 r1 x, next)) := by
    refine ⟨UScalar.ofNatCore (i.val + 1)
      (UScalar.bound_suffices UScalarTy.Usize (i.val + 1)
        (le_trans (by omega) cMax_ge_50)), rfl, ?_⟩
    unfold is_covered_loop0_loop0.body
    rw [sliceIndexUsize_eq ranges i h]
    have h0 : (ranges.val[i.val]).val.length = 2 := by rw [hr]; rfl
    have h1 : (ranges.val[i.val]).val.length = 2 := by rw [hr]; rfl
    rw [if_pos (by show i.val < ranges.val.length; exact h)]
    simp only [bind_ok, vecIndex0_eq (ranges.val[i.val]) (by omega),
      vecIndex1_eq (ranges.val[i.val]) (by omega), hr,
      List.getElem_cons_zero, List.getElem_cons_succ, newCov]
    rw [uscalar_add_one i (le_trans (by omega) cMax_ge_50)]
    split_ifs <;> simp only [bind_ok]

  def IsIntervalAt (ranges : Slice (alloc.vec.Vec Std.I64)) (i : Nat) (s e : Int) : Prop :=
    ∃ row : alloc.vec.Vec Std.I64, ranges.val[i]? = some row ∧ rowInts row = [s, e]

  def RowsWellFormed (ranges : Slice (alloc.vec.Vec Std.I64)) : Prop :=
    1 ≤ ranges.val.length ∧ ranges.val.length ≤ 50 ∧
      ∀ i, i < ranges.val.length → ∃ s e : Int, IsIntervalAt ranges i s e ∧ 1 ≤ s ∧ s ≤ e ∧ e ≤ 50

  def BoundsWellFormed (left right : Std.I64) : Prop :=
    1 ≤ left.val ∧ left.val ≤ right.val ∧ right.val ≤ 50

  def CoversPoint (ranges : Slice (alloc.vec.Vec Std.I64)) (i : Nat) (x : Int) : Prop :=
    ∃ s e : Int, IsIntervalAt ranges i s e ∧ s ≤ x ∧ x ≤ e

  def CoversInterval (ranges : Slice (alloc.vec.Vec Std.I64)) (i : Nat) (l r : Int) : Prop :=
    ∃ s e : Int, IsIntervalAt ranges i s e ∧ s ≤ l ∧ r ≤ e

  def Covered (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64) : Prop :=
    ∀ x : Int, left.val ≤ x → x ≤ right.val →
      ∃ i, i < ranges.val.length ∧ CoversPoint ranges i x

  /-- If a mapped list equals [s, e], the list is [a, b] with f a = s, f b = e. -/
  lemma map_eq_pair {α β : Type} (f : α → β) (l : List α) {s e : β}
      (h : l.map f = [s, e]) :
      ∃ a b : α, l = [a, b] ∧ f a = s ∧ f b = e := by
    match hl : l with
    | a :: b :: [] =>
      have hmap : [f a, f b] = [s, e] := by
        have : List.map f [a, b] = [s, e] := h
        simpa using this
      refine ⟨a, b, rfl, ?_, ?_⟩
      · have := congrArg (fun l => l[0]?) hmap
        simpa using this
      · have := congrArg (fun l => l[1]?) hmap
        simpa using this
    | [] => simp at h
    | a :: [] => simp at h

  -- Raw predicate: a row covers point x (as I64 comparisons on values).
  def RawCoverRow (row : alloc.vec.Vec Std.I64) (x : Std.I64) : Prop :=
    ∃ s e : Int, row.val.map (·.val) = [s, e] ∧ s ≤ x.val ∧ x.val ≤ e

  -- Bool-valued coverage predicate over indices ≥ i.
  open Classical in
  noncomputable def CoversAny (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
      (i : Std.Usize) : Bool :=
    decide (∃ k : Fin ranges.val.length, i.val ≤ k.val ∧
      RawCoverRow (ranges.val[k.val]) x)

  lemma coversAny_iff (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64) (i : Std.Usize) :
      (CoversAny ranges x i = true ↔
        ∃ k : Fin ranges.val.length, i.val ≤ k.val ∧
          RawCoverRow (ranges.val[k.val]) x) := by
    classical
    unfold CoversAny
    exact decide_eq_true_iff

  /-- Inner-loop characterization: after iterating from index `i`, the loop returns
    the accumulated `c` OR some index `k ≥ i` (still within range) that covers `x`. -/
  lemma inner_char (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
      (hR : RowsWellFormed ranges) (hlen : ranges.val.length ≤ 50) (n : Nat) :
      ∀ (i : Std.Usize) (c : Bool), ranges.val.length ≤ i.val + n →
        is_covered_loop0_loop0 ranges x c i
          = ok (c || CoversAny ranges x i) := by
    induction n with
    | zero =>
      intro i c hn
      -- i.val ≥ len already, so the body terminates immediately.
      have hle : ranges.val.length ≤ i.val := by omega
      unfold is_covered_loop0_loop0
      rw [loop_step]
      simp only []
      rw [body_done ranges x c i hle]
      simp only [bind_ok]
      have hno : CoversAny ranges x i = false := by
        apply Bool.eq_false_of_ne_true
        rw [coversAny_iff]
        rintro ⟨k, hk1, hk2, hk3⟩
        omega
      rw [hno, Bool.or_false]
    | succ m ih =>
      intro i c hn
      rcases Nat.lt_or_ge i.val ranges.val.length with hlt | hge
      · -- valid index: take one step
        obtain ⟨r0, r1, hr⟩ : ∃ r0 r1 : Std.I64, ranges.val[i.val].val = [r0, r1] := by
          obtain ⟨_, _, hrows⟩ := hR
          obtain ⟨s, e, hrow, _, _, _⟩ := hrows i.val hlt
          obtain ⟨row, hidx, hmap⟩ := hrow
          -- the actual row values: row.val = [a, b] with a.val = s, b.val = e
          obtain ⟨a, b, hab, ha, hb⟩ := map_eq_pair (fun v : Std.I64 => v.val) row.val (s := s) (e := e)
            hmap
          have hge : ranges.val[i.val] = row := by
            have hpos := getElem?_pos (ranges.val) i.val hlt
            rw [hidx] at hpos
            exact (Option.some.injEq _ _ ▸ hpos).symm
          refine ⟨a, b, ?_⟩
          rw [hge, hab]
        -- next index value
        have hnext : (i.val + 1) ≤ UScalar.cMax UScalarTy.Usize :=
          le_trans (by omega) cMax_ge_50
        set next : Std.Usize := UScalar.ofNatCore (i.val + 1)
          (UScalar.bound_suffices UScalarTy.Usize (i.val + 1) hnext) with hnextdef
        have hnextval : next.val = i.val + 1 := rfl
        unfold is_covered_loop0_loop0
        rw [loop_step]
        simp only [bind_ok]
        -- reduce body
        obtain ⟨next', hnext'val, hbody⟩ :=
          body_cont ranges x c i hlt hlen r0 r1 hr
        -- next' must be the same as next
        have heq : next' = next := by
          have hval : next'.val = next.val := by rw [hnext'val, hnextval]
          exact UScalar.val_eq_imp_iff.mpr hval
        rw [hbody, heq]
        -- now apply IH at next with accumulated value newCov c r0 r1 x
        have hIH := ih next (newCov c r0 r1 x) (by omega)
        simp only [bind_ok]
        show is_covered_loop0_loop0 ranges x (newCov c r0 r1 x) next = _
        rw [hIH]
        -- relate: goal is ok (newCov c r0 r1 x || CoversAny next)
        --       = ok (c || CoversAny i)
        have hrow_cover : RawCoverRow (ranges.val[i.val]) x ↔ (r0 ≤ x ∧ x ≤ r1) := by
          constructor
          · rintro ⟨s, e, hmap, hs, he⟩
            have hmap0 : (ranges.val[i.val]).val.map (·.val) = [r0.val, r1.val] := by
              rw [hr]; rfl
            rw [hmap0] at hmap
            have h0 := congrArg (fun l => l[0]?) hmap
            have h1 := congrArg (fun l => l[1]?) hmap
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1
            have hse : s = r0.val := (Option.some_inj.mp h0).symm
            have hse2 : e = r1.val := (Option.some_inj.mp h1).symm
            subst hse hse2
            constructor
            · exact (IScalar.le_equiv _ _).mpr hs
            · exact (IScalar.le_equiv _ _).mpr he
          · rintro ⟨hs, he⟩
            refine ⟨r0.val, r1.val, by rw [hr]; rfl, ?_, ?_⟩
            · exact (IScalar.le_equiv _ _).mp hs
            · exact (IScalar.le_equiv _ _).mp he
        -- CoversAny i ↔ RawCoverRow_i ∨ CoversAny next
        have hsplit : CoversAny ranges x i ↔
            RawCoverRow (ranges.val[i.val]) x ∨ CoversAny ranges x next := by
          rw [coversAny_iff, coversAny_iff]
          constructor
          · rintro ⟨k, hk1, hk3⟩
            rcases Nat.lt_or_ge k.val (i.val + 1) with hlt2 | hge2
            · refine Or.inl ?_
              have hki : k.val = i.val := by omega
              have hgeq : ranges.val[k.val] = ranges.val[i.val] := by
                congr 1
              rw [← hgeq]; exact hk3
            · exact Or.inr ⟨k, by omega, hk3⟩
          · rintro (hcov | ⟨k, hk1, hk3⟩)
            · exact ⟨⟨i.val, hlt⟩, Nat.le_refl _, hcov⟩
            · exact ⟨k, by omega, hk3⟩
        -- case split on whether row i covers
        by_cases hcov : r0 ≤ x ∧ x ≤ r1
        · have hncov : newCov c r0 r1 x = true := by
            unfold newCov
            rw [if_pos hcov.1, if_pos hcov.2]
          have hci : CoversAny ranges x i := by
            rw [hsplit]; exact Or.inl (hrow_cover.mpr hcov)
          rw [hncov]
          simp only [Bool.true_or]
          rw [hci]
          cases c <;> rfl
        · have hncov : newCov c r0 r1 x = c := by
            unfold newCov
            by_cases h1 : r0 ≤ x
            · rw [if_pos h1, if_neg (by intro h2; exact hcov ⟨h1, h2⟩)]
            · rw [if_neg h1]
          rw [hncov]
          congr 1
          -- CoversAny i = CoversAny next (since row i does not cover)
          have hrow_i : ¬ RawCoverRow (ranges.val[i.val]) x := fun hr => hcov (hrow_cover.mp hr)
          have hiff : (CoversAny ranges x i = true) ↔ (CoversAny ranges x next = true) := by
            rw [hsplit]
            constructor
            · intro h; exact h.resolve_left hrow_i
            · intro h; exact Or.inr h
          have hcovnext : CoversAny ranges x i = CoversAny ranges x next :=
            Bool.eq_iff_iff.mpr hiff
          rw [hcovnext]
      · -- i out of bounds, same as base case
        have hle : ranges.val.length ≤ i.val := hge
        unfold is_covered_loop0_loop0
        rw [loop_step]
        simp only []
        rw [body_done ranges x c i hle]
        simp only [bind_ok]
        have hno : CoversAny ranges x i = false := by
          apply Bool.eq_false_of_ne_true
          rw [coversAny_iff]
          rintro ⟨k, hk1, hk2, hk3⟩
          omega
        rw [hno, Bool.or_false]

  /-- Inner loop at index 0 returns `CoversAny ranges x 0` (the `false || ·` simplifies away). -/
  lemma inner_char_zero (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
      (hR : RowsWellFormed ranges) (hlen : ranges.val.length ≤ 50) :
      is_covered_loop0_loop0 ranges x false 0#usize
        = ok (CoversAny ranges x 0#usize) := by
    have h := inner_char ranges x hR hlen (ranges.val.length) 0#usize false (by omega)
    show is_covered_loop0_loop0 ranges x false 0#usize = _
    rw [h]
    simp only [Bool.false_or]

  /-- Outer-loop characterization: iterating from `x`, the function returns `true`
    exactly when every integer `y` with `x ≤ y ≤ right` is covered by some interval
    (as `CoversAny ranges y 0`). -/
  lemma outer_char (ranges : Slice (alloc.vec.Vec Std.I64)) (right : Std.I64)
      (hR : RowsWellFormed ranges) (hlen : ranges.val.length ≤ 50) (hright50 : right.val ≤ 50)
      (n : Nat) :
      ∀ (x : Std.I64), right.val < x.val + n →
        ((is_covered_loop0 ranges right x = ok true) ↔
          (∀ y : Std.I64, x.val ≤ y.val → y.val ≤ right.val →
              CoversAny ranges y 0#usize)) := by
    induction n with
    | zero =>
      intro x hx
      -- right.val < x.val, so x > right and the body terminates immediately.
      have hlt : ¬ (x ≤ right) := by
        show ¬ (x.val ≤ right.val); omega
      unfold is_covered_loop0
      rw [loop_step]
      have hbody : is_covered_loop0.body ranges right x = ok (ControlFlow.done true) := by
        unfold is_covered_loop0.body
        rw [if_neg hlt]
      rw [hbody]
      simp only [bind_ok]
      -- goal: (ok true = ok true) ↔ (∀ y, x ≤ y ≤ right → CoversAny ranges y 0); vacuous
      have hgt : right.val < x.val := by omega
      constructor
      · intro _ y hy1 hy2
        omega
      · intro _; trivial
    | succ m ih =>
      intro x hx
      -- right.val < x.val + (m+1), i.e. right.val ≤ x.val + m
      have hxm : right.val ≤ x.val + m := by omega
      unfold is_covered_loop0
      rw [loop_step]
      by_cases hxr : x ≤ right
      · -- x ≤ right
        unfold is_covered_loop0.body
        rw [if_pos hxr]
        -- reduce the inner loop call
        rw [inner_char_zero ranges x hR hlen]
        simp only [bind_ok]
        by_cases hcov : CoversAny ranges x 0#usize
        · -- covered
          rw [if_pos hcov]
          by_cases hx_eq : x = right
          · -- x = right: result is done true; LHS true; RHS: only y=x covered = hcov
            rw [if_pos hx_eq]
            simp only [bind_ok]
            -- goal: (ok true = ok true) ↔ (∀ y, x ≤ y ≤ right → CoversAny y 0)
            constructor
            · intro _ y hy1 hy2
              have hxv : x.val = right.val := congrArg (fun z : Std.I64 => z.val) hx_eq
              have hyx : y = x := by
                apply IScalar.val_eq_imp; show y.val = x.val; omega
              subst hyx; exact hcov
            · intro _; trivial
          · -- x < right: recurse on x+1
            rw [if_neg hx_eq]
            have hxlt : x.val < right.val := by
              rcases lt_or_eq_of_le (show x.val ≤ right.val from hxr) with h | h
              · exact h
              · exact absurd (by apply IScalar.val_eq_imp; show x.val = right.val; exact h) hx_eq
            have hbound : x.val + 1 ≤ IScalar.cMax IScalarTy.I64 := by
              have hmax : (IScalar.cMax IScalarTy.I64 : ℤ) = 2 ^ 63 - 1 := by decide
              have hb := IScalar.hBounds x
              have hnum : IScalarTy.I64.numBits = 64 := by decide
              rw [hnum] at hb
              omega
            rw [i64_add_one x hbound]
            simp only [bind_ok]
            set s : Std.I64 := IScalar.ofIntCore (x.val + 1) (i64_add_one_bound x hbound) with hs
            have hsval : s.val = x.val + 1 := IScalar.ofInt_val_eq _
            have hIHrec : right.val < s.val + m := by rw [hsval]; omega
            have hIH := ih s hIHrec
            have hgoal :
                (is_covered_loop0 ranges right s = ok true) ↔
                  (∀ y : Std.I64, s.val ≤ y.val → y.val ≤ right.val →
                      CoversAny ranges y 0#usize) := hIH
            -- the actual goal LHS is defeq to the above; rewrite via change
            change ((is_covered_loop0 ranges right s = ok true) ↔
                (∀ y : Std.I64, x.val ≤ y.val → y.val ≤ right.val →
                      CoversAny ranges y 0#usize))
            rw [hgoal]
            -- goal: (Ploop over s) ↔ (Qtarget over x)
            constructor
            · -- Ploop → Qtarget: a y covered in [s,right]; if y = x use hcov
              intro hP y hy1 hy2
              rcases lt_or_ge (x.val : ℤ) (y.val : ℤ) with hlt | hge
              · have hy1' : s.val ≤ y.val := by rw [hsval]; omega
                exact hP y hy1' hy2
              · have hyx : y = x := by
                  apply IScalar.val_eq_imp; show y.val = x.val; omega
                subst hyx; exact hcov
            · -- Qtarget → Ploop: y ≥ x+1 = s
              intro hQ y hy1 hy2
              have hy1' : x.val ≤ y.val := by rw [hsval] at hy1; omega
              exact hQ y hy1' hy2
        · -- not covered
          rw [if_neg hcov]
          simp only [bind_ok]
          -- goal: (ok false = ok true) ↔ (∀ y, x ≤ y ≤ right → CoversAny y 0)
          constructor
          · intro hfalse; exact absurd hfalse (by simp)
          · intro hQ
            exact absurd (hQ x (le_refl _) (show x.val ≤ right.val from hxr)) hcov
      · -- x > right: terminates with done true
        have hbody : is_covered_loop0.body ranges right x = ok (ControlFlow.done true) := by
          unfold is_covered_loop0.body
          rw [if_neg hxr]
        rw [hbody]
        simp only [bind_ok]
        -- goal: (ok true = ok true) ↔ (∀ y, x ≤ y ≤ right → CoversAny y 0); vacuous
        have hgt : right.val < x.val := by
          by_contra hle
          exact hxr (by show x.val ≤ right.val; omega)
        constructor
        · intro _ y hy1 hy2; omega
        · intro _; trivial

  /-- The function returns a result r, and r is true if and only if for every integer x with left <= x <= right, there exists an index i with 0 <= i < len(ranges) such that start_i <= x <= end_i. Here start_i and end_i are the two entries of ranges[i], and intervals are inclusive.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_1 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right) :
      ∃ r : Bool, is_covered ranges left right = ok r ∧ (r = true ↔ Covered ranges left right) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right), ∃ r : Bool, is_covered ranges left right = ok r ∧ (r = true ↔ Covered ranges left right)) := by
    sorry

  /-- The function returns a result r and does not fail: it does not return an error, panic, or out-of-bounds/overflow failure for any input satisfying the preconditions.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_2 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right) :
      ∃ r : Bool, is_covered ranges left right = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right), ∃ r : Bool, is_covered ranges left right = ok r) := by
    sorry

  /-- Whenever the function returns false, there exists an integer x with left <= x <= right such that for every index i with 0 <= i < len(ranges), either x < start_i or x > end_i. In other words, a false answer always has a witness x in [left, right] that is not covered by any interval.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_3 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : is_covered ranges left right = ok false) :
      ∃ x : Int, left.val ≤ x ∧ x ≤ right.val ∧
        ∀ i, i < ranges.val.length → ∀ s e : Int, IsIntervalAt ranges i s e → (x < s ∨ e < x) := by
    have hlen50 : ranges.val.length ≤ 50 := hR.2.1
    have hr50 : right.val ≤ 50 := hB.2.2
    -- apply outer_char at x = left, n = right.val - left.val + 1
    have hiff := outer_char ranges right hR hlen50 hr50 50 left
      (by
        have h1 : (1 : ℤ) ≤ left.val := hB.1
        have h2 : right.val ≤ 50 := hr50
        push_cast
        omega)
    -- LHS is false since result = ok false
    have hnotcovered : ¬ (∀ y : Std.I64, left.val ≤ y.val → y.val ≤ right.val →
        CoversAny ranges y 0#usize) := by
      intro hQ
      have htrue : is_covered_loop0 ranges right left = ok true := hiff.mpr hQ
      rw [show is_covered ranges left right = is_covered_loop0 ranges right left from rfl] at h
      rw [htrue] at h
      exact absurd h (by simp)
    push_neg at hnotcovered
    obtain ⟨y0, hy0l, hy0r, hy0nc⟩ := hnotcovered
    refine ⟨y0.val, hy0l, hy0r, ?_⟩
    intro i hi s e hie
    -- y0 does not cover ranges.val[i]
    have hno_cover : ¬ RawCoverRow (ranges.val[i]) y0 := by
      intro hcov
      apply hy0nc
      rw [coversAny_iff]
      exact ⟨⟨i, hi⟩, Nat.zero_le _, hcov⟩
    -- but the interval at i is [s,e], so covering would mean s ≤ y0 ≤ e
    obtain ⟨row, hidx, hmap⟩ := hie
    obtain ⟨a, b, hab, ha, hb⟩ := map_eq_pair (fun v : Std.I64 => v.val) row.val (s := s) (e := e)
      hmap
    have hrow_eq : ranges.val[i] = row := by
      have hpos := getElem?_pos (ranges.val) i hi
      rw [hidx] at hpos
      exact (Option.some.injEq _ _ ▸ hpos).symm
    -- if neither y0 < s nor e < y0, then s ≤ y0 ≤ e, so it covers: contradiction
    by_contra hcon
    push_neg at hcon
    apply hno_cover
    refine ⟨s, e, ?_, ?_, ?_⟩
    · show (ranges.val[i]).val.map (·.val) = [s, e]
      rw [hrow_eq]; exact hmap
    · exact hcon.1
    · exact hcon.2

  theorem spec_3_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (h : is_covered ranges left right = ok false), ∃ x : Int, left.val ≤ x ∧ x ≤ right.val ∧
          ∀ i, i < ranges.val.length → ∀ s e : Int, IsIntervalAt ranges i s e → (x < s ∨ e < x)) := by
    sorry

  /-- If there exists an index i with 0 <= i < len(ranges) such that start_i <= left and right <= end_i, then the function returns true.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_4 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : ∃ i, i < ranges.val.length ∧ CoversInterval ranges i left.val right.val) :
      is_covered ranges left right = ok true := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (h : ∃ i, i < ranges.val.length ∧ CoversInterval ranges i left.val right.val), is_covered ranges left right = ok true) := by
    sorry

  /-- If for every index i with 0 <= i < len(ranges), either end_i < left or start_i > right, then the function returns false.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_5 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : ∀ i, i < ranges.val.length → ∀ s e : Int, IsIntervalAt ranges i s e →
        (e < left.val ∨ s > right.val)) :
      is_covered ranges left right = ok false := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (h : ∀ i, i < ranges.val.length → ∀ s e : Int, IsIntervalAt ranges i s e →
          (e < left.val ∨ s > right.val)), is_covered ranges left right = ok false) := by
    sorry

  /-- For any array ranges' that is a permutation of ranges and satisfies the same interval constraints, if the function returns Boolean r on ranges with parameters left, right and returns Boolean r' on ranges' with the same left, right, then r = r'.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_6 (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (hR' : RowsWellFormed ranges')
      (hperm : ranges.val.Perm ranges'.val)
      (r r' : Bool) (h : is_covered ranges left right = ok r)
      (h' : is_covered ranges' left right = ok r') :
      r = r' := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (hR' : RowsWellFormed ranges')
        (hperm : ranges.val.Perm ranges'.val)
        (r r' : Bool) (h : is_covered ranges left right = ok r)
        (h' : is_covered ranges' left right = ok r'), r = r') := by
    sorry

  /-- For any index i with 0 <= i < len(ranges) such that end_i < left or start_i > right, if ranges_without_i is obtained by deleting entry i from ranges and still satisfies 1 <= len(ranges_without_i) <= 50 and all interval constraints, then whenever the function returns Boolean r on ranges and Boolean r' on ranges_without_i with the same left, right, we have r = r'.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_7 (ranges ranges_without_i : Slice (alloc.vec.Vec Std.I64))
      (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (i : Nat) (hi : i < ranges.val.length)
      (hdisj : ∀ s e : Int, IsIntervalAt ranges i s e → (e < left.val ∨ s > right.val))
      (hdel : ranges_without_i.val = ranges.val.eraseIdx i)
      (hRw : RowsWellFormed ranges_without_i)
      (r r' : Bool) (h : is_covered ranges left right = ok r)
      (h' : is_covered ranges_without_i left right = ok r') :
      r = r' := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (ranges ranges_without_i : Slice (alloc.vec.Vec Std.I64))
        (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (i : Nat) (hi : i < ranges.val.length)
        (hdisj : ∀ s e : Int, IsIntervalAt ranges i s e → (e < left.val ∨ s > right.val))
        (hdel : ranges_without_i.val = ranges.val.eraseIdx i)
        (hRw : RowsWellFormed ranges_without_i)
        (r r' : Bool) (h : is_covered ranges left right = ok r)
        (h' : is_covered ranges_without_i left right = ok r'), r = r') := by
    sorry

  /-- If the function returns true on ranges with parameters left, right, then for any array ranges' obtained by appending one or more intervals [s, e] with 1 <= s <= e <= 50 and with len(ranges') <= 50, the function returns true on ranges' with the same left, right.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_8 (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (happend : ∃ extra : List (alloc.vec.Vec Std.I64),
        extra ≠ [] ∧ ranges'.val = ranges.val ++ extra ∧
          ∀ row ∈ extra, ∃ s e : Int, rowInts row = [s, e] ∧ 1 ≤ s ∧ s ≤ e ∧ e ≤ 50)
      (hlen : ranges'.val.length ≤ 50)
      (h : is_covered ranges left right = ok true) :
      is_covered ranges' left right = ok true := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (happend : ∃ extra : List (alloc.vec.Vec Std.I64),
          extra ≠ [] ∧ ranges'.val = ranges.val ++ extra ∧
            ∀ row ∈ extra, ∃ s e : Int, rowInts row = [s, e] ∧ 1 ≤ s ∧ s ≤ e ∧ e ≤ 50)
        (hlen : ranges'.val.length ≤ 50)
        (h : is_covered ranges left right = ok true), is_covered ranges' left right = ok true) := by
    sorry

  /-- If the function returns true on ranges with parameters left, right, then for every right' with left <= right' <= right, the function returns true on ranges with parameters left, right'.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_9 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : is_covered ranges left right = ok true)
      (right' : Std.I64) (h1 : left.val ≤ right'.val) (h2 : right'.val ≤ right.val) :
      is_covered ranges left right' = ok true := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (h : is_covered ranges left right = ok true)
        (right' : Std.I64) (h1 : left.val ≤ right'.val) (h2 : right'.val ≤ right.val), is_covered ranges left right' = ok true) := by
    sorry

  /-- If the function returns true on ranges with parameters left, right, then for every left' with left <= left' <= right, the function returns true on ranges with parameters left', right.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_10 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : is_covered ranges left right = ok true)
      (left' : Std.I64) (h1 : left.val ≤ left'.val) (h2 : left'.val ≤ right.val) :
      is_covered ranges left' right = ok true := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (h : is_covered ranges left right = ok true)
        (left' : Std.I64) (h1 : left.val ≤ left'.val) (h2 : left'.val ≤ right.val), is_covered ranges left' right = ok true) := by
    sorry

  /-- If the function returns true on ranges with parameters left, right, and ranges' is an array of the same length such that each ranges'[i] = [start_i', end_i'] satisfies 1 <= start_i' <= start_i <= end_i <= end_i' <= 50, then the function returns true on ranges' with the same left, right.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_11 (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (hlen : ranges'.val.length = ranges.val.length)
      (hwide : ∀ i, i < ranges.val.length → ∃ s e s' e' : Int,
        IsIntervalAt ranges i s e ∧ IsIntervalAt ranges' i s' e' ∧
          1 ≤ s' ∧ s' ≤ s ∧ e ≤ e' ∧ e' ≤ 50)
      (h : is_covered ranges left right = ok true) :
      is_covered ranges' left right = ok true := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (hlen : ranges'.val.length = ranges.val.length)
        (hwide : ∀ i, i < ranges.val.length → ∃ s e s' e' : Int,
          IsIntervalAt ranges i s e ∧ IsIntervalAt ranges' i s' e' ∧
            1 ≤ s' ∧ s' ≤ s ∧ e ≤ e' ∧ e' ≤ 50)
        (h : is_covered ranges left right = ok true), is_covered ranges' left right = ok true) := by
    sorry

  end AegisSpec.IsCovered
