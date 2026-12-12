import Aegis.IsCovered.Code.Funs

/-
Proof of `spec_5` (check-if-all-the-integers-in-a-range-are-covered).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsCovered.is_covered`

LeetCode problem `check-if-all-the-integers-in-a-range-are-covered`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow
  open Aegis.IsCovered

  namespace AegisSpec.IsCovered

  def rowInts (row : alloc.vec.Vec Std.I64) : List Int := row.val.map (fun v => v.val)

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
    sorry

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

  -- ===== Helper lemmas for spec_5 =====

  -- helper: at an in-bounds index, the interval exists
  theorem interval_at (ranges : Slice (alloc.vec.Vec Std.I64)) (hR : RowsWellFormed ranges)
      (i : Nat) (hi : i < ranges.val.length) :
      ∃ s e : Int, IsIntervalAt ranges i s e := by
    obtain ⟨s, e, hint, _, _, _⟩ := hR.2.2 i hi
    exact ⟨s, e, hint⟩

  -- decompose a length-2 mapped list
  theorem list_two (l : List Std.I64) (s e : Int)
      (h : l.map (fun v => v.val) = [s, e]) :
      ∃ a b : Std.I64, l = [a, b] ∧ a.val = s ∧ b.val = e := by
    have hlen : l.length = 2 := by
      have := congrArg List.length h
      simpa using this
    match l, h, hlen with
    | [a, b], h, _ =>
      simp only [List.map_cons, List.map_nil] at h
      rw [List.cons.injEq, List.cons.injEq] at h
      exact ⟨a, b, rfl, h.1, h.2.1⟩
    | [], h, _ => simp at h
    | [a], h, _ => simp at h
    | a :: b :: c :: t, h, _ => simp at h

  -- CoversPointX uses the two I64 entries of the row at index j.
  def CoversPointX (ranges : Slice (alloc.vec.Vec Std.I64)) (j : Nat) (x : Std.I64) : Prop :=
      ∃ row : alloc.vec.Vec Std.I64, ranges.val[j]? = some row ∧
        row.val.length = 2 ∧ row.val.getD 0 default ≤ x ∧ x ≤ row.val.getD 1 default

  open Classical in
  noncomputable instance (ranges : Slice (alloc.vec.Vec Std.I64)) (j : Nat) (x : Std.I64) :
      Decidable (CoversPointX ranges j x) := Classical.dec _

  -- the interval row at an in-bounds index k
  theorem interval_row (ranges : Slice (alloc.vec.Vec Std.I64)) (hR : RowsWellFormed ranges)
      (k : Nat) (hk : k < ranges.val.length) :
      ∃ row : alloc.vec.Vec Std.I64, ranges.val[k]? = some row ∧ row.val.length = 2 := by
    obtain ⟨s, e, hint⟩ := interval_at ranges hR k hk
    obtain ⟨row, hrow, hmap⟩ := hint
    refine ⟨row, hrow, ?_⟩
    have := congrArg List.length hmap
    simpa [rowInts] using this

  -- successor value lemma: when no overflow, i + 1 = ok ⟨i.val + 1, _⟩
  theorem usucc_eq (i : Std.Usize)
      (ho : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
      (i + 1#usize : Result (UScalar UScalarTy.Usize)) =
        ok (⟨i.val + 1, ho⟩ : UScalar UScalarTy.Usize) := by
    have hcoe : ((1#usize : UScalar UScalarTy.Usize) : ℕ) = 1 := by rfl
    have hadd : (Add.add (↑i) (↑(1#usize) : ℕ)) = i.val + 1 := by rw [hcoe]
    have hcb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize (Add.add (↑i) (1 : ℕ)) = true := by
      unfold Aeneas.Std.UScalar.check_bounds
      simp only [decide_eq_true_eq]
      convert ho using 2
    unfold Aeneas.Std.instHAddUScalarResult Aeneas.Std.UScalar.add
      Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
      Aeneas.Std.Result.ofOption
    simp only [HAdd.hAdd, hadd]
    rw [dite_eq_left hcb]
    rfl

  -- the platform word size gives plenty of room
  theorem numBits_big : 50 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have h := (System.Platform.getNumBits ()).property
    show 50 < 2 ^ (System.Platform.getNumBits () : ℕ)
    rcases h with h | h <;> rw [h] <;> norm_num

  -- index 0/1 of a well-formed row returns the getD value
  theorem getElem_zero (row : alloc.vec.Vec Std.I64) (hlen2 : row.val.length = 2) :
      row.val[0]? = some (row.val.getD 0 default) := by
    match row.val, hlen2 with
    | a :: t, _ => rfl
    | [], hlen2 => simp at hlen2

  theorem getElem_one (row : alloc.vec.Vec Std.I64) (hlen2 : row.val.length = 2) :
      row.val[1]? = some (row.val.getD 1 default) := by
    match row.val, hlen2 with
    | [], hlen2 => simp at hlen2
    | a :: t, hlen2 =>
      match t, hlen2 with
      | b :: t', _ => rfl
      | [], hlen2 => simp at hlen2

  -- relation between Vec.index at 0/1 and row.getD
  theorem getD_zero (row : alloc.vec.Vec Std.I64) (s : Std.I64)
      (h : row.val[0]? = some s) : row.val.getD 0 default = s := by
    match row.val, h with
    | a :: t, h => rw [List.getD_cons_zero]; simpa using h
    | [], h => exact absurd h (by simp)

  theorem getD_one (row : alloc.vec.Vec Std.I64) (e : Std.I64)
      (h : row.val[1]? = some e) : row.val.getD 1 default = e := by
    match row.val, h with
    | [], h => exact absurd h (by simp)
    | a :: t, h =>
      match t, h with
      | b :: t', h => rw [show (1 : Nat) = 0 + 1 from rfl, List.getD_cons_succ]; simpa using h
      | [], h => exact absurd h (by simp)

  -- evaluate Vec.index at offset 0
  theorem vec_index_zero (row : alloc.vec.Vec Std.I64) (s : Std.I64)
      (h : row.val[0]? = some s) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) row 0#usize = ok s := by
    show (row.slice).index_usize (0#usize) = ok s
    unfold Aeneas.Std.Slice.index_usize
    have hs : row.slice[0#usize]? = some s := h
    rw [hs]

  -- evaluate Vec.index at offset 1
  theorem vec_index_one (row : alloc.vec.Vec Std.I64) (e : Std.I64)
      (h : row.val[1]? = some e) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) row 1#usize = ok e := by
    show (row.slice).index_usize (1#usize) = ok e
    unfold Aeneas.Std.Slice.index_usize
    have hs : row.slice[1#usize]? = some e := h
    rw [hs]

  -- evaluation of the inner loop body at an in-bounds index i (as Usize)
  theorem body_eval (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
      (i : Std.Usize) (hk : i.val < ranges.val.length) (hlen : ranges.val.length ≤ 50)
      (row₀ : alloc.vec.Vec Std.I64) (hs : ranges.val[i.val]? = some row₀)
      (hlen2 : row₀.val.length = 2) (covered : Bool) :
      is_covered_loop0_loop0.body ranges x covered i =
        ok (cont (decide (covered ∨ CoversPointX ranges i.val x),
          (⟨i.val + 1, by
            have h1 := UScalar.hmax i
            have h2 := numBits_big
            omega⟩ : UScalar UScalarTy.Usize))) := by
    unfold is_covered_loop0_loop0.body
    have hlt : i < Slice.len ranges := by
      show (i : Nat) < Slice.len ranges
      simpa [Aeneas.Std.Slice.len] using hk
    rw [if_pos hlt]
    have hidx : Slice.index_usize ranges i = ok row₀ := by
      unfold Aeneas.Std.Slice.index_usize
      have heq : ranges[i]? = ranges.val[i.val]? := rfl
      rw [heq, hs]
    rw [hidx]
    simp only [bind_ok]
    have h0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) row₀ 0#usize
        = ok (row₀.val.getD 0 default) :=
      vec_index_zero row₀ _ (getElem_zero row₀ hlen2)
    have h1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) row₀ 1#usize
        = ok (row₀.val.getD 1 default) :=
      vec_index_one row₀ _ (getElem_one row₀ hlen2)
    rw [h0, h1]
    simp only [bind_ok]
    have hcover : CoversPointX ranges i.val x ↔
        (row₀.val.getD 0 default ≤ x ∧ x ≤ row₀.val.getD 1 default) := by
      constructor
      · rintro ⟨row, hrow, _, hl, hr⟩
        have hrow_eq : row = row₀ := Option.some.inj (hrow.symm.trans hs)
        subst hrow_eq
        exact ⟨hl, hr⟩
      · rintro ⟨hl, hr⟩
        exact ⟨row₀, hs, hlen2, hl, hr⟩
    have hval : (if row₀.val.getD 0 default ≤ x then
          (if x ≤ row₀.val.getD 1 default then ok true else ok covered) else ok covered) =
        ok (decide (covered ∨ CoversPointX ranges i.val x)) := by
      by_cases hc0 : row₀.val.getD 0 default ≤ x <;>
        by_cases hc1 : x ≤ row₀.val.getD 1 default
      · simp only [if_pos hc0, if_pos hc1]; congr 1
        rw [eq_comm, decide_eq_true_iff]
        exact Or.inr (hcover.mpr ⟨hc0, hc1⟩)
      · have hncp : ¬ CoversPointX ranges i.val x :=
          fun hp => hc1 (hcover.mp hp).2
        simp only [if_pos hc0, if_neg hc1]; congr 1
        simp [hncp]
      · have hncp : ¬ CoversPointX ranges i.val x :=
          fun hp => hc0 (hcover.mp hp).1
        simp only [if_neg hc0]; congr 1
        simp [hncp]
      · have hncp : ¬ CoversPointX ranges i.val x :=
          fun hp => hc0 (hcover.mp hp).1
        simp only [if_neg hc0]; congr 1
        simp [hncp]
    rw [hval]
    have ho : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      have h1 := UScalar.hmax i
      have h2 := numBits_big
      omega
    rw [usucc_eq i ho]
    simp only [bind_ok]

  -- one-step unfolding of the inner loop
  set_option maxRecDepth 8000 in
  theorem loop1_step (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
      (covered : Bool) (i : Std.Usize) :
      is_covered_loop0_loop0 ranges x covered i = (do
        let r ← is_covered_loop0_loop0.body ranges x covered i
        match r with
          | cont p => loop (fun q => is_covered_loop0_loop0.body ranges x q.1 q.2) p
          | done y => ok y) := by
    show (Aeneas.Std.loop
        (fun p => is_covered_loop0_loop0.body ranges x p.1 p.2)) (covered, i) = _
    rw [Aeneas.Std.loop]
    dsimp only
    congr 1
    funext r
    cases r with
    | cont p => rfl
    | done y => rfl

  -- one-step unfolding of the outer loop
  theorem loop0_step (ranges : Slice (alloc.vec.Vec Std.I64)) (right x : Std.I64) :
      is_covered_loop0 ranges right x = (do
        let r ← is_covered_loop0.body ranges right x
        match r with
          | cont x1 => loop (fun x2 => is_covered_loop0.body ranges right x2) x1
          | done y => ok y) := by
    show (Aeneas.Std.loop
        (fun x1 => is_covered_loop0.body ranges right x1)) x = _
    rw [Aeneas.Std.loop]
    congr 1
    funext r
    cases r with
    | cont x1 => rfl
    | done y => rfl

  -- if no index from `i` onward covers `x`, the inner loop returns `covered`
  theorem loop1_no_cover (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
      (covered : Bool) (i : Std.Usize) (hlen : ranges.val.length ≤ 50)
      (hR : RowsWellFormed ranges)
      (hno : ∀ j, i.val ≤ j → j < ranges.val.length → ¬ CoversPointX ranges j x) :
      is_covered_loop0_loop0 ranges x covered i = ok covered := by
    induction hd : (ranges.val.length - i.val) using Nat.strong_induction_on generalizing i covered with
    | _ d ih =>
      by_cases hlt : i.val < ranges.val.length
      · obtain ⟨row₀, hs, hlen2⟩ := interval_row ranges hR i hlt
        have hbe := body_eval ranges x i hlt hlen row₀ hs hlen2 covered
        have hnocp : ¬ CoversPointX ranges i.val x := hno i.val (le_refl _) hlt
        have hcov : decide (covered ∨ CoversPointX ranges i.val x) = covered := by
          by_cases hco : covered = true
          · simp [hco, hnocp]
          · simp [hco, hnocp]
        have ho : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
          have h1 := UScalar.hmax i
          have h2 := numBits_big
          omega
        have hnext := ih (ranges.val.length - (i.val + 1)) (by omega)
          covered (⟨i.val + 1, ho⟩ : UScalar UScalarTy.Usize)
          (fun j hj hjlt => hno j
            (by have hj' : i.val + 1 ≤ j := hj; omega) hjlt) rfl
        rw [loop1_step ranges x covered i]
        have hbody : is_covered_loop0_loop0.body ranges x covered i
            = ok (cont (decide (covered ∨ CoversPointX ranges i.val x),
                (⟨i.val + 1, ho⟩ : UScalar UScalarTy.Usize))) := hbe
        rw [hbody, hcov]
        simp only [bind_ok]
        exact hnext
      · have hge : ranges.val.length ≤ i.val := Nat.le_of_not_lt hlt
        rw [loop1_step]
        have hbody : is_covered_loop0_loop0.body ranges x covered i
            = ok (done covered) := by
          unfold is_covered_loop0_loop0.body
          have hlt' : ¬ (i < Slice.len ranges) := by
            show ¬ ((i : Nat) < Slice.len ranges)
            simpa [Aeneas.Std.Slice.len] using hge
          rw [if_neg hlt']
        rw [hbody]
        simp only [bind_ok]

  theorem test_minimal (ranges : Slice (alloc.vec.Vec Std.I64)) :
      True := by
    trivial

  theorem spec_5 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : ∀ i, i < ranges.val.length → ∀ s e : Int, IsIntervalAt ranges i s e →
        (e < left.val ∨ s > right.val)) :
      is_covered ranges left right = ok false := by
    have hlr : left ≤ right := by
      show left.val ≤ right.val; exact hB.2.1
    -- no index covers `left`, from the hypothesis
    have hno : ∀ j, (0#usize : Std.Usize).val ≤ j → j < ranges.val.length →
        ¬ CoversPointX ranges j left := by
      intro j _ hjlt
      obtain ⟨s, e, hint⟩ := interval_at ranges hR j hjlt
      obtain ⟨row, hrow, hmap⟩ := hint
      rintro ⟨row', hrow', hlen2, hlo, hhi⟩
      have hrow_eq : row = row' := Option.some.inj (hrow.symm.trans hrow')
      subst hrow_eq
      obtain ⟨a, b, hab, ha, hb⟩ := list_two (row.val) s e hmap
      have hmap0 : (row.val.getD 0 default).val = s := by
        have hrow_eq2 : row.val = [a, b] := hab
        rw [hrow_eq2]; simpa using ha
      have hmap1 : (row.val.getD 1 default).val = e := by
        have hrow_eq2 : row.val = [a, b] := hab
        rw [hrow_eq2]; simpa using hb
      -- hlo : row.getD 0 ≤ left (I64), hhi : left ≤ row.getD 1
      have hlo_val : (row.val.getD 0 default).val ≤ left.val := by
        exact_mod_cast hlo
      have hhi_val : left.val ≤ (row.val.getD 1 default).val := by
        exact_mod_cast hhi
      rcases h j hjlt s e ⟨row, hrow, hmap⟩ with hcon | hcon
      · -- e < left.val, but left.val ≤ e = row.getD 1
        have he : (e : Int) = ((row.val.getD 1 default).val : Int) := hmap1.symm
        have hc : (e : Int) < (left.val : Int) := hcon
        omega
      · -- s > right.val, but s = row.getD 0 ≤ left ≤ right
        have hs : (s : Int) = ((row.val.getD 0 default).val : Int) := hmap0.symm
        have hc : (right.val : Int) < (s : Int) := hcon
        have hlr : left.val ≤ right.val := hB.2.1
        omega
    have hinner : is_covered_loop0_loop0 ranges left false 0#usize = ok false :=
      loop1_no_cover ranges left false 0#usize hR.2.1 hR hno
    show is_covered_loop0 ranges right left = ok false
    rw [loop0_step]
    have hbody : is_covered_loop0.body ranges right left = ok (done false) := by
      unfold is_covered_loop0.body
      rw [if_pos hlr, hinner]
      simp only [bind_ok]
      rw [if_neg (by decide : ¬ (false = true))]
    rw [hbody]
    simp only [bind_ok]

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
