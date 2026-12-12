import Aegis.IsCovered.Code.Funs

/-
Proof of `spec_4` (check-if-all-the-integers-in-a-range-are-covered).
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

 /-- An interval at index `j` covers the integer `x` (inclusively). -/
  def CovPt (ranges : Slice (alloc.vec.Vec Std.I64)) (j : Nat) (x : Int) : Prop :=
    ∃ s e : Int, IsIntervalAt ranges j s e ∧ s ≤ x ∧ x ≤ e

  /-- `Slice.index_usize` on an in-bounds index returns the element. -/
  theorem slice_index_usize_of_lt {α : Type*} (ranges : Slice α)
      (i : Usize) (h : (i : Nat) < ranges.val.length) :
      Slice.index_usize ranges i = ok (ranges.val[i]) := by
    unfold Aeneas.Std.Slice.index_usize
    have heq : ranges[i]? = some (ranges.val[i]) := by
      have h1 : ranges[i]? = (↑ranges.val)[(i : Nat)]? := rfl
      have h2 := List.getElem?_eq_getElem (i := (i : Nat)) h
      rw [h1, h2]
      rfl
    rw [heq]

  /-- `alloc.vec.Vec.index` on an in-bounds index returns the element. -/
  theorem vec_index_of_lt (row : alloc.vec.Vec Std.I64)
      (k : Usize) (h : (k : Nat) < row.val.length) :
      alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice Std.I64) row k = ok (row.val[k]) := by
    unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
      core.slice.index.Usize.index
    show Slice.index_usize row.slice k = _
    have hlen : (k : Nat) < row.slice.val.length := h
    exact slice_index_usize_of_lt row.slice k hlen

  /-- The function returns a result r, and r is true if and only if for every integer x with left <= x <= right, there exists an index i with 0 <= i < len(ranges) such that start_i <= x <= end_i. Here start_i and end_i are the two entries of ranges[i], and intervals are inclusive.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_1 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right) :
      ∃ r : Bool, is_covered ranges left right = ok r ∧ (r = true ↔ Covered ranges left right) := by
    sorry

  /-- Unfolding equation for the inner loop. -/
  theorem loop_unfold {α β : Type*} (body : α → Result (ControlFlow α β)) (init : α) :
      Aeneas.Std.loop body init =
        (do
          let r ← body init
          match r with
            | ControlFlow.cont x => Aeneas.Std.loop body x
            | ControlFlow.done v => ok v) := by
    conv_lhs => rw [Aeneas.Std.loop]
    rfl

  /-- The word size of `UScalarTy.Usize` is at least `32`. -/
  theorem numBits_Usize_ge : 32 ≤ UScalarTy.Usize.numBits := by
    have h : UScalarTy.Usize.numBits = System.Platform.numBits := by simp
    rw [h]
    exact System.Platform.le_numBits

  /-- The value of `i + 1#usize` in the Result monad, when the result is valid. -/
  theorem add_one_val (i : Std.Usize) (hbnd : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
      (i + 1#usize : Result (UScalar UScalarTy.Usize)) =
        ok (⟨(i : Nat) + 1, hbnd⟩ : Std.Usize) := by
    have hcb : UScalar.check_bounds UScalarTy.Usize ((i : Nat) + 1) = true :=
      decide_eq_true_eq.mpr hbnd
    conv_lhs => rw [show (i + 1#usize : Result (UScalar UScalarTy.Usize))
      = UScalar.tryMk UScalarTy.Usize ((i : Nat) + 1) from rfl]
    unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    rw [dif_pos hcb]
    rfl

  /-- The value of `x + 1#i64` in the Result monad, when the result is valid. -/
  theorem add_one_val_i64 (x : Std.I64)
      (hx : 0 ≤ (x.val : ℤ))
      (h1 : (x.val : ℤ) + 1 < 2 ^ (IScalarTy.I64.numBits - 1)) :
      ∃ w : IScalar IScalarTy.I64,
        (x + 1#i64 : Result (IScalar IScalarTy.I64)) = ok w ∧ (w : ℤ) = (x.val : ℤ) + 1 := by
    have hge : (0:ℤ) ≤ (x.val : ℤ) + 1 := by omega
    have pf : ((x.val : ℤ) + 1).toNat < 2 ^ IScalarTy.I64.numBits := by
      have key : (((x.val : ℤ) + 1).toNat : ℤ) < 2 ^ IScalarTy.I64.numBits := by
        rw [Int.toNat_of_nonneg hge]
        calc (x.val : ℤ) + 1 < 2 ^ (IScalarTy.I64.numBits - 1) := h1
          _ ≤ 2 ^ IScalarTy.I64.numBits := by
              apply pow_le_pow_right₀ (by norm_num) (by omega)
      exact_mod_cast key
    refine ⟨⟨((x.val : ℤ) + 1).toNat, pf⟩, ?_, ?_⟩
    · simp only [HAdd.hAdd, IScalar.add]
      show IScalar.tryMk IScalarTy.I64 (((x : IScalar IScalarTy.I64) : ℤ) +
        ((1#i64 : IScalar IScalarTy.I64) : ℤ)) = _
      have hval : ((x : IScalar IScalarTy.I64) : ℤ) +
          ((1#i64 : IScalar IScalarTy.I64) : ℤ) = (x.val : ℤ) + 1 := rfl
      rw [hval]
      unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
      have hcb : IScalar.check_bounds IScalarTy.I64 ((x.val : ℤ) + 1) = true := by
        rw [IScalar.check_bounds]
        apply decide_eq_true_eq.mpr
        refine ⟨?_, h1⟩
        have : (0:ℤ) ≤ 2 ^ (IScalarTy.I64.numBits - 1) := by positivity
        omega
      rw [dif_pos hcb]
      -- ofOption (some a) _ = ok a, then compare scalar values
      show ok _ = ok _
      congr 1
      -- both scalars have the same underlying natural value
      apply I64.bv_eq_imp_eq_iff.mpr
      apply BitVec.eq_of_toNat_eq
      have hge : (0:ℤ) ≤ (x.val : ℤ) + 1 := by omega
      have hlt : (x.val : ℤ) + 1 < 2 ^ IScalarTy.I64.numBits := by
        calc (x.val : ℤ) + 1 < 2 ^ (IScalarTy.I64.numBits - 1) := h1
          _ ≤ 2 ^ IScalarTy.I64.numBits := by
              apply pow_le_pow_right₀ (by norm_num) (by omega)
      have hnumbits : IScalarTy.I64.numBits = 64 := rfl
      have hmod : ((x.val : ℤ) + 1) % 2 ^ IScalarTy.I64.numBits = (x.val : ℤ) + 1 := by
        rw [hnumbits]
        apply Int.emod_eq_of_lt (by positivity) (by rw [hnumbits] at hlt; exact hlt)
      -- LHS reduces to ((x.val+1) % 2^numBits).toNat, RHS to (x.val+1).toNat
      show (((x.val : ℤ) + 1) % 2 ^ IScalarTy.I64.numBits).toNat = ((x.val : ℤ) + 1).toNat
      rw [hmod]
    · -- value coercion
      have hnatlt : ((x.val : ℤ) + 1).toNat < 2 ^ 63 := by
        have key : (((x.val : ℤ) + 1).toNat : ℤ) < 2 ^ 63 := by
          rw [Int.toNat_of_nonneg hge]
          calc (x.val : ℤ) + 1 < 2 ^ (IScalarTy.I64.numBits - 1) := h1
            _ = 2 ^ 63 := by rfl
        exact_mod_cast key
      show ((⟨((x.val : ℤ) + 1).toNat, pf⟩ : IScalar IScalarTy.I64) : ℤ) = (x.val : ℤ) + 1
      show BitVec.toInt _ = _
      unfold BitVec.toInt
      have hb : ((⟨((x.val : ℤ) + 1).toNat, pf⟩ : IScalar IScalarTy.I64).bv).toNat =
          ((x.val : ℤ) + 1).toNat := rfl
      rw [hb]
      have hlt : 2 * ((x.val : ℤ) + 1).toNat < 2 ^ IScalarTy.I64.numBits := by
        have hnumbits : IScalarTy.I64.numBits = 64 := rfl
        rw [hnumbits]
        omega
      rw [if_pos (by exact_mod_cast hlt)]
      exact_mod_cast Int.toNat_of_nonneg hge

  /-- One iteration of the inner loop, on a row whose first two entries are read
    successfully. -/
  theorem body_step (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
      (covered : Bool) (i : Std.Usize) (hR : RowsWellFormed ranges)
      (row : alloc.vec.Vec Std.I64)
      (hi : i < Slice.len ranges)
      (hrow : ranges.val[(i : Nat)] = row)
      (h0 : ((0#usize : Std.Usize) : Nat) < row.val.length)
      (h1 : ((1#usize : Std.Usize) : Nat) < row.val.length) :
      ∃ (d : Bool) (i3 : Std.Usize), is_covered_loop0_loop0.body ranges x covered i =
          ok (ControlFlow.cont (d, i3)) ∧ (i3 : Nat) = (i : Nat) + 1 ∧
        (d = true ↔ CovPt ranges i x ∨ covered = true) := by
    -- index in bounds
    have hlt : (i : Nat) < ranges.val.length := by
      simpa [Slice.len] using hi
    -- bound for the successor index
    have hbnd : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have hlen : ranges.val.length ≤ 50 := hR.2.1
      have hge : 6 ≤ UScalarTy.Usize.numBits := le_trans (by norm_num) numBits_Usize_ge
      have : (i : Nat) + 1 ≤ 50 := by omega
      calc (i : Nat) + 1 ≤ 50 := this
        _ < 2 ^ 6 := by norm_num
        _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hge
    -- interval data at index i
    obtain ⟨s, e, hrowI, hs1, hse, he50⟩ := hR.2.2 (i : Nat) hlt
    obtain ⟨row', hroweq, hrowints⟩ := hrowI
    -- the row at index i is `row` (both equal the in-bounds element)
    have hrowval : ranges.val[(i : Nat)] = row := hrow
    have hrow'val : ranges.val[(i : Nat)] = row' := by
      have h := List.getElem?_eq_getElem (i := (i : Nat)) hlt
      rw [hroweq] at h
      exact (Option.some.injEq _ _ ▸ h).symm
    have hroweq' : row = row' := hrowval.symm.trans hrow'val
    subst hroweq'
    have h0len : 0 < row.val.length := h0
    have h1len : 1 < row.val.length := h1
    -- row entries equal s and e (as I64 values)
    have hs : row.val[0].val = s := by
      have hmap : row.val.map (fun v => v.val) = ([s, e] : List Int) := hrowints
      have h := List.getElem_map_rev (f := fun v : Std.I64 => v.val)
        (l := row.val) (n := 0) (h := h0len)
      simp only [hmap] at h
      simpa using h
    have he : row.val[1].val = e := by
      have hmap : row.val.map (fun v => v.val) = ([s, e] : List Int) := hrowints
      have h := List.getElem_map_rev (f := fun v : Std.I64 => v.val)
        (l := row.val) (n := 1) (h := h1len)
      simp only [hmap] at h
      simpa using h
    -- the decision value
    refine ⟨(if row.val[(0#usize : Std.Usize)] ≤ x then
        (if x ≤ row.val[(1#usize : Std.Usize)] then true else covered)
        else covered), ⟨(i : Nat) + 1, hbnd⟩, ?_, rfl, ?_⟩
    · -- reduce the body
      have hsi : Slice.index_usize ranges i = ok row := by
        have := slice_index_usize_of_lt ranges i hi
        rw [this]; exact congrArg ok hrowval
      have hv0 : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice Std.I64) row (0#usize)
          = ok (row.val[(0#usize : Std.Usize)]) :=
        vec_index_of_lt row (0#usize) h0
      have hv1 : alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice Std.I64) row (1#usize)
          = ok (row.val[(1#usize : Std.Usize)]) :=
        vec_index_of_lt row (1#usize) h1
      have hadd : (i + 1#usize : Result (UScalar UScalarTy.Usize))
          = ok (⟨(i : Nat) + 1, hbnd⟩ : Std.Usize) := add_one_val i hbnd
      unfold is_covered_loop0_loop0.body
      rw [if_pos hi, hsi]
      simp only [bind_ok, hv0, hv1, hadd]
      split_ifs with hc0 hc1 <;> simp only [bind_ok]
    · -- the iff: d = true ↔ CovPt ranges i x ∨ covered = true
      -- the row entries at Usize indices agree with Nat indices
      have hi0 : row.val[(0#usize : Std.Usize)] = row.val[0] := by rfl
      have hi1 : row.val[(1#usize : Std.Usize)] = row.val[1] := by rfl
      -- interval at index i is [s, e]
      have hII : IsIntervalAt ranges (i : Nat) s e := ⟨row, hroweq, hrowints⟩
      -- s ≤ x ↔ row[0] ≤ x ; x ≤ e ↔ x ≤ row[1]
      have hsle : s ≤ x ↔ row.val[(0#usize : Std.Usize)] ≤ x := by
        rw [hi0]; constructor <;> intro h <;>
          (first | exact (by simpa [← hs] using h) | exact (by rw [← hs]; exact h))
      have hlex : x ≤ e ↔ x ≤ row.val[(1#usize : Std.Usize)] := by
        rw [hi1]; constructor <;> intro h <;>
          (first | exact (by simpa [← he] using h) | exact (by rw [← he]; exact h))
      constructor
      · intro hd
        by_cases h0' : row.val[(0#usize : Std.Usize)] ≤ x
        · by_cases h1' : x ≤ row.val[(1#usize : Std.Usize)]
          · exact Or.inl ⟨s, e, hII, hsle.mpr h0', hlex.mpr h1'⟩
          · -- d = covered here; so d = true means covered = true
            simp only [h0', if_true, h1', if_false] at hd
            exact Or.inr hd
        · -- d = covered here
          simp only [h0', if_false] at hd
          exact Or.inr hd
      · rintro (hcovpt | hcov)
        · -- CovPt ranges i x : some interval at index i covers x, i.e. [s,e]
          obtain ⟨s'', e'', hII'', hs''x, hs''xe⟩ := hcovpt
          obtain ⟨rowc, hroweqc, hrowintsc⟩ := hII''
          -- the interval at index i is uniquely [s, e]
          have hrval : ranges.val[(i : Nat)] = rowc := by
            have h := List.getElem?_eq_getElem (i := (i : Nat)) hlt
            rw [hroweqc] at h
            exact (Option.some.injEq _ _ ▸ h).symm
          have hc_eq : rowc = row := by rw [← hrval, hrowval]
          subst hc_eq
          -- both interval descriptions equal [s, e]
          have hpe : [s, e] = [s'', e''] := by rw [← hrowints, ← hrowintsc]
          have hsx : s ≤ x := by
            have hseq : s = s'' := by
              have h := congrArg (fun l => l.getD 0 0) hpe
              simpa using h
            rw [hseq]; exact hs''x
          have hxe : x ≤ e := by
            have hee : e = e'' := by
              have h := congrArg (fun l => l.getD 1 0) hpe
              simpa using h
            rw [hee]; exact hs''xe
          rw [if_pos (hsle.mp hsx), if_pos (hlex.mp hxe)]
        · subst hcov; simp

  /-- Characterisation of the inner loop: it reports `true` iff the accumulated
    `covered` is true, or some interval with index `j` satisfying `i ≤ j < len`
    covers the point `x`. -/
  theorem inner_loop_char (ranges : Slice (alloc.vec.Vec Std.I64))
      (hR : RowsWellFormed ranges) (x : Std.I64) (covered : Bool) (i : Usize) :
      ∃ c : Bool, is_covered_loop0_loop0 ranges x covered i = ok c ∧
        (c = true ↔ covered = true ∨ ∃ j, (i : Nat) ≤ j ∧ j < ranges.val.length ∧
          CovPt ranges j x) := by
    -- strong induction on the remaining number of indices
    generalize hk : ranges.val.length - (i : Nat) = k
    induction k using Nat.strong_induction_on generalizing i covered with
    | _ k IH =>
      by_cases hlt : (i : Nat) < ranges.val.length
      · -- process index i
        -- unfold one iteration
        rw [is_covered_loop0_loop0, loop_unfold]
        simp only []
        -- interval data at index i
        obtain ⟨s, e, hrow, hs1, hse, he50⟩ := hR.2.2 (i : Nat) hlt
        obtain ⟨row, hroweq, hrowints⟩ := hrow
        -- row has length 2
        have hrowlen : row.val.length = 2 := by
          have : row.val.map (fun v => v.val) = [s, e] := hrowints
          simpa [rowInts] using congrArg List.length this
        -- the row at index i is `row`
        have hrowval : ranges.val[(i : Nat)] = row := by
          have h := List.getElem?_eq_getElem (i := (i : Nat)) hlt
          rw [hroweq] at h
          exact (Option.some.injEq _ _ ▸ h).symm
        -- length conditions on the row
        have h0 : ((0#usize : Std.Usize) : Nat) < row.val.length := by
          rw [hrowlen]; decide
        have h1 : ((1#usize : Std.Usize) : Nat) < row.val.length := by
          rw [hrowlen]; decide
        -- one step of the body
        have hbody := body_step ranges x covered i hR row hlt hrowval h0 h1
        obtain ⟨d, i3, hbeq, hi3, hiff⟩ := hbody
        -- rewrite the body in the goal
        rw [hbeq]
        -- the bind + match on cont reduces the loop
        simp only [bind_ok]
        -- apply the induction hypothesis at i3
        have hlt3 : (i3 : Nat) < ranges.val.length ∨ (i3 : Nat) ≥ ranges.val.length := by omega
        have hmeasure : ranges.val.length - (i3 : Nat) < k := by
          rw [← hk, hi3]; omega
        obtain ⟨c', hc'eq, hc'iff⟩ := IH (ranges.val.length - (i3 : Nat)) hmeasure (i := i3) (covered := d) rfl
        refine ⟨c', ?_, ?_⟩
        · rw [← hc'eq]; rfl
        · -- combine the two characterizations
          constructor
          · intro hc
            rw [hc'iff] at hc
            rcases hc with hcov | ⟨j, hj1, hj2, hcovj⟩
            · -- d = true, so covered was already true via body iff
              rw [hiff] at hcov
              rcases hcov with hcovpt | hcovt
              · exact Or.inr ⟨i, Nat.le_refl _, hlt, hcovpt⟩
              · exact Or.inl hcovt
            · exact Or.inr ⟨j, Nat.le_trans (by omega) hj1, hj2, hcovj⟩
          · intro h
            rw [hc'iff]
            rcases h with hcov | ⟨j, hj1, hj2, hcovj⟩
            · -- initial covered true ⇒ d = true
              exact Or.inl (hiff.mpr (Or.inr hcov))
            · -- some interval at j ≥ i covers x
              by_cases hji : j = i
              · -- j = i covers x ⇒ d = true
                subst hji
                exact Or.inl (hiff.mpr (Or.inl hcovj))
              · -- j > i ⇒ i3 ≤ j
                refine Or.inr ⟨j, ?_, hj2, hcovj⟩
                have : (i : Nat) < j := lt_of_le_of_ne hj1 (fun he => hji he.symm)
                omega
      · -- i ≥ len: loop terminates immediately
        refine ⟨covered, ?_, ?_⟩
        · conv_lhs => rw [is_covered_loop0_loop0, loop_unfold]
          simp only [is_covered_loop0_loop0.body]
          have hcond : ¬ (i < ranges.len) := hlt
          rw [if_neg hcond]
          simp
        · constructor
          · intro hc; exact Or.inl hc
          · rintro (hc | ⟨j, hj1, hj2, _⟩)
            · exact hc
            · exact absurd hj2 (by omega)

  /-- Characterisation of the outer loop: starting from index `x`, it visits every
    integer `y` with `x ≤ y ≤ right`, running the inner loop (with fresh `covered`
    `false`) at each. It returns `true` iff every such `y` is covered by some
    interval. -/
  theorem outer_loop_char (ranges : Slice (alloc.vec.Vec Std.I64))
      (hR : RowsWellFormed ranges) (right x : Std.I64)
      (hlo : 0 ≤ x.val) (hhi : x.val ≤ 50) (hhi2 : right.val ≤ 50) :
      ∃ r : Bool, is_covered_loop0 ranges right x = ok r ∧
        (r = true ↔ ∀ y : Int, x.val ≤ y → y ≤ right.val →
          ∃ j, j < ranges.val.length ∧ CovPt ranges j y) := by
    -- strong induction on right - x
    revert hlo hhi hhi2
    generalize hk : (right.val - x.val).toNat = k
    induction k using Nat.strong_induction_on generalizing x with
    | _ k IH =>
      intro hlo hhi hhi2
      by_cases hx : x.val ≤ right.val
      · -- one step: process x, then continue from x+1
        rw [is_covered_loop0, loop_unfold]
        simp only [is_covered_loop0.body]
        rw [if_pos (show x ≤ right from hx)]
        -- inner loop at x with fresh covered = false
        obtain ⟨c, hceq, hciff⟩ := inner_loop_char ranges hR x false (0#usize)
        rw [hceq]
        simp only [bind_ok]
        -- c = true ↔ ∃ j < len, CovPt ranges j x
        have hinner : c = true ↔ ∃ j, j < ranges.val.length ∧ CovPt ranges j x := by
          rw [hciff]; simp
        by_cases hcov : c = true
        · -- x is covered; check if x = right (termination) or continue
          rw [if_pos hcov]
          by_cases hxr : x = right
          · -- termination: result is true
            refine ⟨true, ?_, ?_⟩
            · simp only [hxr, if_true, bind_ok]
            · constructor
              · intro _
                -- every y in [x, right] = {x} is covered
                intro y hy1 hy2
                have hyx : y = x := le_antisymm (by rw [hxr]; exact hy2) hy1
                subst hyx
                rw [hinner] at hcov
                exact hcov
              · intro _; rfl
          · -- continue from x+1
            -- bounds for x+1 (valid since x ≠ right and x.val ≤ right.val ≤ 50)
            have hxne : x.val ≠ right.val := fun he => hxr (IScalar.val_eq_imp x right he)
            have hxlt : x.val < right.val := lt_of_le_of_ne hx hxne
            have hrightpos : (0:ℤ) < right.val - x.val := by omega
            have h1bound : (x.val : ℤ) + 1 < 2 ^ (IScalarTy.I64.numBits - 1) := by
              have hnumbits : IScalarTy.I64.numBits = 64 := rfl
              rw [hnumbits]
              have hpow : (2:ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
              rw [hpow]
              have hbig : (51:ℤ) < 2 ^ 63 := by norm_num
              omega
            obtain ⟨w, hweq, hwval⟩ := add_one_val_i64 x hlo h1bound
            -- the successor index value
            have hx1 : (w : ℤ) = x.val + 1 := hwval
            -- integer facts about the successor difference
            have hd1 : (0:ℤ) ≤ right.val - ((x.val : ℤ) + 1) := by omega
            have hd2 : (0:ℤ) ≤ right.val - (x.val : ℤ) := by omega
            have heqn : (right.val - (w : ℤ)).toNat + 1 = (right.val - x.val).toNat := by
              rw [hx1]
              have ha : ((right.val - ((x.val : ℤ) + 1)).toNat : ℤ) = right.val - (x.val + 1) :=
                Int.toNat_of_nonneg hd1
              have hb : ((right.val - (x.val : ℤ)).toNat : ℤ) = right.val - x.val :=
                Int.toNat_of_nonneg hd2
              have : (((right.val - ((x.val : ℤ) + 1)).toNat + 1 : Nat) : ℤ) =
                  ((right.val - (x.val : ℤ)).toNat : ℤ) := by
                push_cast; rw [ha, hb]; ring
              exact_mod_cast this
            have hposn : 0 < (right.val - x.val).toNat := Int.lt_toNat.mpr hrightpos
            have hmeasure : (right.val - (w : ℤ)).toNat < k := by
              rw [← hk, ← heqn]; exact Nat.lt_succ_self _
            have hr50 : right.val ≤ 50 := hhi2
            have hwlo : (0:ℤ) ≤ (w : ℤ) := by rw [hx1]; omega
            have hwhi : (w : ℤ) ≤ 50 := by rw [hx1]; omega
            obtain ⟨r', hr'eq, hr'iff⟩ := IH (right.val - (w : ℤ)).toNat hmeasure w rfl hwlo hwhi hhi2
            refine ⟨r', ?_, ?_⟩
            · -- the outer step binds x+1#i64 = ok w, then continues
              simp only [hweq]
              rw [if_neg hxr]
              simp only [bind_ok]
              rw [← hr'eq]
              rfl
            · constructor
              · intro hrtrue
                rw [hr'iff] at hrtrue
                intro y hy1 hy2
                -- y in [x, right]: either y = x (covered by inner at x) or y ≥ x+1
                rcases eq_or_lt_of_le hy1 with hyx | hyx
                · subst hyx
                  rw [hinner] at hcov
                  exact hcov
                · -- y ≥ x+1
                  have hy1' : (w : ℤ) ≤ y := by rw [hx1]; omega
                  exact hrtrue y hy1' hy2
              · intro hall
                -- all y in [x, right] covered ⇒ in particular those in [x+1, right]
                have hall' : ∀ y : Int, (w : ℤ) ≤ y → y ≤ right.val →
                    ∃ j, j < ranges.val.length ∧ CovPt ranges j y := by
                  intro y hy1 hy2
                  exact hall y (by rw [hx1] at hy1; omega) hy2
                exact hr'iff.mpr hall'
        · -- x not covered: result false
          rw [if_neg hcov]
          refine ⟨false, ?_, ?_⟩
          · simp
          · constructor
            · intro hr; exact absurd hr (by simp)
            · intro hbad
              -- some y in [x,right] not covered; but x itself not covered ⇒ contradiction at x
              exact absurd (hbad x (le_refl _) hx) (by rw [hinner] at hcov; exact hcov)
      · -- x > right: loop terminates immediately with true
        rw [is_covered_loop0, loop_unfold]
        simp only [is_covered_loop0.body]
        rw [if_neg (show ¬ x ≤ right from hx)]
        refine ⟨true, ?_, ?_⟩
        · simp
        · constructor
          · intro _
            -- no y with x ≤ y ≤ right since x > right; vacuous
            intro y hy1 hy2
            omega
          · intro _; rfl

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
    obtain ⟨i₀, hi₀, s, e, hII, hsl, hre⟩ := h
    have hlo : (0:ℤ) ≤ left.val := by have := hB.1; omega
    have hhi : left.val ≤ 50 := by have := hB.2.1; have := hB.2.2; omega
    have hhi2 : right.val ≤ 50 := hB.2.2
    obtain ⟨r, eq, iff⟩ := outer_loop_char ranges hR right left hlo hhi hhi2
    have hrtrue : r = true := by
      rw [iff]
      intro y hy1 hy2
      -- every y in [left, right] is covered by interval at index i₀
      refine ⟨i₀, hi₀, s, e, hII, ?_, ?_⟩
      · omega
      · omega
    rw [show is_covered ranges left right = is_covered_loop0 ranges right left from rfl,
        eq, hrtrue]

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
