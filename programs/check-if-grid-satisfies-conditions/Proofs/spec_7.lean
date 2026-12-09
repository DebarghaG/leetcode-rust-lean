import Aegis.SatisfiesConditions.Code.Funs

/-
Proof of `spec_7` (check-if-grid-satisfies-conditions).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.SatisfiesConditions.satisfies_conditions`

LeetCode problem `check-if-grid-satisfies-conditions`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.SatisfiesConditions

  open Aegis.SatisfiesConditions

  def gridInts (grid : Slice (alloc.vec.Vec Std.I64)) : List (List Int) :=
    grid.val.map (fun v => v.val.map (fun x => x.val))

  def rowWidth (grid : Slice (alloc.vec.Vec Std.I64)) : Nat :=
    ((grid.val[0]?).map (fun v => v.val.length)).getD 0

  def cellAt (grid : Slice (alloc.vec.Vec Std.I64)) (i j : Nat) : Int :=
    ((gridInts grid).getD i []).getD j 0

  def gridCells (grid : Slice (alloc.vec.Vec Std.I64)) : List Int :=
    (gridInts grid).flatten

  def OccursInGrid (grid : Slice (alloc.vec.Vec Std.I64)) (x : Int) : Prop :=
    x ∈ gridCells grid

  def InjectiveOnGridValues (grid : Slice (alloc.vec.Vec Std.I64)) (f : Int → Int) : Prop :=
    ∀ x, OccursInGrid grid x → ∀ y, OccursInGrid grid y → f x = f y → x = y

  def SatInput (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) : Prop :=
    Slice.len grid = m ∧
    1 ≤ m ∧ m ≤ 10 ∧
    n = rowWidth grid ∧
    1 ≤ n ∧ n ≤ 10 ∧
    (∀ r, r ∈ gridInts grid → r.length = n) ∧
    (∀ i j, i < m → j < n → 0 ≤ cellAt grid i j ∧ cellAt grid i j ≤ 9)

  def VerticallyConstant (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) : Prop :=
    ∀ i j, i < m - 1 → j < n → cellAt grid i j = cellAt grid (i + 1) j

  def HorizontallyDistinct (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) : Prop :=
    ∀ i j, i < m → j < n - 1 → cellAt grid i j ≠ cellAt grid i (j + 1)

  set_option linter.deprecated false
  set_option linter.unusedVariables false

  /-- In-bounds access of `Slice.index_usize`. -/
  theorem index_usize_eq {α : Type} (grid : Slice α) (i : Std.Usize)
      (h : (i : Nat) < grid.val.length) :
      Slice.index_usize grid i = ok (grid.val[(i : Nat)]) := by
    unfold Slice.index_usize
    have key : grid[(i : Nat)]? = some (↑grid)[(i : Nat)] :=
      getElem?_pos (↑grid : List α) (i : Nat) h
    rw [show grid[(i : Std.Usize)]? = grid[(i : Nat)]? from rfl, key]
    rfl

  /-- In-bounds access of a vector by Usize index. -/
  theorem vec_index_eq (v : alloc.vec.Vec Std.I64) (j : Std.Usize)
      (h : (j : Nat) < v.val.length) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v j
        = ok (v.val[(j : Nat)]) := by
    show v.slice.index_usize j = ok (v.val[(j : Nat)])
    have hlen : v.slice.val.length = v.val.length := rfl
    exact index_usize_eq v.slice j (by rw [hlen]; exact h)

  /-- In-bounds value of `cellAt`. -/
  theorem cellAt_eq (grid : Slice (alloc.vec.Vec Std.I64)) (i j : Nat)
      (hi : i < grid.val.length)
      (hj : j < ((grid.val[i]).val).length) :
      cellAt grid i j = ((grid.val[i]).val[j] : Int) := by
    unfold cellAt gridInts
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      getElem?_pos (↑grid : List (alloc.vec.Vec Std.I64)) i hi]
    simp only [Option.map_some, Option.getD_some]
    rw [List.getElem?_map]
    rw [List.getElem?_eq_getElem hj]
    simp

  /-- Bridge: equality of two I64 cells iff equality of their `cellAt` (Int) values. -/
  theorem i64_eq_iff_cellAt_eq (grid : Slice (alloc.vec.Vec Std.I64)) (i j k : Nat)
      (hi : i < grid.val.length)
      (hj : j < ((grid.val[i]).val).length)
      (hk : k < ((grid.val[i]).val).length) :
      (grid.val[i].val[j] = grid.val[i].val[k]) ↔ (cellAt grid i j = cellAt grid i k) := by
    rw [cellAt_eq grid i j hi hj, cellAt_eq grid i k hi hk]
    constructor
    · intro h; rw [h]
    · intro h
      exact IScalar.val_eq_imp ((grid.val[i]).val[j]) ((grid.val[i]).val[k]) h

  /-- Bridge: equality of two I64 cells in different rows iff equality of their
      `cellAt` (Int) values. -/
  theorem i64_eq_iff_cellAt_eq_row (grid : Slice (alloc.vec.Vec Std.I64)) (i i' j : Nat)
      (hi : i < grid.val.length) (hi' : i' < grid.val.length)
      (hj : j < ((grid.val[i]).val).length) (hj' : j < ((grid.val[i']).val).length) :
      (grid.val[i].val[j] = grid.val[i'].val[j]) ↔ (cellAt grid i j = cellAt grid i' j) := by
    rw [cellAt_eq grid i j hi hj, cellAt_eq grid i' j hi' hj']
    constructor
    · intro h; rw [h]
    · intro h
      exact IScalar.val_eq_imp ((grid.val[i]).val[j]) ((grid.val[i']).val[j]) h

  /-- Adding one to a `Usize` in the scalar `Result` monad, when there is no overflow. -/
  theorem add_one_eq (j1 : Std.Usize)
      (hb : (j1 : Nat) + 1 ≤ UScalar.cMax UScalarTy.Usize) :
      ∃ v : Std.Usize, (j1 + 1#usize : Aeneas.Std.Result (UScalar UScalarTy.Usize))
        = Aeneas.Std.Result.ok v ∧ (v : Nat) = (j1 : Nat) + 1 := by
    have hcmax : UScalar.cMax UScalarTy.Usize = 4294967295 := by
      simp only [UScalar.cMax, UScalar.rMax]
      rfl
    have hbits : (4294967295 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
      have h32 : (32 : ℕ) ≤ UScalarTy.Usize.numBits := by
        show (32 : ℕ) ≤ System.Platform.numBits
        exact System.Platform.le_numBits
      calc (4294967295 : ℕ) < 2 ^ 32 := by norm_num
        _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32
    have hcb : UScalar.check_bounds UScalarTy.Usize ((j1:Nat)+1) = true := by
      unfold UScalar.check_bounds
      rw [decide_eq_true_eq]
      have hpos : (0 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by positivity
      rw [hcmax] at hb
      omega
    refine ⟨⟨(j1:Nat)+1, ?_⟩, ?_, rfl⟩
    · show (j1:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits
      rw [hcmax] at hb
      omega
    · show UScalar.tryMk UScalarTy.Usize ((j1:Nat)+1) = Aeneas.Std.Result.ok _
      unfold UScalar.tryMk UScalar.tryMkOpt
      rw [dif_pos hcb]
      rfl

  /-- The horizontal step block, evaluated in terms of `cellAt`. -/
  theorem horiz_step (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Std.Usize)
      (i : Std.Usize) (hi : (i : Nat) < grid.val.length)
      (j i1 : Std.Usize) (hjn : (j : Nat) < ((grid.val[(i : Nat)]).val).length)
      (hi1 : (i1 : Nat) < ((grid.val[(i : Nat)]).val).length) (ok1 : Bool) :
      (do let v ← grid.index_usize i
          let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v j
          let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i1
          if i2 = i3 then ok false else ok ok1)
        = (if cellAt grid (i : Nat) (j : Nat) = cellAt grid (i : Nat) (i1 : Nat)
              then ok false else ok ok1) := by
    rw [index_usize_eq grid i hi]
    simp only [Std.pure_bind]
    rw [vec_index_eq _ j hjn, vec_index_eq _ i1 hi1]
    simp only [Std.pure_bind]
    by_cases h : cellAt grid (i : Nat) (j : Nat) = cellAt grid (i : Nat) (i1 : Nat)
    · rw [if_pos h]
      have : ((grid.val[(i : Nat)]).val[(j : Nat)] : Std.I64)
          = ((grid.val[(i : Nat)]).val[(i1 : Nat)] : Std.I64) := by
        have := (i64_eq_iff_cellAt_eq grid (i : Nat) (j : Nat) (i1 : Nat) hi hjn hi1).mpr h
        exact this
      rw [if_pos this]
    · rw [if_neg h]
      have : ((grid.val[(i : Nat)]).val[(j : Nat)] : Std.I64)
          ≠ ((grid.val[(i : Nat)]).val[(i1 : Nat)] : Std.I64) := by
        intro he
        exact h ((i64_eq_iff_cellAt_eq grid (i : Nat) (j : Nat) (i1 : Nat) hi hjn hi1).mp he)
      rw [if_neg this]

  /-- The vertical step block with guard `i+1 < m` resolved to the positive side,
      evaluated in terms of `cellAt`. -/
  theorem vert_step_pos (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Std.Usize)
      (i : Std.Usize) (hi : (i : Nat) < grid.val.length)
      (hiub : (i : Nat) + 1 ≤ UScalar.cMax UScalarTy.Usize)
      (him : (i : Nat) + 1 < (m : Nat))
      (himlen : (i : Nat) + 1 < grid.val.length)
      (j : Std.Usize) (hjn : (j : Nat) < ((grid.val[(i : Nat)]).val).length)
      (hjn2 : (j : Nat) < ((grid.val[(i : Nat) + 1]).val).length) (ok2 : Bool) :
      (do let i2' ← i + 1#usize
          if i2' < m then
            do let v ← grid.index_usize i
               let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v j
               let v1 ← grid.index_usize i2'
               let i4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v1 j
               if (i3 != i4) = true then ok false else ok ok2
          else ok ok2 :
            Aeneas.Std.Result Bool)
        = (if cellAt grid (i : Nat) (j : Nat) ≠ cellAt grid ((i : Nat) + 1) (j : Nat)
              then ok false else ok ok2) := by
    obtain ⟨i2, hi2eq, hi2val⟩ := add_one_eq i hiub
    rw [hi2eq]
    simp only [Std.pure_bind]
    have hg : i2 < m := by
      rw [UScalar.lt_equiv]
      rw [hi2val]
      omega
    rw [if_pos hg]
    rw [index_usize_eq grid i hi]
    simp only [Std.pure_bind]
    rw [vec_index_eq _ j hjn]
    simp only [Std.pure_bind]
    have hi2len : (i2 : Nat) < grid.val.length := by rw [hi2val]; exact himlen
    rw [index_usize_eq grid i2 hi2len]
    simp only [Std.pure_bind]
    have hroweq : (grid.val[(i2 : Nat)] : alloc.vec.Vec Std.I64)
        = grid.val[(i : Nat) + 1] := getElem_congr_idx hi2val
    have hjn2' : (j : Nat) < ((grid.val[(i2 : Nat)]).val).length := by
      rw [show ((grid.val[(i2 : Nat)]).val).length = ((grid.val[(i : Nat) + 1]).val).length from by
        rw [hroweq]]; exact hjn2
    rw [vec_index_eq _ j hjn2']
    simp only [Std.pure_bind]
    have hrow2 : ((grid.val[(i2 : Nat)]).val[(j : Nat)] : Std.I64)
        = ((grid.val[(i : Nat) + 1]).val[(j : Nat)] : Std.I64) := by
      simp only [getElem_congr_idx hi2val]
    have hjn2row : (j : Nat) < ((grid.val[(i : Nat) + 1]).val).length := hjn2
    by_cases h : cellAt grid (i : Nat) (j : Nat) ≠ cellAt grid ((i : Nat) + 1) (j : Nat)
    · rw [if_pos h]
      have hne : ((grid.val[(i : Nat)]).val[(j : Nat)] : Std.I64)
          ≠ ((grid.val[(i2 : Nat)]).val[(j : Nat)] : Std.I64) := by
        rw [hrow2]
        intro he
        apply h
        exact (i64_eq_iff_cellAt_eq_row grid (i : Nat) ((i : Nat) + 1) (j : Nat) hi himlen hjn
          hjn2row).mp he
      rw [if_pos (by simp [hne])]
    · rw [if_neg h]
      have heq : ((grid.val[(i : Nat)]).val[(j : Nat)] : Std.I64)
          = ((grid.val[(i2 : Nat)]).val[(j : Nat)] : Std.I64) := by
        rw [hrow2]
        exact (i64_eq_iff_cellAt_eq_row grid (i : Nat) ((i : Nat) + 1) (j : Nat) hi himlen hjn
          hjn2row).mpr (not_not.mp h)
      rw [if_neg (by simp [heq])]

  /-- The vertical step block with guard `i+1 < m` resolved to the negative side,
      evaluated in terms of `cellAt`. -/
  theorem vert_step_neg (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Std.Usize)
      (i : Std.Usize) (hi : (i : Nat) < grid.val.length)
      (hiub : (i : Nat) + 1 ≤ UScalar.cMax UScalarTy.Usize)
      (hig : ¬ ((i : Nat) + 1 < (m : Nat)))
      (j : Std.Usize) (ok2 : Bool) :
      (do let i2' ← i + 1#usize
          if i2' < m then
            do let v ← grid.index_usize i
               let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v j
               let v1 ← grid.index_usize i2'
               let i4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v1 j
               if (i3 != i4) = true then ok false else ok ok2
          else ok ok2 :
            Aeneas.Std.Result Bool)
        = (ok ok2 : Aeneas.Std.Result Bool) := by
    obtain ⟨i2, hi2eq, hi2val⟩ := add_one_eq i hiub
    rw [hi2eq]
    simp only [Std.pure_bind]
    have hg : ¬ (i2 < m) := by
      rw [UScalar.lt_equiv, hi2val]
      exact hig
    rw [if_neg hg]

  /-- A "bad" column `k` on row `i`: either a horizontal collision (adjacent cells
      equal, when `k+1 < n`) or a vertical collision (adjacent row cells differ,
      when `i+1 < m`). -/
  def BadCol (grid : Slice (alloc.vec.Vec Std.I64)) (m n i : Std.Usize) (k : Nat) : Prop :=
    ((k + 1 < (n : Nat) ∧ cellAt grid (i : Nat) k = cellAt grid (i : Nat) (k + 1)) ∨
     ((i : Nat) + 1 < (m : Nat) ∧ cellAt grid (i : Nat) k ≠ cellAt grid ((i : Nat) + 1) k))

  /-- Running the inner loop with `ok1 = false` terminates immediately with `ok false`. -/
  theorem loop_false (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Std.Usize)
      (i : Std.Usize) (j : Std.Usize) :
      satisfies_conditions_loop0_loop0 grid m n false i j = ok false := by
    rw [satisfies_conditions_loop0_loop0.eq_def]
    unfold Aeneas.Std.loop satisfies_conditions_loop0_loop0.body
    simp only [Bool.false_eq_true, if_false, ite_self, Std.pure_bind]

  /-- The inner (column) loop returns `ok false` as soon as it meets a bad column. -/
  theorem inner_char (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Std.Usize)
      (i : Std.Usize) (hi : (i : Nat) < grid.val.length)
      (hmlen : (m : Nat) = grid.val.length)
      (hrow : ((grid.val[(i : Nat)]).val).length = (n : Nat))
      (hrowlen : ∀ (k : Nat) (h : k < grid.val.length),
        ((grid.val[k]'h).val).length = (n : Nat))
      (hn : (n : Nat) ≤ 10)
      (hmle : (m : Nat) ≤ UScalar.cMax UScalarTy.Usize) :
      ∀ (d : Nat) (ok1 : Bool) (j : Std.Usize),
        (n : Nat) - (j : Nat) ≤ d → ok1 = true →
        (∃ k, (j : Nat) ≤ k ∧ k < (n : Nat) ∧ BadCol grid m n i k) →
        satisfies_conditions_loop0_loop0 grid m n ok1 i j = ok false := by
    intro d
    induction d with
    | zero =>
      intro ok1 j hmeas hok1 hbad
      exfalso
      obtain ⟨k, hkj, hkn, _⟩ := hbad
      omega
    | succ d ih =>
      intro ok1 j hmeas hok1 hbad
      subst hok1
      rw [satisfies_conditions_loop0_loop0.eq_def]
      unfold Aeneas.Std.loop satisfies_conditions_loop0_loop0.body
      by_cases hjn : (j : Std.Usize) < n
      · dsimp only
        rw [if_pos hjn, if_pos rfl]
        have hjb : (j : Nat) + 1 ≤ UScalar.cMax UScalarTy.Usize := by
          have hjn' : (j : Nat) < (n : Nat) := (UScalar.lt_equiv j n).mp hjn
          rw [show UScalar.cMax UScalarTy.Usize = 4294967295 from by
            simp only [UScalar.cMax, UScalar.rMax]; rfl]
          omega
        obtain ⟨i1, hi1eq, hi1val⟩ := add_one_eq j hjb
        rw [hi1eq]
        simp only [Std.pure_bind]
        have hjn' : (j : Nat) < (n : Nat) := (UScalar.lt_equiv j n).mp hjn
        have hi1lt : (i1 : Nat) = (j : Nat) + 1 := hi1val
        have hjnrow : (j : Nat) < ((grid.val[(i : Nat)]).val).length := by
          rw [hrow]; exact hjn'
        have hstep_h : (if (i1 : Std.Usize) < n then
              (do let v ← grid.index_usize i
                  let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v j
                  let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i1
                  if i2 = i3 then ok false else ok true)
            else ok true)
            = (if (i1 : Std.Usize) < n then
                (if cellAt grid (i : Nat) (j : Nat) = cellAt grid (i : Nat) (i1 : Nat)
                    then ok false else ok true)
              else ok true) := by
          by_cases hi1n : (i1 : Std.Usize) < n
          · have hi1n' : (i1 : Nat) < ((grid.val[(i : Nat)]).val).length := by
              rw [hrow]; have : (i1 : Nat) < (n : Nat) := (UScalar.lt_equiv i1 n).mp hi1n
              omega
            rw [if_pos hi1n, if_pos hi1n]
            exact horiz_step grid m n i hi j i1 hjnrow hi1n' true
          · rw [if_neg hi1n, if_neg hi1n]
        by_cases hjbad : BadCol grid m n i (j : Nat)
        · rw [hstep_h]
          rcases hjbad with ⟨hkn, hceq⟩ | ⟨him, hcne⟩
          · have hi1n : (i1 : Std.Usize) < n := by
              rw [UScalar.lt_equiv, hi1lt]; omega
            have hcell : cellAt grid (i : Nat) (j : Nat) = cellAt grid (i : Nat) (i1 : Nat) := by
              rw [hi1lt]; exact hceq
            have hhor : (if (i1 : Std.Usize) < n then
                  (if cellAt grid (i : Nat) (j : Nat) = cellAt grid (i : Nat) (i1 : Nat)
                      then ok false else ok true)
                else ok true) = (ok false : Aeneas.Std.Result Bool) := by
              rw [if_pos hi1n, if_pos hcell]
            simp only [hhor, Std.pure_bind, Bool.false_eq_true, if_false]
            exact loop_false grid m n i i1
          · have hiub : (i : Nat) + 1 ≤ UScalar.cMax UScalarTy.Usize := by
              omega
            have himlen : (i : Nat) + 1 < grid.val.length := by
              rw [← hmlen]; exact him
            have hjnrow : (j : Nat) < ((grid.val[(i : Nat)]).val).length := by
              rw [hrow]; exact hjn'
            have hjnrow1 : (j : Nat) < ((grid.val[(i : Nat) + 1]).val).length := by
              rw [hrowlen ((i : Nat) + 1) himlen]; exact hjn'
            by_cases hi1n : (i1 : Std.Usize) < n
            · rw [if_pos hi1n]
              by_cases hhor : cellAt grid (i : Nat) (j : Nat)
                  = cellAt grid (i : Nat) (i1 : Nat)
              · have hres : (if cellAt grid (i : Nat) (j : Nat) = cellAt grid (i : Nat) (i1 : Nat)
                      then ok false else ok true) = (ok false : Aeneas.Std.Result Bool) := by
                  rw [if_pos hhor]
                simp only [hres, Std.pure_bind, Bool.false_eq_true, if_false]
                exact loop_false grid m n i i1
              · have hres : (if cellAt grid (i : Nat) (j : Nat) = cellAt grid (i : Nat) (i1 : Nat)
                      then ok false else ok true) = (ok true : Aeneas.Std.Result Bool) := by
                  rw [if_neg hhor]
                have hvert := vert_step_pos grid m n i hi hiub him himlen j hjnrow hjnrow1 true
                rw [if_pos hcne] at hvert
                simp only [hres, Std.pure_bind, if_true]
                rw [hvert]
                simp only [Std.pure_bind, Bool.false_eq_true, if_false]
                exact loop_false grid m n i i1
            · rw [if_neg hi1n]
              have hvert := vert_step_pos grid m n i hi hiub him himlen j hjnrow hjnrow1 true
              rw [if_pos hcne] at hvert
              simp only [Std.pure_bind, if_true]
              rw [hvert]
              simp only [Std.pure_bind, Bool.false_eq_true, if_false]
              exact loop_false grid m n i i1
        · have hiub : (i : Nat) + 1 ≤ UScalar.cMax UScalarTy.Usize := by
            omega
          obtain ⟨k, hkj, hkn, hkbad⟩ := hbad
          have hkne : k ≠ (j : Nat) := by rintro rfl; exact hjbad hkbad
          have hkgt : (j : Nat) + 1 ≤ k := by omega
          have hi1n : (i1 : Std.Usize) < n := by
            rw [UScalar.lt_equiv, hi1lt]; omega
          have hi1nn : (i1 : Nat) < n := by
            omega
          have hi1n' : (i1 : Nat) < ((grid.val[(i : Nat)]).val).length := by
            rw [hrow]; omega
          have hhorne : cellAt grid (i : Nat) (j : Nat) ≠ cellAt grid (i : Nat) (i1 : Nat) := by
            intro heq
            apply hjbad
            refine Or.inl ⟨?_, ?_⟩
            · omega
            · rw [← hi1lt]; exact heq
          rw [hstep_h, if_pos hi1n, if_neg hhorne]
          simp only [Std.pure_bind]
          by_cases him : (i : Nat) + 1 < (m : Nat)
          · have himlen : (i : Nat) + 1 < grid.val.length := by rw [← hmlen]; exact him
            have hjnrow1 : (j : Nat) < ((grid.val[(i : Nat) + 1]).val).length := by
              rw [hrowlen ((i : Nat) + 1) himlen]; exact hjn'
            have hverteq : cellAt grid (i : Nat) (j : Nat)
                = cellAt grid ((i : Nat) + 1) (j : Nat) := by
              by_contra hcne
              exact hjbad (Or.inr ⟨him, hcne⟩)
            have hvert := vert_step_pos grid m n i hi hiub him himlen j hjnrow hjnrow1 true
            rw [if_neg (by simp [hverteq])] at hvert
            simp only [Std.pure_bind, if_true]
            rw [hvert]
            simp only [Std.pure_bind]
            exact ih true i1 (by omega) rfl ⟨k, by omega, hkn, hkbad⟩
          · have hig : ¬ ((i : Nat) + 1 < (m : Nat)) := him
            have hvert := vert_step_neg grid m n i hi hiub hig j true
            simp only [Std.pure_bind, if_true]
            rw [hvert]
            simp only [Std.pure_bind]
            exact ih true i1 (by omega) rfl ⟨k, by omega, hkn, hkbad⟩
      · exfalso
        obtain ⟨k, hkj, hkn, _⟩ := hbad
        have hnle : (n : Nat) ≤ (j : Nat) := by
          by_contra hlt
          push_neg at hlt
          exact hjn ((UScalar.lt_equiv j n).mpr hlt)
        omega

  /-- If every column of row `i` in range `[j, n)` is clean, the inner loop
      starting at column `j` returns `ok true`. -/
  theorem inner_clean (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Std.Usize)
      (i : Std.Usize) (hi : (i : Nat) < grid.val.length)
      (hmlen : (m : Nat) = grid.val.length)
      (hrow : ((grid.val[(i : Nat)]).val).length = (n : Nat))
      (hrowlen : ∀ (k : Nat) (h : k < grid.val.length),
        ((grid.val[k]'h).val).length = (n : Nat))
      (hn : (n : Nat) ≤ 10)
      (hmle : (m : Nat) ≤ UScalar.cMax UScalarTy.Usize) :
      ∀ (d : Nat) (ok1 : Bool) (j : Std.Usize),
        (n : Nat) - (j : Nat) ≤ d → ok1 = true →
        (∀ k, (j : Nat) ≤ k → k < (n : Nat) → ¬ BadCol grid m n i k) →
        satisfies_conditions_loop0_loop0 grid m n ok1 i j = ok true := by
    intro d
    induction d with
    | zero =>
      intro ok1 j hmeas hok1 hclean
      subst hok1
      rw [satisfies_conditions_loop0_loop0.eq_def]
      unfold Aeneas.Std.loop satisfies_conditions_loop0_loop0.body
      by_cases hjn : (j : Std.Usize) < n
      · exfalso
        have hjn' : (j : Nat) < (n : Nat) := (UScalar.lt_equiv j n).mp hjn
        omega
      · dsimp only
        rw [if_neg hjn]
        simp only [Std.pure_bind, ite_self]
    | succ d ih =>
      intro ok1 j hmeas hok1 hclean
      subst hok1
      rw [satisfies_conditions_loop0_loop0.eq_def]
      unfold Aeneas.Std.loop satisfies_conditions_loop0_loop0.body
      by_cases hjn : (j : Std.Usize) < n
      · dsimp only
        rw [if_pos hjn, if_pos rfl]
        have hjb : (j : Nat) + 1 ≤ UScalar.cMax UScalarTy.Usize := by
          have hjn' : (j : Nat) < (n : Nat) := (UScalar.lt_equiv j n).mp hjn
          rw [show UScalar.cMax UScalarTy.Usize = 4294967295 from by
            simp only [UScalar.cMax, UScalar.rMax]; rfl]
          omega
        obtain ⟨i1, hi1eq, hi1val⟩ := add_one_eq j hjb
        rw [hi1eq]
        simp only [Std.pure_bind]
        have hjn' : (j : Nat) < (n : Nat) := (UScalar.lt_equiv j n).mp hjn
        have hi1lt : (i1 : Nat) = (j : Nat) + 1 := hi1val
        have hjnrow : (j : Nat) < ((grid.val[(i : Nat)]).val).length := by
          rw [hrow]; exact hjn'
        have hstep_h : (if (i1 : Std.Usize) < n then
              (do let v ← grid.index_usize i
                  let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v j
                  let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i1
                  if i2 = i3 then ok false else ok true)
            else ok true)
            = (if (i1 : Std.Usize) < n then
                (if cellAt grid (i : Nat) (j : Nat) = cellAt grid (i : Nat) (i1 : Nat)
                    then ok false else ok true)
              else ok true) := by
          by_cases hi1n : (i1 : Std.Usize) < n
          · have hi1n' : (i1 : Nat) < ((grid.val[(i : Nat)]).val).length := by
              rw [hrow]; have : (i1 : Nat) < (n : Nat) := (UScalar.lt_equiv i1 n).mp hi1n
              omega
            rw [if_pos hi1n, if_pos hi1n]
            exact horiz_step grid m n i hi j i1 hjnrow hi1n' true
          · rw [if_neg hi1n, if_neg hi1n]
        have hjclean : ¬ BadCol grid m n i (j : Nat) :=
          hclean (j : Nat) (le_refl _) (by omega)
        rw [hstep_h]
        by_cases hi1n : (i1 : Std.Usize) < n
        · rw [if_pos hi1n]
          have hi1nn : (i1 : Nat) < n := by
            rw [UScalar.lt_equiv] at hi1n; exact hi1n
          have hhorne : cellAt grid (i : Nat) (j : Nat) ≠ cellAt grid (i : Nat) (i1 : Nat) := by
            intro heq
            apply hjclean
            refine Or.inl ⟨?_, ?_⟩
            · omega
            · rw [← hi1lt]; exact heq
          rw [if_neg hhorne]
          simp only [Std.pure_bind]
          by_cases him : (i : Nat) + 1 < (m : Nat)
          · have hiub : (i : Nat) + 1 ≤ UScalar.cMax UScalarTy.Usize := by omega
            have himlen : (i : Nat) + 1 < grid.val.length := by rw [← hmlen]; exact him
            have hjnrow1 : (j : Nat) < ((grid.val[(i : Nat) + 1]).val).length := by
              rw [hrowlen ((i : Nat) + 1) himlen]; exact hjn'
            have hverteq : cellAt grid (i : Nat) (j : Nat)
                = cellAt grid ((i : Nat) + 1) (j : Nat) := by
              by_contra hcne
              apply hjclean
              exact Or.inr ⟨him, hcne⟩
            have hvert := vert_step_pos grid m n i hi hiub him himlen j hjnrow hjnrow1 true
            rw [if_neg (by simp [hverteq])] at hvert
            simp only [Std.pure_bind, if_true]
            rw [hvert]
            simp only [Std.pure_bind]
            exact ih true i1 (by omega) rfl (fun k hkj hkn => hclean k (by omega) hkn)
          · have hiub : (i : Nat) + 1 ≤ UScalar.cMax UScalarTy.Usize := by omega
            have hig : ¬ ((i : Nat) + 1 < (m : Nat)) := him
            have hvert := vert_step_neg grid m n i hi hiub hig j true
            simp only [Std.pure_bind, if_true]
            rw [hvert]
            simp only [Std.pure_bind]
            exact ih true i1 (by omega) rfl (fun k hkj hkn => hclean k (by omega) hkn)
        · rw [if_neg hi1n]
          simp only [Std.pure_bind]
          by_cases him : (i : Nat) + 1 < (m : Nat)
          · have hiub : (i : Nat) + 1 ≤ UScalar.cMax UScalarTy.Usize := by omega
            have himlen : (i : Nat) + 1 < grid.val.length := by rw [← hmlen]; exact him
            have hjnrow1 : (j : Nat) < ((grid.val[(i : Nat) + 1]).val).length := by
              rw [hrowlen ((i : Nat) + 1) himlen]; exact hjn'
            have hverteq : cellAt grid (i : Nat) (j : Nat)
                = cellAt grid ((i : Nat) + 1) (j : Nat) := by
              by_contra hcne
              apply hjclean
              exact Or.inr ⟨him, hcne⟩
            have hvert := vert_step_pos grid m n i hi hiub him himlen j hjnrow hjnrow1 true
            rw [if_neg (by simp [hverteq])] at hvert
            simp only [Std.pure_bind, if_true]
            rw [hvert]
            simp only [Std.pure_bind]
            exact ih true i1 (by omega) rfl (fun k hkj hkn => hclean k (by omega) hkn)
          · have hiub : (i : Nat) + 1 ≤ UScalar.cMax UScalarTy.Usize := by omega
            have hig : ¬ ((i : Nat) + 1 < (m : Nat)) := him
            have hvert := vert_step_neg grid m n i hi hiub hig j true
            simp only [Std.pure_bind, if_true]
            rw [hvert]
            simp only [Std.pure_bind]
            exact ih true i1 (by omega) rfl (fun k hkj hkn => hclean k (by omega) hkn)
      · dsimp only
        rw [if_neg hjn]
        simp only [Std.pure_bind, ite_self]

  /-- Running the outer loop with `ok1 = false` terminates immediately at the next
      row with `ok false`. -/
  theorem loop0_false (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Std.Usize)
      (i : Std.Usize) :
      satisfies_conditions_loop0 grid m n false i = ok false := by
    rw [satisfies_conditions_loop0.eq_def]
    unfold Aeneas.Std.loop satisfies_conditions_loop0.body
    dsimp only
    by_cases him : (i : Std.Usize) < m
    · rw [if_pos him]
      simp only [Bool.false_eq_true, if_false, Std.pure_bind]
    · rw [if_neg him]
      simp only [Std.pure_bind]

  /-- If some row `i0 ≥ i` (with `i0 < m`) has a bad column, the outer loop started
      at row `i` with `ok1 = true` returns `ok false`. -/
  theorem loop0_finds_bad (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Std.Usize)
      (hn : (n : Nat) ≤ 10)
      (hmle : (m : Nat) ≤ UScalar.cMax UScalarTy.Usize) :
      ∀ (t : Nat),
        ∀ (i : Std.Usize) (hi : (i : Nat) < grid.val.length)
          (hmlen : (m : Nat) = grid.val.length),
        ((grid.val[i]'hi).val).length = (n : Nat) →
        (∀ (k : Nat) (h : k < grid.val.length),
          ((grid.val[k]'h).val).length = (n : Nat)) →
        (m : Nat) - (i : Nat) ≤ t →
        (∃ r : Std.Usize, (i : Nat) ≤ (r : Nat) ∧ (r : Nat) < m ∧
          ∃ k, k < (n : Nat) ∧ BadCol grid m n r k) →
        satisfies_conditions_loop0 grid m n true i = ok false := by
    intro t
    induction t with
    | zero =>
      intro i hi hmlen hrow hrowlen hmt hbad
      obtain ⟨r, hir, hrm, _⟩ := hbad
      omega
    | succ t ih =>
      intro i hi hmlen hrow hrowlen hmt hbad
      by_cases hrowbad : ∃ k, k < (n : Nat) ∧ BadCol grid m n i k
      · obtain ⟨k, hkn, hkbad⟩ := hrowbad
        have him : (i : Std.Usize) < m := by
          rw [UScalar.lt_equiv]; omega
        rw [satisfies_conditions_loop0.eq_def]
        unfold Aeneas.Std.loop satisfies_conditions_loop0.body
        dsimp only
        rw [if_pos him, if_pos rfl]
        have hinner : satisfies_conditions_loop0_loop0 grid m n true i 0#usize = ok false := by
          apply inner_char grid m n i hi hmlen hrow hrowlen hn hmle (n : Nat) true 0#usize
          · show (n : Nat) - ((0#usize : Std.Usize) : Nat) ≤ (n : Nat)
            simp
          · rfl
          · exact ⟨k, Nat.zero_le k, hkn, hkbad⟩
        rw [hinner]
        simp only [Std.pure_bind]
        have hiub : (i : Nat) + 1 ≤ UScalar.cMax UScalarTy.Usize := by omega
        obtain ⟨i1, hi1eq, hi1val⟩ := add_one_eq i hiub
        rw [hi1eq]
        simp only [Std.pure_bind]
        unfold Aeneas.Std.loop
        dsimp only
        by_cases hi1m : (i1 : Std.Usize) < m
        · rw [if_pos hi1m]
          simp only [Bool.false_eq_true, if_false, Std.pure_bind]
        · rw [if_neg hi1m]
          simp only [Std.pure_bind]
      · push_neg at hrowbad
        have him : (i : Std.Usize) < m := by
          rw [UScalar.lt_equiv]; omega
        obtain ⟨r, hir, hrm, k, hkn, hkbad⟩ := hbad
        have hi0ne : (r : Nat) ≠ (i : Nat) := by
          intro heq
          apply hrowbad k hkn
          simp only [BadCol] at hkbad
          rw [heq] at hkbad
          exact hkbad
        have hi1le : (i : Nat) + 1 ≤ (r : Nat) := by omega
        rw [satisfies_conditions_loop0.eq_def]
        unfold Aeneas.Std.loop satisfies_conditions_loop0.body
        dsimp only
        rw [if_pos him, if_pos rfl]
        have hinner : satisfies_conditions_loop0_loop0 grid m n true i 0#usize = ok true := by
          apply inner_clean grid m n i hi hmlen hrow hrowlen hn hmle (n : Nat) true 0#usize
          · simp
          · rfl
          · intro k hkj hkn hbc
            exact hrowbad k hkn hbc
        rw [hinner]
        simp only [Std.pure_bind]
        have hiub : (i : Nat) + 1 ≤ UScalar.cMax UScalarTy.Usize := by omega
        obtain ⟨i1, hi1eq, hi1val⟩ := add_one_eq i hiub
        have hrec : ∃ s : Std.Usize, (i1 : Nat) ≤ (s : Nat) ∧ (s : Nat) < m ∧
            ∃ kk, kk < (n : Nat) ∧ BadCol grid m n s kk :=
          ⟨r, by omega, hrm, k, hkn, hkbad⟩
        have hi1lt : (i1 : Nat) < grid.val.length := by
          rw [hi1val]; omega
        have hi1len : ∀ (kk : Nat) (h : kk < grid.val.length),
            ((grid.val[kk]'h).val).length = (n : Nat) := hrowlen
        have hrow1 : ((grid.val[(i1 : Nat)]'hi1lt).val).length = (n : Nat) :=
          hrowlen (i1 : Nat) hi1lt
        rw [hi1eq]
        simp only [Std.pure_bind]
        exact ih i1 hi1lt hmlen hrow1 hi1len (by omega) hrec

  /-- Bridge: `satisfies_conditions` reduces to the outer loop at row `0`, when the
      grid is nonempty. -/
  theorem satisfies_conditions_eq_loop0 (grid : Slice (alloc.vec.Vec Std.I64))
      (v : alloc.vec.Vec Std.I64) (hv : Slice.index_usize grid 0#usize = ok v)
      (N : Std.Usize) (hN : N = alloc.vec.Vec.len v)
      (hM0 : (Slice.len grid : Nat) ≠ 0) :
      satisfies_conditions grid =
        satisfies_conditions_loop0 grid (Slice.len grid) N true 0#usize := by
    unfold satisfies_conditions
    dsimp only
    rw [if_neg (by
      intro h
      apply hM0
      rw [h]; rfl)]
    rw [hv]
    simp only [Std.pure_bind]
    rw [← hN]

  /-- The function returns a result r and r = true if and only if both (V) and (H) hold, where (V) says: for every i,j with 0 <= i < m-1 and 0 <= j < n, grid[i][j] = grid[i+1][j]; and (H) says: for every i,j with 0 <= i < m and 0 <= j < n-1, grid[i][j] != grid[i][j+1].
    Preconditions: Let m = len(grid) and n = len(grid[0]). The input satisfies 1 <= m <= 10, 1 <= n <= 10, len(grid[i]) = n for every i with 0 <= i < m, and 0 <= grid[i][j] <= 9 for every i with 0 <= i < m and j with 0 <= j < n. -/
  theorem spec_1 (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n) :
      ∃ r, satisfies_conditions grid = ok r ∧
        (r = true ↔ (VerticallyConstant grid m n ∧ HorizontallyDistinct grid m n)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n), ∃ r, satisfies_conditions grid = ok r ∧
          (r = true ↔ (VerticallyConstant grid m n ∧ HorizontallyDistinct grid m n))) := by
    sorry

  /-- The function returns a result r; it does not fail (no panic, out-of-bounds access, or arithmetic overflow).
    Preconditions: Let m = len(grid) and n = len(grid[0]). The input satisfies 1 <= m <= 10, 1 <= n <= 10, len(grid[i]) = n for every i with 0 <= i < m, and 0 <= grid[i][j] <= 9 for every i with 0 <= i < m and j with 0 <= j < n. -/
  theorem spec_2 (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n) :
      ∃ r, satisfies_conditions grid = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n), ∃ r, satisfies_conditions grid = ok r) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then for every i,j with 0 <= i < m-1 and 0 <= j < n, grid[i][j] = grid[i+1][j].
    Preconditions: Let m = len(grid) and n = len(grid[0]). The input satisfies 1 <= m <= 10, 1 <= n <= 10, len(grid[i]) = n for every i with 0 <= i < m, and 0 <= grid[i][j] <= 9 for every i with 0 <= i < m and j with 0 <= j < n. -/
  theorem spec_3 (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n) :
      ∀ r, satisfies_conditions grid = ok r → r = true → VerticallyConstant grid m n := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n), ∀ r, satisfies_conditions grid = ok r → r = true → VerticallyConstant grid m n) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then for every i,j with 0 <= i < m and 0 <= j < n-1, grid[i][j] != grid[i][j+1].
    Preconditions: Let m = len(grid) and n = len(grid[0]). The input satisfies 1 <= m <= 10, 1 <= n <= 10, len(grid[i]) = n for every i with 0 <= i < m, and 0 <= grid[i][j] <= 9 for every i with 0 <= i < m and j with 0 <= j < n. -/
  theorem spec_4 (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n) :
      ∀ r, satisfies_conditions grid = ok r → r = true → HorizontallyDistinct grid m n := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n), ∀ r, satisfies_conditions grid = ok r → r = true → HorizontallyDistinct grid m n) := by
    sorry

  /-- Whenever the function returns a result r, if r = false then either there exist i,j with 0 <= i < m-1 and 0 <= j < n such that grid[i][j] != grid[i+1][j], or there exist i,j with 0 <= i < m and 0 <= j < n-1 such that grid[i][j] = grid[i][j+1].
    Preconditions: Let m = len(grid) and n = len(grid[0]). The input satisfies 1 <= m <= 10, 1 <= n <= 10, len(grid[i]) = n for every i with 0 <= i < m, and 0 <= grid[i][j] <= 9 for every i with 0 <= i < m and j with 0 <= j < n. -/
  theorem spec_5 (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n) :
      ∀ r, satisfies_conditions grid = ok r → r = false →
        (∃ i j, i < m - 1 ∧ j < n ∧ cellAt grid i j ≠ cellAt grid (i + 1) j) ∨
        (∃ i j, i < m ∧ j < n - 1 ∧ cellAt grid i j = cellAt grid i (j + 1)) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n), ∀ r, satisfies_conditions grid = ok r → r = false →
          (∃ i j, i < m - 1 ∧ j < n ∧ cellAt grid i j ≠ cellAt grid (i + 1) j) ∨
          (∃ i j, i < m ∧ j < n - 1 ∧ cellAt grid i j = cellAt grid i (j + 1))) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then for every i,j with 0 <= i < m and 0 <= j < n, grid[i][j] = grid[0][j].
    Preconditions: Let m = len(grid) and n = len(grid[0]). The input satisfies 1 <= m <= 10, 1 <= n <= 10, len(grid[i]) = n for every i with 0 <= i < m, and 0 <= grid[i][j] <= 9 for every i with 0 <= i < m and j with 0 <= j < n. -/
  theorem spec_6 (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n) :
      ∀ r, satisfies_conditions grid = ok r → r = true →
        ∀ i j, i < m → j < n → cellAt grid i j = cellAt grid 0 j := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n), ∀ r, satisfies_conditions grid = ok r → r = true →
          ∀ i j, i < m → j < n → cellAt grid i j = cellAt grid 0 j) := by
    sorry

  /-- Whenever the function returns a result r, if there exist i,j with 0 <= i < m and 0 <= j < n-1 such that grid[i][j] = grid[i][j+1], then r = false.
    Preconditions: Let m = len(grid) and n = len(grid[0]). The input satisfies 1 <= m <= 10, 1 <= n <= 10, len(grid[i]) = n for every i with 0 <= i < m, and 0 <= grid[i][j] <= 9 for every i with 0 <= i < m and j with 0 <= j < n. -/
  theorem spec_7 (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n) :
      ∀ r, satisfies_conditions grid = ok r →
        (∃ i j, i < m ∧ j < n - 1 ∧ cellAt grid i j = cellAt grid i (j + 1)) → r = false := by
    intro r hr ⟨i0, j0, hi0, hj0, hceq⟩
    obtain ⟨hlen, hm1, hm10, hn_eq, hn1, hn10, hrowlen, _hbounds⟩ := hin
    have hi16 : i0 < 16 := by omega
    have hi0bits : i0 < 2 ^ UScalarTy.Usize.numBits := by
      have h32 : (32 : ℕ) ≤ UScalarTy.Usize.numBits := by
        show (32 : ℕ) ≤ System.Platform.numBits
        exact System.Platform.le_numBits
      calc i0 < 16 := hi16
        _ ≤ 2 ^ 4 := by norm_num
        _ ≤ 2 ^ UScalarTy.Usize.numBits :=
            Nat.pow_le_pow_right (by norm_num) (Nat.le_trans (by norm_num) h32)
    set i0u : Std.Usize := ⟨i0, hi0bits⟩ with hi0udef
    have hi0uval : (i0u : Nat) = i0 := rfl
    -- grid.val.length = m
    have hlenval : grid.val.length = m := by rw [← hlen]; rfl
    -- grid is nonempty
    have hne : 0 < grid.val.length := by rw [hlenval]; exact hm1
    -- N = Vec.len (grid.val[0]); (N : Nat) = n
    set N : Std.Usize := alloc.vec.Vec.len (grid.val[0]) with hNdef
    have hNnat : (N : Nat) = n := by
      have h0 : grid.val[0]? = some (grid.val[0]) :=
        getElem?_pos (↑grid : List (alloc.vec.Vec Std.I64)) 0 hne
      have : rowWidth grid = (grid.val[0]).val.length := by
        unfold rowWidth
        rw [h0]
        simp
      have hNval : (N : Nat) = (grid.val[0]).val.length := rfl
      rw [hNval, ← this, ← hn_eq]
    -- bridge: satisfies_conditions reduces to loop0 at row 0
    have hM0 : (Slice.len grid : Nat) ≠ 0 := by rw [hlen]; omega
    have hv : Slice.index_usize grid 0#usize = ok (grid.val[0]) :=
      index_usize_eq grid (0#usize) (by simpa using hne)
    have hbridge := satisfies_conditions_eq_loop0 grid (grid.val[0]) hv N rfl hM0
    -- row lengths
    have hrowlen_all : ∀ (k : Nat) (h : k < grid.val.length),
        ((grid.val[k]'h).val).length = (n : Nat) := by
      intro k h
      have hk_mem : ((grid.val[k]'h).val.map (fun x => x.val)) ∈ gridInts grid := by
        apply List.mem_map_of_mem
        exact List.getElem_mem h
      have hlen := hrowlen _ hk_mem
      simpa [gridInts] using hlen
    have hrow0 : ((grid.val[((0#usize : Std.Usize) : Nat)]'hne).val).length = (N : Nat) := by
      show ((grid.val[(0 : Nat)]'hne).val).length = (N : Nat)
      rw [hNnat]; exact hrowlen_all 0 hne
    -- apply loop0_finds_bad starting at row 0
    have hbad : BadCol grid (Slice.len grid) N i0u j0 := by
      refine Or.inl ⟨?_, ?_⟩
      · show j0 + 1 < (N : Nat)
        rw [hNnat]; omega
      · show cellAt grid (i0u : Nat) j0 = cellAt grid (i0u : Nat) (j0 + 1)
        rw [hi0uval]; exact hceq
    have hexists : ∃ s : Std.Usize, ((0#usize : Std.Usize) : Nat) ≤ (s : Nat) ∧
        (s : Nat) < (Slice.len grid : Nat) ∧ ∃ k, k < (N : Nat) ∧
          BadCol grid (Slice.len grid) N s k := by
      refine ⟨i0u, ?_, ?_, j0, ?_, hbad⟩
      · exact Nat.zero_le _
      · show (i0u : Nat) < (Slice.len grid : Nat)
        rw [hlen, hi0uval]; exact hi0
      · show j0 < (N : Nat)
        rw [hNnat]; omega
    have hcmax : UScalar.cMax UScalarTy.Usize = 4294967295 := by
      simp only [UScalar.cMax, UScalar.rMax]
      rfl
    have hmle : ((Slice.len grid : Nat)) ≤ UScalar.cMax UScalarTy.Usize := by
      rw [hcmax, hlen]; omega
    have hnN : (N : Nat) ≤ 10 := by rw [hNnat]; exact hn10
    have hfinds := loop0_finds_bad grid (Slice.len grid) N hnN hmle
      m (0#usize) (by simpa using hne) (by rw [hlen]; exact hlenval.symm)
      hrow0 (fun k h => by rw [hrowlen_all k h, hNnat]) (le_of_eq hlenval) hexists
    -- combine
    have hloop : satisfies_conditions_loop0 grid (Slice.len grid) N true 0#usize = ok false :=
      hfinds
    rw [hbridge] at hr
    rw [hloop] at hr
    exact (Result.ok_injective hr).symm

  theorem spec_7_neg :
      ¬ (∀ (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n), ∀ r, satisfies_conditions grid = ok r →
          (∃ i j, i < m ∧ j < n - 1 ∧ cellAt grid i j = cellAt grid i (j + 1)) → r = false) := by
    sorry

  /-- Whenever the function returns a result r, if there exist i,j with 0 <= i < m-1 and 0 <= j < n such that grid[i][j] != grid[i+1][j], then r = false.
    Preconditions: Let m = len(grid) and n = len(grid[0]). The input satisfies 1 <= m <= 10, 1 <= n <= 10, len(grid[i]) = n for every i with 0 <= i < m, and 0 <= grid[i][j] <= 9 for every i with 0 <= i < m and j with 0 <= j < n. -/
  theorem spec_8 (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n) :
      ∀ r, satisfies_conditions grid = ok r →
        (∃ i j, i < m - 1 ∧ j < n ∧ cellAt grid i j ≠ cellAt grid (i + 1) j) → r = false := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n), ∀ r, satisfies_conditions grid = ok r →
          (∃ i j, i < m - 1 ∧ j < n ∧ cellAt grid i j ≠ cellAt grid (i + 1) j) → r = false) := by
    sorry

  /-- For every integer k and every grid H satisfying the same preconditions with the same m and n, if H[i][j] = grid[i][j] + k (as integers) for every i,j with 0 <= i < m and 0 <= j < n, then whenever the function returns r on grid and r' on H, r = r'.
    Preconditions: Let m = len(grid) and n = len(grid[0]). The input satisfies 1 <= m <= 10, 1 <= n <= 10, len(grid[i]) = n for every i with 0 <= i < m, and 0 <= grid[i][j] <= 9 for every i with 0 <= i < m and j with 0 <= j < n. -/
  theorem spec_9 (grid H : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (k : Int)
      (hin : SatInput grid m n) (hinH : SatInput H m n)
      (hshift : ∀ i j, i < m → j < n → cellAt H i j = cellAt grid i j + k) :
      ∀ r r', satisfies_conditions grid = ok r → satisfies_conditions H = ok r' → r = r' := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (grid H : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (k : Int)
        (hin : SatInput grid m n) (hinH : SatInput H m n)
        (hshift : ∀ i j, i < m → j < n → cellAt H i j = cellAt grid i j + k), ∀ r r', satisfies_conditions grid = ok r → satisfies_conditions H = ok r' → r = r') := by
    sorry

  /-- For every grid H satisfying the same preconditions with the same m and n, and every function f from integers to integers that is injective on the set of values appearing in grid, if H[i][j] = f(grid[i][j]) for every i,j with 0 <= i < m and 0 <= j < n, then whenever the function returns r on grid and r' on H, r = r'.
    Preconditions: Let m = len(grid) and n = len(grid[0]). The input satisfies 1 <= m <= 10, 1 <= n <= 10, len(grid[i]) = n for every i with 0 <= i < m, and 0 <= grid[i][j] <= 9 for every i with 0 <= i < m and j with 0 <= j < n. -/
  theorem spec_10 (grid H : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (f : Int → Int)
      (hin : SatInput grid m n) (hinH : SatInput H m n)
      (hinj : InjectiveOnGridValues grid f)
      (hmap : ∀ i j, i < m → j < n → cellAt H i j = f (cellAt grid i j)) :
      ∀ r r', satisfies_conditions grid = ok r → satisfies_conditions H = ok r' → r = r' := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (grid H : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (f : Int → Int)
        (hin : SatInput grid m n) (hinH : SatInput H m n)
        (hinj : InjectiveOnGridValues grid f)
        (hmap : ∀ i j, i < m → j < n → cellAt H i j = f (cellAt grid i j)), ∀ r r', satisfies_conditions grid = ok r → satisfies_conditions H = ok r' → r = r') := by
    sorry

  end AegisSpec.SatisfiesConditions
