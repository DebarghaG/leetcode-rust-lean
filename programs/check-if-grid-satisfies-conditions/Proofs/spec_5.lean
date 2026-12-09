import Aegis.SatisfiesConditions.Code.Funs

/-
Proof of `spec_5` (check-if-grid-satisfies-conditions).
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

  /-- `cellAt` equals the integer value of the grid entry, when indices are in bounds. -/
  theorem cellAt_eq_val (grid : Slice (alloc.vec.Vec Std.I64)) (i j : Nat)
      (hi : i < (grid.val : List _).length) :
      cellAt grid i j = ((grid.val[i]!.val[j]! : Std.I64).val : Int) := by
    unfold cellAt gridInts
    have key : ∀ {α : Type} (f : α → Int) (l : List α) (j : Nat) (h : j < l.length),
        (l.map f).getD j 0 = f (l[j]'h) := by
      intro α f l j h
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
      simp
    have key2 : ∀ {α : Type} (g : α → List Int) (L : List α) (i : Nat)
        (h : i < L.length),
        (L.map g).getD i ([] : List Int) = g (L[i]'h) := by
      intro α g L i h
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
      simp
    rw [key2 _ _ i hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some]
    rcases h : ((grid.val[i] : alloc.vec.Vec Std.I64).val : List _)[j]? with _ | a
    · rfl
    · simp [h]

  /-- `Slice.index_usize` on a scalar vector returns the element when the index is in bounds. -/
  theorem index_usize_eq_scalar {α : Type} [Inhabited α] (s : Slice α) (i : Std.Usize)
      (hi : i.val < Slice.len s) :
      Slice.index_usize s i = ok (s[i.val]!) := by
    unfold Slice.index_usize
    have hlen : (↑i : Nat) < (↑s : List α).length := hi
    have hget : s[i]? = some s[i.val]! := by
      simp [List.getElem?_eq_getElem hlen]
    rw [hget]

  section Helpers

    /-- The underlying index operation on a vector returns the element when in bounds. -/
    theorem vec_index_eq (v : alloc.vec.Vec Std.I64) (j : Std.Usize)
        (hj : j.val < v.len) :
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v j
          = ok (v.val[j.val]!) := by
      unfold alloc.vec.Vec.index
      simp only [core.slice.index.Usize.index]
      have hlen : j.val < Slice.len v.slice :=
        (UScalar.lt_equiv j v.slice.len).mp hj
      rw [index_usize_eq_scalar v.slice j hlen]
      congr 1
      exact Slice.getElem!_Nat_eq v.slice j.val

    /-- Accessing a row slice of the grid by integer index returns that row vector. -/
    theorem grid_index_eq (grid : Slice (alloc.vec.Vec Std.I64)) (i : Std.Usize)
        (hi : i.val < Slice.len grid) :
        Slice.index_usize grid i = ok (grid.val[i.val]!) := by
      rw [index_usize_eq_scalar grid i hi]
      congr 1
      exact Slice.getElem!_Nat_eq grid i.val

  end Helpers

  section LoopCorrectness

    open Aegis.SatisfiesConditions

    theorem add_one_eq (j : Std.Usize)
        (h : (j.val + 1 : Nat) < 2 ^ UScalarTy.Usize.numBits) :
        (j + 1#usize : Result (Std.Usize)) = ok (⟨j.val + 1, h⟩ : Std.Usize) := by
      unfold instHAddUScalarResult
      norm_num
      simp only [UScalar.add, UScalar.tryMkOpt, UScalar.tryMk]
      have hb : UScalar.check_bounds UScalarTy.Usize (↑j + ↑(1#usize)) = true := by
        simp only [UScalar.check_bounds, UScalar.ofNatCore_val_eq, UScalarTy.Usize_numBits_eq,
          decide_eq_true_eq]
        exact h
      rw [dif_pos hb]
      congr 1

    /-- Inner-loop correctness: if from index `j1` onwards row `i` is violation-free
    (both horizontally and vertically), the inner loop returns `ok true`. -/
    theorem inner_correct (grid : Slice (alloc.vec.Vec Std.I64))
        (m n : Std.Usize) (i : Std.Usize) (him : i.val < Slice.len grid)
        (hm_len : m.val = Slice.len grid)
        (hm32 : m.val < 2 ^ 32) (hn32 : n.val < 2 ^ 32)
        (hrow : n.val ≤ (grid.val[i.val]!).len ∧
          (i.val + 1 < m.val → n.val ≤ (grid.val[(i.val)+1]!).len)) :
        ∀ (j : Std.Usize) (ok1 : Bool),
          (∀ k, j.val ≤ k → k < n.val →
            (k + 1 < n.val →
              ((grid.val[i.val]!.val[k]! : Std.I64) ≠
                (grid.val[i.val]!.val[k+1]! : Std.I64))) ∧
            (i.val + 1 < m.val →
              ((grid.val[i.val]!.val[k]! : Std.I64) =
                (grid.val[(i.val)+1]!.val[k]! : Std.I64)))) →
          ok1 = true →
          satisfies_conditions_loop0_loop0 grid m n ok1 i j = ok true := by
      -- strong induction on the number of remaining columns
      have key : ∀ (d : ℕ) (j : Std.Usize) (ok1 : Bool),
          n.val - j.val = d →
          (∀ k, j.val ≤ k → k < n.val →
            (k + 1 < n.val →
              ((grid.val[i.val]!.val[k]! : Std.I64) ≠
                (grid.val[i.val]!.val[k+1]! : Std.I64))) ∧
            (i.val + 1 < m.val →
              ((grid.val[i.val]!.val[k]! : Std.I64) =
                (grid.val[(i.val)+1]!.val[k]! : Std.I64)))) →
          ok1 = true →
          satisfies_conditions_loop0_loop0 grid m n ok1 i j = ok true := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ih =>
          intro j ok1 hdd hno hok1
          subst hok1
          rw [satisfies_conditions_loop0_loop0.eq_def]
          unfold Aeneas.Std.loop
          dsimp only
          rw [satisfies_conditions_loop0_loop0.body.eq_def]
          by_cases hjn : (j < n)
          · -- there is at least one more column to scan
            have hjval : j.val < n.val := (UScalar.lt_equiv j n).mp hjn
            -- bounds for the `j + 1` index
            have hjb : (j.val + 1 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
              calc (j.val + 1 : Nat) ≤ n.val := by omega
                _ < 2 ^ 32 := hn32
                _ ≤ 2 ^ UScalarTy.Usize.numBits := by
                    apply Nat.pow_le_pow_right (by norm_num)
                    exact System.Platform.le_numBits
            -- value of the successor index
            set i1 : Std.Usize := ⟨j.val + 1, hjb⟩ with hi1def
            have hi1eq : (j + 1#usize : Result (Std.Usize)) = ok i1 :=
              add_one_eq j hjb
            rw [if_pos hjn]
            simp only [if_true]
            rw [hi1eq]
            simp only [bind_ok]
            have hi1val : i1.val = j.val + 1 := rfl
            by_cases hi1n : (i1 < n)
            · -- horizontal check: grid[i][j] ≠ grid[i][j+1]
              have hi1nval : i1.val < n.val := (UScalar.lt_equiv i1 n).mp hi1n
              have hj1n : j.val + 1 < n.val := by rw [← hi1val]; exact hi1nval
              have hne : ((grid.val[i.val]!.val[j.val]! : Std.I64) ≠
                  (grid.val[i.val]!.val[i1.val]! : Std.I64)) := by
                have := ((hno j.val (le_refl _) hjval).1 hj1n)
                simpa [hi1val] using this
              rw [if_pos hi1n]
              -- reduce the horizontal do-block to `ok true`
              have hhoriz :
                  (do
                    let v ← grid.index_usize i
                    let i2 ← alloc.vec.Vec.index
                      (core.slice.index.SliceIndexUsizeSlice Std.I64) v j
                    let i3 ← alloc.vec.Vec.index
                      (core.slice.index.SliceIndexUsizeSlice Std.I64) v i1
                    if i2 = i3 then ok false else ok true) = ok true := by
                rw [grid_index_eq grid i him]
                simp only [bind_ok]
                rw [vec_index_eq _ j (by omega),
                    vec_index_eq _ i1 (by omega)]
                simp only [bind_ok]
                rw [if_neg (by simpa using hne)]
              rw [hhoriz]
              simp only [bind_ok, if_true]
              -- the vertical block always yields `ok true`
              have hivltm : i.val < m.val := by rw [hm_len]; exact him
              have hib : (i.val + 1 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
                calc (i.val + 1 : Nat) ≤ m.val := by omega
                  _ < 2 ^ 32 := hm32
                  _ ≤ 2 ^ UScalarTy.Usize.numBits := by
                      apply Nat.pow_le_pow_right (by norm_num)
                      exact System.Platform.le_numBits
              set i2 : Std.Usize := ⟨i.val + 1, hib⟩ with hi2def
              have hi2eq : (i + 1#usize : Result (Std.Usize)) = ok i2 :=
                add_one_eq i hib
              have hi2val : i2.val = i.val + 1 := rfl
              have hvert :
                  (do
                    let i2 ← i + 1#usize
                    if i2 < m then do
                      let v ← grid.index_usize i
                      let i3 ← alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice Std.I64) v j
                      let v1 ← grid.index_usize i2
                      let i4 ← alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice Std.I64) v1 j
                      if (i3 != i4) = true then ok false else ok true
                    else ok true) = ok true := by
                rw [hi2eq]
                simp only [bind_ok]
                by_cases him1 : (i2 < m)
                · rw [if_pos him1]
                  have hi2lt : i2.val < Slice.len grid := by
                    rw [← hm_len]; exact (UScalar.lt_equiv i2 m).mp him1
                  rw [grid_index_eq grid i him, grid_index_eq grid i2 hi2lt]
                  simp only [bind_ok]
                  have hjlen : j.val < (grid.val[i.val]!).len := by omega
                  rw [vec_index_eq _ j hjlen]
                  have hjlen2 : j.val < (grid.val[i2.val]!).len := by
                    have him1m : i.val + 1 < m.val := by
                      have := (UScalar.lt_equiv i2 m).mp him1
                      omega
                    have hr := hrow.2 him1m
                    rw [hi2val]
                    omega
                  rw [vec_index_eq _ j hjlen2]
                  simp only [bind_ok]
                  -- i3 = grid[i][j], i4 = grid[i+1][j], equal by vertical hyp
                  have heq : ((grid.val[i.val]!.val[j.val]! : Std.I64) =
                      (grid.val[i.val + 1]!.val[j.val]! : Std.I64)) := by
                    have hv := ((hno j.val (le_refl _) hjval).2)
                    have him1m : i.val + 1 < m.val := by
                      have := (UScalar.lt_equiv i2 m).mp him1
                      omega
                    exact hv him1m
                  have hi4 : (grid.val[i2.val]!.val[j.val]! : Std.I64) =
                      (grid.val[i.val + 1]!.val[j.val]! : Std.I64) := by
                    rw [hi2val]
                  have hcond : ¬ ((grid.val[i.val]!.val[j.val]! : Std.I64) ≠
                      (grid.val[i2.val]!.val[j.val]! : Std.I64)) := by
                    intro h
                    apply h
                    rw [hi4]
                    exact heq
                  rw [if_neg (by simpa using hcond)]
                · rw [if_neg him1]
              -- the inner body returns `cont (true, i1)`, so the loop recurses
              -- at column `i1` with `ok1 = true`.
              rw [hvert]
              simp only [bind_ok]
              have hdec : n.val - i1.val < d := by omega
              have hno' : ∀ k, i1.val ≤ k → k < n.val →
                  (k + 1 < n.val →
                    ((grid.val[i.val]!.val[k]! : Std.I64) ≠
                      (grid.val[i.val]!.val[k+1]! : Std.I64))) ∧
                  (i.val + 1 < m.val →
                    ((grid.val[i.val]!.val[k]! : Std.I64) =
                      (grid.val[(i.val)+1]!.val[k]! : Std.I64))) := by
                intro k hk1 hk2
                exact hno k (by omega) hk2
              exact ih (n.val - i1.val) hdec i1 true rfl hno' rfl
            · -- i1 ≥ n: the horizontal check is skipped (`ok2 = ok ok1 = ok true`),
              -- the vertical block runs and yields `ok true`, then recurses.
              have hIn : ¬ (i1 < n) := by
                intro hc
                exact hi1n ((UScalar.lt_equiv i1 n).mp hc)
              -- reduce the `if i1 < n` to the `else` branch: ok2 = ok ok1 = ok true
              rw [if_neg hIn]
              simp only [bind_ok, if_true]
              -- now ok2 = ok true; the vertical block follows
              have hivltm : i.val < m.val := by rw [hm_len]; exact him
              have hib : (i.val + 1 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
                calc (i.val + 1 : Nat) ≤ m.val := by omega
                  _ < 2 ^ 32 := hm32
                  _ ≤ 2 ^ UScalarTy.Usize.numBits := by
                      apply Nat.pow_le_pow_right (by norm_num)
                      exact System.Platform.le_numBits
              set i2 : Std.Usize := ⟨i.val + 1, hib⟩ with hi2def
              have hi2eq : (i + 1#usize : Result (Std.Usize)) = ok i2 :=
                add_one_eq i hib
              have hi2val : i2.val = i.val + 1 := rfl
              have hvert :
                  (do
                    let i2 ← i + 1#usize
                    if i2 < m then do
                      let v ← grid.index_usize i
                      let i3 ← alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice Std.I64) v j
                      let v1 ← grid.index_usize i2
                      let i4 ← alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice Std.I64) v1 j
                      if (i3 != i4) = true then ok false else ok true
                    else ok true) = ok true := by
                rw [hi2eq]
                simp only [bind_ok]
                by_cases him1 : (i2 < m)
                · rw [if_pos him1]
                  have hi2lt : i2.val < Slice.len grid := by
                    rw [← hm_len]; exact (UScalar.lt_equiv i2 m).mp him1
                  rw [grid_index_eq grid i him, grid_index_eq grid i2 hi2lt]
                  simp only [bind_ok]
                  have hjlen : j.val < (grid.val[i.val]!).len := by omega
                  rw [vec_index_eq _ j hjlen]
                  have hjlen2 : j.val < (grid.val[i2.val]!).len := by
                    have him1m : i.val + 1 < m.val := by
                      have := (UScalar.lt_equiv i2 m).mp him1
                      omega
                    have hr := hrow.2 him1m
                    rw [hi2val]
                    omega
                  rw [vec_index_eq _ j hjlen2]
                  simp only [bind_ok]
                  have heq : ((grid.val[i.val]!.val[j.val]! : Std.I64) =
                      (grid.val[i.val + 1]!.val[j.val]! : Std.I64)) := by
                    have hv := ((hno j.val (le_refl _) hjval).2)
                    have him1m : i.val + 1 < m.val := by
                      have := (UScalar.lt_equiv i2 m).mp him1
                      omega
                    exact hv him1m
                  have hi4 : (grid.val[i2.val]!.val[j.val]! : Std.I64) =
                      (grid.val[i.val + 1]!.val[j.val]! : Std.I64) := by
                    rw [hi2val]
                  have hcond : ¬ ((grid.val[i.val]!.val[j.val]! : Std.I64) ≠
                      (grid.val[i2.val]!.val[j.val]! : Std.I64)) := by
                    intro h
                    apply h
                    rw [hi4]
                    exact heq
                  rw [if_neg (by simpa using hcond)]
                · rw [if_neg him1]
              rw [hvert]
              simp only [bind_ok]
              have hdec : n.val - i1.val < d := by omega
              have hno' : ∀ k, i1.val ≤ k → k < n.val →
                  (k + 1 < n.val →
                    ((grid.val[i.val]!.val[k]! : Std.I64) ≠
                      (grid.val[i.val]!.val[k+1]! : Std.I64))) ∧
                  (i.val + 1 < m.val →
                    ((grid.val[i.val]!.val[k]! : Std.I64) =
                      (grid.val[(i.val)+1]!.val[k]! : Std.I64))) := by
                intro k hk1 hk2
                exact hno k (by omega) hk2
              exact ih (n.val - i1.val) hdec i1 true rfl hno' rfl
          · -- j is already out of range: the body terminates immediately
            rw [if_neg hjn]
            simp
      intro j ok1 hno hok1
      exact key (n.val - j.val) j ok1 rfl hno hok1

    /-- Outer-loop correctness: if rows `i .. m-1` of the grid are violation-free
    (both vertically constant and horizontally distinct), the outer loop starting
    at row `i` returns `ok true`. -/
    theorem outer_correct (grid : Slice (alloc.vec.Vec Std.I64))
        (m n : Std.Usize) (i : Std.Usize) (him : i.val < Slice.len grid)
        (hm_len : m.val = Slice.len grid)
        (hm32 : m.val < 2 ^ 32) (hn32 : n.val < 2 ^ 32)
        (hrowW : ∀ r : Std.Usize, r.val < m.val → n.val ≤ (grid.val[r.val]!).len)
        -- vertically constant on rows `i .. m-1`
        (hV : ∀ a b : Std.Usize, a.val + 1 < m.val → b.val < n.val →
          (grid.val[a.val]!.val[b.val]! : Std.I64) =
            (grid.val[a.val + 1]!.val[b.val]! : Std.I64))
        -- horizontally distinct on rows `i .. m-1`
        (hH : ∀ a b : Std.Usize, a.val < m.val → b.val + 1 < n.val →
          (grid.val[a.val]!.val[b.val]! : Std.I64) ≠
            (grid.val[a.val]!.val[b.val + 1]! : Std.I64)) :
        satisfies_conditions_loop0 grid m n true i = ok true := by
      have key : ∀ (d : ℕ) (i : Std.Usize),
          m.val - i.val = d →
          (∀ a b : Std.Usize, a.val + 1 < m.val → b.val < n.val →
            (grid.val[a.val]!.val[b.val]! : Std.I64) =
              (grid.val[a.val + 1]!.val[b.val]! : Std.I64)) →
          (∀ a b : Std.Usize, a.val < m.val → b.val + 1 < n.val →
            (grid.val[a.val]!.val[b.val]! : Std.I64) ≠
              (grid.val[a.val]!.val[b.val + 1]! : Std.I64)) →
          satisfies_conditions_loop0 grid m n true i = ok true := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ih =>
          intro i hdi hV' hH'
          rw [satisfies_conditions_loop0.eq_def]
          unfold Aeneas.Std.loop
          dsimp only
          rw [satisfies_conditions_loop0.body.eq_def]
          by_cases him : (i < m)
          · -- there is at least one more row to scan
            rw [if_pos him]
            simp only [if_true]
            have hi_lt : i.val < m.val := (UScalar.lt_equiv i m).mp him
            have hib : (i.val + 1 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
              calc (i.val + 1 : Nat) ≤ m.val := by omega
                _ < 2 ^ 32 := hm32
                _ ≤ 2 ^ UScalarTy.Usize.numBits := by
                    apply Nat.pow_le_pow_right (by norm_num)
                    exact System.Platform.le_numBits
            have hbi : i.val < 2 ^ UScalarTy.Usize.numBits := by
              calc i.val < m.val := hi_lt
                _ < 2 ^ 32 := hm32
                _ ≤ 2 ^ UScalarTy.Usize.numBits := by
                    apply Nat.pow_le_pow_right (by norm_num)
                    exact System.Platform.le_numBits
            have hbn : ∀ k, k < n.val → k < 2 ^ UScalarTy.Usize.numBits := by
              intro k hk
              calc k < n.val := hk
                _ < 2 ^ 32 := hn32
                _ ≤ 2 ^ UScalarTy.Usize.numBits := by
                    apply Nat.pow_le_pow_right (by norm_num)
                    exact System.Platform.le_numBits
            -- the inner correctness for row `i`, column 0
            have hirow : n.val ≤ (grid.val[i.val]!).len ∧
                (i.val + 1 < m.val → n.val ≤ (grid.val[(i.val) + 1]!).len) := by
              refine ⟨hrowW i him, ?_⟩
              intro hlt
              exact hrowW ⟨i.val + 1, hib⟩ hlt
            have hno : ∀ k, (0 : Nat) ≤ k → k < n.val →
                (k + 1 < n.val →
                  ((grid.val[i.val]!.val[k]! : Std.I64) ≠
                    (grid.val[i.val]!.val[k + 1]! : Std.I64))) ∧
                (i.val + 1 < m.val →
                  ((grid.val[i.val]!.val[k]! : Std.I64) =
                    (grid.val[(i.val) + 1]!.val[k]! : Std.I64))) := by
              intro k _ hk
              refine ⟨fun hk1 => hH ⟨i.val, hbi⟩ ⟨k, hbn k hk⟩ hi_lt hk1,
                fun hik => hV ⟨i.val, hbi⟩ ⟨k, hbn k hk⟩ hik hk⟩
            have hinner :
                satisfies_conditions_loop0_loop0 grid m n true i 0#usize = ok true := by
              have := inner_correct grid m n i
                (by rw [← hm_len]; exact (UScalar.lt_equiv i m).mp him)
                hm_len hm32 hn32 hirow (0#usize) true hno rfl
              simpa using this
            -- recurse on the next row `i + 1`
            have hib : (i.val + 1 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
              calc (i.val + 1 : Nat) ≤ m.val := by omega
                _ < 2 ^ 32 := hm32
                _ ≤ 2 ^ UScalarTy.Usize.numBits := by
                    apply Nat.pow_le_pow_right (by norm_num)
                    exact System.Platform.le_numBits
            set i1 : Std.Usize := ⟨i.val + 1, hib⟩ with hi1def
            have hi1eq : (i + 1#usize : Result (Std.Usize)) = ok i1 := add_one_eq i hib
            rw [hinner, hi1eq]
            simp only [bind_ok]
            have hdec : m.val - i1.val < d := by
              have hid : i.val < m.val := (UScalar.lt_equiv i m).mp him
              have hval : i1.val = i.val + 1 := rfl
              omega
            exact ih (m.val - i1.val) hdec i1 rfl hV' hH'
          · -- i ≥ m: the loop terminates immediately with `ok true`
            rw [if_neg him]
            simp
      exact key (m.val - i.val) i rfl hV hH


  end LoopCorrectness

  /-- Whenever the function returns a result r, if r = false then either there exist i,j with 0 <= i < m-1 and 0 <= j < n such that grid[i][j] != grid[i+1][j], or there exist i,j with 0 <= i < m and 0 <= j < n-1 such that grid[i][j] = grid[i][j+1].
    Preconditions: Let m = len(grid) and n = len(grid[0]). The input satisfies 1 <= m <= 10, 1 <= n <= 10, len(grid[i]) = n for every i with 0 <= i < m, and 0 <= grid[i][j] <= 9 for every i with 0 <= i < m and j with 0 <= j < n. -/
  theorem spec_5 (grid : Slice (alloc.vec.Vec Std.I64)) (m n : Nat) (hin : SatInput grid m n) :
      ∀ r, satisfies_conditions grid = ok r → r = false →
        (∃ i j, i < m - 1 ∧ j < n ∧ cellAt grid i j ≠ cellAt grid (i + 1) j) ∨
        (∃ i j, i < m ∧ j < n - 1 ∧ cellAt grid i j = cellAt grid i (j + 1)) := by
    obtain ⟨hlen, hm1, hm10, hn_eq, hn1, hn10, hrowlen, hbound⟩ := hin
    -- length of the underlying list of rows equals m
    have hgridlen : (grid.val : List _).length = m := by
      have h : Slice.len grid = (grid.val : List _).length := rfl
      rw [h] at hlen; exact hlen
    intro r hr hrfalse
    by_contra hcon
    push_neg at hcon
    obtain ⟨hnoV, hnoH⟩ := hcon
    -- every row has length `n`
    have hrowlen_eq : ∀ i : Nat, i < m → (grid.val[i]!).len = n := by
      intro i hi
      have hmem : (grid.val[i]!).val.map (fun x => x.val) ∈ gridInts grid := by
        rw [gridInts, List.mem_map]
        refine ⟨grid.val[i]'(by omega), List.getElem_mem (by omega), ?_⟩
        congr 1
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
          Option.getD_some]
      have := hrowlen _ hmem
      simpa using this
    -- bounds
    have hm32 : m < 2 ^ 32 := by omega
    have hn32 : n < 2 ^ 32 := by omega
    -- the grid values satisfy hV and hH (contrapositive of the negated disjuncts)
    -- horizontal distinctness
    have hH : ∀ a b : Std.Usize, a.val < m → b.val + 1 < n →
        (grid.val[a.val]!.val[b.val]! : Std.I64) ≠
          (grid.val[a.val]!.val[b.val + 1]! : Std.I64) := by
      intro a b ha hb
      -- cellAt grid a.val b.val ≠ cellAt grid a.val (b.val+1)
      have hcl : cellAt grid a.val b.val ≠ cellAt grid a.val (b.val + 1) := by
        intro heq
        exact hnoH a.val b.val ha (by omega) heq
      -- convert to grid values
      have hba : b.val < (grid.val[a.val]!).len := by rw [hrowlen_eq a.val ha]; omega
      have hba1 : b.val + 1 < (grid.val[a.val]!).len := by
        rw [hrowlen_eq a.val ha]; omega
      have e1 := cellAt_eq_val grid a.val b.val (by omega)
      have e2 := cellAt_eq_val grid a.val (b.val + 1) (by omega)
      intro heq
      apply hcl
      rw [e1, e2]
      have hcast : ((grid.val[a.val]!.val[b.val]! : Std.I64).val : Int) =
          ((grid.val[a.val]!.val[b.val + 1]! : Std.I64).val : Int) := by
        rw [show (grid.val[a.val]!.val[b.val]! : Std.I64)
              = (grid.val[a.val]!.val[b.val + 1]! : Std.I64) from heq]
      exact hcast
    -- vertical constancy
    have hV : ∀ a b : Std.Usize, a.val + 1 < m → b.val < n →
        (grid.val[a.val]!.val[b.val]! : Std.I64) =
          (grid.val[a.val + 1]!.val[b.val]! : Std.I64) := by
      intro a b ha hb
      have hcl : cellAt grid a.val b.val = cellAt grid (a.val + 1) b.val :=
        hnoV a.val b.val (by omega) hb
      have hba : b.val < (grid.val[a.val]!).len := by
        rw [hrowlen_eq a.val (by omega)]; exact hb
      have hba2 : b.val < (grid.val[a.val + 1]!).len := by
        rw [hrowlen_eq (a.val + 1) (by omega)]; exact hb
      have e1 := cellAt_eq_val grid a.val b.val (by omega)
      have e2 := cellAt_eq_val grid (a.val + 1) b.val (by omega)
      rw [e1, e2] at hcl
      exact IScalar.val_eq_imp _ _ hcl
    -- each row has length ≥ n for outer_correct
    have hrowW : ∀ r : Std.Usize, r.val < m → n ≤ (grid.val[r.val]!).len := by
      intro r hr
      rw [hrowlen_eq r.val hr]
    -- bounds for constructing Usize values
    have hm_lt : m < 2 ^ UScalarTy.Usize.numBits := by
      calc m < 2 ^ 32 := hm32
        _ ≤ 2 ^ UScalarTy.Usize.numBits := by
            apply Nat.pow_le_pow_right (by norm_num)
            exact System.Platform.le_numBits
    have hn_lt : n < 2 ^ UScalarTy.Usize.numBits := by
      calc n < 2 ^ 32 := hn32
        _ ≤ 2 ^ UScalarTy.Usize.numBits := by
            apply Nat.pow_le_pow_right (by norm_num)
            exact System.Platform.le_numBits
    -- the Usize values `m` and `n`
    set mU : Std.Usize := ⟨m, hm_lt⟩ with hmUdef
    set nU : Std.Usize := ⟨n, hn_lt⟩ with hnUdef
    have hmval : mU.val = m := rfl
    have hnval : nU.val = n := rfl
    -- the outer loop at row 0 returns ok true
    have hzero : (0#usize : Std.Usize).val < (Slice.len grid).val := by
      have h0 : (0#usize : Std.Usize).val = 0 := rfl
      rw [h0, hlen]; omega
    have hm_len : mU.val = (Slice.len grid).val := by
      rw [hmval]; exact hlen.symm
    have hloop : satisfies_conditions_loop0 grid mU nU true 0#usize = ok true :=
      outer_correct grid mU nU 0#usize hzero hm_len hm32 hn32 hrowW hV hH
    -- `Slice.len grid` and the first-row length are the chosen Usize values
    have hmeq : Slice.len grid ≠ (0#usize : Std.Usize) := by
      intro hc
      have : (Slice.len grid).val = 0 := by rw [hc]; rfl
      rw [hlen] at this; omega
    have hnUeq : nU = alloc.vec.Vec.len (grid.val[0]! : alloc.vec.Vec Std.I64) := by
      apply UScalar.val_eq_imp_iff.mpr
      show n = (alloc.vec.Vec.len (grid.val[0]! : alloc.vec.Vec Std.I64)).val
      have hrow0 : (grid.val[0]!).len = n := hrowlen_eq 0 (by omega)
      simpa [alloc.vec.Vec.len] using hrow0.symm
    have hunfold : satisfies_conditions grid
        = satisfies_conditions_loop0 grid mU nU true 0#usize := by
      have hmUeq : mU = Slice.len grid :=
        UScalar.val_eq_imp_iff.mpr (by rw [hmval]; exact hlen.symm)
      have hidx : Slice.index_usize grid (0#usize) = ok (grid.val[0]!) :=
        grid_index_eq grid 0#usize hzero
      unfold satisfies_conditions
      rw [if_neg hmeq, hidx]
      simp only [bind_ok]
      rw [hmUeq, hnUeq]
    rw [hunfold] at hr
    rw [hloop] at hr
    rw [hrfalse] at hr
    exact absurd hr (by simp)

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
    sorry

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
