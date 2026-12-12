import Aegis.CheckXMatrix.Code.Funs

/-
Proof of `spec_2` (check-if-matrix-is-x-matrix).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.CheckXMatrix.check_x_matrix`

LeetCode problem `check-if-matrix-is-x-matrix`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Aegis.CheckXMatrix

namespace AegisSpec.CheckXMatrix

namespace CheckXMatrixHelpers

variable (grid : Slice (alloc.vec.Vec Std.I64)) (n : Std.Usize)

theorem sub_ok (a b : Std.Usize) (h : ¬ ((↑a : ℕ) < (↑b : ℕ))) :
    ∃ v, (a - b : Result Std.Usize) = ok v := by
  rw [show (a - b : Result Std.Usize) = Std.UScalar.sub a b from rfl]
  unfold Std.UScalar.sub
  rw [if_neg h]
  exact ⟨_, rfl⟩

theorem add_ok (a b : Std.Usize) (ha : (↑a : ℕ) ≤ 100) (hb : (↑b : ℕ) ≤ 100) :
    ∃ v, (a + b : Result Std.Usize) = ok v := by
  rw [show (a + b : Result Std.Usize) = Std.UScalar.add a b from rfl]
  unfold Std.UScalar.add Std.UScalar.tryMk Std.UScalar.tryMkOpt Std.UScalar.check_bounds
  rw [dif_pos]
  · exact ⟨_, rfl⟩
  · have h8 : 8 ≤ System.Platform.numBits := System.Platform.eight_le_numBits
    have : (↑a : ℕ) + ↑b < 2 ^ System.Platform.numBits := by
      calc (↑a : ℕ) + ↑b ≤ 100 + 100 := by omega
        _ < 256 := by norm_num
        _ ≤ 2 ^ 8 := by norm_num
        _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h8
    simpa using this

theorem add_ok_val (a b : Std.Usize) (ha : (↑a : ℕ) ≤ 100) (hb : (↑b : ℕ) ≤ 100) :
    ∃ v, (a + b : Result Std.Usize) = ok v ∧ ((v : Std.Usize).val : ℕ) = (a:ℕ) + (b:ℕ) := by
  have hbound : (↑a : ℕ) + ↑b < 2 ^ UScalarTy.Usize.numBits := by
    have h8 : 8 ≤ System.Platform.numBits := System.Platform.eight_le_numBits
    calc (↑a : ℕ) + ↑b ≤ 100 + 100 := by omega
      _ < 256 := by norm_num
      _ ≤ 2 ^ 8 := by norm_num
      _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h8
  obtain ⟨v, hv⟩ := add_ok a b ha hb
  refine ⟨v, hv, ?_⟩
  have hbound' : decide ((↑a : ℕ) + ↑b < 2 ^ UScalarTy.Usize.numBits) = true := by
    simp only [decide_eq_true_eq]; exact hbound
  rw [show (a + b : Result Std.Usize) = Std.UScalar.add a b from rfl] at hv
  unfold Std.UScalar.add Std.UScalar.tryMk Std.UScalar.tryMkOpt Std.UScalar.check_bounds at hv
  rw [dif_pos hbound'] at hv
  have hv2 := Result.ok.injEq.mp hv
  rw [← hv2]
  show (UScalar.ofNatCore ((↑a:ℕ) + ↑b) _).val = (↑a:ℕ) + ↑b
  rw [UScalar.ofNatCore_val_eq (UScalar.check_bounds_imp_inBounds hbound')]

theorem index_usize_ok {α : Type u} (v : Slice α) (i : Std.Usize)
    (h : (↑i : ℕ) < v.val.length) :
    ∃ x, v.val[(↑i : ℕ)]? = some x ∧ Slice.index_usize v i = ok x := by
  unfold Aeneas.Std.Slice.index_usize
  rw [show (v[(↑i : Std.Usize)]? : Option α) = some (v.val[(↑i : ℕ)]) from
    List.getElem?_eq_getElem h]
  exact ⟨_, List.getElem?_eq_getElem h, rfl⟩

theorem vec_index_ok (v : alloc.vec.Vec Std.I64) (j : Std.Usize)
    (h : (↑j:ℕ) < v.val.length) :
    ∃ x, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v j = ok x := by
  unfold alloc.vec.Vec.index
  obtain ⟨x, _, hxx⟩ := index_usize_ok v.slice j h
  exact ⟨x, hxx⟩

theorem sub_ok_val (a b : Std.Usize) (h : ¬ ((↑a:ℕ) < (↑b:ℕ))) :
    ∃ v, (a - b : Result Std.Usize) = ok v ∧ ((v : Std.Usize).val : ℕ) = (a:ℕ) - (b:ℕ) := by
  obtain ⟨v, hv⟩ := sub_ok a b h
  refine ⟨v, hv, ?_⟩
  rw [show (a - b : Result Std.Usize) = Std.UScalar.sub a b from rfl] at hv
  unfold Std.UScalar.sub at hv
  rw [if_neg h] at hv
  have hv2 := Result.ok.injEq.mp hv
  rw [← hv2]
  have ha : (↑a : ℕ) < (2 : ℕ) ^ UScalarTy.Usize.numBits := UScalar.hmax a
  have hb : (↑b : ℕ) < (2 : ℕ) ^ UScalarTy.Usize.numBits := UScalar.hmax b
  show (BitVec.ofNat UScalarTy.Usize.numBits (↑a - ↑b)).toNat = ↑a - ↑b
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem one_usize_val : ((1#usize : Std.Usize).val : ℕ) = 1 := by
  rfl

theorem ite_ok {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then ok a else ok b : Result α) = ok (if c then a else b) := by
  split_ifs <;> rfl

theorem inner_step (ok1 ok2 : Bool) (j j1 : Std.Usize)
    (hb : check_x_matrix_loop0_loop0.body grid n i ok1 j = ok (cont (ok2, j1))) :
    check_x_matrix_loop0_loop0 grid n ok1 i j
      = check_x_matrix_loop0_loop0 grid n ok2 i j1 := by
  conv_lhs => rw [show check_x_matrix_loop0_loop0 grid n ok1 i j
    = loop (fun x => match x with
        | (ok2', j1') => check_x_matrix_loop0_loop0.body grid n i ok2' j1')
        (ok1, j) from rfl]
  unfold loop
  dsimp only
  rw [hb]
  simp only [Std.pure_bind]
  rfl

theorem inner_done (ok1 : Bool) (j : Std.Usize)
    (hb : check_x_matrix_loop0_loop0.body grid n i ok1 j = ok (done ok1)) :
    check_x_matrix_loop0_loop0 grid n ok1 i j = ok ok1 := by
  show (loop (fun x => match x with
    | (ok2, j1) => check_x_matrix_loop0_loop0.body grid n i ok2 j1)
    (ok1, j)) = ok ok1
  unfold loop
  dsimp only
  rw [hb]
  simp only [Std.pure_bind]

theorem inner_ok_aux :
    ∀ (k : Nat), ∀ (ok1 : Bool) (i : Std.Usize) (j : Std.Usize),
      (↑n - ↑j : Nat) = k → i < n → (1 : ℕ) ≤ (↑n : ℕ) → (n : ℕ) ≤ 100 →
      grid.val.length = n →
      (∀ (v : alloc.vec.Vec Std.I64), grid.val[(↑i : ℕ)]? = some v → v.val.length = n) →
      ∃ r, check_x_matrix_loop0_loop0 grid n ok1 i j = ok r := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ok1 i j hj hin hn1 hn100 hlen hrowv
    subst hj
    by_cases hjn : j < n
    · have hin' : (↑i : ℕ) < ↑n := hin
      have hjn' : (↑j : ℕ) < ↑n := hjn
      obtain ⟨a, ea, hva⟩ := sub_ok_val n (1#usize) (by simp; omega)
      obtain ⟨b, eb, hvb⟩ := sub_ok_val a i (by
        simp only [hva, one_usize_val]; omega)
      obtain ⟨c, ec, hvc⟩ := add_ok_val j (1#usize) (by omega) (by norm_num)
      have hi_len : (↑i : ℕ) < grid.val.length := by rw [hlen]; exact hin
      obtain ⟨v0, hv0g, hv0⟩ := index_usize_ok grid i hi_len
      have hv0len : v0.val.length = n := by
        apply hrowv
        exact hv0g
      have hj_len : (↑j : ℕ) < v0.val.length := by rw [hv0len]; exact hjn
      obtain ⟨i3, hi3⟩ := vec_index_ok v0 j hj_len
      have hbody : check_x_matrix_loop0_loop0.body grid n i ok1 j
          = ok (cont ((if (if j = b then true else if i = j then true else false) = true
              then if i3 = 0#i64 then false else ok1
            else if (i3 != 0#i64) = true then false else ok1, c))) := by
        unfold check_x_matrix_loop0_loop0.body
        rw [if_pos hjn]
        simp only [ea, hv0, hi3, Std.pure_bind, eb, ec, ite_ok]
      rw [inner_step grid n ok1 _ j c hbody]
      exact ih (↑n - ↑c) (by rw [hvc]; simp only [one_usize_val]; omega) _ i c rfl hin hn1 hn100 hlen hrowv
    · have hbody : check_x_matrix_loop0_loop0.body grid n i ok1 j = ok (done ok1) := by
        unfold check_x_matrix_loop0_loop0.body
        rw [if_neg hjn]
      rw [inner_done grid n ok1 j hbody]
      exact ⟨ok1, rfl⟩

theorem inner_ok :
    ∀ (ok1 : Bool) (i : Std.Usize) (j : Std.Usize), j < n → i < n → (1 : ℕ) ≤ (↑n : ℕ) →
      (n : ℕ) ≤ 100 → grid.val.length = n →
      (∀ (v : alloc.vec.Vec Std.I64), grid.val[(↑i : ℕ)]? = some v → v.val.length = n) →
      ∃ r, check_x_matrix_loop0_loop0 grid n ok1 i j = ok r := by
  intro ok1 i j hjn hin hn1 hn100 hlen hrowv
  exact inner_ok_aux grid n (↑n - ↑j) ok1 i j rfl hin (by exact_mod_cast hn1) hn100 hlen hrowv

theorem outer_step (ok1 ok2 : Bool) (i i1 : Std.Usize)
    (hb : check_x_matrix_loop0.body grid n ok1 i = ok (cont (ok2, i1))) :
    check_x_matrix_loop0 grid n ok1 i
      = check_x_matrix_loop0 grid n ok2 i1 := by
  conv_lhs => rw [show check_x_matrix_loop0 grid n ok1 i
    = loop (fun x => match x with
        | (ok2', i1') => check_x_matrix_loop0.body grid n ok2' i1')
        (ok1, i) from rfl]
  unfold loop
  dsimp only
  rw [hb]
  simp only [Std.pure_bind]
  rfl

theorem outer_done (ok1 : Bool) (i : Std.Usize)
    (hb : check_x_matrix_loop0.body grid n ok1 i = ok (done ok1)) :
    check_x_matrix_loop0 grid n ok1 i = ok ok1 := by
  show (loop (fun x => match x with
    | (ok2, i1) => check_x_matrix_loop0.body grid n ok2 i1)
    (ok1, i)) = ok ok1
  unfold loop
  dsimp only
  rw [hb]
  simp only [Std.pure_bind]

theorem outer_ok_aux :
    ∀ (k : Nat), ∀ (ok1 : Bool) (i : Std.Usize),
      (↑n - ↑i : Nat) = k → (1 : ℕ) ≤ (↑n : ℕ) → (n : ℕ) ≤ 100 →
      grid.val.length = n →
      (∀ (i' : Std.Usize) (v : alloc.vec.Vec Std.I64),
        grid.val[(↑i' : ℕ)]? = some v → v.val.length = n) →
      ∃ r, check_x_matrix_loop0 grid n ok1 i = ok r := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ok1 i hi hn1 hn100 hlen hrowv
    subst hi
    by_cases hin : i < n
    · have h0n : (0#usize : Std.Usize) < n := by
        have h0 : ((0#usize : Std.Usize) : ℕ) = 0 := by simp
        have hlt : ((0#usize : Std.Usize) : ℕ) < (↑n : ℕ) := by omega
        exact_mod_cast hlt
      have hin' : (↑i : ℕ) < ↑n := hin
      obtain ⟨ok2, hok2⟩ := inner_ok grid n ok1 i 0#usize h0n hin hn1 hn100 hlen
        (fun v => hrowv i v)
      obtain ⟨a, ea, hva⟩ := add_ok_val i (1#usize) (by omega) (by norm_num)
      rw [one_usize_val] at hva
      have hbody : check_x_matrix_loop0.body grid n ok1 i
          = ok (cont (ok2, a)) := by
        unfold check_x_matrix_loop0.body
        rw [if_pos hin, hok2, ea]
        simp only [Std.pure_bind]
      rw [outer_step grid n ok1 ok2 i a hbody]
      exact ih (↑n - ↑a) (by omega) ok2 a rfl hn1 hn100 hlen hrowv
    · have hbody : check_x_matrix_loop0.body grid n ok1 i = ok (done ok1) := by
        unfold check_x_matrix_loop0.body
        rw [if_neg hin]
      rw [outer_done grid n ok1 i hbody]
      exact ⟨ok1, rfl⟩

theorem outer_ok :
    ∀ (ok1 : Bool) (i : Std.Usize), i < n → (1 : ℕ) ≤ (↑n : ℕ) →
      (n : ℕ) ≤ 100 → grid.val.length = n →
      (∀ (i' : Std.Usize) (v : alloc.vec.Vec Std.I64),
        grid.val[(↑i' : ℕ)]? = some v → v.val.length = n) →
      ∃ r, check_x_matrix_loop0 grid n ok1 i = ok r := by
  intro ok1 i hin hn1 hn100 hlen hrowv
  exact outer_ok_aux grid n (↑n - ↑i) ok1 i rfl (by exact_mod_cast hn1) hn100 hlen hrowv

end CheckXMatrixHelpers

def rowVals (grid : Slice (alloc.vec.Vec Std.I64)) (i : Nat) : List Int :=
  ((grid.val[i]?).map
      (fun (v : alloc.vec.Vec Std.I64) => v.val.map (fun (x : Std.I64) => x.val))).getD []

def entry (grid : Slice (alloc.vec.Vec Std.I64)) (i j : Nat) : Int :=
  (rowVals grid i).getD j 0

def rowNonzero (grid : Slice (alloc.vec.Vec Std.I64)) (n i : Nat) : Nat :=
  ((List.range n).filter (fun j => entry grid i j != 0)).length

def colNonzero (grid : Slice (alloc.vec.Vec Std.I64)) (n j : Nat) : Nat :=
  ((List.range n).filter (fun i => entry grid i j != 0)).length

def nonzeroCount (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat) : Nat :=
  ((List.range n).map (fun i => rowNonzero grid n i)).sum

def IsXMatrix (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat) : Prop :=
  (∀ i, i < n → entry grid i i ≠ 0 ∧ entry grid i (n - 1 - i) ≠ 0) ∧
    (∀ i j, i < n → j < n → i ≠ j → i + j ≠ n - 1 → entry grid i j = 0)

/-- Whenever check_x_matrix returns a result r, r = true if and only if both of the following hold: (1) for every i with 0 <= i < n, grid[i][i] != 0 and grid[i][n-1-i] != 0; (2) for every i, j with 0 <= i < n and 0 <= j < n, if i != j and i + j != n - 1, then grid[i][j] = 0. Equivalently, r = false exactly when at least one of these two conditions fails.
  Preconditions: Let n = len(grid). The preconditions are: 3 <= n <= 100; for every i with 0 <= i < n, len(grid[i]) = n; and for every i, j with 0 <= i < n and 0 <= j < n, 0 <= grid[i][j] <= 100000. -/
theorem spec_1 (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat)
    (hn : grid.val.length = n) (hn3 : 3 ≤ n) (hn100 : n ≤ 100)
    (hrow : ∀ i, i < n → (rowVals grid i).length = n)
    (hval : ∀ i j, i < n → j < n → 0 ≤ entry grid i j ∧ entry grid i j ≤ 100000) :
    ∀ r, Aegis.CheckXMatrix.check_x_matrix grid = ok r → (r = true ↔ IsXMatrix grid n) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat)
    (hn : grid.val.length = n) (hn3 : 3 ≤ n) (hn100 : n ≤ 100)
    (hrow : ∀ i, i < n → (rowVals grid i).length = n)
    (hval : ∀ i j, i < n → j < n → 0 ≤ entry grid i j ∧ entry grid i j ≤ 100000), ∀ r, Aegis.CheckXMatrix.check_x_matrix grid = ok r → (r = true ↔ IsXMatrix grid n)) := by
  sorry

/-- For every input satisfying the preconditions, check_x_matrix returns a result r; it does not fail (no overflow, out-of-bounds access, or panic).
  Preconditions: Let n = len(grid). The preconditions are: 3 <= n <= 100; for every i with 0 <= i < n, len(grid[i]) = n; and for every i, j with 0 <= i < n and 0 <= j < n, 0 <= grid[i][j] <= 100000. -/
theorem spec_2 (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat)
    (hn : grid.val.length = n) (hn3 : 3 ≤ n) (hn100 : n ≤ 100)
    (hrow : ∀ i, i < n → (rowVals grid i).length = n)
    (hval : ∀ i j, i < n → j < n → 0 ≤ entry grid i j ∧ entry grid i j ≤ 100000) :
    ∃ r, Aegis.CheckXMatrix.check_x_matrix grid = ok r := by
  -- The loop index unit is `Slice.len grid`, whose value equals `n`.
  have hlen' : ((Slice.len grid : Std.Usize) : ℕ) = n := by
    rw [Slice.len_val]; exact hn
  -- Every row accessed (if it exists) has length `n`.
  have hrowv : ∀ (i' : Std.Usize) (v : alloc.vec.Vec Std.I64),
      grid.val[(↑i' : ℕ)]? = some v → v.val.length = ((Slice.len grid : Std.Usize) : ℕ) := by
    intro i' v hv
    obtain ⟨hbnd, hveq⟩ := List.getElem_of_getElem? hv
    -- the Nat index equals `↑i'`
    have hlt : (↑i' : ℕ) < n := by rw [← hn]; exact hbnd
    -- rowVals grid (↑i') has length n
    have hrl := hrow (↑i' : ℕ) hlt
    rw [hlen']
    -- rewrite rowVals length into v.val.length
    have hlen_eq : (rowVals grid (↑i' : ℕ)).length = v.val.length := by
      unfold rowVals
      rw [show grid.val[(↑i' : ℕ)]? = some v from hv]
      simp
    rw [hlen_eq] at hrl
    exact hrl
  -- Apply the outer-loop termination result.
  refine CheckXMatrixHelpers.outer_ok grid (Slice.len grid) true 0#usize ?_ ?_ ?_ ?_ ?_
  · -- 0#usize < Slice.len grid
    have h0 : ((0#usize : Std.Usize) : ℕ) = 0 := by simp
    have : ((0#usize : Std.Usize) : ℕ) < ((Slice.len grid : Std.Usize) : ℕ) := by
      rw [hlen']; omega
    exact_mod_cast this
  · -- 1 ≤ ↑(Slice.len grid)
    rw [hlen']; omega
  · -- ↑(Slice.len grid) ≤ 100
    rw [hlen']; exact hn100
  · -- grid.val.length = ↑(Slice.len grid)
    exact (Slice.len_val grid).symm ▸ rfl
  · exact hrowv

theorem spec_2_neg :
    ¬ (∀ (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat)
    (hn : grid.val.length = n) (hn3 : 3 ≤ n) (hn100 : n ≤ 100)
    (hrow : ∀ i, i < n → (rowVals grid i).length = n)
    (hval : ∀ i j, i < n → j < n → 0 ≤ entry grid i j ∧ entry grid i j ≤ 100000), ∃ r, Aegis.CheckXMatrix.check_x_matrix grid = ok r) := by
  sorry

/-- Whenever check_x_matrix returns true, the number of pairs (i, j) with 0 <= i < n, 0 <= j < n, and grid[i][j] != 0 is 2*n - 1 if n is odd, and 2*n if n is even.
  Preconditions: Let n = len(grid). The preconditions are: 3 <= n <= 100; for every i with 0 <= i < n, len(grid[i]) = n; and for every i, j with 0 <= i < n and 0 <= j < n, 0 <= grid[i][j] <= 100000. -/
theorem spec_3 (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat)
    (hn : grid.val.length = n) (hn3 : 3 ≤ n) (hn100 : n ≤ 100)
    (hrow : ∀ i, i < n → (rowVals grid i).length = n)
    (hval : ∀ i j, i < n → j < n → 0 ≤ entry grid i j ∧ entry grid i j ≤ 100000) :
    ∀ r, Aegis.CheckXMatrix.check_x_matrix grid = ok r → r = true →
      nonzeroCount grid n = if n % 2 = 1 then 2 * n - 1 else 2 * n := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat)
    (hn : grid.val.length = n) (hn3 : 3 ≤ n) (hn100 : n ≤ 100)
    (hrow : ∀ i, i < n → (rowVals grid i).length = n)
    (hval : ∀ i j, i < n → j < n → 0 ≤ entry grid i j ∧ entry grid i j ≤ 100000), ∀ r, Aegis.CheckXMatrix.check_x_matrix grid = ok r → r = true →
      nonzeroCount grid n = if n % 2 = 1 then 2 * n - 1 else 2 * n) := by
  sorry

/-- Whenever check_x_matrix returns true, for every row index i with 0 <= i < n, the number of columns j with 0 <= j < n and grid[i][j] != 0 is 1 if i = n - 1 - i, and is 2 otherwise.
  Preconditions: Let n = len(grid). The preconditions are: 3 <= n <= 100; for every i with 0 <= i < n, len(grid[i]) = n; and for every i, j with 0 <= i < n and 0 <= j < n, 0 <= grid[i][j] <= 100000. -/
theorem spec_4 (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat)
    (hn : grid.val.length = n) (hn3 : 3 ≤ n) (hn100 : n ≤ 100)
    (hrow : ∀ i, i < n → (rowVals grid i).length = n)
    (hval : ∀ i j, i < n → j < n → 0 ≤ entry grid i j ∧ entry grid i j ≤ 100000) :
    ∀ r, Aegis.CheckXMatrix.check_x_matrix grid = ok r → r = true →
      ∀ i, i < n → rowNonzero grid n i = if i = n - 1 - i then 1 else 2 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat)
    (hn : grid.val.length = n) (hn3 : 3 ≤ n) (hn100 : n ≤ 100)
    (hrow : ∀ i, i < n → (rowVals grid i).length = n)
    (hval : ∀ i j, i < n → j < n → 0 ≤ entry grid i j ∧ entry grid i j ≤ 100000), ∀ r, Aegis.CheckXMatrix.check_x_matrix grid = ok r → r = true →
      ∀ i, i < n → rowNonzero grid n i = if i = n - 1 - i then 1 else 2) := by
  sorry

/-- Whenever check_x_matrix returns true, for every column index j with 0 <= j < n, the number of rows i with 0 <= i < n and grid[i][j] != 0 is 1 if j = n - 1 - j, and is 2 otherwise.
  Preconditions: Let n = len(grid). The preconditions are: 3 <= n <= 100; for every i with 0 <= i < n, len(grid[i]) = n; and for every i, j with 0 <= i < n and 0 <= j < n, 0 <= grid[i][j] <= 100000. -/
theorem spec_5 (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat)
    (hn : grid.val.length = n) (hn3 : 3 ≤ n) (hn100 : n ≤ 100)
    (hrow : ∀ i, i < n → (rowVals grid i).length = n)
    (hval : ∀ i j, i < n → j < n → 0 ≤ entry grid i j ∧ entry grid i j ≤ 100000) :
    ∀ r, Aegis.CheckXMatrix.check_x_matrix grid = ok r → r = true →
      ∀ j, j < n → colNonzero grid n j = if j = n - 1 - j then 1 else 2 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat)
    (hn : grid.val.length = n) (hn3 : 3 ≤ n) (hn100 : n ≤ 100)
    (hrow : ∀ i, i < n → (rowVals grid i).length = n)
    (hval : ∀ i j, i < n → j < n → 0 ≤ entry grid i j ∧ entry grid i j ≤ 100000), ∀ r, Aegis.CheckXMatrix.check_x_matrix grid = ok r → r = true →
      ∀ j, j < n → colNonzero grid n j = if j = n - 1 - j then 1 else 2) := by
  sorry

/-- Whenever check_x_matrix(grid) returns r1 and check_x_matrix(grid2) returns r2, r1 = r2.
  Preconditions: Let n = len(grid) = len(grid2). The preconditions are: 3 <= n <= 100; for every i with 0 <= i < n, len(grid[i]) = n and len(grid2[i]) = n; for every i, j with 0 <= i < n and 0 <= j < n, 0 <= grid[i][j] <= 100000 and 0 <= grid2[i][j] <= 100000; and grid2 is the transpose of grid: for every i, j with 0 <= i < n and 0 <= j < n, grid2[i][j] = grid[j][i]. -/
theorem spec_6 (grid grid2 : Slice (alloc.vec.Vec Std.I64)) (n : Nat)
    (hn : grid.val.length = n) (hn2 : grid2.val.length = n)
    (hn3 : 3 ≤ n) (hn100 : n ≤ 100)
    (hrow : ∀ i, i < n → (rowVals grid i).length = n)
    (hrow2 : ∀ i, i < n → (rowVals grid2 i).length = n)
    (hval : ∀ i j, i < n → j < n → 0 ≤ entry grid i j ∧ entry grid i j ≤ 100000)
    (hval2 : ∀ i j, i < n → j < n → 0 ≤ entry grid2 i j ∧ entry grid2 i j ≤ 100000)
    (htrans : ∀ i j, i < n → j < n → entry grid2 i j = entry grid j i) :
    ∀ r1 r2, Aegis.CheckXMatrix.check_x_matrix grid = ok r1 →
      Aegis.CheckXMatrix.check_x_matrix grid2 = ok r2 → r1 = r2 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (grid grid2 : Slice (alloc.vec.Vec Std.I64)) (n : Nat)
    (hn : grid.val.length = n) (hn2 : grid2.val.length = n)
    (hn3 : 3 ≤ n) (hn100 : n ≤ 100)
    (hrow : ∀ i, i < n → (rowVals grid i).length = n)
    (hrow2 : ∀ i, i < n → (rowVals grid2 i).length = n)
    (hval : ∀ i j, i < n → j < n → 0 ≤ entry grid i j ∧ entry grid i j ≤ 100000)
    (hval2 : ∀ i j, i < n → j < n → 0 ≤ entry grid2 i j ∧ entry grid2 i j ≤ 100000)
    (htrans : ∀ i j, i < n → j < n → entry grid2 i j = entry grid j i), ∀ r1 r2, Aegis.CheckXMatrix.check_x_matrix grid = ok r1 →
      Aegis.CheckXMatrix.check_x_matrix grid2 = ok r2 → r1 = r2) := by
  sorry

end AegisSpec.CheckXMatrix
