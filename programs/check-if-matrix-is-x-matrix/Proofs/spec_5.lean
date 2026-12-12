import Aegis.CheckXMatrix.Code.Funs

/-
Proof of `spec_5` (check-if-matrix-is-x-matrix).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.CheckXMatrix.check_x_matrix`

LeetCode problem `check-if-matrix-is-x-matrix`. Each `spec_<n>` theorem states one property of the function.
-/

set_option linter.deprecated false
open Aeneas Aeneas.Std Result Aegis.CheckXMatrix ControlFlow

namespace AegisSpec.CheckXMatrix

/-- One-step unfolding of the Aeneas `loop` combinator on `Result`. -/
private theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x
      = (Std.bind (body x) (fun r =>
          match r with
            | ControlFlow.cont y => Aeneas.Std.loop body y
            | ControlFlow.done y => ok y)) := by
  rw [Aeneas.Std.loop]
  rfl

/-- The Monad-style bind on `ok` for Aeneas `Result` reduces to application. -/
private theorem bind_ok_monad {α β : Type} (a : α) (f : α → Result β) :
    ((ok a : Result α) >>= f) = f a := by
  simp

def rowVals (grid : Slice (alloc.vec.Vec Std.I64)) (i : Nat) : List Int :=
  ((grid.val[i]?).map
      (fun (v : alloc.vec.Vec Std.I64) => v.val.map (fun (x : Std.I64) => x.val))).getD []

def entry (grid : Slice (alloc.vec.Vec Std.I64)) (i j : Nat) : Int :=
  (rowVals grid i).getD j 0

/-- Value accessed through the slice indexing equals `entry` (as `Int`)
    when both indices are in bounds. -/
private theorem cell_eq_entry (grid : Slice (alloc.vec.Vec Std.I64)) (i j : Usize)
    (hi : (↑i : Nat) < grid.val.length)
    (hj : (↑j : Nat) < (grid.val[↑i]'hi).val.length) :
    ∃ v : Std.I64, (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        (grid.val[↑i]'hi) j) = ok v ∧ ((v : Int)) = entry grid i j := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
    core.slice.index.Usize.index Slice.index_usize entry rowVals
  have hgi : grid.val[(↑i : Nat)]? = some (grid.val[↑i]'hi) :=
    List.getElem?_eq_getElem hi
  simp only [hgi, Option.map_some, Option.getD_some]
  refine ⟨(grid.val[↑i]).val[(↑j : Nat)]'hj, ?_, ?_⟩
  · have hsl : (grid.val[↑i]).slice[j]? = some ((grid.val[↑i]).val[↑j]'hj) := by
      exact List.getElem?_eq_getElem hj
    rw [hsl]
    rfl
  · show ((((grid.val[↑i]).val[(↑j : Nat)]'hj) : Std.I64) : Int)
      = (List.map (fun x : Std.I64 => (x : Int)) (grid.val[↑i]).val).getD (↑j) 0
    have hjm : (↑j : Nat) < (List.map (fun x : Std.I64 => (x : Int)) (grid.val[↑i]).val).length := by
      simpa using hj
    rw [List.getD_eq_getElem _ _ hjm, List.getElem_map]

def rowNonzero (grid : Slice (alloc.vec.Vec Std.I64)) (n i : Nat) : Nat :=
  ((List.range n).filter (fun j => entry grid i j != 0)).length

def colNonzero (grid : Slice (alloc.vec.Vec Std.I64)) (n j : Nat) : Nat :=
  ((List.range n).filter (fun i => entry grid i j != 0)).length

def nonzeroCount (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat) : Nat :=
  ((List.range n).map (fun i => rowNonzero grid n i)).sum

def IsXMatrix (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat) : Prop :=
  (∀ i, i < n → entry grid i i ≠ 0 ∧ entry grid i (n - 1 - i) ≠ 0) ∧
    (∀ i j, i < n → j < n → i ≠ j → i + j ≠ n - 1 → entry grid i j = 0)

private theorem res_sub_val (x y : Std.Usize) (h : ¬ ((x : Nat) < (y : Nat))) :
    x - y = ok (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑x : Nat) - ↑y))) := by
  show x.sub y = _
  rw [Std.UScalar.sub]
  simp only [h, ite_false]

private theorem res_n_sub_one (n : Std.Usize) (h : 1 ≤ (n : Nat)) :
    (n - 1#usize : Result (Std.Usize)) = ok (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1))) := by
  have hlt : ¬ ((n : Nat) < ((1#usize : Std.Usize) : Nat)) := by
    have : (((1#usize : Std.Usize) : Nat)) = 1 := by decide
    omega
  exact res_sub_val n (1#usize) hlt

private theorem res_sub_val' (a i : Std.Usize) (h : ¬ ((a : Nat) < (i : Nat))) :
    (a - i : Result (Std.Usize)) = ok (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑a : Nat) - ↑i))) := by
  exact res_sub_val a i h

private theorem res_add_one (a : Std.Usize)
    (h : (↑a : Nat) + 1 < 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize) :
    ((a + 1#usize : Result (Std.Usize))) = ok (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑a : Nat) + 1))) := by
  show (a).add (1#usize) = _
  unfold Std.UScalar.add
  show Std.UScalar.tryMk _ _ = _
  have h1 : ((1#usize : Std.Usize) : Nat) = 1 := by decide
  have hb : UScalar.check_bounds Std.UScalarTy.Usize ((↑a : Nat) + ((1#usize : Std.Usize) : Nat)) = true := by
    simp only [Std.UScalar.check_bounds, h1, decide_eq_true_eq]; exact h
  rw [Std.UScalar.tryMk, Std.UScalar.tryMkOpt, dif_pos hb]
  show ok _ = ok _
  apply congrArg ok
  apply UScalar.val_eq_imp_iff.mpr
  simp only [h1]
  show (↑a + 1) = (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits (↑a + 1))).val
  show (↑a + 1) = (BitVec.ofNat Std.UScalarTy.Usize.numBits (↑a + 1)).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

set_option maxHeartbeats 1000000 in
private theorem body_value (grid : Slice (alloc.vec.Vec Std.I64)) (n i j : Std.Usize)
    (ok1 : Bool) (hj : (j : Usize) < n)
    (hn1 : 1 ≤ (n : Nat)) (hin : (↑i : Nat) ≤ (↑n : Nat) - 1)
    (row : alloc.vec.Vec Std.I64)
    (hidx : Slice.index_usize grid i = ok row)
    (v : Std.I64) (hcell : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) row j = ok v) :
    check_x_matrix_loop0_loop0.body grid n i ok1 j
      = ((j + 1#usize : Result (Std.Usize)) >>= fun j1 => ok (ControlFlow.cont
          ((if (j = (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1 - (↑i : Nat)))) ∨ (i = j))
              then (if v = 0#i64 then false else ok1)
            else (if (v != 0#i64) then false else ok1) : Bool),
            j1))) := by
  unfold check_x_matrix_loop0_loop0.body
  have hjnNat : (↑j : Nat) < (↑n : Nat) := hj
  simp only [hj, if_true]
  -- Step 1: resolve `if i = j`
  by_cases hij : i = j
  · have h1 : (if i = j then (ok true : Result Bool) else ok false) = ok true := by rw [if_pos hij]
    rw [h1, bind_ok]
    -- Step 2: resolve `n - 1#usize`
    rw [res_n_sub_one n hn1, bind_ok]
    -- Step 3: resolve `i1 - i`
    have hi1n : ¬ (((UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1)) : Std.Usize) : Nat) < (i : Nat)) := by
      show ¬ ((BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1)).toNat < (i : Nat))
      rw [BitVec.toNat_ofNat]
      have hbound : (↑n : Nat) < 2 ^ Std.UScalarTy.Usize.numBits := by
        have h := UScalar.hmax n
        simpa [Std.UScalarTy.Usize_numBits_eq, Std.UScalarTy.numBits] using h
      have hlt : (↑n : Nat) - 1 < 2 ^ Std.UScalarTy.Usize.numBits := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    rw [res_sub_val' (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1))) i hi1n, bind_ok]
    -- the computed anti-diagonal index equals `mk (ofNat (n-1-i))`
    have hi2eq : (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits (
          ((UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1)) : Std.Usize) : Nat) - (i : Nat))))
        = (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1 - (↑i : Nat)))) := by
      congr 1
      rw [show ((UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1)) : Std.Usize) : Nat)
            = (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1)).toNat from rfl,
        BitVec.toNat_ofNat]
      have hbound : (↑n : Nat) < 2 ^ Std.UScalarTy.Usize.numBits := by
        have h := UScalar.hmax n
        simpa [Std.UScalarTy.Usize_numBits_eq, Std.UScalarTy.numBits] using h
      have hlt : (↑n : Nat) - 1 < 2 ^ Std.UScalarTy.Usize.numBits := by omega
      rw [Nat.mod_eq_of_lt hlt]
    rw [hi2eq]
    -- reduce `if j = i2` (both branches ok true since is_diagonal = true)
    have h4 : (if j = (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1 - (↑i : Nat)))) then (ok true : Result Bool) else ok true) = ok true := by
      split <;> rfl
    rw [h4, bind_ok]
    -- is_diagonal1 = true, so take the positive cell block
    simp only [if_true]
    -- reduce the two cell binds
    rw [hidx, bind_ok]
    rw [hcell, bind_ok]
    -- reduce the final `j + 1#usize` bind on the RHS
    have hjbound : (↑j : Nat) < 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by
      have h := UScalar.hmax j
      simpa [Std.UScalarTy.Usize_numBits_eq, Std.UScalarTy.numBits] using h
    have hnbound : (↑n : Nat) < 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by
      have h := UScalar.hmax n
      simpa [Std.UScalarTy.Usize_numBits_eq, Std.UScalarTy.numBits] using h
    have hjb : (↑j : Nat) + 1 < 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by omega
    rw [res_add_one j hjb]
    -- resolve the two `if v = 0` conditions
    rw [if_pos (Or.inr hij)]
    by_cases hv : v = 0#i64
    · rw [if_pos hv, bind_ok, if_pos hv]; rfl
    · rw [if_neg hv, bind_ok, if_neg hv]; rfl
  · have h1 : (if i = j then (ok true : Result Bool) else ok false) = ok false := by rw [if_neg hij]
    rw [h1, bind_ok]
    rw [res_n_sub_one n hn1, bind_ok]
    have hi1n : ¬ (((UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1)) : Std.Usize) : Nat) < (i : Nat)) := by
      show ¬ ((BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1)).toNat < (i : Nat))
      rw [BitVec.toNat_ofNat]
      have hbound : (↑n : Nat) < 2 ^ Std.UScalarTy.Usize.numBits := by
        have h := UScalar.hmax n
        simpa [Std.UScalarTy.Usize_numBits_eq, Std.UScalarTy.numBits] using h
      have hlt : (↑n : Nat) - 1 < 2 ^ Std.UScalarTy.Usize.numBits := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    rw [res_sub_val' (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1))) i hi1n, bind_ok]
    have hi2eq : (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits (
          ((UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1)) : Std.Usize) : Nat) - (i : Nat))))
        = (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1 - (↑i : Nat)))) := by
      congr 1
      rw [show ((UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1)) : Std.Usize) : Nat)
            = (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1)).toNat from rfl,
        BitVec.toNat_ofNat]
      have hbound : (↑n : Nat) < 2 ^ Std.UScalarTy.Usize.numBits := by
        have h := UScalar.hmax n
        simpa [Std.UScalarTy.Usize_numBits_eq, Std.UScalarTy.numBits] using h
      have hlt : (↑n : Nat) - 1 < 2 ^ Std.UScalarTy.Usize.numBits := by omega
      rw [Nat.mod_eq_of_lt hlt]
    rw [hi2eq]
    -- is_diagonal = false, so `if j = i2` gives ok true / ok false
    by_cases hji2 : j = (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1 - (↑i : Nat))))
    · -- j = i2: condition true
      rw [if_pos hji2, bind_ok, if_pos rfl, hidx, bind_ok, hcell, bind_ok]
      have hjbound : (↑j : Nat) < 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by
        have h := UScalar.hmax j
        simpa [Std.UScalarTy.Usize_numBits_eq, Std.UScalarTy.numBits] using h
      have hnbound : (↑n : Nat) < 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by
        have h := UScalar.hmax n
        simpa [Std.UScalarTy.Usize_numBits_eq, Std.UScalarTy.numBits] using h
      have hjb : (↑j : Nat) + 1 < 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by omega
      rw [res_add_one j hjb]
      rw [if_pos (Or.inl hji2)]
      by_cases hv : v = 0#i64
      · rw [if_pos hv, bind_ok, if_pos hv]; rfl
      · rw [if_neg hv, bind_ok, if_neg hv]; rfl
    · -- j ≠ i2: condition false
      rw [if_neg hji2, bind_ok, if_neg (by simp), hidx, bind_ok, hcell, bind_ok]
      have hjbound : (↑j : Nat) < 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by
        have h := UScalar.hmax j
        simpa [Std.UScalarTy.Usize_numBits_eq, Std.UScalarTy.numBits] using h
      have hnbound : (↑n : Nat) < 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by
        have h := UScalar.hmax n
        simpa [Std.UScalarTy.Usize_numBits_eq, Std.UScalarTy.numBits] using h
      have hjb : (↑j : Nat) + 1 < 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by omega
      rw [res_add_one j hjb]
      rw [if_neg (show ¬(j = (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1 - (↑i : Nat)))) ∨ (i = j)) by tauto)]
      by_cases hv : v = 0#i64
      · have hc : ¬(((v != 0#i64) = true)) := by simp [hv]
        rw [if_neg hc, if_neg hc, bind_ok]; rfl
      · have hc : (((v != 0#i64) = true)) := by simp [hv]
        rw [if_pos hc, if_pos hc, bind_ok]; rfl

open Aegis.CheckXMatrix in
/-- Characterization of the inner loop (processing one row `i`, columns from `j` up to `n`).
    The accumulated boolean stays `true` iff every cell in that column range satisfies the
    diagonal/anti-diagonal nonzero condition. -/
private theorem inner_sem (grid : Slice (alloc.vec.Vec Std.I64)) (n : Usize)
    (ok1 : Bool) (i : Usize) (hi : (↑i : Nat) < grid.val.length)
    (hin : (↑i : Nat) < (↑n : Nat))
    (hcol : ∀ k : Nat, k < (↑n : Nat) →
      k < (grid.val[↑i]'hi).val.length)
    (j : Usize) :
    check_x_matrix_loop0_loop0 grid n ok1 i j =
      ok (ok1 && ∀ k : Nat, (↑j : Nat) ≤ k → k < (↑n : Nat) →
        (if (↑i : Nat) = k ∨ k = (↑n : Nat) - 1 - (↑i : Nat)
          then entry grid i k ≠ 0 else entry grid i k = 0)) := by
  -- induction on the number of columns remaining
  have key : ∀ m : Nat, ∀ (a : Bool) (j : Usize), ((↑n : Nat) - (↑j : Nat) ≤ m) →
      check_x_matrix_loop0_loop0 grid n a i j =
        ok (a && ∀ k : Nat, (↑j : Nat) ≤ k → k < (↑n : Nat) →
          (if (↑i : Nat) = k ∨ k = (↑n : Nat) - 1 - (↑i : Nat)
            then entry grid i k ≠ 0 else entry grid i k = 0)) := by
    intro m
    induction m with
    | zero =>
      intro a j hj
      -- n - j ≤ 0 means j ≥ n, so no columns; body returns done a
      rw [show check_x_matrix_loop0_loop0 grid n a i j
          = Aeneas.Std.loop (fun (p : Bool × Usize) =>
              check_x_matrix_loop0_loop0.body grid n i p.1 p.2) (a, j) from rfl]
      rw [loop_unfold]
      show _ = ok _
      have hjn : ¬ ((j : Usize) < n) := by
        intro hc
        have : (↑j : Nat) < (↑n : Nat) := hc
        omega
      unfold check_x_matrix_loop0_loop0.body
      simp only [hjn, if_false, Prod.snd]
      rw [bind_ok]
      have hempty : (∀ k : Nat, (↑j : Nat) ≤ k → k < (↑n : Nat) →
          (if (↑i : Nat) = k ∨ k = (↑n : Nat) - 1 - (↑i : Nat)
            then entry grid i k ≠ 0 else entry grid i k = 0)) := by
        intro k hk1 hk2
        omega
      rw [show (decide (∀ k : Nat, (↑j : Nat) ≤ k → k < (↑n : Nat) →
          (if (↑i : Nat) = k ∨ k = (↑n : Nat) - 1 - (↑i : Nat)
            then entry grid i k ≠ 0 else entry grid i k = 0)) = true) from by
              simp only [decide_eq_true_eq]; exact hempty]
      rw [Bool.and_true]
    | succ m ih =>
      intro a j hj
      rw [show check_x_matrix_loop0_loop0 grid n a i j
          = Aeneas.Std.loop (fun (p : Bool × Usize) =>
              check_x_matrix_loop0_loop0.body grid n i p.1 p.2) (a, j) from rfl]
      rw [loop_unfold]
      show _ = ok _
      beta_reduce
      by_cases hjn : ((j : Usize) < n)
      · -- in bounds: process cell j, recurse on j+1
        have hjnNat : (↑j : Nat) < (↑n : Nat) := hjn
        have hjcol : (↑j : Nat) < (grid.val[↑i]'hi).val.length := hcol ↑j hjnNat
        -- the cell value accessed through the indexing chain
        obtain ⟨v, hv_idx, hv_entry⟩ := cell_eq_entry grid i j hi hjcol
        -- the index_usize grid i returns the in-bounds row slice
        have hidx_eq : (Slice.index_usize grid i) = ok (grid.val[↑i]'hi) := by
          have hgi : grid.val[(↑i : Nat)]? = some (grid.val[↑i]'hi) :=
            List.getElem?_eq_getElem hi
          have hgi : grid.val[(↑i : Nat)]? = some (grid.val[↑i]'hi) :=
            List.getElem?_eq_getElem hi
          unfold Slice.index_usize
          rw [show grid[(i : Usize)]? = grid.val[(↑i : Nat)]? from rfl, hgi]
        -- bounds on n and j for the arithmetic lemmas
        have hn1 : 1 ≤ (↑n : Nat) := by omega
        have hin' : (↑i : Nat) ≤ (↑n : Nat) - 1 := by omega
        -- bounds on n and j for the arithmetic lemmas
        have hjbound : (↑j : Nat) < 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by
          have h := UScalar.hmax j
          simpa [Std.UScalarTy.Usize_numBits_eq, Std.UScalarTy.numBits] using h
        have hnbound : (↑n : Nat) < 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by
          have h := UScalar.hmax n
          simpa [Std.UScalarTy.Usize_numBits_eq, Std.UScalarTy.numBits] using h
        have hjb : (↑j : Nat) + 1 < 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by
          omega
        -- compute the boolean ok2 value
        set ok2bool : Bool :=
          (if (j = (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits
              ((↑n : Nat) - 1 - (↑i : Nat)))) ∨ (i = j))
              then (if v = 0#i64 then false else a)
            else (if (v != 0#i64) then false else a)) with hok2def
        -- reduce the body to a clean `ok (cont (ok2bool, idx))` form
        have hbody2 : check_x_matrix_loop0_loop0.body grid n i a j
            = ok (ControlFlow.cont (ok2bool,
                UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑j : Nat) + 1)))) := by
          have hbody := body_value grid n i j a hjnNat hn1 hin'
            (grid.val[↑i]'hi) hidx_eq v hv_idx
          rw [hbody, res_add_one j hjb, bind_ok_monad]
        -- normalize the index UScalar.mk (ofNat (j+1)) to the literal j+1
        have hjk : ((UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑j : Nat) + 1)) : Std.Usize) : Nat) = (↑j : Nat) + 1 := by
          show (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑j : Nat) + 1)).toNat = (↑j : Nat) + 1
          rw [BitVec.toNat_ofNat]
          have hbound2 : (↑j : Nat) + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
            rw [Std.UScalarTy.Usize_numBits_eq]; exact hjb
          rw [Nat.mod_eq_of_lt hbound2]
        -- recurse via ih at j+1
        have hbound : (↑n : Nat) - ((UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits
            ((↑j : Nat) + 1)) : Std.Usize) : Nat) ≤ m := by
          rw [hjk]; omega
        -- the recursive call
        have hrec := ih ok2bool (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑j : Nat) + 1)))
          hbound
        rw [hjk] at hrec
        -- reduce the body bind and the cont match
        rw [hbody2, bind_ok]
        show check_x_matrix_loop0_loop0 grid n ok2bool i
              (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑j : Nat) + 1))) = _
        rw [hrec]
        -- now goal: ok (ok2bool && <range from j+1>) = ok (a && <range from j>)
        congr 1
        -- abbreviation for the predicate over a range starting at a
        set P : Nat → Prop := fun a => ∀ k : Nat, a ≤ k → k < (↑n : Nat) →
          (if (↑i : Nat) = k ∨ k = (↑n : Nat) - 1 - (↑i : Nat)
            then entry grid i k ≠ 0 else entry grid i k = 0) with hPdef
        -- cond at k = ↑j
        set cond_j : Bool := (if (↑i : Nat) = (↑j : Nat) ∨ (↑j : Nat) = (↑n : Nat) - 1 - (↑i : Nat)
            then entry grid i (↑j : Nat) ≠ 0 else entry grid i (↑j : Nat) = 0) with hconddef
        -- P at j splits off k = ↑j
        have hPsplit : P ↑j = (cond_j = true ∧ P ((↑j : Nat) + 1)) := by
          simp only [hPdef, hconddef]
          apply propext
          constructor
          · intro h
            refine ⟨?_, ?_⟩
            · by_cases hcond : (↑i : Nat) = (↑j : Nat) ∨ (↑j : Nat) = (↑n : Nat) - 1 - (↑i : Nat)
              · have := h ↑j (le_refl _) hjnNat
                rw [if_pos hcond] at this
                rw [if_pos hcond]; exact decide_eq_true_eq.mpr this
              · have := h ↑j (le_refl _) hjnNat
                rw [if_neg hcond] at this
                rw [if_neg hcond]; exact decide_eq_true_eq.mpr this
            · intro k hk1 hk2
              exact h k (by omega) hk2
          · rintro ⟨hc, hrest⟩ k hk1 hk2
            rcases Nat.lt_or_ge (↑j : Nat) k with hlt | hge
            · exact hrest k (by omega) hk2
            · have : k = (↑j : Nat) := by omega
              subst this
              by_cases hcond : (↑i : Nat) = (↑j : Nat) ∨ (↑j : Nat) = (↑n : Nat) - 1 - (↑i : Nat)
              · rw [if_pos hcond] at hc
                rw [if_pos hcond]
                exact decide_eq_true_eq.mp hc
              · rw [if_neg hcond] at hc
                rw [if_neg hcond]
                exact decide_eq_true_eq.mp hc
        -- equivalence of the outer condition (in body_value) and cond_j's condition
        have hcond_eq : ((j = (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits
              ((↑n : Nat) - 1 - (↑i : Nat)))) ∨ (i = j))
            ↔ ((↑i : Nat) = (↑j : Nat) ∨ (↑j : Nat) = (↑n : Nat) - 1 - (↑i : Nat))) := by
          constructor
          · rintro (hji2 | hij)
            · -- j = i2; take Nat coercions
              have hthis : (↑j : Nat) = (BitVec.ofNat Std.UScalarTy.Usize.numBits
                  ((↑n : Nat) - 1 - (↑i : Nat))).toNat :=
                congrArg (fun (x : Usize) => (↑x : Nat)) hji2
              have hboundn : (↑n : Nat) < 2 ^ Std.UScalarTy.Usize.numBits := by
                have h := UScalar.hmax n
                simpa [Std.UScalarTy.Usize_numBits_eq, Std.UScalarTy.numBits] using h
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hthis
              exact Or.inr hthis
            · exact Or.inl (congrArg (fun (x : Usize) => (↑x : Nat)) hij)
          · rintro (hij | hjn)
            · -- ↑i = ↑j ⇒ i = j
              refine Or.inr ?_
              apply UScalar.val_eq_imp_iff.mpr
              simpa using hij
            · -- ↑j = n-1-↑i ⇒ j = i2
              refine Or.inl ?_
              apply UScalar.val_eq_imp_iff.mpr
              show (↑j : Nat) = (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑n : Nat) - 1 - (↑i : Nat))).toNat
              have hboundn : (↑n : Nat) < 2 ^ Std.UScalarTy.Usize.numBits := by
                have h := UScalar.hmax n
                simpa [Std.UScalarTy.Usize_numBits_eq, Std.UScalarTy.numBits] using h
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              exact hjn
        -- ok2bool = ok1 && cond_j
        have hok2eq : ok2bool = (a && (cond_j = true)) := by
          rw [hok2def, hconddef]
          by_cases houter : (j = (UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits
              ((↑n : Nat) - 1 - (↑i : Nat)))) ∨ (i = j))
          · -- outer condition true ⇒ cond_j condition true
            rw [if_pos houter]
            have hinner : ((↑i : Nat) = (↑j : Nat) ∨ (↑j : Nat) = (↑n : Nat) - 1 - (↑i : Nat)) :=
              hcond_eq.mp houter
            by_cases hv : v = 0#i64
            · -- v = 0: entry = 0, cond_j condition true ⇒ decide(entry=0)=true, but outer branch gives false if v=0
              have he : entry grid i (↑j : Nat) = 0 := by
                have hve : ((v : Int)) = entry grid i (↑j : Nat) := hv_entry
                rw [hv] at hve
                have h0 : ((0#i64 : Std.I64) : Int) = 0 := rfl
                rw [h0] at hve; omega
              -- ok2bool = if v=0 then false else a = false (since v=0)
              rw [if_pos hv]
              -- cond_j inner condition true, entry=0 ⇒ decide(=0)=true; but outer gives false
              have hcj : (if (↑i : Nat) = (↑j : Nat) ∨ (↑j : Nat) = (↑n : Nat) - 1 - (↑i : Nat)
                  then decide (entry grid i (↑j : Nat) ≠ 0) else decide (entry grid i (↑j : Nat) = 0)) = false := by
                rw [if_pos hinner, decide_eq_false_iff_not]; exact not_not.mpr he
              rw [hcj]; simp
            · -- v ≠ 0: entry ≠ 0, outer branch gives a, cond_j condition true ⇒ decide(≠0)=true
              have he : entry grid i (↑j : Nat) ≠ 0 := by
                intro h; apply hv
                have hve : ((v : Int)) = entry grid i (↑j : Nat) := hv_entry
                rw [h] at hve
                exact IScalar.val_eq_imp v 0#i64 hve
              rw [if_neg hv]
              have hcj : (if (↑i : Nat) = (↑j : Nat) ∨ (↑j : Nat) = (↑n : Nat) - 1 - (↑i : Nat)
                  then decide (entry grid i (↑j : Nat) ≠ 0) else decide (entry grid i (↑j : Nat) = 0)) = true := by
                rw [if_pos hinner, decide_eq_true_eq]; exact he
              rw [hcj]; simp
          · -- outer condition false ⇒ cond_j condition false
            rw [if_neg houter]
            have hinner : ¬ ((↑i : Nat) = (↑j : Nat) ∨ (↑j : Nat) = (↑n : Nat) - 1 - (↑i : Nat)) :=
              fun h => houter (hcond_eq.mpr h)
            by_cases hv : v = 0#i64
            · -- v = 0: outer branch (v!=0)=false ⇒ else a; cond_j condition false ⇒ decide(=0)=true since entry=0
              have he : entry grid i (↑j : Nat) = 0 := by
                have hve : ((v : Int)) = entry grid i (↑j : Nat) := hv_entry
                rw [hv] at hve
                have h0 : ((0#i64 : Std.I64) : Int) = 0 := rfl
                rw [h0] at hve; omega
              have hvne : ((v != 0#i64) = false) := by simp [hv]
              rw [hvne, if_neg (by simp)]
              have hcj : (if (↑i : Nat) = (↑j : Nat) ∨ (↑j : Nat) = (↑n : Nat) - 1 - (↑i : Nat)
                  then decide (entry grid i (↑j : Nat) ≠ 0) else decide (entry grid i (↑j : Nat) = 0)) = true := by
                rw [if_neg hinner, decide_eq_true_eq]; simpa [he]
              rw [hcj]; simp
            · -- v ≠ 0: outer branch (v!=0)=true ⇒ false; cond_j condition false ⇒ decide(≠0)=false
              have he : entry grid i (↑j : Nat) ≠ 0 := by
                intro h; apply hv
                have hve : ((v : Int)) = entry grid i (↑j : Nat) := hv_entry
                rw [h] at hve
                exact IScalar.val_eq_imp v 0#i64 hve
              have hvne : ((v != 0#i64) = true) := by simp [hv]
              rw [hvne, if_pos rfl]
              have hcj : (if (↑i : Nat) = (↑j : Nat) ∨ (↑j : Nat) = (↑n : Nat) - 1 - (↑i : Nat)
                  then decide (entry grid i (↑j : Nat) ≠ 0) else decide (entry grid i (↑j : Nat) = 0)) = false := by
                rw [if_neg hinner, decide_eq_false_iff_not]; exact he
              rw [hcj]; simp
        rw [hok2eq]
        -- split the range predicate at k = ↑j (as a Prop equality)
        have hRprop : (∀ k : Nat, (↑j : Nat) ≤ k → k < (↑n : Nat) →
            (if (↑i : Nat) = k ∨ k = (↑n : Nat) - 1 - (↑i : Nat)
              then entry grid i k ≠ 0 else entry grid i k = 0))
            = ((cond_j = true) ∧ (∀ k : Nat, ((↑j : Nat) + 1) ≤ k → k < (↑n : Nat) →
              (if (↑i : Nat) = k ∨ k = (↑n : Nat) - 1 - (↑i : Nat)
                then entry grid i k ≠ 0 else entry grid i k = 0))) := by
          apply propext
          constructor
          · intro h
            refine ⟨?_, ?_⟩
            · by_cases hcond : (↑i : Nat) = (↑j : Nat) ∨ (↑j : Nat) = (↑n : Nat) - 1 - (↑i : Nat)
              · have := h ↑j (le_refl _) hjnNat
                rw [if_pos hcond] at this
                rw [hconddef, if_pos hcond]; exact decide_eq_true_eq.mpr this
              · have := h ↑j (le_refl _) hjnNat
                rw [if_neg hcond] at this
                rw [hconddef, if_neg hcond]; exact decide_eq_true_eq.mpr this
            · intro k hk1 hk2
              exact h k (by omega) hk2
          · rintro ⟨hc, hrest⟩ k hk1 hk2
            rcases Nat.lt_or_ge (↑j : Nat) k with hlt | hge
            · exact hrest k (by omega) hk2
            · have : k = (↑j : Nat) := by omega
              subst this
              rw [hconddef] at hc
              by_cases hcond : (↑i : Nat) = (↑j : Nat) ∨ (↑j : Nat) = (↑n : Nat) - 1 - (↑i : Nat)
              · rw [if_pos hcond] at hc
                rw [if_pos hcond]
                exact decide_eq_true_eq.mp hc
              · rw [if_neg hcond] at hc
                rw [if_neg hcond]
                exact decide_eq_true_eq.mp hc
        -- lift to the decide equality and finish
        have hRsplit : (decide (∀ k : Nat, (↑j : Nat) ≤ k → k < (↑n : Nat) →
            (if (↑i : Nat) = k ∨ k = (↑n : Nat) - 1 - (↑i : Nat)
              then entry grid i k ≠ 0 else entry grid i k = 0)))
            = (decide ((cond_j = true)) && decide (∀ k : Nat, ((↑j : Nat) + 1) ≤ k → k < (↑n : Nat) →
              (if (↑i : Nat) = k ∨ k = (↑n : Nat) - 1 - (↑i : Nat)
                then entry grid i k ≠ 0 else entry grid i k = 0))) := by
          rw [← Bool.decide_and]
          exact Bool.decide_congr (eq_iff_iff.mp hRprop)
        rw [hRsplit]
        ac_rfl
      · -- out of bounds: same as base case
        have hjnNat : ¬ ((↑j : Nat) < (↑n : Nat)) := fun hc => hjn hc
        have hempty : (∀ k : Nat, (↑j : Nat) ≤ k → k < (↑n : Nat) →
            (if (↑i : Nat) = k ∨ k = (↑n : Nat) - 1 - (↑i : Nat)
              then entry grid i k ≠ 0 else entry grid i k = 0)) := by
          intro k hk1 hk2
          omega
        unfold check_x_matrix_loop0_loop0.body
        simp only [hjn, if_false]
        simp only [bind_ok]
        rw [show (decide (∀ k : Nat, (↑j : Nat) ≤ k → k < (↑n : Nat) →
            (if (↑i : Nat) = k ∨ k = (↑n : Nat) - 1 - (↑i : Nat)
              then entry grid i k ≠ 0 else entry grid i k = 0)) = true) from by
                simp only [decide_eq_true_eq]; exact hempty]
        rw [Bool.and_true]
  exact key ((↑n : Nat) - (↑j : Nat)) ok1 j (le_refl _)

/-- The underlying vector length of row `i` equals the length of its `rowVals`
    list when the row index is in bounds. -/
private theorem rowVals_length (grid : Slice (alloc.vec.Vec Std.I64)) (i : Nat)
    (hi : i < grid.val.length) :
    (grid.val[i]'hi).val.length = (rowVals grid i).length := by
  unfold rowVals
  have hgi : grid.val[i]? = some (grid.val[i]'hi) := List.getElem?_eq_getElem hi
  simp only [hgi, Option.map_some, Option.getD_some]
  rw [List.length_map]

open Aegis.CheckXMatrix in
/-- Characterization of the outer loop (processing all rows). -/
private theorem outer_sem (grid : Slice (alloc.vec.Vec Std.I64)) (n : Usize)
    (ok1 : Bool) (i : Usize) (hn : (↑n : Nat) = grid.val.length)
    (hi : (↑i : Nat) < grid.val.length)
    (hrow : ∀ k : Nat, k < (↑n : Nat) → (rowVals grid k).length = (↑n : Nat)) :
    check_x_matrix_loop0 grid n ok1 i =
      ok (ok1 && ∀ k : Nat, (↑i : Nat) ≤ k → k < (↑n : Nat) →
        (∀ j : Nat, (0 : Nat) ≤ j → j < (↑n : Nat) →
          (if (↑k : Nat) = j ∨ j = (↑n : Nat) - 1 - (↑k : Nat)
            then entry grid k j ≠ 0 else entry grid k j = 0))) := by
  -- induction on the number of rows remaining
  have key : ∀ m : Nat, ∀ (a : Bool) (i : Usize), ((↑n : Nat) - (↑i : Nat) ≤ m) →
      check_x_matrix_loop0 grid n a i =
        ok (a && ∀ k : Nat, (↑i : Nat) ≤ k → k < (↑n : Nat) →
          (∀ j : Nat, (0 : Nat) ≤ j → j < (↑n : Nat) →
            (if (↑k : Nat) = j ∨ j = (↑n : Nat) - 1 - (↑k : Nat)
              then entry grid k j ≠ 0 else entry grid k j = 0))) := by
    intro m
    induction m with
    | zero =>
      intro a i hi
      -- n - i ≤ 0 means i ≥ n, so the outer body returns done a immediately
      have hin : ¬ ((i : Usize) < n) := by
        intro hc
        have : (↑i : Nat) < (↑n : Nat) := hc
        omega
      rw [show check_x_matrix_loop0 grid n a i
          = Aeneas.Std.loop (fun (p : Bool × Usize) =>
              check_x_matrix_loop0.body grid n p.1 p.2) (a, i) from rfl]
      rw [loop_unfold]
      show _ = ok _
      unfold check_x_matrix_loop0.body
      simp only [hin, if_false]
      rw [bind_ok]
      have hempty : (∀ k : Nat, (↑i : Nat) ≤ k → k < (↑n : Nat) →
          (∀ j : Nat, (0 : Nat) ≤ j → j < (↑n : Nat) →
            (if (↑k : Nat) = j ∨ j = (↑n : Nat) - 1 - (↑k : Nat)
              then entry grid k j ≠ 0 else entry grid k j = 0))) := by
        intro k hk1 hk2
        omega
      rw [show (decide (∀ k : Nat, (↑i : Nat) ≤ k → k < (↑n : Nat) →
          (∀ j : Nat, (0 : Nat) ≤ j → j < (↑n : Nat) →
            (if (↑k : Nat) = j ∨ j = (↑n : Nat) - 1 - (↑k : Nat)
              then entry grid k j ≠ 0 else entry grid k j = 0))) = true) from by
              simp only [decide_eq_true_eq]; exact hempty]
      rw [Bool.and_true]
    | succ m ih =>
      intro a i hi
      rw [show check_x_matrix_loop0 grid n a i
          = Aeneas.Std.loop (fun (p : Bool × Usize) =>
              check_x_matrix_loop0.body grid n p.1 p.2) (a, i) from rfl]
      rw [loop_unfold]
      show _ = ok _
      beta_reduce
      by_cases hin : ((i : Usize) < n)
      · -- in bounds: process row i via the inner loop, then recurse on i+1
        have hinNat : (↑i : Nat) < (↑n : Nat) := hin
        have hi_len : (↑i : Nat) < grid.val.length := by rw [← hn]; exact hinNat
        -- row i has length n
        have hrowlen : (grid.val[↑i]'hi_len).val.length = (↑n : Nat) :=
          (rowVals_length grid ↑i hi_len).trans (hrow ↑i hinNat)
        have hcol : ∀ k : Nat, k < (↑n : Nat) →
            k < (grid.val[↑i]'hi_len).val.length := by
          intro k hk; rw [hrowlen]; exact hk
        -- inner_sem at column 0
        have hinner := inner_sem grid n a i hi_len hinNat hcol 0#usize
        -- bounds on n for arithmetic lemmas
        have hn1 : 1 ≤ (↑n : Nat) := by omega
        -- the inner result: a && R(i), where R(i) is the row-i condition
        -- normalize the column-0 start: ↑(0#usize) = 0
        have h0 : ((0#usize : Std.Usize) : Nat) = 0 := by decide
        rw [h0] at hinner
        -- the resolved index value for i+1
        set idx : Std.Usize :=
          UScalar.mk (BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑i : Nat) + 1)) with hidxdef
        have hn_bound : (↑n : Nat) < 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by
          have h := UScalar.hmax n
          simpa [Std.UScalarTy.Usize_numBits_eq, Std.UScalarTy.numBits] using h
        have hi1bound : (↑i : Nat) + 1 < 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by
          omega
        have hi1nNat : (↑idx : Nat) = (↑i : Nat) + 1 := by
          rw [hidxdef]
          show ((BitVec.ofNat Std.UScalarTy.Usize.numBits ((↑i : Nat) + 1)).toNat) = (↑i : Nat) + 1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi1bound]
        have hidxR : (i + 1#usize : Result (Std.Usize)) = ok idx := by
          exact res_add_one i hi1bound
        -- recurse via ih at i+1
        have hbound : (↑n : Nat) - (↑idx : Nat) ≤ m := by
          rw [hi1nNat]; omega
        have hrec := ih (a && (∀ j : Nat, (0:Nat) ≤ j → j < (↑n : Nat) →
            (if (↑i : Nat) = j ∨ j = (↑n : Nat) - 1 - (↑i : Nat)
              then entry grid i j ≠ 0 else entry grid i j = 0)))
          idx hbound
        -- compute the outer body one step
        have hbody : check_x_matrix_loop0.body grid n a i
            = ok (ControlFlow.cont ((a && (∀ j : Nat, (0:Nat) ≤ j → j < (↑n : Nat) →
                (if (↑i : Nat) = j ∨ j = (↑n : Nat) - 1 - (↑i : Nat)
                  then entry grid i j ≠ 0 else entry grid i j = 0))),
                idx)) := by
          unfold check_x_matrix_loop0.body
          simp only [hin, if_true]
          rw [show (check_x_matrix_loop0_loop0 grid n a i 0#usize)
              = ok (a && (∀ j : Nat, (0:Nat) ≤ j → j < (↑n : Nat) →
                (if (↑i : Nat) = j ∨ j = (↑n : Nat) - 1 - (↑i : Nat)
                  then entry grid i j ≠ 0 else entry grid i j = 0))) from hinner, bind_ok]
          rw [hidxR, bind_ok]
        rw [hbody, bind_ok]
        -- now goal: match cont (...) reduces to loop body (a && R(i), idx)
        show check_x_matrix_loop0 grid n (a && (∀ j : Nat, (0:Nat) ≤ j → j < (↑n : Nat) →
                (if (↑i : Nat) = j ∨ j = (↑n : Nat) - 1 - (↑i : Nat)
                  then entry grid i j ≠ 0 else entry grid i j = 0))) idx = _
        rw [hrec]
        -- finish: combine the predicates over the row range
        congr 1
        rw [Bool.and_assoc]
        congr 1
        -- goal: decide R(i) && decide Q = decide P, where P splits at k = i
        rw [← Bool.decide_and]
        congr 1
        apply propext
        constructor
        · intro h
          -- h : R(i) ∧ Q
          intro k hk1 hk2
          rcases Nat.lt_or_ge (↑i : Nat) k with hlt | hge
          · exact h.2 k (by omega) hk2
          · have hkeq : k = (↑i : Nat) := by omega
            subst hkeq
            exact h.1
        · intro h
          refine ⟨?_, ?_⟩
          · exact h ↑i (le_refl _) hinNat
          · intro k hk1 hk2
            have hik : (↑i : Nat) ≤ k := by
              have := hi1nNat; omega
            exact h k hik hk2
      · -- out of bounds: same as base case
        have hinNat : ¬ ((↑i : Nat) < (↑n : Nat)) := fun hc => hin hc
        have hempty : (∀ k : Nat, (↑i : Nat) ≤ k → k < (↑n : Nat) →
            (∀ j : Nat, (0 : Nat) ≤ j → j < (↑n : Nat) →
              (if (↑k : Nat) = j ∨ j = (↑n : Nat) - 1 - (↑k : Nat)
                then entry grid k j ≠ 0 else entry grid k j = 0))) := by
          intro k hk1 hk2
          omega
        unfold check_x_matrix_loop0.body
        simp only [hin, if_false]
        rw [bind_ok]
        rw [show (decide (∀ k : Nat, (↑i : Nat) ≤ k → k < (↑n : Nat) →
            (∀ j : Nat, (0 : Nat) ≤ j → j < (↑n : Nat) →
              (if (↑k : Nat) = j ∨ j = (↑n : Nat) - 1 - (↑k : Nat)
                then entry grid k j ≠ 0 else entry grid k j = 0))) = true) from by
                  simp only [decide_eq_true_eq]; exact hempty]
        rw [Bool.and_true]
  exact key ((↑n : Nat) - (↑i : Nat)) ok1 i (le_refl _)

/-- Whenever check_x_matrix returns a result r, r = true if and only if both of the following hold: (1) for every i with 0 <= i < n, grid[i][i] != 0 and grid[i][n-1-i] != 0; (2) for every i, j with 0 <= i < n and 0 <= j < n, if i != j and i + j != n - 1, then grid[i][j] = 0. Equivalently, r = false exactly when at least one of these two conditions fails.
  Preconditions: Let n = len(grid). The preconditions are: 3 <= n <= 100; for every i with 0 <= i < n, len(grid[i]) = n; and for every i, j with 0 <= i < n and 0 <= j < n, 0 <= grid[i][j] <= 100000. -/
theorem spec_1 (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat)
    (hn : grid.val.length = n) (hn3 : 3 ≤ n) (hn100 : n ≤ 100)
    (hrow : ∀ i, i < n → (rowVals grid i).length = n)
    (hval : ∀ i j, i < n → j < n → 0 ≤ entry grid i j ∧ entry grid i j ≤ 100000) :
    ∀ r, Aegis.CheckXMatrix.check_x_matrix grid = ok r → (r = true ↔ IsXMatrix grid n) := by
  intro r hr
  -- the slice length as a Nat equals n
  have hns : ((Slice.len grid : Std.Usize) : Nat) = n := by rw [Slice.len_val]; exact hn
  have h0lt : (0 : Nat) < (↑(Slice.len grid) : Nat) := by rw [hns]; omega
  -- apply the outer semantics at row 0
  have hout := outer_sem grid (Slice.len grid) true 0#usize
    (by rw [hns]; exact hn.symm) (by simpa using h0lt)
    (fun k hk => by rw [hns] at hk ⊢; exact hrow k hk)
  -- unfold check_x_matrix
  have hcx : Aegis.CheckXMatrix.check_x_matrix grid
      = check_x_matrix_loop0 grid (Slice.len grid) true 0#usize := rfl
  rw [hcx, hout] at hr
  -- the predicate from outer_sem, with ↑0 = 0
  have h00 : ((0#usize : Std.Usize) : Nat) = 0 := by decide
  rw [h00] at hr
  -- rewrite bounds ↑grid.len → n for uniformity
  simp only [hns] at hr
  -- characterize the predicate as IsXMatrix
  set P : Prop := ∀ k : Nat, (0 : Nat) ≤ k → k < n →
      (∀ j : Nat, (0 : Nat) ≤ j → j < n →
        (if (↑k : Nat) = j ∨ j = n - 1 - (↑k : Nat)
          then entry grid k j ≠ 0 else entry grid k j = 0)) with hPdef
  have hiff : (decide P = true) ↔ IsXMatrix grid n := by
    rw [decide_eq_true_eq]
    constructor
    · intro hP
      refine ⟨?_, ?_⟩
      · -- diagonal / anti-diagonal nonzero
        intro k hk
        have hkn : k < n := hk
        have hrowk := hP k (Nat.zero_le k) hkn
        refine ⟨?_, ?_⟩
        · -- diagonal: j = k
          have := hrowk k (Nat.zero_le k) hkn
          rw [if_pos (Or.inl rfl)] at this
          exact this
        · -- anti-diagonal: j = n-1-k
          have hak : n - 1 - k < n := by omega
          have := hrowk (n - 1 - k) (Nat.zero_le _) hak
          rw [if_pos (Or.inr rfl)] at this
          exact this
      · -- off-diagonal zero
        intro i j hi hj hij hsum
        have := hP i (Nat.zero_le i) hi j (Nat.zero_le j) hj
        rw [if_neg ?_] at this
        · exact this
        · rintro (hji | hjk)
          · exact hij hji
          · -- j = n-1-i ⇒ i+j = n-1 ⇒ contradiction with hsum
            exact absurd (by omega : i + j = n - 1) hsum
    · intro hX
      -- hX : IsXMatrix grid n
      rw [IsXMatrix] at hX
      obtain ⟨hdiag, hanti⟩ := hX
      intro k hk0 hkn
      intro j hj0 hjn
      by_cases hcond : (↑k : Nat) = j ∨ j = n - 1 - (↑k : Nat)
      · rw [if_pos hcond]
        rcases hcond with rfl | rfl
        · -- j = k: diagonal
          exact (hdiag k hkn).1
        · -- j = n-1-k: anti-diagonal
          exact (hdiag k hkn).2
      · rw [if_neg hcond]
        -- off-diagonal: entry = 0
        refine hanti k j hkn hjn ?_ ?_
        · -- k ≠ j
          rintro rfl
          exact hcond (Or.inl rfl)
        · -- k + j ≠ n - 1
          intro hsum
          apply hcond
          right
          omega
  -- combine: r = true ↔ decide P = true ↔ IsXMatrix
  have hre : r = (true && decide P) := by
    have h := hr.symm
    rw [Result.ok.injEq] at h
    exact h
  have hriff : (r = true) ↔ decide P = true := by
    rw [hre, Bool.and_eq_true]
    simp
  rw [hriff, hiff]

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
  sorry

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

/-- Length of the filter of `List.range n` by the predicate "`i = a ∨ i = b`",
    when both `a` and `b` are below `n`. -/
private theorem filter_range_eq_length {n a b : Nat} (ha : a < n) (hb : b < n) :
    ((List.range n).filter (fun i => i = a ∨ i = b)).length
      = if a = b then 1 else 2 := by
  set l := (List.range n).filter (fun i => i = a ∨ i = b) with hl
  have hnodup : l.Nodup := by
    rw [hl]
    exact (List.nodup_range).filter _
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnodup
  have hset : l.toFinset = {a, b} := by
    ext x
    simp only [hl, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_insert,
      Finset.mem_singleton, decide_eq_true_eq]
    constructor
    · rintro ⟨hx, hor⟩
      exact hor
    · rintro (rfl | rfl)
      · exact ⟨ha, Or.inl rfl⟩
      · exact ⟨hb, Or.inr rfl⟩
  rw [← hcard, hset]
  by_cases hab : a = b
  · subst hab
    simp
  · rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    simp [hab]

/-- Whenever check_x_matrix returns true, for every column index j with 0 <= j < n, the number of rows i with 0 <= i < n and grid[i][j] != 0 is 1 if j = n - 1 - j, and is 2 otherwise.
  Preconditions: Let n = len(grid). The preconditions are: 3 <= n <= 100; for every i with 0 <= i < n, len(grid[i]) = n; and for every i, j with 0 <= i < n and 0 <= j < n, 0 <= grid[i][j] <= 100000. -/
theorem spec_5 (grid : Slice (alloc.vec.Vec Std.I64)) (n : Nat)
    (hn : grid.val.length = n) (hn3 : 3 ≤ n) (hn100 : n ≤ 100)
    (hrow : ∀ i, i < n → (rowVals grid i).length = n)
    (hval : ∀ i j, i < n → j < n → 0 ≤ entry grid i j ∧ entry grid i j ≤ 100000) :
    ∀ r, Aegis.CheckXMatrix.check_x_matrix grid = ok r → r = true →
      ∀ j, j < n → colNonzero grid n j = if j = n - 1 - j then 1 else 2 := by
  intro r hr hrtrue j hj
  -- Get the X-matrix property from spec_1
  have hX : IsXMatrix grid n := (spec_1 grid n hn hn3 hn100 hrow hval r hr).mp hrtrue
  obtain ⟨hdiag, hanti⟩ := hX
  -- Characterization of nonzero entries in column j
  have hchar : ∀ i, i < n → (entry grid i j ≠ 0 ↔ (i = j ∨ i = n - 1 - j)) := by
    intro i hi
    constructor
    · intro hne
      by_contra hcon
      push_neg at hcon
      obtain ⟨hij, hinj⟩ := hcon
      -- i ≠ j and i ≠ n-1-j, so i + j ≠ n - 1
      have hsum : i + j ≠ n - 1 := by
        intro hs
        apply hinj
        omega
      exact hne (hanti i j hi hj hij hsum)
    · rintro (rfl | rfl)
      · exact (hdiag i hj).1
      · -- i = n - 1 - j; use anti-diagonal at row n-1-j
        have hi' : n - 1 - j < n := by omega
        have hd := (hdiag (n - 1 - j) hi').2
        -- entry grid (n-1-j) (n-1-(n-1-j)) ≠ 0, and n-1-(n-1-j) = j
        have hidx : n - 1 - (n - 1 - j) = j := by omega
        rw [hidx] at hd
        exact hd
  -- Rewrite the filter predicate
  have hfilter : colNonzero grid n j
      = ((List.range n).filter (fun i => i = j ∨ i = n - 1 - j)).length := by
    unfold colNonzero
    congr 1
    apply List.filter_congr
    intro i hi
    have hin : i < n := List.mem_range.mp hi
    rw [show (entry grid i j != 0) = decide (entry grid i j ≠ 0) from rfl,
      decide_eq_decide]
    exact hchar i hin
  rw [hfilter]
  -- Compute the length
  exact filter_range_eq_length hj (by omega)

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
