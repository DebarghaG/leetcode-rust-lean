import Aegis.CanPlaceFlowers.Code.Funs

/-
Proof of `spec_7` (can-place-flowers).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CanPlaceFlowers.Code.Loop

/-!
# Auxiliary unfolding lemmas for `can_place_flowers_loop`

These lemmas provide a clean one-step unfolding equation for the placement loop,
used to compute its value on concrete inputs.
-/

open Aeneas Aeneas.Std Result
open Aegis.CanPlaceFlowers

namespace Aegis.CanPlaceFlowers.Proof

/-- One-step unfolding of the placement loop. -/
theorem loop_step (flowerbed : Slice Std.I64) (len : Std.Usize) (planted : Std.I64)
    (i : Std.Usize) (prev : Std.I64) :
    can_place_flowers_loop flowerbed len planted i prev =
      (do let r ← can_place_flowers_loop.body flowerbed len planted i prev
          match r with
            | ControlFlow.cont (p, ii, pr) =>
                can_place_flowers_loop flowerbed len p ii pr
            | ControlFlow.done z => ok z) := by
  conv_lhs => rw [can_place_flowers_loop, Aeneas.Std.loop]
  simp only [can_place_flowers_loop]
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done z => rfl

/-- When the flowerbed has length 1, the slice length is `1`. -/
theorem len_eq_one (flowerbed : Slice Std.I64) (h : flowerbed.val.length = 1) :
    Aeneas.Std.Slice.len flowerbed = (1#usize : Std.Usize) := by
  unfold Aeneas.Std.Slice.len Usize.ofNatCore UScalar.ofNatCore
  simp only [h]
  rfl

/-- Reading index 0 of the slice returns the first element. -/
theorem index_usize_zero (flowerbed : Slice Std.I64)
    (h : (0:ℕ) < flowerbed.val.length) :
    Aeneas.Std.Slice.index_usize flowerbed (0#usize) =
      Result.ok (flowerbed.val[0]'h) := by
  unfold Aeneas.Std.Slice.index_usize
  have hb : flowerbed[(0#usize : Std.Usize)]? = some (flowerbed.val[0]'h) := by
    have e1 : flowerbed[(0#usize : Std.Usize)]? = (flowerbed.val)[0]? := rfl
    rw [e1]
    exact ((some_getElem_eq_getElem?_iff (c := flowerbed.val) (i := (0:ℕ)) h).mpr trivial).symm
  rw [hb]

/-- The monadic addition `0 + 1` in the Result monad for `I64` equals `ok 1`. -/
theorem add_zero_one_i64 :
    (0#i64 + 1#i64 : Result Std.I64) = Result.ok (1#i64) := by
  unfold Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalar.add
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.IScalar.check_bounds
  norm_num

/-- The monadic addition `0 + 1` in the Result monad equals `ok 1`. -/
theorem add_zero_one :
    (0#usize + 1#usize : Result Std.Usize) = Result.ok (1#usize) := by
  unfold Aeneas.Std.instHAddUScalarResult Aeneas.Std.UScalar.add
    Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.check_bounds
  norm_num
  rcases (System.Platform.getNumBits ()).2 with h32 | h64
  · simp only [show System.Platform.numBits = (32 : ℕ) from by exact h32]
    rw [dif_neg (by norm_num)]
  · simp only [show System.Platform.numBits = (64 : ℕ) from by exact h64]
    rw [dif_neg (by norm_num)]

/-- The loop body at state `(planted=0, i=0, prev=0)` on a length-1 flowerbed. -/
theorem body_value (flowerbed : Slice Std.I64) (h : flowerbed.val.length = 1) :
    can_place_flowers_loop.body flowerbed (1#usize) (0#i64) (0#usize) (0#i64) =
      Result.ok (ControlFlow.cont
        (if flowerbed.val[0]'(by omega : (0:ℕ) < flowerbed.val.length) = 0#i64
          then ((1#i64, 1#usize, 1#i64) : Std.I64 × Std.Usize × Std.I64)
          else ((0#i64, 1#usize, flowerbed.val[0]'(by omega)) : Std.I64 × Std.Usize × Std.I64))) := by
  have hpos : (0:ℕ) < flowerbed.val.length := by omega
  set cur := flowerbed.val[0]'hpos with hcur
  have hidx : Aeneas.Std.Slice.index_usize flowerbed (0#usize) = Result.ok cur :=
    index_usize_zero flowerbed hpos
  unfold can_place_flowers_loop.body
  rw [hidx]
  rw [if_pos (show (0#usize : Std.Usize) < 1#usize by decide)]
  rw [add_zero_one]
  rw [Std.pure_bind cur]
  rw [Std.pure_bind (1#usize)]
  rw [if_neg (show ¬ ((1#usize : Std.Usize) < 1#usize) by decide)]
  rw [Std.pure_bind (0#i64)]
  rw [if_pos rfl]
  rcases eq_or_ne cur (0#i64) with hc | hc
  · -- cur = 0: inner if cur=0 true, then if 0=0 true, then planted2 ← 0+1
    rw [if_pos hc, if_pos rfl, add_zero_one_i64]
    rw [Std.pure_bind (1#i64)]
    rw [Std.pure_bind ((1#i64, 1#i64) : Std.I64 × Std.I64)]
    rw [if_pos hc]
    rfl
  · -- cur ≠ 0: if cur=0 false
    rw [if_neg hc]
    rw [Std.pure_bind ((0#i64, cur) : Std.I64 × Std.I64)]
    rw [if_neg hc]
    rfl

/-- The value of the full loop on a length-1 flowerbed. -/
theorem loop_value (flowerbed : Slice Std.I64) (h : flowerbed.val.length = 1) :
    can_place_flowers_loop flowerbed (1#usize) (0#i64) (0#usize) (0#i64) =
      Result.ok (if flowerbed.val[0]'(by omega : (0:ℕ) < flowerbed.val.length) = 0#i64
          then (1#i64) else (0#i64)) := by
  have hpos : (0:ℕ) < flowerbed.val.length := by omega
  set cur := flowerbed.val[0]'hpos with hcur
  rw [loop_step]
  rw [body_value flowerbed h]
  -- the match on cont (X); feed second iteration
  rcases eq_or_ne cur (0#i64) with hc | hc
  · rw [if_pos hc]
    rw [Std.pure_bind]
    show can_place_flowers_loop flowerbed (1#usize) (1#i64) (1#usize) (1#i64) = _
    rw [loop_step]
    unfold can_place_flowers_loop.body
    rw [if_neg (show ¬ ((1#usize : Std.Usize) < 1#usize) by decide)]
    rw [if_pos hc]
    rw [Std.pure_bind]
  · rw [if_neg hc]
    rw [Std.pure_bind]
    show can_place_flowers_loop flowerbed (1#usize) (0#i64) (1#usize) cur = _
    rw [loop_step]
    unfold can_place_flowers_loop.body
    rw [if_neg (show ¬ ((1#usize : Std.Usize) < 1#usize) by decide)]
    rw [if_neg hc]
    rw [Std.pure_bind]

end Aegis.CanPlaceFlowers.Proof

end -- Aegis.CanPlaceFlowers.Code.Loop

/-!
# Specifications of `Aegis.CanPlaceFlowers.can_place_flowers`

LeetCode problem `can-place-flowers`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
  open Aegis.CanPlaceFlowers

  set_option autoImplicit false

  namespace AegisSpec.CanPlaceFlowers

  def plot (bed : List Std.I64) (i : ℕ) : ℤ := ((bed[i]?).map (fun x => x.val)).getD 0

  def plotZ (bed : List Std.I64) (i : ℤ) : ℤ := plot bed i.toNat

  def IsBinary (bed : List Std.I64) : Prop :=
    ∀ i, i < bed.length → plot bed i = 0 ∨ plot bed i = 1

  def NoAdjacentOnes (bed : List Std.I64) : Prop :=
    ∀ i, i + 1 < bed.length → ¬ (plot bed i = 1 ∧ plot bed (i + 1) = 1)

  def Feasible (bed : List Std.I64) (n : ℤ) : Prop :=
    ∃ S : Finset ℤ,
      (∀ i ∈ S, 0 ≤ i ∧ i < (bed.length : ℤ) ∧ plotZ bed i = 0) ∧
      (S.card : ℤ) = n ∧
      (∀ i ∈ S, ∀ j : ℤ, |j - i| = 1 → j ∉ S) ∧
      (∀ i ∈ S, (0 < i → plotZ bed (i - 1) = 0) ∧
        (i + 1 < (bed.length : ℤ) → plotZ bed (i + 1) = 0))

  def zeroCount (bed : List Std.I64) : ℕ :=
    (List.range bed.length).countP (fun i => decide (plot bed i = 0))

  def zeroRunLen (bed : List Std.I64) (s : ℕ) : ℕ :=
    ((bed.drop s).takeWhile (fun x => decide (x.val = 0))).length

  def capAt (bed : List Std.I64) (s : ℕ) : ℕ :=
    if s = 0 ∧ s + zeroRunLen bed s = bed.length then (zeroRunLen bed s + 1) / 2
    else if s = 0 ∨ s + zeroRunLen bed s = bed.length then zeroRunLen bed s / 2
    else (zeroRunLen bed s - 1) / 2

  def capacity (bed : List Std.I64) : ℕ :=
    (((List.range bed.length).filter
        (fun s => decide (plot bed s = 0 ∧ (s = 0 ∨ plot bed (s - 1) = 1)))).map
      (capAt bed)).sum

  theorem slice_val_length {α : Type} (s : Slice α) : s.val.length = s.leng :=
    Aeneas.Data.ListN.ListN_length s.list

  def revSlice (flowerbed : Slice Std.I64) : Slice Std.I64 :=
    ⟨flowerbed.val.reverse.length, Aeneas.Data.ListN.ListN.fromList flowerbed.val.reverse, by
      simpa [List.length_reverse, slice_val_length] using flowerbed.bound⟩

  /-- Whenever the function returns a result r, r = true if and only if there exists a set S of integers such that (1) for every i in S, 0 <= i < L and flowerbed[i] = 0; (2) S has exactly n elements; (3) for every i in S and every integer j with |j - i| = 1, j is not in S; and (4) for every i in S, if i > 0 then flowerbed[i-1] = 0, and if i+1 < L then flowerbed[i+1] = 0. Equivalently, r is true exactly when n flowers can be placed in empty plots so that no two placed flowers are adjacent and no placed flower is adjacent to an already existing flower.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); and 0 <= n <= L, with n interpreted as a natural number. -/
  theorem spec_1 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ)) :
      ∀ r, can_place_flowers flowerbed n = ok r → (r = true ↔ Feasible flowerbed.val n.val) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ)), ∀ r, can_place_flowers flowerbed n = ok r → (r = true ↔ Feasible flowerbed.val n.val)) := by
    sorry

  /-- For every input satisfying the preconditions, the function returns a result r (a Boolean); it does not fail, panic, overflow, or access an index out of bounds.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); and 0 <= n <= L, with n interpreted as a natural number. -/
  theorem spec_2 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ)) :
      ∃ r : Bool, can_place_flowers flowerbed n = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ)), ∃ r : Bool, can_place_flowers flowerbed n = ok r) := by
    sorry

  /-- Whenever the function returns a result r, r = true. Equivalently, with zero new flowers the answer is always true.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); 0 <= n <= L; and n = 0. -/
  theorem spec_3 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ))
      (hn : n.val = 0) :
      ∀ r, can_place_flowers flowerbed n = ok r → r = true := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ))
        (hn : n.val = 0), ∀ r, can_place_flowers flowerbed n = ok r → r = true) := by
    sorry

  /-- Whenever the function returns a result r, r = true if and only if there exists an index i such that 0 <= i < L, flowerbed[i] = 0, (i = 0 or flowerbed[i-1] = 0), and (i+1 = L or flowerbed[i+1] = 0). That is, r is true exactly when some empty plot has no adjacent existing flower.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); 0 <= n <= L; and n = 1. -/
  theorem spec_4 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ))
      (hn : n.val = 1) :
      ∀ r, can_place_flowers flowerbed n = ok r →
        (r = true ↔ ∃ i : ℤ,
          0 ≤ i ∧ i < (flowerbed.val.length : ℤ) ∧ plotZ flowerbed.val i = 0 ∧
            (i = 0 ∨ plotZ flowerbed.val (i - 1) = 0) ∧
            (i + 1 = (flowerbed.val.length : ℤ) ∨ plotZ flowerbed.val (i + 1) = 0)) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ))
        (hn : n.val = 1), ∀ r, can_place_flowers flowerbed n = ok r →
          (r = true ↔ ∃ i : ℤ,
            0 ≤ i ∧ i < (flowerbed.val.length : ℤ) ∧ plotZ flowerbed.val i = 0 ∧
              (i = 0 ∨ plotZ flowerbed.val (i - 1) = 0) ∧
              (i + 1 = (flowerbed.val.length : ℤ) ∨ plotZ flowerbed.val (i + 1) = 0))) := by
    sorry

  /-- Whenever the function returns a result r, r = true if and only if L = 1 and flowerbed[0] = 0.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); 0 <= n <= L; and n = L. -/
  theorem spec_5 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ))
      (hn : n.val = (flowerbed.val.length : ℤ)) :
      ∀ r, can_place_flowers flowerbed n = ok r →
        (r = true ↔ flowerbed.val.length = 1 ∧ plot flowerbed.val 0 = 0) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ))
        (hn : n.val = (flowerbed.val.length : ℤ)), ∀ r, can_place_flowers flowerbed n = ok r →
          (r = true ↔ flowerbed.val.length = 1 ∧ plot flowerbed.val 0 = 0)) := by
    sorry

  /-- Whenever the function returns a result r, r = true if and only if n <= (L+1)//2, where // denotes integer division rounding down.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); 0 <= n <= L; and for every i with 0 <= i < L, flowerbed[i] = 0. -/
  theorem spec_6 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ))
      (hzero : ∀ i, i < flowerbed.val.length → plot flowerbed.val i = 0) :
      ∀ r, can_place_flowers flowerbed n = ok r →
        (r = true ↔ n.val ≤ (((flowerbed.val.length + 1) / 2 : ℕ) : ℤ)) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ))
        (hzero : ∀ i, i < flowerbed.val.length → plot flowerbed.val i = 0), ∀ r, can_place_flowers flowerbed n = ok r →
          (r = true ↔ n.val ≤ (((flowerbed.val.length + 1) / 2 : ℕ) : ℤ))) := by
    sorry

  /-- Whenever the function returns a result r, r = true if and only if (n = 0) or (n = 1 and flowerbed[0] = 0).
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); 0 <= n <= L; and L = 1. -/
  theorem spec_7 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ))
      (hlen : flowerbed.val.length = 1) :
      ∀ r, can_place_flowers flowerbed n = ok r →
        (r = true ↔ n.val = 0 ∨ (n.val = 1 ∧ plot flowerbed.val 0 = 0)) := by
    intro r hr
    have hpos : (0:ℕ) < flowerbed.val.length := by omega
    -- Compute the value of the loop.
    have hloop : can_place_flowers_loop flowerbed (Aeneas.Std.Slice.len flowerbed)
        (0#i64) (0#usize) (0#i64) =
        Result.ok (if flowerbed.val[0]'hpos = 0#i64 then (1#i64) else (0#i64)) := by
      rw [Proof.len_eq_one flowerbed hlen]
      exact Proof.loop_value flowerbed hlen
    -- Relate plot at index 0 to the first element being 0.
    have hget : flowerbed.val[0]? = some (flowerbed.val[0]'hpos) :=
      List.getElem?_eq_getElem hpos
    have hplotval : plot flowerbed.val 0 = (flowerbed.val[0]'hpos).val := by
      unfold plot
      rw [hget]
      rfl
    have hplot : (plot flowerbed.val 0 = 0) ↔ (flowerbed.val[0]'hpos = 0#i64) := by
      rw [hplotval]
      constructor
      · intro h
        have : (flowerbed.val[0]'hpos).val = (0#i64).val := by rw [h]; rfl
        exact IScalar.val_eq_imp _ _ this
      · intro h
        rw [h]; rfl
    -- Unfold the main function and rewrite the loop value.
    unfold can_place_flowers at hr
    dsimp only at hr
    rw [hloop] at hr
    -- Reduce the bind over `ok`.
    rw [Std.pure_bind (if flowerbed.val[0]'hpos = 0#i64 then (1#i64) else (0#i64))] at hr
    -- Now hr : (if X >= n then ok true else ok false) = ok r, an equality of `ok` constructors.
    set cur := flowerbed.val[0]'hpos with hcur
    -- A helper: from `ok b = ok r` conclude `r = b`.
    have hinj : ∀ b : Bool, (ok b : Result Bool) = ok r → r = b := by
      intro b hb
      cases b <;> cases r <;> simp_all
    -- case split on n.val (0 or 1, since 0 <= n.val <= length = 1)
    have hnval : n.val = 0 ∨ n.val = 1 := by omega
    rcases hnval with hn0' | hn1'
    · -- n.val = 0: result is always true, so r = true.
      have hn0eq : n = 0#i64 := IScalar.val_eq_imp n (0#i64) (by rw [hn0']; rfl)
      rw [hn0eq] at hr
      have hrtrue : r = true := by
        rcases eq_or_ne cur (0#i64) with hc | hc
        · -- inner if true: X = 1, 1 ≥ 0
          rw [if_pos hc, if_pos (show ((1#i64 : Std.I64) ≥ 0#i64) by decide)] at hr
          exact hinj _ hr
        · -- inner if false: X = 0, 0 ≥ 0
          rw [if_neg hc, if_pos (show ((0#i64 : Std.I64) ≥ 0#i64) by decide)] at hr
          exact hinj _ hr
      rw [hrtrue]
      constructor
      · intro _; exact Or.inl hn0'
      · intro _; rfl
    · -- n.val = 1
      have hn1eq : n = 1#i64 := IScalar.val_eq_imp n (1#i64) (by rw [hn1']; rfl)
      rw [hn1eq] at hr
      constructor
      · intro hrue
        rcases eq_or_ne cur (0#i64) with hc | hc
        · -- cur = 0: X = 1 ≥ 1, result true; consistent
          rw [if_pos hc, if_pos (show ((1#i64 : Std.I64) ≥ 1#i64) by decide)] at hr
          have := hinj _ hr
          exact Or.inr ⟨hn1', hplot.mpr hc⟩
        · -- cur ≠ 0: X = 0, 0 ≥ 1 false, so result false; contradicts hrue = true
          rw [if_neg hc, if_neg (show ¬ ((0#i64 : Std.I64) ≥ 1#i64) by decide)] at hr
          have hrb : r = false := hinj _ hr
          rw [hrb] at hrue
          exact absurd hrue (by decide)
      · intro hrue
        have hc : cur = 0#i64 := by
          rcases hrue with h | h
          · exact absurd h (by rw [hn1']; decide)
          · exact hplot.mp h.2
        rw [if_pos hc, if_pos (show ((1#i64 : Std.I64) ≥ 1#i64) by decide)] at hr
        exact hinj _ hr

  theorem spec_7_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ))
        (hlen : flowerbed.val.length = 1), ∀ r, can_place_flowers flowerbed n = ok r →
          (r = true ↔ n.val = 0 ∨ (n.val = 1 ∧ plot flowerbed.val 0 = 0))) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then n <= Z, where Z is the number of indices i with 0 <= i < L and flowerbed[i] = 0.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); and 0 <= n <= L. -/
  theorem spec_8 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ)) :
      ∀ r, can_place_flowers flowerbed n = ok r → r = true →
        n.val ≤ (zeroCount flowerbed.val : ℤ) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ)), ∀ r, can_place_flowers flowerbed n = ok r → r = true →
          n.val ≤ (zeroCount flowerbed.val : ℤ)) := by
    sorry

  /-- Whenever the function returns a result r, r = true if and only if n = 0.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); 0 <= n <= L; and for every i with 0 <= i < L, if flowerbed[i] = 0 then either (i > 0 and flowerbed[i-1] = 1) or (i+1 < L and flowerbed[i+1] = 1). -/
  theorem spec_9 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ))
      (hsat : ∀ i, i < flowerbed.val.length → plot flowerbed.val i = 0 →
        (0 < i ∧ plot flowerbed.val (i - 1) = 1) ∨
          (i + 1 < flowerbed.val.length ∧ plot flowerbed.val (i + 1) = 1)) :
      ∀ r, can_place_flowers flowerbed n = ok r → (r = true ↔ n.val = 0) := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ))
        (hsat : ∀ i, i < flowerbed.val.length → plot flowerbed.val i = 0 →
          (0 < i ∧ plot flowerbed.val (i - 1) = 1) ∨
            (i + 1 < flowerbed.val.length ∧ plot flowerbed.val (i + 1) = 1)), ∀ r, can_place_flowers flowerbed n = ok r → (r = true ↔ n.val = 0)) := by
    sorry

  /-- Consider two invocations of the function on the same flowerbed, one with n1 and one with n2. Whenever both invocations return results r1 and r2, if r2 = true then r1 = true. Equivalently, feasibility is downward monotone in the requested number of flowers.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); and let n1 and n2 be integers with 0 <= n1 <= n2 <= L. -/
  theorem spec_10 (flowerbed : Slice Std.I64) (n1 n2 : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn1 : 0 ≤ n1.val)
      (hle : n1.val ≤ n2.val)
      (hn2 : n2.val ≤ (flowerbed.val.length : ℤ)) :
      ∀ r1 r2, can_place_flowers flowerbed n1 = ok r1 →
        can_place_flowers flowerbed n2 = ok r2 → r2 = true → r1 = true := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n1 n2 : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn1 : 0 ≤ n1.val)
        (hle : n1.val ≤ n2.val)
        (hn2 : n2.val ≤ (flowerbed.val.length : ℤ)), ∀ r1 r2, can_place_flowers flowerbed n1 = ok r1 →
          can_place_flowers flowerbed n2 = ok r2 → r2 = true → r1 = true) := by
    sorry

  /-- Whenever the invocation on G with n returns true and the invocation on F with n returns a result rF, rF = true. In other words, adding existing flowers, changing some 0s to 1s while preserving the no-adjacent-flowers rule, cannot make a placement possible that was not possible with fewer existing flowers.
    Preconditions: Let F = flowerbed and L = len(F). Assume: 1 <= L; for every i with 0 <= i < L, F[i] is either 0 or 1; for every i with 0 <= i < L-1, not (F[i] = 1 and F[i+1] = 1). Let G be another slice of i64 of length L satisfying: for every i with 0 <= i < L, G[i] is 0 or 1; for every i with 0 <= i < L-1, not (G[i] = 1 and G[i+1] = 1); and for every i with 0 <= i < L, F[i] = 1 implies G[i] = 1. Assume 0 <= n <= L. -/
  theorem spec_11 (F G : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ F.val.length)
      (hFbin : IsBinary F.val)
      (hFno : NoAdjacentOnes F.val)
      (hGlen : G.val.length = F.val.length)
      (hGbin : IsBinary G.val)
      (hGno : NoAdjacentOnes G.val)
      (hmono : ∀ i, i < F.val.length → plot F.val i = 1 → plot G.val i = 1)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (F.val.length : ℤ)) :
      ∀ rF, can_place_flowers G n = ok true → can_place_flowers F n = ok rF → rF = true := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (F G : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ F.val.length)
        (hFbin : IsBinary F.val)
        (hFno : NoAdjacentOnes F.val)
        (hGlen : G.val.length = F.val.length)
        (hGbin : IsBinary G.val)
        (hGno : NoAdjacentOnes G.val)
        (hmono : ∀ i, i < F.val.length → plot F.val i = 1 → plot G.val i = 1)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (F.val.length : ℤ)), ∀ rF, can_place_flowers G n = ok true → can_place_flowers F n = ok rF → rF = true) := by
    sorry

  /-- Let rev be the slice of length L defined by rev[i] = flowerbed[L-1-i] for every 0 <= i < L. Whenever the invocation on flowerbed with n and the invocation on rev with n return results r and r_rev, r = r_rev.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); and 0 <= n <= L. -/
  theorem spec_12 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ)) :
      ∀ r r_rev, can_place_flowers flowerbed n = ok r →
        can_place_flowers (revSlice flowerbed) n = ok r_rev → r = r_rev := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ)), ∀ r r_rev, can_place_flowers flowerbed n = ok r →
          can_place_flowers (revSlice flowerbed) n = ok r_rev → r = r_rev) := by
    sorry

  /-- Whenever the invocation with n returns true, there exists an index i such that 0 <= i < L, flowerbed[i] = 0, (i = 0 or flowerbed[i-1] = 0), (i+1 = L or flowerbed[i+1] = 0), and the invocation on the same flowerbed with n-1 returns true. Thus a true answer for n witnesses one safe plot whose planting reduces the problem to a true answer for n-1.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); and 1 <= n <= L. -/
  theorem spec_13 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 1 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ)) :
      can_place_flowers flowerbed n = ok true →
        ∃ (i : ℤ) (n' : Std.I64),
          0 ≤ i ∧ i < (flowerbed.val.length : ℤ) ∧ plotZ flowerbed.val i = 0 ∧
            (i = 0 ∨ plotZ flowerbed.val (i - 1) = 0) ∧
            (i + 1 = (flowerbed.val.length : ℤ) ∨ plotZ flowerbed.val (i + 1) = 0) ∧
            n'.val = n.val - 1 ∧
            can_place_flowers flowerbed n' = ok true := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 1 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ)), can_place_flowers flowerbed n = ok true →
          ∃ (i : ℤ) (n' : Std.I64),
            0 ≤ i ∧ i < (flowerbed.val.length : ℤ) ∧ plotZ flowerbed.val i = 0 ∧
              (i = 0 ∨ plotZ flowerbed.val (i - 1) = 0) ∧
              (i + 1 = (flowerbed.val.length : ℤ) ∨ plotZ flowerbed.val (i + 1) = 0) ∧
              n'.val = n.val - 1 ∧
              can_place_flowers flowerbed n' = ok true) := by
    sorry

  /-- Let C be defined as follows. Consider every maximal interval [s,e] of indices such that flowerbed[i] = 0 for all s <= i <= e, s = 0 or flowerbed[s-1] = 1, and e = L-1 or flowerbed[e+1] = 1. For such an interval let m = e-s+1 and assign capacity c = (m+1)//2 if s = 0 and e = L-1; c = m//2 if exactly one of s = 0 and e = L-1 holds; and c = (m-1)//2 if s > 0 and e < L-1. Let C be the sum of c over all such intervals, with C = 0 if there are no zero intervals. Whenever the function returns a result r, r = true if and only if n <= C. Here // denotes integer division rounding down.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); and 0 <= n <= L. -/
  theorem spec_14 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ)) :
      ∀ r, can_place_flowers flowerbed n = ok r →
        (r = true ↔ n.val ≤ (capacity flowerbed.val : ℤ)) := by
    sorry

  theorem spec_14_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ)), ∀ r, can_place_flowers flowerbed n = ok r →
          (r = true ↔ n.val ≤ (capacity flowerbed.val : ℤ))) := by
    sorry

  end AegisSpec.CanPlaceFlowers
