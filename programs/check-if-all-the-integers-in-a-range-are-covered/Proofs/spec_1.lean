import Aegis.IsCovered.Code.Funs
import Aeneas

/-
Proof of `spec_1` (check-if-all-the-integers-in-a-range-are-covered).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsCoveredCorrect

/-!
# Correctness helpers for `is_covered`

These lemmas establish the semantics of the generated loops in
`Aegis.IsCovered.is_covered`, used to prove the specification in `Specs.lean`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.IsCovered

namespace Aegis.IsCoveredCorrect

/-- `slice_getElem?_pos`: in-bounds indexing of a slice via `?` returns `some`. -/
theorem slice_getElem?_pos {T : Type} (s : Slice T) (i : Usize) (h : i < s.val.length) :
    s[i]? = some (s[i]) := by
  show s.val[(i:Nat)]? = some (s.val[(i:Nat)])
  exact List.getElem?_eq_getElem h

/-- `slice_index_usize_ok`: in-bounds `index_usize` succeeds. -/
theorem slice_index_usize_ok {T : Type} (s : Slice T) (i : Usize) (h : i < s.val.length) :
    s.index_usize i = ok (s.val[i]) := by
  unfold Slice.index_usize
  rw [slice_getElem?_pos s i h]
  rfl

/-- `vec_index_ok`: in-bounds vector index via the `SliceIndexUsizeSlice` instance succeeds. -/
theorem vec_index_ok {T : Type} (row : alloc.vec.Vec T) (i : Usize) (h : i < row.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) row i = ok (row.val[i]) := by
  show row.slice.index_usize i = ok (row.val[i])
  exact slice_index_usize_ok row.slice i h

/-- Continuation knucleus for loop unfolding. -/
def contK {α β : Type} (F : α → Result (ControlFlow α β)) : ControlFlow α β → Result β :=
  fun r => match r with | cont x => loop F x | done x => ok x

/-- The loop unfolding equation. -/
theorem loop_eq {α β : Type} (F : α → Result (ControlFlow α β)) (s : α) :
    loop F s = (F s) >>= contK F := by
  unfold loop
  rfl

/-- raw coverage test at index `i` (matches the body's reading of `row[0]`, `row[1]`). -/
def icov (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64) (i : Nat) : Bool :=
  match ranges.val[i]? with
  | some row =>
      match row.val[0]?, row.val[1]? with
      | some a, some b => (a ≤ x ∧ x ≤ b)
      | _, _ => false
  | none => false

/-- Abstract inner-loop computation. -/
def innerAB (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64) : Bool × Nat → Bool :=
  fun p =>
    if (p.2 : Nat) < ranges.val.length then
      innerAB ranges x (p.1 || icov ranges x p.2, p.2 + 1)
    else p.1

/-- `innerAB` started with no coverage accumulated decides whether some interval
covers the point `x`. -/
theorem innerAB_start (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64) :
    innerAB ranges x (false, 0) = decide (∃ i, i < ranges.val.length ∧ icov ranges x i) := by
  classical
  -- general statement: starting from index `k` with accumulator `c`, the result is
  -- `true` iff `c = true ∨ (∃ i, k ≤ i < len, icov ranges x i)`
  suffices H : ∀ (n : Nat) (k : Nat) (c : Bool),
      ranges.val.length - k ≤ n →
      (innerAB ranges x (c, k) =
        decide (c = true ∨ ∃ i, k ≤ i ∧ i < ranges.val.length ∧ icov ranges x i)) by
    have h0 := H (ranges.val.length) 0 false (by omega)
    simp only [Bool.false_eq_true, false_or] at h0
    rw [h0]
    congr 1
    apply propext
    constructor
    · rintro ⟨i, _, hiv⟩; exact ⟨i, hiv⟩
    · rintro ⟨i, hiv⟩; exact ⟨i, Nat.zero_le i, hiv⟩
  intro n
  induction n using Nat.strong_induction_on
  rename_i ih
  intro k c hkn
  by_cases hk : k < ranges.val.length
  · conv_lhs => unfold innerAB
    rw [if_pos hk]
    simp only
    have hrec := ih (ranges.val.length - (k + 1)) (by omega) (k + 1) (c || icov ranges x k) (by omega)
    rw [hrec, decide_eq_decide]
    constructor
    · rintro (hc | ⟨i, hik, hilt, hiv⟩)
      · -- (c || icov k) = true
        rcases Bool.or_eq_true_iff.mp hc with hcc | hkk
        · exact Or.inl hcc
        · exact Or.inr ⟨k, Nat.le_refl k, hk, hkk⟩
      · exact Or.inr ⟨i, Nat.le_of_lt (by omega), hilt, hiv⟩
    · rintro (hc | ⟨i, hik, hilt, hiv⟩)
      · exact Or.inl (by simp [hc])
      · rcases Nat.lt_or_ge k i with hki | hki
        · exact Or.inr ⟨i, by omega, hilt, hiv⟩
        · have hkeq : k = i := le_antisymm hik hki
          subst hkeq
          exact Or.inl (by simp [hiv])
  · conv_lhs => unfold innerAB
    rw [if_neg hk]
    show c = decide (c = true ∨ ∃ i, k ≤ i ∧ i < ranges.val.length ∧ icov ranges x i)
    have hfalse : ¬ ∃ i, k ≤ i ∧ i < ranges.val.length ∧ icov ranges x i := by
      rintro ⟨i, hik, hilt, _⟩
      exact absurd hilt (by omega)
    by_cases hc : c = true
    · rw [hc]; simp
    · have : ¬ (c = true ∨ ∃ i, k ≤ i ∧ i < ranges.val.length ∧ icov ranges x i) := by
        rw [not_or]; exact ⟨hc, hfalse⟩
      rw [decide_eq_false_iff_not.mpr this]
      simp [hc]

/-- When the row at index `i` is a well-formed length-2 interval `[s, e]`, the raw
coverage test `icov ranges x i` is true exactly when `x` lies in `[s, e]`, i.e. when
`CoversPoint ranges i x` holds. -/
theorem icov_iff_coversPoint (ranges : Slice (alloc.vec.Vec Std.I64))
    (x : Std.I64) (i : Nat) (hi : i < ranges.val.length)
    (row0 : (0:Nat) < (ranges.val[i]).val.length)
    (row1 : (1:Nat) < (ranges.val[i]).val.length)
    (rowlen : (ranges.val[i]).val.length = 2) :
    (icov ranges x i = true ↔
      ∃ s e : Int, (∃ row : alloc.vec.Vec Std.I64,
          ranges.val[i]? = some row ∧ row.val.map (fun v => v.val) = [s, e]) ∧ s ≤ x ∧ x ≤ e) := by
  have hget : ranges.val[i]? = some (ranges.val[i]) := List.getElem?_eq_getElem hi
  show (match ranges.val[i]? with
      | some row =>
          match row.val[0]?, row.val[1]? with
          | some a, some b => decide (a ≤ x ∧ x ≤ b)
          | _, _ => false
      | none => false) = true ↔ _
  rw [hget]
  set row := ranges.val[i] with hrow
  have e0 : row.val[0]? = some (row.val[0]) := List.getElem?_eq_getElem row0
  have e1 : row.val[1]? = some (row.val[1]) := List.getElem?_eq_getElem row1
  simp only [e0, e1]
  have hmap : row.val.map (fun v => v.val) = [(row.val[0]).val, (row.val[1]).val] := by
    apply List.ext_getElem
    · simp [rowlen]
    · intro n h1 h2
      have hn0 : n < 2 := by simpa using h2
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
  constructor
  · rintro h
    rw [decide_eq_true_eq] at h
    obtain ⟨h0, h1⟩ := h
    refine ⟨(row.val[0]).val, (row.val[1]).val, ⟨row, rfl, hmap⟩, h0, h1⟩
  · rintro ⟨s, e, ⟨row', hrow', hints⟩, hs, he⟩
    have hrow'eq : row' = row := (Option.some.injEq _ _).mp hrow'.symm
    subst hrow'eq
    have hsval : s = (row.val[0]).val := by
      have := congrArg (fun l => l.getD 0 s) hints
      simpa [hmap] using this.symm
    have heval : e = (row.val[1]).val := by
      have := congrArg (fun l => l.getD 1 e) hints
      simpa [hmap] using this.symm
    rw [hsval] at hs; rw [heval] at he
    rw [decide_eq_true_eq]
    exact ⟨hs, he⟩

/-- The UScalar increment `i + 1#usize` in the Result monad succeeds when the value
does not overflow, yielding the successor value. -/
theorem inc_ok (i : Usize) (h : (i.val : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (do let i3 ← i + 1#usize; ok i3 : Result Usize)
      = ok (UScalar.ofNatCore (ty := UScalarTy.Usize) (i.val + 1) h) := by
  show Result.ofOption (UScalar.tryMkOpt UScalarTy.Usize (i.val + 1)) Error.integerOverflow >>=
      (fun i3 => ok i3) = _
  unfold UScalar.tryMkOpt UScalar.check_bounds
  simp only [decide_eq_true_eq, dif_pos h]
  simp

/-- Value of the UScalar successor. -/
theorem ofNatCore_val (n : Nat) (h : n < 2 ^ UScalarTy.Usize.numBits) :
    (UScalar.ofNatCore (ty := UScalarTy.Usize) n h).val = n := rfl

/-- The increment bind with an arbitrary continuation, in the in-range (no-overflow) case. -/
theorem inc_bind_ok {β : Type} (i : Usize) (h : (i.val : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits)
    (g : Usize → Result β) :
    (@Aeneas.Std.bind Usize β (i + 1#usize) g)
      = g (UScalar.ofNatCore (ty := UScalarTy.Usize) (i.val + 1) h) := by
  show Result.ofOption (UScalar.tryMkOpt UScalarTy.Usize (i.val + 1)) Error.integerOverflow >>= g = _
  unfold UScalar.tryMkOpt UScalar.check_bounds
  simp only [decide_eq_true_eq, dif_pos h]
  simp

/-- In-bounds body reduction: one iteration of the inner loop body, when the current
index `i` is below the number of intervals, processes index `i` and advances to `i+1`. -/
theorem body_eq_inbounds (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
    (covered : Bool) (i : Usize) (hi : i < ranges.val.length)
    (hrow0 : (0#usize) < (ranges.val[i]).val.length)
    (hrow1 : (1#usize) < (ranges.val[i]).val.length)
    (hsucc : (i.val : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    is_covered_loop0_loop0.body ranges x covered i
      = ok (cont ((if (ranges.val[i]).val[0#usize] ≤ x then
            (if x ≤ (ranges.val[i]).val[1#usize] then true else covered) else covered),
          UScalar.ofNatCore (ty := UScalarTy.Usize) (i.val + 1) hsucc)) := by
  unfold is_covered_loop0_loop0.body
  rw [slice_index_usize_ok ranges i hi]
  simp only []
  rw [if_pos (show i < ranges.len from hi)]
  simp only [Std.pure_bind, vec_index_ok (ranges.val[i]) (0#usize) hrow0,
    vec_index_ok (ranges.val[i]) (1#usize) hrow1]
  simp only [inc_bind_ok i hsucc]
  split
  · split
    · simp only [Std.pure_bind]
    · simp only [Std.pure_bind]
  · simp only [Std.pure_bind]

/-- Correctness of the inner loop: after starting from index `i` with `m` fewer
iterations than the length, the inner loop computes `innerAB`. -/
theorem inner_correct (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
    (hlen : ∀ (j : Nat) (hj : j < ranges.val.length), 2 ≤ (ranges.val[j]'hj).val.length)
    (hlen50 : ranges.val.length ≤ 50) :
    ∀ (m : Nat) (covered : Bool) (i : Usize), (i:Nat) = ranges.val.length - m →
      is_covered_loop0_loop0 ranges x covered i = ok (innerAB ranges x (covered, (i:Nat))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro covered i hi
    unfold is_covered_loop0_loop0
    rw [loop_eq]
    show (is_covered_loop0_loop0.body ranges x covered i) >>= contK _ = _
    by_cases hlt : (i:Nat) < ranges.val.length
    · -- in bounds: body processes index i
      have hlen2 : 2 ≤ (ranges.val[i]).val.length := hlen (i:Nat) hlt
      have hv0 : (0#usize : Usize).val = 0 := rfl
      have hv1 : (1#usize : Usize).val = 1 := rfl
      have hrow0 : (0#usize) < (ranges.val[i]).val.length := by
        simp only [hv0]; omega
      have hrow1 : (1#usize) < (ranges.val[i]).val.length := by
        simp only [hv1]; omega
      have hsucc : (i.val : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have h1 : (i.val : Nat) < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax i
        have h2 : (i.val : Nat) < ranges.val.length := hlt
        have h4 : (i.val : Nat) ≤ 49 := by omega
        have hnum : UScalarTy.Usize.numBits ≥ 6 := by
          have heq : UScalarTy.Usize.numBits = System.Platform.numBits := by rfl
          rw [heq]
          rcases System.Platform.numBits_eq with h | h <;> omega
        have h5 : 2 ^ UScalarTy.Usize.numBits ≥ 2 ^ 6 :=
          Nat.pow_le_pow_right (by norm_num) hnum
        omega
      rw [body_eq_inbounds ranges x covered i hlt hrow0 hrow1 hsucc]
      set succ : Usize := UScalar.ofNatCore (ty := UScalarTy.Usize) (i.val + 1) hsucc with hsuccdef
      set covered1 : Bool := if (ranges.val[i]).val[0#usize] ≤ x then
            (if x ≤ (ranges.val[i]).val[1#usize] then true else covered) else covered with hcov1
      have hsucc_nat : (succ : Nat) = i.val + 1 := by
        rw [hsuccdef]; exact ofNatCore_val (i.val + 1) hsucc
      have hcov_eq : covered1 = (covered || icov ranges x (i.val) : Bool) := by
        rw [hcov1]
        unfold icov
        have hlenN : 2 ≤ (ranges.val[(i:Nat)]).val.length := hlen (i:Nat) hlt
        have hrow0n : (0:Nat) < (ranges.val[(i:Nat)]).val.length := by omega
        have hrow1n : (1:Nat) < (ranges.val[(i:Nat)]).val.length := by omega
        have e0 : (ranges.val[(i:Nat)]).val[0]? = some ((ranges.val[(i:Nat)]).val[0]) :=
          List.getElem?_eq_getElem hrow0n
        have e1 : (ranges.val[(i:Nat)]).val[1]? = some ((ranges.val[(i:Nat)]).val[1]) :=
          List.getElem?_eq_getElem hrow1n
        rw [show ranges.val[(i.val : Nat)]? = some (ranges.val[(i:Nat)]) from
          slice_getElem?_pos ranges i hlt]
        simp only [e0, e1]
        have hc0 : (ranges.val[i]).val[0#usize] = (ranges.val[i]).val[0] := rfl
        have hc1 : (ranges.val[i]).val[1#usize] = (ranges.val[i]).val[1] := rfl
        rw [hc0, hc1]
        have hr0 : (ranges.val[(i:Nat)]).val[0] = (ranges.val[i]).val[0] := rfl
        have hr1 : (ranges.val[(i:Nat)]).val[1] = (ranges.val[i]).val[1] := rfl
        rw [hr0, hr1]
        split_ifs <;> simp_all
      have hcont : (ok (cont (covered1, succ)) >>= contK
            (fun p => is_covered_loop0_loop0.body ranges x p.1 p.2))
          = is_covered_loop0_loop0 ranges x covered1 succ := by
        rw [bind_tc_ok (cont (covered1, succ))
            (fun d => contK (fun p => is_covered_loop0_loop0.body ranges x p.1 p.2) d)]
        unfold is_covered_loop0_loop0
        rfl
      rw [hcont]
      by_cases hsucc_lt : (succ : Nat) < ranges.val.length
      · have hdist : ranges.val.length - (succ : Nat) < m := by
          have h_b : (i : Nat) = ranges.val.length - m := hi
          have h_c : (i : Nat) < ranges.val.length := hlt
          omega
        have hih := ih (ranges.val.length - (succ:Nat)) hdist covered1 succ (by omega)
        rw [hih]
        congr 1
        show innerAB ranges x (covered1, (succ:Nat)) = innerAB ranges x (covered, (i:Nat))
        rw [hsucc_nat]
        have hRHS : innerAB ranges x (covered, (i:Nat))
            = innerAB ranges x (covered || icov ranges x (i.val), (i.val) + 1) := by
          conv_lhs => unfold innerAB
          rw [if_pos hlt]
        rw [hRHS]
        congr 1
        rw [Prod.mk.injEq]
        exact ⟨hcov_eq, rfl⟩
      · have hloop : is_covered_loop0_loop0 ranges x covered1 succ
            = ok covered1 := by
          unfold is_covered_loop0_loop0
          rw [loop_eq]
          show (is_covered_loop0_loop0.body ranges x covered1 succ) >>= contK _ = _
          have hbody : is_covered_loop0_loop0.body ranges x covered1 succ
              = ok (done covered1) := by
            unfold is_covered_loop0_loop0.body
            simp only []
            rw [if_neg (show ¬ succ < ranges.len by
              intro hcon; exact hsucc_lt (by exact_mod_cast hcon))]
          rw [hbody]
          exact bind_tc_ok (done covered1) (fun d => contK _ d)
        rw [hloop]
        rw [show innerAB ranges x (covered, (i:Nat)) = covered1 from by
          have hstep : innerAB ranges x (covered, (i:Nat))
              = innerAB ranges x (covered || icov ranges x (i.val), (i.val) + 1) := by
            conv_lhs => unfold innerAB
            rw [if_pos hlt]
          rw [hstep]
          show innerAB ranges x (covered || icov ranges x (i.val), (i.val) + 1) = covered1
          unfold innerAB
          rw [if_neg (show ¬ (i.val + 1) < ranges.val.length by omega)]
          exact hcov_eq.symm]
    · have hbody : is_covered_loop0_loop0.body ranges x covered i = ok (done covered) := by
        unfold is_covered_loop0_loop0.body
        simp only []
        rw [if_neg (show ¬ i < ranges.len by exact hlt)]
      rw [hbody]
      rw [show innerAB ranges x (covered, (i:Nat)) = covered from by
        unfold innerAB; rw [if_neg (show ¬ (i:Nat) < ranges.val.length from hlt)]]
      exact bind_tc_ok (done covered) (fun d => contK _ d)

/-- Value of the inner loop as a decision on coverage of the single point `x`. -/
theorem inner_loop_value (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
    (hlen : ∀ (j : Nat) (hj : j < ranges.val.length), 2 ≤ (ranges.val[j]'hj).val.length)
    (hlen50 : ranges.val.length ≤ 50) :
    is_covered_loop0_loop0 ranges x false 0#usize
      = ok (decide (∃ i, i < ranges.val.length ∧ icov ranges x i)) := by
  have h := inner_correct ranges x hlen hlen50 (ranges.val.length) false 0#usize (by simp)
  have hcast : ((0#usize : Std.Usize) : Nat) = 0 := rfl
  rw [hcast] at h
  rw [h, innerAB_start]

/-- Abbreviation for "every integer in `[x, right]` is covered by some interval". -/
def AllCovered (ranges : Slice (alloc.vec.Vec Std.I64)) (right x : Std.I64) : Prop :=
  ∀ y : Std.I64, x.val ≤ y.val → y.val ≤ right.val →
    ∃ i, i < ranges.val.length ∧ icov ranges y i = true

/-- The outer-loop body reduces, when `x ≤ right`, to a bind over the inner-loop
result. -/
theorem body_eq (ranges : Slice (alloc.vec.Vec Std.I64)) (right x : Std.I64)
    (hx : x.val ≤ right.val) :
    is_covered_loop0.body ranges right x
      = (is_covered_loop0_loop0 ranges x false 0#usize) >>= fun covered =>
          if covered then (if x = right then ok (done true)
            else (do let x1 ← x + 1#i64; ok (cont x1)))
            else ok (done false) := by
  show (if x.val ≤ right.val then _ else ok (done true)) = _
  rw [if_pos hx]
  rfl

/-- The value of `ofIntCore` recovers `n` when `0 ≤ n < 2^63`. -/
theorem ofIntCore_val64 (n : ℤ) (hn0 : 0 ≤ n) (hhi : n < 2 ^ 63) :
    (IScalar.ofIntCore (ty := IScalarTy.I64) n
      (show -(2:ℤ) ^ (IScalarTy.I64.numBits - 1) ≤ n ∧ n < 2 ^ (IScalarTy.I64.numBits - 1) from by
        constructor
        · have heq : (IScalarTy.I64.numBits - 1 : ℕ) = 63 := rfl
          rw [heq]; omega
        · have heq : (IScalarTy.I64.numBits - 1 : ℕ) = 63 := rfl
          rw [heq]; exact hhi)).val = n := by
  unfold IScalar.val IScalar.ofIntCore BitVec.toInt BitVec.toNat
  simp only [show (IScalarTy.I64.numBits : ℕ) = 64 from rfl]
  have h2 : (2:ℤ)^63 ≤ 2^64 := by norm_num
  rw [Int.emod_eq_of_lt hn0 (by omega : n < 2^64)]
  rw [Int.toNat_of_nonneg hn0]
  split
  · next hc => norm_num
  · next hc => exfalso; nlinarith [Int.toNat_of_nonneg hn0]

/-- The I64 increment bind with an arbitrary continuation, in the no-overflow case. -/
theorem inc_bind_ok64 {β : Type} (x : Std.I64)
    (h : -(2:ℤ) ^ (IScalarTy.I64.numBits - 1) ≤ (↑x + 1 : ℤ) ∧
      (↑x + 1 : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1))
    (g : Std.I64 → Result β) :
    (@Aeneas.Std.bind (IScalar IScalarTy.I64) β (x + 1#i64) g)
      = g (IScalar.ofIntCore (ty := IScalarTy.I64) (↑x + 1) h) := by
  show Result.ofOption (IScalar.tryMkOpt IScalarTy.I64 (↑x + ↑(1:Int))) Error.integerOverflow >>= g = _
  unfold IScalar.tryMkOpt IScalar.check_bounds
  simp only [decide_eq_true_eq]
  rw [dif_pos h]
  simp

open Classical in
/-- Outer-loop correctness: the loop started at `x` returns `true` iff every integer
`y` with `x ≤ y ≤ right` is covered by some interval. -/
theorem outer_correct (ranges : Slice (alloc.vec.Vec Std.I64)) (right x : Std.I64)
    (hlen : ∀ (j : Nat) (hj : j < ranges.val.length), 2 ≤ (ranges.val[j]'hj).val.length)
    (hlen50 : ranges.val.length ≤ 50) (hlow : (0 : ℤ) ≤ x.val) (hrightr : right.val ≤ 50) :
    is_covered_loop0 ranges right x = ok (decide (AllCovered ranges right x)) := by
  classical
  -- strong induction on the distance right.val - x.val
  suffices H : ∀ (d : Nat) (x : Std.I64), (0 : ℤ) ≤ x.val → right.val - x.val ≤ (d : Int) →
      is_covered_loop0 ranges right x = ok (decide (AllCovered ranges right x)) by
    exact H (right.val - x.val).toNat x hlow (by omega)
  intro d
  induction d using Nat.strong_induction_on with
  | _ n ih =>
    intro x hlow hxd
    unfold is_covered_loop0
    rw [loop_eq]
    show (is_covered_loop0.body ranges right x) >>= contK _ = _
    by_cases hx : x.val ≤ right.val
    · -- in range: body runs the inner loop
      rw [body_eq ranges right x hx]
      rw [inner_loop_value ranges x hlen hlen50]
      -- now: (ok (decide (∃ i, icov ranges x i))) >>= fun covered => ...
      rw [bind_tc_ok]
      -- the inner result is a bool decision
      by_cases hcov : ∃ i, i < ranges.val.length ∧ icov ranges x i = true
      · -- x is covered: continue / finish
        rw [decide_eq_true_eq.mpr hcov]
        by_cases hxr : x = right
        · -- last point: loop finishes with done true
          rw [if_pos hxr]
          -- goal: ok (done true) >>= contK = ok (decide (AllCovered ranges right x))
          have hAll : AllCovered ranges right x := by
            intro y hy1 hy2
            -- y with x ≤ y ≤ right and x = right forces y = x
            have hyx : y = x := by
              have hr : x.val = right.val := by rw [hxr]
              have hval : y.val = x.val := by omega
              exact IScalar.val_eq_imp y x hval
            subst hyx
            exact hcov
          rw [decide_eq_true_eq.mpr hAll]
          exact bind_tc_ok (done true) (fun d => contK _ d)
        · -- x ≠ right: recurse on x + 1
          rw [if_neg hxr]
          -- goal: (do let x1 ← x + 1#i64; ok (cont x1)) >>= contK = ok (decide (AllCovered ranges right x))
          simp only [ite_true]
          -- the no-overflow condition: x.val + 1 is in range since x < right ≤ 50
          have heq63 : (IScalarTy.I64.numBits - 1 : ℕ) = 63 := rfl
          have hxle : (↑x : ℤ) ≤ right.val := hx
          have hbound : -(2:ℤ) ^ (IScalarTy.I64.numBits - 1) ≤ (↑x + 1 : ℤ) ∧
              (↑x + 1 : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1) := by
            rw [heq63]; constructor <;> omega
          -- reduce the increment bind
          rw [inc_bind_ok64 x hbound (fun x1 => ok (cont x1))]
          -- now: ok (cont x') >>= contK = ok (decide (AllCovered ranges right x))
          rw [bind_tc_ok]
          show is_covered_loop0 ranges right (IScalar.ofIntCore (ty := IScalarTy.I64) (↑x + 1) hbound) = _
          -- apply the induction hypothesis at the successor value
          set x' : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) (↑x + 1) hbound with hx'def
          have hx'val : x'.val = x.val + 1 := by
            rw [hx'def]
            have hlo : -(2:ℤ) ^ (IScalarTy.I64.numBits - 1) ≤ (↑x + 1 : ℤ) := by
              rw [heq63]; omega
            have hhi : (↑x + 1 : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1) := by
              rw [heq63]; omega
            have hnn : (0:ℤ) ≤ (↑x + 1 : ℤ) := by omega
            have hlt63 : (↑x + 1 : ℤ) < 2 ^ 63 := by rw [← heq63]; exact hhi
            exact ofIntCore_val64 (↑x + 1) hnn hlt63
          have hne : x.val ≠ right.val := fun h => hxr (IScalar.val_eq_imp x right h)
          have hlt : x.val < right.val := by omega
          have hx'low : (0 : ℤ) ≤ x'.val := by rw [hx'val]; omega
          have hmeasure : right.val - x'.val ≤ ((right.val - x'.val).toNat : ℤ) := by
            omega
          have hmd : (right.val - x'.val).toNat < n := by
            have : x'.val = x.val + 1 := hx'val
            have hxrv : x.val < right.val := hlt
            omega
          rw [ih (right.val - x'.val).toNat hmd x' hx'low hmeasure]
          -- need: decide (AllCovered ranges right x') = decide (AllCovered ranges right x)
          congr 1
          rw [decide_eq_decide]
          constructor
          · -- mp: AllCovered x' → AllCovered x
            intro hAll y hy1 hy2
            by_cases hcase : x.val < y.val
            · -- y > x, so x'.val = x.val + 1 ≤ y.val
              exact hAll y (by rw [hx'val]; omega) hy2
            · -- y ≤ x, combined with x ≤ y gives y = x
              have hyx : y = x := by
                apply IScalar.val_eq_imp
                omega
              subst hyx
              exact hcov
          · -- mpr: AllCovered x → AllCovered x'
            intro hAll y hy1 hy2
            have hx'v : x'.val = x.val + 1 := hx'val
            exact hAll y (by omega) hy2
      · -- x not covered: loop returns done false, AllCovered is false
        rw [if_neg (show ¬ (decide (∃ i, i < ranges.val.length ∧ icov ranges x i) = true) by
          simp [hcov])]
        -- goal: ok (done false) >>= contK = ok (decide (AllCovered ranges right x))
        have hnot : ¬ AllCovered ranges right x := by
          intro hAll
          apply hcov
          exact hAll x (le_refl _) hx
        rw [decide_eq_false_iff_not.mpr hnot]
        exact bind_tc_ok (done false) (fun d => contK _ d)
    · -- out of range: body returns done true, AllCovered is vacuous
      have hbody : is_covered_loop0.body ranges right x = ok (done true) := by
        show (if x.val ≤ right.val then _ else ok (done true)) = _
        rw [if_neg hx]
      rw [hbody]
      have hvac : AllCovered ranges right x := by
        intro y hy1 hy2
        exact absurd (le_trans hy1 hy2) hx
      rw [decide_eq_true_eq.mpr hvac]
      exact bind_tc_ok (done true) (fun d => contK _ d)

end Aegis.IsCoveredCorrect

end -- Aegis.IsCoveredCorrect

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

  /-- The function returns a result r, and r is true if and only if for every integer x with left <= x <= right, there exists an index i with 0 <= i < len(ranges) such that start_i <= x <= end_i. Here start_i and end_i are the two entries of ranges[i], and intervals are inclusive.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_1 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right) :
      ∃ r : Bool, is_covered ranges left right = ok r ∧ (r = true ↔ Covered ranges left right) := by
    classical
    -- extract row-length and bound hypotheses from the preconditions
    have hlen : ∀ (j : Nat) (hj : j < ranges.val.length),
        2 ≤ (ranges.val[j]'hj).val.length := by
      intro j hj
      obtain ⟨s, e, hint, _, _, _⟩ := hR.2.2 j hj
      obtain ⟨row, hrow, hmap⟩ := hint
      have hroweq : ranges.val[j] = row := by
        have hpos : ranges.val[j]? = some (ranges.val[j]) :=
          List.getElem?_eq_getElem hj
        exact Option.some_inj.mp (hpos.symm.trans hrow)
      have heq2 : (ranges.val[j]).val.map (fun v => v.val) = [s, e] := by
        rw [hroweq]; exact hmap
      have hlen3 := congrArg List.length heq2
      simp only [List.length_map, List.length_cons, List.length_nil] at hlen3
      omega
    -- rows have length exactly 2 (from the interval witness)
    have hlen2 : ∀ (j : Nat) (hj : j < ranges.val.length),
        (ranges.val[j]'hj).val.length = 2 := by
      intro j hj
      obtain ⟨s, e, hint, _, _, _⟩ := hR.2.2 j hj
      obtain ⟨row, hrow, hmap⟩ := hint
      have hroweq : ranges.val[j] = row := by
        have hpos : ranges.val[j]? = some (ranges.val[j]) :=
          List.getElem?_eq_getElem hj
        exact Option.some_inj.mp (hpos.symm.trans hrow)
      have hmap' : (ranges.val[j]).val.map (fun v => v.val) = [s, e] := by
        rw [hroweq]; exact hmap
      have hlen3 := congrArg List.length hmap'
      simp only [List.length_map, List.length_cons, List.length_nil] at hlen3
      omega
    have hlen50 : ranges.val.length ≤ 50 := hR.2.1
    have hlow : (0 : ℤ) ≤ left.val := by have := hB.1; omega
    have hrightr : right.val ≤ 50 := hB.2.2
    -- run the outer loop
    have hloop := Aegis.IsCoveredCorrect.outer_correct ranges right left hlen hlen50 hlow hrightr
    refine ⟨decide (Aegis.IsCoveredCorrect.AllCovered ranges right left), ?_, ?_⟩
    · -- the function computes exactly this decision
      show is_covered_loop0 ranges right left = _
      exact hloop
    · -- the decision matches the informal coverage statement
      show decide (Aegis.IsCoveredCorrect.AllCovered ranges right left) = true ↔ _
      rw [decide_eq_true_eq]
      constructor
      · -- AllCovered → Covered
        intro hAll x hx1 hx2
        -- translate x : Int into an I64
        have hxlo : (0 : ℤ) ≤ x := by have := hB.1; omega
        have hxhi : x < 2 ^ 63 := by have := hB.2.2; have := hB.1; omega
        have hbounds : -(2:ℤ) ^ (IScalarTy.I64.numBits - 1) ≤ x ∧
            x < 2 ^ (IScalarTy.I64.numBits - 1) := by
          constructor
          · have heq : (IScalarTy.I64.numBits - 1 : ℕ) = 63 := rfl
            rw [heq]; omega
          · have heq : (IScalarTy.I64.numBits - 1 : ℕ) = 63 := rfl
            rw [heq]; exact hxhi
        set y : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) x hbounds with hydef
        have hyval : y.val = x := Aegis.IsCoveredCorrect.ofIntCore_val64 x hxlo hxhi
        obtain ⟨i, hiv, hcov⟩ := hAll y (by rw [hyval]; omega) (by rw [hyval]; omega)
        refine ⟨i, hiv, ?_⟩
        -- use icov_iff_coversPoint to extract interval data
        obtain ⟨s, e, hint, hs, he⟩ :=
          (Aegis.IsCoveredCorrect.icov_iff_coversPoint ranges y i hiv
            (by have := hlen2 i hiv; omega)
            (by have := hlen2 i hiv; omega)
            (hlen2 i hiv)).mp hcov
        obtain ⟨row, hrow', hmap⟩ := hint
        rw [hyval] at hs he
        exact ⟨s, e, ⟨row, hrow', hmap⟩, hs, he⟩
      · -- Covered → AllCovered
        intro hCovered y hy1 hy2
        obtain ⟨i, hiv, hcov⟩ := hCovered y.val hy1 hy2
        obtain ⟨s, e, hint, hs, he⟩ := hcov
        refine ⟨i, hiv, ?_⟩
        exact (Aegis.IsCoveredCorrect.icov_iff_coversPoint ranges y i hiv
          (by have := hlen2 i hiv; omega)
          (by have := hlen2 i hiv; omega)
          (hlen2 i hiv)).mpr ⟨s, e, hint, hs, he⟩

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
