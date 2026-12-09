import Aegis.Check.Code.Funs

/-
Proof of `spec_2` (check-if-array-is-sorted-and-rotated).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.Check.Runs

/-!
Termination (no-error) of `Aegis.Check.check_loop`.

We prove that for any starting count `cnt` and index `i` with `i.val < n`, the
loop terminates successfully, i.e. returns `ok v` for some `v`.  This is all we
need to show `check` returns `ok r` for some `r`.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.CheckRuns

variable (nums : Aeneas.Std.Slice Std.I64)


/-- In-bounds indexing of a slice returns `ok`. -/
theorem index_usize_ok (i : Aeneas.Std.Usize) (h : i.val < nums.val.length) :
    Aeneas.Std.Slice.index_usize nums i = ok (nums.val[i.val]) := by
  unfold Aeneas.Std.Slice.index_usize
  have key : nums[i]? = some (nums.val[i.val]) := by
    show nums.val[i.val]? = some (nums.val[i.val])
    exact List.getElem?_eq_getElem h
  rw [key]

/-- `UScalar` addition by a literal in `Result` succeeds. -/
theorem uscalar_add_one_ok (i : Aeneas.Std.Usize)
    (hbound : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    ∃ w : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize,
      (i + 1#usize : Result (Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize)) = ok w ∧
        w.val = i.val + 1 := by
  refine ⟨⟨i.val + 1, hbound⟩, ?_, rfl⟩
  show Aeneas.Std.UScalar.add i (1#usize) = _
  rw [Aeneas.Std.UScalar.add, Aeneas.Std.UScalar.tryMk, Aeneas.Std.UScalar.tryMkOpt]
  have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize (↑i + ↑(1#usize)) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [decide_eq_true_eq]
    have h1 : (↑(1#usize) : ℕ) = 1 := rfl
    rw [h1]
    exact hbound
  rw [dif_pos hb]
  rfl

/-- Unfolding of one iteration of `check_loop`. -/
theorem check_loop_step (n : Aeneas.Std.Usize) (cnt : Std.I64) (i : Aeneas.Std.Usize) :
    Aegis.Check.check_loop nums n cnt i =
      (do let r ← Aegis.Check.check_loop.body nums n cnt i
          match r with
            | ControlFlow.cont (cnt1, i1) =>
                Aeneas.Std.loop (fun (cnt1, i1) => Aegis.Check.check_loop.body nums n cnt1 i1) (cnt1, i1)
            | ControlFlow.done cnt => ok cnt) := by
  rw [Aegis.Check.check_loop.eq_def, Aeneas.Std.loop.eq_def]
  dsimp only [ControlFlow.cont, ControlFlow.done]
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done c => rfl

/-- Adding the literal `1` to an in-range `I64` in the Result monad succeeds. -/
theorem iscalar_add_one_ok (cnt : Std.I64)
    (hlo : (-2 : ℤ) ^ 63 ≤ (cnt : ℤ) + 1) (hhi : (cnt : ℤ) + 1 < 2 ^ 63) :
    (cnt + 1#i64 : Result (IScalar Aeneas.Std.IScalarTy.I64)) =
      ok (Aeneas.Std.IScalar.ofIntCore ((cnt : ℤ) + 1) ⟨hlo, hhi⟩) := by
  show Aeneas.Std.IScalar.add cnt (1#i64) = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  unfold Aeneas.Std.IScalar.check_bounds
  norm_num
  rw [dif_pos ⟨hlo, hhi⟩]

/-- Body step: when `i < n` the body returns `cont`. -/
theorem body_step (n : Aeneas.Std.Usize) (cnt : Std.I64) (i : Aeneas.Std.Usize)
    (hn : n.val = nums.val.length) (hub : n.val ≤ 100) (hin : i.val < n.val)
    (hcnt_lo : (-2 : ℤ) ^ 63 ≤ (cnt : ℤ)) (hcnt_hi : (cnt : ℤ) + 1 < 2 ^ 63) :
    ∃ (c : Std.I64) (i1 : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize),
      i1.val = i.val + 1 ∧ ((c : ℤ) = (cnt : ℤ) ∨ (c : ℤ) = (cnt : ℤ) + 1) ∧
      Aegis.Check.check_loop.body nums n cnt i = ok (ControlFlow.cont (c, i1)) := by
  unfold Aegis.Check.check_loop.body
  have h_lt : i < n := by
    show i.val < n.val; exact hin
  rw [if_pos h_lt]
  -- case i < n
  · have hlen : i.val < nums.val.length := by rw [← hn]; exact hin
    -- bound for i+1
    have hbnd : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      have h8 : 8 ≤ Aeneas.Std.UScalarTy.Usize.numBits := by
        show 8 ≤ System.Platform.numBits
        exact System.Platform.eight_le_numBits
      calc i.val + 1 ≤ n.val := by omega
        _ ≤ 100 := hub
        _ < 256 := by norm_num
        _ ≤ 2 ^ 8 := by norm_num
        _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h8
    obtain ⟨i1, hi1eq, hi1val⟩ := uscalar_add_one_ok i hbnd
    rw [hi1eq]
    -- reduce i1 % n
    have hn0' : n.val ≠ 0 := by omega
    set nw : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize :=
      ⟨i1.bv.umod n.bv⟩ with hnw
    have hmod : (@HMod.hMod _ _ _ (Aeneas.Std.instHModUScalarResult) i1 n)
        = ok nw := by
      show Aeneas.Std.UScalar.rem i1 n = _
      unfold Aeneas.Std.UScalar.rem
      split
      · rfl
      · exfalso; apply hn0'; simpa using ‹(¬((n.val : ℕ) != 0) = true)›
    have hnval_pos : (0 : ℕ) < n.val := by omega
    have hnlt : nw.val < n.val := by
      have hval : nw.val = i1.val % n.val := by
        show (i1.bv.umod n.bv).toNat = i1.val % n.val
        rw [BitVec.umod_eq, BitVec.toNat_umod]; rfl
      rw [hval]
      exact Nat.mod_lt i1.val hnval_pos
    have hnwlt : nw.val < nums.val.length := by omega
    have hlo : (-2 : ℤ) ^ 63 ≤ (cnt : ℤ) + 1 := by
      have : (-2 : ℤ) ^ 63 ≤ (cnt : ℤ) := hcnt_lo
      push_cast; omega
    have hhi : (cnt : ℤ) + 1 < 2 ^ 63 := hcnt_hi
    -- Reduce all the binds in the body do-block, inside-out.
    rw [bind_ok]
    -- Reduce the mod bind.
    rw [show (@HMod.hMod (Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize)
              Aeneas.Std.Usize
              (Aeneas.Std.Result (Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize))
              (@Aeneas.Std.instHModUScalarResult Aeneas.Std.UScalarTy.Usize) i1 n)
            = ok nw from hmod]
    rw [bind_ok]
    -- Reduce the index lookup binds.
    rw [index_usize_ok nums i hlen]
    rw [index_usize_ok nums nw hnwlt]
    rw [bind_ok]
    rw [bind_ok]
    by_cases hgt : nums.val[i.val] > nums.val[nw.val]
    · refine ⟨Aeneas.Std.IScalar.ofIntCore ((cnt : ℤ) + 1) ⟨hlo, hhi⟩, i1, hi1val, Or.inr ?_, ?_⟩
      · exact Aeneas.Std.IScalar.ofInt_val_eq ⟨hlo, hhi⟩
      · rw [if_pos hgt, iscalar_add_one_ok cnt hlo hhi]
        rw [bind_ok]
    · refine ⟨cnt, i1, hi1val, Or.inl ?_, ?_⟩
      · rfl
      · rw [if_neg hgt]
        rw [bind_ok]

/-- When `i.val ≥ n.val`, the body returns `done`. -/
theorem body_done (n : Aeneas.Std.Usize) (cnt : Std.I64) (i : Aeneas.Std.Usize)
    (hin : ¬ (i.val < n.val)) :
    Aegis.Check.check_loop.body nums n cnt i = ok (ControlFlow.done cnt) := by
  unfold Aegis.Check.check_loop.body
  have h_lt : ¬ (i < n) := by
    show ¬ i.val < n.val; exact hin
  rw [if_neg h_lt]

/-- The loop returns `ok v` once `i.val ≥ n.val` (fuel = 0 case). -/
theorem check_loop_done (n : Aeneas.Std.Usize) (cnt : Std.I64) (i : Aeneas.Std.Usize)
    (hin : ¬ (i.val < n.val)) :
    ∃ v, Aegis.Check.check_loop nums n cnt i = ok v := by
  refine ⟨cnt, ?_⟩
  rw [check_loop_step nums n cnt i, body_done nums n cnt i hin, bind_ok]

/-- The loop terminates successfully: for any `fuel` with `n.val ≤ i.val + fuel`,
the loop returns `ok v`.  The count bounds are carried so that the recursive
call (with the possibly-incremented count) still satisfies them. -/
theorem check_loop_runs (fuel : ℕ) (n : Aeneas.Std.Usize)
    (hn : n.val = nums.val.length) (hub : n.val ≤ 100) :
    ∀ (cnt : Std.I64) (i : Aeneas.Std.Usize),
      0 ≤ (cnt : ℤ) → (cnt : ℤ) ≤ i.val →
      n.val ≤ i.val + fuel → ∃ v, Aegis.Check.check_loop nums n cnt i = ok v := by
  induction fuel with
  | zero =>
    intro cnt i hcnt_pos hcnt_le hi
    have : ¬ (i.val < n.val) := by omega
    exact check_loop_done nums n cnt i this
  | succ f ih =>
    intro cnt i hcnt_pos hcnt_le hi
    by_cases hlt : i.val < n.val
    · have hcnt_le_100 : (cnt : ℤ) ≤ 100 := by
        have hiub : i.val ≤ 100 := by omega
        have hle : (cnt : ℤ) ≤ (i.val : ℤ) := hcnt_le
        have : (i.val : ℤ) ≤ 100 := by exact_mod_cast hiub
        omega
      have hbig_neg : (-2 : ℤ) ^ 63 ≤ (cnt : ℤ) := by
        have : (0:ℤ) ≤ (cnt : ℤ) := hcnt_pos
        nlinarith [this]
      have hbig_hi : (cnt : ℤ) + 1 < 2 ^ 63 := by
        nlinarith [hcnt_le_100]
      obtain ⟨c, i1, hi1val, hc, hbody⟩ :=
        body_step nums n cnt i hn hub hlt hbig_neg hbig_hi
      -- count c is cnt or cnt+1, both nonnegative and ≤ i1.val
      have hc_pos : 0 ≤ (c : ℤ) := by rcases hc with h | h <;> omega
      have hc_le : (c : ℤ) ≤ i1.val := by
        rw [hi1val]; rcases hc with h | h <;> omega
      have hrec : n.val ≤ i1.val + f := by
        have h1 : i1.val = i.val + 1 := hi1val
        rw [h1]; omega
      obtain ⟨v, hv⟩ := ih c i1 hc_pos hc_le hrec
      refine ⟨v, ?_⟩
      rw [check_loop_step nums n cnt i, hbody, bind_ok]
      exact hv
    · exact check_loop_done nums n cnt i hlt

end Aegis.CheckRuns

end -- Aegis.Check.Runs

/-!
# Specifications of `Aegis.Check.check`

LeetCode problem `check-if-array-is-sorted-and-rotated`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.Check

def elt (nums : Slice Std.I64) (i : ℕ) : ℤ :=
  match nums.val[i]? with
  | some x => x.val
  | none => 0

def eltMod (nums : Slice Std.I64) (i : ℤ) : ℤ :=
  elt nums ((i % (nums.val.length : ℤ)).toNat)

abbrev DescendingAt (nums : Slice Std.I64) (i : ℕ) : Prop :=
  elt nums i > elt nums ((i + 1) % nums.val.length)

def descentCount (nums : Slice Std.I64) : ℕ :=
  ((List.range nums.val.length).filter (fun i => DescendingAt nums i)).length

def CycSortedFrom (nums : Slice Std.I64) (s : ℕ) : Prop :=
  ∀ j, j < nums.val.length - 1 →
    elt nums ((s + j) % nums.val.length) ≤ elt nums ((s + j + 1) % nums.val.length)

/-- Let n = len(nums). The function returns a result r (i.e., it does not fail) and r = true if and only if there exists an integer s with 0 <= s < n such that for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n]. (This says nums is a rotation of a non-decreasing array.)
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_1 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∃ r, Aegis.Check.check nums = ok r ∧
      (r = true ↔ ∃ s, s < nums.val.length ∧ CycSortedFrom nums s) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∃ r, Aegis.Check.check nums = ok r ∧
      (r = true ↔ ∃ s, s < nums.val.length ∧ CycSortedFrom nums s)) := by
  sorry

/-- Let n = len(nums). The function returns a result r (i.e., it does not fail).
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_2 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∃ r, Aegis.Check.check nums = ok r := by
  unfold Aegis.Check.check
  by_cases hn0 : Slice.len nums = 0#usize
  · rw [if_pos hn0]
    exact ⟨true, rfl⟩
  · rw [if_neg hn0]
    have hlen : (Slice.len nums).val = nums.val.length := rfl
    have hub : (Slice.len nums).val ≤ 100 := by rw [hlen]; exact hlen_ub
    obtain ⟨v, hv⟩ :=
      Aegis.CheckRuns.check_loop_runs nums (Slice.len nums).val
        (n := Slice.len nums) hlen hub (0#i64) (0#usize)
        (by norm_num) (by simp) (by omega)
    refine ⟨decide (v ≤ 1#i64), ?_⟩
    rw [hv, bind_ok]

theorem spec_2_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∃ r, Aegis.Check.check nums = ok r) := by
  sorry

/-- Let n = len(nums). The function returns true if and only if the number of indices i with 0 <= i < n such that nums[i] > nums[(i+1) mod n] is at most 1.
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_3 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∃ r, Aegis.Check.check nums = ok r ∧ (r = true ↔ descentCount nums ≤ 1) := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∃ r, Aegis.Check.check nums = ok r ∧ (r = true ↔ descentCount nums ≤ 1)) := by
  sorry

/-- Let n = len(nums). For every integer k, let nums' be the slice of length n defined by nums'[i] = nums[(i+k) mod n] for 0 <= i < n. Then the function returns the same boolean result on nums' as it does on nums (i.e., check(nums') = check(nums)).
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_4 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ (k : ℤ) (nums' : Slice Std.I64),
      nums'.val.length = nums.val.length →
      (∀ i, i < nums.val.length → elt nums' i = eltMod nums ((i : ℤ) + k)) →
      Aegis.Check.check nums' = Aegis.Check.check nums := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ (k : ℤ) (nums' : Slice Std.I64),
      nums'.val.length = nums.val.length →
      (∀ i, i < nums.val.length → elt nums' i = eltMod nums ((i : ℤ) + k)) →
      Aegis.Check.check nums' = Aegis.Check.check nums) := by
  sorry

/-- Let n = len(nums). Whenever the function returns true, there exists an integer s with 0 <= s < n such that for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_5 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧ CycSortedFrom nums s := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧ CycSortedFrom nums s) := by
  sorry

/-- Let n = len(nums). Whenever the function returns true, there exists an integer s with 0 <= s < n such that: (1) nums[s] <= nums[i] for every i with 0 <= i < n (i.e., nums[s] is a minimum element), and (2) for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_6 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧
        (∀ i, i < nums.val.length → elt nums s ≤ elt nums i) ∧
        CycSortedFrom nums s := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧
        (∀ i, i < nums.val.length → elt nums s ≤ elt nums i) ∧
        CycSortedFrom nums s) := by
  sorry

/-- Let n = len(nums). Whenever the function returns false, there exist two distinct indices i and j with 0 <= i < n, 0 <= j < n, i != j, such that nums[i] > nums[(i+1) mod n] and nums[j] > nums[(j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_7 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ i ≠ j ∧
        DescendingAt nums i ∧ DescendingAt nums j := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ i ≠ j ∧
        DescendingAt nums i ∧ DescendingAt nums j) := by
  sorry

/-- Let n = len(nums). Whenever the function returns false, for every integer s with 0 <= s < n there exists an index j with 0 <= j < n-1 such that nums[(s+j) mod n] > nums[(s+j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_8 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∀ s, s < nums.val.length →
        ∃ j, j < nums.val.length - 1 ∧
          elt nums ((s + j) % nums.val.length) > elt nums ((s + j + 1) % nums.val.length) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∀ s, s < nums.val.length →
        ∃ j, j < nums.val.length - 1 ∧
          elt nums ((s + j) % nums.val.length) > elt nums ((s + j + 1) % nums.val.length)) := by
  sorry

/-- Let n = len(nums). Whenever the function returns true and not all elements of nums are equal (i.e., there exist i and j with 0 <= i < n, 0 <= j < n such that nums[i] != nums[j]), there is exactly one index i with 0 <= i < n such that nums[i] > nums[(i+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_9 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = true →
      (∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ elt nums i ≠ elt nums j) →
      ∃! i, i < nums.val.length ∧ DescendingAt nums i := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = true →
      (∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ elt nums i ≠ elt nums j) →
      ∃! i, i < nums.val.length ∧ DescendingAt nums i) := by
  sorry

/-- Let n = len(nums). If there exists an integer s with 0 <= s < n such that for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n], then the function returns true.
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_10 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    (∃ s, s < nums.val.length ∧ CycSortedFrom nums s) →
      Aegis.Check.check nums = ok true := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), (∃ s, s < nums.val.length ∧ CycSortedFrom nums s) →
      Aegis.Check.check nums = ok true) := by
  sorry

end AegisSpec.Check
