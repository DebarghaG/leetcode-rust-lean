import Aegis.Check.Code.Funs
import Mathlib.Data.List.Intervals

/-
Proof of `spec_10` (check-if-array-is-sorted-and-rotated).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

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
  sorry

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

/-- Number of descending positions in the half-open interval `[a, n)`. -/
def rangeDesc (nums : Slice Std.I64) (a n : ℕ) : ℕ :=
  ((List.Ico a n).filter (fun i => DescendingAt nums i)).length

theorem rangeDesc_eq_descentCount (nums : Slice Std.I64) :
    rangeDesc nums 0 nums.val.length = descentCount nums := by
  unfold rangeDesc descentCount
  congr 1
  rw [List.Ico.zero_bot]

/-- Recursion of `rangeDesc` at the head of the interval. -/
theorem rangeDesc_succ (nums : Slice Std.I64) (a n : ℕ) (h : a < n) :
    rangeDesc nums a n = (if DescendingAt nums a then 1 else 0) + rangeDesc nums (a+1) n := by
  unfold rangeDesc
  rw [List.Ico.eq_cons h, List.filter_cons]
  by_cases hc : DescendingAt nums a
  · simp only [hc, decide_eq_true_eq, if_true, List.length_cons, if_pos]; ring
  · simp only [hc, decide_eq_true_eq, if_false, if_neg]; ring

/-- In a cyclically-sorted-from-`s` array, the only possible descending position is the
    wraparound index `(s + (len - 1)) % len`. Hence there is at most one descending index. -/
theorem descentCount_le_one (nums : Slice Std.I64) (s : ℕ) (hsN : s < nums.val.length)
    (hs : CycSortedFrom nums s) :
    descentCount nums ≤ 1 := by
  set N := nums.val.length with hN
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · -- empty array: no descending positions
    have hz : descentCount nums = 0 := by
      show ((List.range N).filter (fun i => DescendingAt nums i)).length = 0
      rw [hN0]
      simp
    omega
  set w : ℕ := (s + (N - 1)) % N with hw
  -- Every descending index equals `w`.
  have key : ∀ i, i < N → DescendingAt nums i → i = w := by
    intro i hi hdesc
    by_contra hne
    -- position of `i` in the rotation starting at `s`
    set p : ℕ := (i + N - s) % N with hp
    have hiN : i + N - s = i + (N - s) := by omega
    have hppos : p < N := Nat.mod_lt _ (by omega)
    -- `p ≡ i + N - s [MOD N]`
    have hpcong : p ≡ i + N - s [MOD N] := by
      rw [hp]; exact Nat.mod_modEq _ _
    -- `(s + p) % N = i`
    have hmod1 : (s + p) % N = i := by
      have h2 : (s + p) ≡ s + (i + N - s) [MOD N] := hpcong.add_left s
      have h3 : s + (i + N - s) = i + N := by omega
      have hiN : (i + N) % N = i % N := Nat.add_mod_right i N
      have h4 : (s + p) % N = i % N := by
        rw [h3] at h2
        exact h2.trans hiN
      rw [h4, Nat.mod_eq_of_lt hi]
    -- `(s + p + 1) % N = (i + 1) % N`
    have hmod2 : (s + p + 1) % N = (i + 1) % N := by
      have h2 : (s + p + 1) ≡ s + (i + N - s) + 1 [MOD N] := (hpcong.add_left s).add_right 1
      have h3 : s + (i + N - s) + 1 = (i + 1) + N := by omega
      have hiN : ((i + 1) + N) % N = (i + 1) % N := Nat.add_mod_right (i + 1) N
      have h4 : (s + p + 1) % N = (i + 1) % N := by
        rw [h3] at h2
        exact h2.trans hiN
      exact h4
    -- `p < N - 1`, otherwise `i = w`
    have hp_lt : p < N - 1 := by
      rcases Nat.lt_or_ge p (N - 1) with h | h
      · exact h
      · -- p ≥ N - 1 and p < N forces p = N - 1, giving i = w
        exfalso
        have hp_eq : p = N - 1 := by omega
        apply hne
        -- then (s + p) % N = w
        have : w = (s + (N - 1)) % N := rfl
        rw [this, ← hp_eq]
        -- need (s + p) % N = (s + (N-1)) % N; but p = (i+N-s)%N. Use hmod1 reverse.
        -- Actually compute: i = (s+p)%N, and we want i = w. Show via p = N-1 that
        -- (s + (N-1)) % N = i. We have i = (s+p)%N = (s + (N-1))%N.
        rw [← hmod1, hp_eq]
    -- apply the sorted hypothesis at j = p
    have hstep := hs p hp_lt
    -- rewrite indices
    have e1 : (s + p) % N = i := hmod1
    have e2 : (s + p + 1) % N = (i + 1) % N := hmod2
    -- hstep : elt nums ((s+p)%N) ≤ elt nums ((s+p+1)%N)
    rw [e1, e2] at hstep
    -- hdesc : elt nums i > elt nums ((i+1)%N), contradiction
    exact absurd hstep (by simpa [DescendingAt] using not_le.mpr hdesc)
  -- The filtered list of descending indices is a subset of the singleton `[w]`.
  have hsub : ((List.range N).filter (fun i => DescendingAt nums i)) ⊆ [w] := by
    intro x hx
    rw [List.mem_filter] at hx
    obtain ⟨hxmem, hxpred⟩ := hx
    rw [List.mem_range] at hxmem
    rw [List.mem_singleton]
    exact key x hxmem (by simpa using hxpred)
  have hnodup : ((List.range N).filter (fun i => DescendingAt nums i)).Nodup :=
    (List.nodup_range).filter _
  have hle := hnodup.length_le_of_subset hsub
  have hdc : descentCount nums = ((List.range N).filter (fun i => DescendingAt nums i)).length := by
    rw [hN]; rfl
  rw [hdc]
  simpa using hle


theorem spec_10_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), (∃ s, s < nums.val.length ∧ CycSortedFrom nums s) →
      Aegis.Check.check nums = ok true) := by
  sorry

theorem loop_unfold {α : Type} {β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x
          match r with
            | ControlFlow.cont x => Aeneas.Std.loop body x
            | ControlFlow.done x => ok x : Result β) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

theorem slice_getElem?_eq (v : Slice Std.I64) (i : Std.Usize) :
    v[i]? = v.val[(i:ℕ)]? := by
  rfl

theorem index_usize_ok_lt (v : Slice Std.I64) (i : Std.Usize)
    (h : (i:ℕ) < v.val.length) :
    Slice.index_usize v i = ok (v.val[(i:ℕ)]) := by
  unfold Slice.index_usize
  have hv : v.val[(i:ℕ)]? = some (v.val[(i:ℕ)]) :=
    List.getElem?_eq_getElem h
  simp only [slice_getElem?_eq v i, hv]



/-- The `val` of `ofIntCore x` recovers `x` when `0 ≤ x < 2^63`. -/
theorem val_ofIntCore_nonneg (x : ℤ) (h : (0:ℤ) ≤ x ∧ x < 2^(63)) :
    (IScalar.ofIntCore (ty := IScalarTy.I64) x (by
      simp only [IScalarTy.numBits]
      constructor
      · have : (0:ℤ) ≤ 2^(64-1) := by positivity
        linarith [h.1]
      · simpa using h.2)).val = x := by
  unfold IScalar.ofIntCore IScalar.val
  simp only [IScalarTy.numBits]
  -- goal: (⟨(x % 2^64).toNat, _⟩ : BitVec 64).toInt = x
  have hx : x % 2 ^ 64 = x := by
    have hx2 : x < 2 ^ 64 := by nlinarith [h.1, h.2]
    have := Int.emod_eq_of_lt h.1 hx2
    simpa using this
  have htn : (x % 2 ^ 64).toNat = x.toNat := by rw [hx]
  have hlt : 2 * (x % 2 ^ 64).toNat < 2 ^ 64 := by
    rw [htn]
    have hxtoNat : x.toNat < 2 ^ 63 := by
      have hx2 : x < 2 ^ 63 := h.2
      have : x.toNat < (2 ^ 63 : ℤ).toNat := by
        rw [Int.toNat_lt_toNat (by positivity : (0:ℤ) < 2 ^ 63)]
        exact hx2
      simpa using this
    omega
  have heq : (⟨(x % 2 ^ 64).toNat, by omega⟩ : BitVec 64).toInt = ((x % 2 ^ 64).toNat : ℤ) :=
    BitVec.toInt_eq_toNat_of_lt hlt
  show (⟨(x % 2 ^ 64).toNat, _⟩ : BitVec 64).toInt = x
  rw [heq, htn, Int.toNat_of_nonneg h.1]
/-- For an in-range integer, `tryMk I64` succeeds. -/
theorem tryMk_I64_ok (x : ℤ) (h : (-2^(63):ℤ) ≤ x ∧ x < 2^(63)) :
    IScalar.tryMk IScalarTy.I64 x = ok (IScalar.ofIntCore x (by
      constructor
      · simpa using h.1
      · simpa using h.2)) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · show IScalar.check_bounds IScalarTy.I64 x = true
    unfold IScalar.check_bounds
    simp only [IScalarTy.numBits]
    rw [decide_eq_true_eq]
    exact h

/-- Adding two `Std.I64` values whose integer values sum in range succeeds,
with the result's `val` equal to the sum of the `val`s. -/
theorem I64_add_ok (a b : Std.I64) (h : (-2^(63):ℤ) ≤ a.val + b.val ∧ a.val + b.val < 2^(63)) :
    a + b = ok (IScalar.ofIntCore (a.val + b.val) (by
      constructor
      · simpa using h.1
      · simpa using h.2)) := by
  show IScalar.add a b = _
  unfold IScalar.add
  rw [tryMk_I64_ok (a.val + b.val) h]

/-- Value of a Usize `ofNatCore`. -/
theorem uscalar_val_ofNatCore (x : ℕ) (h : x < 2 ^ UScalarTy.Usize.numBits) :
    ((UScalar.ofNatCore (ty := UScalarTy.Usize) x h : Std.Usize).val) = x := by
  rfl

/-- Usize addition as a successful result, when the sum is in range. -/
theorem uscalar_add_eq_ok (x y : Std.Usize)
    (h : (x:ℕ) + (y:ℕ) < 2 ^ UScalarTy.Usize.numBits) :
    (x + y : Result Std.Usize) =
      ok (UScalar.ofNatCore (ty := UScalarTy.Usize) ((x:ℕ)+(y:ℕ))
        (by simpa using h)) := by
  show UScalar.add x y = _
  unfold UScalar.add
  rw [UScalar.tryMk]
  have hb : UScalar.check_bounds UScalarTy.Usize ((x:ℕ)+(y:ℕ)) = true := by
    unfold UScalar.check_bounds
    rw [decide_eq_true_eq]; exact h
  rw [UScalar.tryMkOpt, dif_pos hb]
  rfl

/-- Usize modulo as a successful result, when the divisor is nonzero. -/
theorem uscalar_mod_eq_ok (x y : Std.Usize) (hy : (y:ℕ) ≠ 0) :
    (x % y : Result Std.Usize) =
      ok (UScalar.ofNatCore (ty := UScalarTy.Usize) ((x:ℕ) % (y:ℕ))
        (by
          have h1 := Nat.mod_lt (x:ℕ) (Nat.pos_of_ne_zero hy)
          have h2 : (y:ℕ) < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax y
          omega)) := by
  show UScalar.rem x y = _
  unfold UScalar.rem
  have hy0 : (((y:ℕ) != 0) = true) := by
    simpa using hy
  rw [if_pos hy0]
  rfl

/-- Comparison of two `Std.I64` scalar values matches integer comparison of their `val`s. -/
theorem i64_gt_iff (x y : Std.I64) :
    (x > y) ↔ (x.val > y.val) := by
  show (GT.gt x y) ↔ _
  show (@GT.gt _ (@Aeneas.Std.instLTIScalar _) x y) ↔ _
  show ((x : ℤ) > (y : ℤ)) ↔ _
  rfl

/-- Comparison of two `Std.I64` scalar values matches integer comparison of their `val`s. -/
theorem i64_le_iff (x y : Std.I64) :
    (x ≤ y) ↔ (x.val ≤ y.val) := by
  show (LE.le x y) ↔ _
  show (@LE.le _ (@Aeneas.Std.instLEIScalar _) x y) ↔ _
  show ((x : ℤ) ≤ (y : ℤ)) ↔ _
  rfl

/-- The Usize built from a natural number below the width. -/
def uscalarIdx (a : ℕ) (h : a < 2 ^ UScalarTy.Usize.numBits) : Std.Usize :=
  UScalar.ofNatCore a h

theorem uscalarIdx_val (a : ℕ) (h : a < 2 ^ UScalarTy.Usize.numBits) :
    (uscalarIdx a h).val = a := uscalar_val_ofNatCore a h

-- Any natural number is below twice the width of `Usize` (the width is huge).
theorem usz_100 : ((100#usize : Std.Usize)).val = 100 := by rfl

theorem usize_width_bound : (100 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
  have h := UScalar.hmax (100#usize : Std.Usize)
  rwa [usz_100] at h

/-- Any natural number at most `100` is below the width of `Usize`. -/
theorem nat_lt_uscalar_width (a : ℕ) (ha : a ≤ 100) :
    a < 2 ^ UScalarTy.Usize.numBits := by
  have := usize_width_bound
  omega

theorem check_loop_eq (nums : Slice Std.I64) (n : Std.Usize) (hn : (n:ℕ) = nums.val.length)
    (hn100 : (n:ℕ) ≤ 100) :
    ∀ (f : ℕ) (cnt : Std.I64) (a : ℕ) (han : (a:ℕ) ≤ (n:ℕ)) (hf : (n:ℕ) - a ≤ f)
      (hcnt : (0:ℤ) ≤ cnt.val) (h100 : a ≤ 100) (hub : cnt.val + rangeDesc nums a n ≤ 100),
      ∃ c : Std.I64, Aegis.Check.check_loop nums n cnt (uscalarIdx a (nat_lt_uscalar_width a (by omega))) = ok c ∧
        (c.val = cnt.val + rangeDesc nums a n) ∧ (0 ≤ cnt.val) := by
  intro f
  induction f with
  | zero =>
    intro cnt a han hf hcnt h100 hub
    -- n - a ≤ 0 with a ≤ n forces a = n
    have hanq : a = (n:ℕ) := by omega
    refine ⟨cnt, ?_, ?_, hcnt⟩
    · -- loop terminates immediately: a < n is false
      rw [Aegis.Check.check_loop, loop_unfold]
      -- body: if uscalarIdx a < n then ... else ok (done cnt)
      have hlt : ¬ (uscalarIdx a (nat_lt_uscalar_width a (by omega)) < n) := by
        have ha : (uscalarIdx a (nat_lt_uscalar_width a (by omega)) : ℕ) = a :=
          uscalarIdx_val a (nat_lt_uscalar_width a (by omega))
        rw [show ((uscalarIdx a (nat_lt_uscalar_width a (by omega)) : Std.Usize) < n)
              ↔ ((uscalarIdx a (nat_lt_uscalar_width a (by omega)) : ℕ) < (n:ℕ)) from
              (UScalar.lt_equiv _ _)]
        rw [ha, hanq]
        omega
      simp only [Aegis.Check.check_loop.body, if_neg hlt, bind_ok]
    · -- rangeDesc nums n n = 0
      have : rangeDesc nums (n:ℕ) (n:ℕ) = 0 := by
        unfold rangeDesc
        rw [List.Ico.self_empty]
        simp
      rw [hanq]
      simp [this]
  | succ f ih =>
    intro cnt a han hf hcnt h100 hub
    by_cases han_lt : a < (n:ℕ)
    · -- step case
      -- bounds
      have hn_ne : (n:ℕ) ≠ 0 := by omega
      have ha_lt100 : a ≤ 100 := by omega
      have ha1_lt100 : a + 1 ≤ 100 := by omega
      have han1 : (a + 1 : ℕ) ≤ (n:ℕ) ∨ (a + 1 : ℕ) = (n:ℕ) + 1 := by omega
      -- value of i = uscalarIdx a
      have hai : (uscalarIdx a (nat_lt_uscalar_width a (by omega)) : ℕ) = a :=
        uscalarIdx_val a (nat_lt_uscalar_width a (by omega))
      -- i < n
      have hilt : uscalarIdx a (nat_lt_uscalar_width a (by omega)) < n := by
        rw [show ((uscalarIdx a (nat_lt_uscalar_width a (by omega)) : Std.Usize) < n)
              ↔ ((uscalarIdx a (nat_lt_uscalar_width a (by omega)) : ℕ) < (n:ℕ)) from
              (UScalar.lt_equiv _ _)]
        rw [hai]; exact han_lt
      have hw : (100 : ℕ) < 2 ^ UScalarTy.Usize.numBits := usize_width_bound
      have hmod_lt : (a + 1) % (n:ℕ) < (n:ℕ) := Nat.mod_lt _ (Nat.pos_of_ne_zero hn_ne)
      -- bounds for the +1 operation
      have hadd_bound : ((uscalarIdx a (nat_lt_uscalar_width a (by omega)) : ℕ)
          + ((1#usize : Std.Usize) : ℕ)) < 2 ^ UScalarTy.Usize.numBits := by
        have h1 : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
        rw [hai, h1]
        exact nat_lt_uscalar_width (a + 1) ha1_lt100
      -- result of i + 1
      have hstep1 : (uscalarIdx a (nat_lt_uscalar_width a (by omega)) + 1#usize :
          Result Std.Usize) =
          ok (uscalarIdx (a + 1) (nat_lt_uscalar_width (a + 1) ha1_lt100)) := by
        rw [uscalar_add_eq_ok _ _ hadd_bound]
        rfl
      -- result of i1 % n
      have hstep2 : (uscalarIdx (a + 1) (nat_lt_uscalar_width (a + 1) ha1_lt100) % n :
          Result Std.Usize) =
          ok (uscalarIdx ((a + 1) % (n:ℕ))
            (nat_lt_uscalar_width ((a + 1) % (n:ℕ)) (by omega))) := by
        rw [uscalar_mod_eq_ok _ _ hn_ne]
        congr 1
      -- index at i = uscalarIdx a
      have hstep3 : Slice.index_usize nums (uscalarIdx a (nat_lt_uscalar_width a (by omega))) =
          ok (nums.val[a]) := by
        have := index_usize_ok_lt nums (uscalarIdx a (nat_lt_uscalar_width a (by omega)))
          (by rw [hai, ← hn]; exact han_lt)
        exact this
      -- index at next = uscalarIdx (a+1) % n
      have hstep4 : Slice.index_usize nums
          (uscalarIdx ((a + 1) % (n:ℕ)) (nat_lt_uscalar_width ((a + 1) % (n:ℕ)) (by omega))) =
          ok (nums.val[(a + 1) % (n:ℕ)]) := by
        have := index_usize_ok_lt nums
          (uscalarIdx ((a + 1) % (n:ℕ)) (nat_lt_uscalar_width ((a + 1) % (n:ℕ)) (by omega)))
          (by rw [uscalarIdx_val, ← hn]; exact hmod_lt)
        exact this
      -- the comparison: i2 > i3 ↔ DescendingAt nums a
      have ha_lt : a < nums.val.length := by rw [← hn]; exact han_lt
      have hm_lt : (a + 1) % (n:ℕ) < nums.val.length := by
        rw [← hn]; exact hmod_lt
      have hcmp : (nums.val[a] > nums.val[(a + 1) % (n:ℕ)]) ↔ DescendingAt nums a := by
        unfold DescendingAt elt
        rw [← hn]
        rw [List.getElem?_eq_getElem ha_lt, List.getElem?_eq_getElem hm_lt]
        rfl
      -- bound proof for ofIntCore (cnt.val + 1)
      have hub' : cnt.val ≤ 100 := by
        have hrnn : (0:ℤ) ≤ (rangeDesc nums a n : ℤ) := by exact_mod_cast Nat.zero_le _
        linarith
      have hbnd : (-2^(63):ℤ) ≤ cnt.val + 1 ∧ cnt.val + 1 < 2^(63) := by
        have hpos : (0:ℤ) < 2^(63) := by positivity
        constructor
        · linarith [hcnt]
        · linarith [hub']
      -- the monadic addition used in the body succeeds with value cnt.val + 1
      have haddres : (cnt + 1#i64 : Result Std.I64) =
          ok (IScalar.ofIntCore (ty := IScalarTy.I64) (cnt.val + 1) hbnd) := by
        have := I64_add_ok cnt (1#i64) hbnd
        rw [this]; rfl
      -- value of ofIntCore (cnt.val + 1)
      have hval_oc : (IScalar.ofIntCore (ty := IScalarTy.I64) (cnt.val + 1) hbnd).val = cnt.val + 1 :=
        val_ofIntCore_nonneg (cnt.val + 1) ⟨by linarith [hcnt], by linarith [hub']⟩
      -- the value advanced by the loop body
      set V : Std.I64 :=
        if nums.val[a] > nums.val[(a + 1) % (n:ℕ)]
        then IScalar.ofIntCore (ty := IScalarTy.I64) (cnt.val + 1) hbnd
        else cnt with hVdef
      have hVval : V.val = cnt.val + (if DescendingAt nums a then 1 else 0) := by
        by_cases hd : DescendingAt nums a
        · have hc : nums.val[a] > nums.val[(a + 1) % (n:ℕ)] := hcmp.mpr hd
          rw [hVdef, if_pos hc, hval_oc, if_pos hd]
        · have hc : ¬ (nums.val[a] > nums.val[(a + 1) % (n:ℕ)]) := by
            simpa [hcmp] using hd
          rw [hVdef, if_neg hc, if_neg hd]; simp
      have hV_nonneg : (0:ℤ) ≤ V.val := by rw [hVval]; positivity
      have hV_hub : V.val + rangeDesc nums (a+1) n ≤ 100 := by
        have hrn : rangeDesc nums a n = (if DescendingAt nums a then 1 else 0)
            + rangeDesc nums (a+1) n := rangeDesc_succ nums a n han_lt
        have h1 : V.val = cnt.val + (if DescendingAt nums a then 1 else 0) := hVval
        have hsum : V.val + rangeDesc nums (a+1) n = cnt.val + rangeDesc nums a n := by
          rw [h1, hrn]; push_cast; ring
        rw [hsum]; exact hub
      -- reduce the body in the goal
      rw [Aegis.Check.check_loop, loop_unfold]
      -- compute the body value
      have hbody : Aegis.Check.check_loop.body nums n cnt
          (uscalarIdx a (nat_lt_uscalar_width a (by omega))) =
          ok (ControlFlow.cont (V,
            uscalarIdx (a + 1) (nat_lt_uscalar_width (a + 1) ha1_lt100))) := by
        simp only [Aegis.Check.check_loop.body]
        rw [if_pos hilt, hstep1]
        simp only [bind_ok]
        rw [hstep2]
        simp only [bind_ok]
        rw [hstep3]
        simp only [bind_ok]
        rw [hstep4]
        simp only [bind_ok]
        by_cases hc : nums.val[a] > nums.val[(a + 1) % (n:ℕ)]
        · rw [if_pos hc, haddres]
          simp only [bind_ok, hVdef, if_pos hc]
        · rw [if_neg hc]
          simp only [bind_ok, hVdef, if_neg hc]
      -- apply IH
      have hrec := ih V (a + 1) (by omega) (by omega) hV_nonneg ha1_lt100 hV_hub
      obtain ⟨c, hc_eq, hc_val⟩ := hrec
      refine ⟨c, ?_, ?_, hcnt⟩
      -- first goal: reduce the match on the pair, then the body, then close
      dsimp only
      rw [hbody]
      simp only [bind_ok]
      exact hc_eq

      -- final: c.val = cnt.val + rangeDesc nums a n
      have hcval := hc_val.1
      have hrn : rangeDesc nums a n = (if DescendingAt nums a then 1 else 0)
          + rangeDesc nums (a+1) n := rangeDesc_succ nums a n han_lt
      rw [hcval, hVval, hrn]
      push_cast
      ring
    · -- a = n, terminate immediately
      have hanq : a = (n:ℕ) := by omega
      refine ⟨cnt, ?_, ?_, hcnt⟩
      · rw [Aegis.Check.check_loop, loop_unfold]
        have hlt : ¬ (uscalarIdx a (nat_lt_uscalar_width a (by omega)) < n) := by
          have ha : (uscalarIdx a (nat_lt_uscalar_width a (by omega)) : ℕ) = a :=
            uscalarIdx_val a (nat_lt_uscalar_width a (by omega))
          rw [show ((uscalarIdx a (nat_lt_uscalar_width a (by omega)) : Std.Usize) < n)
                ↔ ((uscalarIdx a (nat_lt_uscalar_width a (by omega)) : ℕ) < (n:ℕ)) from
                (UScalar.lt_equiv _ _)]
          rw [ha, hanq]
          omega
        simp only [Aegis.Check.check_loop.body, if_neg hlt, bind_ok]
      · have : rangeDesc nums (n:ℕ) (n:ℕ) = 0 := by
          unfold rangeDesc
          rw [List.Ico.self_empty]; simp
        rw [hanq]; simp [this]

/-- Let n = len(nums). If there exists an integer s with 0 <= s < n such that for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n], then the function returns true.
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_10 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    (∃ s, s < nums.val.length ∧ CycSortedFrom nums s) →
      Aegis.Check.check nums = ok true := by
  intro hhyp
  obtain ⟨s, hs_lt, hs⟩ := hhyp
  -- the length as a `Std.Usize`
  set n : Std.Usize := Slice.len nums with hn_def
  have hn : (n : ℕ) = nums.val.length := rfl
  have hn100 : (n : ℕ) ≤ 100 := by rw [hn]; exact hlen_ub
  -- `0#usize` equals `uscalarIdx 0 _`
  have h0 : (0#usize : Std.Usize) = uscalarIdx 0 (nat_lt_uscalar_width 0 (by norm_num)) := by
    rfl
  -- bound: rangeDesc nums 0 n ≤ 100
  have hub : (0:ℤ) + rangeDesc nums 0 n ≤ 100 := by
    have hrnn : (0:ℤ) ≤ (rangeDesc nums 0 n : ℤ) := by exact_mod_cast Nat.zero_le _
    have hle1 : rangeDesc nums 0 n ≤ nums.val.length := by
      unfold rangeDesc
      calc ((List.Ico 0 nums.val.length).filter (fun i => DescendingAt nums i)).length
          ≤ (List.Ico 0 nums.val.length).length := List.length_filter_le _ _
        _ = nums.val.length := by rw [List.Ico.length]; simp
    have hle100 : rangeDesc nums 0 n ≤ 100 := le_trans hle1 hlen_ub
    have : (rangeDesc nums 0 n : ℤ) ≤ 100 := by exact_mod_cast hle100
    linarith
  obtain ⟨c, hc_eq, hc_val, _⟩ :=
    check_loop_eq nums n hn hn100 (nums.val.length) 0#i64 0
      (by simp [hn]) (by simp [hn]) (by norm_num) (by norm_num) hub
  -- rewrite check
  show Aegis.Check.check nums = ok true
  rw [Aegis.Check.check]
  -- n ≠ 0
  have hn_ne : n ≠ 0#usize := by
    intro hcontra
    have : (n : ℕ) = 0 := by rw [hcontra]; rfl
    rw [hn] at this
    omega
  rw [if_neg hn_ne]
  -- check_loop applied with initial i = 0#usize
  have hc_eq' : Aegis.Check.check_loop nums n 0#i64 (0#usize) = ok c := by
    rw [h0]; exact hc_eq
  rw [hc_eq']
  simp only [bind_ok]
  -- now goal: ok (c <= 1#i64) = ok true, i.e. c <= 1#i64
  have hc_le : c ≤ 1#i64 := by
    have hdc : rangeDesc nums 0 n = descentCount nums :=
      rangeDesc_eq_descentCount nums
    have hdescent : descentCount nums ≤ 1 :=
      descentCount_le_one nums s hs_lt hs
    have hcval : c.val = (rangeDesc nums 0 n : ℤ) := by rw [hc_val]; simp
    have hcval2 : c.val ≤ 1 := by
      rw [hcval, hdc]
      have : (descentCount nums : ℤ) ≤ 1 := by exact_mod_cast hdescent
      exact this
    rw [i64_le_iff]
    have h1val : (1#i64 : Std.I64).val = 1 := rfl
    rw [h1val]
    exact hcval2
  exact congrArg ok (decide_eq_true_eq.mpr hc_le)

end AegisSpec.Check
