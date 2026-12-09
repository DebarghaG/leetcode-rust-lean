import Aegis.Check.Code.Funs
import Mathlib.Data.Nat.Count

/-
Proof of `spec_9` (check-if-array-is-sorted-and-rotated).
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

end AegisSpec.Check

section -- inlined from Aegis.Check.Code.CheckLoop

/-!
# Semantics of `Aegis.Check.check`

We show that `check nums = ok (fullCount ≤ 1)` where `fullCount` is the number
of indices `i < len` with `nums[i] > nums[(i+1) mod len]`.
-/

open Aegis.Check Aeneas

namespace Dev

/-- Value seen by `elt`-like match at a Nat index. -/
def eltV (nums : Aeneas.Std.Slice Std.I64) (j : ℕ) : ℤ :=
  match nums.val[j]? with
  | some x => x.val
  | none => 0

/-- Descent predicate at a Nat index. -/
def descPred (nums : Aeneas.Std.Slice Std.I64) (n : ℕ) (i : ℕ) : Bool :=
  decide (eltV nums i > eltV nums ((i + 1) % n))

/-- Number of descents among indices `i, i+1, ..., n-1`. -/
def auxCount (nums : Aeneas.Std.Slice Std.I64) (n : ℕ) (i : ℕ) : ℕ :=
  ((List.range (n - i)).filter (fun k => descPred nums n (i + k))).length

def fullCount (nums : Aeneas.Std.Slice Std.I64) : ℕ :=
  auxCount nums nums.val.length 0

/-- `index_usize` at an in-bounds `Usize` returns the element. -/
theorem index_usize_eq (nums : Aeneas.Std.Slice Std.I64) (i : Std.Usize)
    (h : i.val < nums.val.length) :
    Std.Slice.index_usize nums i = Std.Result.ok (nums.val[i.val]) := by
  unfold Std.Slice.index_usize
  have key : nums[i]? = some (nums.val[i.val]) := by
    show (nums.val)[i.val]? = some (nums.val[i.val])
    exact List.getElem?_eq_getElem h
  rw [key]

/-- Unfolding equation for one iteration of the loop. -/
theorem check_loop_eq (nums : Aeneas.Std.Slice Std.I64) (n : Std.Usize)
    (cnt : Std.I64) (i : Std.Usize) :
    check_loop nums n cnt i =
      (do let r ← check_loop.body nums n cnt i
          match r with
            | Std.ControlFlow.cont x => check_loop nums n x.1 x.2
            | Std.ControlFlow.done x => Std.Result.ok x) := by
  conv_lhs => unfold check_loop Aeneas.Std.loop
  conv_rhs => unfold check_loop
  dsimp only
  simp only [Prod.mk.eta]
  congr 1
  ext r
  match r with
  | Std.ControlFlow.cont x => rfl
  | Std.ControlFlow.done x => rfl

/-- The body, when `i < n`, returns `cont` with the incremented counter. -/
theorem check_loop_body_lt (nums : Aeneas.Std.Slice Std.I64) (n : Std.Usize)
    (cnt : Std.I64) (i : Std.Usize) (hi : i < n) :
    check_loop.body nums n cnt i =
      (do let i1 ← i + 1#usize
          let next ← i1 % n
          let i2 ← nums.index_usize i
          let i3 ← nums.index_usize next
          let cnt1 ← if i2 > i3 then cnt + 1#i64 else Std.Result.ok cnt
          Std.Result.ok (Std.ControlFlow.cont (cnt1, i1))) := by
  unfold check_loop.body
  rw [if_pos hi]

/-- `eltV` at a valid index equals the array value. -/
theorem eltV_eq (nums : Aeneas.Std.Slice Std.I64) (j : ℕ) (h : j < nums.val.length) :
    eltV nums j = nums.val[j] := by
  unfold eltV
  rw [List.getElem?_eq_getElem h]

/-- Recursion for `auxCount` at a strictly smaller index. -/
theorem auxCount_succ (nums : Aeneas.Std.Slice Std.I64) (n : ℕ) (i : ℕ) (hi : i < n) :
    auxCount nums n i =
      (if descPred nums n i then 1 else 0) + auxCount nums n (i + 1) := by
  unfold auxCount
  have hrange : n - i = (n - (i + 1)) + 1 := by omega
  rw [hrange, List.range_succ_eq_map, List.filter_cons]
  rw [show (i + 0) = i from by omega]
  have htail :
      ((List.map Nat.succ (List.range (n - (i + 1)))).filter
          (fun k => descPred nums n (i + k))).length =
        (List.filter (fun k => descPred nums n (i + 1 + k))
          (List.range (n - (i + 1)))).length := by
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro k _
    simp only [Function.comp_apply, Nat.succ_eq_add_one, add_assoc]
    congr 1
    omega
  by_cases hp : descPred nums n i = true <;>
    simp only [hp, if_true, if_false, Bool.false_eq_true,
      List.length_cons, htail] <;> omega

/-- The number of descents does not depend on trailing indices beyond `n`. -/
theorem auxCount_at_top (nums : Aeneas.Std.Slice Std.I64) (n : ℕ) :
    auxCount nums n n = 0 := by
  unfold auxCount
  simp

/-- In-bounds predicate for `Std.I64`: value lies in the representable range. -/
def ib64 (c : Std.I64) : Prop :=
  Std.IScalar.cMin Std.IScalarTy.I64 ≤ c.val ∧ c.val ≤ Std.IScalar.cMax Std.IScalarTy.I64

/-- The underlying value of a signed scalar literal is the given integer. -/
theorem intLiteral_val (x : ℤ) (hx0 : (0 : ℤ) ≤ x)
    (hx1 : x ≤ Std.IScalar.cMax Std.IScalarTy.I64) :
    (Std.I64.ofInt x ⟨by
      show Std.IScalar.cMin Std.IScalarTy.I64 ≤ x
      have e1 : Std.IScalar.cMin Std.IScalarTy.I64 = (-9223372036854775808 : ℤ) := rfl
      rw [e1]; omega, by
      show x ≤ Std.IScalar.cMax Std.IScalarTy.I64
      exact hx1⟩).val = x := by
  have hc2 : Std.IScalar.cMax Std.IScalarTy.I64 = (9223372036854775807 : ℤ) := rfl
  have hmod : (x % 2 ^ (64 : ℕ)).toNat = x.toNat := by
    have hx : x % 2 ^ (64 : ℕ) = x := by
      apply Int.emod_eq_of_lt
      · positivity
      · rw [hc2] at hx1; norm_num; omega
    rw [hx]
  unfold Std.I64.ofInt Std.IScalar.ofInt Std.IScalar.ofIntCore Std.IScalar.val Std.IScalar.bv
  simp only []
  rw [BitVec.toInt]
  show (if 2 * ((x % 2 ^ (64 : ℕ)).toNat) < 2 ^ 64 then ((x % 2 ^ (64 : ℕ)).toNat : ℤ) else _) = x
  rw [hmod, if_pos]
  · rw [Int.toNat_of_nonneg hx0]
  · norm_num; rw [hc2] at hx1; omega

/-- The bit-width of `I64` is `64`. -/
theorem i64_numBits : Std.IScalarTy.I64.numBits = 64 := rfl

/-- The bit-width of `Usize` is the platform word size. -/
theorem usize_numBits : Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl

/-- Increment one step in the Result scalar monad. -/
theorem add_one_eq (c : Std.I64) (hb : ib64 c)
    (hbx : (c.val : ℤ) + 1 ≤ Std.IScalar.cMax Std.IScalarTy.I64) :
    c + 1#i64 = Std.Result.ok (Std.I64.ofInt (c.val + 1) (by
      obtain ⟨h1, h2⟩ := hb
      refine ⟨?_, ?_⟩
      · show Std.IScalar.cMin Std.IScalarTy.I64 ≤ (c.val : ℤ) + 1
        have e1 : Std.IScalar.cMin Std.IScalarTy.I64 = (-9223372036854775808 : ℤ) := rfl
        rw [e1]; omega
      · show (c.val : ℤ) + 1 ≤ Std.IScalar.cMax Std.IScalarTy.I64
        have e2 : Std.IScalar.cMax Std.IScalarTy.I64 = (9223372036854775807 : ℤ) := rfl
        rw [e2]; exact hbx)) := by
  obtain ⟨h1, h2⟩ := hb
  have hbound : Std.IScalar.check_bounds Std.IScalarTy.I64 (c.val + 1) = true := by
    unfold Std.IScalar.check_bounds
    show decide (-2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ c.val + 1 ∧
      c.val + 1 < 2 ^ (Std.IScalarTy.I64.numBits - 1)) = true
    rw [decide_eq_true_eq, i64_numBits]
    have hlow : (-2 ^ ((64 : ℕ) - 1) : ℤ) = -9223372036854775808 := by norm_num
    have hhigh : (2 ^ ((64 : ℕ) - 1) : ℤ) = 9223372036854775808 := by norm_num
    rw [hlow, hhigh]
    have eMin : Std.IScalar.cMin Std.IScalarTy.I64 = (-9223372036854775808 : ℤ) := rfl
    have eMax : Std.IScalar.cMax Std.IScalarTy.I64 = (9223372036854775807 : ℤ) := rfl
    rw [eMin] at h1
    rw [eMax] at h2
    refine ⟨?_, ?_⟩
    · omega
    · omega
  show Std.IScalar.tryMk Std.IScalarTy.I64 (c.val + 1) = _
  unfold Std.IScalar.tryMk Std.IScalar.tryMkOpt
  rw [dif_pos hbound]
  congr 1

/-- Adding one in the `Usize` Result monad. -/
theorem usize_add_one (i : Std.Usize) (h : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits) :
    (i + 1#usize : Std.Result (Std.UScalar Std.UScalarTy.Usize)) =
      Std.Result.ok (Std.UScalar.ofNatCore (i.val + 1) h) := by
  unfold Aeneas.Std.instHAddUScalarResult Aeneas.Std.UScalar.add
  show Std.UScalar.tryMk _ (i.val + 1) = _
  unfold Std.UScalar.tryMk Std.UScalar.tryMkOpt
  have hb : Std.UScalar.check_bounds Std.UScalarTy.Usize (i.val + 1) = true := by
    unfold Std.UScalar.check_bounds
    show decide (i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits) = true
    rw [decide_eq_true_eq]; exact h
  rw [dif_pos hb]
  congr 1

/-- Modding in the `Usize` Result monad. -/
theorem usize_mod (u n : Std.Usize) (hn : n.val ≠ 0) :
    (u % n : Std.Result (Std.UScalar Std.UScalarTy.Usize)) =
      Std.Result.ok (⟨u.val % n.val, by
        have hu := Std.UScalar.hmax (ty := Std.UScalarTy.Usize) u
        have hnlt : n.val < 2 ^ Std.UScalarTy.Usize.numBits := by
          have := Std.UScalar.hmax (ty := Std.UScalarTy.Usize) n
          exact this
        have hlt : u.val % n.val < n.val := Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
        exact lt_of_lt_of_le hlt (le_of_lt hnlt)⟩ :
            Std.UScalar Std.UScalarTy.Usize) := by
  show u.rem n = _
  unfold Aeneas.Std.UScalar.rem
  have hn' : ((n.val : ℕ) != 0) = true := by simp [hn]
  split
  · congr 1
  · exact absurd hn' ‹¬ _›

/-- Small constants fit under the `Usize` bound. -/
theorem small_lt_two_pow (k : ℕ) (hk : k ≤ 100) :
    k < 2 ^ Std.UScalarTy.Usize.numBits := by
  calc k ≤ 100 := hk
    _ < 2 ^ 8 := by norm_num
    _ ≤ 2 ^ Std.UScalarTy.Usize.numBits :=
        Nat.pow_le_pow_right (by norm_num) System.Platform.eight_le_numBits

/-- Semantics of the loop: starting from index `i`, the counter accumulates the
number of descents in `[i, n)`.  The result is `ok v` where `v.val = cnt.val +
auxCount` and `v` lies in `[0, 100]`. -/
theorem check_loop_semantics (nums : Aeneas.Std.Slice Std.I64) (n : Std.Usize)
    (hn : n.val = nums.val.length) (hnub : n.val ≤ 100) :
    ∀ (i : Std.Usize), i.val ≤ n.val → ∀ (cnt : Std.I64), ib64 cnt →
      (0 : ℤ) ≤ cnt.val → cnt.val + (n.val - i.val) ≤ Std.IScalar.cMax Std.IScalarTy.I64 →
      ∃ v : Std.I64, ib64 v ∧ check_loop nums n cnt i = Std.Result.ok v ∧
        v.val = cnt.val + auxCount nums n.val i.val := by
  intro i
  induction d : (n.val - i.val) using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    intro hi cnt hcnt hc1 hob
    have hcmin : Std.IScalar.cMin Std.IScalarTy.I64 ≤ cnt.val := hcnt.1
    have hcmax : cnt.val ≤ Std.IScalar.cMax Std.IScalarTy.I64 := hcnt.2
    have eMin : Std.IScalar.cMin Std.IScalarTy.I64 = (-9223372036854775808 : ℤ) := rfl
    have eMax : Std.IScalar.cMax Std.IScalarTy.I64 = (9223372036854775807 : ℤ) := rfl
    rw [eMin] at hcmin; rw [eMax] at hcmax
    by_cases hlt : i.val < n.val
    · -- one descent step
      have hin : i < n := hlt
      have hbody := check_loop_body_lt nums n cnt i hin
      have heq := check_loop_eq nums n cnt i
      have hlen_i : i.val < nums.val.length := by rw [← hn]; exact hlt
      have hidx_i : nums.index_usize i = Std.Result.ok (nums.val[i.val]) :=
        index_usize_eq nums i hlen_i
      -- bounds facts
      have hiub : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits :=
        small_lt_two_pow _ (by omega)
      set iSucc : Std.Usize := Std.UScalar.ofNatCore (i.val + 1) hiub with hiSucc_def
      have hiSucc_val : iSucc.val = i.val + 1 := rfl
      -- the comparison index value, with value `(i.val + 1) % n.val`
      have hnext_lt : (i.val + 1) % n.val < n.val := Nat.mod_lt _ (by omega)
      have hnlt : n.val < 2 ^ Std.UScalarTy.Usize.numBits :=
        Std.UScalar.hmax (ty := Std.UScalarTy.Usize) n
      have hcmp_bound : (i.val + 1) % n.val < 2 ^ Std.UScalarTy.Usize.numBits :=
        lt_of_lt_of_le hnext_lt (le_of_lt hnlt)
      set cmp : Std.Usize := Std.UScalar.ofNatCore ((i.val + 1) % n.val) hcmp_bound with hcmp_def
      have hcmp_val : cmp.val = (i.val + 1) % n.val := rfl
      have hlen_cmp : cmp.val < nums.val.length := by
        rw [hcmp_val, ← hn]; exact hnext_lt
      have hidx_i' : nums.index_usize i = Std.Result.ok (nums.val[i.val]) := hidx_i
      have hidx_cmp : nums.index_usize cmp =
          Std.Result.ok (nums.val[cmp.val]) :=
        index_usize_eq nums _ hlen_cmp
      -- the descent decision compares the two values
      have hdesc : (nums.val[i.val] > nums.val[cmp.val]) ↔
          descPred nums n.val i.val := by
        have e1 : eltV nums i.val = nums.val[i.val] := eltV_eq nums i.val hlen_i
        have e2 : eltV nums ((i.val + 1) % n.val) = nums.val[cmp.val] := by
          rw [show ((i.val + 1) % n.val) = cmp.val from hcmp_val.symm]
          exact eltV_eq nums cmp.val hlen_cmp
        unfold descPred
        rw [e1, e2, decide_eq_true_eq]
        rfl
      -- n.val ≠ 0
      have hnne : n.val ≠ 0 := by omega
      -- `% n` on the successor yields the comparison index (in the Result monad)
      have hmod_succ :
          (iSucc % n : Std.Result (Std.UScalar Std.UScalarTy.Usize)) =
            Std.Result.ok cmp := by
        rw [hiSucc_def, hcmp_def]
        exact usize_mod (Std.UScalar.ofNatCore (i.val + 1) hiub) n hnne
      -- the incremented counter (a concrete `I64`) and its defining equation
      have hboundInc : Std.IScalar.cMin Std.IScalarTy.I64 ≤ cnt.val + 1 ∧
          cnt.val + 1 ≤ Std.IScalar.cMax Std.IScalarTy.I64 := by
        refine ⟨?_, ?_⟩
        · show Std.IScalar.cMin Std.IScalarTy.I64 ≤ cnt.val + 1
          have e1 : Std.IScalar.cMin Std.IScalarTy.I64 = (-9223372036854775808 : ℤ) := rfl
          rw [e1]; omega
        · show cnt.val + 1 ≤ Std.IScalar.cMax Std.IScalarTy.I64
          have e2 : Std.IScalar.cMax Std.IScalarTy.I64 = (9223372036854775807 : ℤ) := rfl
          rw [e2]; omega
      set cntInc : Std.I64 := Std.I64.ofInt (cnt.val + 1) hboundInc with hcntInc_def
      have hadd : cnt + 1#i64 = Std.Result.ok cntInc :=
        add_one_eq cnt hcnt hboundInc.2
      have hbI : Std.IScalar.check_bounds Std.IScalarTy.I64 (cnt.val + 1) = true := by
        unfold Std.IScalar.check_bounds
        show decide (-2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ cnt.val + 1 ∧
          cnt.val + 1 < 2 ^ (Std.IScalarTy.I64.numBits - 1)) = true
        rw [decide_eq_true_eq, i64_numBits]
        have hlow : (-2 ^ ((64 : ℕ) - 1) : ℤ) = -9223372036854775808 := by norm_num
        have hhigh : (2 ^ ((64 : ℕ) - 1) : ℤ) = 9223372036854775808 := by norm_num
        rw [hlow, hhigh]
        refine ⟨?_, ?_⟩
        · omega
        · omega
      have hcntInc_val : cntInc.val = cnt.val + 1 := by
        rw [hcntInc_def]
        have hc2 : Std.IScalar.cMax Std.IScalarTy.I64 = (9223372036854775807 : ℤ) := rfl
        exact intLiteral_val (cnt.val + 1) (by omega) (by rw [hc2]; omega)
      have hcntInc_ib : ib64 cntInc := by
        refine ⟨?_, ?_⟩
        · show Std.IScalar.cMin Std.IScalarTy.I64 ≤ cntInc.val
          rw [hcntInc_val]
          have e1 : Std.IScalar.cMin Std.IScalarTy.I64 = (-9223372036854775808 : ℤ) := rfl
          rw [e1]; omega
        · show cntInc.val ≤ Std.IScalar.cMax Std.IScalarTy.I64
          rw [hcntInc_val]
          have e2 : Std.IScalar.cMax Std.IScalarTy.I64 = (9223372036854775807 : ℤ) := rfl
          rw [e2]; omega
      -- small step bound for the recursive index `iSucc`
      have hstep : n.val - iSucc.val < n.val - i.val := by
        have h1 : iSucc.val = i.val + 1 := hiSucc_val
        have h2 : i.val < n.val := hlt
        omega
      by_cases hd : nums.val[i.val] > nums.val[cmp.val]
      · -- a descent at `i`
        have hdp : descPred nums n.val i.val = true := by rw [← hdesc]; exact hd
        -- the recursive call uses counter `cntInc`
        obtain ⟨v, hv_ib, hv_eq, hv_val⟩ :=
          ih (n.val - iSucc.val) (lt_of_lt_of_eq hstep d) iSucc (by omega) (by omega) cntInc hcntInc_ib (by omega) (by omega)
        refine ⟨v, hv_ib, ?_, ?_⟩
        · -- reduce the body: recursive call at iSucc with counter cntInc
          have hbody_eq : check_loop.body nums n cnt i =
              Std.Result.ok (Std.ControlFlow.cont (cntInc, iSucc)) := by
            rw [hbody]
            simp only [show (i + 1#usize : Std.Result (Std.UScalar Std.UScalarTy.Usize)) =
                  Std.Result.ok iSucc from (usize_add_one i hiub).trans (by rw [hiSucc_def]),
              hmod_succ, hidx_i, hidx_cmp, hadd, if_pos hd, Std.pure_bind]
          rw [heq, hbody_eq]
          simp only [Std.pure_bind]
          exact hv_eq
        · -- value equation
          rw [hv_val, auxCount_succ nums n.val i.val hlt, hdp, hiSucc_val, hcntInc_val]
          simp only [if_true]
          omega
      · -- no descent at `i`
        have hdp : descPred nums n.val i.val = false := by
          have : ¬ (descPred nums n.val i.val = true) := by
            rw [← hdesc]; exact hd
          simpa using this
        obtain ⟨v, hv_ib, hv_eq, hv_val⟩ :=
          ih (n.val - iSucc.val) (lt_of_lt_of_eq hstep d) iSucc (by omega) (by omega) cnt hcnt (by omega) (by omega)
        refine ⟨v, hv_ib, ?_, ?_⟩
        · have hbody_eq : check_loop.body nums n cnt i =
              Std.Result.ok (Std.ControlFlow.cont (cnt, iSucc)) := by
            rw [hbody]
            simp only [show (i + 1#usize : Std.Result (Std.UScalar Std.UScalarTy.Usize)) =
                  Std.Result.ok iSucc from (usize_add_one i hiub).trans (by rw [hiSucc_def]),
              hmod_succ, hidx_i, hidx_cmp, hadd, if_neg hd, Std.pure_bind]
          rw [heq, hbody_eq]
          simp only [Std.pure_bind]
          exact hv_eq
        · rw [hv_val, auxCount_succ nums n.val i.val hlt, hdp, hiSucc_val]
          norm_num
    · -- i.val = n.val, loop terminates
      have heqn : i.val = n.val := le_antisymm hi (not_lt.mp hlt)
      have htop : auxCount nums n.val i.val = 0 := by
        rw [heqn]; exact auxCount_at_top nums n.val
      have heq := check_loop_eq nums n cnt i
      refine ⟨cnt, hcnt, ?_, ?_⟩
      · rw [heq]
        have hnot : ¬ (i < n) := hlt
        have hbody_else : check_loop.body nums n cnt i =
            Std.Result.ok (Std.ControlFlow.done cnt) := by
          unfold check_loop.body
          rw [if_neg hnot]
        rw [hbody_else]
        simp only [Std.pure_bind]
      · rw [htop]; ring

/-- The value of `check` on a nonempty slice, in terms of `fullCount`. -/
theorem check_eq_fullCount (nums : Aeneas.Std.Slice Std.I64)
    (hlen : 0 < nums.val.length) (hnub : nums.val.length ≤ 100) :
    check nums = Std.Result.ok (decide (fullCount nums ≤ 1)) := by
  have hn_val : (Std.Slice.len nums).val = nums.val.length := rfl
  have hn_ne : Std.Slice.len nums ≠ 0#usize := by
    intro h
    have hz : (Std.Slice.len nums).val = 0 := by rw [h]; rfl
    omega
  unfold check
  rw [if_neg hn_ne]
  have hcmax : Std.IScalar.cMax Std.IScalarTy.I64 = (9223372036854775807 : ℤ) := rfl
  have h0val : (0#i64).val = 0 := rfl
  have h0uval : (0#usize).val = 0 := rfl
  have hib0 : ib64 (0#i64) := by
    refine ⟨?_, ?_⟩
    · show Std.IScalar.cMin Std.IScalarTy.I64 ≤ (0#i64).val
      have hcmin : Std.IScalar.cMin Std.IScalarTy.I64 = (-9223372036854775808 : ℤ) := rfl
      simp only [hcmin, h0val]; norm_num
    · show (0#i64).val ≤ Std.IScalar.cMax Std.IScalarTy.I64
      simp only [hcmax, h0val]; norm_num
  have hge0 : (0 : ℤ) ≤ (0#i64).val := by rw [h0val]
  have hbound :
      (0#i64).val + ((Std.Slice.len nums).val - (0#usize).val) ≤
        Std.IScalar.cMax Std.IScalarTy.I64 := by
    simp only [hcmax, h0val, h0uval]
    have hle : (Std.Slice.len nums).val ≤ 100 := hnub
    norm_num; omega
  obtain ⟨v, hv_ib, hv_eq, hv_val⟩ :=
    check_loop_semantics nums (Std.Slice.len nums) hn_val hnub (0#usize)
      (Nat.zero_le _) (0#i64) hib0 hge0 hbound
  -- fullCount = v.val
  have hfc : (fullCount nums : ℤ) = v.val := by
    rw [h0val, h0uval, zero_add] at hv_val
    have haux : auxCount nums (Std.Slice.len nums).val 0 = fullCount nums := rfl
    rw [hv_val, haux]
  -- reduce the bind
  rw [hv_eq]
  simp only [Std.pure_bind]
  congr 1
  have hvle : (v ≤ 1#i64 : Bool) = decide (v.val ≤ (1 : ℤ)) := rfl
  have hfcval : (v.val : ℤ) = (fullCount nums : ℤ) := hfc.symm
  rw [hvle]
  congr 1
  rw [hfcval]
  exact propext (by exact_mod_cast Iff.rfl)

/-- `fullCount` is the number of descent indices in `range n`. -/
theorem fullCount_filter (nums : Aeneas.Std.Slice Std.I64) :
    fullCount nums =
      ((List.range nums.val.length).filter
        (fun i => descPred nums nums.val.length i)).length := by
  unfold fullCount auxCount
  simp

/-- If there is no descent at any index, all elements are equal. -/
theorem all_eq_of_no_descent (nums : Aeneas.Std.Slice Std.I64)
    (hn : 0 < nums.val.length)
    (hno : ∀ i, i < nums.val.length →
      ¬ (eltV nums i > eltV nums ((i + 1) % nums.val.length))) :
    ∀ i, i < nums.val.length → eltV nums i = eltV nums 0 := by
  set n := nums.val.length with hn_def
  -- consecutive inequalities (non-strict)
  have hstep : ∀ i, i < n → eltV nums i ≤ eltV nums ((i + 1) % n) := by
    intro i hi
    by_contra h
    exact hno i hi (not_le.mp h)
  -- forward chain: a ≤ b for a ≤ b < n
  have hforward : ∀ d, ∀ i, i + d < n →
      eltV nums i ≤ eltV nums (i + d) := by
    intro d
    induction d with
    | zero => intro i hi; simp
    | succ k ih =>
      intro i hi
      have h1 : eltV nums i ≤ eltV nums (i + k) := ih i (by omega)
      have h2 : eltV nums (i + k) ≤ eltV nums ((i + k + 1) % n) :=
        hstep (i + k) (by omega)
      have heq : (i + k + 1) % n = i + (k + 1) := by
        have : i + k + 1 < n := hi
        rw [Nat.mod_eq_of_lt this]
        omega
      rw [heq] at h2
      exact le_trans h1 h2
  -- the wrap edge: eltV (n-1) ≤ eltV 0
  have hwrap : eltV nums (n - 1) ≤ eltV nums 0 := by
    have := hstep (n - 1) (by omega)
    have heq : (n - 1 + 1) % n = 0 := by
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]
    rw [heq] at this
    exact this
  -- chain from any index down to 0 via wrap: eltV i ≤ eltV (n-1) ≤ eltV 0
  have hback : ∀ i, i < n → eltV nums i ≤ eltV nums 0 := by
    intro i hi
    -- eltV i ≤ eltV (n-1) using forward chain of length (n-1-i)
    have hd : eltV nums i ≤ eltV nums (i + (n - 1 - i)) :=
      hforward (n - 1 - i) i (by omega)
    have heq : i + (n - 1 - i) = n - 1 := by omega
    rw [heq] at hd
    exact le_trans hd hwrap
  -- eltV 0 ≤ eltV i
  have hforward0 : ∀ i, i < n → eltV nums 0 ≤ eltV nums i := by
    intro i hi
    have := hforward i 0 (by omega)
    simpa using this
  intro i hi
  exact le_antisymm (hback i hi) (hforward0 i hi)

end Dev

end -- Aegis.Check.Code.CheckLoop

namespace AegisSpec.Check

/-- Let n = len(nums). Whenever the function returns true and not all elements of nums are equal (i.e., there exist i and j with 0 <= i < n, 0 <= j < n such that nums[i] != nums[j]), there is exactly one index i with 0 <= i < n such that nums[i] > nums[(i+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_9 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = true →
      (∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ elt nums i ≠ elt nums j) →
      ∃! i, i < nums.val.length ∧ DescendingAt nums i := by
  intro r hcheck hr hne
  classical
  have hlen : 0 < nums.val.length := hlen_lb
  -- check returns ok (decide (fullCount ≤ 1))
  have hval := Dev.check_eq_fullCount nums hlen hlen_ub
  rw [hcheck, hr] at hval
  -- hval : ok true = ok (decide (fullCount ≤ 1))
  have hle1 : Dev.fullCount nums ≤ 1 := by
    have := congrArg (fun b => b) hval
    simp only [Std.Result.ok.injEq] at this
    exact decide_eq_true_eq.mp this.symm
  -- there is at least one descent, otherwise all elements are equal
  have hge1 : 1 ≤ Dev.fullCount nums := by
    by_contra h
    push_neg at h
    -- no descent at any index
    have hno : ∀ i, i < nums.val.length →
        ¬ (Dev.eltV nums i > Dev.eltV nums ((i + 1) % nums.val.length)) := by
      intro i hi hgt
      have hdp : Dev.descPred nums nums.val.length i = true := by
        unfold Dev.descPred
        rw [decide_eq_true_eq]; exact hgt
      have hfc := Dev.fullCount_filter nums
      -- fullCount = count of descents; but we assumed fullCount = 0
      have hz : Dev.fullCount nums = 0 := by omega
      rw [hz] at hfc
      have hfilter : ((List.range nums.val.length).filter
          (fun i => Dev.descPred nums nums.val.length i)).length = 0 := hfc.symm
      -- the index i is in this filter
      have hmem : i ∈ (List.range nums.val.length).filter
          (fun i => Dev.descPred nums nums.val.length i) := by
        rw [List.mem_filter]
        exact ⟨List.mem_range.mpr hi, hdp⟩
      have := List.length_eq_zero_iff.mp hfilter
      rw [this] at hmem
      exact List.not_mem_nil hmem
    -- so all elements equal eltV nums 0
    have hall := Dev.all_eq_of_no_descent nums hlen hno
    obtain ⟨i, hi⟩ := hne
    obtain ⟨j, hilt, hjlt, hij⟩ := hi
    refine hij ?_
    have e1 := hall i hilt
    have e2 := hall j hjlt
    -- elt = eltV definitionally
    show Dev.eltV nums i = Dev.eltV nums j
    rw [e1, e2]
  have hfc1 : Dev.fullCount nums = 1 := by omega
  -- build the finset of descent indices
  set n := nums.val.length with hn_def
  have hcard : ((Finset.range n).filter (fun i => DescendingAt nums i)).card = 1 := by
    have hcc : ((Finset.range n).filter (fun i => DescendingAt nums i)).card
        = Nat.count (fun i => DescendingAt nums i) n :=
      (Nat.count_eq_card_filter_range (fun i => DescendingAt nums i) n).symm
    have hlist : ((List.range n).filter (fun i => Dev.descPred nums n i)).length
        = Nat.count (fun i => DescendingAt nums i) n := by
      rw [← List.countP_eq_length_filter]
      rfl
    have hfc := Dev.fullCount_filter nums
    rw [hfc] at hfc1
    rw [hcc, ← hlist]
    exact hfc1
  -- conclude existsUnique
  rw [Finset.card_eq_one] at hcard
  obtain ⟨a, ha⟩ := hcard
  have hmem : ∀ b, b ∈ (Finset.range n).filter (fun i => DescendingAt nums i) ↔ b = a := by
    intro b; rw [ha]; simp
  refine ⟨a, ?_, ?_⟩
  · have : a ∈ (Finset.range n).filter (fun i => DescendingAt nums i) := (hmem a).mpr rfl
    rw [Finset.mem_filter, Finset.mem_range] at this
    exact this
  · intro b hb
    have hbm : b ∈ (Finset.range n).filter (fun i => DescendingAt nums i) := by
      rw [Finset.mem_filter, Finset.mem_range]; exact hb
    exact (hmem b).mp hbm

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
