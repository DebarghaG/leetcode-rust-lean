import Aegis.Check.Code.Funs

/-
Proof of `spec_8` (check-if-array-is-sorted-and-rotated).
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

end AegisSpec.Check

section -- inlined from Aegis.CheckLoop

open Aeneas Aeneas.Std Result ControlFlow

namespace AegisSpec.CheckLoop

/-- One unfolding step of `check_loop`. -/
theorem check_loop_step (nums : Slice Std.I64) (n : Std.Usize) (cnt : Std.I64) (i : Std.Usize) :
    Aegis.Check.check_loop nums n cnt i =
      (do let r ← Aegis.Check.check_loop.body nums n cnt i
          match r with
            | cont x =>
                loop (fun x => match x with | (c, j) => Aegis.Check.check_loop.body nums n c j) x
            | done x => ok x) := by
  conv_lhs => rw [Aegis.Check.check_loop, loop]
  dsimp only
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done c => rfl

/-- Value of `nums[j]`, defaulting to `0` when out of bounds. Equal to `elt`. -/
def eltV (nums : Slice Std.I64) (j : ℕ) : ℤ :=
  match nums.val[j]? with
  | some x => x.val
  | none => 0

/-- A descent position: `nums[j] > nums[(j+1) mod n]`. -/
@[reducible] def DescentAt (nums : Slice Std.I64) (j : ℕ) : Prop :=
  eltV nums j > eltV nums ((j + 1) % nums.val.length)

/-- Number of descent positions in `[i, n)`. -/
def descInRate (nums : Slice Std.I64) (n i : ℕ) : ℕ :=
  ((List.range (n - i)).filter (fun k => decide (DescentAt nums (i + k)))).length

/-- `2 ^ numBits` is huge, so small naturals are in bounds. -/
theorem numBits_bound : 100 < 2 ^ UScalarTy.Usize.numBits := by
  have hb := (System.Platform.getNumBits ()).property
  have heq : UScalarTy.Usize.numBits = ((System.Platform.getNumBits () : ℕ)) := by rfl
  set k : ℕ := ((System.Platform.getNumBits () : ℕ)) with hk
  rw [heq]
  have h32 : 32 ≤ k := by rw [hk]; rcases hb with h|h <;> omega
  calc 100 < 2^32 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h32

/-- In-bounds addition of `Std.Usize` values. -/
theorem uscalar_add_eq (a b : Std.Usize) (h : a.val + b.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (r : Std.Usize), a + b = ok r ∧ r.val = a.val + b.val := by
  have hbound : UScalar.check_bounds UScalarTy.Usize (a.val + b.val) = true := by
    unfold UScalar.check_bounds; simpa using h
  have hab : a + b = UScalar.tryMk UScalarTy.Usize (a.val + b.val) := rfl
  rw [hab]
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dif_pos hbound]
  refine ⟨UScalar.ofNatCore (a.val + b.val) (by simpa using h), ?_, rfl⟩
  rfl

/-- In-bounds addition with successor. -/
theorem uscalar_succ_eq (a : Std.Usize) (h : a.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (r : Std.Usize), a + 1#usize = ok r ∧ r.val = a.val + 1 := by
  have := uscalar_add_eq a (1#usize) (by simpa using h)
  obtain ⟨r, hr, hv⟩ := this
  exact ⟨r, hr, hv⟩

/-- Value read via `index_usize` equals `eltV` when the index is in bounds. -/
theorem index_usize_eq (nums : Slice Std.I64) (u : Std.Usize) (hu : u.val < nums.val.length) :
    ∃ x : Std.I64, Slice.index_usize nums u = ok x ∧ (↑x : ℤ) = eltV nums u.val := by
  have hget : nums.val[u.val]? = some (nums.val[u.val]) := List.getElem?_eq_getElem hu
  refine ⟨nums.val[u.val], ?_, ?_⟩
  · rw [Slice.index_usize]; simp [hget]
  · unfold eltV; rw [hget]

/-- In-bounds value of `Std.Usize` modulo. -/
theorem uscalar_mod_eq (x y : Std.Usize) (hy : y.val ≠ 0) :
    ∃ r : Std.Usize, x % y = ok r ∧ r.val = x.val % y.val := by
  have hxy : x % y = x.rem y := rfl
  have hcond : (y.val != 0) = true := by simp [hy]
  rw [hxy, UScalar.rem, if_pos hcond]
  refine ⟨⟨x.val % y.val, ?_⟩, ?_, ?_⟩
  · exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero hy)) (le_of_lt (UScalar.hmax y))
  · rfl
  · rfl

/-- `tryMkOpt` value lemma helper: `toNat` of an encoded BitVec. -/
theorem toFin_toNat_aux {n : ℕ} (m : ℕ) (hm : m < 2^n) :
    ({ toFin := ⟨m, hm⟩ } : BitVec n).toNat = m := rfl

/-- Value of `ofIntCore` for a nonnegative integer. -/
theorem ofIntCore_val (x : ℤ) (h0 : 0 ≤ x) (h : x < 2 ^ (64 - 1)) :
    (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) x
        ⟨by show (-(2:ℤ) ^ 63 ≤ x); omega, by show x < 2 ^ (64 - 1); exact h⟩).val = x := by
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val Aeneas.Std.IScalar.bv
  simp only [BitVec.toInt, toFin_toNat_aux]
  have hxmod : x % 2 ^ IScalarTy.I64.numBits = x := by
    apply Int.emod_eq_of_lt
    · omega
    · have : (2:ℤ) ^ 63 = 2 ^ (64 - 1) := by norm_num
      have hnb : IScalarTy.I64.numBits = 64 := rfl
      rw [hnb]; omega
  rw [hxmod]
  have hxnat : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h0
  have hnb : IScalarTy.I64.numBits = 64 := rfl
  have hlt : 2 * x.toNat < 2 ^ IScalarTy.I64.numBits := by
    rw [hnb]; omega
  rw [if_pos hlt, hxnat]

/-- Monadic addition of two `I64` values reduces to `tryMk` of the sum of values. -/
theorem i64_add_aux (a b : Std.I64) :
    (a + b : Result Std.I64) =
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val + b.val) := rfl

/-- Adding `1` to an `I64` in bounds, as a Result. -/
theorem i64_add_one (a : Std.I64) (ha0 : 0 ≤ a.val) (ha : a.val + 1 ≤ 2 ^ 63 - 1) :
    ∃ c : Std.I64, (a + (1#i64) : Result Std.I64) = ok c ∧ c.val = a.val + 1 := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore (a.val + 1)
      ⟨by show -(2:ℤ) ^ 63 ≤ a.val + 1; omega, by show a.val + 1 < 2 ^ (64 - 1); omega⟩, ?_, ?_⟩
  · rw [i64_add_aux]
    have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64
        (a.val + (1#i64 : Std.I64).val) = true := by
      unfold Aeneas.Std.IScalar.check_bounds
      have hnb : IScalarTy.I64.numBits = 64 := rfl
      rw [hnb]
      simp only [decide_eq_true_eq]
      have h1val : ((1#i64 : Std.I64)).val = 1 := rfl
      rw [h1val]; constructor <;> omega
    unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos hb]
    rfl
  · exact ofIntCore_val (a.val + 1) (by omega) (by omega)

/-- One step of the loop body, computed when `i < n`. -/
theorem body_step (nums : Slice Std.I64) (n : Std.Usize) (cnt : Std.I64) (i : Std.Usize)
    (hin : i < n) (hlen : n.val ≤ 100) (hlenEq : n.val = nums.val.length)
    (hcnt_lb : 0 ≤ cnt.val) (hcnt_ub : cnt.val + 1 ≤ 2 ^ 63 - 1) :
    ∃ (c : Std.I64) (r : Std.Usize),
      Aegis.Check.check_loop.body nums n cnt i = ok (cont (c, r)) ∧
      c.val = cnt.val + (if eltV nums i.val > eltV nums (((i.val + 1) % n.val)) then 1 else 0) ∧
      r.val = i.val + 1 := by
  have hinval : i.val < n.val := hin
  have hn0 : n.val ≠ 0 := by omega
  have hi1n : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have : i.val + 1 ≤ n.val := by omega
    calc i.val + 1 ≤ n.val := this
      _ ≤ 100 := hlen
      _ < 2 ^ UScalarTy.Usize.numBits := numBits_bound
  obtain ⟨i1, hi1, hi1v⟩ := uscalar_succ_eq i hi1n
  -- the next index used in the body is (i1 % n)
  obtain ⟨nj, hnj, hnjv⟩ := uscalar_mod_eq i1 n hn0
  have hnjlt : nj.val < n.val := by rw [hnjv]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)
  have hnjlt' : nj.val < nums.val.length := by rw [← hlenEq]; exact hnjlt
  obtain ⟨xnext, hxnext, hxnextv⟩ := index_usize_eq nums nj hnjlt'
  obtain ⟨xi, hxi, hxiv⟩ := index_usize_eq nums i (by rw [← hlenEq]; exact hinval)
  unfold Aegis.Check.check_loop.body
  rw [if_pos hin, hi1, hxi]
  simp only [hnj, hxnext, bind_ok]
  rcases Classical.em (xi > xnext) with hgt | hle
  · -- descent case
    obtain ⟨c, hc_eq, hc_val⟩ := i64_add_one cnt hcnt_lb hcnt_ub
    have hcond : (eltV nums i.val > eltV nums (((i.val + 1) % n.val)) : Prop) = (xi > xnext) := by
      rw [← hxiv, ← hi1v, ← hnjv, ← hxnextv]
      rfl
    refine ⟨c, i1, ?_, ?_, hi1v⟩
    · simp only [if_pos hgt, hc_eq, bind_ok]
    · rw [if_pos (hcond ▸ hgt), hc_val]
  · -- no-descent case
    have hcond : (eltV nums i.val > eltV nums (((i.val + 1) % n.val)) : Prop) = (xi > xnext) := by
      rw [← hxiv, ← hi1v, ← hnjv, ← hxnextv]
      rfl
    refine ⟨cnt, i1, ?_, ?_, hi1v⟩
    · simp only [if_neg hle, bind_ok]
    · rw [if_neg (fun h => hle (hcond ▸ h))]
      norm_num

/-- Recursion for `descInRate` at an in-range index. -/
theorem descInRate_succ (nums : Slice Std.I64) (n i : ℕ) (hi : i < n) :
    descInRate nums n i =
      (if DescentAt nums i then 1 else 0) + descInRate nums n (i + 1) := by
  have hsub : n - i = (n - (i + 1)) + 1 := by omega
  conv_lhs => rw [descInRate, hsub, List.range_succ_eq_map, List.filter_cons]
  have htail : ((List.map Nat.succ (List.range (n - (i + 1)))).filter
        (fun k => decide (DescentAt nums (i + k)))).length
      = ((List.range (n - (i + 1))).filter (fun k => decide (DescentAt nums (i + 1 + k)))).length := by
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro x hx
    simp only [Function.comp]
    congr 2
    omega
  have hzero : i + 0 = i := Nat.add_zero i
  by_cases hd : DescentAt nums i
  · have hd0 : decide (DescentAt nums (i + 0)) = true := by
      rw [hzero]; simp [hd]
    rw [if_pos hd0, List.length_cons, htail, if_pos hd]
    unfold descInRate; omega
  · have hd0 : decide (DescentAt nums (i + 0)) = false := by
      rw [hzero]; simp [hd]
    rw [if_neg (by rw [hd0]; simp), htail, if_neg hd]
    unfold descInRate; omega

/-- Characterization of `check_loop` in terms of `descInRate`, by strong induction
    on the remaining length `n - i`. -/
theorem check_loop_eq (nums : Slice Std.I64) (n : Std.Usize) (cnt : Std.I64) (i : Std.Usize)
    (hlen : n.val ≤ 100) (hlenEq : n.val = nums.val.length)
    (hi : i.val ≤ n.val)
    (hinv : cnt.val + descInRate nums n.val i.val ≤ n.val)
    (hcnt_lb : 0 ≤ cnt.val) :
    ∃ v : Std.I64, Aegis.Check.check_loop nums n cnt i = ok v ∧ v.val = cnt.val + descInRate nums n.val i.val := by
  -- strong induction on the gap
  have key : ∀ m, ∀ (cnt : Std.I64) (i : Std.Usize),
      n.val - i.val = m → i.val ≤ n.val →
      cnt.val + descInRate nums n.val i.val ≤ n.val → 0 ≤ cnt.val →
      ∃ v : Std.I64, Aegis.Check.check_loop nums n cnt i = ok v ∧
        v.val = cnt.val + descInRate nums n.val i.val := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro cnt i hgap hi hinv hlb
      by_cases hin : i.val < n.val
      · -- one step
        have hcnt_ub : cnt.val + 1 ≤ 2 ^ 63 - 1 := by
          have hd : descInRate nums n.val i.val ≤ n.val - i.val := by
            unfold descInRate
            calc ((List.range (n.val - i.val)).filter _).length
                ≤ (List.range (n.val - i.val)).length := List.length_filter_le _ _
              _ = n.val - i.val := List.length_range
          omega
        obtain ⟨c, r, hbody, hc_val, hr_val⟩ :=
          body_step nums n cnt i hin hlen hlenEq hlb hcnt_ub
        -- the gap strictly decreases
        have hgap' : n.val - r.val < m := by
          rw [hr_val]; omega
        have hi' : r.val ≤ n.val := by rw [hr_val]; omega
        have hr1 : descInRate nums n.val r.val = descInRate nums n.val (i.val + 1) := by
          rw [hr_val]
        have hinv' : c.val + descInRate nums n.val r.val ≤ n.val := by
          rw [hc_val]
          -- descInRate (i) = (if descent then 1 else 0) + descInRate (i+1)
          have hrec := descInRate_succ nums n.val i.val hin
          have hle : i.val + 1 ≤ n.val := by omega
          have hd : descInRate nums n.val i.val = (if DescentAt nums i.val then 1 else 0)
              + descInRate nums n.val (i.val + 1) := hrec
          -- cnt.val + (0 or 1) + descInRate(i+1) ≤ n.val
          have hcval : c.val = cnt.val + (if eltV nums i.val > eltV nums (((i.val + 1) % n.val)) then 1 else 0) := hc_val
          -- relate DescentAt with the if-condition (n.val = nums.val.length)
          have hcond : (eltV nums i.val > eltV nums (((i.val + 1) % n.val)) : Prop)
              ↔ DescentAt nums i.val := by
            unfold DescentAt; rw [hlenEq]
          by_cases hdsc : DescentAt nums i.val
          · rw [if_pos (hcond.mpr hdsc)] at hcval
            simp only [if_pos hdsc] at hd
            rw [hr1]; omega
          · rw [if_neg (fun h => hdsc (hcond.mp h))] at hcval
            simp only [if_neg hdsc] at hd
            rw [hr1]; omega
        have hlb' : 0 ≤ c.val := by rw [hc_val]; positivity
        obtain ⟨v, hvi, hvv⟩ := ih (n.val - r.val) hgap' c r rfl hi' hinv' hlb'
        -- combine
        refine ⟨v, ?_, ?_⟩
        · rw [check_loop_step, hbody]
          simp only [bind_ok]
          exact hvi
        · -- value: v.val = c.val + descInRate(r) = (cnt + 0/1) + descInRate(i+1)
          have hrec := descInRate_succ nums n.val i.val hin
          have hr1 : descInRate nums n.val r.val = descInRate nums n.val (i.val + 1) := by
            rw [hr_val]
          have hcval : c.val = cnt.val + (if eltV nums i.val > eltV nums (((i.val + 1) % n.val)) then 1 else 0) := hc_val
          have hcond : (eltV nums i.val > eltV nums (((i.val + 1) % n.val)) : Prop)
              ↔ DescentAt nums i.val := by
            unfold DescentAt; rw [hlenEq]
          rw [hvv, hcval, hr1, hrec]
          by_cases hdsc : DescentAt nums i.val
          · rw [if_pos (hcond.mpr hdsc), if_pos hdsc]; push_cast; ring
          · rw [if_neg (fun h => hdsc (hcond.mp h)), if_neg hdsc]; push_cast; ring
      · -- termination
        have hge : n.val ≤ i.val := by omega
        have hieq : i.val = n.val := le_antisymm hi hge
        have hd0 : descInRate nums n.val i.val = 0 := by
          unfold descInRate
          have hz : n.val - i.val = 0 := by omega
          rw [hz, List.range_zero]
          rfl
        refine ⟨cnt, ?_, ?_⟩
        · rw [check_loop_step]
          have hbody : Aegis.Check.check_loop.body nums n cnt i = ok (done cnt) := by
            unfold Aegis.Check.check_loop.body
            have hnlt : ¬ (i < n) := by
              intro h; exact hin h
            rw [if_neg hnlt]
          rw [hbody]
          simp only [bind_ok]
        · rw [hd0]; omega
  exact key (n.val - i.val) cnt i rfl hi hinv hcnt_lb

/-- `Slice.len` value equals the underlying list length. -/
theorem slice_len_val (nums : Slice Std.I64) :
    (Slice.len nums).val = nums.val.length := rfl

/-- I64 `≤` as a Bool compares values. -/
theorem i64_le_val (a b : Std.I64) :
    ((a ≤ b : Bool) = true) ↔ a.val ≤ b.val := by
  rw [show ((a ≤ b : Bool)) = decide (a.val ≤ b.val) from rfl, decide_eq_true_eq]

/-- Characterization of `check` in terms of `descInRate`. -/
theorem check_eq (nums : Slice Std.I64) (hlen_lb : 1 ≤ nums.val.length)
    (hlen_ub : nums.val.length ≤ 100) :
    ∃ r : Bool, Aegis.Check.check nums = ok r ∧
      (r = true ↔ descInRate nums (Slice.len nums).val 0 ≤ 1) := by
  set n : Std.Usize := Slice.len nums with hn
  have hnval : n.val = nums.val.length := slice_len_val nums
  have hn0 : n ≠ 0#usize := by
    intro h
    have : n.val = 0 := by rw [h]; rfl
    rw [hnval] at this; omega
  unfold Aegis.Check.check
  rw [if_neg hn0]
  obtain ⟨v, hv, hvv⟩ :=
    check_loop_eq nums n (0#i64) (0#usize) (by rw [hnval]; exact hlen_ub) hnval
      (by simp) (by
        have h0 : (0#i64 : Std.I64).val = 0 := rfl
        have h0u : (0#usize : Std.Usize).val = 0 := rfl
        rw [h0, h0u, zero_add]
        have hd : descInRate nums n.val 0 ≤ n.val := by
          unfold descInRate
          calc ((List.range (n.val - 0)).filter _).length
              ≤ (List.range (n.val - 0)).length := List.length_filter_le _ _
            _ = n.val - 0 := List.length_range
        omega) (by simp)
  refine ⟨v ≤ 1#i64, ?_, ?_⟩
  · rw [hv]; simp only [bind_ok]
  · have hvval : v.val = descInRate nums n.val 0 := by rw [hvv]; simp
    have h1 : (1#i64 : Std.I64).val = 1 := rfl
    rw [i64_le_val, hvval, h1]
    constructor <;> intro h <;> omega

/-- The set of descent positions in `[0, n)`, as a list. -/
def descentList (nums : Slice Std.I64) (n : ℕ) : List ℕ :=
  (List.range n).filter (fun k => decide (DescentAt nums k))

theorem descInRate_eq_descentList_length (nums : Slice Std.I64) (n : ℕ) :
    descInRate nums n 0 = (descentList nums n).length := by
  unfold descInRate descentList
  congr 1
  apply List.filter_congr
  intro x _
  simp

/-- Membership in the descent list. -/
theorem mem_descentList (nums : Slice Std.I64) (n p : ℕ) :
    p ∈ descentList nums n ↔ p < n ∧ DescentAt nums p := by
  unfold descentList
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by simp [h2]⟩

/-- Combinatorial core: if there are at least two descents, then for every
    window start `s < n` there is an in-range `j` witnessing a descent. -/
theorem descent_in_window (nums : Slice Std.I64) (n : ℕ) (hlenEq : n = nums.val.length)
    (hn : 1 ≤ n) (hcount : 2 ≤ descInRate nums n 0) (s : ℕ) (hs : s < n) :
    ∃ j, j < n - 1 ∧
      eltV nums ((s + j) % n) > eltV nums ((s + j + 1) % n) := by
  -- n ≥ 2 since there are at least two descents
  have hn2 : 2 ≤ n := by
    have hle : (descentList nums n).length ≤ n := by
      unfold descentList
      calc ((List.range n).filter _).length ≤ (List.range n).length :=
            List.length_filter_le _ _
        _ = n := List.length_range
    rw [← descInRate_eq_descentList_length] at hle
    omega
  -- the excluded residue
  set excl : ℕ := (s + (n - 1)) % n with hexcl
  -- at least one descent differs from `excl`
  have hgt : 1 ≤ (descentList nums n).length := by
    rw [← descInRate_eq_descentList_length]; omega
  -- find a descent p ≠ excl
  have hexists : ∃ p, p ∈ descentList nums n ∧ p ≠ excl := by
    by_contra hcon
    push_neg at hcon
    -- every descent equals excl, and the list is nodup (subset of range), so length ≤ 1
    have hsub : descentList nums n ⊆ [excl] := by
      intro p hp
      simp only [List.mem_singleton]
      exact hcon p hp
    have hnodup : (descentList nums n).Nodup := by
      unfold descentList
      apply List.Nodup.filter
      exact List.nodup_range
    have hle := hnodup.length_le_of_subset hsub
    have hlen1 : ([excl] : List ℕ).length = 1 := rfl
    rw [hlen1] at hle
    have heq : descInRate nums n 0 = (descentList nums n).length :=
      descInRate_eq_descentList_length nums n
    omega
  obtain ⟨p, hp, hpe⟩ := hexists
  rw [mem_descentList] at hp
  obtain ⟨hpn, hpdesc⟩ := hp
  -- define j
  set j : ℕ := (p + n - s) % n with hj
  -- the key congruence: (s + j) % n = p
  have hqeq : (s + j) % n = p := by
    have hpn' : p % n = p := Nat.mod_eq_of_lt hpn
    -- r ≡ p + n - s  (mod n)
    have hrmod : ((p + n - s) % n) ≡ (p + n - s) [MOD n] := (Nat.mod_modEq _ _)
    -- s + j ≡ s + (p+n-s) (mod n)
    have h1 : (s + j) ≡ (s + (p + n - s)) [MOD n] := by
      rw [hj]; exact Nat.ModEq.add_left s hrmod
    -- s + (p+n-s) = p + n
    have hsum : s + (p + n - s) = p + n := by omega
    have h2 : (s + j) ≡ (p + n) [MOD n] := by rw [← hsum]; exact h1
    -- p + n ≡ p (mod n)
    have h3 : (p + n) ≡ p [MOD n] := by
      have : (p + n) % n = (p + n) % n := rfl
      have hn0 : n ≠ 0 := by omega
      unfold Nat.ModEq
      rw [Nat.add_mod_right, hpn']
    have h4 : (s + j) ≡ p [MOD n] := h2.trans h3
    unfold Nat.ModEq at h4
    rw [h4, hpn']
  refine ⟨j, ?_, ?_⟩
  · -- j < n - 1
    have hjlt : j < n := Nat.mod_lt _ (by omega)
    have hjne : j ≠ n - 1 := by
      intro hjcontra
      apply hpe
      rw [hexcl]
      have hh := hqeq
      rw [hjcontra] at hh
      exact hh.symm
    omega
  · -- the descent condition at position (s+j)%n
    have hqeq2 : (s + j + 1) % n = (p + 1) % n := by
      have hstep : (s + j + 1) % n = ((s + j) % n + 1 % n) % n := by
        conv_lhs => rw [Nat.add_mod]
      have h1n : (1 : ℕ) % n = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hstep, h1n, hqeq]
    rw [hqeq, hqeq2]
    have hdes := hpdesc
    unfold DescentAt at hdes
    rw [hlenEq]
    exact hdes

end AegisSpec.CheckLoop

end -- Aegis.CheckLoop

namespace AegisSpec.Check

/-- Let n = len(nums). Whenever the function returns false, for every integer s with 0 <= s < n there exists an index j with 0 <= j < n-1 such that nums[(s+j) mod n] > nums[(s+j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_8 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∀ s, s < nums.val.length →
        ∃ j, j < nums.val.length - 1 ∧
          elt nums ((s + j) % nums.val.length) > elt nums ((s + j + 1) % nums.val.length) := by
  intro r hcheck hr_false s hs
  obtain ⟨r', hcheck', hiff⟩ := AegisSpec.CheckLoop.check_eq nums hlen_lb hlen_ub
  have hrr : r = r' := by
    have h1 : (ok r : Aeneas.Std.Result Bool) = ok r' := by rw [← hcheck, ← hcheck']
    exact Result.ok.injEq ▸ h1
  have hnot : ¬ (AegisSpec.CheckLoop.descInRate nums (Slice.len nums).val 0 ≤ 1) := by
    rw [← hiff]
    intro h
    rw [← hrr] at h
    rw [hr_false] at h
    exact absurd h (by decide)
  have hcount : 2 ≤ AegisSpec.CheckLoop.descInRate nums nums.val.length 0 := by
    have hsl := AegisSpec.CheckLoop.slice_len_val nums
    rw [hsl] at hnot
    omega
  obtain ⟨j, hj, hgt⟩ :=
    AegisSpec.CheckLoop.descent_in_window nums nums.val.length rfl hlen_lb hcount s hs
  exact ⟨j, hj, hgt⟩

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
