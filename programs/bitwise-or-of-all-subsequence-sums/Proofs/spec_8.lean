import Aegis.SubsequenceSumOr.Code.Funs

/-
Proof of `spec_8` (bitwise-or-of-all-subsequence-sums).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.SubsequenceSumOr.subsequence_sum_or`

LeetCode problem `bitwise-or-of-all-subsequence-sums`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.SubsequenceSumOr

namespace AegisSpec.SubsequenceSumOr

def vals (nums : Slice Std.I64) : List Int := nums.val.map (fun x => x.val)

def total (nums : Slice Std.I64) : Int := (vals nums).sum

def subsetSum (nums : Slice Std.I64) (S : Finset ℕ) : Int :=
  ∑ i ∈ S, (vals nums).getD i 0

def nthBit (x : Int) (b : ℕ) : Int := (x / 2 ^ b) % 2

def ior (a b : Int) : Int := Int.ofNat (a.toNat ||| b.toNat)

/-- Let T = sum_{i=0}^{n-1} nums[i]. For each subset S of the index set {0,...,n-1}, define sum(S) = sum_{i in S} nums[i], with the empty subset giving 0. The function returns a result r such that r >= 0 and, for every integer b with 0 <= b < 63, the b-th bit of r (that is, floor(r / 2^b) mod 2) is 1 if and only if there exists a subset S of {0,...,n-1} for which the b-th bit of sum(S) is 1. Equivalently, r is the bitwise OR of all values sum(S) over all subsets S of indices.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_1 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∃ r : Std.I64, subsequence_sum_or nums = ok r ∧ 0 ≤ r.val ∧
      ∀ b : ℕ, b < 63 →
        (nthBit r.val b = 1 ↔
          ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧
            nthBit (subsetSum nums S) b = 1) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∃ r : Std.I64, subsequence_sum_or nums = ok r ∧ 0 ≤ r.val ∧
      ∀ b : ℕ, b < 63 →
        (nthBit r.val b = 1 ↔
          ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧
            nthBit (subsetSum nums S) b = 1)) := by
  sorry

/-- Whenever the input satisfies the preconditions, the function returns a result r; it never fails (no panic, no out-of-bounds access, and no signed 64-bit overflow).
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_2 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∃ r : Std.I64, subsequence_sum_or nums = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∃ r : Std.I64, subsequence_sum_or nums = ok r) := by
  sorry

/-- Whenever the function returns a result r, 0 <= r.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_3 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r → 0 ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r → 0 ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, for every integer b with 0 <= b < 63, if 2^b > T where T = sum_{i=0}^{n-1} nums[i], then the b-th bit of r is 0.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_4 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ b : ℕ, b < 63 → (2 : Int) ^ b > total nums → nthBit r.val b = 0 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ b : ℕ, b < 63 → (2 : Int) ^ b > total nums → nthBit r.val b = 0) := by
  sorry

/-- Whenever the function returns a result r, if nums[i] = 0 for every i with 0 <= i < n, then r = 0.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_5 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      (∀ i : ℕ, i < nums.val.length → (vals nums).getD i 0 = 0) → r.val = 0 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      (∀ i : ℕ, i < nums.val.length → (vals nums).getD i 0 = 0) → r.val = 0) := by
  sorry

/-- Whenever the function returns a result r, if n = 1, then r = nums[0].
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_6 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      nums.val.length = 1 → r.val = (vals nums).getD 0 0 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      nums.val.length = 1 → r.val = (vals nums).getD 0 0) := by
  sorry

/-- Whenever the function returns a result r, for every subset S of {0,...,n-1}, if sum(S) = sum_{i in S} nums[i], then (sum(S) | r) = r; equivalently, every bit that is 1 in sum(S) is also 1 in r.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_7 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ S : Finset ℕ, S ⊆ Finset.range nums.val.length →
        ∀ b : ℕ, b < 63 → nthBit (subsetSum nums S) b = 1 → nthBit r.val b = 1 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ S : Finset ℕ, S ⊆ Finset.range nums.val.length →
        ∀ b : ℕ, b < 63 → nthBit (subsetSum nums S) b = 1 → nthBit r.val b = 1) := by
  sorry

theorem usize_numBits_big : (100001 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
  have hpb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hpb]
  rcases System.Platform.numBits_eq with h32 | h64 <;>
    first | (rw [h32]; norm_num) | (rw [h64]; norm_num)

theorem usize_add_val (i : Std.Usize)
    (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ j : Std.Usize, (i + 1#usize : Result Std.Usize) = ok j ∧ j.val = i.val + 1 := by
  have hb : UScalar.check_bounds UScalarTy.Usize (i.val + 1) = true := by
    unfold UScalar.check_bounds
    rw [decide_eq_true_eq]
    omega
  refine ⟨⟨i.val + 1, by omega⟩, ?_, rfl⟩
  show UScalar.add i (1#usize) = ok (⟨i.val + 1, by omega⟩ : Std.Usize)
  show ofOption (UScalar.tryMkOpt UScalarTy.Usize (i.val + 1)) Error.integerOverflow = _
  unfold UScalar.tryMkOpt
  rw [dif_pos hb]
  rfl

theorem ofIntCore_val (v : Int) (hlo : -(2:Int)^(IScalarTy.I64.numBits-1) ≤ v)
    (hhi : v < 2^(IScalarTy.I64.numBits-1)) :
    (IScalar.ofIntCore v ⟨hlo, hhi⟩).val = v := by
  have h64 : IScalarTy.I64.numBits = 64 := rfl
  have hpow : (2:ℤ) ^ IScalarTy.I64.numBits = 18446744073709551616 := by rw [h64]; norm_num
  have hpow63 : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 9223372036854775808 := by rw [h64]; norm_num
  rw [hpow63] at hlo hhi
  unfold IScalar.ofIntCore IScalar.val
  simp only []
  rw [BitVec.toInt_eq_toNat_cond]
  have h2pos : (0:ℤ) < 2 ^ IScalarTy.I64.numBits := by positivity
  have hposmod : (0:ℤ) ≤ v % 2 ^ IScalarTy.I64.numBits := Int.emod_nonneg v (by positivity)
  have hltmod : v % 2 ^ IScalarTy.I64.numBits < 2 ^ IScalarTy.I64.numBits :=
    Int.emod_lt_of_pos v h2pos
  show (if 2 * (v % 2 ^ IScalarTy.I64.numBits).toNat < 2 ^ IScalarTy.I64.numBits then
        ((v % 2 ^ IScalarTy.I64.numBits).toNat : Int)
      else ((v % 2 ^ IScalarTy.I64.numBits).toNat : Int) - (2:ℤ) ^ IScalarTy.I64.numBits) = v
  have hmodval : ((v % 2 ^ IScalarTy.I64.numBits).toNat : Int) = v % 2 ^ IScalarTy.I64.numBits := by
    rw [Int.toNat_of_nonneg hposmod]
  rw [hmodval]
  by_cases hv : 0 ≤ v
  · have hmod : v % 2 ^ IScalarTy.I64.numBits = v := by
      rw [hpow]; omega
    rw [hmod]
    have hvtoNat : v.toNat < 2 ^ 63 := by
      have : (v.toNat : Int) < 2 ^ 63 := by
        rw [Int.toNat_of_nonneg hv]; norm_num; exact hhi
      exact_mod_cast this
    have hcond : 2 * v.toNat < 2 ^ IScalarTy.I64.numBits := by
      have h64n : (2:ℕ) ^ IScalarTy.I64.numBits = 2 ^ 64 := by rw [show IScalarTy.I64.numBits = 64 from rfl]
      rw [h64n]; omega
    rw [if_pos hcond]
  · push_neg at hv
    have hmod : v % 2 ^ IScalarTy.I64.numBits = v + 18446744073709551616 := by
      rw [hpow]; omega
    rw [hmod]
    have hcond : ¬ 2 * (v + 18446744073709551616).toNat < 2 ^ IScalarTy.I64.numBits := by
      have h64n : (2:ℕ) ^ IScalarTy.I64.numBits = 2 ^ 64 := by rw [show IScalarTy.I64.numBits = 64 from rfl]
      rw [h64n]
      have h0 : (0:ℤ) ≤ v + 18446744073709551616 := by omega
      have hnat : (9223372036854775808 : ℕ) ≤ (v + 18446744073709551616).toNat := by
        have heq : ((v + 18446744073709551616).toNat : Int) = v + 18446744073709551616 :=
          Int.toNat_of_nonneg h0
        have hge : (9223372036854775808 : Int) ≤ ((v + 18446744073709551616).toNat : Int) := by
          rw [heq]; omega
        exact_mod_cast hge
      omega
    rw [if_neg hcond]
    show v + 18446744073709551616 - (2:ℤ) ^ IScalarTy.I64.numBits = v
    rw [hpow]; ring

theorem i64_add_val (a b : Std.I64)
    (hlo : -(2:Int)^(IScalarTy.I64.numBits-1) ≤ a.val + b.val)
    (hhi : a.val + b.val < 2^(IScalarTy.I64.numBits-1)) :
    ∃ v : Std.I64, (a + b : Result Std.I64) = ok v ∧ v.val = a.val + b.val := by
  refine ⟨IScalar.ofIntCore (a.val + b.val) ⟨hlo, hhi⟩, ?_, ofIntCore_val _ hlo hhi⟩
  have hb : IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true := by
    rw [show IScalar.check_bounds IScalarTy.I64 (a.val + b.val)
        = decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val + b.val ∧
            a.val + b.val < 2 ^ (IScalarTy.I64.numBits - 1)) from rfl]
    rw [decide_eq_true_eq]; exact ⟨hlo, hhi⟩
  show IScalar.add a b = ok (IScalar.ofIntCore (a.val + b.val) ⟨hlo, hhi⟩)
  show ofOption (IScalar.tryMkOpt IScalarTy.I64 (a.val + b.val)) Error.integerOverflow = _
  unfold IScalar.tryMkOpt
  rw [dif_pos hb]
  rfl

theorem loop_unfold {α β : Type} (f : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop f x = f x >>= fun y =>
      match y with
        | ControlFlow.cont z => Aeneas.Std.loop f z
        | ControlFlow.done z => ok z := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

open AegisSpec.SubsequenceSumOr in
theorem getD_vals_eq (nums : Slice Std.I64) (i : ℕ) (h : i < nums.val.length) :
    (vals nums).getD i 0 = (nums.val[i]'h).val := by
  unfold vals
  have hlen : i < (nums.val.map (fun x => x.val)).length := by
    simpa using h
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map]

theorem subsetSum_singleton (nums : Slice Std.I64) (i : ℕ) :
    subsetSum nums {i} = (vals nums).getD i 0 := by
  unfold subsetSum
  simp

theorem getD_nonneg (nums : Slice Std.I64)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000)
    (i : ℕ) (h : i < nums.val.length) :
    0 ≤ (vals nums).getD i 0 :=
  (hbdd i h).1

theorem getD_le (nums : Slice Std.I64)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000)
    (i : ℕ) (h : i < nums.val.length) :
    (vals nums).getD i 0 ≤ 1000000000 :=
  (hbdd i h).2

theorem subsetSum_range_succ (nums : Slice Std.I64) (j : ℕ) :
    subsetSum nums (Finset.range (j + 1))
      = subsetSum nums (Finset.range j) + (vals nums).getD j 0 := by
  unfold subsetSum
  rw [Finset.sum_range_succ]

theorem list_sum_eq_sum_range {M : Type} [AddCommMonoid M] (l : List M) (d : M) :
    ∑ k ∈ Finset.range l.length, l.getD k d = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons]
    rw [Finset.sum_range_succ']
    have h0 : (a :: t).getD 0 d = a := by
      rw [List.getD_eq_getElem?_getD]
      simp
    rw [h0]
    have hsum : ∑ k ∈ Finset.range t.length, (a :: t).getD (k + 1) d
        = ∑ k ∈ Finset.range t.length, t.getD k d := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      rw [show k + 1 = k.succ from rfl, List.getElem?_cons_succ]
    rw [hsum, ih]
    rw [List.sum_cons]
    abel

theorem total_eq_sum_range (nums : Slice Std.I64) :
    total nums = ∑ k ∈ Finset.range nums.val.length, (vals nums).getD k 0 := by
  unfold total
  have h := (list_sum_eq_sum_range (vals nums) 0).symm
  rw [show (vals nums).length = nums.val.length from by simp [vals]] at h
  exact h

theorem subsetSum_range_len (nums : Slice Std.I64) :
    subsetSum nums (Finset.range nums.val.length) = total nums := by
  unfold subsetSum
  rw [total_eq_sum_range]

theorem total_le (nums : Slice Std.I64)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000)
    (hn2 : nums.val.length ≤ 100000) :
    total nums ≤ 100000000000000 := by
  rw [total_eq_sum_range]
  have hbound : ∀ k ∈ Finset.range nums.val.length,
      (vals nums).getD k 0 ≤ 1000000000 := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact getD_le nums hbdd k hk
  have hle : ∑ k ∈ Finset.range nums.val.length, (vals nums).getD k 0
      ≤ ∑ _k ∈ Finset.range nums.val.length, (1000000000 : Int) :=
    Finset.sum_le_sum hbound
  have heq : ∑ _k ∈ Finset.range nums.val.length, (1000000000 : Int)
      = (nums.val.length : Int) * 1000000000 := by
    rw [Finset.sum_const, Finset.card_range]
    simp
  rw [heq] at hle
  have hcast : (nums.val.length : Int) ≤ 100000 := by exact_mod_cast hn2
  have hpos : (0 : Int) ≤ (nums.val.length : Int) := by positivity
  calc ∑ k ∈ Finset.range nums.val.length, (vals nums).getD k 0
      ≤ (nums.val.length : Int) * 1000000000 := hle
    _ ≤ 100000 * 1000000000 := by nlinarith
    _ = 100000000000000 := by norm_num

theorem subsetSum_range_mono (nums : Slice Std.I64)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000)
    (j : ℕ) (hj : j ≤ nums.val.length) :
    subsetSum nums (Finset.range j) ≤ total nums := by
  rw [total_eq_sum_range]
  unfold subsetSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono hj
  · intro k hk1 _
    rw [Finset.mem_range] at hk1
    exact getD_nonneg nums hbdd k hk1

theorem i64_val_eq_toNat (x : Std.I64) (hx : 0 ≤ x.val) :
    x.val = (x.bv.toNat : Int) ∧ x.bv.toNat < 2 ^ 63 := by
  have hlt : x.bv.toNat < 2 ^ IScalarTy.I64.numBits :=
    BitVec.toNat_lt_twoPow_of_le (le_refl 64)
  have h64 : IScalarTy.I64.numBits = 64 := rfl
  rw [h64] at hlt
  have hxv : x.val = x.bv.toInt := rfl
  have hpos : 2 * x.bv.toNat < 2 ^ 64 := by
    have hpp := BitVec.toInt_pos_iff (w := 64) (x := x.bv)
    rw [← hxv] at hpp
    exact hpp.mp hx
  have hlt63 : x.bv.toNat < 2 ^ 63 := by omega
  refine ⟨?_, hlt63⟩
  have := BitVec.toInt_eq_toNat_of_lt (n := 64) (x := x.bv) (by omega)
  rw [hxv, this]

theorem i64_or_nonneg (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) :
    0 ≤ (a ||| b).val := by
  have hav := i64_val_eq_toNat a ha
  have hbv := i64_val_eq_toNat b hb
  set A := a.bv.toNat with hA
  set B := b.bv.toNat with hB
  have hA63 : A < 2 ^ 63 := hav.2
  have hB63 : B < 2 ^ 63 := hbv.2
  have hor : (a ||| b).val = ((A ||| B : ℕ) : Int) := by
    have horbv : (a ||| b).bv = a.bv ||| b.bv := rfl
    have hval : (a ||| b).val = (a ||| b).bv.toInt := rfl
    rw [hval, horbv, BitVec.toInt_eq_toNat_cond]
    have hlt : (a.bv ||| b.bv).toNat < 2 ^ IScalarTy.I64.numBits :=
      BitVec.toNat_lt_twoPow_of_le (le_refl _)
    have hc : 2 * (a.bv ||| b.bv).toNat < 2 ^ IScalarTy.I64.numBits := by
      have h64 : IScalarTy.I64.numBits = 64 := rfl
      rw [h64]
      have hbnd : (a.bv ||| b.bv).toNat < 2 ^ 63 := by
        rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow hA63 hB63
      omega
    rw [if_pos hc, BitVec.toNat_or]
  rw [hor]; positivity

theorem i64_nthBit_eq_toNat (x : Std.I64) (hx : 0 ≤ x.val) (b : ℕ) :
    nthBit x.val b = ((x.bv.toNat / 2 ^ b) % 2 : ℕ) := by
  have hval := (i64_val_eq_toNat x hx).1
  unfold nthBit
  rw [hval]
  rw [show ((2 : Int) ^ b) = ((2 ^ b : ℕ) : Int) by push_cast; ring]
  push_cast [Int.natCast_div, Int.natCast_mod]
  ring

theorem i64_or_nthBit (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val)
    (c : ℕ) (hc : nthBit (a ||| b).val c = 1) :
    nthBit a.val c = 1 ∨ nthBit b.val c = 1 := by
  have hav := i64_val_eq_toNat a ha
  have hbv := i64_val_eq_toNat b hb
  set A := a.bv.toNat with hA
  set B := b.bv.toNat with hB
  have horNat : (a ||| b).bv.toNat = (A ||| B : ℕ) := by
    have horbv : (a ||| b).bv = a.bv ||| b.bv := rfl
    rw [horbv, BitVec.toNat_or]
  rw [i64_nthBit_eq_toNat (a ||| b) (i64_or_nonneg a b ha hb) c, horNat] at hc
  rw [i64_nthBit_eq_toNat a ha c, i64_nthBit_eq_toNat b hb c]
  have hor2 := Nat.testBit_or A B c
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq] at hor2
  have hpA : A / 2 ^ c % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hpB : B / 2 ^ c % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hpAB : (A ||| B) / 2 ^ c % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hcAB : (A ||| B) / 2 ^ c % 2 = 1 := by exact_mod_cast hc
  rw [hcAB] at hor2
  have hgoal : A / 2 ^ c % 2 = 1 ∨ B / 2 ^ c % 2 = 1 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨hA, hB⟩ := hcon
    have hA0 : A / 2 ^ c % 2 = 0 := by omega
    have hB0 : B / 2 ^ c % 2 = 0 := by omega
    rw [hA0, hB0] at hor2
    simp at hor2
  rcases hgoal with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

theorem slice_index_usize_inbounds (nums : Slice Std.I64) (i : Std.Usize)
    (h : i.val < nums.val.length) :
    nums.index_usize i = ok (nums.val[i.val]) := by
  unfold Slice.index_usize
  have hge : nums[i]? = some (nums.val[i.val]) := by
    show (nums.val : List Std.I64)[(i : ℕ)]? = some (nums.val[(i : ℕ)])
    exact List.getElem?_eq_getElem h
  rw [hge]

theorem body_reduction_good (nums : Slice Std.I64) (n : Std.Usize) (ans sum : Std.I64)
    (i : Std.Usize) (h : i < n) (hlen : i.val < nums.val.length)
    (sv : Std.I64) (hsv : (sum + nums.val[i.val] : Result Std.I64) = ok sv)
    (iv : Std.Usize) (hiv : (i + 1#usize : Result Std.Usize) = ok iv) :
    subsequence_sum_or_loop.body nums n ans sum i
      = ok (ControlFlow.cont
          ((ans ||| nums.val[i.val]) ||| sv, sv, iv)) := by
  unfold subsequence_sum_or_loop.body
  rw [if_pos h]
  rw [slice_index_usize_inbounds nums i hlen]
  have hlift1 : (lift (ans ||| nums.val[i.val]) : Result Std.I64)
      = ok (ans ||| nums.val[i.val]) := rfl
  have hlift2 : (lift ((ans ||| nums.val[i.val]) ||| sv) : Result Std.I64)
      = ok ((ans ||| nums.val[i.val]) ||| sv) := rfl
  simp only [lift, hlift2, hsv, hiv, bind_ok]

theorem loop_correct (nums : Slice Std.I64) (n : Std.Usize)
    (hnlen : n.val = nums.val.length)
    (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ (k : ℕ) (i : Std.Usize) (ans sum : Std.I64),
      i.val + k = n.val →
      sum.val = subsetSum nums (Finset.range i.val) →
      (∀ b, nthBit ans.val b = 1 →
        ∃ S : Finset ℕ, S ⊆ Finset.range i.val ∧
          nthBit (subsetSum nums S) b = 1) →
      0 ≤ ans.val →
      subsequence_sum_or_loop nums ans sum n i = ok r →
      ∀ b : ℕ, b < 63 → nthBit r.val b = 1 →
        ∃ S : Finset ℕ, S ⊆ Finset.range n.val ∧
          nthBit (subsetSum nums S) b = 1 := by
  intro k
  induction k with
  | zero =>
    intro i ans sum hik hsum hbit hans hloop b hb hbr
    have hin : i.val = n.val := by omega
    have hnotlt : ¬ (i < n) := by
      intro hlt
      have : i.val < n.val := hlt
      omega
    have hbody : subsequence_sum_or_loop.body nums n ans sum i
        = ok (ControlFlow.done ans) := by
      unfold subsequence_sum_or_loop.body
      rw [if_neg hnotlt]
    have heval : subsequence_sum_or_loop nums ans sum n i = ok ans := by
      rw [subsequence_sum_or_loop, loop_unfold]
      dsimp only
      rw [hbody]
      simp only [bind_tc_ok]
    rw [heval] at hloop
    have hr : r = ans := (Result.ok_injective hloop).symm
    subst hr
    obtain ⟨S, hSsub, hSbit⟩ := hbit b hbr
    refine ⟨S, ?_, hSbit⟩
    exact hSsub.trans (Finset.range_mono (le_of_eq hin))
  | succ k ih =>
    intro i ans sum hik hsum hbit hans hloop b hb hbr
    have hilen : i.val < nums.val.length := by omega
    have hin : i.val < n.val := by omega
    have hnotlt : i < n := by
      show i.val < n.val; exact hin
    have subsetSum_nonneg : ∀ j, j ≤ nums.val.length →
        0 ≤ subsetSum nums (Finset.range j) := by
      intro j hj
      unfold subsetSum
      apply Finset.sum_nonneg
      intro x hx
      rw [Finset.mem_range] at hx
      exact getD_nonneg nums hbdd x (lt_of_lt_of_le hx hj)
    have hsumnn : 0 ≤ sum.val := by
      rw [hsum]; exact subsetSum_nonneg i.val (le_of_lt hilen)
    set x : Std.I64 := nums.val[i.val] with hxdef
    have hxnn : 0 ≤ x.val := by
      have := getD_nonneg nums hbdd i.val hilen
      rw [getD_vals_eq nums i.val hilen] at this
      exact this
    have hxle : x.val ≤ 1000000000 := by
      have := getD_le nums hbdd i.val hilen
      rw [getD_vals_eq nums i.val hilen] at this
      exact this
    have hsumx_le : sum.val + x.val ≤ 100000000000000 := by
      have hmono : subsetSum nums (Finset.range i.val) + x.val
          = subsetSum nums (Finset.range (i.val + 1)) := by
        rw [subsetSum_range_succ, ← getD_vals_eq nums i.val hilen]
      have hle_total : subsetSum nums (Finset.range (i.val + 1)) ≤ total nums :=
        subsetSum_range_mono nums hbdd (i.val + 1) (by omega)
      have htot := total_le nums hbdd hn2
      calc sum.val + x.val = subsetSum nums (Finset.range i.val) + x.val := by rw [hsum]
        _ = subsetSum nums (Finset.range (i.val + 1)) := hmono
        _ ≤ total nums := hle_total
        _ ≤ 100000000000000 := htot
    have h63 : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
      rw [show IScalarTy.I64.numBits = 64 from rfl]; norm_num
    have h64 : (2:ℤ) ^ IScalarTy.I64.numBits = 18446744073709551616 := by
      rw [show IScalarTy.I64.numBits = 64 from rfl]; norm_num
    have hlo : -(2:Int)^(IScalarTy.I64.numBits-1) ≤ sum.val + x.val := by
      have : (0:ℤ) ≤ sum.val + x.val := by omega
      have hge : -(9223372036854775808:ℤ) ≤ (0:ℤ) := by norm_num
      rw [h63]; omega
    have hhi : sum.val + x.val < 2^(IScalarTy.I64.numBits-1) := by
      rw [h63]; omega
    obtain ⟨sv, hsv, hsvval⟩ := i64_add_val sum x hlo hhi
    have husize : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have hbig := usize_numBits_big
      omega
    obtain ⟨iv, hiv, hivval⟩ := usize_add_val i husize
    have hbody_eval : subsequence_sum_or_loop.body nums n ans sum i
        = ok (ControlFlow.cont
            ((ans ||| nums.val[i.val]) ||| sv, sv, iv)) := by
      have := body_reduction_good nums n ans sum i hnotlt hilen sv hsv iv hiv
      exact this
    have heval : subsequence_sum_or_loop nums ans sum n i
        = subsequence_sum_or_loop nums ((ans ||| nums.val[i.val]) ||| sv) sv n iv := by
      rw [subsequence_sum_or_loop, loop_unfold]
      dsimp only
      rw [hbody_eval]
      simp only [bind_tc_ok]
      rfl
    rw [heval] at hloop
    have hnn_or1 : 0 ≤ (ans ||| x).val := i64_or_nonneg ans x hans hxnn
    have hsvnn : 0 ≤ sv.val := by omega
    have hnn_or2 : 0 ≤ ((ans ||| x) ||| sv).val :=
      i64_or_nonneg (ans ||| x) sv hnn_or1 hsvnn
    have hi1sum : sv.val = subsetSum nums (Finset.range iv.val) := by
      rw [hsvval]
      have hiv1 : iv.val = i.val + 1 := hivval
      rw [hiv1, subsetSum_range_succ, getD_vals_eq nums i.val hilen, ← hsum]
    have hbit2 : ∀ c, nthBit ((ans ||| nums.val[i.val]) ||| sv).val c = 1 →
        ∃ S : Finset ℕ, S ⊆ Finset.range iv.val ∧
          nthBit (subsetSum nums S) c = 1 := by
      intro c hc
      rcases i64_or_nthBit (ans ||| nums.val[i.val]) sv hnn_or1 hsvnn c hc with h1 | h2
      · rcases i64_or_nthBit ans x hans hxnn c h1 with ha | hxbit
        · obtain ⟨S, hSsub, hSbit⟩ := hbit c ha
          refine ⟨S, ?_, hSbit⟩
          apply hSsub.trans
          exact Finset.range_mono (by omega)
        · refine ⟨{i.val}, ?_, ?_⟩
          · intro j hj
            simp only [Finset.mem_singleton] at hj
            subst hj
            rw [Finset.mem_range]; omega
          · rw [subsetSum_singleton, getD_vals_eq nums i.val hilen]
            exact hxbit
      · refine ⟨Finset.range iv.val, le_refl _, ?_⟩
        have : sv.val = subsetSum nums (Finset.range iv.val) := hi1sum
        rw [← this]; exact h2
    have hi1k : iv.val + k = n.val := by rw [hivval]; omega
    exact ih iv ((ans ||| nums.val[i.val]) ||| sv) sv hi1k hi1sum hbit2 hnn_or2 hloop b hb hbr

/-- Whenever the function returns a result r, for every integer b with 0 <= b < 63, if the b-th bit of r is 1, then there exists a subset S of {0,...,n-1} such that the b-th bit of sum(S) = sum_{i in S} nums[i] is 1.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_8 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ b : ℕ, b < 63 → nthBit r.val b = 1 →
        ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧
          nthBit (subsetSum nums S) b = 1 := by
  intro r hloop b hb hbr
  have hnlen : (Slice.len nums : Std.Usize).val = nums.val.length := rfl
  -- the loop with initial state (0,0,0)
  have hinit : subsequence_sum_or_loop nums 0#i64 0#i64 (Slice.len nums) (0#usize)
      = ok r := by
    rw [subsequence_sum_or] at hloop
    exact hloop
  have hsum0 : (0#i64 : Std.I64).val = subsetSum nums (Finset.range (0#usize).val) := by
    have hr0 : (Finset.range (0#usize).val : Finset ℕ) = ∅ := by
      simp [Finset.range_zero]
    rw [hr0]
    unfold subsetSum
    simp
  have hbit0 : ∀ c, nthBit (0#i64 : Std.I64).val c = 1 →
      ∃ S : Finset ℕ, S ⊆ Finset.range (0#usize).val ∧
        nthBit (subsetSum nums S) c = 1 := by
    intro c hc
    exfalso
    have : nthBit (0#i64 : Std.I64).val c = 0 := by
      unfold nthBit; simp
    rw [this] at hc
    exact absurd hc (by norm_num)
  have hans0 : (0 ≤ (0#i64 : Std.I64).val) := by simp
  have hzval : (0#usize : Std.Usize).val = 0 := rfl
  have hlen_eq : (Slice.len nums : Std.Usize).val = nums.val.length := rfl
  exact loop_correct nums (Slice.len nums) hnlen hn2 hbdd
    (nums.val.length) (0#usize) 0#i64 0#i64 (by rw [hzval, hlen_eq]; omega) hsum0 hbit0 hans0 hinit b hb hbr

theorem spec_8_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ b : ℕ, b < 63 → nthBit r.val b = 1 →
        ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧
          nthBit (subsetSum nums S) b = 1) := by
  sorry

/-- Whenever the function returns a result r, the 0-th bit of r is 1 if and only if there exists an index i with 0 <= i < n such that nums[i] is odd (nums[i] mod 2 = 1).
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_9 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      (nthBit r.val 0 = 1 ↔
        ∃ i : ℕ, i < nums.val.length ∧ (vals nums).getD i 0 % 2 = 1) := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      (nthBit r.val 0 = 1 ↔
        ∃ i : ℕ, i < nums.val.length ∧ (vals nums).getD i 0 % 2 = 1)) := by
  sorry

/-- Whenever the function returns a result r, for every integer k with 1 <= k < 63, if every nums[i] is divisible by 2^k (that is, nums[i] mod 2^k = 0 for all i with 0 <= i < n), then r mod 2^k = 0.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_10 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ k : ℕ, 1 ≤ k → k < 63 →
        (∀ i : ℕ, i < nums.val.length → (vals nums).getD i 0 % 2 ^ k = 0) →
          r.val % 2 ^ k = 0 := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ k : ℕ, 1 ≤ k → k < 63 →
        (∀ i : ℕ, i < nums.val.length → (vals nums).getD i 0 % 2 ^ k = 0) →
          r.val % 2 ^ k = 0) := by
  sorry

/-- Whenever the function returns a result r, for every index j with 0 <= j < n and nums[j] = 0, and for every integer b with 0 <= b < 63, the b-th bit of r is 1 if and only if there exists a subset S of {0,...,n-1} \ {j} such that the b-th bit of sum_{i in S} nums[i] is 1.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_11 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ j : ℕ, j < nums.val.length → (vals nums).getD j 0 = 0 →
        ∀ b : ℕ, b < 63 →
          (nthBit r.val b = 1 ↔
            ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧ j ∉ S ∧
              nthBit (subsetSum nums S) b = 1) := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ j : ℕ, j < nums.val.length → (vals nums).getD j 0 = 0 →
        ∀ b : ℕ, b < 63 →
          (nthBit r.val b = 1 ↔
            ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧ j ∉ S ∧
              nthBit (subsetSum nums S) b = 1)) := by
  sorry

/-- Whenever the function returns a result r, if n = 2, then r = nums[0] | nums[1] | (nums[0] + nums[1]), where | denotes bitwise OR.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_12 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      nums.val.length = 2 →
        r.val = ior (ior ((vals nums).getD 0 0) ((vals nums).getD 1 0))
          ((vals nums).getD 0 0 + (vals nums).getD 1 0) := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      nums.val.length = 2 →
        r.val = ior (ior ((vals nums).getD 0 0) ((vals nums).getD 1 0))
          ((vals nums).getD 0 0 + (vals nums).getD 1 0)) := by
  sorry

/-- Let p be any permutation of {0,...,n-1}, and define nums' by nums'[i] = nums[p(i)]. If the function returns r on nums and returns r' on nums', then r = r'. Equivalently, the result depends only on the multiset of values in nums, not on their order.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. -/
theorem spec_13 (nums nums' : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000)
    (hperm : (vals nums).Perm (vals nums')) :
    ∀ r r' : Std.I64, subsequence_sum_or nums = ok r →
      subsequence_sum_or nums' = ok r' → r.val = r'.val := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (nums nums' : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000)
    (hperm : (vals nums).Perm (vals nums')), ∀ r r' : Std.I64, subsequence_sum_or nums = ok r →
      subsequence_sum_or nums' = ok r' → r.val = r'.val) := by
  sorry

end AegisSpec.SubsequenceSumOr
