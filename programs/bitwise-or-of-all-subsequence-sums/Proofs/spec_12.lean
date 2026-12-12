import Aegis.SubsequenceSumOr.Code.Funs

/-
Proof of `spec_12` (bitwise-or-of-all-subsequence-sums).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.SubsequenceSumOr.Code.Helpers

open Aeneas Aeneas.Std Result

set_option linter.unusedVariables false

namespace Aegis.SubsequenceSumOr

theorem lift_eq_ok (a : Std.I64) : lift a = ok a := rfl

theorem numBits_ge : 32 ≤ Aeneas.Std.UScalarTy.Usize.numBits := by
  show System.Platform.numBits ≥ 32
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem usize_lt_two_pow (n : ℕ) (h : n ≤ UScalar.cMax Aeneas.Std.UScalarTy.Usize) :
    n < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
  have hc : UScalar.cMax Aeneas.Std.UScalarTy.Usize = 4294967295 := by rfl
  calc n ≤ 4294967295 := by rw [hc] at h; exact h
    _ < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
        Nat.pow_le_pow_right (by norm_num) numBits_ge

theorem tryMk_eq_ok {x : Int} (h : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) :
    IScalar.tryMk IScalarTy.I64 x = ok (IScalar.ofIntCore x h) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  simp only [show IScalar.check_bounds IScalarTy.I64 x = true from decide_eq_true_eq.mpr h]
  rfl

theorem i64_add_ok (a b : Std.I64)
    (hb : -2 ^ 63 ≤ a.val + b.val ∧ a.val + b.val < 2 ^ 63) :
    a + b = ok (IScalar.ofIntCore (a.val + b.val) hb) := by
  show IScalar.add a b = _
  unfold IScalar.add
  rw [tryMk_eq_ok]

theorem usize_add_ok (i j : Std.Usize)
    (h : i.val + j.val ≤ UScalar.cMax Aeneas.Std.UScalarTy.Usize) :
    i + j = ok (UScalar.ofNat (i.val + j.val) h) := by
  show UScalar.add i j = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  simp only [show UScalar.check_bounds UScalarTy.Usize (i.val + j.val) = true from
      decide_eq_true_eq.mpr (usize_lt_two_pow _ h)]
  rfl

theorem index_usize_eq_ok (v : Slice Std.I64) (i : Std.Usize)
    (h : i.val < v.val.length) :
    Slice.index_usize v i = ok (v.val.get ⟨i.val, h⟩) := by
  have hv : v[i]? = some (v.val.get ⟨i.val, h⟩) :=
    List.getElem?_eq_getElem h
  unfold Slice.index_usize
  rw [hv]

theorem body_step (nums : Slice Std.I64) (n : Std.Usize) (ans sum : Std.I64)
    (i : Std.Usize) (hin : i < n) (x : Std.I64)
    (hx : Slice.index_usize nums i = ok x) (s : Std.I64)
    (hs : sum + x = ok s) (t : Std.Usize)
    (ht : i + 1#usize = ok t) :
    subsequence_sum_or_loop.body nums n ans sum i
      = ok (ControlFlow.cont ((ans ||| x) ||| s, s, t)) := by
  unfold subsequence_sum_or_loop.body
  rw [if_pos hin, hx]
  simp only [lift_eq_ok, hs, ht, Std.pure_bind]

theorem loop_one {α β : Type} (body : α → Result (ControlFlow α β)) (init : α) :
    Aeneas.Std.loop body init
      = ((do let r ← body init;
             match r with
             | ControlFlow.cont z => Aeneas.Std.loop body z
             | ControlFlow.done w => ok w) : Result β) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- For a nonnegative `I64`, the natural-number value of the bit vector equals
    the natural-number value of its signed integer value. -/
theorem val_toNat_eq (z : Std.I64) (hz : 0 ≤ z.val) : z.val.toNat = z.bv.toNat := by
  have hsle : (0#64).sle z.bv := by
    rw [BitVec.sle_iff_toInt_le]
    show (0#64).toInt ≤ z.bv.toInt
    have h0 : (0#64 : BitVec 64).toInt = 0 := rfl
    have hzv : z.val = z.bv.toInt := rfl
    omega
  show (z.bv.toInt).toNat = z.bv.toNat
  exact BitVec.toNat_toInt_of_sle hsle

/-- Bitwise OR on `I64` interacts with `.val` as a natural-number OR. -/
theorem ior_val (x y : Std.I64) (hx : 0 ≤ x.val) (hy : 0 ≤ y.val) :
    (x ||| y).val = Int.ofNat (x.val.toNat ||| y.val.toNat) := by
  show ((x.bv ||| y.bv).toInt) = _
  rw [BitVec.toInt_or]
  have hxv : x.val.toNat = x.bv.toNat := val_toNat_eq x hx
  have hyv : y.val.toNat = y.bv.toNat := val_toNat_eq y hy
  rw [hxv, hyv]
  have hxlt : x.bv.toNat < 2 ^ 63 := by
    have h := BitVec.toInt_lt (x := x.bv)
    have hxz : x.val.toNat = x.bv.toNat := val_toNat_eq x hx
    have hvv : x.val = x.bv.toInt := rfl
    have hpos : (0:ℤ) ≤ x.val := hx
    have : (x.bv.toInt).toNat = x.bv.toNat := by rw [← hvv]; exact hxz
    omega
  have hylt : y.bv.toNat < 2 ^ 63 := by
    have h := BitVec.toInt_lt (x := y.bv)
    have hyz : y.val.toNat = y.bv.toNat := val_toNat_eq y hy
    have hvv : y.val = y.bv.toInt := rfl
    have hpos : (0:ℤ) ≤ y.val := hy
    have : (y.bv.toInt).toNat = y.bv.toNat := by rw [← hvv]; exact hyz
    omega
  have hlt : x.bv.toNat ||| y.bv.toNat < 2 ^ 64 := by
    have h63 : x.bv.toNat ||| y.bv.toNat < 2 ^ 63 :=
      Nat.or_lt_two_pow hxlt hylt
    omega
  have hbound : (↑(x.bv.toNat ||| y.bv.toNat) : ℤ).bmod (2 ^ 64) =
      (↑(x.bv.toNat ||| y.bv.toNat) : ℤ) := by
    have hlt63 : (↑(x.bv.toNat ||| y.bv.toNat) : ℤ) < 2 ^ 63 := by
      exact_mod_cast Nat.or_lt_two_pow hxlt hylt
    have hpos : (0:ℤ) ≤ (↑(x.bv.toNat ||| y.bv.toNat) : ℤ) := by positivity
    have hmod : (↑(x.bv.toNat ||| y.bv.toNat) : ℤ) % (2 ^ 64) =
        (↑(x.bv.toNat ||| y.bv.toNat) : ℤ) := by
      have h2 : (↑(x.bv.toNat ||| y.bv.toNat) : ℤ) < 2 ^ 64 := by exact_mod_cast hlt
      omega
    have hp : (↑(x.bv.toNat ||| y.bv.toNat) : ℤ) % (2 ^ 64) < ((2 ^ 64 : ℕ) + 1) / 2 := by
      rw [hmod]
      push_cast
      omega
    rw [Int.bmod_pos _ _ hp]
    exact hmod
  rw [hbound]
  rfl

end Aegis.SubsequenceSumOr

end -- Aegis.SubsequenceSumOr.Code.Helpers

/-!
# Specifications of `Aegis.SubsequenceSumOr.subsequence_sum_or`

LeetCode problem `bitwise-or-of-all-subsequence-sums`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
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
  sorry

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
  intro r hr hlen
  have hb0 := hbdd 0 (by omega)
  have hb1 := hbdd 1 (by omega)
  -- abbreviations for the two elements
  set a : Std.I64 := nums.val.get ⟨0, by omega⟩ with ha
  set b : Std.I64 := nums.val.get ⟨1, by omega⟩ with hb
  -- index lemmas
  have hidx0 : Slice.index_usize nums 0#usize = ok a :=
    index_usize_eq_ok nums 0#usize (by show (0#usize).val < nums.val.length; rw [show (0#usize).val = 0 from rfl]; omega)
  have hidx1 : Slice.index_usize nums 1#usize = ok b :=
    index_usize_eq_ok nums 1#usize (by show (1#usize).val < nums.val.length; rw [show (1#usize).val = 1 from rfl]; omega)
  -- the loop body
  set body : (Std.I64 × Std.I64 × Std.Usize) → Result (ControlFlow (Std.I64 × Std.I64 × Std.Usize) Std.I64) :=
    fun p => subsequence_sum_or_loop.body nums (Slice.len nums) p.1 p.2.1 p.2.2 with hbody
  have hnval : (Slice.len nums).val = 2 := hlen
  -- unfolding of the whole function into a loop
  have hloop : subsequence_sum_or nums = Aeneas.Std.loop body (0#i64, 0#i64, 0#usize) := rfl
  -- relate getD to the element values
  have hvlen : (vals nums).length = nums.val.length := by simp [vals]
  have hlen0 : (0 : ℕ) < (vals nums).length := by rw [hvlen]; omega
  have hlen1 : (1 : ℕ) < (vals nums).length := by rw [hvlen]; omega
  have hva : (vals nums).getD 0 0 = a.val := by
    rw [List.getD_eq_getElem (vals nums) (0 : Int) hlen0]
    simp only [vals, List.getElem_map]
    rfl
  have hvb : (vals nums).getD 1 0 = b.val := by
    rw [List.getD_eq_getElem (vals nums) (0 : Int) hlen1]
    simp only [vals, List.getElem_map]
    rfl
  -- nonnegativity of element values
  have ha0 : 0 ≤ a.val := by rw [← hva]; exact hb0.1
  have hb0' : 0 ≤ b.val := by rw [← hvb]; exact hb1.1
  -- bounds for the sums
  have h0val : (0#i64).val = 0 := rfl
  have hba0 : -2 ^ 63 ≤ (0#i64).val + a.val ∧ (0#i64).val + a.val < 2 ^ 63 := by
    rw [h0val]; exact ⟨by omega, by omega⟩
  have hba1 : -2 ^ 63 ≤ a.val + b.val ∧ a.val + b.val < 2 ^ 63 := by
    exact ⟨by omega, by omega⟩
  have hsa0 := i64_add_ok (0#i64) a hba0
  have hsa1 := i64_add_ok a b hba1
  have hi0 : (0#usize) + 1#usize = ok (1#usize) :=
    usize_add_ok 0#usize 1#usize (by decide)
  have hi1 : (1#usize) + 1#usize = ok (2#usize) :=
    usize_add_ok 1#usize 1#usize (by decide)
  -- step 1 : i = 0
  have hstep1 := body_step nums (Slice.len nums) 0#i64 0#i64 0#usize
      (by show (0#usize).val < (Slice.len nums).val; rw [hnval]; decide)
      a hidx0 _ hsa0 (1#usize) hi0
  -- names for the intermediate sum values (these are what `body_step` produces)
  set s0 : Std.I64 := IScalar.ofIntCore ((0#i64).val + a.val) hba0 with hs0def
  have hs0v : s0.val = a.val := by
    have h : s0.val = (0#i64).val + a.val := IScalar.ofInt_val_eq hba0
    rw [h, h0val, zero_add]
  -- bounds for s0 + b
  have hb0'' : b.val ≤ 1000000000 := by rw [← hvb]; exact hb1.2
  have hs0bv : -2 ^ 63 ≤ s0.val + b.val ∧ s0.val + b.val < 2 ^ 63 := by
    rw [hs0v]; refine ⟨by omega, by omega⟩
  -- step 2 sum value
  set s1 : Std.I64 := IScalar.ofIntCore (s0.val + b.val) hs0bv with hs1def
  have hs1v : s1.val = a.val + b.val := by
    have h : s1.val = s0.val + b.val := IScalar.ofInt_val_eq hs0bv
    rw [h, hs0v]
  -- the accumulator after step 1 : (0 ||| a) ||| s0
  set A1 : Std.I64 := (0#i64 ||| a) ||| s0 with hA1
  -- the accumulator after step 2 : ((0 ||| a) ||| s0) ||| b
  set A2 : Std.I64 := A1 ||| b with hA2
  -- step 2 : i = 1
  have hstep2 := body_step nums (Slice.len nums) A1 s0 1#usize
      (by show (1#usize).val < (Slice.len nums).val; rw [hnval]; decide)
      b hidx1 _ (i64_add_ok s0 b hs0bv) (2#usize) hi1
  -- step 3 : i = 2, loop terminates
  have hstep3 : body (A2 ||| s1, s1, 2#usize)
      = ok (ControlFlow.done (A2 ||| s1)) := by
    rw [hbody]
    show subsequence_sum_or_loop.body nums (Slice.len nums) (A2 ||| s1) s1 2#usize
      = ok (ControlFlow.done (A2 ||| s1))
    unfold subsequence_sum_or_loop.body
    rw [if_neg (show ¬ (2#usize < Slice.len nums) by
      rw [not_lt]; show Slice.len nums ≤ 2#usize
      have : (Slice.len nums : ℕ) ≤ (2#usize : Std.Usize).val := by
        rw [show (2#usize : Std.Usize).val = 2 from rfl, ← hnval]
      exact this)]
  -- full evaluation of the loop
  have heval : subsequence_sum_or nums = ok (A2 ||| s1) := by
    rw [hloop, loop_one]
    simp only [hbody]
    rw [hstep1]
    simp only [Std.pure_bind]
    rw [loop_one, hstep2]
    simp only [Std.pure_bind]
    rw [loop_one]
    simp only [hbody]
    have hstep3' : subsequence_sum_or_loop.body nums (Slice.len nums)
        (A1 ||| b ||| IScalar.ofIntCore (↑s0 + ↑b) hs0bv)
        (IScalar.ofIntCore (↑s0 + ↑b) hs0bv) 2#usize
        = ok (ControlFlow.done (A2 ||| s1)) := hstep3
    rw [hstep3']
    simp only [Std.pure_bind]
  have hr : A2 ||| s1 = r := by
    rw [heval] at hr
    exact (Result.ok.injEq (a := A2 ||| s1) (b := r)).mp hr
  rw [← hr, hva, hvb]
  -- value simplifications
  have hz0a : (0#i64 ||| a).val = a.val := by
    rw [ior_val 0#i64 a (by rw [h0val]) ha0, h0val]
    norm_num
    exact ha0
  have hA1val : A1.val = a.val := by
    rw [hA1, ior_val _ _ (by rw [hz0a]; exact ha0) (by rw [hs0v]; exact ha0), hz0a, hs0v]
    rw [Nat.or_self, Int.ofNat_eq_natCast, Int.ofNat_toNat]; omega
  -- A2.val as a natural-number OR, nonneg
  have hA2nat : A2.val = Int.ofNat (a.val.toNat ||| b.val.toNat) := by
    rw [hA2, ior_val _ _ (by rw [hA1val]; exact ha0) hb0', hA1val]
  have hA2nn : 0 ≤ A2.val := by rw [hA2nat]; exact Int.zero_le_ofNat _
  -- LHS value
  have hLHS : (A2 ||| s1).val
      = Int.ofNat ((a.val.toNat ||| b.val.toNat) ||| (a.val + b.val).toNat) := by
    have hs1nn : 0 ≤ s1.val := by rw [hs1v]; omega
    rw [ior_val A2 s1 hA2nn hs1nn, hA2nat, hs1v]
    rfl
  -- RHS value : unfold ior definitionally
  have hvab_nn : (0 : ℤ) ≤ a.val + b.val := by omega
  have hiornat : ior a.val b.val = Int.ofNat (a.val.toNat ||| b.val.toNat) := rfl
  have hinner_nn : 0 ≤ ior a.val b.val := by rw [hiornat]; exact Int.zero_le_ofNat _
  have hRHS : ior (ior a.val b.val) (a.val + b.val)
      = Int.ofNat ((a.val.toNat ||| b.val.toNat) ||| (a.val + b.val).toNat) := by
    show (((a.val.toNat ||| b.val.toNat) ||| (a.val + b.val).toNat : ℕ) : ℤ) = _
    rfl
  rw [hLHS, hRHS]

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
