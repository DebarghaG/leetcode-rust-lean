import Aegis.SubsequenceSumOr.Code.Funs

/-
Proof of `spec_6` (bitwise-or-of-all-subsequence-sums).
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

open Aeneas.Std in
/-- Monadic addition of two `IScalar I64` values reduces to `ok` when the sum is in range. -/
private theorem i64_add_eq_ok (x y : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)
    (hb : (-2 ^ (64 - 1) ≤ (↑x + ↑y : ℤ) ∧ (↑x + ↑y : ℤ) < 2 ^ (64 - 1))) :
    x + y =
      ok (IScalar.ofIntCore (↑x + ↑y)
        (by
          have : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
          rw [this] at *
          norm_num
          omega)) := by
  show Aeneas.Std.IScalar.add x y = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk
  rw [Aeneas.Std.IScalar.tryMkOpt]
  have hdec : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (↑x + ↑y) = true := by
    simp only [Aeneas.Std.IScalar.check_bounds]
    have h64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
    rw [h64, decide_eq_true_eq]
    exact hb
  simp only [hdec, dif_pos]
  rfl

open Aeneas.Std in
/-- Monadic addition of two `UScalar` values reduces to `ok` when the sum is in range. -/
private theorem usize_add_eq_ok {ty : Aeneas.Std.UScalarTy} (x y : Aeneas.Std.UScalar ty)
    (hb : ((↑x + ↑y : ℕ) < 2 ^ ty.numBits)) :
    x + y =
      ok (UScalar.ofNatCore (↑x + ↑y)
        (by simpa using hb)) := by
  show Aeneas.Std.UScalar.add x y = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk
  rw [Aeneas.Std.UScalar.tryMkOpt]
  have hdec : Aeneas.Std.UScalar.check_bounds ty (↑x + ↑y) = true := by
    simp only [Aeneas.Std.UScalar.check_bounds]
    rw [decide_eq_true_eq]
    simpa [Nat.cast_add] using hb
  simp only [hdec, dif_pos]
  rfl

open Aeneas.Std in
/-- Roundtrip with arbitrary proof term: for `0 ≤ z < 2^63` with `z = x.val`,
  `ofIntCore z = x`. -/
private theorem i64_ofIntCore_eq (z : ℤ) (x : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)
    (hz : (0:ℤ) ≤ z) (hz2 : z < 2 ^ (64 - 1)) (hzy : z = x.val)
    (h : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ z ∧
         z < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
    IScalar.ofIntCore z h = x := by
  apply I64.bv_eq_imp_eq_iff.mpr
  show (IScalar.ofIntCore z _).bv = x.bv
  apply BitVec.eq_of_toNat_eq
  have hbv_toNat : (IScalar.ofIntCore z h).bv.toNat = z.toNat := by
    simp only [Aeneas.Std.IScalar.ofIntCore, IScalarTy.I64_numBits_eq, Nat.reducePow, Int.reducePow]
    show ((z % 18446744073709551616).toNat : ℕ) = z.toNat
    have he : (18446744073709551616 : ℤ) = 2 ^ 64 := by norm_num
    have hmod : z % 18446744073709551616 = z := by
      rw [he]
      exact Int.emod_eq_of_lt hz (by
        have : (2:ℤ) ^ (64 - 1) ≤ 2 ^ 64 := by norm_num
        omega)
    rw [hmod]
  have hval_toNat : x.bv.toNat = x.val.toNat := by
    have hvt : x.bv.toInt = x.val := rfl
    have hxnn : (0:ℤ) ≤ x.val := by rw [← hzy]; exact hz
    have hpos : (0:ℤ) ≤ x.bv.toInt := by rw [hvt]; exact hxnn
    have h2 : 2 * x.bv.toNat < 2 ^ Aeneas.Std.IScalarTy.I64.numBits :=
      BitVec.toInt_pos_iff.mp hpos
    have heq : x.bv.toInt = (x.bv.toNat : ℤ) := BitVec.toInt_eq_toNat_of_lt h2
    rw [hvt] at heq
    have : ((x.bv.toNat : ℤ)) = (x.val.toNat : ℤ) := by
      rw [← heq, Int.toNat_of_nonneg hxnn]
    exact_mod_cast this
  rw [hbv_toNat, hval_toNat, hzy]

open Aeneas.Std in
/-- Bitwise OR is idempotent on `IScalar I64`. -/
private theorem i64_or_self (x : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) :
    (x ||| x : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) = x := by
  apply I64.bv_eq_imp_eq_iff.mpr
  show (x.bv ||| x.bv : BitVec _) = x.bv
  rw [BitVec.or_self]

open Aeneas.Std in
/-- Bitwise OR with zero on `IScalar I64`. -/
private theorem i64_zero_or (x : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) :
    ((0#i64 ||| x : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) = x := by
  apply I64.bv_eq_imp_eq_iff.mpr
  show ((0#i64).bv ||| x.bv : BitVec _) = x.bv
  have h0 : (0#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64).bv = 0 := rfl
  rw [h0]
  exact BitVec.zero_or

/-- Whenever the function returns a result r, if n = 1, then r = nums[0].
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_6 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      nums.val.length = 1 → r.val = (vals nums).getD 0 0 := by
  intro r hr hlen
  have hln : (nums.len : ℕ) = 1 := by simpa [Slice.len] using hlen
  -- index 0 is in bounds
  have h0 : (0 : ℕ) < nums.val.length := by omega
  -- characterization of index_usize at a valid index
  have hidx : ∀ (v : Slice Std.I64) (i : Std.Usize), (i : ℕ) < v.val.length →
      ∃ a : Std.I64, v.index_usize i = ok a := by
    intro v i hi
    unfold Aeneas.Std.Slice.index_usize
    have hge : v[i]? = some (v.val[(i : ℕ)]) :=
      List.getElem?_eq_getElem hi
    rw [hge]
    exact ⟨v.val[(i : ℕ)], rfl⟩
  -- the index 0#usize is in bounds
  have h0b : ((0#usize : Std.Usize) : ℕ) < nums.val.length := by
    simpa using h0
  -- first iteration index value
  obtain ⟨a0, ha0⟩ := hidx nums 0#usize h0b
  -- reduce the function on this slice
  unfold subsequence_sum_or subsequence_sum_or_loop subsequence_sum_or_loop.body at hr
  rw [Aeneas.Std.loop.eq_1] at hr
  dsimp only at hr
  rw [if_pos (by simp [USize.lt_iff_toNat_lt, hln])] at hr
  simp only [Aeneas.Std.lift, Std.pure_bind] at hr
  rw [ha0] at hr
  -- the index value is exactly nums.val[0]
  have ha0val : a0 = nums.val[0] := by
    have h00 : ((0#usize : Std.Usize) : ℕ) < nums.val.length := by simpa using h0
    have hge : nums[(0#usize : Std.Usize)]? = some (nums.val[((0#usize : Std.Usize) : ℕ)]) := by
      have := List.getElem?_eq_getElem (l := nums.val) (i := ((0#usize : Std.Usize) : ℕ)) h00
      simpa using this
    unfold Aeneas.Std.Slice.index_usize at ha0
    rw [hge] at ha0
    simpa using ha0.symm
  -- numeric value of a0 and its bounds
  have ha0val2 : a0.val = nums.val[0].val := by rw [ha0val]
  have hval0 : (vals nums).getD 0 0 = a0.val := by
    have hlen1 : nums.val.length = 1 := hlen
    have hmap : (nums.val.map (fun x => x.val)).length = 1 := by rw [List.length_map, hlen1]
    have hlt : (0 : ℕ) < (nums.val.map (fun x => x.val)).length := by rw [hmap]; omega
    show (nums.val.map (fun x => x.val)).getD 0 0 = a0.val
    rw [List.getD_eq_getElem _ 0 hlt, List.getElem_map, ha0val]
  have hbdd0 := hbdd 0 h0
  rw [hval0] at hbdd0
  -- bounds for the I64 add 0 + a0
  have hI64bound :
      (-2 ^ (64 - 1) ≤ ((0#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) + a0 : ℤ) ∧
        ((0#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) + a0 : ℤ) < 2 ^ (64 - 1)) := by
    have hmin : (-2 ^ (64 - 1) : ℤ) ≤ a0.val := by
      have : (0 : ℤ) ≤ a0.val := hbdd0.1
      have : (-2 ^ (64 - 1) : ℤ) ≤ 0 := by norm_num
      omega
    have hmax : (a0.val : ℤ) < 2 ^ (64 - 1) := by
      have : (a0.val : ℤ) ≤ 1000000000 := by exact_mod_cast hbdd0.2
      have : (1000000000 : ℤ) < 2 ^ (64 - 1) := by norm_num
      omega
    simpa using ⟨hmin, hmax⟩
  -- reduce the inner binds
  rw [Aeneas.Std.bind_ok] at hr
  -- bounds for the usize add 0 + 1
  have hUsizebound : (((0#usize : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize) : ℕ) +
      ((1#usize : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize) : ℕ)) <
      2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have h1 : ((0#usize : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize) : ℕ) = 0 := rfl
    have h2 : ((1#usize : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize) : ℕ) = 1 := rfl
    rw [h1, h2]
    have : 1 ≤ Aeneas.Std.UScalarTy.Usize.numBits := by
      show 1 ≤ System.Platform.numBits
      exact System.Platform.numBits_pos
    simp only [Nat.zero_add]
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) this
  rw [i64_add_eq_ok (0#i64) a0 hI64bound, usize_add_eq_ok (0#usize) (1#usize) hUsizebound] at hr
  simp only [Aeneas.Std.bind_ok] at hr
  -- now the outer loop iteration with condition (1 < nums.len) false
  rw [Aeneas.Std.loop.eq_1] at hr
  dsimp only at hr
  rw [if_neg (by simp [USize.lt_iff_toNat_lt, hln])] at hr
  simp only [Aeneas.Std.bind_ok] at hr
  rw [Result.ok.injEq] at hr
  -- hr : PAYLOAD = r
  rw [hval0, ← hr]
  -- goal: ↑(0#i64 ||| a0 ||| IScalar.ofIntCore ...) = ↑a0
  -- the integer argument of ofIntCore is a0.val
  have harg : ((↑(0#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) + ↑a0 : ℤ)) = a0.val := by
    have h0 : ((0#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) : ℤ) = 0 := rfl
    rw [h0]; ring
  -- roundtrip: ofIntCore (↑0#i64 + ↑a0) = a0
  have hC : (IScalar.ofIntCore ((↑(0#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) + ↑a0 : ℤ))
      (by
        have : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
        rw [this]; norm_num; omega)
      : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) = a0 := by
    apply i64_ofIntCore_eq _ a0
    · have h0 : ((0#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) : ℤ) = 0 := rfl
      rw [h0, zero_add]; exact hbdd0.1
    · have h0 : ((0#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) : ℤ) = 0 := rfl
      simp only [h0]
      have : (1000000000 : ℤ) < 2 ^ (64 - 1) := by norm_num
      omega
    · exact harg
  show ((↑(0#i64 ||| a0 ||| IScalar.ofIntCore
      ((↑(0#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) + ↑a0 : ℤ))
        (by
          have : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
          rw [this]; norm_num; omega) : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) : ℤ) = ↑a0
  have hor : (0#i64 ||| a0 ||| IScalar.ofIntCore ((↑(0#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) + ↑a0 : ℤ))
      (by have : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
          rw [this]; norm_num; omega) : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) = a0 := by
    rw [i64_zero_or, hC, i64_or_self]
  rw [hor]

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
