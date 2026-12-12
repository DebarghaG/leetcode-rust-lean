import Aegis.SubsequenceSumOr.Code.Funs

/-
Proof of `spec_5` (bitwise-or-of-all-subsequence-sums).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.SubsequenceSumOr.LoopHelpers

/-!
# Helper lemmas for `Aegis.SubsequenceSumOr.subsequence_sum_or`

Operational semantics of the Aeneas-compiled loop defining
`subsequence_sum_or`, culminating in `loop_zero`: when the loop is run with
starting sum `0#i64` and reaches an index `i` from which all entries are zero,
it returns `ok a` (the accumulated answer unchanged).
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.SubsequenceSumOr

namespace Aegis.SubsequenceSumOr.Loop

/-- Scalar `or` with the zero element is the identity. -/
theorem or_zero_test (a : Std.I64) : a ||| (0#i64) = a := by
  show Aeneas.Std.IScalar.or a (0#i64) = a
  unfold Aeneas.Std.IScalar.or
  simp

/-- `tryMk` on `I64` round-trips its value. -/
theorem tryMk_val_test (s : Std.I64) :
    Aeneas.Std.IScalar.tryMk IScalarTy.I64 (↑s) = ok s := by
  have hlb : (-9223372036854775808 : ℤ) ≤ (↑s : ℤ) := by
    have := BitVec.le_toInt (w := 64) s.bv
    simpa using this
  have hub : (↑s : ℤ) < 9223372036854775808 := by
    have := @BitVec.toInt_lt 64 s.bv
    simpa using this
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (↑s) = true := by
    simp only [Aeneas.Std.IScalar.check_bounds, decide_eq_true_eq]
    exact ⟨hlb, hub⟩
  rw [dif_pos hb]
  show ok (Aeneas.Std.IScalar.ofIntCore (↑s) _) = ok s
  congr 1
  unfold Aeneas.Std.IScalar.ofIntCore
  show Aeneas.Std.IScalar.mk _ = Aeneas.Std.IScalar.mk (ty := IScalarTy.I64) s.bv
  rw [Aeneas.Std.IScalar.mk.injEq]
  have hv : s.bv.toNat < 2^64 := by have := s.bv.isLt; simpa using this
  have hcoe : (↑s : ℤ) = s.bv.toInt := rfl
  have hnumbits : IScalarTy.I64.numBits = 64 := rfl
  rw [← BitVec.toFin_inj, BitVec.toFin_ofFin]
  apply Fin.ext
  have key : (↑s % (2:ℤ) ^ IScalarTy.I64.numBits).toNat = s.bv.toNat := by
    rw [hcoe]
    have hcond := BitVec.toInt_eq_toNat_cond s.bv
    rcases lt_or_ge (2 * s.bv.toNat) (2^64) with hlt | hge
    · rw [if_pos hlt] at hcond
      rw [hcond, hnumbits]
      have : (s.bv.toNat : ℤ) % 2^64 = (s.bv.toNat : ℤ) := by omega
      rw [this]; simp
    · rw [if_neg (by omega)] at hcond
      rw [hcond, hnumbits]
      have : ((s.bv.toNat : ℤ) - ((2^64 : ℕ) : ℤ)) % (2^64 : ℤ) = (s.bv.toNat : ℤ) := by omega
      rw [this]; simp
  exact key

/-- Monadic scalar add with the zero element is the identity. -/
theorem add_zero_test (s : Std.I64) :
    (s + (0#i64)) = ok s := by
  have h1 : (s + (0#i64)) =
      Aeneas.Std.IScalar.tryMk IScalarTy.I64 ((↑s : ℤ) + (↑(0#i64) : ℤ)) := rfl
  rw [h1]
  have h2 : ((↑s : ℤ) + (↑(0#i64) : ℤ)) = (↑s : ℤ) := by
    show (↑s : ℤ) + 0 = (↑s : ℤ)
    ring
  rw [h2]
  exact tryMk_val_test s

/-- One reduction step of the loop body, given the index element. -/
theorem body_test (nums : Slice Std.I64) (n : Std.Usize) (a s : Std.I64) (i : Std.Usize)
    (hlt : i < n) (x : Std.I64)
    (hx : Slice.index_usize nums i = ok x) :
    subsequence_sum_or_loop.body nums n a s i =
      Aeneas.Std.bind (s + x) (fun sum1 =>
        Aeneas.Std.bind (i + 1#usize) (fun i1 =>
          ok (ControlFlow.cont (a ||| x ||| sum1, sum1, i1)))) := by
  unfold subsequence_sum_or_loop.body
  rw [if_pos hlt]
  simp only [bind_ok, lift, hx]

/-- One iteration of the loop: a single `bind` over the body. -/
theorem loop_step (nums : Slice Std.I64) (n : Std.Usize) (a s : Std.I64) (i : Std.Usize) :
    subsequence_sum_or_loop nums a s n i =
      Aeneas.Std.bind (subsequence_sum_or_loop.body nums n a s i)
        (fun r => match r with
          | ControlFlow.cont t => Aeneas.Std.loop
              (fun x => subsequence_sum_or_loop.body nums n x.1 x.2.1 x.2.2) t
          | ControlFlow.done a => ok a) := by
  rw [subsequence_sum_or_loop.eq_def]
  conv_lhs => unfold Aeneas.Std.loop
  simp only []
  congr 1
  funext r
  cases r <;> rfl

/-- The underlying list of integer values of `nums`. -/
def vals' (nums : Slice Std.I64) : List Int := nums.val.map (fun x => x.val)

/-- When the element at index `i` is zero, reading it yields `0#i64`. -/
theorem index_zero (nums : Slice Std.I64) (i : Std.Usize)
    (hi : (i : ℕ) < nums.val.length)
    (h : (vals' nums).getD i 0 = 0) :
    Slice.index_usize nums i = ok (0#i64) := by
  unfold Slice.index_usize
  have hidx : nums[i]? = some (nums.val[(i : ℕ)]) := by
    show nums.val[(i : ℕ)]? = some (nums.val[(i : ℕ)])
    rw [List.getElem?_eq_getElem hi]
  rw [hidx]
  show ok (nums.val[(i : ℕ)]) = ok (0#i64)
  congr 1
  have hv : (nums.val[(i : ℕ)]).val = 0 := by
    have : (vals' nums).getD (i : ℕ) 0 = (nums.val[(i : ℕ)]).val := by
      unfold vals'
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi]
      rfl
    rw [this] at h
    exact h
  have hv2 : (nums.val[(i : ℕ)]).val = (0#i64).val := by rw [hv]; rfl
  exact IScalar.val_eq_imp (nums.val[(i : ℕ)]) (0#i64) hv2

/-- Reading `i + 1` as a `UScalar` scalar yields `ok` with value `i + 1`,
provided there is no overflow. -/
theorem scalar_add_one_ok (i : Std.Usize) (hbig : (i:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    i + 1#usize = ok (UScalar.ofNatCore ((i:ℕ) + 1) hbig) := by
  show Aeneas.Std.UScalar.add i (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.ofNatCore
  have hone : ((1#usize : UScalar UScalarTy.Usize) : ℕ) = 1 := by decide
  have hbound : UScalar.check_bounds UScalarTy.Usize ((i:ℕ) + ↑(1#usize)) = true := by
    simp only [Aeneas.Std.UScalar.check_bounds, decide_eq_true_eq]
    rw [hone]; exact hbig
  rw [dif_pos hbound]
  rfl

/-- The address word size of the platform is at least `32`. -/
theorem numbits_ge : 32 ≤ UScalarTy.Usize.numBits := by
  show 32 ≤ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> omega

/-- **Key characterization.** Running the loop from index `i` with starting
answer `a` and starting sum `0#i64`, where every entry from `i` up to `n` is
zero, returns `ok a`. -/
theorem loop_zero (nums : Slice Std.I64) (n : Std.Usize)
    (hn : (n : ℕ) ≤ nums.val.length) (hlen : nums.val.length ≤ 100000) :
    ∀ (k : ℕ) (a : Std.I64) (i : Std.Usize),
      (i : ℕ) + k = (n : ℕ) →
      (∀ j : ℕ, i ≤ j → j < n → (vals' nums).getD j 0 = 0) →
      subsequence_sum_or_loop nums a (0#i64) n i = ok a := by
  intro k
  induction k with
  | zero =>
    intro a i hkn _
    have hin : ¬ (i < n) := by
      intro hlt
      have : (i : ℕ) < (n : ℕ) := hlt
      omega
    rw [loop_step]
    show Aeneas.Std.bind (subsequence_sum_or_loop.body nums n a (0#i64) i) _ = _
    unfold subsequence_sum_or_loop.body
    rw [if_neg hin]
    simp only [bind_ok]
  | succ m ih =>
    intro a i hkn hall
    have hlt : i < n := by
      have : (i : ℕ) < (i : ℕ) + (m + 1) := by omega
      rw [hkn] at this; exact this
    have hi_len : (i : ℕ) < nums.val.length := by
      omega
    have hzero : (vals' nums).getD i 0 = 0 := hall i (le_refl i) hlt
    rw [loop_step]
    rw [body_test nums n a (0#i64) i hlt _ (index_zero nums i hi_len hzero)]
    rw [add_zero_test]
    simp only [bind_ok]
    have hbig : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have hge : (17 : ℕ) ≤ UScalarTy.Usize.numBits := le_trans (by norm_num) numbits_ge
      calc (i : ℕ) + 1 ≤ (nums.val.length) := by omega
        _ ≤ 100000 := hlen
        _ < 2 ^ 17 := by norm_num
        _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hge
    have hadd : (i + 1#usize) = ok (UScalar.ofNatCore ((i : ℕ) + 1) hbig) :=
      scalar_add_one_ok i hbig
    rw [hadd]
    simp only [bind_ok]
    set i1 : Std.Usize := UScalar.ofNatCore ((i : ℕ) + 1) hbig with hi1
    have hi1val : (i1 : ℕ) = (i : ℕ) + 1 := rfl
    have hor : a ||| 0#i64 ||| 0#i64 = a := by
      rw [or_zero_test, or_zero_test]
    show subsequence_sum_or_loop nums (a ||| 0#i64 ||| 0#i64) 0#i64 n i1 = ok a
    rw [hor]
    refine ih a i1 ?_ ?_
    · rw [hi1val]; omega
    · intro j hj hjn
      apply hall j
      · omega
      · exact hjn

end Aegis.SubsequenceSumOr.Loop

end -- Aegis.SubsequenceSumOr.LoopHelpers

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
  intro r hr hzero
  have hlen : (Slice.len nums : ℕ) = nums.val.length := rfl
  have hres :
      subsequence_sum_or_loop nums (0#i64) (0#i64) (Slice.len nums) (0#usize) = ok (0#i64) := by
    refine Aegis.SubsequenceSumOr.Loop.loop_zero nums (Slice.len nums) (by rw [hlen]) hn2
      (Slice.len nums) (0#i64) (0#usize) (by simp) ?_
    intro j _ hjn
    have hjn' : j < nums.val.length := by rw [hlen] at hjn; exact hjn
    exact hzero j hjn'
  have hdef : subsequence_sum_or nums
      = subsequence_sum_or_loop nums (0#i64) (0#i64) (Slice.len nums) (0#usize) := rfl
  rw [hdef, hres] at hr
  have hr0 : r = (0#i64) := by
    exact ok.injEq.mp hr.symm
  rw [hr0]
  rfl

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
