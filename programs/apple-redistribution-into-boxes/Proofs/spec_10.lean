import Aegis.MinimumBoxes.Code.Funs

/-
Proof of `spec_10` (apple-redistribution-into-boxes).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MinimumBoxes.SpecHelpers

/-!
# Helper lemmas for `Aegis.MinimumBoxes.minimum_boxes`

Reusable low-level facts about the Aeneas `Slice`/`UScalar`/`I64` monadic
arithmetic used in the `minimum_boxes` loops, plus a specification of loop 0
(the apple-summing loop) in terms of an integer partial sum.
-/

open Aeneas Aeneas.Std Result Aegis.MinimumBoxes

namespace Aegis.MinimumBoxes.Spec

/-- Index lemma: for a valid index, `index_usize` returns the element. -/
theorem index_usize_ok (s : Slice Std.I64) (i : Usize) (h : i.val < s.val.length) :
    s.index_usize i = Result.ok (s.val[i.val]) := by
  have key : s[i]? = some (s.val[i.val]) := List.getElem?_eq_getElem h
  unfold Slice.index_usize
  rw [key]

/-- Adding two `I64`s whose sum is in range succeeds. -/
theorem i64_add_ok (x y : Std.I64) (hlo : (-2^63 ≤ x.val + y.val)) (hhi : (x.val + y.val) < 2^63) :
    ∃ v : Std.I64, x + y = Result.ok v ∧ v.val = x.val + y.val := by
  refine ⟨IScalar.ofIntCore (x.val + y.val) ⟨hlo, hhi⟩, ?_, ?_⟩
  · have hb : IScalar.check_bounds IScalarTy.I64 (x.val + y.val) = true := by
      unfold IScalar.check_bounds
      simp only [IScalarTy.I64_numBits_eq]
      rw [decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · exact hlo
      · exact hhi
    unfold Std.I64 instHAddIScalarResult IScalar.add IScalar.tryMk IScalar.tryMkOpt
    simp only [hb, dif_pos]
    rfl
  · exact IScalar.ofInt_val_eq (x := x.val + y.val) _

/-- The length field equals the underlying list length. -/
theorem len_val_eq (s : Slice Std.I64) : (Slice.len s).val = s.val.length := by
  unfold Slice.len
  exact Usize.ofNatCore_val_eq _

/-- The length field equals `leng`. -/
theorem len_eq_leng (s : Slice Std.I64) : (Slice.len s).val = s.leng := by
  rw [len_val_eq]
  exact Data.ListN.ListN_length s.list

/-- Comparison with `Slice.len` in terms of `leng`. -/
theorem lt_len_iff (s : Slice Std.I64) (i : Usize) :
    (i < Slice.len s) ↔ i.val < s.leng := by
  rw [UScalar.lt_equiv, len_eq_leng]

/-- Adding one to a `Usize` with no overflow succeeds. -/
theorem usize_add_one_ok (i : Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Usize) = Result.ok ⟨i.val + 1, h⟩ := by
  have heq : (i + 1#usize : Result Usize) = UScalar.add i (1#usize) := rfl
  rw [heq]
  unfold UScalar.add
  simp only [UScalar.tryMk, UScalar.tryMkOpt]
  have hb : UScalar.check_bounds UScalarTy.Usize
      (((i : UScalar UScalarTy.Usize)).val + ((1#usize : Usize) : UScalar UScalarTy.Usize).val)
      = true := by
    unfold UScalar.check_bounds
    rw [UScalarTy.Usize_numBits_eq, decide_eq_true_eq]
    exact h
  simp only [hb, dif_pos]
  rfl

/-- Partial sum (in `ℤ`) of the entries from index `n` to the end, as a function
of a plain natural-number index. -/
def partialSumZ (apple : Slice Std.I64) (n : ℕ) : ℤ :=
  ((apple.val.drop n).map (fun x => x.val)).sum

/-- Loop 0 computes the partial sum, provided the running sum stays in range. -/
theorem loop0_spec (apple : Slice Std.I64)
    (h_nonneg : ∀ x ∈ apple.val, (0 : ℤ) ≤ x.val)
    (h_len : (apple.leng : ℕ) ≤ 50) :
    ∀ (k : ℕ) (t : Std.I64) (i : Usize),
      apple.leng - i.val = k → i.val ≤ apple.leng →
      (0 ≤ t.val ∧ t.val + partialSumZ apple i.val < 2^63) →
      ∃ v : Std.I64,
        minimum_boxes_loop0 apple t i = Result.ok v ∧
          v.val = t.val + partialSumZ apple i.val := by
  intro k
  induction k with
  | zero =>
    intro t i hrem hle hrange
    have hi : i.val = apple.leng := by omega
    have hnot : ¬ (i < Slice.len apple) := by
      rw [lt_len_iff]; omega
    refine ⟨t, ?_, ?_⟩
    · unfold minimum_boxes_loop0 loop
      simp only [minimum_boxes_loop0.body]
      rw [if_neg hnot]
      simp only [bind_ok]
    · have hlen : apple.val.length = apple.leng := Data.ListN.ListN_length apple.list
      have hd : apple.val.drop i.val = [] := by
        apply List.drop_eq_nil_iff.2
        rw [hlen]; omega
      have hps : partialSumZ apple i.val = 0 := by
        simp only [partialSumZ, hd, List.map_nil, List.sum_nil]
      rw [hps, Int.add_zero]
  | succ k ih =>
    intro t i hrem hle hrange
    have hi : i.val < apple.leng := by omega
    have hidx_lt : i.val < apple.val.length := by
      have hlen : apple.val.length = apple.leng := Data.ListN.ListN_length apple.list
      omega
    have hdrop : apple.val.drop i.val =
        apple.val[i.val] :: apple.val.drop (i.val + 1) := List.drop_eq_getElem_cons hidx_lt
    have hps : partialSumZ apple i.val =
        apple.val[i.val].val + partialSumZ apple (i.val + 1) := by
      simp only [partialSumZ, hdrop, List.map_cons, List.sum_cons]
    -- partial sums are nonnegative (entries are positive)
    have hps_nonneg : (0 : ℤ) ≤ partialSumZ apple (i.val + 1) := by
      apply List.sum_nonneg
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact h_nonneg a (List.mem_of_mem_drop ha)
    have hle1 : apple.val[i.val].val ≤ partialSumZ apple i.val := by
      rw [hps]; omega
    -- range facts
    have ht_nonneg : (0 : ℤ) ≤ t.val := hrange.1
    have hrhi : (t.val + partialSumZ apple i.val < 2^63) := hrange.2
    -- the i64 addition t + apple.val[i.val] is in range
    have h0 : (0 : ℤ) ≤ (apple.val[i.val] : Std.I64) :=
      h_nonneg _ (List.getElem_mem hidx_lt)
    have hadd_lo : (-2^63 ≤ t.val + apple.val[i.val].val) := by
      omega
    have hadd_hi : (t.val + apple.val[i.val].val < 2^63) := by
      have : t.val + apple.val[i.val].val ≤ t.val + partialSumZ apple i.val := by omega
      omega
    obtain ⟨w, hw_eq, hw_val⟩ := i64_add_ok t (apple.val[i.val]) hadd_lo hadd_hi
    -- the usize successor
    have hbound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have hpb : (6 : ℕ) ≤ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h32 | h64
        · omega
        · omega
      have hpow : (2 : ℕ) ^ 6 ≤ 2 ^ System.Platform.numBits :=
        Nat.pow_le_pow_right (by norm_num) hpb
      simp only [UScalarTy.Usize_numBits_eq]
      omega
    have hsucc_eq : (i + 1#usize : Result Usize) = Result.ok ⟨i.val + 1, hbound⟩ :=
      usize_add_one_ok i hbound
    -- IH at index i.val + 1 with running total w
    have hrange' : (0 ≤ w.val ∧ w.val + partialSumZ apple (i.val + 1) < 2^63) := by
      have hw0 : (0 : ℤ) ≤ w.val := by
        rw [hw_val]; omega
      refine ⟨hw0, ?_⟩
      rw [hw_val, hps] at *
      omega
    have hidxval : (⟨i.val + 1, hbound⟩ : Usize).val = i.val + 1 := rfl
    have hrem' : apple.leng - (⟨i.val + 1, hbound⟩ : Usize).val = k := by
      rw [hidxval]; omega
    have hle' : (⟨i.val + 1, hbound⟩ : Usize).val ≤ apple.leng := by
      rw [hidxval]; omega
    obtain ⟨v, hv_eq, hv_val⟩ := ih w ⟨i.val + 1, hbound⟩ hrem' hle' hrange'
    refine ⟨v, ?_, ?_⟩
    · -- reduce the body bind chain to match `minimum_boxes_loop0 apple w succ`
      have hilt : i < Slice.len apple := by rw [lt_len_iff]; exact hi
      have key : minimum_boxes_loop0 apple t i
          = minimum_boxes_loop0 apple w (⟨i.val + 1, hbound⟩ : Usize) := by
        conv_lhs =>
          unfold minimum_boxes_loop0 loop
          simp only [minimum_boxes_loop0.body]
          rw [if_pos hilt, index_usize_ok apple i hidx_lt, bind_ok,
            show (t + apple.val[i.val] : Result Std.I64) = Result.ok w from hw_eq, bind_ok,
            hsucc_eq, bind_ok]
        simp only [bind_ok]
        rfl
      rw [key]; exact hv_eq
    · -- value equality
      have hsv : partialSumZ apple (⟨i.val + 1, hbound⟩ : Usize).val
          = partialSumZ apple (i.val + 1) := rfl
      rw [hv_val, hw_val, hsv, hps]
      ring

/-- `partialSumZ apple 0` is the full sum of the entries, i.e. `sliceSum`. -/
theorem partialSumZ_zero (apple : Slice Std.I64) :
    partialSumZ apple 0 = (apple.val.map (fun x => x.val)).sum := by
  simp only [partialSumZ, List.drop_zero]

/-- If the two apples give the same loop-0 result, the full `minimum_boxes`
computation agrees. -/
theorem minimum_boxes_congr_loop0 (apple1 apple2 capacity : Slice Std.I64)
    (h : minimum_boxes_loop0 apple1 0#i64 0#usize
        = minimum_boxes_loop0 apple2 0#i64 0#usize) :
    minimum_boxes apple1 capacity = minimum_boxes apple2 capacity := by
  unfold minimum_boxes
  rw [h]

end Aegis.MinimumBoxes.Spec

end -- Aegis.MinimumBoxes.SpecHelpers

/-!
# Specifications of `Aegis.MinimumBoxes.minimum_boxes`

LeetCode problem `apple-redistribution-into-boxes`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
  open Aegis.MinimumBoxes

  namespace AegisSpec.MinimumBoxes

  open scoped BigOperators

  def sliceSum (s : Slice Std.I64) : ℤ := (s.val.map (fun x => x.val)).sum

  def entry (s : Slice Std.I64) (j : ℕ) : ℤ := (s.val[j]?).elim 0 (fun x => x.val)

  def sumOver (s : Slice Std.I64) (B : Finset ℕ) : ℤ := ∑ j ∈ B, entry s j

  def minEntry (s : Slice Std.I64) : ℤ :=
    match s.val.map (fun x => x.val) with
    | [] => 0
    | x :: xs => xs.foldl min x

  def maxEntry (s : Slice Std.I64) : ℤ :=
    match s.val.map (fun x => x.val) with
    | [] => 0
    | x :: xs => xs.foldl max x

  def prefixSum (c : List Std.I64) (k : ℕ) : ℤ := ((c.take k).map (fun x => x.val)).sum

  def SortedNonincreasing (c : List Std.I64) : Prop := c.Pairwise (fun a b => b.val ≤ a.val)

  def IsNonincreasingSort (c : List Std.I64) (s : Slice Std.I64) : Prop :=
    SortedNonincreasing c ∧ c.Perm s.val

  def IsPermutationOf (s' s : Slice Std.I64) : Prop :=
    ∃ e : Fin s'.val.length ≃ Fin s.val.length,
      ∀ i : Fin s'.val.length, s'.val.get i = s.val.get (e i)

  def IsIndexSet (s : Slice Std.I64) (B : Finset ℕ) : Prop :=
    B ⊆ Finset.range (Slice.len s).val

  def ApplePre (apple : Slice Std.I64) : Prop :=
    1 ≤ (Slice.len apple).val ∧ (Slice.len apple).val ≤ 50 ∧
      ∀ x ∈ apple.val, 1 ≤ x.val ∧ x.val ≤ 50

  def CapacityPre (capacity : Slice Std.I64) : Prop :=
    1 ≤ (Slice.len capacity).val ∧ (Slice.len capacity).val ≤ 50 ∧
      ∀ x ∈ capacity.val, 1 ≤ x.val ∧ x.val ≤ 50

  /-- The function returns a result r, and r is the least integer k with 1 <= k <= len(capacity) for which there exists a set B of indices into capacity such that |B| = k and sum_{j in B} capacity[j] >= S. Equivalently, r boxes suffice to hold all apples, and no smaller positive number of boxes suffices.
    Preconditions: Let S = sum_{i=0}^{len(apple)-1} apple[i]. The inputs satisfy 1 <= len(apple) <= 50, 1 <= len(capacity) <= 50, 1 <= apple[i] <= 50 for every i with 0 <= i < len(apple), 1 <= capacity[j] <= 50 for every j with 0 <= j < len(capacity), and S <= sum_{j=0}^{len(capacity)-1} capacity[j]. -/
  theorem spec_1 (apple capacity : Slice Std.I64)
      (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
      (h_sum : sliceSum apple ≤ sliceSum capacity) :
      ∃ r : Std.I64,
        minimum_boxes apple capacity = Result.ok r ∧
        (1 ≤ r.val ∧ r.val ≤ ((Slice.len capacity).val : ℤ)) ∧
        (∃ B : Finset ℕ,
          IsIndexSet capacity B ∧ (B.card : ℤ) = r.val ∧ sliceSum apple ≤ sumOver capacity B) ∧
        (∀ B : Finset ℕ,
          IsIndexSet capacity B → 0 < B.card → (B.card : ℤ) < r.val →
            sumOver capacity B < sliceSum apple) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (apple capacity : Slice Std.I64)
        (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
        (h_sum : sliceSum apple ≤ sliceSum capacity), ∃ r : Std.I64,
          minimum_boxes apple capacity = Result.ok r ∧
          (1 ≤ r.val ∧ r.val ≤ ((Slice.len capacity).val : ℤ)) ∧
          (∃ B : Finset ℕ,
            IsIndexSet capacity B ∧ (B.card : ℤ) = r.val ∧ sliceSum apple ≤ sumOver capacity B) ∧
          (∀ B : Finset ℕ,
            IsIndexSet capacity B → 0 < B.card → (B.card : ℤ) < r.val →
              sumOver capacity B < sliceSum apple)) := by
    sorry

  /-- The function returns a result r (it does not fail) for every input satisfying the preconditions.
    Preconditions: Let S = sum_{i=0}^{len(apple)-1} apple[i]. The inputs satisfy 1 <= len(apple) <= 50, 1 <= len(capacity) <= 50, 1 <= apple[i] <= 50 for every i with 0 <= i < len(apple), 1 <= capacity[j] <= 50 for every j with 0 <= j < len(capacity), and S <= sum_{j=0}^{len(capacity)-1} capacity[j]. -/
  theorem spec_2 (apple capacity : Slice Std.I64)
      (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
      (h_sum : sliceSum apple ≤ sliceSum capacity) :
      ∃ r : Std.I64, minimum_boxes apple capacity = Result.ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (apple capacity : Slice Std.I64)
        (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
        (h_sum : sliceSum apple ≤ sliceSum capacity), ∃ r : Std.I64, minimum_boxes apple capacity = Result.ok r) := by
    sorry

  /-- The function returns a result r and 1 <= r <= len(capacity).
    Preconditions: Let S = sum_{i=0}^{len(apple)-1} apple[i]. The inputs satisfy 1 <= len(apple) <= 50, 1 <= len(capacity) <= 50, 1 <= apple[i] <= 50 for every i with 0 <= i < len(apple), 1 <= capacity[j] <= 50 for every j with 0 <= j < len(capacity), and S <= sum_{j=0}^{len(capacity)-1} capacity[j]. -/
  theorem spec_3 (apple capacity : Slice Std.I64)
      (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
      (h_sum : sliceSum apple ≤ sliceSum capacity) :
      ∃ r : Std.I64,
        minimum_boxes apple capacity = Result.ok r ∧
          1 ≤ r.val ∧ r.val ≤ ((Slice.len capacity).val : ℤ) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (apple capacity : Slice Std.I64)
        (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
        (h_sum : sliceSum apple ≤ sliceSum capacity), ∃ r : Std.I64,
          minimum_boxes apple capacity = Result.ok r ∧
            1 ≤ r.val ∧ r.val ≤ ((Slice.len capacity).val : ℤ)) := by
    sorry

  /-- The function returns a result r and there exists a set B of indices into capacity with |B| = r and sum_{j in B} capacity[j] >= S.
    Preconditions: Let S = sum_{i=0}^{len(apple)-1} apple[i]. The inputs satisfy 1 <= len(apple) <= 50, 1 <= len(capacity) <= 50, 1 <= apple[i] <= 50 for every i with 0 <= i < len(apple), 1 <= capacity[j] <= 50 for every j with 0 <= j < len(capacity), and S <= sum_{j=0}^{len(capacity)-1} capacity[j]. -/
  theorem spec_4 (apple capacity : Slice Std.I64)
      (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
      (h_sum : sliceSum apple ≤ sliceSum capacity) :
      ∃ r : Std.I64,
        minimum_boxes apple capacity = Result.ok r ∧
          ∃ B : Finset ℕ,
            IsIndexSet capacity B ∧ (B.card : ℤ) = r.val ∧
              sliceSum apple ≤ sumOver capacity B := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (apple capacity : Slice Std.I64)
        (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
        (h_sum : sliceSum apple ≤ sliceSum capacity), ∃ r : Std.I64,
          minimum_boxes apple capacity = Result.ok r ∧
            ∃ B : Finset ℕ,
              IsIndexSet capacity B ∧ (B.card : ℤ) = r.val ∧
                sliceSum apple ≤ sumOver capacity B) := by
    sorry

  /-- The function returns a result r and every set B of indices into capacity with |B| < r satisfies sum_{j in B} capacity[j] < S.
    Preconditions: Let S = sum_{i=0}^{len(apple)-1} apple[i]. The inputs satisfy 1 <= len(apple) <= 50, 1 <= len(capacity) <= 50, 1 <= apple[i] <= 50 for every i with 0 <= i < len(apple), 1 <= capacity[j] <= 50 for every j with 0 <= j < len(capacity), and S <= sum_{j=0}^{len(capacity)-1} capacity[j]. -/
  theorem spec_5 (apple capacity : Slice Std.I64)
      (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
      (h_sum : sliceSum apple ≤ sliceSum capacity) :
      ∃ r : Std.I64,
        minimum_boxes apple capacity = Result.ok r ∧
          ∀ B : Finset ℕ,
            IsIndexSet capacity B → (B.card : ℤ) < r.val → sumOver capacity B < sliceSum apple := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (apple capacity : Slice Std.I64)
        (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
        (h_sum : sliceSum apple ≤ sliceSum capacity), ∃ r : Std.I64,
          minimum_boxes apple capacity = Result.ok r ∧
            ∀ B : Finset ℕ,
              IsIndexSet capacity B → (B.card : ℤ) < r.val → sumOver capacity B < sliceSum apple) := by
    sorry

  /-- The function returns a result r, and r = 1 if and only if there exists an index j with 0 <= j < len(capacity) and capacity[j] >= S.
    Preconditions: Let S = sum_{i=0}^{len(apple)-1} apple[i]. The inputs satisfy 1 <= len(apple) <= 50, 1 <= len(capacity) <= 50, 1 <= apple[i] <= 50 for every i with 0 <= i < len(apple), 1 <= capacity[j] <= 50 for every j with 0 <= j < len(capacity), and S <= sum_{j=0}^{len(capacity)-1} capacity[j]. -/
  theorem spec_6 (apple capacity : Slice Std.I64)
      (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
      (h_sum : sliceSum apple ≤ sliceSum capacity) :
      ∃ r : Std.I64,
        minimum_boxes apple capacity = Result.ok r ∧
          (r.val = 1 ↔
            ∃ j : ℕ, j < (Slice.len capacity).val ∧ sliceSum apple ≤ entry capacity j) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (apple capacity : Slice Std.I64)
        (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
        (h_sum : sliceSum apple ≤ sliceSum capacity), ∃ r : Std.I64,
          minimum_boxes apple capacity = Result.ok r ∧
            (r.val = 1 ↔
              ∃ j : ℕ, j < (Slice.len capacity).val ∧ sliceSum apple ≤ entry capacity j)) := by
    sorry

  /-- Let C = sum_{j=0}^{len(capacity)-1} capacity[j] and let cmin = min_{0 <= j < len(capacity)} capacity[j], which is well-defined because len(capacity) >= 1. The function returns a result r, and r = len(capacity) if and only if C - cmin < S.
    Preconditions: Let S = sum_{i=0}^{len(apple)-1} apple[i]. The inputs satisfy 1 <= len(apple) <= 50, 1 <= len(capacity) <= 50, 1 <= apple[i] <= 50 for every i with 0 <= i < len(apple), 1 <= capacity[j] <= 50 for every j with 0 <= j < len(capacity), and S <= sum_{j=0}^{len(capacity)-1} capacity[j]. -/
  theorem spec_7 (apple capacity : Slice Std.I64)
      (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
      (h_sum : sliceSum apple ≤ sliceSum capacity) :
      ∃ r : Std.I64,
        minimum_boxes apple capacity = Result.ok r ∧
          (r.val = ((Slice.len capacity).val : ℤ) ↔
            sliceSum capacity - minEntry capacity < sliceSum apple) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (apple capacity : Slice Std.I64)
        (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
        (h_sum : sliceSum apple ≤ sliceSum capacity), ∃ r : Std.I64,
          minimum_boxes apple capacity = Result.ok r ∧
            (r.val = ((Slice.len capacity).val : ℤ) ↔
              sliceSum capacity - minEntry capacity < sliceSum apple)) := by
    sorry

  /-- Let Cmax = max_{0 <= j < len(capacity)} capacity[j]. The function returns a result r and r * Cmax >= S.
    Preconditions: Let S = sum_{i=0}^{len(apple)-1} apple[i]. The inputs satisfy 1 <= len(apple) <= 50, 1 <= len(capacity) <= 50, 1 <= apple[i] <= 50 for every i with 0 <= i < len(apple), 1 <= capacity[j] <= 50 for every j with 0 <= j < len(capacity), and S <= sum_{j=0}^{len(capacity)-1} capacity[j]. -/
  theorem spec_8 (apple capacity : Slice Std.I64)
      (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
      (h_sum : sliceSum apple ≤ sliceSum capacity) :
      ∃ r : Std.I64,
        minimum_boxes apple capacity = Result.ok r ∧ sliceSum apple ≤ r.val * maxEntry capacity := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (apple capacity : Slice Std.I64)
        (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
        (h_sum : sliceSum apple ≤ sliceSum capacity), ∃ r : Std.I64,
          minimum_boxes apple capacity = Result.ok r ∧ sliceSum apple ≤ r.val * maxEntry capacity) := by
    sorry

  /-- Whenever minimum_boxes apple1 capacity returns r1 and minimum_boxes apple2 capacity returns r2, we have r1 <= r2.
    Preconditions: Let apple1 and apple2 be any two slices satisfying 1 <= len(apple1) <= 50, 1 <= len(apple2) <= 50, and all their entries lie in [1,50]. Let S1 = sum_{i=0}^{len(apple1)-1} apple1[i] and S2 = sum_{i=0}^{len(apple2)-1} apple2[i]. Assume S1 <= S2 and S2 <= sum_{j=0}^{len(capacity)-1} capacity[j], where capacity satisfies 1 <= len(capacity) <= 50 and all its entries lie in [1,50]. -/
  theorem spec_9 (apple1 apple2 capacity : Slice Std.I64)
      (h_apple1 : ApplePre apple1) (h_apple2 : ApplePre apple2)
      (h_capacity : CapacityPre capacity)
      (h_mono : sliceSum apple1 ≤ sliceSum apple2)
      (h_sum : sliceSum apple2 ≤ sliceSum capacity) :
      ∀ r1 r2 : Std.I64,
        minimum_boxes apple1 capacity = Result.ok r1 → minimum_boxes apple2 capacity = Result.ok r2 →
          r1.val ≤ r2.val := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (apple1 apple2 capacity : Slice Std.I64)
        (h_apple1 : ApplePre apple1) (h_apple2 : ApplePre apple2)
        (h_capacity : CapacityPre capacity)
        (h_mono : sliceSum apple1 ≤ sliceSum apple2)
        (h_sum : sliceSum apple2 ≤ sliceSum capacity), ∀ r1 r2 : Std.I64,
          minimum_boxes apple1 capacity = Result.ok r1 → minimum_boxes apple2 capacity = Result.ok r2 →
            r1.val ≤ r2.val) := by
    sorry

  /-- Whenever minimum_boxes apple1 capacity returns r1 and minimum_boxes apple2 capacity returns r2, we have r1 = r2.
    Preconditions: Let apple1 and apple2 be any two slices satisfying 1 <= len(apple1) <= 50, 1 <= len(apple2) <= 50, and all their entries lie in [1,50]. Let S = sum_{i=0}^{len(apple1)-1} apple1[i] = sum_{i=0}^{len(apple2)-1} apple2[i]. Assume S <= sum_{j=0}^{len(capacity)-1} capacity[j], where capacity satisfies 1 <= len(capacity) <= 50 and all its entries lie in [1,50]. -/
  theorem spec_10 (apple1 apple2 capacity : Slice Std.I64)
      (h_apple1 : ApplePre apple1) (h_apple2 : ApplePre apple2)
      (h_capacity : CapacityPre capacity)
      (h_eq : sliceSum apple1 = sliceSum apple2)
      (h_sum : sliceSum apple2 ≤ sliceSum capacity) :
      ∀ r1 r2 : Std.I64,
        minimum_boxes apple1 capacity = Result.ok r1 → minimum_boxes apple2 capacity = Result.ok r2 →
          r1.val = r2.val := by
    have hnn1 : ∀ x ∈ apple1.val, (0 : ℤ) ≤ x.val := by
      intro x hx
      have := h_apple1.2.2 x hx; omega
    have hnn2 : ∀ x ∈ apple2.val, (0 : ℤ) ≤ x.val := by
      intro x hx
      have := h_apple2.2.2 x hx; omega
    have hlen1 : apple1.leng ≤ 50 := by
      have h := h_apple1.2.1
      rwa [Aegis.MinimumBoxes.Spec.len_eq_leng] at h
    have hlen2 : apple2.leng ≤ 50 := by
      have h := h_apple2.2.1
      rwa [Aegis.MinimumBoxes.Spec.len_eq_leng] at h
    -- the full sum is bounded by 2500 < 2^63
    have hsum_bound : ∀ apple : Slice Std.I64,
        (∀ x ∈ apple.val, x.val ≤ 50) → (apple.leng : ℕ) ≤ 50 →
        (apple.val.map (fun x => x.val)).sum < 2^63 := by
      intro apple hle hlen
      have hbd : ∀ y ∈ apple.val.map (fun x => x.val), y ≤ (50 : ℤ) := by
        intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        exact hle a ha
      have hle2 : (apple.val.map (fun x => x.val)).length = apple.leng := by
        rw [List.length_map]
        exact Data.ListN.ListN_length apple.list
      have hsum := List.sum_le_card_nsmul (apple.val.map (fun x => x.val)) (50 : ℤ) hbd
      rw [hle2] at hsum
      simp only [nsmul_eq_mul] at hsum
      have hlenZ : (apple.leng : ℤ) ≤ 50 := by exact_mod_cast hlen
      have hfinal : (apple.val.map (fun x => x.val)).sum ≤ 2500 := by
        calc (apple.val.map (fun x => x.val)).sum ≤ (apple.leng : ℤ) * 50 := hsum
          _ ≤ 50 * 50 := by nlinarith [hlenZ]
          _ = 2500 := by norm_num
      omega
    -- loop-0 results for both apples
    obtain ⟨v1, hloop1, hv1⟩ :=
      Aegis.MinimumBoxes.Spec.loop0_spec apple1 hnn1 hlen1 apple1.leng 0#i64 0#usize
        (by simp) (by simp) ⟨by norm_num, by
          have hz0 : ((0#usize : Usize) : ℕ) = 0 := rfl
          have hzI : ((0#i64 : Std.I64) : ℤ) = 0 := rfl
          rw [hz0, hzI, zero_add,
            Aegis.MinimumBoxes.Spec.partialSumZ_zero]
          exact hsum_bound apple1 (fun x hx => (h_apple1.2.2 x hx).2) hlen1⟩
    obtain ⟨v2, hloop2, hv2⟩ :=
      Aegis.MinimumBoxes.Spec.loop0_spec apple2 hnn2 hlen2 apple2.leng 0#i64 0#usize
        (by simp) (by simp) ⟨by norm_num, by
          have hz0 : ((0#usize : Usize) : ℕ) = 0 := rfl
          have hzI : ((0#i64 : Std.I64) : ℤ) = 0 := rfl
          rw [hz0, hzI, zero_add,
            Aegis.MinimumBoxes.Spec.partialSumZ_zero]
          exact hsum_bound apple2 (fun x hx => (h_apple2.2.2 x hx).2) hlen2⟩
    -- the two loop-0 results agree
    have hsum1 : sliceSum apple1 = v1.val := by
      simp only [sliceSum, ← Aegis.MinimumBoxes.Spec.partialSumZ_zero]
      rw [hv1]; simp
    have hsum2 : sliceSum apple2 = v2.val := by
      simp only [sliceSum, ← Aegis.MinimumBoxes.Spec.partialSumZ_zero]
      rw [hv2]; simp
    have hv12 : v1.val = v2.val := by
      rw [← hsum1, ← hsum2, h_eq]
    have hloop_eq : minimum_boxes_loop0 apple1 0#i64 0#usize
        = minimum_boxes_loop0 apple2 0#i64 0#usize := by
      rw [hloop1, hloop2]
      have hv2eq : v1 = v2 := IScalar.val_eq_imp _ _ hv12
      rw [hv2eq]
    have hmb : minimum_boxes apple1 capacity = minimum_boxes apple2 capacity :=
      Aegis.MinimumBoxes.Spec.minimum_boxes_congr_loop0 apple1 apple2 capacity hloop_eq
    intro r1 r2 hr1 hr2
    rw [hmb] at hr1
    have hok : Result.ok r1 = Result.ok r2 := hr1.symm.trans hr2
    unfold Aeneas.Std.Result at hok
    have hr12 : r1 = r2 := Data.Coinductive.ret_inj.mp hok
    rw [hr12]

  theorem spec_10_neg :
      ¬ (∀ (apple1 apple2 capacity : Slice Std.I64)
        (h_apple1 : ApplePre apple1) (h_apple2 : ApplePre apple2)
        (h_capacity : CapacityPre capacity)
        (h_eq : sliceSum apple1 = sliceSum apple2)
        (h_sum : sliceSum apple2 ≤ sliceSum capacity), ∀ r1 r2 : Std.I64,
          minimum_boxes apple1 capacity = Result.ok r1 → minimum_boxes apple2 capacity = Result.ok r2 →
            r1.val = r2.val) := by
    sorry

  /-- Whenever minimum_boxes apple capacity returns r and minimum_boxes apple capacity' returns r', we have r = r'.
    Preconditions: Let capacity' be a slice with len(capacity') = len(capacity) that is a permutation of capacity: there is a bijection f from {0,...,len(capacity)-1} to itself such that capacity'[i] = capacity[f(i)] for every i. Let apple satisfy 1 <= len(apple) <= 50 with all entries in [1,50], and let S = sum_{i=0}^{len(apple)-1} apple[i] <= sum_{j=0}^{len(capacity)-1} capacity[j]. Also capacity satisfies 1 <= len(capacity) <= 50 with all entries in [1,50]. -/
  theorem spec_11 (apple capacity capacity' : Slice Std.I64)
      (h_perm : IsPermutationOf capacity' capacity)
      (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
      (h_sum : sliceSum apple ≤ sliceSum capacity) :
      ∀ r r' : Std.I64,
        minimum_boxes apple capacity = Result.ok r → minimum_boxes apple capacity' = Result.ok r' →
          r.val = r'.val := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (apple capacity capacity' : Slice Std.I64)
        (h_perm : IsPermutationOf capacity' capacity)
        (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
        (h_sum : sliceSum apple ≤ sliceSum capacity), ∀ r r' : Std.I64,
          minimum_boxes apple capacity = Result.ok r → minimum_boxes apple capacity' = Result.ok r' →
            r.val = r'.val) := by
    sorry

  /-- Whenever minimum_boxes apple capacity1 returns r1 and minimum_boxes apple capacity2 returns r2, we have r2 <= r1.
    Preconditions: Let capacity1 and capacity2 be slices of the same length m with 1 <= m <= 50, all entries in [1,50], and capacity1[j] <= capacity2[j] for every j with 0 <= j < m. Let apple satisfy 1 <= len(apple) <= 50 with all entries in [1,50], and let S = sum_{i=0}^{len(apple)-1} apple[i]. Assume S <= sum_{j=0}^{m-1} capacity1[j]. -/
  theorem spec_12 (apple capacity1 capacity2 : Slice Std.I64) (m : ℕ)
      (h_apple : ApplePre apple)
      (h_len1 : (Slice.len capacity1).val = m) (h_len2 : (Slice.len capacity2).val = m)
      (h_m : 1 ≤ m ∧ m ≤ 50)
      (h_entries1 : ∀ x ∈ capacity1.val, 1 ≤ x.val ∧ x.val ≤ 50)
      (h_entries2 : ∀ x ∈ capacity2.val, 1 ≤ x.val ∧ x.val ≤ 50)
      (h_pointwise : ∀ j : ℕ, j < m → entry capacity1 j ≤ entry capacity2 j)
      (h_sum : sliceSum apple ≤ sliceSum capacity1) :
      ∀ r1 r2 : Std.I64,
        minimum_boxes apple capacity1 = Result.ok r1 →
          minimum_boxes apple capacity2 = Result.ok r2 → r2.val ≤ r1.val := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (apple capacity1 capacity2 : Slice Std.I64) (m : ℕ)
        (h_apple : ApplePre apple)
        (h_len1 : (Slice.len capacity1).val = m) (h_len2 : (Slice.len capacity2).val = m)
        (h_m : 1 ≤ m ∧ m ≤ 50)
        (h_entries1 : ∀ x ∈ capacity1.val, 1 ≤ x.val ∧ x.val ≤ 50)
        (h_entries2 : ∀ x ∈ capacity2.val, 1 ≤ x.val ∧ x.val ≤ 50)
        (h_pointwise : ∀ j : ℕ, j < m → entry capacity1 j ≤ entry capacity2 j)
        (h_sum : sliceSum apple ≤ sliceSum capacity1), ∀ r1 r2 : Std.I64,
          minimum_boxes apple capacity1 = Result.ok r1 →
            minimum_boxes apple capacity2 = Result.ok r2 → r2.val ≤ r1.val) := by
    sorry

  /-- Let c1 >= c2 >= ... >= cm be the values capacity[0],...,capacity[m-1] sorted in nonincreasing order, where m = len(capacity). The function returns a result r and sum_{i=1}^{r} ci >= S.
    Preconditions: Let S = sum_{i=0}^{len(apple)-1} apple[i]. The inputs satisfy 1 <= len(apple) <= 50, 1 <= len(capacity) <= 50, 1 <= apple[i] <= 50 for every i with 0 <= i < len(apple), 1 <= capacity[j] <= 50 for every j with 0 <= j < len(capacity), and S <= sum_{j=0}^{len(capacity)-1} capacity[j]. -/
  theorem spec_13 (apple capacity : Slice Std.I64)
      (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
      (h_sum : sliceSum apple ≤ sliceSum capacity) :
      ∃ r : Std.I64,
        minimum_boxes apple capacity = Result.ok r ∧
          ∀ c : List Std.I64,
            IsNonincreasingSort c capacity → sliceSum apple ≤ prefixSum c r.val.toNat := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (apple capacity : Slice Std.I64)
        (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
        (h_sum : sliceSum apple ≤ sliceSum capacity), ∃ r : Std.I64,
          minimum_boxes apple capacity = Result.ok r ∧
            ∀ c : List Std.I64,
              IsNonincreasingSort c capacity → sliceSum apple ≤ prefixSum c r.val.toNat) := by
    sorry

  /-- Let c1 >= c2 >= ... >= cm be the values capacity[0],...,capacity[m-1] sorted in nonincreasing order, where m = len(capacity). The function returns a result r and sum_{i=1}^{r-1} ci < S, with the convention that the empty sum when r = 1 is 0.
    Preconditions: Let S = sum_{i=0}^{len(apple)-1} apple[i]. The inputs satisfy 1 <= len(apple) <= 50, 1 <= len(capacity) <= 50, 1 <= apple[i] <= 50 for every i with 0 <= i < len(apple), 1 <= capacity[j] <= 50 for every j with 0 <= j < len(capacity), and S <= sum_{j=0}^{len(capacity)-1} capacity[j]. -/
  theorem spec_14 (apple capacity : Slice Std.I64)
      (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
      (h_sum : sliceSum apple ≤ sliceSum capacity) :
      ∃ r : Std.I64,
        minimum_boxes apple capacity = Result.ok r ∧
          ∀ c : List Std.I64,
            IsNonincreasingSort c capacity → prefixSum c (r.val.toNat - 1) < sliceSum apple := by
    sorry

  theorem spec_14_neg :
      ¬ (∀ (apple capacity : Slice Std.I64)
        (h_apple : ApplePre apple) (h_capacity : CapacityPre capacity)
        (h_sum : sliceSum apple ≤ sliceSum capacity), ∃ r : Std.I64,
          minimum_boxes apple capacity = Result.ok r ∧
            ∀ c : List Std.I64,
              IsNonincreasingSort c capacity → prefixSum c (r.val.toNat - 1) < sliceSum apple) := by
    sorry

  end AegisSpec.MinimumBoxes
