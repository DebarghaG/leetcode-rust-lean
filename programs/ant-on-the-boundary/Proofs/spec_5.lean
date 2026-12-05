import Aegis.ReturnToBoundaryCount.Code.Funs

/-
Proof of `spec_5` (ant-on-the-boundary).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.ReturnToBoundaryCount.Code.LoopHelper

/-!
# Helper lemmas for `return_to_boundary_count`

One-step unfolding equation for the compiled `loop`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.ReturnToBoundaryCount

/-- One-step unfolding equation for `Aeneas.Std.loop`. -/
theorem loop_step {α β : Type*} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      Aeneas.Std.bind (body x)
        (ControlFlow.rec (motive := fun _ => Aeneas.Std.Result β)
          (fun y => Aeneas.Std.loop body y) (fun z => Result.ok z)) := by
  unfold Aeneas.Std.loop
  congr 1
  funext r
  cases r with
  | cont y =>
    simp only []
    conv_lhs => unfold Aeneas.Std.loop
  | done z => rfl

/-- `1 ≤ UScalar.max UScalarTy.Usize`, needed to show the in-range case of
`forward_checked` on the first loop iteration. -/
theorem one_le_uscalar_max : (1 : Nat) ≤ UScalar.max UScalarTy.Usize := by
  simp only [UScalar.max]
  have h := System.Platform.numBits_pos
  have h2 : 2 ≤ 2 ^ UScalarTy.Usize.numBits := by
    calc (2:Nat) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h
  omega

/-- First step of the range iterator over `{start := 0, end := 1}`. -/
theorem next_zero_one :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      (({ start := (0#usize), «end» := (1#usize) }) : core.ops.range.Range Std.Usize) =
      Result.ok (some (0#usize),
        (({ start := (1#usize), «end» := (1#usize) }) : core.ops.range.Range Std.Usize)) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
    core.cmp.PartialOrdUsize
    core.cmp.PartialEqUsize core.cmp.impls.PartialEqUsize.eq
    core.clone.CloneUsize core.clone.impls.CloneUsize.clone
  dsimp only [core.iter.range.UScalarStep.forward_checked, liftFun2, liftFun1,
    core.iter.range.UScalarStep]
  have h := one_le_uscalar_max
  norm_num [core.cmp.impls.PartialOrdUsize.lt]
  rw [dif_pos (by omega : (0:Nat) < UScalar.max UScalarTy.Usize)]
  simp

/-- Second (terminal) step of the range iterator over `{start := 1, end := 1}`. -/
theorem next_one_one :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      (({ start := (1#usize), «end» := (1#usize) }) : core.ops.range.Range Std.Usize) =
      Result.ok (none,
        (({ start := (1#usize), «end» := (1#usize) }) : core.ops.range.Range Std.Usize)) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
    core.cmp.PartialOrdUsize
    core.cmp.PartialEqUsize core.cmp.impls.PartialEqUsize.eq
    core.clone.CloneUsize core.clone.impls.CloneUsize.clone
  dsimp only [core.iter.range.UScalarStep.forward_checked, liftFun2, liftFun1,
    core.iter.range.UScalarStep]
  norm_num [core.cmp.impls.PartialOrdUsize.lt]

end Aegis.ReturnToBoundaryCount

end -- Aegis.ReturnToBoundaryCount.Code.LoopHelper

/-!
# Specifications of `Aegis.ReturnToBoundaryCount.return_to_boundary_count`

LeetCode problem `ant-on-the-boundary`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.ReturnToBoundaryCount

  def elem (nums : Slice Std.I64) (i : Nat) : Int :=
    match nums.val[i]? with
    | some x => x.val
    | none => 0

  def prefixSum (nums : Slice Std.I64) (i : Nat) : Int :=
    ((List.range (i + 1)).map (fun k => elem nums k)).sum

  def zeroPrefixCount (nums : Slice Std.I64) : Nat :=
    ((List.range nums.val.length).filter (fun i => prefixSum nums i = 0)).length

  def notBothConsecutiveZero (nums : Slice Std.I64) : Prop :=
    ∀ i, i + 1 < nums.val.length → ¬ (prefixSum nums i = 0 ∧ prefixSum nums (i + 1) = 0)

  /-- The function returns a result: there exists an integer r such that return_to_boundary_count nums = Result.ok r. It does not fail, overflow, or panic on these inputs.
    Preconditions: 1 <= len(nums) <= 100; for every i with 0 <= i < len(nums), nums[i] != 0 and -10 <= nums[i] <= 10. -/
  theorem spec_1 (nums : Slice Std.I64)
      (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
      (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
      (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10) :
      ∃ r : Std.I64,
        Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
        (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
        (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10), ∃ r : Std.I64,
          Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r) := by
    sorry

  /-- Let n = len(nums). For 0 <= i < n let S(i) = nums[0] + nums[1] + ... + nums[i] (ordinary integer sum). Whenever the function returns a result r, r is exactly the number of indices i with 0 <= i < n such that S(i) = 0.
    Preconditions: 1 <= len(nums) <= 100; for every i with 0 <= i < len(nums), nums[i] != 0 and -10 <= nums[i] <= 10. -/
  theorem spec_2 (nums : Slice Std.I64)
      (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
      (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
      (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
      (r : Std.I64)
      (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r) :
      r.val = (zeroPrefixCount nums : Int) := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
        (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
        (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
        (r : Std.I64)
        (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r), r.val = (zeroPrefixCount nums : Int)) := by
    sorry

  /-- Whenever the function returns a result r, 0 <= r.
    Preconditions: 1 <= len(nums) <= 100; for every i with 0 <= i < len(nums), nums[i] != 0 and -10 <= nums[i] <= 10. -/
  theorem spec_3 (nums : Slice Std.I64)
      (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
      (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
      (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
      (r : Std.I64)
      (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r) :
      0 ≤ r.val := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
        (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
        (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
        (r : Std.I64)
        (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r), 0 ≤ r.val) := by
    sorry

  /-- Let n = len(nums). Whenever the function returns a result r, r <= n div 2 (integer division; equivalently r <= floor(n/2)).
    Preconditions: 1 <= len(nums) <= 100; for every i with 0 <= i < len(nums), nums[i] != 0 and -10 <= nums[i] <= 10. -/
  theorem spec_4 (nums : Slice Std.I64)
      (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
      (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
      (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
      (r : Std.I64)
      (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r) :
      r.val ≤ ((nums.val.length / 2 : Nat) : Int) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
        (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
        (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
        (r : Std.I64)
        (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r), r.val ≤ ((nums.val.length / 2 : Nat) : Int)) := by
    sorry

  /-- For a 64-bit integer `v` in range, adding it to `0#i64` in the scalar result
    monad yields `ok v`. -/
  private theorem add_zero_eq (v : Std.I64) (hv1 : (-2:ℤ)^63 ≤ (v:ℤ)) (hv2 : (v:ℤ) < 2^63) :
      (0#i64 + v : Result (Std.IScalar Std.IScalarTy.I64)) = ok v := by
    show Aeneas.Std.IScalar.add (0#i64) v = ok v
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk
      Aeneas.Std.Result.ofOption Aeneas.Std.IScalar.tryMkOpt
      Aeneas.Std.IScalar.check_bounds
    norm_num
    rw [dif_pos ⟨hv1, hv2⟩]
    show ok (IScalar.ofIntCore (↑v) _ : Std.IScalar Std.IScalarTy.I64) = ok v
    congr 1
    have hb : (-2:ℤ) ^ (Std.IScalarTy.I64.numBits - 1) ≤ (↑v:ℤ) ∧ (↑v:ℤ) < 2 ^ (Std.IScalarTy.I64.numBits - 1) :=
      ⟨by rw [show Std.IScalarTy.I64.numBits = 64 from rfl]; exact hv1,
       by rw [show Std.IScalarTy.I64.numBits = 64 from rfl]; exact hv2⟩
    have hcoe := IScalar.ofInt_val_eq (ty := Std.IScalarTy.I64) (x := (v:Std.I64)) hb
    exact IScalar.val_eq_imp _ v hcoe

  /-- Whenever the function returns a result r, r = 0.
    Preconditions: 1 <= len(nums) <= 100; for every i with 0 <= i < len(nums), nums[i] != 0 and -10 <= nums[i] <= 10; len(nums) = 1. -/
  theorem spec_5 (nums : Slice Std.I64)
      (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
      (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
      (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
      (hlen : nums.val.length = 1)
      (r : Std.I64)
      (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r) :
      r.val = 0 := by
    have hlen_eq : nums.len = (1#usize) := by
      have key : ∀ (m : Nat) (hm : m < 2 ^ UScalarTy.Usize.numBits),
          m = 1 → Usize.ofNatCore m hm = (1#usize) := by
        intro m hm hm1
        subst hm1; rfl
      unfold Slice.len
      exact key _ _ hlen
    have hidx : Slice.index_usize nums (0#usize) = ok (nums.val[0]) := by
      unfold Slice.index_usize
      simp only [getElem?]
      rw [List.get?Internal_eq_getElem?]
      rw [show ((0#usize : Std.Usize) : Nat) = 0 from rfl]
      rw [List.getElem?_eq_getElem (by rw [hlen]; omega)]
    have hiter : ({ start := (0#usize), «end» := nums.len } : core.ops.range.Range Std.Usize)
        = ({ start := (0#usize), «end» := (1#usize) }) := by rw [hlen_eq]
    unfold Aegis.ReturnToBoundaryCount.return_to_boundary_count
      Aegis.ReturnToBoundaryCount.return_to_boundary_count_loop at hres
    rw [Aegis.ReturnToBoundaryCount.loop_step] at hres
    rw [hiter] at hres
    dsimp only at hres
    unfold Aegis.ReturnToBoundaryCount.return_to_boundary_count_loop.body at hres
    rw [Aegis.ReturnToBoundaryCount.next_zero_one] at hres
    -- nums.val[0] ≠ 0 from hnonzero
    have h0 : elem nums 0 ≠ 0 := hnonzero 0 (by rw [hlen]; omega)
    have he : elem nums 0 = (nums.val[0]).val := by
      simp only [elem]
      rw [List.getElem?_eq_getElem (by rw [hlen]; omega)]
    have hz : nums.val[0] ≠ (0#i64) := by
      intro hc
      apply h0
      rw [he, hc]
      rfl
    -- bounds on nums.val[0]
    have hr0 := hrange 0 (by rw [hlen]; omega)
    have hbounds : (-2:ℤ)^63 ≤ ((nums.val[0] : Std.I64) : ℤ) ∧ ((nums.val[0] : Std.I64) : ℤ) < 2^63 := by
      constructor <;>
        · have : (-10 : Int) ≤ elem nums 0 ∧ elem nums 0 ≤ 10 := hr0
          rw [he] at this
          norm_num
          omega
    -- reduce the first iteration
    simp at hres
    rw [hidx] at hres
    simp at hres
    -- unfold the scalar addition on the outer bind
    rw [add_zero_eq _ hbounds.1 hbounds.2] at hres
    simp only [Std.pure_bind] at hres
    -- the `if` condition is false since nums.val[0] ≠ 0
    rw [if_neg hz] at hres
    -- second iteration: bind on ok reduces, then rec on cont gives the loop body
    simp only [Std.pure_bind] at hres
    rw [Aegis.ReturnToBoundaryCount.loop_step] at hres
    rw [Aegis.ReturnToBoundaryCount.next_one_one] at hres
    simp only [Std.pure_bind] at hres
    -- reduce the inner match on `none` (iota)
    simp at hres
    -- now hres : 0#i64 = r
    show (r : Int) = 0
    have hval : (r : Std.I64).val = (0#i64 : Std.I64).val := by rw [← hres]
    simpa using hval

  theorem spec_5_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
        (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
        (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
        (hlen : nums.val.length = 1)
        (r : Std.I64)
        (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r), r.val = 0) := by
    sorry

  /-- Whenever the function returns a result r, r = 1 if nums[0] + nums[1] = 0, and r = 0 otherwise.
    Preconditions: 1 <= len(nums) <= 100; for every i with 0 <= i < len(nums), nums[i] != 0 and -10 <= nums[i] <= 10; len(nums) = 2. -/
  theorem spec_6 (nums : Slice Std.I64)
      (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
      (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
      (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
      (hlen : nums.val.length = 2)
      (r : Std.I64)
      (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r) :
      r.val = if elem nums 0 + elem nums 1 = 0 then (1 : Int) else 0 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
        (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
        (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
        (hlen : nums.val.length = 2)
        (r : Std.I64)
        (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r), r.val = if elem nums 0 + elem nums 1 = 0 then (1 : Int) else 0) := by
    sorry

  /-- Let n = len(nums) and for 0 <= i < n let S(i) = nums[0] + ... + nums[i]. Whenever the function returns a result r, r = 0 if and only if there is no index i with 0 <= i < n and S(i) = 0.
    Preconditions: 1 <= len(nums) <= 100; for every i with 0 <= i < len(nums), nums[i] != 0 and -10 <= nums[i] <= 10. -/
  theorem spec_7 (nums : Slice Std.I64)
      (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
      (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
      (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
      (r : Std.I64)
      (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r) :
      (r.val = 0 ↔ ∀ i, i < nums.val.length → prefixSum nums i ≠ 0) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
        (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
        (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
        (r : Std.I64)
        (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r), (r.val = 0 ↔ ∀ i, i < nums.val.length → prefixSum nums i ≠ 0)) := by
    sorry

  /-- Let n = len(nums) and for 0 <= i < n let S(i) = nums[0] + ... + nums[i]. Whenever the function returns a result r with r > 0, there exists an index i such that 0 <= i < n, S(i) = 0, and S(j) != 0 for every j with 0 <= j < i.
    Preconditions: 1 <= len(nums) <= 100; for every i with 0 <= i < len(nums), nums[i] != 0 and -10 <= nums[i] <= 10. -/
  theorem spec_8 (nums : Slice Std.I64)
      (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
      (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
      (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
      (r : Std.I64)
      (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r)
      (hpos : 0 < r.val) :
      ∃ i, i < nums.val.length ∧ prefixSum nums i = 0 ∧
        ∀ j, j < i → prefixSum nums j ≠ 0 := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
        (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
        (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
        (r : Std.I64)
        (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r)
        (hpos : 0 < r.val), ∃ i, i < nums.val.length ∧ prefixSum nums i = 0 ∧
          ∀ j, j < i → prefixSum nums j ≠ 0) := by
    sorry

  /-- Let n = len(nums) and S(n-1) = nums[0] + ... + nums[n-1] be the final position. Whenever the function returns a result r, if S(n-1) = 0 then r >= 1.
    Preconditions: 1 <= len(nums) <= 100; for every i with 0 <= i < len(nums), nums[i] != 0 and -10 <= nums[i] <= 10. -/
  theorem spec_9 (nums : Slice Std.I64)
      (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
      (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
      (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
      (r : Std.I64)
      (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r)
      (hfinal : prefixSum nums (nums.val.length - 1) = 0) :
      1 ≤ r.val := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
        (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
        (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
        (r : Std.I64)
        (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r)
        (hfinal : prefixSum nums (nums.val.length - 1) = 0), 1 ≤ r.val) := by
    sorry

  /-- Let m be the list of length len(nums) with m[i] = -nums[i] for every i with 0 <= i < len(nums). Whenever return_to_boundary_count nums returns r and return_to_boundary_count m returns r_m, we have r = r_m.
    Preconditions: 1 <= len(nums) <= 100; for every i with 0 <= i < len(nums), nums[i] != 0 and -10 <= nums[i] <= 10. -/
  theorem spec_10 (nums : Slice Std.I64)
      (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
      (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
      (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
      (m : Slice Std.I64)
      (hlen_m : m.val.length = nums.val.length)
      (hneg : ∀ i, i < nums.val.length → elem m i = - (elem nums i))
      (r rm : Std.I64)
      (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r)
      (hres_m : Aegis.ReturnToBoundaryCount.return_to_boundary_count m = ok rm) :
      r.val = rm.val := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
        (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
        (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
        (m : Slice Std.I64)
        (hlen_m : m.val.length = nums.val.length)
        (hneg : ∀ i, i < nums.val.length → elem m i = - (elem nums i))
        (r rm : Std.I64)
        (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r)
        (hres_m : Aegis.ReturnToBoundaryCount.return_to_boundary_count m = ok rm), r.val = rm.val) := by
    sorry

  /-- Whenever the function returns a result r, r >= 1.
    Preconditions: 1 <= len(nums) <= 100; for every i with 0 <= i < len(nums), nums[i] != 0 and -10 <= nums[i] <= 10; len(nums) >= 2; nums[0] + nums[1] = 0. -/
  theorem spec_11 (nums : Slice Std.I64)
      (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
      (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
      (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
      (hlen : 2 ≤ nums.val.length)
      (hpair : elem nums 0 + elem nums 1 = 0)
      (r : Std.I64)
      (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r) :
      1 ≤ r.val := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen_lower : 1 ≤ nums.val.length) (hlen_upper : nums.val.length ≤ 100)
        (hnonzero : ∀ i, i < nums.val.length → elem nums i ≠ 0)
        (hrange : ∀ i, i < nums.val.length → -10 ≤ elem nums i ∧ elem nums i ≤ 10)
        (hlen : 2 ≤ nums.val.length)
        (hpair : elem nums 0 + elem nums 1 = 0)
        (r : Std.I64)
        (hres : Aegis.ReturnToBoundaryCount.return_to_boundary_count nums = ok r), 1 ≤ r.val) := by
    sorry

  end AegisSpec.ReturnToBoundaryCount
