import Aegis.OrArray.Code.Funs

/-
Proof of `spec_2` (bitwise-or-of-adjacent-elements).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.OrArray.or_array`

LeetCode problem `bitwise-or-of-adjacent-elements`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.OrArray

namespace AegisSpec.OrArray

/-- The underlying push operation on a `Vec` succeeds and grows the length by one,
provided the new length stays below the 32-bit and address-size limits. -/
theorem push_len (v : alloc.vec.Vec Std.I64) (x : Std.I64)
    (h32 : v.val.length + 1 ≤ U32.max) (hsize : v.val.length + 1 ≤ Usize.max) :
    ∃ w : alloc.vec.Vec Std.I64, w.val.length = v.val.length + 1 ∧ v.push x = ok w := by
  unfold alloc.vec.Vec.push
  simp only
  rw [dite_eq_left]
  have hlen : (v.val.concat x).length ≤ Usize.max := by
    rw [List.concat_eq_append, List.length_append]; exact hsize
  refine ⟨alloc.vec.Vec.from (v.val.concat x) hlen, ?_, rfl⟩
  · rw [alloc.vec.Vec.from_val, List.concat_eq_append, List.length_append]
    rfl
  · show (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true
    rw [Bool.or_eq_true]
    exact Or.inl (decide_eq_true h32)

theorem index_usize_ok (nums : Slice Std.I64) (i : Std.Usize)
    (hi : i.val < nums.val.length) :
    ∃ a, Slice.index_usize nums i = ok a := by
  unfold Slice.index_usize
  have : nums[i]? = some (nums[i]) := List.getElem?_eq_getElem hi
  rw [this]
  exact ⟨_, rfl⟩

/-- The `cont` branch of the loop body: when `i+1 < n`, the body produces a
`cont` record with the pushed value and the incremented index. -/
theorem body_cont (nums : Slice Std.I64) (n : Std.Usize)
    (out : alloc.vec.Vec Std.I64) (i : Std.Usize)
    (hi : i.val + 1 < n.val) (hlen : n.val = nums.val.length) (hn : n.val ≤ 100)
    (hbound : out.val.length + 1 ≤ U32.max) (hbound2 : out.val.length + 1 ≤ Usize.max) :
    ∃ (out1 : alloc.vec.Vec Std.I64) (i1 : Std.Usize),
      out1.val.length = out.val.length + 1 ∧ i1.val = i.val + 1 ∧
      or_array_loop.body nums n out i = ok (ControlFlow.cont (out1, i1)) := by
  have hbit : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
    have h8 : 8 ≤ Std.UScalarTy.Usize.numBits := System.Platform.eight_le_numBits
    calc i.val + 1 < n.val := hi
      _ ≤ 100 := hn
      _ < 2^8 := by norm_num
      _ ≤ 2 ^ Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h8
  have hadd : (i + 1#usize : Aeneas.Std.Result Std.Usize)
      = ok (⟨i.val + 1, hbit⟩ : Std.Usize) := by
    show Std.UScalar.add i (1#usize) = _
    unfold Std.UScalar.add
    unfold Std.UScalar.tryMk
    unfold Std.UScalar.tryMkOpt
    simp only [Std.UScalar.check_bounds, Result.ofOption]
    rw [dif_pos]
    · congr 1
    · have : ((1#usize : Std.Usize)).val = 1 := rfl
      rw [this, decide_eq_true_eq]; exact hbit
  have hcond : (⟨i.val + 1, hbit⟩ : Std.Usize) < n := by
    show i.val + 1 < n.val; exact hi
  unfold or_array_loop.body
  rw [hadd]
  simp only [bind_ok]
  rw [if_pos hcond]
  obtain ⟨a2, ha2⟩ := index_usize_ok nums i (by omega)
  obtain ⟨a3, ha3⟩ := index_usize_ok nums (⟨i.val + 1, hbit⟩ : Std.Usize)
    (by show i.val + 1 < nums.val.length; omega)
  rw [ha2, bind_ok, ha3, bind_ok]
  obtain ⟨w, hw_len, hw_push⟩ := push_len out (a2 ||| a3) hbound hbound2
  refine ⟨w, ⟨i.val + 1, hbit⟩, hw_len, rfl, ?_⟩
  have hlift : (lift (a2 ||| a3) : Aeneas.Std.Result Std.I64) = ok (a2 ||| a3) := rfl
  rw [hlift, bind_ok, hw_push, bind_ok]

/-- The `done` branch of the loop body: when `i+1 ≥ n`, the body produces a
`done` record with the current output. -/
theorem body_done (nums : Slice Std.I64) (n : Std.Usize)
    (out : alloc.vec.Vec Std.I64) (i : Std.Usize)
    (hi : ¬ (i.val + 1 < n.val)) (hib : i.val + 1 ≤ 100) :
    or_array_loop.body nums n out i = ok (ControlFlow.done out) := by
  have hbit : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
    have h8 : 8 ≤ Std.UScalarTy.Usize.numBits := System.Platform.eight_le_numBits
    calc i.val + 1 ≤ 100 := hib
      _ < 2^8 := by norm_num
      _ ≤ 2 ^ Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h8
  have hadd : (i + 1#usize : Aeneas.Std.Result Std.Usize)
      = ok (⟨i.val + 1, hbit⟩ : Std.Usize) := by
    show Std.UScalar.add i (1#usize) = _
    unfold Std.UScalar.add
    unfold Std.UScalar.tryMk
    unfold Std.UScalar.tryMkOpt
    simp only [Std.UScalar.check_bounds, Result.ofOption]
    rw [dif_pos]
    · congr 1
    · have : ((1#usize : Std.Usize)).val = 1 := rfl
      rw [this, decide_eq_true_eq]; exact hbit
  unfold or_array_loop.body
  rw [hadd]
  simp only [bind_ok]
  rw [if_neg]
  show ¬ (⟨i.val + 1, hbit⟩ : Std.Usize) < n
  show ¬ (i.val + 1 < n.val)
  exact hi

theorem U32_max_ge : (100 : Nat) ≤ U32.max := by
  have hb : Aeneas.Std.U32.numBits = 32 := by norm_num [Aeneas.Std.U32.numBits]
  norm_num [Aeneas.Std.U32.max, hb]

theorem Usize_max_ge : (100 : Nat) ≤ Usize.max := by
  have hb : Aeneas.Std.Usize.numBits = System.Platform.numBits := by
    simp only [Aeneas.Std.Usize.numBits]; rfl
  have h8 : 8 ≤ System.Platform.numBits := System.Platform.eight_le_numBits
  have hb8 : 8 ≤ Aeneas.Std.Usize.numBits := by rw [hb]; exact h8
  have hpow : 2^8 ≤ 2 ^ Aeneas.Std.Usize.numBits :=
    Nat.pow_le_pow_right (by norm_num) hb8
  norm_num [Aeneas.Std.Usize.max]
  omega

/-- Length invariant for `or_array_loop`: starting from `out` at index `i`, the loop
produces a result whose length is `out.length + (n - 1 - i)` (truncated subtraction). -/
theorem or_array_loop_length (nums : Slice Std.I64) (n : Std.Usize) (hn : n.val ≤ 100)
    (hnlen : n.val = nums.val.length) :
    ∀ (m : Nat) (out : alloc.vec.Vec Std.I64) (i : Std.Usize),
      i.val < n.val → out.val.length = i.val → n.val - 1 - i.val ≤ m →
      ∀ (r : alloc.vec.Vec Std.I64), or_array_loop nums n out i = ok r →
        r.val.length = out.val.length + (n.val - 1 - i.val) := by
  intro m
  induction m with
  | zero =>
    intro out i hin hout hm r hok
    have hdone : ¬ (i.val + 1 < n.val) := by omega
    have hib : i.val + 1 ≤ 100 := by omega
    have hb := body_done nums n out i hdone hib
    unfold or_array_loop at hok
    rw [Aeneas.Std.loop.eq_def] at hok
    simp only [hb, bind_ok] at hok
    have hout : out = r := by simpa using hok
    subst hout
    omega
  | succ m ih =>
    intro out i hin hout hm r hok
    by_cases hcond : i.val + 1 < n.val
    · have hbound : out.val.length + 1 ≤ U32.max := by
        have := U32_max_ge; rw [hout]; omega
      have hbound2 : out.val.length + 1 ≤ Usize.max := by
        have := Usize_max_ge; rw [hout]; omega
      obtain ⟨out1, i1, hlen1, hi1, hbody⟩ :=
        body_cont nums n out i hcond hnlen hn hbound hbound2
      have hi1lt : i1.val < n.val := by omega
      have hi1len : out1.val.length = i1.val := by omega
      have hrec := ih out1 i1 hi1lt hi1len (by omega) r ?_
      · rw [hrec, hlen1]
        omega
      · unfold or_array_loop at hok ⊢
        rw [Aeneas.Std.loop.eq_def] at hok
        simp only [hbody, bind_ok] at hok
        simpa using hok
    · have hib : i.val + 1 ≤ 100 := by omega
      have hb := body_done nums n out i (by omega) hib
      unfold or_array_loop at hok
      rw [Aeneas.Std.loop.eq_def] at hok
      simp only [hb, bind_ok] at hok
      have hout_eq : out = r := by simpa using hok
      subst hout_eq
      have : n.val - 1 - i.val = 0 := by omega
      rw [this, Nat.add_zero]

/-- The function returns a result r and len(r) = len(nums) - 1; moreover, for every i with 0 <= i < len(nums) - 1, r[i] = nums[i] | nums[i+1], where | is bitwise OR on 64-bit integers.
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_1 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∃ (r : alloc.vec.Vec I64) (_hok : or_array nums = ok r)
      (hlen : r.val.length = nums.val.length - 1),
      ∀ (i : Nat) (hi : i < nums.val.length - 1),
        (r.val[i]).val = (nums.val[i] ||| nums.val[i + 1]).val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∃ (r : alloc.vec.Vec I64) (_hok : or_array nums = ok r)
      (hlen : r.val.length = nums.val.length - 1),
      ∀ (i : Nat) (hi : i < nums.val.length - 1),
        (r.val[i]).val = (nums.val[i] ||| nums.val[i + 1]).val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, len(r) = len(nums) - 1.
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_2 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      r.val.length = nums.val.length - 1 := by
  intro r hok
  set n : Std.Usize := Slice.len nums with hn_def
  have hnlen : n.val = nums.val.length := rfl
  have hn100 : n.val ≤ 100 := by rw [hnlen]; exact hmax
  have hloop : or_array_loop nums n (alloc.vec.Vec.new Std.I64) 0#usize = ok r := by
    have hcond : ¬ (n < 2#usize) := by
      show ¬ (n.val < (2#usize).val)
      have h2 : (2#usize : Std.Usize).val = 2 := rfl
      rw [h2, hnlen]; omega
    have : or_array nums = or_array_loop nums n (alloc.vec.Vec.new Std.I64) 0#usize := by
      unfold or_array
      rw [if_neg hcond]
    rw [← this]; exact hok
  have hresult := or_array_loop_length nums n hn100 hnlen
    (nums.val.length) (alloc.vec.Vec.new Std.I64) 0#usize
    (by have h0 : (0#usize : Std.Usize).val = 0 := rfl
        show (0#usize : Std.Usize).val < n.val
        rw [h0, hnlen]; omega)
    (rfl)
    (by show n.val - 1 - (0#usize).val ≤ nums.val.length; rw [hnlen]; omega)
    r hloop
  show r.val.length = nums.val.length - 1
  rw [hresult]
  simp [hnlen]

theorem spec_2_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      r.val.length = nums.val.length - 1) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, 0 <= r[i] <= 127.
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_3 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        0 ≤ (r.val[i]).val ∧ (r.val[i]).val ≤ 127 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        0 ≤ (r.val[i]).val ∧ (r.val[i]).val ≤ 127) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, r[i] >= nums[i] and r[i] >= nums[i+1].
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_4 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val ≤ (r.val[i]).val ∧ (nums.val[i + 1]).val ≤ (r.val[i]).val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val ≤ (r.val[i]).val ∧ (nums.val[i + 1]).val ≤ (r.val[i]).val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, r[i] <= nums[i] + nums[i+1].
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_5 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (r.val[i]).val ≤ (nums.val[i]).val + (nums.val[i + 1]).val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (r.val[i]).val ≤ (nums.val[i]).val + (nums.val[i + 1]).val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, if nums[i] = 0 then r[i] = nums[i+1].
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_6 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val = 0 → (r.val[i]).val = (nums.val[i + 1]).val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val = 0 → (r.val[i]).val = (nums.val[i + 1]).val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, if nums[i+1] = 0 then r[i] = nums[i].
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_7 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i + 1]).val = 0 → (r.val[i]).val = (nums.val[i]).val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i + 1]).val = 0 → (r.val[i]).val = (nums.val[i]).val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, if nums[i] = nums[i+1] then r[i] = nums[i].
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_8 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val = (nums.val[i + 1]).val →
          (r.val[i]).val = (nums.val[i]).val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val = (nums.val[i + 1]).val →
          (r.val[i]).val = (nums.val[i]).val) := by
  sorry

/-- Let n = len(a) = len(b), and let i be any index with 0 <= i < n - 1. If a[i] = b[i] and a[i+1] = b[i+1], then whenever or_array(a) returns r_a and or_array(b) returns r_b, r_a[i] = r_b[i].
  Preconditions: For two slices a and b, both satisfy 2 <= len(a) = len(b) <= 100, and every entry of a and every entry of b lies in [0, 100]. -/
theorem spec_9 (a b : Slice I64)
    (hmin : 2 ≤ a.val.length)
    (hlen : a.val.length = b.val.length)
    (hmax : a.val.length ≤ 100)
    (hrange_a : ∀ (i : Nat) (hi : i < a.val.length),
      0 ≤ (a.val[i]).val ∧ (a.val[i]).val ≤ 100)
    (hrange_b : ∀ (i : Nat) (hi : i < b.val.length),
      0 ≤ (b.val[i]).val ∧ (b.val[i]).val ≤ 100) :
    ∀ (i : Nat) (hi : i < a.val.length - 1),
      (a.val[i]).val = (b.val[i]).val →
      (a.val[i + 1]).val = (b.val[i + 1]).val →
      ∀ (ra rb : alloc.vec.Vec I64),
        or_array a = ok ra → or_array b = ok rb →
        (_hlen_a : ra.val.length = a.val.length - 1) →
        (_hlen_b : rb.val.length = b.val.length - 1) →
        (ra.val[i]).val = (rb.val[i]).val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (a b : Slice I64)
    (hmin : 2 ≤ a.val.length)
    (hlen : a.val.length = b.val.length)
    (hmax : a.val.length ≤ 100)
    (hrange_a : ∀ (i : Nat) (hi : i < a.val.length),
      0 ≤ (a.val[i]).val ∧ (a.val[i]).val ≤ 100)
    (hrange_b : ∀ (i : Nat) (hi : i < b.val.length),
      0 ≤ (b.val[i]).val ∧ (b.val[i]).val ≤ 100), ∀ (i : Nat) (hi : i < a.val.length - 1),
      (a.val[i]).val = (b.val[i]).val →
      (a.val[i + 1]).val = (b.val[i + 1]).val →
      ∀ (ra rb : alloc.vec.Vec I64),
        or_array a = ok ra → or_array b = ok rb →
        (_hlen_a : ra.val.length = a.val.length - 1) →
        (_hlen_b : rb.val.length = b.val.length - 1) →
        (ra.val[i]).val = (rb.val[i]).val) := by
  sorry

/-- The function returns a result r (it does not fail) for every slice nums satisfying the precondition.
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_10 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∃ r : alloc.vec.Vec I64, or_array nums = ok r := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∃ r : alloc.vec.Vec I64, or_array nums = ok r) := by
  sorry

end AegisSpec.OrArray
