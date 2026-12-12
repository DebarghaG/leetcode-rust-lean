import Aegis.OrArray.Code.Funs

/-
Proof of `spec_10` (bitwise-or-of-adjacent-elements).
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

#print Aeneas.Std.bind

namespace AegisSpec.OrArray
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
  sorry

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

/-- The loop body for `or_array`, as a standalone function. -/
private def orBody (nums : Slice I64) :
    ((alloc.vec.Vec I64) × Usize) → Result (ControlFlow ((alloc.vec.Vec I64) × Usize) (alloc.vec.Vec I64)) :=
  fun x =>
    match x with
    | (out1, i1) => do
        let i1_1 ← i1 + 1#usize
        if i1_1 < nums.len then do
            let i2 ← nums.index_usize i1
            let i3 ← nums.index_usize i1_1
            let i4 ← lift (i2 ||| i3)
            let out1 ← out1.push i4
            ok (ControlFlow.cont (out1, i1_1))
          else ok (ControlFlow.done out1)

/-- On-bounds evaluation of `index_usize`. -/
private theorem index_usize_of_lt (nums : Slice I64) (j : Usize) (hj : j.val < nums.val.length) :
    nums.index_usize j = ok (nums.val[j]) := by
  have hg : (nums[j]? ) = some ((↑nums : List I64)[↑j]) := by
    show ((↑nums : List I64)[↑j]? ) = some ((↑nums : List I64)[↑j])
    exact (getElem?_eq_some_getElem_iff (c := (↑nums : List I64)) (i := (↑j : ℕ)) hj).mpr trivial
  unfold Aeneas.Std.Slice.index_usize
  rw [hg]

/-- On-bounds evaluation of `i1 + 1#usize`: if the sum does not overflow, it succeeds. -/
private theorem add_one_ok (i1 : Usize) (h : i1.val + 1 < 2 ^ System.Platform.numBits) :
    i1 + 1#usize = ok (Aeneas.Std.UScalar.ofNatCore (i1.val + 1) (by simpa using h)) := by
  show Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize (i1.val + (1#usize).val) = _
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize (i1.val + (1#usize).val)
      = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    have h1 : (1#usize).val = 1 := rfl
    rw [h1]
    simp only [decide_eq_true_eq]
    simpa using h
  rw [dif_pos hb]
  rfl

/-- The length of `Vec.from L h` is `L.length`. -/
private theorem vec_from_length {α : Type*} (L : List α) (h : L.length ≤ Aeneas.Std.Usize.max) :
    (alloc.vec.Vec.from L h).val.length = L.length := by
  simp only [alloc.vec.Vec.from_val]

/-- The push operation on a vector whose length is small enough succeeds, and the
    resulting vector has length one more. -/
private theorem push_succeeds {α : Type*} (v : alloc.vec.Vec α) (x : α)
    (h : (v.val.length + 1 : ℕ) ≤ Aeneas.Std.U32.max) :
    ∃ W : alloc.vec.Vec α, v.push x = ok W ∧ W.val.length = v.val.length + 1 := by
  unfold Aeneas.Std.alloc.vec.Vec.push
  have hb1 : decide ((v.val.length + 1 : ℕ) ≤ Aeneas.Std.U32.max) = true :=
    decide_eq_true_eq.mpr h
  have hA : (decide ((v.val.length + 1 : ℕ) ≤ Aeneas.Std.U32.max) ||
      decide ((v.val.length + 1 : ℕ) ≤ Aeneas.Std.Usize.max) : Bool) = true := by
    rw [hb1]; rfl
  rw [dif_pos hA]
  refine ⟨alloc.vec.Vec.from ((↑v : List α).concat x) _, rfl, ?_⟩
  rw [vec_from_length, List.length_concat]

/-- Binding `ok` on this monad reduces. -/
private theorem bind_ok_reduce {α β : Type*} (a : α) (f : α → Result β) :
    Aeneas.Std.bind (ok a) f = f a := Std.pure_bind a f

/-- `lift` of a plain value is `ok`. -/
private theorem lift_ok {α : Type*} (a : α) : lift a = ok a := by
  exact «match».isOk.mp rfl

/-- The loop body never errors and terminates: starting from the initial state
    `(new, 0)`, there is a result. -/
private theorem orBody_loop (nums : Slice I64) (hmax : nums.len.val ≤ 100)
    (h0 : (0#usize).val < nums.len.val) :
    ∃ r : alloc.vec.Vec I64,
      Aeneas.Std.loop (orBody nums) (alloc.vec.Vec.new I64, 0#usize) = ok r := by
  -- strong induction on the measure nums.val.length - i1.val, with invariant i1.val < nums.val.length
  -- and a length bound (↑out).length ≤ i1.val on the accumulated vector.
  have key : ∀ m : ℕ, ∀ (out : alloc.vec.Vec I64) (i1 : Usize),
      i1.val < nums.val.length → nums.val.length - i1.val ≤ m →
      out.val.length ≤ i1.val →
      ∃ r : alloc.vec.Vec I64,
        Aeneas.Std.loop (orBody nums) (out, i1) = ok r := by
    intro m
    induction m with
    | zero =>
      intro out i1 hi hs _
      -- measure 0 with i1 < len is impossible
      omega
    | succ k ih =>
      intro out i1 hi hs hlenout
      rw [Aeneas.Std.loop.eq_1]
      -- the addition i1 + 1 does not overflow since i1.val + 1 ≤ len.val ≤ 100 < 2^numBits
      have hlen : nums.val.length ≤ 100 := hmax
      have hnumbits : i1.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have hb : 8 ≤ UScalarTy.Usize.numBits := by
          show 8 ≤ System.Platform.numBits
          exact System.Platform.eight_le_numBits
        have h3 : (256 : ℕ) ≤ 2 ^ UScalarTy.Usize.numBits := by
          calc (256 : ℕ) = 2 ^ 8 := by norm_num
            _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hb
        have hi100 : i1.val + 1 ≤ 100 := by omega
        omega
      have hadd : i1 + 1#usize
          = ok (Aeneas.Std.UScalar.ofNatCore (i1.val + 1) hnumbits) := add_one_ok i1 hnumbits
      have hval : (Aeneas.Std.UScalar.ofNatCore (i1.val + 1) hnumbits : Usize).val = i1.val + 1 := rfl
      -- abbreviate the successor index value
      set v : Usize := Aeneas.Std.UScalar.ofNatCore (i1.val + 1) hnumbits with hv
      -- unfold body and rewrite the addition; reduce binds on `ok`
      simp only [orBody, hadd, bind_ok_reduce]
      have hvval : v.val = i1.val + 1 := hval
      have hlen_eq : nums.len.val = nums.val.length := rfl
      -- the measure decreases: nums.val.length - v.val ≤ k
      have hmeasure : nums.val.length - v.val ≤ k := by
        have hlt1 : i1.val < nums.val.length := hi
        have hs' : nums.val.length - i1.val ≤ k + 1 := hs
        omega
      -- the push of a new element succeeds since the vector is small enough
      by_cases hlt : v < nums.len
      · -- in-bounds: recurse with the IH
        have hvlt : v.val < nums.val.length := by
          have : v.val < nums.len.val := hlt
          omega
        have hpush : ∃ W : alloc.vec.Vec I64,
            (out.push (nums.val[i1] ||| nums.val[v])) = ok W ∧
              W.val.length = out.val.length + 1 := by
          apply push_succeeds
          have hbig : (101 : ℕ) ≤ Aeneas.Std.U32.max := by rw [Aeneas.Std.U32.max_eq]; norm_num
          omega
        obtain ⟨W, hW, hWlen⟩ := hpush
        obtain ⟨r, hr⟩ := ih W v hvlt hmeasure (by omega)
        refine ⟨r, ?_⟩
        rw [if_pos hlt]
        rw [index_usize_of_lt nums i1 hi, index_usize_of_lt nums v hvlt]
        simp only [bind_ok_reduce, lift_ok, hW]
        exact hr
      · -- out-of-bounds: terminate immediately
        refine ⟨out, ?_⟩
        rw [if_neg hlt]
        simp only [bind_ok_reduce]
  exact key (nums.val.length - (0#usize).val) (alloc.vec.Vec.new I64) 0#usize
    h0 le_rfl (by simp)

/-- The function returns a result r (it does not fail) for every slice nums satisfying the precondition.
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_10 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∃ r : alloc.vec.Vec I64, or_array nums = ok r := by
  unfold or_array or_array_loop or_array_loop.body
  have hn : ¬ (nums.len < 2#usize) := by
    rw [Slice.len, not_lt]
    refine USize.le_iff_toNat_le.mpr ?_
    show BitVec.toNat _ ≤ BitVec.toNat _
    simp only [BitVec.toNat]
    omega
  rw [if_neg hn]
  have hlen2 : 2 ≤ nums.len.val := hmin
  have h0 : (0#usize).val < nums.len.val := by
    have hz : (0#usize : Usize).val = 0 := rfl
    omega
  exact orBody_loop nums hmax h0

theorem spec_10_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∃ r : alloc.vec.Vec I64, or_array nums = ok r) := by
  sorry

end AegisSpec.OrArray
