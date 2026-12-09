import Aegis.BuildArray.Code.Funs

/-
Proof of `spec_4` (build-array-from-permutation).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BuildArray.BuildArrayMem

namespace Aegis.BuildArray

open Aeneas Aeneas.Std Result ControlFlow Error

/-- When `index_usize nums idx` succeeds with value `v`, then `idx` is within bounds
and `v` is the element of `nums` at that index. -/
theorem index_usize_ok (nums : Slice I64) (idx : Usize) (v : I64)
    (h : Slice.index_usize nums idx = ok v) :
    ∃ j : Nat, j < nums.val.length ∧ v = nums.val[j]! := by
  unfold Slice.index_usize at h
  match hopt : nums[idx]? with
  | none => rw [hopt] at h; exact absurd h (by simp)
  | some x =>
    rw [hopt] at h
    simp only [Result.ok.injEq] at h
    have hopt' : nums.val[(idx:Nat)]? = some x := hopt
    rw [List.getElem?_eq_some_iff] at hopt'
    obtain ⟨hlt, hval⟩ := hopt'
    refine ⟨(idx:Nat), hlt, ?_⟩
    rw [← h, ← hval]
    exact List.Inhabited_getElem_eq_getElem! _ _ hlt

/-- A `Usize` addition in the Result monad either succeeds with the sum or fails
on overflow. -/
theorem usize_add_cases (a b : Usize) :
    (∃ c : UScalar UScalarTy.Usize, (a + b) = ok c) ∨
      ((a + b) = fail integerOverflow) := by
  show (∃ c, UScalar.add a b = ok c) ∨ (UScalar.add a b = fail integerOverflow)
  unfold UScalar.add UScalar.tryMk
  simp only [Aeneas.Std.Result.ofOption]
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

/-- A `Vec.push` in the Result monad either succeeds with the extended vector or
fails on exceeding the maximum size. -/
theorem vec_push_cases {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (x : α) :
    (∃ w, v.push x = ok w) ∨ (v.push x = fail maximumSizeExceeded) := by
  unfold alloc.vec.Vec.push
  simp only
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

/-- If `i + 1` succeeds in the Result monad with value `i3`, then `i3.val = i.val + 1`. -/
theorem usize_add_one_val (i : Usize) (i3 : UScalar UScalarTy.Usize)
    (h : i + 1#usize = ok i3) : i3.val = i.val + 1 := by
  have h2 : UScalar.add i (1#usize) = ok i3 := h
  unfold UScalar.add UScalar.tryMk at h2
  simp only [Aeneas.Std.Result.ofOption] at h2
  unfold UScalar.tryMkOpt at h2
  by_cases hb : UScalar.check_bounds UScalarTy.Usize (↑i + ↑1#usize) = true
  · rw [dif_pos hb] at h2
    simp only [Result.ok.injEq] at h2
    subst h2
    unfold UScalar.ofNatCore UScalar.val
    norm_num
  · rw [dif_neg hb] at h2
    exact absurd h2 (by simp)

theorem fromList_toList (l : List I64) :
    (Data.ListN.ListN.fromList l).toList = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show (Data.ListN.ListN.cons a (Data.ListN.ListN.fromList t)).toList = a :: t
    rw [show (Data.ListN.ListN.cons a (Data.ListN.ListN.fromList t)).toList
          = a :: (Data.ListN.ListN.fromList t).toList from rfl, ih]

theorem vec_push_mem (v : alloc.vec.Vec I64) (x : I64) (w : alloc.vec.Vec I64)
    (hpush : v.push x = ok w) (y : I64) (hy : y ∈ w.val) :
    y ∈ (↑v : List I64) ∨ y = x := by
  unfold alloc.vec.Vec.push at hpush
  simp only at hpush
  by_cases hc : (decide (((↑v : alloc.vec.Vec I64).length + 1 ≤ U32.max)) ||
      decide (((↑v : alloc.vec.Vec I64).length + 1 ≤ Usize.max))) = true
  · rw [dif_pos hc] at hpush
    simp only [Result.ok.injEq] at hpush
    rw [← hpush] at hy
    have key : ∀ h : ((↑v : List I64).concat x).length ≤ Usize.max,
        (alloc.vec.Vec.from ((↑v : List I64).concat x) h).val = ((↑v : List I64) ++ [x]) := by
      intro h
      show (Data.ListN.ListN.fromList ((↑v : List I64).concat x)).toList = _
      rw [fromList_toList, List.concat_eq_append]
    rw [key] at hy
    rcases List.mem_append.mp hy with h | h
    · exact Or.inl h
    · simp only [List.mem_singleton] at h
      exact Or.inr h
  · rw [dif_neg hc] at hpush
    exact absurd hpush (by simp)

/-- One loop reduction step relates the two successive loop configurations. -/
theorem loop_step_defeq (nums : Slice I64) (n : Usize) (ans1 : alloc.vec.Vec I64)
    (i3 : Usize) (r : alloc.vec.Vec I64)
    (h : (ok (cont ((ans1, i3) : (alloc.vec.Vec I64) × Usize)) >>=
            (fun r => match r with
              | cont x => loop (fun p => build_array_loop.body nums n p.1 p.2) x
              | done x => ok x)) = ok r) :
    build_array_loop nums n ans1 i3 = ok r := by
  simp only [bind_tc_ok] at h
  exact h

/-- Membership characterization of the loop: every element of the result `r` either
is a value pushed from `nums` (at an in-bounds index) or already belongs to the
initial accumulator `ans`. -/
theorem build_array_loop_mem (nums : Slice I64) (n : Usize) :
    ∀ (k : Nat) (ans : alloc.vec.Vec I64) (i : Usize),
      i.val ≤ n.val → n.val - i.val = k →
      ∀ r : alloc.vec.Vec I64,
        build_array_loop nums n ans i = ok r →
          ∀ x : I64, x ∈ r.val →
            (∃ j : Nat, j < nums.val.length ∧ x = nums.val[j]!) ∨ x ∈ ans.val := by
  intro k
  induction k with
  | zero =>
    intro ans i hi hk r hr x hx
    -- i = n, so the loop body returns done ans, hence r = ans
    have hin : i = n := by
      have : i.val = n.val := by omega
      exact UScalar.val_eq_imp_iff.mpr this
    subst hin
    -- body at i = n with ¬ (i < i) gives done ans, hence r = ans
    have hr' : build_array_loop nums i ans i = ok ans := by
      unfold build_array_loop build_array_loop.body
      rw [loop.eq_1]
      simp only [lt_irrefl, ite_false, bind_ok]
    rw [hr'] at hr
    have : r = ans := by
      have := hr
      simp only [Result.ok.injEq] at this
      exact this.symm
    subst this
    right
    exact hx
  | succ k ih =>
    intro ans i hi hk r hr x hx
    -- i < n since difference positive
    have hlt : i < n := by
      have : i.val < n.val := by omega
      exact (Bvify.Usize.lt_bv i n).mpr this
    -- reduce the body: since i < n, the do-block runs
    have hbody : build_array_loop.body nums n ans i =
        (nums.index_usize i) >>= fun i1 =>
          (lift (IScalar.hcast UScalarTy.Usize i1)) >>= fun idx =>
            (nums.index_usize idx) >>= fun i2 =>
              (ans.push i2) >>= fun ans1 =>
                (i + 1#usize) >>= fun i3 => ok (cont (ans1, i3)) := by
      unfold build_array_loop.body
      simp only [hlt, ite_true]
      rfl
    -- full one-step unfolding of the loop
    rw [show build_array_loop nums n ans i =
          loop (fun p => build_array_loop.body nums n p.1 p.2) (ans, i) from rfl,
        loop.eq_1, hbody] at hr
    -- hr : index_usize i >>= H = ok r  (H = G >>= match_fn)
    -- case on the first fetch `nums[i]?`
    rcases ho1 : nums[i]? with _ | i1
    · -- nums[i]? = none ⇒ index_usize i = fail ⇒ whole thing fails
      have hz : nums.index_usize i = fail arrayOutOfBounds := by
        unfold Slice.index_usize; rw [ho1]
      rw [hz] at hr
      simp only [bind_tc_fail] at hr
      exact absurd hr (by simp)
    · -- nums[i]? = some i1 ⇒ index_usize i = ok i1
      have hz : nums.index_usize i = ok i1 := by
        unfold Slice.index_usize; rw [ho1]
      rw [hz] at hr
      simp only [bind_tc_ok] at hr
      -- hr : (cast i1 >>= fun idx => ...) >>= match_fn = ok r
      -- lift always succeeds with the cast value
      set c := IScalar.hcast UScalarTy.Usize i1 with hc
      have hcast : (lift c) = ok c := rfl
      rw [hcast] at hr
      simp only [bind_tc_ok] at hr
      -- hr : index_usize c >>= (fun i2 => ...) >>= match_fn = ok r
      rcases ho2 : nums[c]? with _ | i2
      · -- nums[c]? = none ⇒ index_usize c = fail ⇒ whole thing fails
        have hz : nums.index_usize c = fail arrayOutOfBounds := by
          unfold Slice.index_usize; rw [ho2]
        rw [hz] at hr
        simp only [bind_tc_fail] at hr
        exact absurd hr (by simp)
      · -- nums[c]? = some i2 ⇒ index_usize c = ok i2
        have hz : nums.index_usize c = ok i2 := by
          unfold Slice.index_usize; rw [ho2]
        rw [hz] at hr
        simp only [bind_tc_ok] at hr
        -- hr : push i2 >>= ... >>= match_fn = ok r
        -- push either succeeds or fails on size
        rcases vec_push_cases ans i2 with ⟨ans1, hpush⟩ | hpush
        · -- push succeeded
          rw [hpush] at hr
          simp only [bind_tc_ok] at hr
          -- now (i+1) >>= match_fn = ok r
          rcases usize_add_cases i (1#usize) with ⟨i3, hstep⟩ | hstep
          · rw [hstep] at hr
            simp only [bind_tc_ok] at hr
            have hr' : build_array_loop nums n ans1 i3 = ok r := by
              simp only [bind_ok] at hr
              exact hr
            -- apply IH
            have hval3 : i3.val = i.val + 1 := usize_add_one_val i i3 hstep
            have hi1 : i3.val ≤ n.val := by omega
            have hk1 : n.val - i3.val = k := by omega
            have hmem := ih ans1 i3 hi1 hk1 r hr' x hx
            rcases hmem with ⟨j, hj, hxeq⟩ | hxin
            · exact Or.inl ⟨j, hj, hxeq⟩
            · -- x ∈ ans1.val; either in ans or = i2
              rcases vec_push_mem ans i2 ans1 hpush x hxin with hxin | hxeq
              · exact Or.inr hxin
              · -- x = i2 = nums.val[c]!, in bounds via index_usize_ok
                left
                have hidx := index_usize_ok nums c i2 hz
                obtain ⟨j, hj, hval⟩ := hidx
                exact ⟨j, hj, by rw [hxeq, hval]⟩
          · -- i + 1 failed on overflow ⇒ whole thing fails
            simp only [hstep, bind_tc_fail] at hr
            exact absurd hr (by simp)
        · -- push failed ⇒ whole thing fails
          rw [hpush] at hr
          simp only [bind_tc_fail] at hr
          exact absurd hr (by simp)

end Aegis.BuildArray

end -- Aegis.BuildArray.BuildArrayMem

/-!
# Specifications of `Aegis.BuildArray.build_array`

LeetCode problem `build-array-from-permutation`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.BuildArray

  def countOcc (l : List I64) (v : Int) : Nat :=
    l.countP (fun x => decide (x.val = v))

  /-- The function returns a result r, len(r) = len(nums), and for every i with 0 <= i < len(nums), r[i] = nums[nums[i]].
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_1 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∃ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r ∧
        r.val.length = nums.val.length ∧
        ∀ i : Nat, i < nums.val.length →
          (r.val[i]!).val = (nums.val[(nums.val[i]!).val.toNat]!).val := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∃ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r ∧
          r.val.length = nums.val.length ∧
          ∀ i : Nat, i < nums.val.length →
            (r.val[i]!).val = (nums.val[(nums.val[i]!).val.toNat]!).val) := by
    sorry

  /-- The function returns a result r (it does not fail, panic, return an error, or leave the result undefined) for every input satisfying the preconditions.
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_2 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∃ r : alloc.vec.Vec I64, Aegis.BuildArray.build_array nums = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∃ r : alloc.vec.Vec I64, Aegis.BuildArray.build_array nums = ok r) := by
    sorry

  /-- Whenever the function returns a result r, len(r) = len(nums).
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_3 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r → r.val.length = nums.val.length := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r → r.val.length = nums.val.length) := by
    sorry

  /-- Whenever the function returns a result r, for every i with 0 <= i < len(r), 0 <= r[i] < len(nums).
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_4 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r →
          ∀ i : Nat, i < r.val.length →
            0 ≤ (r.val[i]!).val ∧ (r.val[i]!).val < (nums.val.length : Int) := by
    intro r hr i hi
    -- unfold the initial call to the loop
    have hloop : Aegis.BuildArray.build_array_loop nums (Slice.len nums)
        (alloc.vec.Vec.new I64) (0#usize) = ok r := hr
    -- every element of `r` comes from `nums` (the initial accumulator is empty)
    have hmem := Aegis.BuildArray.build_array_loop_mem nums (Slice.len nums)
      (Slice.len nums).val (alloc.vec.Vec.new I64) (0#usize) (by simp) (by simp) r hloop
      (r.val[i]!) (by rw [getElem!_pos]; exact List.getElem_mem hi)
    rcases hmem with ⟨j, hj, hxeq⟩ | hxin
    · -- x = nums.val[j]!, in bounds by hypothesis
      rw [hxeq]
      exact hnums_bounds j hj
    · -- x ∈ (new).val, impossible: the accumulator is empty
      exact absurd hxin (by simp)

  theorem spec_4_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r →
            ∀ i : Nat, i < r.val.length →
              0 ≤ (r.val[i]!).val ∧ (r.val[i]!).val < (nums.val.length : Int)) := by
    sorry

  /-- Whenever the function returns a result r, for every i and j with 0 <= i < j < len(r), r[i] != r[j].
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_5 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r →
          ∀ i j : Nat, i < r.val.length → j < r.val.length → i < j →
            (r.val[i]!).val ≠ (r.val[j]!).val := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r →
            ∀ i j : Nat, i < r.val.length → j < r.val.length → i < j →
              (r.val[i]!).val ≠ (r.val[j]!).val) := by
    sorry

  /-- Whenever the function returns a result r, for every integer v with 0 <= v < len(nums), there exists an index i with 0 <= i < len(r) such that r[i] = v.
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_6 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r →
          ∀ v : Int, 0 ≤ v → v < (nums.val.length : Int) →
            ∃ i : Nat, i < r.val.length ∧ (r.val[i]!).val = v := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r →
            ∀ v : Int, 0 ≤ v → v < (nums.val.length : Int) →
              ∃ i : Nat, i < r.val.length ∧ (r.val[i]!).val = v) := by
    sorry

  /-- Whenever the function returns a result r, for every i with 0 <= i < len(nums), if nums[i] = i then r[i] = i.
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_7 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r →
          ∀ i : Nat, i < nums.val.length →
            (nums.val[i]!).val = (i : Int) → (r.val[i]!).val = (i : Int) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r →
            ∀ i : Nat, i < nums.val.length →
              (nums.val[i]!).val = (i : Int) → (r.val[i]!).val = (i : Int)) := by
    sorry

  /-- Whenever the function returns a result r, if for every i with 0 <= i < len(nums) we have nums[nums[i]] = i, then for every i with 0 <= i < len(nums), r[i] = i.
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_8 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r →
          (∀ i : Nat, i < nums.val.length →
            (nums.val[(nums.val[i]!).val.toNat]!).val = (i : Int)) →
            ∀ i : Nat, i < nums.val.length → (r.val[i]!).val = (i : Int) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r →
            (∀ i : Nat, i < nums.val.length →
              (nums.val[(nums.val[i]!).val.toNat]!).val = (i : Int)) →
              ∀ i : Nat, i < nums.val.length → (r.val[i]!).val = (i : Int)) := by
    sorry

  /-- Whenever the function returns a result r, for every integer v, the number of indices i with 0 <= i < len(r) and r[i] = v equals the number of indices i with 0 <= i < len(nums) and nums[i] = v.
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_9 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r →
          ∀ v : Int, countOcc r.val v = countOcc nums.val v := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r →
            ∀ v : Int, countOcc r.val v = countOcc nums.val v) := by
    sorry

  /-- Whenever the function returns a result r, for every i and j with 0 <= i < len(nums), 0 <= j < len(nums), if nums[i] = j and nums[j] = i, then r[i] = i and r[j] = j.
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_10 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r →
          ∀ i j : Nat, i < nums.val.length → j < nums.val.length →
            (nums.val[i]!).val = (j : Int) → (nums.val[j]!).val = (i : Int) →
              (r.val[i]!).val = (i : Int) ∧ (r.val[j]!).val = (j : Int) := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r →
            ∀ i j : Nat, i < nums.val.length → j < nums.val.length →
              (nums.val[i]!).val = (j : Int) → (nums.val[j]!).val = (i : Int) →
                (r.val[i]!).val = (i : Int) ∧ (r.val[j]!).val = (j : Int)) := by
    sorry

  end AegisSpec.BuildArray
