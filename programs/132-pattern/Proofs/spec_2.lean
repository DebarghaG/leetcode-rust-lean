import Aegis.Find132pattern.Code.Funs

/-
Proof of `spec_2` (132-pattern).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.Find132patternTotal

open Aeneas Aeneas.Std Result ControlFlow Aegis.Find132pattern

namespace Aegis.Find132patternTotal

theorem usize_ext {a b : Std.Usize} (h : (a:Nat) = (b:Nat)) : a = b :=
  UScalar.val_eq_imp_iff.mpr h

/-- One unfolding step of the Aeneas `loop`. -/
theorem loop_eq {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      Aeneas.Std.bind (body x)
        (fun r => match r with
          | cont y => Aeneas.Std.loop body y
          | done v => ok v) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

theorem loop_step_cont {α β : Type} (body : α → Result (ControlFlow α β)) (x y : α)
    (h : body x = .ok (cont y)) :
    Aeneas.Std.loop body x = Aeneas.Std.loop body y := by
  rw [loop_eq, h]
  exact Std.pure_bind (α := ControlFlow α β) (cont y) (fun r => match r with
      | cont y' => Aeneas.Std.loop body y'
      | done v => ok v)

theorem loop_step_done {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (v : β)
    (h : body x = .ok (done v)) :
    Aeneas.Std.loop body x = ok v := by
  rw [loop_eq, h]
  exact Std.pure_bind (α := ControlFlow α β) (done v) (fun r => match r with
    | cont y => Aeneas.Std.loop body y
    | done w => ok w)

theorem loop_step_err {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (e : Error)
    (h : body x = Aeneas.Std.Result.fail e) :
    Aeneas.Std.loop body x = Aeneas.Std.Result.fail e := by
  rw [loop_eq, h]
  exact bind_fail e _

/-- In-bounds `Vec.index` returns the element. -/
theorem vec_index_ok {T : Type} [Inhabited T] (stack : alloc.vec.Vec T) (j : Usize)
    (hj : (j:Nat) < stack.val.length) :
    stack.index_usize j = ok (stack.val[(j:Nat)]) := by
  show stack.slice.index_usize j = _
  unfold Slice.index_usize
  have lhs : stack.slice[j]? = stack.slice[(j:Nat)]? := rfl
  have hq : stack.slice[(j:Nat)]? = some (stack.val[(j:Nat)]) :=
    List.getElem?_eq_getElem hj
  rw [lhs, hq]

/-- Subtracting one from a positive `Usize` succeeds in the Result monad. -/
theorem usize_sub_one_ok (n : Usize) (h : 0 < (n:Nat)) :
    ∃ m : Usize, (n - 1#usize : Result Usize) = ok m ∧ (m:Nat) = (n:Nat) - 1 ∧ m < n := by
  have key : (n - 1#usize : Result Usize) = n.sub (1#usize) := rfl
  rw [key]
  unfold UScalar.sub
  have hone : ((1#usize : Usize):Nat) = 1 := by decide
  have hlt : ¬ ((n:Nat) < ((1#usize : Usize):Nat)) := by omega
  rw [if_neg hlt]
  have hbound : (n:Nat) < 2^UScalarTy.Usize.numBits := UScalar.hmax n
  refine ⟨_, rfl, ?_, ?_⟩
  · show (BitVec.ofNat UScalarTy.Usize.numBits ((n:Nat) - ((1#usize:Usize):Nat))).toNat = (n:Nat) - 1
    rw [hone]
    exact (BitVec.nat_eq_toNat.mpr ⟨by omega, rfl⟩).symm
  · have hv : (((BitVec.ofNat UScalarTy.Usize.numBits ((n:Nat) - ((1#usize:Usize):Nat)) #uscalar) : Usize) : Nat) = (n:Nat) - 1 := by
      show (BitVec.ofNat UScalarTy.Usize.numBits ((n:Nat) - ((1#usize:Usize):Nat))).toNat = (n:Nat) - 1
      rw [hone]
      exact (BitVec.nat_eq_toNat.mpr ⟨by omega, rfl⟩).symm
    show ((BitVec.ofNat UScalarTy.Usize.numBits ((n:Nat) - ((1#usize:Usize):Nat)) #uscalar) : Nat)
        < (n:Nat)
    rw [hv]
    omega

/-- `Vec.pop` never fails: the dropped-tail length is always bounded. -/
theorem vec_pop_ok {T : Type} (A : Type) (v : alloc.vec.Vec T) :
    alloc.vec.Vec.pop A v =
      ok (v.val.getLast?, alloc.vec.Vec.from v.val.dropLast
        (by
          have h := alloc.vec.Vec.len_ineq v
          have hd : v.val.dropLast.length ≤ v.val.length := by
            simp [List.length_dropLast]
          omega)) := by
  unfold alloc.vec.Vec.pop
  have h := alloc.vec.Vec.len_ineq v
  have hd : v.val.dropLast.length ≤ v.val.length := by
    simp [List.length_dropLast]
  rw [dif_pos (by omega)]

/-- One step of the inner loop body on a nonempty stack, when the top element is smaller
    than `x`, yields `cont y` for some `y`, whose stack component has length one less. -/
theorem inner_step_cont (x : Std.I64) (stack : alloc.vec.Vec Std.I64) (third : Std.I64)
    (has_third : Bool) (hpos : 0#usize < stack.len) (m : Usize)
    (hm : (m:Nat) = (stack.len:Nat) - 1) (hmlt : (m:Nat) < stack.val.length)
    (hx : (stack.val[(m:Nat)] : Std.I64) < x) :
    ∃ y : (alloc.vec.Vec Std.I64) × Std.I64 × Bool,
      find132pattern_loop0_loop0.body x stack third has_third = ok (cont y) ∧
      (y.1).val.length = stack.val.length - 1 := by
  unfold find132pattern_loop0_loop0.body
  simp only [hpos, ite_true]
  obtain ⟨m', hm_eq, hm_val, hm_lt⟩ := usize_sub_one_ok stack.len (by
    show (0:Nat) < (stack.len : Nat)
    exact hpos)
  have hmm : m' = m := by
    have h1 : (m':Nat) = (stack.len:Nat) - 1 := hm_val
    have h2 : (m:Nat) = (stack.len:Nat) - 1 := hm
    have hn : (m' : Nat) = (m : Nat) := by omega
    exact usize_ext hn
  subst m'
  rw [show (alloc.vec.Vec.len stack : Usize) = stack.len from rfl, hm_eq]
  rw [Std.pure_bind]
  have hm_lt' : (m:Nat) < stack.val.length := hmlt
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) stack m
      = stack.index_usize m := rfl
  rw [hidx, vec_index_ok stack m hm_lt']
  rw [Std.pure_bind]
  simp only [hx, ite_true]
  rw [Std.pure_bind]
  have hidx2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) stack m
      = stack.index_usize m := rfl
  rw [hidx2, vec_index_ok stack m hm_lt']
  rw [Std.pure_bind]
  rw [vec_pop_ok alloc.alloc.Global stack]
  rw [Std.pure_bind]
  refine ⟨_, rfl, ?_⟩
  show (alloc.vec.Vec.from stack.val.dropLast _).val.length = stack.val.length - 1
  rw [alloc.vec.Vec.from_val, List.length_dropLast]

/-- Inner loop totality: for any stack, the inner loop terminates with a result.
    Proved by strong induction on `stack.val.length`. -/
theorem inner_total : ∀ (n : Nat) (x : Std.I64) (stack : alloc.vec.Vec Std.I64)
    (third : Std.I64) (has_third : Bool), stack.val.length = n →
    ∃ r : (alloc.vec.Vec Std.I64) × Std.I64 × Bool,
      find132pattern_loop0_loop0 stack third has_third x = ok r ∧
      (r.1).val.length ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x stack third has_third hlen
    -- unfold the loop
    have hloop : find132pattern_loop0_loop0 stack third has_third x =
        Aeneas.Std.loop
          (fun (s, t, h) => find132pattern_loop0_loop0.body x s t h)
          (stack, third, has_third) := rfl
    by_cases hpos : 0#usize < stack.len
    · -- length > 0 : body runs one step
      have hposn : (0:Nat) < (stack.len : Nat) := hpos
      obtain ⟨m, hm_eq, hm_val, hm_lt⟩ := usize_sub_one_ok stack.len (by
        show (0:Nat) < (stack.len : Nat)
        exact hpos)
      -- the element at index m
      have hm_lt' : (m:Nat) < stack.val.length := by
        show (m:Nat) < (stack.len : Nat); omega
      by_cases hx : (stack.val[(m:Nat)] : Std.I64) < x
      · -- cont case: recurse on the shorter stack
        have hx' : (stack.val[(m:Nat)] : Std.I64) < x := hx
        obtain ⟨y, hbody, hleny⟩ := inner_step_cont x stack third has_third hpos m hm_val hm_lt' hx'
        refine ?_
        rw [hloop, loop_step_cont _ _ _ hbody]
        have hshort : (y.1).val.length < n := by omega
        obtain ⟨r2, hr2, hlen2⟩ := ih (y.1).val.length hshort x y.1 y.2.1 y.2.2 rfl
        refine ⟨r2, hr2, ?_⟩
        omega
      · -- done case: body returns done
        have hbody : find132pattern_loop0_loop0.body x stack third has_third
            = ok (done (stack, third, has_third)) := by
          unfold find132pattern_loop0_loop0.body
          simp only [hpos, ite_true]
          obtain ⟨m', hm_eq', hm_val', hm_lt'⟩ := usize_sub_one_ok stack.len (by
            show (0:Nat) < (stack.len : Nat)
            exact hpos)
          have hmm : m' = m := by
            have h1 : (m':Nat) = (stack.len:Nat) - 1 := hm_val'
            have h2 : (m:Nat) = (stack.len:Nat) - 1 := hm_val
            have hn : (m' : Nat) = (m : Nat) := by omega
            exact usize_ext hn
          subst m'
          rw [show (alloc.vec.Vec.len stack : Usize) = stack.len from rfl, hm_eq']
          rw [Std.pure_bind]
          have hm_lt'' : (m:Nat) < stack.val.length := hm_lt'
          have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) stack m
              = stack.index_usize m := rfl
          rw [hidx, vec_index_ok stack m hm_lt'']
          rw [Std.pure_bind]
          simp only [hx, ite_false]
        refine ⟨(stack, third, has_third), ?_, ?_⟩
        · rw [hloop, loop_step_done _ _ _ hbody]
        · show (stack).val.length ≤ n; omega
    · -- length = 0 : else branch
      have hbody : find132pattern_loop0_loop0.body x stack third has_third
          = ok (done (stack, third, has_third)) := by
        unfold find132pattern_loop0_loop0.body
        simp only [hpos, ite_false]
      refine ⟨(stack, third, has_third), ?_, ?_⟩
      · rw [hloop, loop_step_done _ _ _ hbody]
      · show (stack).val.length ≤ n; omega

/-- Pushing succeeds when the resulting length is bounded by `Usize.max`. -/
theorem vec_push_ok {T : Type} (v : alloc.vec.Vec T) (x : T)
    (h : v.val.length + 1 ≤ Usize.max) :
    ∃ w : alloc.vec.Vec T, alloc.vec.Vec.push v x = ok w ∧ w.val.length = v.val.length + 1 := by
  unfold alloc.vec.Vec.push
  have hb : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true := by
    have : decide (v.val.length + 1 ≤ Usize.max) = true := by
      rw [decide_eq_true_iff]; exact h
    rw [this]; simp
  rw [dif_pos hb]
  refine ⟨_, rfl, ?_⟩
  show (alloc.vec.Vec.from (v.val.concat x) _).val.length = v.val.length + 1
  rw [alloc.vec.Vec.from_val, List.length_concat]

/-- In-bounds `Slice.index_usize` returns the element. -/
theorem slice_index_ok {T : Type} (v : Slice T) (j : Usize)
    (hj : (j:Nat) < v.val.length) :
    v.index_usize j = ok (v.val[(j:Nat)]) := by
  unfold Slice.index_usize
  have hq : v[j]? = some (v.val[(j:Nat)]) := by
    simp [List.getElem?_eq_getElem hj]
  rw [hq]

/-- Any natural number bounded by `200000` fits into `Usize.max`. -/
theorem usize_max_ge (n : Nat) (hn : n ≤ 200000) : n ≤ Aeneas.Std.Usize.max := by
  have hdef : Aeneas.Std.Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
    rw [Usize.max_def, Usize.numBits_def]
  have hbits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  have hlb : 32 ≤ System.Platform.numBits := System.Platform.le_numBits
  have hbig : 200000 < 2 ^ UScalarTy.Usize.numBits := by
    rw [hbits]
    calc (200000 : Nat) < 2 ^ 32 := by norm_num
      _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hlb
  have hmax := UScalar.hmax ((BitVec.ofNat UScalarTy.Usize.numBits 200000 : BitVec _) #uscalar : Std.Usize)
  have hval : (((BitVec.ofNat UScalarTy.Usize.numBits 200000 : BitVec _) #uscalar : Std.Usize) : Nat) = 200000 := by
    show (BitVec.ofNat UScalarTy.Usize.numBits 200000).toNat = 200000
    exact (BitVec.nat_eq_toNat.mpr ⟨hbig, rfl⟩).symm
  rw [hval] at hmax
  omega

/-- Reduction equation for the outer loop body on a positive index, stated with
    explicit values so that the match/let artifacts reduce cleanly. -/
theorem body_pos_step (nums : Slice Std.I64) (stack : alloc.vec.Vec Std.I64)
    (third : Std.I64) (has_third : Bool) (i : Std.Usize) (hpos : 0#usize < i)
    (i1 : Std.Usize) (hi1_eq : i - 1#usize = ok i1)
    (x : Std.I64) (hidx : Slice.index_usize nums i1 = ok x)
    (s : alloc.vec.Vec Std.I64) (t : Std.I64) (h : Bool)
    (hr_inner : find132pattern_loop0_loop0 stack third has_third x = ok (s, t, h))
    (w : alloc.vec.Vec Std.I64)
    (hw_eq : s.push x = ok w) :
    find132pattern_loop0.body nums stack third has_third i =
      (if h = true then
          if x < t then ok (done true)
          else ok (cont (w, t, h, i1))
        else ok (cont (w, t, h, i1))) := by
  unfold find132pattern_loop0.body
  simp only [hpos, ite_true]
  rw [hi1_eq, Std.pure_bind, hidx, Std.pure_bind, hr_inner, bind_ok]
  show (if h = true then
      if x < t then ok (done true)
      else (do let stack2 ← s.push x; ok (cont (stack2, t, h, i1)))
      else (do let stack2 ← s.push x; ok (cont (stack2, t, h, i1)))) = _
  rw [hw_eq, bind_ok]

/-- Outer loop totality: for any index `i` with `i ≤ nums.val.length` and any stack
    of length `≤ nums.val.length`, the outer loop terminates with a Boolean result.
    Proved by strong induction on `(i:Nat)`. -/
theorem outer_total (nums : Slice Std.I64) (h_len_le : nums.val.length ≤ 200000) :
    ∀ (i : Std.Usize) (stack : alloc.vec.Vec Std.I64) (third : Std.I64) (has_third : Bool),
      (i:Nat) ≤ nums.val.length → stack.val.length + (i:Nat) ≤ nums.val.length →
      ∃ r : Bool, find132pattern_loop0 nums stack third has_third i = ok r := by
  -- strong induction on the natural-number value of the index
  have key : ∀ m : Nat, ∀ (i : Std.Usize) (stack : alloc.vec.Vec Std.I64)
      (third : Std.I64) (has_third : Bool), (i:Nat) = m → (i:Nat) ≤ nums.val.length →
      stack.val.length + (i:Nat) ≤ nums.val.length →
      ∃ r : Bool, find132pattern_loop0 nums stack third has_third i = ok r := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i stack third has_third him hi hstack
      have hloop : find132pattern_loop0 nums stack third has_third i =
          Aeneas.Std.loop
            (fun (s, t, h, ii) => find132pattern_loop0.body nums s t h ii)
            (stack, third, has_third, i) := rfl
      by_cases hpos : 0#usize < i
      · -- i > 0 : run one outer step
        have hposn : (0:Nat) < (i:Nat) := hpos
        -- i1 = i - 1
        obtain ⟨i1, hi1_eq, hi1_val, hi1_lt⟩ := usize_sub_one_ok i (by exact hposn)
        -- i1 < nums.val.length since i ≤ nums.val.length and i ≥ 1
        have hi1_lt_nums : (i1:Nat) < nums.val.length := by omega
        have hi1_le_nums : (i1:Nat) ≤ nums.val.length := by omega
        have hi1_lt_i : (i1:Nat) < (i:Nat) := by omega
        -- valid index into nums at i1
        have hidx : Slice.index_usize nums i1 = ok (nums.val[(i1:Nat)]) :=
          slice_index_ok nums i1 hi1_lt_nums
        -- run the inner loop on the current stack
        obtain ⟨r_inner, hr_inner, hlen_inner⟩ :=
          inner_total stack.val.length (nums.val[(i1:Nat)]) stack third has_third rfl
        -- extract the inner result components
        obtain ⟨stack1, third1, has_third1⟩ := r_inner
        -- invariant at this iteration: stack1.length + i ≤ nums.length
        have hstack1_le : stack1.val.length + (i:Nat) ≤ nums.val.length := by
          have h1 : stack1.val.length ≤ stack.val.length := hlen_inner
          omega
        -- a large-enough bound for `Usize.max`
        have hnum_max : nums.val.length ≤ Usize.max := usize_max_ge _ h_len_le
        -- obtain the push result
        have hpush : ∃ w : alloc.vec.Vec Std.I64,
            alloc.vec.Vec.push stack1 (nums.val[(i1:Nat)]) = ok w ∧
              w.val.length = stack1.val.length + 1 := by
          apply vec_push_ok
          have : stack1.val.length + 1 ≤ Usize.max := by
            have := hnum_max; omega
          exact this
        obtain ⟨w, hw_eq, hw_len⟩ := hpush
        -- invariant for the recursive call: w.length + i1 ≤ nums.length
        have hw_le : w.val.length + (i1:Nat) ≤ nums.val.length := by
          rw [hw_len]
          omega
        -- reduce the body using the reduction equation
        have hbody := body_pos_step nums stack third has_third i hpos i1 hi1_eq
          (nums.val[(i1:Nat)]) hidx stack1 third1 has_third1 hr_inner w hw_eq
        -- case on the body's outcome
        by_cases hcase : has_third1 ∧ (nums.val[(i1:Nat)] : Std.I64) < third1
        · -- done true
          obtain ⟨hc, hlt⟩ := hcase
          rw [hc, if_pos rfl, if_pos hlt] at hbody
          refine ⟨true, ?_⟩
          rw [hloop, loop_step_done _ _ _ hbody]
        · -- push, then continue with smaller index i1
          by_cases hc : has_third1 = true
          · have hnotlt : ¬ ((nums.val[(i1:Nat)] : Std.I64) < third1) := by
              intro hlt; exact hcase ⟨hc, hlt⟩
            rw [if_pos hc, if_neg hnotlt] at hbody
            have hi1ltm : (i1:Nat) < m := by rw [← him]; exact hi1_lt_i
            obtain ⟨r, hr⟩ := ih (i1:Nat) hi1ltm i1 w third1 has_third1 rfl hi1_le_nums hw_le
            refine ⟨r, ?_⟩
            rw [hloop, loop_step_cont _ _ _ hbody]
            exact hr
          · rw [if_neg hc] at hbody
            have hi1ltm : (i1:Nat) < m := by rw [← him]; exact hi1_lt_i
            obtain ⟨r, hr⟩ := ih (i1:Nat) hi1ltm i1 w third1 has_third1 rfl hi1_le_nums hw_le
            refine ⟨r, ?_⟩
            rw [hloop, loop_step_cont _ _ _ hbody]
            exact hr
      · -- i = 0 : else branch, done false
        have hbody : find132pattern_loop0.body nums stack third has_third i = ok (done false) := by
          unfold find132pattern_loop0.body
          simp only [hpos, ite_false]
        refine ⟨false, ?_⟩
        rw [hloop, loop_step_done _ _ _ hbody]
  intro i stack third has_third hi hstack
  exact key (i:Nat) i stack third has_third rfl hi hstack

end Aegis.Find132patternTotal

end -- Aegis.Find132patternTotal

/-!
# Specifications of `Aegis.Find132pattern.find132pattern`

LeetCode problem `132-pattern`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.Find132pattern

  /-- The function returns a result r and, for that r, r = true if and only if there exist indices i, j, k such that 0 <= i < j < k < len(nums) and nums[i] < nums[k] < nums[j]. Equivalently, r = false if and only if no such triple of indices exists.
    Preconditions: len(nums) >= 1 and len(nums) <= 200000 and for every i with 0 <= i < len(nums), -10^9 <= nums[i] <= 10^9. -/
  theorem spec_1 (nums : Slice Std.I64)
      (h_len_ge : 1 ≤ nums.val.length)
      (h_len_le : nums.val.length ≤ 200000)
      (h_bnd : ∀ i : Nat, i < nums.val.length →
        -1000000000 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val ≤ 1000000000) :
      ∃ r : Bool, Aegis.Find132pattern.find132pattern nums = ok r ∧
        (r = true ↔ ∃ i j k : Nat,
          i < j ∧ j < k ∧ k < nums.val.length ∧
            (nums.val[i]!).val < (nums.val[k]!).val ∧
            (nums.val[k]!).val < (nums.val[j]!).val) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (h_len_ge : 1 ≤ nums.val.length)
        (h_len_le : nums.val.length ≤ 200000)
        (h_bnd : ∀ i : Nat, i < nums.val.length →
          -1000000000 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val ≤ 1000000000), ∃ r : Bool, Aegis.Find132pattern.find132pattern nums = ok r ∧
          (r = true ↔ ∃ i j k : Nat,
            i < j ∧ j < k ∧ k < nums.val.length ∧
              (nums.val[i]!).val < (nums.val[k]!).val ∧
              (nums.val[k]!).val < (nums.val[j]!).val)) := by
    sorry

  /-- The function returns a result r; it does not fail (no panic, arithmetic overflow, or out-of-bounds access) for any input satisfying the preconditions.
    Preconditions: len(nums) >= 1 and len(nums) <= 200000 and for every i with 0 <= i < len(nums), -10^9 <= nums[i] <= 10^9. -/
  theorem spec_2 (nums : Slice Std.I64)
      (h_len_ge : 1 ≤ nums.val.length)
      (h_len_le : nums.val.length ≤ 200000)
      (h_bnd : ∀ i : Nat, i < nums.val.length →
        -1000000000 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val ≤ 1000000000) :
      ∃ r : Bool, Aegis.Find132pattern.find132pattern nums = ok r := by
    have hlen : Slice.len nums = nums.val.length := by rfl
    have hinit : (Slice.len nums : Nat) ≤ nums.val.length := by rw [hlen]
    have hsum : (alloc.vec.Vec.new Std.I64).val.length + (Slice.len nums : Nat) ≤ nums.val.length := by
      rw [hlen]; simp
    exact Aegis.Find132patternTotal.outer_total nums h_len_le (Slice.len nums)
      (alloc.vec.Vec.new Std.I64) 0#i64 false hinit hsum

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (h_len_ge : 1 ≤ nums.val.length)
        (h_len_le : nums.val.length ≤ 200000)
        (h_bnd : ∀ i : Nat, i < nums.val.length →
          -1000000000 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val ≤ 1000000000), ∃ r : Bool, Aegis.Find132pattern.find132pattern nums = ok r) := by
    sorry

  /-- Whenever find132pattern nums returns a result r and find132pattern ys returns a result s, r = s.
    Preconditions: len(nums) = len(ys) = n with 1 <= n <= 200000; for every i with 0 <= i < n, -10^9 <= nums[i] <= 10^9 and -10^9 <= ys[i] <= 10^9; and for every i, j with 0 <= i < n and 0 <= j < n, nums[i] < nums[j] if and only if ys[i] < ys[j]. -/
  theorem spec_3 (nums ys : Slice Std.I64) (n : Nat)
      (h_len_nums : nums.val.length = n)
      (h_len_ys : ys.val.length = n)
      (h_n_ge : 1 ≤ n)
      (h_n_le : n ≤ 200000)
      (h_bnd_nums : ∀ i : Nat, i < n →
        -1000000000 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val ≤ 1000000000)
      (h_bnd_ys : ∀ i : Nat, i < n →
        -1000000000 ≤ (ys.val[i]!).val ∧ (ys.val[i]!).val ≤ 1000000000)
      (h_order : ∀ i j : Nat, i < n → j < n →
        ((nums.val[i]!).val < (nums.val[j]!).val ↔
          (ys.val[i]!).val < (ys.val[j]!).val)) :
      ∀ r s : Bool, Aegis.Find132pattern.find132pattern nums = ok r →
        Aegis.Find132pattern.find132pattern ys = ok s → r = s := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (nums ys : Slice Std.I64) (n : Nat)
        (h_len_nums : nums.val.length = n)
        (h_len_ys : ys.val.length = n)
        (h_n_ge : 1 ≤ n)
        (h_n_le : n ≤ 200000)
        (h_bnd_nums : ∀ i : Nat, i < n →
          -1000000000 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val ≤ 1000000000)
        (h_bnd_ys : ∀ i : Nat, i < n →
          -1000000000 ≤ (ys.val[i]!).val ∧ (ys.val[i]!).val ≤ 1000000000)
        (h_order : ∀ i j : Nat, i < n → j < n →
          ((nums.val[i]!).val < (nums.val[j]!).val ↔
            (ys.val[i]!).val < (ys.val[j]!).val)), ∀ r s : Bool, Aegis.Find132pattern.find132pattern nums = ok r →
          Aegis.Find132pattern.find132pattern ys = ok s → r = s) := by
    sorry

  /-- Whenever the function returns a result r with r = true, there exist indices i, j, k such that 0 <= i < j < k < len(nums), nums[i] < nums[k] < nums[j], and nums[j] >= nums[t] for every t with i < t <= k.
    Preconditions: len(nums) >= 1 and len(nums) <= 200000 and for every i with 0 <= i < len(nums), -10^9 <= nums[i] <= 10^9. -/
  theorem spec_4 (nums : Slice Std.I64)
      (h_len_ge : 1 ≤ nums.val.length)
      (h_len_le : nums.val.length ≤ 200000)
      (h_bnd : ∀ i : Nat, i < nums.val.length →
        -1000000000 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val ≤ 1000000000) :
      ∀ r : Bool, Aegis.Find132pattern.find132pattern nums = ok r → r = true →
        ∃ i j k : Nat,
          i < j ∧ j < k ∧ k < nums.val.length ∧
            (nums.val[i]!).val < (nums.val[k]!).val ∧
            (nums.val[k]!).val < (nums.val[j]!).val ∧
            (∀ t : Nat, i < t → t ≤ k → (nums.val[t]!).val ≤ (nums.val[j]!).val) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (h_len_ge : 1 ≤ nums.val.length)
        (h_len_le : nums.val.length ≤ 200000)
        (h_bnd : ∀ i : Nat, i < nums.val.length →
          -1000000000 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val ≤ 1000000000), ∀ r : Bool, Aegis.Find132pattern.find132pattern nums = ok r → r = true →
          ∃ i j k : Nat,
            i < j ∧ j < k ∧ k < nums.val.length ∧
              (nums.val[i]!).val < (nums.val[k]!).val ∧
              (nums.val[k]!).val < (nums.val[j]!).val ∧
              (∀ t : Nat, i < t → t ≤ k → (nums.val[t]!).val ≤ (nums.val[j]!).val)) := by
    sorry

  /-- Whenever the function returns a result r with r = true, there exist indices i, j, k such that 0 <= i < j < k < len(nums), nums[i] < nums[k] < nums[j], and nums[i] <= nums[t] for every integer t with 0 <= t < j.
    Preconditions: len(nums) >= 1 and len(nums) <= 200000 and for every i with 0 <= i < len(nums), -10^9 <= nums[i] <= 10^9. -/
  theorem spec_5 (nums : Slice Std.I64)
      (h_len_ge : 1 ≤ nums.val.length)
      (h_len_le : nums.val.length ≤ 200000)
      (h_bnd : ∀ i : Nat, i < nums.val.length →
        -1000000000 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val ≤ 1000000000) :
      ∀ r : Bool, Aegis.Find132pattern.find132pattern nums = ok r → r = true →
        ∃ i j k : Nat,
          i < j ∧ j < k ∧ k < nums.val.length ∧
            (nums.val[i]!).val < (nums.val[k]!).val ∧
            (nums.val[k]!).val < (nums.val[j]!).val ∧
            (∀ t : Nat, t < j → (nums.val[i]!).val ≤ (nums.val[t]!).val) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (h_len_ge : 1 ≤ nums.val.length)
        (h_len_le : nums.val.length ≤ 200000)
        (h_bnd : ∀ i : Nat, i < nums.val.length →
          -1000000000 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val ≤ 1000000000), ∀ r : Bool, Aegis.Find132pattern.find132pattern nums = ok r → r = true →
          ∃ i j k : Nat,
            i < j ∧ j < k ∧ k < nums.val.length ∧
              (nums.val[i]!).val < (nums.val[k]!).val ∧
              (nums.val[k]!).val < (nums.val[j]!).val ∧
              (∀ t : Nat, t < j → (nums.val[i]!).val ≤ (nums.val[t]!).val)) := by
    sorry

  end AegisSpec.Find132pattern
