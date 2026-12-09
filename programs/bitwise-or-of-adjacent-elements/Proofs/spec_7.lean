import Aegis.OrArray.Code.Funs

/-
Proof of `spec_7` (bitwise-or-of-adjacent-elements).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.OrArray.Explore

open Aeneas Aeneas.Std Result
open Aegis.OrArray

theorem new_val :
    (alloc.vec.Vec.new Std.I64).val = ([] : List Std.I64) := by
  rfl

/-- The maximum value of a `U32` scalar is `2^32 - 1`. -/
theorem U32_max_eq : U32.max = 4294967295 := U32.max_eq

/-- If the second operand of a scalar bitwise-or is zero, the result equals the first. -/
theorem or_val_right_zero (a b : Std.I64) (hb : b.val = 0) :
    (a ||| b).val = a.val := by
  show ((a.bv ||| b.bv) : BitVec 64).toInt = a.bv.toInt
  have hbv : b.bv = (0 : BitVec 64) := by
    have hz : (0 : BitVec 64).toInt = 0 := BitVec.toInt_zero
    have : b.bv.toInt = (0 : BitVec 64).toInt := by rw [hz]; exact hb
    exact BitVec.toInt_inj.mp this
  rw [hbv]
  simp

theorem listN_cons_toList {a : Std.I64} {n : Nat} (rest : Data.ListN.ListN Std.I64 n) :
    (Data.ListN.ListN.cons a rest).toList = a :: rest.toList := by
  rfl

theorem listN_toList (l : List Std.I64) :
    (Data.ListN.ListN.fromList l).toList = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show (Data.ListN.ListN.cons a (Data.ListN.ListN.fromList t)).toList = a :: t
    rw [listN_cons_toList, ih]

/-- Expected list produced by the loop starting at index `i` with `m` remaining steps,
    read off a plain list of values. -/
def expectedListOn (l : List Std.I64) (i : Nat) (m : Nat) : List Std.I64 :=
  match m with
  | 0 => []
  | m + 1 => (l.getD i default ||| l.getD (i + 1) default) :: expectedListOn l (i + 1) m

theorem expectedListOn_length (l : List Std.I64) (i m : Nat) :
    (expectedListOn l i m).length = m := by
  induction m generalizing i with
  | zero => rfl
  | succ k ih => simp [expectedListOn, ih]

theorem expectedListOn_getElem (l : List Std.I64) (i m j : Nat) (hj : j < m) :
    ∃ h : j < (expectedListOn l i m).length,
      (expectedListOn l i m)[j]'h = l.getD (i + j) default ||| l.getD (i + j + 1) default := by
  induction m generalizing i j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [expectedListOn_length]; omega
      · simp only [expectedListOn, List.getElem_cons_zero]; simp
    | succ j' =>
      have hj' : j' < k := by omega
      obtain ⟨h, hval⟩ := ih (i + 1) j' hj'
      refine ⟨?_, ?_⟩
      · rw [expectedListOn_length]; omega
      · simp only [expectedListOn, List.getElem_cons_succ]
        rw [hval]
        congr 2 <;> omega

theorem index_usize_eq (nums : Slice Std.I64) (i : Std.Usize) (h : i.val < nums.val.length) :
    Slice.index_usize nums i = ok (nums.val[i.val]) := by
  unfold Slice.index_usize
  have hge : nums[i.val]? = some (nums.val[i.val]) := List.getElem?_eq_getElem h
  have heq : nums[i]? = nums[i.val]? := rfl
  rw [heq, hge]

open UScalar in
theorem tryMk_eq_ok (ty : UScalarTy) (x : ℕ) (h : x < 2 ^ ty.numBits) :
    tryMk ty x = ok ⟨x, h⟩ := by
  unfold UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  have hb : decide (x < 2 ^ ty.numBits) = true := by simp [h]
  simp only [hb, dif_pos]
  rfl

/-- The monadic scalar `i + 1` computes, when in range, to `ok` of a Usize with value `i.val + 1`. -/
theorem add_one_val (i : Std.Usize) (hi : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ u : Std.Usize, (i + 1#usize : Aeneas.Std.Result Std.Usize) = ok u ∧ u.val = i.val + 1 := by
  have heq : (i + 1#usize : Aeneas.Std.Result Std.Usize)
      = UScalar.tryMk UScalarTy.Usize (i.val + 1) := rfl
  refine ⟨⟨i.val + 1, hi⟩, ?_, rfl⟩
  rw [heq, tryMk_eq_ok]

-- push val = concat

theorem push_val (v : alloc.vec.Vec Std.I64) (x : Std.I64) :
    ∀ w, v.push x = ok w → w.val = v.val ++ [x] := by
  intro w hw
  unfold alloc.vec.Vec.push at hw
  simp only at hw
  split at hw
  · rename_i h
    rw [Result.ok.injEq] at hw
    subst hw
    show ((Data.ListN.ListN.fromList ((↑v.slice : List Std.I64).concat x)).toList : List Std.I64) = _
    rw [listN_toList, List.concat_eq_append]
    rfl
  · exact absurd hw (by simp)

/-- Under the size bound, `push` succeeds and its result has the expected value. -/
theorem push_out_eq (v : alloc.vec.Vec Std.I64) (x : Std.I64)
    (hpush : v.val.length + 1 ≤ U32.max) :
    ∃ (w : alloc.vec.Vec Std.I64), v.push x = ok w ∧ w.val = v.val ++ [x] := by
  have hcond : (decide ((v.val.length + 1) ≤ U32.max) ||
      decide ((v.val.length + 1) ≤ Usize.max)) = true := by
    rw [decide_eq_true_eq.mpr hpush]; simp
  unfold alloc.vec.Vec.push
  rw [dif_pos hcond]
  refine ⟨_, rfl, ?_⟩
  show ((Data.ListN.ListN.fromList ((↑v.slice : List Std.I64).concat x)).toList : List Std.I64) = _
  rw [listN_toList, List.concat_eq_append]
  rfl

theorem body_eq (nums : Slice Std.I64) (n : Std.Usize) (out : alloc.vec.Vec Std.I64) (i : Std.Usize)
    (hin : (i.val + 1 : Nat) < n.val) (hi : i.val < nums.val.length)
    (hi1 : i.val + 1 < nums.val.length)
    (hpush : out.val.length + 1 ≤ U32.max) :
    ∃ (w : alloc.vec.Vec Std.I64) (i1 : Std.Usize),
      or_array_loop.body nums n out i = ok (ControlFlow.cont (w, i1)) ∧
      w.val = out.val ++ [(nums.val[i.val]'hi ||| nums.val[i.val + 1]'hi1)] ∧
      i1.val = i.val + 1 := by
  obtain ⟨u, hu_add, hu_val⟩ := add_one_val i (lt_trans hin (UScalar.hmax n))
  have hun : u < n := by
    show u.val < n.val
    rw [hu_val]; exact hin
  have hu_len : u.val < nums.val.length := by rw [hu_val]; exact hi1
  -- compute the body: it pushes (nums[i] ||| nums[u]) onto out
  have hbody : ∃ (w : alloc.vec.Vec Std.I64),
      or_array_loop.body nums n out i = ok (ControlFlow.cont (w, u)) ∧
        w.val = out.val ++ [(nums.val[i.val] ||| nums.val[u.val] : Std.I64)] := by
    unfold or_array_loop.body
    rw [hu_add]
    simp only [bind_ok]
    rw [if_pos hun]
    rw [index_usize_eq nums i hi, index_usize_eq nums u hu_len]
    simp only [bind_ok]
    -- collapse lift and push
    obtain ⟨w, hw_push, hw_val⟩ := push_out_eq out ((nums.val[i.val] ||| nums.val[u.val] : Std.I64)) hpush
    rw [show (lift ((nums.val[i.val] ||| nums.val[u.val] : Std.I64)))
        = ok ((nums.val[i.val] ||| nums.val[u.val] : Std.I64)) from rfl]
    simp only [bind_ok]
    rw [hw_push]
    refine ⟨w, ?_, hw_val⟩
    simp only [bind_ok]
  obtain ⟨w, hw_eq, hw_val⟩ := hbody
  refine ⟨w, u, hw_eq, ?_, hu_val⟩
  -- w.val = out.val ++ [nums[i] ||| nums[i+1]]
  rw [hw_val]
  have hidx : nums.val[u.val]'hu_len = nums.val[i.val + 1]'hi1 := by
    congr 1
  rw [hidx]

/-- Loop unfolding equation. -/
theorem loop_step {α β : Type} (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a = (do let r ← f a; match r with | ControlFlow.cont x => loop f x | ControlFlow.done x => ok x) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-- Characterization of the loop: starting at index `i` with `m` remaining steps
    (where `i.val + m = n.val - 1`), the loop terminates with the expected list. -/
theorem or_array_loop_char (nums : Slice Std.I64) (n : Std.Usize)
    (hnlen : n.val = nums.val.length) :
    ∀ (m : Nat) (out : alloc.vec.Vec Std.I64) (i : Std.Usize),
      i.val + m = n.val - 1 → i.val < nums.val.length →
      out.val.length + m ≤ U32.max →
      i.val < n.val →
      ∃ w : alloc.vec.Vec Std.I64,
        or_array_loop nums n out i = ok w ∧ w.val = out.val ++ expectedListOn nums.val i.val m := by
  intro m
  induction m with
  | zero =>
    intro out i hinv hi hpush hbits
    -- i.val = n.val - 1; body returns done since i.val+1 ≮ n.val
    have hival : i.val = n.val - 1 := by omega
    have hbits' : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have := UScalar.hmax n
      omega
    obtain ⟨u, hu_add, hu_val⟩ := add_one_val i hbits'
    have hcond : ¬ (u < n) := by
      intro hlt
      have huval : u.val < n.val := hlt
      omega
    refine ⟨out, ?_, by simp [expectedListOn]⟩
    show or_array_loop nums n out i = ok out
    unfold or_array_loop
    rw [loop_step]
    simp only
    -- body: compute i1 = i + 1, then if i1 < n ... else done
    unfold or_array_loop.body
    rw [hu_add]
    simp only [bind_ok]
    rw [if_neg hcond]
    simp only [bind_ok]
  | succ k ih =>
    intro out i hinv hi hpush hbits
    -- i.val + 1 < n.val so body returns cont
    have hin : i.val + 1 < n.val := by omega
    have hi1 : i.val + 1 < nums.val.length := by omega
    have hpush1 : out.val.length + 1 ≤ U32.max := by omega
    obtain ⟨w, i1, hbody, hwval, hi1val⟩ :=
      body_eq nums n out i hin hi hi1 hpush1
    -- i1.val = i.val + 1 < n.val
    have hi1n : i1.val < n.val := lt_of_eq_of_lt hi1val hin
    have hi1len : i1.val < nums.val.length := lt_of_eq_of_lt hi1val hi1
    -- bounds for recursive call
    have hwpush : w.val.length + k ≤ U32.max := by
      have : w.val.length = out.val.length + 1 := by
        rw [hwval]; simp
      rw [this]; omega
    have hi1bits : i1.val < n.val := hi1n
    -- one loop step: or_array_loop nums n out i = loop g (w, i1)
    have hstep : or_array_loop nums n out i
        = or_array_loop nums n w i1 := by
      show (loop (fun st => or_array_loop.body nums n st.1 st.2) (out, i))
        = (loop (fun st => or_array_loop.body nums n st.1 st.2) (w, i1))
      conv_lhs => rw [loop_step]
      simp only
      rw [hbody]
      simp only [bind_ok]
    -- recursive result
    obtain ⟨wrec, hwrec_eq, hwrec_val⟩ := ih w i1 (by omega) hi1len hwpush hi1bits
    refine ⟨wrec, ?_, ?_⟩
    · rw [hstep, hwrec_eq]
    · rw [hwrec_val, hwval, hi1val]
      have hexp : expectedListOn nums.val i.val (k + 1)
          = (nums.val.getD i.val default ||| nums.val.getD (i.val + 1) default) ::
              expectedListOn nums.val (i.val + 1) k := rfl
      rw [hexp, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi1]
      rw [List.append_assoc]
      rfl

theorem slice_len_val (nums : Slice Std.I64) : (Slice.len nums).val = nums.val.length := by
  unfold Slice.len
  rfl

end -- Aegis.OrArray.Explore

/-!
# Specifications of `Aegis.OrArray.or_array`

LeetCode problem `bitwise-or-of-adjacent-elements`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.OrArray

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
  intro r hok _hlen i hi hzero
  set N := nums.val.length with hN
  set n := Slice.len nums with hn
  have hnlen : n.val = N := slice_len_val nums
  have hnN : 2 ≤ n.val := by rw [hnlen]; exact hmin
  -- or_array nums = or_array_loop nums n (new) 0
  have harray : or_array nums
      = or_array_loop nums n (alloc.vec.Vec.new Std.I64) 0#usize := by
    unfold or_array
    rw [hn]
    have hcond : ¬ (n < 2#usize) := by
      intro hlt
      have : n.val < 2 := hlt
      omega
    rw [if_neg hcond]
  -- apply the characterization lemma at m = N-1, out = new, i = 0
  have hmaxN : N ≤ 100 := hmax
  have hU32 : (U32.max : Nat) = 4294967295 := U32_max_eq
  obtain ⟨w, hw_eq, hw_val⟩ :=
    or_array_loop_char nums n hnlen (N - 1) (alloc.vec.Vec.new Std.I64) 0#usize
      (by show (0 : Nat) + (N - 1) = n.val - 1; omega)
      (by show (0 : Nat) < nums.val.length; omega)
      (by
        show (alloc.vec.Vec.new Std.I64).val.length + (N - 1) ≤ U32.max
        rw [new_val]; simp; omega)
      (by show (0 : Nat) < n.val; omega)
  -- combine with hok to identify r.val
  rw [harray] at hok
  have hwr : w = r := by
    have heq : (ok w : Result (alloc.vec.Vec Std.I64)) = ok r := hw_eq.symm.trans hok
    exact Result.ok_injective heq
  have hrval : r.val = expectedListOn nums.val 0 (N - 1) := by
    subst hwr
    have hidx : (expectedListOn nums.val ((0#usize : Std.Usize).val) (N - 1))
        = expectedListOn nums.val 0 (N - 1) := by norm_num
    rw [← hidx]; exact hw_val
  -- evaluate element i
  have hi' : i < N - 1 := hi
  have hlen_eq : (expectedListOn nums.val 0 (N - 1)).length = N - 1 :=
    expectedListOn_length nums.val 0 (N - 1)
  obtain ⟨h, hval⟩ := expectedListOn_getElem nums.val 0 (N - 1) i hi'
  have hbound : i < (r.val).length := by rw [hrval, hlen_eq]; exact hi'
  have hget : r.val[i]'hbound = (expectedListOn nums.val 0 (N - 1))[i]'h :=
    List.getElem_of_eq hrval hbound
  rw [hval] at hget
  -- simplify getD to getElem
  have hb0 : (0 : Nat) + i < nums.val.length := by omega
  have hb0' : (0 : Nat) + i + 1 < nums.val.length := by omega
  rw [List.getD_eq_getElem _ _ hb0, List.getD_eq_getElem _ _ hb0'] at hget
  have hzero' : (0 : Nat) + i = i := by omega
  simp only [hzero'] at hget
  -- now hget : r.val[i] = nums[i] ||| nums[i+1]
  have hor : ((nums.val[i] ||| nums.val[i + 1] : Std.I64)).val = (nums.val[i]).val :=
    or_val_right_zero (nums.val[i]) (nums.val[i + 1]) hzero
  calc (r.val[i]).val = ((nums.val[i] ||| nums.val[i + 1] : Std.I64)).val := by
        rw [hget]
    _ = (nums.val[i]).val := hor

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
