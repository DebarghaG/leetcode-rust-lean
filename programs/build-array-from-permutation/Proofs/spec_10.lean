import Aegis.BuildArray.Code.Funs

/-
Proof of `spec_10` (build-array-from-permutation).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BuildArray.LoopChar

/-!
Characterization of `build_array_loop`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace Aegis.BuildArray

set_option maxRecDepth 8192

/-- Value of a sign-extension cast `I64 → Usize` on a nonnegative integer that fits
    in `numBits` bits. -/
theorem hcast_val (x : I64) (h0 : 0 ≤ x.val)
    (hb : x.val.toNat < 2 ^ UScalarTy.Usize.numBits) :
    (IScalar.hcast .Usize x : Usize).val = x.val.toNat := by
  show (BitVec.signExtend UScalarTy.Usize.numBits x.bv).toNat = x.val.toNat
  have hle : UScalarTy.Usize.numBits ≤ 64 := by
    simpa using System.Platform.numBits_le
  rw [BitVec.signExtend_eq_setWidth_of_le x.bv hle, BitVec.toNat_setWidth]
  have hbn : x.bv.toNat = x.val.toNat := by
    have hsle : BitVec.sle (0 : BitVec 64) x.bv := by
      rw [BitVec.sle_iff_toInt_le]
      simpa using h0
    have h := BitVec.toNat_toInt_of_sle hsle
    simpa using h.symm
  rw [hbn, Nat.mod_eq_of_lt hb]

/-- `UScalarTy.Usize.numBits` equals the platform word size. -/
theorem numBits_eq : UScalarTy.Usize.numBits = System.Platform.numBits := rfl

/-- `index_usize` on an in-bounds index returns the element. -/
theorem index_usize_val (v : Slice I64) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok (v.val[i.val]!) := by
  have hq : v.val[i.val]? = some (v.val[i.val]!) := by
    rw [List.getElem?_eq_getElem h, List.Inhabited_getElem_eq_getElem! _ _ h]
  have he : v[i]? = v.val[i.val]? := rfl
  unfold Slice.index_usize
  rw [he, hq]

/-- `Slice.len` as a natural number. -/
theorem slice_len_eq (v : Slice I64) : (Slice.len v).val = v.val.length := rfl

/-- A `ListN` coerced back to a list recovers the original list. -/
theorem toList_fromList_aux (l : List I64) :
    (Aeneas.Data.ListN.ListN.fromList l).toList = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [Aeneas.Data.ListN.ListN.fromList, Aeneas.Data.ListN.ListN.toList] at *
    rw [ih]

/-- The value of `from l h` is `l`. -/
theorem from_val (l : List I64) (h : l.length ≤ Aeneas.Std.Usize.max) :
    (Aeneas.Std.alloc.vec.Vec.from l h).val = l := by
  show (Aeneas.Std.Slice.from l h).val = l
  show (Aeneas.Data.ListN.ListN.fromList l).toList = l
  exact toList_fromList_aux l

/-- One push step succeeds when the length bound holds. -/
theorem push_val (v : Aeneas.Std.alloc.vec.Vec I64) (x : I64)
    (h : (v.val.length + 1) ≤ Aeneas.Std.Usize.max) :
    Aeneas.Std.alloc.vec.Vec.push v x =
      ok (Aeneas.Std.alloc.vec.Vec.from (v.val.concat x) (by simpa using h)) := by
  unfold Aeneas.Std.alloc.vec.Vec.push
  have hd : (decide ((v.val.length + 1) ≤ Aeneas.Std.U32.max) ||
      decide ((v.val.length + 1) ≤ Aeneas.Std.Usize.max)) = true := by
    rw [Bool.or_eq_true]
    right
    rw [decide_eq_true_eq]
    exact h
  rw [dif_pos hd]

/-- One-step unfolding of the loop. -/
theorem build_array_loop_step (nums : Slice I64) (n : Usize) (ans : alloc.vec.Vec I64)
    (i : Usize) :
    build_array_loop nums n ans i =
      (do
        let r ← build_array_loop.body nums n ans i
        match r with
        | ControlFlow.cont x => build_array_loop nums n x.1 x.2
        | ControlFlow.done x => ok x) := by
  conv_lhs => rw [build_array_loop, Aeneas.Std.loop]
  simp only [build_array_loop]
  congr 1
  funext r
  cases r with
  | cont p => exact congrArg (loop _) (Prod.eta p)
  | done p => rfl

/-- Body computation at an in-bounds index. -/
theorem build_array_loop_body_val (nums : Slice I64) (n : Usize) (ans : alloc.vec.Vec I64)
    (i : Usize) (hi : i < n) (hlen : i.val < nums.val.length)
    (hb0 : 0 ≤ (nums.val[i.val]!).val) (hb1 : (nums.val[i.val]!).val < nums.val.length)
    (hb2 : (nums.val[i.val]!).val.toNat < 2 ^ UScalarTy.Usize.numBits) :
    build_array_loop.body nums n ans i =
      (do
        let ans1 ← alloc.vec.Vec.push ans
          (nums.val[(IScalar.hcast .Usize (nums.val[i.val]!) : Usize).val]!)
        let i3 ← i + 1#usize
        ok (cont (ans1, i3))) := by
  unfold build_array_loop.body
  simp only [hi, if_true]
  rw [index_usize_val nums i hlen]
  simp only [lift, bind_ok]
  have hidx : (IScalar.hcast .Usize (nums.val[i.val]!) : Usize).val < nums.val.length := by
    rw [hcast_val _ hb0 hb2]
    omega
  rw [index_usize_val nums _ hidx]
  simp only [bind_ok]

/-- The value pushed at loop index `k`. -/
def pushedVal (nums : Slice I64) (k : Nat) : I64 :=
  nums.val[(nums.val[k]!).toNat]!

/-- Incrementing a `Usize` index by `1` in the Result monad, when the result still fits. -/
theorem usucc_add_one (i : Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Aeneas.Std.Result Aeneas.Std.Usize)
      = ok (⟨i.val + 1, h⟩ : Usize) := by
  show UScalar.add i (1#usize) = _
  show UScalar.tryMk UScalarTy.Usize (i.val + 1) = _
  rw [UScalar.tryMk, UScalar.tryMkOpt]
  have hb : UScalar.check_bounds UScalarTy.Usize (i.val + 1) = true := by
    unfold UScalar.check_bounds
    rw [decide_eq_true_eq]
    exact h
  rw [dite_eq_left hb]
  rfl

/-- Main characterization of the loop by induction on the number of remaining steps. -/
theorem build_array_loop_eq (nums : Slice I64) (n : Usize) (ans : alloc.vec.Vec I64)
    (i : Usize) (m : Nat) (hmi : i.val + m = n.val) (hn : n.val = nums.val.length)
    (hlen_le : n.val ≤ 1000)
    (hsize : ans.val.length + m ≤ Aeneas.Std.Usize.max)
    (hlen_all : ∀ k : Nat, k < n.val →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < nums.val.length)
    (hb2_all : ∀ k : Nat, k < n.val →
      (nums.val[k]!).val.toNat < 2 ^ UScalarTy.Usize.numBits) :
    build_array_loop nums n ans i =
      ok (Aeneas.Std.alloc.vec.Vec.from
        (ans.val ++ (List.range m).map (fun t => pushedVal nums (i.val + t)))
        (by
          rw [List.length_append, List.length_map, List.length_range]
          omega)) := by
  induction m generalizing i ans with
  | zero =>
    -- i.val = n.val, so i = n; loop terminates immediately
    have hin : ¬ (i < n) := by
      intro hlt
      have : i.val < n.val := hlt
      omega
    rw [build_array_loop_step]
    have hbody : build_array_loop.body nums n ans i = ok (done ans) := by
      unfold build_array_loop.body
      simp only [hin, ite_false]
    rw [hbody]
    simp only [bind_ok, List.range_zero, List.map_nil, List.append_nil]
    congr 1
    exact (alloc.vec.Vec.val_from ans _).symm
  | succ m ih =>
    have hsize' : ans.val.length + (m + 1) ≤ Aeneas.Std.Usize.max := by omega
    have hi_lt : i < n := by
      have : i.val < n.val := by omega
      exact this
    -- in-bounds facts for index i.val
    have hb := hlen_all i.val (by omega)
    have hb2 := hb2_all i.val (by omega)
    have hb0 : 0 ≤ (nums.val[i.val]!).val := hb.1
    have hb1 : (nums.val[i.val]!).val < nums.val.length := hb.2
    rw [build_array_loop_step]
    have hi_len : i.val < nums.val.length := by omega
    rw [build_array_loop_body_val nums n ans i hi_lt hi_len hb0 hb1 hb2]
    -- Reduce the push to ok form.
    have hle : (ans.val.length + 1) ≤ Aeneas.Std.Usize.max := by
      have := hsize'
      omega
    -- Normalize the pushed value to `pushedVal nums i.val`.
    have hval : nums.val[(IScalar.hcast .Usize (nums.val[i.val]!) : Usize).val]!
        = pushedVal nums i.val := by
      unfold pushedVal
      rw [hcast_val _ hb0 hb2]
    rw [hval]
    rw [push_val ans (pushedVal nums i.val) hle]
    simp only [bind_ok]
    -- Bound on the next index.
    have hbit : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have h16 : (16 : Nat) ≤ UScalarTy.Usize.numBits := by
        rw [numBits_eq]; exact System.Platform.sixteen_le_numBits
      calc i.val + 1 ≤ n.val := by omega
        _ ≤ 1000 := hlen_le
        _ < 2 ^ 16 := by norm_num
        _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h16
    rw [usucc_add_one i hbit]
    simp only [bind_ok]
    -- Now apply the induction hypothesis at the successor index `w`.
    set w : Usize := ⟨i.val + 1, hbit⟩ with hw
    have hwv : w.val = i.val + 1 := rfl
    have hpush_len : (Aeneas.Std.alloc.vec.Vec.from
        ((ans.val).concat (pushedVal nums i.val)) (by simpa using hle)).val.length
        = ans.val.length + 1 := by
      rw [from_val, List.length_concat]
    have hIH := ih (Aeneas.Std.alloc.vec.Vec.from
        ((ans.val).concat (pushedVal nums i.val)) (by simpa using hle)) w
      (by show w.val + m = n.val; rw [hwv]; omega)
      (by rw [hpush_len]; omega)
    rw [hIH]
    -- Compare the two `from`s: the lists must be equal.
    have hlist : (Aeneas.Std.alloc.vec.Vec.from
        ((ans.val).concat (pushedVal nums i.val)) (by simpa using hle)).val
          ++ (List.range m).map (fun t => pushedVal nums (w.val + t))
        = ans.val ++ (List.range (m + 1)).map (fun t => pushedVal nums (i.val + t)) := by
      rw [from_val, List.concat_eq_append]
      show (ans.val ++ [(pushedVal nums i.val)]) ++ (List.range m).map (fun t => pushedVal nums (w.val + t))
          = ans.val ++ (List.range (m + 1)).map (fun t => pushedVal nums (i.val + t))
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.append_assoc, List.cons_append, List.nil_append, Nat.add_zero]
      have hfun : (fun t => pushedVal nums (w.val + t))
          = ((fun t => pushedVal nums (i.val + t)) ∘ Nat.succ) := by
        funext t
        show pushedVal nums (w.val + t) = pushedVal nums (i.val + (t + 1))
        rw [hwv]
        congr 1
        omega
      rw [hfun]
    simp only [hlist]

end Aegis.BuildArray

end -- Aegis.BuildArray.LoopChar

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
    sorry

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
    intro r hr i j hi hj hji hij
    have hnew : (Aeneas.Std.alloc.vec.Vec.new I64).val = ([] : List I64) :=
      alloc.vec.Vec.from_val [] _
    -- bit-size bound for the whole length
    have hbit_all : ∀ k : Nat, k < nums.val.length →
        (nums.val[k]!).val.toNat < 2 ^ UScalarTy.Usize.numBits := by
      intro k hk
      have h16 : (16 : Nat) ≤ UScalarTy.Usize.numBits := by
        rw [Aegis.BuildArray.numBits_eq]; exact System.Platform.sixteen_le_numBits
      have hb := hnums_bounds k hk
      calc (nums.val[k]!).val.toNat ≤ (nums.val[k]!).val.toNat := le_refl _
        _ ≤ nums.val.length := by omega
        _ ≤ 1000 := hnums_le
        _ < 2 ^ 16 := by norm_num
        _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h16
    -- apply the characterization with m = len, start index 0
    have key := Aegis.BuildArray.build_array_loop_eq nums (Slice.len nums)
        (alloc.vec.Vec.new I64) 0#usize nums.val.length
        (by show (0#usize : Aeneas.Std.Usize).val + nums.val.length = (Slice.len nums).val
            rw [Aegis.BuildArray.slice_len_eq]; simp)
        (by rw [Aegis.BuildArray.slice_len_eq])
        (by rw [Aegis.BuildArray.slice_len_eq]; exact hnums_le)
        (by show (alloc.vec.Vec.new I64).val.length + nums.val.length ≤ Aeneas.Std.Usize.max
            rw [hnew, List.length_nil]
            have h16 : (16 : Nat) ≤ UScalarTy.Usize.numBits := by
              rw [Aegis.BuildArray.numBits_eq]; exact System.Platform.sixteen_le_numBits
            have : (1000 : Nat) < Aeneas.Std.Usize.max := by
              have hpow : (65536:ℕ) ≤ 2 ^ UScalarTy.Usize.numBits := by
                calc (65536:ℕ) = 2 ^ 16 := by norm_num
                  _ ≤ 2 ^ UScalarTy.Usize.numBits :=
                    Nat.pow_le_pow_right (by norm_num) h16
              rw [Aegis.BuildArray.numBits_eq] at hpow
              simp only [Aeneas.Std.Usize.max, Aeneas.Std.UScalar.rMax,
                Aeneas.Std.Usize.numBits_def, Aegis.BuildArray.numBits_eq]
              omega
            omega)
        (by intro k hk; rw [Aegis.BuildArray.slice_len_eq] at hk; exact hnums_bounds k hk)
        (by intro k hk; rw [Aegis.BuildArray.slice_len_eq] at hk; exact hbit_all k hk)
    -- simplify the result list
    rw [Aegis.BuildArray.build_array] at hr
    rw [key] at hr
    -- now hr : ok (from (...)) = ok r, extract r.val
    -- extract the underlying list equality from hr
    have hlen_bound : ((alloc.vec.Vec.new I64).val ++ (List.range nums.val.length).map
        (fun t => Aegis.BuildArray.pushedVal nums ((0#usize : Aeneas.Std.Usize).val + t))).length
        ≤ Aeneas.Std.Usize.max := by
      rw [List.length_append, List.length_map, List.length_range, hnew]
      simp only [List.length_nil, Nat.zero_add]
      have h16 : (16 : Nat) ≤ UScalarTy.Usize.numBits := by
        rw [Aegis.BuildArray.numBits_eq]; exact System.Platform.sixteen_le_numBits
      have hpow : (65536:ℕ) ≤ 2 ^ UScalarTy.Usize.numBits := by
        calc (65536:ℕ) = 2 ^ 16 := by norm_num
          _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h16
      rw [Aegis.BuildArray.numBits_eq] at hpow
      simp only [Aeneas.Std.Usize.max, Aeneas.Std.UScalar.rMax,
        Aeneas.Std.Usize.numBits_def, Aegis.BuildArray.numBits_eq]
      omega
    rw [Result.ok.injEq] at hr
    have hvr := hr.symm
    have hrv : r.val = (List.range nums.val.length).map (fun t => Aegis.BuildArray.pushedVal nums t) := by
      rw [hvr]
      show ((Aeneas.Std.alloc.vec.Vec.from
          ((alloc.vec.Vec.new I64).val ++ (List.range nums.val.length).map
            (fun t => Aegis.BuildArray.pushedVal nums ((0#usize : Aeneas.Std.Usize).val + t))) _).val)
          = _
      rw [Aegis.BuildArray.from_val]
      simp only [hnew, List.nil_append]
      norm_num
    -- helper: for k < len, r.val[k]! = pushedVal nums k
    have hget : ∀ k : Nat, k < nums.val.length →
        (r.val[k]!).val = (Aegis.BuildArray.pushedVal nums k).val := by
      intro k hk
      rw [hrv]
      have hl : k < (List.range nums.val.length).length := by simpa using hk
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hl, List.getElem_range]
      simp
    -- compute the two values
    constructor
    · -- r[i]! = i
      rw [hget i hi]
      unfold Aegis.BuildArray.pushedVal
      -- nums.val[i]!.val = j, so toNat = j
      have hidx : (nums.val[i]!).val.toNat = j := by
        rw [hji]; simp
      simp only [hidx]
      -- now nums.val[j]!.val = i
      show (nums.val[j]!).val = (i : Int)
      exact hij
    · -- r[j]! = j
      rw [hget j hj]
      unfold Aegis.BuildArray.pushedVal
      have hidx : (nums.val[j]!).val.toNat = i := by
        rw [hij]; simp
      simp only [hidx]
      show (nums.val[i]!).val = (j : Int)
      exact hji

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
