import Aegis.BuildArray.Code.Funs

/-
Proof of `spec_2` (build-array-from-permutation).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BuildArray.Code.Helpers

/-!
# Helper lemmas for `Aegis.BuildArray.build_array`

These develop low-level facts about the Aeneas Result / Usize / vector primitives
used by `build_array`, culminating in `build_array_loop_ok`, which shows the loop
always terminates with an `ok` result when the index bounds are respected.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.BuildArray.Helpers

/-- For a Usize index that is in bounds, `Slice.index_usize` returns `ok` with the
element at that index. -/
theorem index_usize_eq_getElem! {s : Slice I64} {i : Usize}
    (h : (fun (a : Slice I64) (j : Usize) => UScalar.val j < (a.val).length) s i) :
    Slice.index_usize s i = ok (s.val[UScalar.val i]!) := by
  simp only [Slice.index_usize]
  have key : s[i]? = some (s.val[UScalar.val i]) := by
    show (s.val)[UScalar.val i]? = some ((s.val)[UScalar.val i])
    exact List.getElem?_eq_getElem h
  rw [key]
  show ok (s.val[UScalar.val i]) = ok (s.val[UScalar.val i]!)
  congr 1
  rw [List.getElem!_eq_getElem?_getD]
  show (s.val)[UScalar.val i] = ((s.val)[UScalar.val i]?).getD default
  rw [List.getElem?_eq_getElem h]
  rfl

theorem index_usize_eq_ok {s : Slice I64} {i : Usize}
    (h : (fun (a : Slice I64) (j : Usize) => UScalar.val j < (a.val).length) s i) :
    ∃ v : I64, Slice.index_usize s i = ok v := by
  exact ⟨s.val[UScalar.val i]!, index_usize_eq_getElem! h⟩

/-- Value of the `Usize`-cast of an `I64` is its `toNat`. -/
theorem cast_val_eq (x : I64) (hx : 0 ≤ x.val) (hx2 : x.val < 1000) :
    UScalar.val (IScalar.hcast .Usize x) = (x.val).toNat := by
  unfold IScalar.hcast UScalar.val
  have hval : x.val = x.bv.toInt := rfl
  have htn_lt : x.bv.toNat < 2 ^ 64 :=
    BitVec.toNat_lt_twoPow_of_le (le_refl 64)
  have hcond := BitVec.toInt_eq_toNat_cond x.bv
  rw [← hval] at hcond
  have hbn : x.bv.toNat = x.val.toNat ∧ (2 : ℕ) * x.bv.toNat < 2 ^ 64 := by
    by_cases hc : 2 * x.bv.toNat < 2 ^ 64
    · rw [if_pos hc] at hcond
      constructor
      · omega
      · exact hc
    · rw [if_neg hc] at hcond
      exfalso
      omega
  obtain ⟨hbn1, hbn2⟩ := hbn
  have hm : x.bv.msb = false :=
    BitVec.msb_eq_false_iff_two_mul_lt.mpr hbn2
  rw [← hbn1, BitVec.toNat_signExtend, hm]
  simp only [Bool.false_eq_true, if_false, add_zero]
  rw [BitVec.toNat_setWidth]
  have hlt : x.bv.toNat < 2 ^ UScalarTy.Usize.numBits := by
    have h32 : 32 ≤ UScalarTy.Usize.numBits := by
      show 32 ≤ System.Platform.numBits
      rcases System.Platform.numBits_eq with h | h <;> omega
    have : x.val.toNat < 1000 := by omega
    have hle : (1000 : ℕ) ≤ 2 ^ 32 := by norm_num
    calc x.bv.toNat = x.val.toNat := hbn1
      _ < 1000 := by omega
      _ ≤ 2 ^ 32 := hle
      _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32
  exact Nat.mod_eq_of_lt hlt

/-- The increment `i + 1#usize` in the Result monad evaluates to `ok v` for some
`v` with value `i.val + 1`, provided that value fits in a `Usize`. -/
theorem incr_eq (i : Usize) (hlt : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ v : Usize, (i + 1#usize : Result Usize) = ok v ∧ v.val = i.val + 1 := by
  refine ⟨Aeneas.Std.UScalar.ofNatCore (ty := UScalarTy.Usize) (i.val + 1) hlt, ?_, ?_⟩
  · show Aeneas.Std.UScalar.tryMk UScalarTy.Usize (i.val + (1#usize).val) = ok _
    rw [Aeneas.Std.UScalar.tryMk]
    show Result.ofOption (Aeneas.Std.UScalar.tryMkOpt UScalarTy.Usize (i.val + (1#usize).val))
        _ = ok _
    have hcb : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize (i.val + (1#usize).val) = true := by
      show decide (i.val + (1#usize).val < 2 ^ UScalarTy.Usize.numBits) = true
      rw [decide_eq_true_eq]
      have h1 : (1#usize : Usize).val = 1 := rfl
      rw [h1]; exact hlt
    simp only [Aeneas.Std.UScalar.tryMkOpt, hcb, dif_pos]
    rfl
  · show (Aeneas.Std.UScalar.ofNatCore (ty := UScalarTy.Usize) (i.val + 1) hlt).val = i.val + 1
    show (BitVec.ofFin (w := UScalarTy.Usize.numBits) ⟨i.val + 1, hlt⟩).toNat = i.val + 1
    rw [BitVec.toNat_ofFin]

/-- The length of a `Slice.from`-based vector equals the list length. -/
theorem slice_length_from {α : Type*} (l : List α) (h : l.length ≤ Usize.max) :
    (Aeneas.Std.Slice.from l h).length = l.length := by
  show ((Aeneas.Data.ListN.ListN.fromList l).toList).length = l.length
  rw [Data.ListN.ListN.from_to_inverse]

/-- If the length of `ans` plus one is at most `U32.max`, the push succeeds and
yields a vector of length `ans.val.length + 1`. -/
theorem push_eq_ok_of_le {α : Type*} (ans : alloc.vec.Vec α) (x : α)
    (hbound : ans.val.length + 1 ≤ 4294967295) :
    ∃ v : alloc.vec.Vec α, alloc.vec.Vec.push ans x = ok v ∧
      v.val.length = ans.val.length + 1 := by
  have hP : decide (ans.val.length + 1 ≤ U32.max) = true := by
    rw [decide_eq_true_eq, U32.max_eq]; exact hbound
  have hcond : ((decide (ans.val.length + 1 ≤ U32.max) ||
      decide (ans.val.length + 1 ≤ Usize.max)) : Bool) = true := by
    rw [Bool.or_eq_true, hP]; exact Or.inl rfl
  refine ⟨alloc.vec.Vec.from ((ans.val).concat x) (alloc.vec.Vec.push._proof_2 ans x hcond),
    ?_, ?_⟩
  · unfold alloc.vec.Vec.push
    simp only
    rw [dif_pos hcond]
  · show (alloc.vec.Vec.from ((ans.val).concat x) _).val.length = ans.val.length + 1
    have hlen : ((ans.val).concat x).length = ans.val.length + 1 := by
      rw [List.length_concat]
    show ((Aeneas.Std.Slice.from ((ans.val).concat x)
        (alloc.vec.Vec.push._proof_2 ans x hcond)).val).length = ans.val.length + 1
    rw [show (Aeneas.Std.Slice.from ((ans.val).concat x)
        (alloc.vec.Vec.push._proof_2 ans x hcond)).val =
        ((Aeneas.Data.ListN.ListN.fromList ((ans.val).concat x)).toList) from rfl,
        Aeneas.Data.ListN.ListN.from_to_inverse, hlen]

/-- The loop always terminates and returns `ok` with some vector, provided the
index bounds are respected along the way. -/
theorem build_array_loop_ok (nums : Slice I64) (n : Usize) (hnlen : n.val = nums.val.length)
    (hnle : n.val ≤ 1000) :
    ∀ (d : ℕ) (ans : alloc.vec.Vec I64) (i : Usize),
      ans.val.length = i.val → i.val ≤ n.val → n.val - i.val ≤ d →
      (∀ k : ℕ, i.val ≤ k → k < n.val →
        0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < (nums.val.length : Int)) →
      ∃ r : alloc.vec.Vec I64, build_array_loop nums n ans i = ok r := by
  intro d
  induction d with
  | zero =>
    intro ans i hlen hi hd hb
    have hieq : i.val = n.val := by omega
    rw [build_array_loop, loop.eq_def]
    simp only
    have hlt : ¬ i < n := by
      show ¬ (i.val < n.val); omega
    have hdone : (build_array_loop.body nums n ans i) = ok (ControlFlow.done ans) := by
      simp only [build_array_loop.body, hlt, if_false]
    rw [hdone]
    exact ⟨ans, (bind_ok (ControlFlow.done ans) _).trans rfl⟩
  | succ d ih =>
    intro ans i hlen hi hd hb
    rw [build_array_loop, loop.eq_def]
    simp only
    by_cases hlt : i < n
    · have hlt' : i.val < n.val := hlt
      have hdom0 : (fun (a : Slice I64) (j : Usize) => UScalar.val j < (a.val).length) nums i := by
        show UScalar.val i < nums.val.length; rw [← hnlen]; exact hlt'
      have hbi := hb i.val (le_refl _) hlt'
      have hi1 : Slice.index_usize nums i = ok (nums.val[i.val]!) :=
        index_usize_eq_getElem! hdom0
      set i1 : I64 := nums.val[i.val]! with hi1def
      have hcast_val : UScalar.val (IScalar.hcast .Usize i1) = (i1.val).toNat :=
        cast_val_eq i1 hbi.1 (by omega)
      have hdom1 : (fun (a : Slice I64) (j : Usize) => UScalar.val j < (a.val).length)
          nums (IScalar.hcast .Usize i1) := by
        show UScalar.val (IScalar.hcast .Usize i1) < nums.val.length
        rw [hcast_val, ← hnlen]; omega
      obtain ⟨i2, hi2⟩ := index_usize_eq_ok hdom1
      obtain ⟨ans1, hpush, hlen1⟩ := push_eq_ok_of_le ans i2 (by omega)
      obtain ⟨i3, hi3eq, hi3val⟩ := incr_eq i (by
        have h32 : 32 ≤ UScalarTy.Usize.numBits := by
          show 32 ≤ System.Platform.numBits
          rcases System.Platform.numBits_eq with h | h <;> omega
        have : i.val < n.val := hlt'
        have : n.val ≤ 1000 := hnle
        have : i.val + 1 < 2 ^ 32 := by omega
        calc i.val + 1 < 2 ^ 32 := this
          _ ≤ 2 ^ UScalarTy.Usize.numBits :=
              Nat.pow_le_pow_right (by norm_num) h32)
      have hbody : build_array_loop.body nums n ans i
          = ok (ControlFlow.cont (ans1, i3)) := by
        have hcast_eq : (lift (IScalar.hcast .Usize i1) : Result Usize)
            = ok (IScalar.hcast .Usize i1) := rfl
        simp only [build_array_loop.body, if_pos hlt, hi1, hcast_eq, bind_ok, hi2, hpush, hi3eq]
      rw [hbody]
      have hlen3 : ans1.val.length = i3.val := by
        rw [hi3val, hlen1, hlen]
      have hle3 : i3.val ≤ n.val := by rw [hi3val]; omega
      have hd3 : n.val - i3.val ≤ d := by rw [hi3val]; omega
      have hb3 : ∀ k : ℕ, i3.val ≤ k → k < n.val →
          0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < (nums.val.length : Int) := by
        intro k hk1 hk2
        apply hb k
        · rw [hi3val] at hk1; omega
        · exact hk2
      obtain ⟨rres, hrr⟩ := ih ans1 i3 hlen3 hle3 hd3 hb3
      refine ⟨rres, ?_⟩
      simp only [bind_ok]
      show build_array_loop nums n ans1 i3 = ok rres
      exact hrr
    · have hge : n ≤ i := not_lt.mp hlt
      have hdone : (build_array_loop.body nums n ans i) = ok (ControlFlow.done ans) := by
        simp only [build_array_loop.body, hlt, if_false]
      rw [hdone]
      exact ⟨ans, (bind_ok (ControlFlow.done ans) _).trans rfl⟩

end Aegis.BuildArray.Helpers

end -- Aegis.BuildArray.Code.Helpers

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
    have hnlen : (Slice.len nums).val = nums.val.length := Slice.len_val nums
    have hlen0 : (alloc.vec.Vec.new I64).val.length = (0#usize : Usize).val := by
      show (0 : ℕ) = (0#usize : Usize).val; rfl
    have := Aegis.BuildArray.Helpers.build_array_loop_ok nums (Slice.len nums) hnlen hnums_le
      (nums.val.length) (alloc.vec.Vec.new I64) (0#usize) hlen0
      (by show (0 : ℕ) ≤ (Slice.len nums).val; exact Nat.zero_le _)
      (by
        show (Slice.len nums).val - (0#usize : Usize).val ≤ nums.val.length
        rw [hnlen]; simp)
      (by
        intro k hk1 hk2
        have hk2' : k < nums.val.length := by
          rw [← hnlen]; exact hk2
        exact hnums_bounds k hk2')
    obtain ⟨r, hr⟩ := this
    exact ⟨r, hr⟩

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
