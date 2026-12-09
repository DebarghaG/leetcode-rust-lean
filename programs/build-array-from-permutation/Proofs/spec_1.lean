import Aegis.BuildArray.Code.Funs
import Aeneas

/-
Proof of `spec_1` (build-array-from-permutation).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BuildArray.Loop

/-!
Helper lemmas characterizing the built-in loop `Aegis.BuildArray.build_array_loop`.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.BuildArray

/-- Fixpoint unfolding of the Wasm `loop` used in `build_array_loop`. -/
theorem loop_fix {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x
          match r with
            | ControlFlow.cont x => Aeneas.Std.loop body x
            | ControlFlow.done x => ok x : Result β) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- Casting an `I64` to a `Usize` and reading its value returns the `toNat` of the
integer value, provided the value is nonnegative and small. -/
theorem cast_val (a : Std.I64) (h0 : 0 ≤ a.val) (hlt : a.val < 2 ^ 32) :
    (IScalar.hcast UScalarTy.Usize a).val = a.val.toNat := by
  simp only [IScalar.hcast]
  have hbits : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  show (BitVec.signExtend UScalarTy.Usize.numBits a.bv).toNat = a.val.toNat
  rw [show BitVec.signExtend UScalarTy.Usize.numBits a.bv
        = BitVec.ofInt UScalarTy.Usize.numBits (a.bv.toInt) from rfl]
  rw [BitVec.toNat_ofInt]
  have hbt : a.bv.toInt = a.val := by rfl
  rw [hbt]
  have hmod : a.val % ((2 : ℤ) ^ UScalarTy.Usize.numBits) = a.val := by
    apply Int.emod_eq_of_lt h0
    calc a.val < 2 ^ 32 := hlt
      _ ≤ (2 : ℤ) ^ (System.Platform.numBits) := by
          apply pow_le_pow_right₀ (by norm_num) hbits
      _ = (2 : ℤ) ^ UScalarTy.Usize.numBits := rfl
  rw [show (((2:ℕ) ^ UScalarTy.Usize.numBits : ℕ) : ℤ) = (2 : ℤ) ^ UScalarTy.Usize.numBits by
    push_cast; ring]
  rw [hmod]

/-- Reading through `index_usize` at index `i` (with `i < length`) yields the list
element `v.val[i]!`. -/
theorem index_usize_eq (v : Slice Std.I64) (i : Std.Usize) (h : i < v.length) :
    v.index_usize i = ok (v.val[i.val]!) := by
  unfold Slice.index_usize
  have hb : (↑v : List Std.I64)[(i.val : Nat)]? = some ((↑v : List Std.I64)[i.val]) :=
    List.getElem?_eq_getElem (by simpa using h)
  cases hv : v[(i.val : Nat)]? with
  | none => exact absurd (hb.symm.trans hv) (by simp)
  | some x =>
    show ok x = ok (↑v : List Std.I64)[i.val]!
    have hv' : (↑v : List Std.I64)[(i.val : Nat)]? = some x := hv
    have hx : x = (↑v : List Std.I64)[i.val] := by
      have := hb.symm.trans hv'
      exact (Option.some.injEq _ _ ▸ this).symm
    rw [List.getElem!_eq_getElem?_getD, hx, hb]
    rfl

theorem slice_val_fromList (l : List Std.I64) (h : l.length ≤ Usize.max) :
    (Slice.from l h).val = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ht : t.length ≤ Usize.max := by
      have : (a :: t).length = t.length + 1 := rfl
      omega
    show (Data.ListN.ListN.cons a (Slice.from t ht).list).toList = a :: t
    rw [show (Data.ListN.ListN.cons a (Slice.from t ht).list).toList
          = a :: (Slice.from t ht).val from rfl]
    have h2 : (Slice.from t ht).val = t := ih ht
    rw [h2]

theorem push_ok (v : alloc.vec.Vec Std.I64) (x : Std.I64)
    (h : (↑v : List Std.I64).length + 1 ≤ Usize.max) :
    v.push x = ok (alloc.vec.Vec.from ((↑v : List Std.I64).concat x)
      (by simp only [List.length_concat]; omega)) := by
  unfold alloc.vec.Vec.push
  simp only
  have hcond : (decide ((↑v : List Std.I64).length + 1 ≤ U32.max) ||
      decide ((↑v : List Std.I64).length + 1 ≤ Usize.max)) = true := by
    have : decide ((↑v : List Std.I64).length + 1 ≤ Usize.max) = true := by
      rw [decide_eq_true_iff]; exact h
    rw [this]; simp
  rw [dif_pos hcond]

/-- One unfolding of the loop body, with an existential witness for the successor
index. -/
theorem body_eq (nums : Slice Std.I64) (n : Std.Usize) (ans : alloc.vec.Vec Std.I64)
    (i : Std.Usize) (hin : i.val < n.val) (hinL : i.val < nums.val.length)
    (hi0 : 0 ≤ (nums.val[i.val]!).val)
    (hi2 : (nums.val[i.val]!).val < 2 ^ 32)
    (hidx : (IScalar.hcast UScalarTy.Usize (nums.val[i.val]!)) < nums.length)
    (hans : (↑ans : List Std.I64).length + 1 ≤ Usize.max)
    (hbound : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    ∃ w : Std.Usize, w.val = i.val + 1 ∧
      build_array_loop.body nums n ans i =
        ok (ControlFlow.cont
          ((alloc.vec.Vec.from
            ((↑ans : List Std.I64).concat (nums.val[(nums.val[i.val]!).val.toNat]!))
            (by simp only [List.length_concat]; omega), w) :
            (alloc.vec.Vec Std.I64) × Std.Usize)) := by
  refine ⟨Std.Usize.ofNat (i.val + 1) hbound, rfl, ?_⟩
  have hinU : i < n := by show i.val < n.val; omega
  set L : List Std.I64 := (↑ans : List Std.I64).concat (nums.val[(nums.val[i.val]!).val.toNat]!) with hLdef
  have hL : L.length ≤ Usize.max := by
    rw [hLdef]; simp only [List.length_concat]; omega
  set V : alloc.vec.Vec Std.I64 := alloc.vec.Vec.from L hL with hVdef
  unfold build_array_loop.body
  rw [if_pos hinU]
  rw [show Slice.index_usize nums i = ok (nums.val[i.val]!) from index_usize_eq nums i hinL]
  show Bind.bind (ok (nums.val[i.val]!)) (fun i1 => do
      let idx ← lift (IScalar.hcast UScalarTy.Usize i1)
      let i2 ← nums.index_usize idx
      let ans1 ← ans.push i2
      let i3 ← i + 1#usize
      ok (ControlFlow.cont (ans1, i3))) = _
  rw [bind_tc_ok]
  show Bind.bind (ok (IScalar.hcast UScalarTy.Usize (nums.val[i.val]!))) (fun idx => do
      let i2 ← nums.index_usize idx
      let ans1 ← ans.push i2
      let i3 ← i + 1#usize
      ok (ControlFlow.cont (ans1, i3))) = _
  rw [bind_tc_ok]
  rw [show Slice.index_usize nums (IScalar.hcast UScalarTy.Usize (nums.val[i.val]!))
        = ok (nums.val[(IScalar.hcast UScalarTy.Usize (nums.val[i.val]!)).val]!)
      from index_usize_eq nums _ hidx]
  have hcv : (IScalar.hcast UScalarTy.Usize (nums.val[i.val]!)).val
      = (nums.val[i.val]!).val.toNat := cast_val _ hi0 hi2
  rw [hcv]
  show Bind.bind (ok (nums.val[(nums.val[i.val]!).val.toNat]!)) (fun i2 => do
      let ans1 ← ans.push i2
      let i3 ← i + 1#usize
      ok (ControlFlow.cont (ans1, i3))) = _
  rw [bind_tc_ok]
  have hlt : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have hc : UScalar.cMax UScalarTy.Usize < 2 ^ UScalarTy.Usize.numBits := by
      have h1 : UScalar.cMax UScalarTy.Usize + 1 = 2 ^ 32 := by rfl
      have h2 : (2:ℕ) ^ 32 ≤ 2 ^ System.Platform.numBits :=
        pow_le_pow_right₀ (by norm_num) (by rcases System.Platform.numBits_eq with h | h <;> omega)
      show UScalar.cMax UScalarTy.Usize < 2 ^ System.Platform.numBits
      omega
    omega
  have hi1 : (i + 1#usize : Result Std.Usize)
      = ok (Std.Usize.ofNat (i.val + 1) (by
          show i.val + 1 ≤ UScalar.cMax UScalarTy.Usize; omega)) := by
    show Aeneas.Std.UScalar.add i (Std.Usize.ofNat 1 (by
          show (1:ℕ) ≤ UScalar.cMax UScalarTy.Usize; omega)) = _
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    have hcb : UScalar.check_bounds UScalarTy.Usize (i.val + (1#usize : Std.Usize).val) = true := by
      unfold UScalar.check_bounds
      rw [decide_eq_true_iff]
      show i.val + 1 < 2 ^ System.Platform.numBits
      exact hlt
    rw [dif_pos hcb]
    rfl
  have hpush := push_ok ans (nums.val[(nums.val[i.val]!).val.toNat]!) hans
  rw [← hVdef] at hpush
  conv_lhs => rw [hpush]
  conv_lhs => rw [hi1]
  show Bind.bind (ok V) (fun ans1 => Bind.bind (ok (Std.Usize.ofNat (i.val + 1) (by
      show i.val + 1 ≤ UScalar.cMax UScalarTy.Usize; omega)))
      (fun i3 => ok (ControlFlow.cont (ans1, i3)))) = _
  rw [bind_tc_ok]
  rw [bind_tc_ok]

/-- Characterization of the loop by induction on the number of remaining iterations. -/
theorem build_array_loop_eq (nums : Slice Std.I64) (n : Std.Usize)
    (hnL : n.val ≤ nums.val.length)
    (hb0 : ∀ j : Nat, j < nums.val.length → 0 ≤ (nums.val[j]!).val)
    (hbnd : ∀ j : Nat, j < nums.val.length →
      (nums.val[j]!).val < (nums.val.length : Int))
    (hblen : nums.val.length ≤ 1000) :
    ∀ (m : Nat) (ans : alloc.vec.Vec Std.I64) (i : Std.Usize),
      n.val - i.val = m → i.val ≤ n.val → (↑ans : List Std.I64).length = i.val →
      ∃ v : alloc.vec.Vec Std.I64,
        build_array_loop nums n ans i = ok v ∧
        (↑v : List Std.I64) = (↑ans : List Std.I64) ++
          ((List.range n.val).drop i.val).map
            (fun k => nums.val[(nums.val[k]!).val.toNat]!) := by
  intro m
  induction m with
  | zero =>
    intro ans i hm hin hlen
    have hi_eq : i.val = n.val := by omega
    have hlt : ¬ i < n := by show ¬ i.val < n.val; omega
    have hdrop : (List.range n.val).drop i.val = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_range, hi_eq])
    refine ⟨ans, ?_, by rw [hdrop]; simp⟩
    have hbody : build_array_loop.body nums n ans i = ok (ControlFlow.done ans) := by
      unfold build_array_loop.body
      rw [if_neg hlt]
    show build_array_loop nums n ans i = ok ans
    unfold build_array_loop
    rw [loop_fix]
    dsimp only
    rw [hbody]
    rw [Std.pure_bind]
  | succ m ih =>
    intro ans i hm hin hlen
    have hi_lt : i.val < n.val := by omega
    have hinL : i.val < nums.val.length := lt_of_lt_of_le hi_lt hnL
    have hi0 : 0 ≤ (nums.val[i.val]!).val := hb0 i.val hinL
    have hival_lt : (nums.val[i.val]!).val < (nums.val.length : Int) := hbnd i.val hinL
    have hi2 : (nums.val[i.val]!).val < 2 ^ 32 := by
      have h1000 : (nums.val[i.val]!).val < (1000 : Int) := by omega
      omega
    have hidx : (IScalar.hcast UScalarTy.Usize (nums.val[i.val]!)) < nums.length := by
      show (IScalar.hcast UScalarTy.Usize (nums.val[i.val]!)).val < nums.val.length
      rw [cast_val _ hi0 hi2]
      omega
    have hcmax : (1000 : ℕ) ≤ UScalar.cMax UScalarTy.Usize := by
      have h2 : UScalar.cMax UScalarTy.Usize + 1 = 2 ^ 32 := by rfl
      omega
    have humax : (1000 : ℕ) ≤ Usize.max := by
      rw [Usize.max_def, Usize.numBits_def]
      show (1000 : ℕ) ≤ 2 ^ UScalarTy.Usize.numBits - 1
      have hbits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
      rw [hbits]
      have h32 : 32 ≤ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> omega
      calc (1000 : ℕ) ≤ 2 ^ 32 - 1 := by norm_num
        _ ≤ 2 ^ System.Platform.numBits - 1 := by
            apply Nat.sub_le_sub_right
            apply Nat.pow_le_pow_right (by norm_num) h32
    have hans : (↑ans : List Std.I64).length + 1 ≤ Usize.max := by omega
    have hbound : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize := by omega
    -- one step of the body
    obtain ⟨w, hw_eq, hbody⟩ := body_eq nums n ans i hi_lt hinL hi0 hi2 hidx hans hbound
    have hw_val : w.val = i.val + 1 := hw_eq
    have hw_le : w.val ≤ n.val := by omega
    have hm' : n.val - w.val = m := by omega
    -- the vector produced by this push
    set L : List Std.I64 := (↑ans : List Std.I64).concat (nums.val[(nums.val[i.val]!).val.toNat]!)
      with hLdef
    have hL : L.length ≤ Usize.max := by
      rw [hLdef]; simp only [List.length_concat]; omega
    set V : alloc.vec.Vec Std.I64 := alloc.vec.Vec.from L hL with hVdef
    have hlenV : (↑V : List Std.I64).length = w.val := by
      rw [hVdef, alloc.vec.Vec.from_val L hL, hLdef, List.length_concat, hw_val]
      omega
    obtain ⟨v, hv_eq, hv_eqlist⟩ := ih V w hm' hw_le hlenV
    refine ⟨v, ?_, ?_⟩
    · -- build_array_loop nums n ans i = ok v
      unfold build_array_loop
      rw [loop_fix]
      dsimp only
      rw [hbody]
      rw [Std.pure_bind]
      exact hv_eq
    · -- list equation
      rw [hv_eqlist]
      -- ↑V = ↑ans ++ [f i.val], and drop (i+1) rest
      have hVval : (↑V : List Std.I64) = (↑ans : List Std.I64) ++
          [nums.val[(nums.val[i.val]!).val.toNat]!] := by
        rw [hVdef, alloc.vec.Vec.from_val L hL, hLdef, List.concat_eq_append]
      rw [hVval]
      -- now combine the two lists
      have hi_lt_w : i.val < w.val := by omega
      have hdrop : ((List.range n.val).drop i.val).map
            (fun k => nums.val[(nums.val[k]!).val.toNat]!)
          = nums.val[(nums.val[i.val]!).val.toNat]! ::
            ((List.range n.val).drop w.val).map
              (fun k => nums.val[(nums.val[k]!).val.toNat]!) := by
        have hrange : i.val < (List.range n.val).length := by
          rw [List.length_range]; omega
        rw [List.drop_eq_getElem_cons hrange]
        simp only [List.map_cons]
        congr 1
        · rw [List.getElem_range]
        · rw [hw_val]
      rw [hdrop, List.append_assoc, List.singleton_append]

end Aegis.BuildArray

end -- Aegis.BuildArray.Loop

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
    have hblen : nums.val.length ≤ 1000 := hnums_le
    have heq := Aegis.BuildArray.build_array_loop_eq nums (Slice.len nums)
      (by rfl)
      (fun j hj => (hnums_bounds j hj).1)
      (fun j hj => (hnums_bounds j hj).2) hblen
    obtain ⟨v, hv_eq, hv_eqlist⟩ := heq (Slice.len nums).val (alloc.vec.Vec.new I64)
      0#usize rfl (by simp) (by simp)
    refine ⟨v, ?_, ?_, ?_⟩
    · -- build_array nums = ok v
      show Aegis.BuildArray.build_array nums = ok v
      unfold Aegis.BuildArray.build_array
      exact hv_eq
    · -- length
      show v.val.length = nums.val.length
      have hlen : (↑v : List I64).length = nums.val.length := by
        rw [hv_eqlist]
        simp
      simpa using hlen
    · -- per-index
      intro i hi
      show (v.val[i]!).val = (nums.val[(nums.val[i]!).val.toNat]!).val
      have hi_range : i < (Slice.len nums).val := by exact hi
      have hval : (↑v : List I64)[i]!
          = (nums.val[(nums.val[i]!).val.toNat]!) := by
        rw [hv_eqlist]
        have hdrop0 : (List.drop ((↑(0#usize) : Std.Usize) : Nat) (List.range (Slice.len nums).val))
            = List.range (Slice.len nums).val := by simp
        have hib : i < (List.range (Slice.len nums).val).length := by
          simp only [List.length_range]; exact hi
        rw [List.getElem!_eq_getElem?_getD]
        have hlen0 : (↑(alloc.vec.Vec.new I64) : List I64).length = 0 := by simp
        rw [List.getElem?_append_right (l₁ := (↑(alloc.vec.Vec.new I64) : List I64))
            (by rw [hlen0]; exact Nat.zero_le i)]
        rw [hlen0, Nat.sub_zero, hdrop0]
        have hlenmap : (List.map (fun k => (nums.val[(nums.val[k]!).val.toNat]!))
            (List.range (Slice.len nums).val)).length = (Slice.len nums).val := by
          simp
        have hib2 : i < (List.map (fun k => (nums.val[(nums.val[k]!).val.toNat]!))
            (List.range (Slice.len nums).val)).length := by rw [hlenmap]; exact hi
        rw [List.getElem?_eq_getElem hib2, List.getElem_map, List.getElem_range]
        rfl
      exact congrArg _ hval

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
