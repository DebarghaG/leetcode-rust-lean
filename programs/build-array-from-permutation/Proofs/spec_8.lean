import Aegis.BuildArray.Code.Funs

/-
Proof of `spec_8` (build-array-from-permutation).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BuildArray.Helpers

set_option maxHeartbeats 1000000

/-!
Helper lemmas for characterizing `Aegis.BuildArray.build_array`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.BuildArray

example (nums : Slice I64) (n : Usize) (ans : alloc.vec.Vec I64) (i : Usize) :
    build_array_loop nums n ans i =
      Aeneas.Std.loop (fun (p : alloc.vec.Vec I64 × Usize) => build_array_loop.body nums n p.1 p.2) (ans, i) := by
  rfl

/-- The monotone step function whose fixpoint is `build_array_loop`. -/
def build_array_step (nums : Slice I64) (n : Usize) :
    (alloc.vec.Vec I64 × Usize → Result (alloc.vec.Vec I64)) →
    alloc.vec.Vec I64 × Usize → Result (alloc.vec.Vec I64) :=
  fun f x =>
    do let r ← build_array_loop.body nums n x.1 x.2
       match r with
         | cont x => f x
         | done x => ok x

theorem build_array_step_monotone (nums : Slice I64) (n : Usize) :
    Lean.Order.monotone (build_array_step nums n) := by
  intro f g hfg x
  unfold build_array_step
  refine Lean.Order.MonoBind.bind_mono_right
    (a := build_array_loop.body nums n x.1 x.2)
    (f₁ := fun r => match r with | cont p => f p | done p => ok p)
    (f₂ := fun r => match r with | cont p => g p | done p => ok p) ?_
  intro cf
  cases cf with
  | cont p => exact hfg p
  | done p => rfl

theorem loop_unfold (nums : Slice I64) (n : Usize) (ans : alloc.vec.Vec I64) (i : Usize) :
    build_array_loop nums n ans i =
      (do let r ← build_array_loop.body nums n ans i
          match r with
            | cont p => build_array_loop nums n p.1 p.2
            | done p => ok p) := by
  conv_lhs => rw [show build_array_loop nums n ans i =
      Aeneas.Std.loop (fun (p : alloc.vec.Vec I64 × Usize) => build_array_loop.body nums n p.1 p.2) (ans, i) from rfl]
  unfold Aeneas.Std.loop
  dsimp only
  congr 1
  funext r
  cases r with
  | cont p => rfl
  | done p => rfl

theorem hcast_toNat (v : I64) (hv0 : 0 ≤ v.val) (hvl : v.val < 2 ^ UScalarTy.Usize.numBits) :
    ((IScalar.hcast UScalarTy.Usize v : Std.UScalar UScalarTy.Usize) : Nat) = v.val.toNat := by
  show (BitVec.signExtend UScalarTy.Usize.numBits v.bv).toNat = v.val.toNat
  rw [BitVec.signExtend, BitVec.toNat_ofInt]
  show ((v.val : ℤ) % ((2 ^ UScalarTy.Usize.numBits : ℕ) : ℤ)).toNat = (v.val : ℤ).toNat
  have h1 : (v.val : ℤ) % ((2 ^ UScalarTy.Usize.numBits : ℕ) : ℤ) = (v.val : ℤ) := by
    apply Int.emod_eq_of_lt
    · exact hv0
    · exact_mod_cast hvl
  rw [h1]

theorem index_usize_eq_ok (nums : Slice I64) (i : Usize) (h : (i:Nat) < nums.val.length) :
    Slice.index_usize nums i = ok (nums.val[(i:Nat)]) := by
  have hm : nums[i]? = some (nums.val[(i:Nat)]) := by
    show (nums.val)[(i:Nat)]? = some (nums.val[(i:Nat)])
    rw [List.getElem?_eq_getElem h]
  simp only [Slice.index_usize, hm]

theorem numBits_ge_nat : (1000 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem numBits_ge_int : (1000 : ℤ) < 2 ^ (UScalarTy.Usize.numBits : ℕ) := by
  have := numBits_ge_nat
  exact_mod_cast this

theorem val_lt_numBits (v : I64) (hv0 : 0 ≤ v.val) (hvl : v.val < 1000) :
    v.val < 2 ^ (UScalarTy.Usize.numBits : ℕ) := by
  have h := numBits_ge_int
  omega

theorem add_one_ok (i : Usize) (hi : (i:Nat) < 1000) :
    (i + 1#usize : Std.Result (Std.UScalar UScalarTy.Usize)) =
      ok (UScalar.ofNatCore ((i:Nat)+1) (by
        have := numBits_ge_nat; omega)) := by
  show UScalar.add i (1#usize) = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption
  have hone : ((1#usize : Std.UScalar UScalarTy.Usize) : Nat) = 1 :=
    UScalar.ofNatCore_val_eq _
  have hcb : UScalar.check_bounds UScalarTy.Usize ((i:Nat)+1) = true := by
    rw [UScalar.check_bounds, decide_eq_true_eq]; have h := numBits_ge_nat; omega
  simp only [hone, hcb, _root_.dite_true]

/-- The value pushed onto `ans` at loop index `j` (as a Nat). -/
def pushVal (nums : Slice I64) (j : Nat) : I64 :=
  nums.val[(IScalar.hcast UScalarTy.Usize (nums.val[(j:Nat)]!)).val]!

/-- The underlying list of a `from` is the original list. -/
theorem from_val (l : List I64) (h) : (alloc.vec.Vec.from l h).val = l := by
  show (Slice.from l h).val = l
  show (Data.ListN.ListN.fromList l).toList = l
  exact Data.ListN.ListN.from_to_inverse

/-- If `push` succeeds, the resulting vec's list is the concatenation. -/
theorem push_val (v : alloc.vec.Vec I64) (x : I64) (r : alloc.vec.Vec I64)
    (hr : alloc.vec.Vec.push v x = ok r) :
    r.val = (v.val).concat x := by
  unfold alloc.vec.Vec.push at hr
  by_cases hc : (decide ((v.val).length + 1 ≤ U32.max) || decide ((v.val).length + 1 ≤ Usize.max)) = true
  · simp only [hc, _root_.dite_true] at hr
    -- hr : ok (from (...)) = ok r
    have hinj := (Data.Coinductive.ret_inj).mp (by unfold Result at hr; exact hr.symm)
    -- hinj : r = from (concat) hproof
    rw [hinj, from_val]
  · simp only [hc] at hr
    exact absurd hr.symm (by simp)

/-- `push` always succeeds (the length bound is satisfiable), given a length bound. -/
theorem push_eq_ok (v : alloc.vec.Vec I64) (x : I64) (hlen : (v.val).length + 1 ≤ 1000) :
    alloc.vec.Vec.push v x =
      ok (alloc.vec.Vec.from ((v.val).concat x) (by
        have hbd := numBits_ge_nat
        have hmax : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
          rw [Usize.max_def, Usize.numBits_eq]; rfl
        simp only [List.length_concat]
        rw [hmax]; omega)) := by
  have hc : (decide (((v.val).length + 1 : Nat) ≤ U32.max) || decide (((v.val).length + 1 : Nat) ≤ Usize.max)) = true := by
    have hbd := numBits_ge_nat
    have hmax : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
      rw [Usize.max_def, Usize.numBits_eq]; rfl
    have hgoal : (v.val).length + 1 ≤ Usize.max := by
      rw [hmax]; omega
    rw [Bool.or_eq_true]
    right
    rw [decide_eq_true_eq]
    exact hgoal
  unfold alloc.vec.Vec.push
  show (let nlen := ((v.val).length + 1 : Nat);
      if h : (decide (nlen ≤ U32.max) || decide (nlen ≤ Usize.max)) = true then
        ok (alloc.vec.Vec.from ((v.val).concat x) _)
      else fail maximumSizeExceeded) = _
  simp only []
  split
  · rfl
  · rename_i hbad; exact absurd hc hbad

/-- One iteration of the loop, when `i < n` and the relevant indices are in bounds. -/
theorem step (nums : Slice I64) (n : Usize) (ans : alloc.vec.Vec I64) (i : Usize)
    (hi : i < n)
    (h1 : (i:Nat) < nums.val.length)
    (hidx : ((IScalar.hcast UScalarTy.Usize (nums.val[(i:Nat)]) : Std.UScalar UScalarTy.Usize) : Nat) < nums.val.length)
    (hlen : (ans.val).length + 1 ≤ 1000)
    (hc : ((i:Nat)+1) < 2 ^ UScalarTy.Usize.numBits) :
    build_array_loop.body nums n ans i =
      ok (cont ((alloc.vec.Vec.from ((ans.val).concat
        (nums.val[((IScalar.hcast UScalarTy.Usize (nums.val[(i:Nat)]) : Std.UScalar UScalarTy.Usize) : Nat)])) (by
          have hbd := numBits_ge_nat
          have hmax : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
            rw [Usize.max_def, Usize.numBits_eq]; rfl
          simp only [List.length_concat]
          rw [hmax]; omega)),
        UScalar.ofNatCore ((i:Nat)+1) hc)) := by
  simp only [build_array_loop.body]
  rw [if_pos hi]
  simp only [bind_ok, lift]
  rw [index_usize_eq_ok nums i h1]
  simp only [bind_ok]
  rw [index_usize_eq_ok nums _ hidx]
  simp only [bind_ok]
  rw [push_eq_ok ans _ hlen]
  simp only [bind_ok]
  have hadd : (UScalar.add i (1#usize) : Result (Std.UScalar UScalarTy.Usize)) =
      ok (UScalar.ofNatCore ((i:Nat)+1) hc) := by
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption
    have hone : ((1#usize : Std.UScalar UScalarTy.Usize) : Nat) = 1 :=
      UScalar.ofNatCore_val_eq _
    have hcb : UScalar.check_bounds UScalarTy.Usize ((i:Nat)+1) = true := by
      rw [UScalar.check_bounds, decide_eq_true_eq]; exact hc
    simp only [hone, hcb, _root_.dite_true]
  rw [show (i + 1#usize : Result (Std.UScalar UScalarTy.Usize)) = UScalar.add i (1#usize) from rfl, hadd]
  simp only [bind_ok]

/-- Characterization of the loop result as a concatenation of pushed values. -/
theorem charspec (nums : Slice I64) (n : Usize) (hn : (n:Nat) = nums.val.length)
    (hlen_n : nums.val.length ≤ 1000)
    (k : Nat) (ans : alloc.vec.Vec I64) (i : Usize)
    (hin : (i:Nat) + k = (n:Nat))
    (hlen : (ans.val).length + k ≤ 1000)
    (hb : ∀ j : Nat, (i:Nat) ≤ j → j < (i:Nat) + k →
      0 ≤ (nums.val[j]!).val ∧ (nums.val[j]!).val < nums.val.length) :
    ∀ r : alloc.vec.Vec I64,
      build_array_loop nums n ans i = ok r →
        r.val = (ans.val) ++ (List.ofFn (fun t : Fin k => pushVal nums ((i:Nat) + t))) := by
  induction k generalizing ans i with
  | zero =>
    intro r hloop
    have hi_eq : (i:Nat) = (n:Nat) := by omega
    rw [loop_unfold] at hloop
    have hilt : ¬ (i < n) := by
      intro h; have : (i:Nat) < (n:Nat) := h; omega
    simp only [build_array_loop.body] at hloop
    rw [if_neg hilt] at hloop
    simp only [bind_ok] at hloop
    have hinj := (Data.Coinductive.ret_inj).mp (by unfold Result at hloop; exact hloop)
    rw [hinj, List.ofFn_zero, List.append_nil]
  | succ k ih =>
    intro r hloop
    have hi_lt_n : (i:Nat) < (n:Nat) := by omega
    have hi_lt_len : (i:Nat) < nums.val.length := by rw [← hn]; exact hi_lt_n
    have hbi := hb (i:Nat) (le_refl _) (by omega)
    have heq : nums.val[(i:Nat)] = nums.val[(i:Nat)]! := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt_len]
      rfl
    have hidx_lt : ((IScalar.hcast UScalarTy.Usize (nums.val[(i:Nat)]) : Std.UScalar UScalarTy.Usize) : Nat) < nums.val.length := by
      have h0 : 0 ≤ (nums.val[(i:Nat)]).val := by rw [heq]; exact hbi.1
      have h1 : (nums.val[(i:Nat)]).val < nums.val.length := by rw [heq]; exact hbi.2
      have h1' : (nums.val[(i:Nat)]).val < 1000 := by have := hlen_n; omega
      have := val_lt_numBits _ h0 h1'
      rw [hcast_toNat _ h0 this]
      omega
    have hlen1 : (ans.val).length + 1 ≤ 1000 := by omega
    have hc : ((i:Nat)+1) < 2 ^ UScalarTy.Usize.numBits := by
      have := numBits_ge_nat; omega
    rw [loop_unfold] at hloop
    have hstep := step nums n ans i hi_lt_n hi_lt_len hidx_lt hlen1 hc
    rw [hstep] at hloop
    simp only [bind_ok] at hloop
    set val := nums.val[((IScalar.hcast UScalarTy.Usize (nums.val[(i:Nat)]) : Std.UScalar UScalarTy.Usize) : Nat)] with hvaldef
    set newAns : alloc.vec.Vec I64 := alloc.vec.Vec.from ((ans.val).concat val) (by
      have hbd := numBits_ge_nat
      have hmax : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
        rw [Usize.max_def, Usize.numBits_eq]; rfl
      simp only [List.length_concat]
      rw [hmax]; omega) with hnewAns
    set newIndex : Usize := UScalar.ofNatCore ((i:Nat)+1) hc with hnewIndex
    have hidxval : (newIndex:Nat) = (i:Nat) + 1 := UScalar.ofNatCore_val_eq _
    have hnewAns_len : (newAns.val).length = (ans.val).length + 1 := by
      rw [hnewAns, from_val, List.length_concat]
    have hb' : ∀ j : Nat, (newIndex:Nat) ≤ j → j < (newIndex:Nat) + k →
        0 ≤ (nums.val[j]!).val ∧ (nums.val[j]!).val < nums.val.length := by
      intro j hj1 hj2
      apply hb
      · omega
      · omega
    have hloop' : build_array_loop nums n newAns newIndex = ok r := hloop
    have hIH := ih newAns newIndex (by omega) (by rw [hnewAns_len]; omega) hb' r hloop'
    rw [hnewAns, from_val] at hIH
    rw [hIH]
    -- LHS: (ans.concat val).concat (ofFn tail) ; RHS: ans ++ ofFn (full)
    show (ans.val).concat val ++ List.ofFn (fun t : Fin k => pushVal nums ((newIndex:Nat) + t))
        = ans.val ++ List.ofFn (fun t : Fin (k+1) => pushVal nums ((i:Nat) + t))
    rw [List.concat_eq_append, List.append_assoc]
    have htail : List.ofFn (fun t : Fin k => pushVal nums ((newIndex:Nat) + t))
        = List.ofFn (fun i_1 : Fin k => pushVal nums ((i:Nat) + i_1.succ)) := by
      apply List.ext_getElem (by simp)
      intro m h1 h2
      simp only [List.getElem_ofFn]
      show pushVal nums ((newIndex:Nat) + m) = pushVal nums ((i:Nat) + m.succ)
      rw [hidxval]; congr 1; omega
    have hhead : val = pushVal nums ((i:Nat) + (0 : Fin (k+1))) := by
      simp only [Fin.val_zero, Nat.add_zero]
      rw [hvaldef, pushVal, ← heq]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]
      rfl
    rw [htail, List.ofFn_succ, hhead, List.cons_append, List.nil_append]

end Aegis.BuildArray

end -- Aegis.BuildArray.Helpers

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
    intro r hbuild hperm i hi
    have hbuildl : Aegis.BuildArray.build_array_loop nums (Slice.len nums)
        (alloc.vec.Vec.new I64) 0#usize = ok r := hbuild
    have hn : ((Slice.len nums : Usize) : Nat) = nums.val.length := rfl
    have hnewlen : (alloc.vec.Vec.new I64).val.length = 0 := rfl
    have hin : ((0#usize : Usize):Nat) + nums.val.length = ((Slice.len nums : Usize):Nat) := by
      simp [hn]
    have hlen : (alloc.vec.Vec.new I64).val.length + nums.val.length ≤ 1000 := by
      rw [hnewlen]; omega
    have hcharspec := Aegis.BuildArray.charspec nums (Slice.len nums) hn hnums_le
      (nums.val.length) (alloc.vec.Vec.new I64) 0#usize hin hlen
      (fun j hj0 hj1 => hnums_bounds j (by omega)) r hbuildl
    have hval : (r.val[i]!).val = (i : Int) := by
      have hre : r.val = List.ofFn (fun t : Fin (nums.val.length) =>
          Aegis.BuildArray.pushVal nums (((0#usize : Usize):Nat) + t)) := by
        rw [hcharspec]; rfl
      rw [hre]
      have hofFn : (List.ofFn (fun t : Fin (nums.val.length) =>
          Aegis.BuildArray.pushVal nums (((0#usize : Usize):Nat) + t)))[i]!
          = Aegis.BuildArray.pushVal nums (((0#usize : Usize):Nat) + i) := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_ofFn]
        simp only [hi, _root_.dite_true]
        rfl
      rw [hofFn, Aegis.BuildArray.pushVal]
      have hbnd := hnums_bounds i hi
      have h0 : 0 ≤ (nums.val[i]!).val := hbnd.1
      have h1 : (nums.val[i]!).val < nums.val.length := by exact_mod_cast hbnd.2
      have h1' : (nums.val[i]!).val < 1000 := by omega
      have hnumbits : (nums.val[i]!).val < 2 ^ UScalarTy.Usize.numBits :=
        Aegis.BuildArray.val_lt_numBits _ h0 h1'
      have hcast := Aegis.BuildArray.hcast_toNat (nums.val[i]!) h0 hnumbits
      have hidx : ((IScalar.hcast UScalarTy.Usize (nums.val[(i:Nat)]!) :
          Std.UScalar UScalarTy.Usize) : Nat) = (nums.val[(i:Nat)]!).val.toNat := hcast
      rw [show (((0#usize : Usize):Nat) + i : Nat) = i from by simp]
      rw [hidx, hperm i hi]
    exact hval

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
