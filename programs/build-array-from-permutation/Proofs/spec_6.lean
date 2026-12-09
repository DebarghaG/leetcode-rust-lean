import Aegis.BuildArray.Code.Funs

/-
Proof of `spec_6` (build-array-from-permutation).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BuildArray.Characterization

/-!
# Characterization of `Aegis.BuildArray.build_array`
-/

open Aeneas Aeneas.Std Result
open Aegis.BuildArray

namespace Aegis.BuildArray.Characterization

set_option maxHeartbeats 1000000

/-- Value of `index_usize` at an in-bounds index. -/
theorem index_usize_ok {α : Type} [Inhabited α] (v : Aeneas.Std.Slice α)
    (i : Aeneas.Std.Usize) (h : i.val < v.val.length) :
    v.index_usize i = Aeneas.Std.Result.ok (v.val[i.val]!) := by
  unfold Aeneas.Std.Slice.index_usize
  have hq : v.val[i.val]? = some (v.val[i.val]!) := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  have hv : v[i]? = some (v.val[i.val]!) := by
    rw [show v[i]? = v.val[i.val]? from rfl, hq]
  rw [hv]

/-- Width of `Usize` on this platform. -/
theorem usize_numBits : Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl

/-- The platform has at least 16 bits. -/
theorem sixteen_le_numBits : (16 : Nat) ≤ System.Platform.numBits :=
  System.Platform.sixteen_le_numBits

/-- `2 ^ numBits` is larger than 1000. -/
theorem thousand_lt_two_pow_numBits : (1000 : Nat) < 2 ^ System.Platform.numBits := by
  have h16 : (16 : Nat) ≤ System.Platform.numBits := System.Platform.sixteen_le_numBits
  have hpow : (2 : Nat) ^ 16 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by norm_num) h16
  have h65536 : (2 : Nat) ^ 16 = 65536 := by norm_num
  omega

/-- `Usize.max` equals `2 ^ numBits - 1`. -/
theorem Usize_max_eq : Aeneas.Std.Usize.max = 2 ^ Aeneas.Std.Usize.numBits - 1 := by
  norm_num [Aeneas.Std.Usize.max]

/-- The maximum index value is at least 1000. -/
theorem thousand_le_Usize_max : (1000 : Nat) ≤ Aeneas.Std.Usize.max := by
  rw [Usize_max_eq, Usize.numBits_def, show Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits from rfl]
  have h16 : (16 : Nat) ≤ System.Platform.numBits := System.Platform.sixteen_le_numBits
  calc (1000 : Nat) ≤ 2 ^ 16 - 1 := by norm_num
    _ ≤ 2 ^ System.Platform.numBits - 1 := by
        have : (2 : Nat) ^ 16 ≤ 2 ^ System.Platform.numBits :=
          Nat.pow_le_pow_right (by norm_num) h16
        omega

/-- Value of `hcast` from I64 to Usize for a nonnegative small index. -/
theorem hcast_val (i1 : Std.I64) (h0 : 0 ≤ i1.val) (hlt : i1.val < 2 ^ System.Platform.numBits) :
    (IScalar.hcast Std.UScalarTy.Usize i1 : Std.Usize).val = i1.val.toNat := by
  have hmsb : i1.bv.msb = false := by
    rw [← BitVec.zero_sle_iff_msb_eq_false, BitVec.sle_iff_toInt_le]
    simpa using h0
  unfold Aeneas.Std.IScalar.hcast
  show ((i1.bv).signExtend System.Platform.numBits).toNat = i1.val.toNat
  rw [BitVec.toNat_signExtend, if_neg (by simp [hmsb]), add_zero,
    BitVec.toNat_setWidth]
  -- i1.val = i1.bv.toInt = i1.bv.toNat (since msb = false)
  have hval : i1.bv.toInt = i1.bv.toNat :=
    BitVec.toInt_eq_toNat_of_msb hmsb
  have hlt' : i1.bv.toNat < 2 ^ System.Platform.numBits := by
    have : (i1.bv.toNat : Int) = i1.val := by
      show (i1.bv.toNat : Int) = i1.bv.toInt; rw [hval]
    have hlt2 : (i1.bv.toNat : Int) < 2 ^ System.Platform.numBits := by
      rw [this]; exact hlt
    exact_mod_cast hlt2
  show i1.bv.toNat % 2 ^ System.Platform.numBits = i1.val.toNat
  have hval2 : i1.val = i1.bv.toNat := by
    show i1.bv.toInt = i1.bv.toNat; exact hval
  rw [hval2]
  exact Nat.mod_eq_of_lt hlt'

/-- Value of `i + 1#usize` when `i.val + 1 < 2 ^ numBits`. -/
theorem usize_add_one (i : Std.Usize) (hlt : i.val + 1 < 2 ^ System.Platform.numBits) :
    (i + 1#usize : Result Std.Usize) = ok ⟨i.val + 1, by
      show i.val + 1 < 2 ^ UScalarTy.Usize.numBits
      rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl]; exact hlt⟩ := by
  show UScalar.add i (1#usize) = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  show ofOption (if h : UScalar.check_bounds UScalarTy.Usize (↑i + ↑1#usize) = true then
      some (UScalar.ofNatCore (↑i + ↑1#usize) ⋯) else none) Error.integerOverflow = _
  have hcond : UScalar.check_bounds UScalarTy.Usize (↑i + ↑1#usize) = true := by
    unfold UScalar.check_bounds
    rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl, decide_eq_true_eq]
    show i.val + 1 < 2 ^ System.Platform.numBits
    exact hlt
  rw [dif_pos hcond]
  show (ok (UScalar.ofNatCore (↑i + ↑1#usize) ⋯) : Result Std.Usize) = _
  unfold UScalar.ofNatCore
  rfl

/-- Value of `Vec.push` on an in-bounds vector. -/
theorem vec_push_value {α : Type} (v : alloc.vec.Vec α) (x : α)
    (h : (v.val.length + 1 ≤ Usize.max)) :
    (v.push x : Result (alloc.vec.Vec α)) =
      ok (alloc.vec.Vec.from (v.val.concat x) (by
        show (v.val.concat x).length ≤ Usize.max
        rw [List.length_concat]; exact h)) := by
  unfold alloc.vec.Vec.push
  simp only []
  rw [dif_pos (by
    rw [Bool.or_eq_true]
    right
    rw [decide_eq_true_eq]; exact h)]

/-- One unfolding step of the loop. -/
theorem build_array_loop_step (nums : Slice Std.I64) (n : Std.Usize)
    (ans : alloc.vec.Vec Std.I64) (i : Std.Usize) :
    Aegis.BuildArray.build_array_loop nums n ans i =
      (do let r ← build_array_loop.body nums n ans i
          match r with
            | ControlFlow.cont x => Aegis.BuildArray.build_array_loop nums n x.1 x.2
            | ControlFlow.done x => ok x) := by
  conv_lhs =>
    rw [show Aegis.BuildArray.build_array_loop nums n ans i
        = Aeneas.Std.loop (fun p => build_array_loop.body nums n p.1 p.2) (ans, i) from rfl]
  rw [Aeneas.Std.loop]
  conv_rhs => unfold Aegis.BuildArray.build_array_loop
  congr 1
  funext r
  cases r with
  | cont p => rfl
  | done x => rfl

/-- Body reduction when the index is in bounds. -/
theorem build_array_loop_body_lt (nums : Slice Std.I64) (n : Std.Usize)
    (ans : alloc.vec.Vec Std.I64) (i : Std.Usize) (hi : i.val < n.val)
    (hn : n.val ≤ nums.val.length)
    (hb : ∀ k : Nat, k < nums.val.length → 0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < nums.val.length)
    (hlen : nums.val.length ≤ 1000)
    (hans : ans.val.length + 1 ≤ Usize.max) :
    build_array_loop.body nums n ans i =
      ok (ControlFlow.cont
        (alloc.vec.Vec.from (ans.val.concat
            (nums.val[(nums.val[i.val]!).val.toNat]!) ) (by
              show (ans.val.concat _).length ≤ Usize.max
              rw [List.length_concat]; omega),
          ⟨i.val + 1, by
            show i.val + 1 < 2 ^ UScalarTy.Usize.numBits
            rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl]
            have h1 : i.val < nums.val.length := lt_of_lt_of_le hi hn
            have h2 : nums.val.length ≤ 1000 := hlen
            have hbig := thousand_lt_two_pow_numBits
            omega⟩)) := by
  unfold build_array_loop.body
  rw [if_pos (by rw [UScalar.lt_equiv]; exact hi)]
  have hi_len : i.val < nums.val.length := lt_of_lt_of_le hi hn
  have hi1 : nums.index_usize i = ok (nums.val[i.val]!) := index_usize_ok nums i hi_len
  have hb_i := hb i.val hi_len
  have hidx : (IScalar.hcast Std.UScalarTy.Usize (nums.val[i.val]!) : Std.Usize).val
      = (nums.val[i.val]!).val.toNat := by
    refine hcast_val _ hb_i.1 ?_
    have h1 : (nums.val[i.val]!).val < nums.val.length := by exact_mod_cast hb_i.2
    have h2 : nums.val.length ≤ 1000 := hlen
    have hbig : (1000 : Int) < 2 ^ System.Platform.numBits := by
      have := thousand_lt_two_pow_numBits
      exact_mod_cast this
    have h2' : (nums.val.length : Int) ≤ 1000 := by exact_mod_cast h2
    omega
  have hidx_len : (IScalar.hcast Std.UScalarTy.Usize (nums.val[i.val]!) : Std.Usize).val
      < nums.val.length := by
        rw [hidx]; have := hb_i.2; omega
  have hidx_usize : nums.index_usize (IScalar.hcast Std.UScalarTy.Usize (nums.val[i.val]!))
      = ok (nums.val[(IScalar.hcast Std.UScalarTy.Usize (nums.val[i.val]!) : Std.Usize).val]!) :=
    index_usize_ok _ _ hidx_len
  rw [hi1]
  simp only [bind_ok, lift]
  rw [hidx_usize]
  simp only [bind_ok]
  have hpush : ans.push (nums.val[(IScalar.hcast Std.UScalarTy.Usize (nums.val[i.val]!) : Std.Usize).val]!)
      = ok (alloc.vec.Vec.from (ans.val.concat
          (nums.val[(IScalar.hcast Std.UScalarTy.Usize (nums.val[i.val]!) : Std.Usize).val]!)) (by
        show (ans.val.concat _).length ≤ Usize.max
        rw [List.length_concat]; exact hans)) := by
    exact vec_push_value _ _ hans
  have hsucc : (i + 1#usize : Result Std.Usize) = ok ⟨i.val + 1, by
      show i.val + 1 < 2 ^ UScalarTy.Usize.numBits
      rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl]
      have h1 : i.val < nums.val.length := lt_of_lt_of_le hi hn
      have h2 : nums.val.length ≤ 1000 := hlen
      have hbig := thousand_lt_two_pow_numBits
      omega⟩ := by
    apply usize_add_one
    have h1 : i.val < nums.val.length := lt_of_lt_of_le hi hn
    have h2 : nums.val.length ≤ 1000 := hlen
    have hbig := thousand_lt_two_pow_numBits
    omega
  rw [hpush, hsucc]
  simp only [bind_ok]
  congr 1
  congr 1
  rw [hidx]

/-- Body reduction when the index is out of bounds. -/
theorem build_array_loop_body_ge (nums : Slice Std.I64) (n : Std.Usize)
    (ans : alloc.vec.Vec Std.I64) (i : Std.Usize) (h : ¬ i.val < n.val) :
    build_array_loop.body nums n ans i = ok (ControlFlow.done ans) := by
  unfold build_array_loop.body
  rw [if_neg (by rw [UScalar.lt_equiv]; exact h)]

/-- Value pushed at index `k`. -/
def pushVal (nums : Slice Std.I64) (k : Nat) : Std.I64 :=
  nums.val[(nums.val[k]!).val.toNat]!

/-- Full-loop characterization: the result list is the initial list extended by the
    values pushed at indices `i, i+1, ..., i+m-1`. -/
theorem build_array_loop_char (nums : Slice Std.I64) (n : Std.Usize)
    (hn : n.val ≤ nums.val.length)
    (hb : ∀ k : Nat, k < nums.val.length → 0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < nums.val.length)
    (hlen : nums.val.length ≤ 1000) :
    ∀ (m : Nat) (ans : alloc.vec.Vec Std.I64) (i : Std.Usize),
      i.val + m = n.val → ans.val.length + m ≤ Usize.max →
      build_array_loop nums n ans i = ok r →
      r.val = ans.val ++ List.ofFn (fun j : Fin m => pushVal nums (i.val + j.val)) := by
  intro m
  induction m with
  | zero =>
    intro ans i hinit _ hloop
    -- i.val = n.val, so loop terminates immediately.
    have hieq : i.val = n.val := by omega
    rw [build_array_loop_step] at hloop
    have hge : ¬ i.val < n.val := by omega
    rw [build_array_loop_body_ge nums n ans i hge] at hloop
    simp only [bind_ok] at hloop
    have har : ans = r := ok_injective hloop
    rw [← har]
    simp
  | succ m ih =>
    intro ans i hinit hlen_lo hloop
    -- i.val < n.val since i.val + (m+1) = n.val.
    have hi : i.val < n.val := by omega
    have hi_len : i.val < nums.val.length := lt_of_lt_of_le hi hn
    -- Reduce one step.
    have hans : ans.val.length + 1 ≤ Usize.max := by omega
    rw [build_array_loop_step,
      build_array_loop_body_lt nums n ans i hi hn hb hlen hans] at hloop
    simp only [bind_ok] at hloop
    -- New index after the step.
    set i' : Std.Usize := ⟨i.val + 1, by
        show i.val + 1 < 2 ^ UScalarTy.Usize.numBits
        rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl]
        have h1 : i.val < nums.val.length := lt_of_lt_of_le hi hn
        have h2 : nums.val.length ≤ 1000 := hlen
        have hbig := thousand_lt_two_pow_numBits
        omega⟩ with hi'
    have hi'_val : i'.val = i.val + 1 := rfl
    -- Name the pushed vector with its own proof term (proof-irrelevant from hloop's).
    set V : alloc.vec.Vec Std.I64 :=
      alloc.vec.Vec.from (ans.val.concat (pushVal nums i.val))
        (by show (ans.val.concat _).length ≤ Usize.max
            rw [List.length_concat]; exact hans) with hV
    have hVval : V.val = ans.val.concat (pushVal nums i.val) := by
      rw [hV, alloc.vec.Vec.from_val]
    have hVlen : V.val.length = ans.val.length + 1 := by
      rw [hVval, List.length_concat]
    have hrec := ih V i' (by rw [hi'_val]; omega) (by
        rw [hVlen]; omega) hloop
    rw [hrec]
    -- Goal: V.val ++ ofFn (Fin m, pushVal (i'+j)) = ans.val ++ ofFn (Fin (m+1), pushVal (i+j))
    rw [hVval, List.concat_eq_append, List.append_assoc]
    congr 1
    -- [pushVal i] ++ ofFn over Fin m = ofFn over Fin (m+1)
    rw [List.ofFn_succ, List.cons_append]
    have hfun : (fun j : Fin m => pushVal nums (i'.val + j.val))
        = fun j : Fin m => pushVal nums (i.val + j.succ.val) := by
      funext j
      show pushVal nums (i'.val + j.val) = pushVal nums (i.val + j.succ.val)
      rw [hi'_val, Fin.val_succ]
      congr 1
      omega
    have hbody : (List.ofFn fun j : Fin m => pushVal nums (i'.val + j.val))
        = List.ofFn fun j : Fin m => pushVal nums (i.val + j.succ.val) := congrArg _ hfun
    rw [hbody]
    simp

/-- Characterization of `build_array` on a well-formed permutation input. -/
theorem build_array_char (nums : Slice Std.I64)
    (hn : nums.val.length ≤ Usize.max)
    (hb : ∀ k : Nat, k < nums.val.length →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < nums.val.length)
    (hlen : nums.val.length ≤ 1000) :
    ∀ r : alloc.vec.Vec Std.I64,
      build_array nums = ok r →
        r.val = List.ofFn (fun j : Fin nums.val.length => pushVal nums j.val) := by
  intro r hbuild
  have hloop : build_array_loop nums (Slice.len nums) (alloc.vec.Vec.new Std.I64) 0#usize
      = ok r := hbuild
  have h0 : (0#usize : Std.Usize).val = 0 :=
    UScalar.ofNatCore_val_eq
      (UScalar.bound_suffices UScalarTy.Usize 0 (of_decide_eq_true (id (Eq.refl true))))
  have hnle : (Slice.len nums).val ≤ nums.val.length := by
    rw [Slice.len_val]
  have hinit : (0#usize : Std.Usize).val + nums.val.length = (Slice.len nums).val := by
    rw [Slice.len_val, h0, Nat.zero_add]
  have hans : (alloc.vec.Vec.new Std.I64).val.length + nums.val.length ≤ Usize.max := by
    have hnew : (alloc.vec.Vec.new Std.I64).val = ([] : List Std.I64) :=
      alloc.vec.Vec.from_val [] (alloc.vec.Vec.new._proof_1 Std.I64)
    rw [hnew]
    simp only [List.length_nil, Nat.zero_add]
    exact le_trans hlen thousand_le_Usize_max
  have := build_array_loop_char nums (Slice.len nums) hnle hb hlen
    nums.val.length (alloc.vec.Vec.new Std.I64) 0#usize hinit hans hloop
  rw [this]
  have hnew : (alloc.vec.Vec.new Std.I64).val = ([] : List Std.I64) :=
    alloc.vec.Vec.from_val [] (alloc.vec.Vec.new._proof_1 Std.I64)
  rw [hnew, List.nil_append]
  simp only [h0, Nat.zero_add]

/-- The index map `k ↦ (nums.val[k]!).val.toNat` as a function `Fin n → Fin n`. -/
private def permIndex (nums : Slice Std.I64)
    (hb : ∀ k : Nat, k < nums.val.length →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < nums.val.length)
    (k : Fin nums.val.length) : Fin nums.val.length :=
  ⟨(nums.val[k.val]!).val.toNat, by
    have hb' := hb k.val k.isLt
    omega⟩

/-- `permIndex` is injective when `nums` is injective. -/
private theorem permIndex_injective (nums : Slice Std.I64)
    (hb : ∀ k : Nat, k < nums.val.length →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < nums.val.length)
    (hinj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
      (nums.val[i]!).val ≠ (nums.val[j]!).val) :
    Function.Injective (permIndex nums hb) := by
  intro k1 k2 h
  have hval : (nums.val[k1.val]!).val.toNat = (nums.val[k2.val]!).val.toNat := by
    have := congrArg Fin.val h
    simpa [permIndex] using this
  have hb1 := hb k1.val k1.isLt
  have hb2 := hb k2.val k2.isLt
  have heq : (nums.val[k1.val]!).val = (nums.val[k2.val]!).val := by
    omega
  have hk : k1.val = k2.val := by
    by_contra hne
    rcases Nat.lt_or_ge k1.val k2.val with hlt | hge
    · exact hinj k1.val k2.val k1.isLt k2.isLt hlt heq
    · have hlt2 : k2.val < k1.val := by omega
      exact hinj k2.val k1.val k2.isLt k1.isLt hlt2 heq.symm
  exact Fin.ext hk

/-- Surjectivity of `pushVal`: every value in `[0, n)` is pushed. -/
theorem pushVal_surjective (nums : Slice Std.I64)
    (hb : ∀ k : Nat, k < nums.val.length →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < nums.val.length)
    (hinj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
      (nums.val[i]!).val ≠ (nums.val[j]!).val) :
    ∀ v : Int, 0 ≤ v → v < (nums.val.length : Int) →
      ∃ k : Nat, k < nums.val.length ∧ pushVal nums k = v := by
  intro v hv0 hvlt
  -- permIndex is surjective (finite injective self-map).
  have hsurj : Function.Surjective (permIndex nums hb) :=
    (Finite.injective_iff_surjective).1 (permIndex_injective nums hb hinj)
  have hvn : v.toNat < nums.val.length := by
    have : v < (nums.val.length : Int) := hvlt
    omega
  -- find w : Fin n such that permIndex w = ⟨v.toNat, hvn⟩
  obtain ⟨w, hw⟩ := hsurj ⟨v.toNat, hvn⟩
  -- w.val is an index with (nums.val[w]!).val.toNat = v.toNat, so nums.val[w]! = v
  have hwval : (nums.val[w.val]!).val.toNat = v.toNat := by
    have := congrArg Fin.val hw
    simpa [permIndex] using this
  have hbw := hb w.val w.isLt
  have hwval2 : (nums.val[w.val]!).val = v := by omega
  -- find k with permIndex k = w (injectivity gives a preimage via surjectivity)
  obtain ⟨k, hk⟩ := hsurj w
  have hkval : (nums.val[k.val]!).val.toNat = w.val := by
    have := congrArg Fin.val hk
    simpa [permIndex] using this
  refine ⟨k.val, k.isLt, ?_⟩
  -- pushVal nums k = nums.val[(nums.val[k]!).val.toNat]! = nums.val[w.val]! = v
  unfold pushVal
  rw [hkval]
  exact hwval2

end Aegis.BuildArray.Characterization

end -- Aegis.BuildArray.Characterization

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
    intro r hbuild v hv0 hvlt
    -- Injectivity (ordered, matching the hypothesis).
    have hinj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val := hnums_inj
    -- The result vector's data.
    have hchar := Aegis.BuildArray.Characterization.build_array_char nums
      (le_trans hnums_le Aegis.BuildArray.Characterization.thousand_le_Usize_max)
      hnums_bounds hnums_le r hbuild
    -- Find an index k with pushVal nums k = v.
    obtain ⟨k, hk_lt, hk_val⟩ :=
      Aegis.BuildArray.Characterization.pushVal_surjective nums hnums_bounds hinj v hv0 hvlt
    -- k < len(r) since r has length len(nums).
    have hrlen : r.val.length = nums.val.length := by
      rw [hchar]; simp
    refine ⟨k, ?_, ?_⟩
    · rw [hrlen]; exact hk_lt
    · -- r.val[k]! = pushVal nums k = v via ofFn getElem.
      have hk_len : k < nums.val.length := hk_lt
      rw [hchar]
      rw [List.getElem!_ofFn (fun j : Fin nums.val.length =>
        Aegis.BuildArray.Characterization.pushVal nums j.val) k hk_len]
      exact hk_val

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
