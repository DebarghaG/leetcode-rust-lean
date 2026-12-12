import Aegis.BuildArray.Code.Funs

/-
Proof of `spec_7` (build-array-from-permutation).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BuildArray.Loop

open Aeneas Aeneas.Std Result

namespace Aegis.BuildArray

/-- `index_usize` of a slice with a Usize index in range returns the element. -/
theorem slice_index_usize_pos {α : Type} [Inhabited α] (v : Slice α) (i : Std.Usize)
    (h : (i : Nat) < v.val.length) :
    Slice.index_usize v i = ok (v.val[(i : Nat)]!) := by
  unfold Slice.index_usize
  have hq : v.val[(i : Nat)]? = some (v.val[(i : Nat)]! ) := by
    have h1 : v.val[(i : Nat)]? = some (v.val[(i : Nat)] ) :=
      List.getElem?_eq_getElem (l := v.val) (i := (i : Nat)) h
    rw [h1]
    congr 1
    exact (List.getElem!_of_getElem? h1).symm
  -- `v[i]?` with Usize index is defeq to `v.val[(i:Nat)]?`
  show (match v.val[(i : Nat)]? with
        | none => fail Error.arrayOutOfBounds
        | some x => ok x) = ok (v.val[(i : Nat)]!)
  rw [hq]

/-- Value of a `hcast` from I64 to Usize, for nonnegative small values. -/
theorem hcast_val_of_nonneg (i1 : Std.I64) (h0 : 0 ≤ i1.val) (hlt : i1.val < 2 ^ 31) :
    (IScalar.hcast UScalarTy.Usize i1).val = (i1.val).toNat := by
  cases i1 with
  | mk bv =>
    simp only [IScalar.hcast]
    have hbmod : (BitVec.signExtend UScalarTy.Usize.numBits bv).toInt
        = Int.bmod (bv.toNat)
            (2 ^ min UScalarTy.Usize.numBits (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64)) :=
      BitVec.toInt_signExtend_eq_toNat_bmod bv
    have hUsize : 32 ≤ UScalarTy.Usize.numBits := by
      have h2 : (↑(System.Platform.getNumBits ()) : ℕ) = 32 ∨ (↑(System.Platform.getNumBits ()) : ℕ) = 64 :=
        (System.Platform.getNumBits ()).2
      have h3 : (↑(System.Platform.getNumBits ()) : ℕ) = System.Platform.numBits := rfl
      have : UScalarTy.Usize.numBits = System.Platform.numBits := by
        unfold UScalarTy.numBits; rfl
      omega
    have hI64 : 32 ≤ (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64) := by
      have : (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64) = 64 := by
        simp only [IScalarTy.numBits]
      omega
    have hmin : 32 ≤ min UScalarTy.Usize.numBits (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64) :=
      le_min hUsize hI64
    have hbvInt : (0 : Int) ≤ bv.toInt := h0
    have hsle : BitVec.sle (0#(Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64)) bv := by
      rw [BitVec.sle_iff_toInt_le]; simpa using hbvInt
    have hNatToineq : (bv.toInt).toNat = bv.toNat := BitVec.toNat_toInt_of_sle hsle
    have hNatCast : ((bv.toNat : ℤ)) = bv.toInt := by
      rw [← hNatToineq]; exact Int.toNat_of_nonneg hbvInt
    have hlt2 : bv.toNat < 2 ^ 31 := by
      have : (bv.toNat : ℤ) < 2 ^ 31 := by rw [hNatCast]; exact hlt
      exact_mod_cast this
    have hltNat : bv.toNat < 2 ^ min UScalarTy.Usize.numBits (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64) := by
      calc bv.toNat < 2 ^ 31 := hlt2
        _ ≤ 2 ^ min _ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hgge : (4294967296 : ℕ) ≤ 2 ^ min UScalarTy.Usize.numBits (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64) := by
      calc (4294967296 : ℕ) = 2 ^ 32 := by norm_num
        _ ≤ 2 ^ min _ _ := Nat.pow_le_pow_right (by norm_num) hmin
    have hbmodval : Int.bmod (bv.toNat : Int) (2 ^ min UScalarTy.Usize.numBits (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64)) = (bv.toNat : Int) := by
      apply Int.bmod_eq_of_le
      · have hnn : (0 : Int) ≤ (bv.toNat : Int) := by exact_mod_cast Nat.zero_le _
        have : (4294967296 : Int) ≤ (2 ^ min UScalarTy.Usize.numBits (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64) : Int) := by exact_mod_cast hgge
        omega
      · have hcast : (bv.toNat : Int) < 2147483648 := by
          have : (bv.toNat : Int) < 2 ^ 31 := by exact_mod_cast hlt2
          norm_num at this ⊢; exact this
        have : (4294967296 : Int) ≤ (2 ^ min UScalarTy.Usize.numBits (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64) : Int) := by exact_mod_cast hgge
        omega
    have hseInt : (BitVec.signExtend UScalarTy.Usize.numBits bv).toInt = (bv.toNat : Int) := by
      rw [hbmod, hbmodval]
    have hsle2 : BitVec.sle (0#UScalarTy.Usize.numBits) (BitVec.signExtend UScalarTy.Usize.numBits bv) := by
      rw [BitVec.sle_iff_toInt_le, hseInt]
      simp only [BitVec.toInt_zero]; exact_mod_cast Nat.zero_le _
    show (BitVec.signExtend UScalarTy.Usize.numBits bv).toNat = (bv.toInt).toNat
    rw [← BitVec.toNat_toInt_of_sle hsle2, hseInt, Int.toNat_natCast, hNatToineq]

/-- Under a length bound, `push` succeeds with the concatenated list. -/
theorem push_eq_ok {α : Type} (a : alloc.vec.Vec α) (x : α)
    (hb : (a.val.length + 1 : Nat) ≤ Usize.max) :
    alloc.vec.Vec.push a x = ok (alloc.vec.Vec.from (a.val.concat x) (by
      simp only [List.length_concat]; omega)) := by
  have hcond : (decide ((a.val.length + 1 : Nat) ≤ U32.max) || decide ((a.val.length + 1 : Nat) ≤ Usize.max)) = true := by
    rw [Bool.or_eq_true]
    right
    simp only [decide_eq_true_eq]
    simpa using hb
  simp only [alloc.vec.Vec.push]
  rw [dif_pos hcond]

/-- The underlying list of a successful push. -/
theorem push_val {α : Type} (a : alloc.vec.Vec α) (x : α)
    (hb : (a.val.length + 1 : Nat) ≤ Usize.max) :
    ∃ r : alloc.vec.Vec α, alloc.vec.Vec.push a x = ok r ∧ r.val = a.val.concat x := by
  refine ⟨alloc.vec.Vec.from (a.val.concat x) (by simp only [List.length_concat]; omega), ?_, ?_⟩
  · exact push_eq_ok a x hb
  · exact alloc.vec.Vec.from_val _ _

/-- Adding one to a `Usize` in the Result monad succeeds and increments the value. -/
theorem add_one_usize_bind (i : Std.Usize) (hb2 : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ j : Std.Usize,
      ((i + 1#usize : Result (Std.UScalar Std.UScalarTy.Usize)) >>= fun x => ok x) = ok j ∧
      (j : Nat) = (i : Nat) + 1 := by
  have hval1 : ((1#usize : Std.UScalar Std.UScalarTy.Usize) : Nat) = 1 := by
    rfl
  have hcb : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize
      ((i : Nat) + ((1#usize : Std.UScalar Std.UScalarTy.Usize) : Nat)) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [decide_eq_true_eq]
    have := hval1
    omega
  have heq : (i + 1#usize : Result (Std.UScalar Std.UScalarTy.Usize))
      = ok (Aeneas.Std.UScalar.ofNatCore ((i : Nat) + 1) hb2) := by
    show Aeneas.Std.UScalar.tryMk UScalarTy.Usize ((i : Nat) + ((1#usize : Std.UScalar Std.UScalarTy.Usize) : Nat))
      = ok _
    unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    rw [dite_eq_left hcb]
    rfl
  refine ⟨Aeneas.Std.UScalar.ofNatCore ((i : Nat) + 1) hb2, ?_, ?_⟩
  · rw [heq]; exact bind_tc_ok _ _
  · rfl

/-- Adding one to a `Usize` in the Result monad equals `ok` of the explicit value. -/
theorem add_one_usize_eq (i : Std.Usize) (hb2 : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result (Std.UScalar Std.UScalarTy.Usize))
      = ok (Aeneas.Std.UScalar.ofNatCore ((i : Nat) + 1) hb2) := by
  have hval1 : ((1#usize : Std.UScalar Std.UScalarTy.Usize) : Nat) = 1 := by
    rfl
  have hcb : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize
      ((i : Nat) + ((1#usize : Std.UScalar Std.UScalarTy.Usize) : Nat)) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [decide_eq_true_eq]
    have := hval1
    omega
  show Aeneas.Std.UScalar.tryMk UScalarTy.Usize ((i : Nat) + ((1#usize : Std.UScalar Std.UScalarTy.Usize) : Nat))
    = ok _
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  rw [dite_eq_left hcb]
  rfl

/-- The value pushed at index `j` during the build_array loop. -/
def pushVal (nums : Slice Std.I64) (j : Nat) : Std.I64 :=
  nums.val[(nums.val[(j : Nat)]!).val.toNat]!

/-- One iteration of the body when `i < n`: it pushes the element
    `nums.val[(nums.val[i]!).val.toNat]!` and increments the index. -/
theorem body_step (nums : Slice Std.I64) (n : Std.Usize) (ans : alloc.vec.Vec Std.I64)
    (i : Std.Usize) (hin : (i : Nat) < (n : Nat))
    (hlen : (i : Nat) < nums.val.length)
    (hpush : (ans.val.length + 1 : Nat) ≤ Usize.max)
    (h0 : 0 ≤ (nums.val[(i : Nat)]!).val)
    (hbound : (nums.val[(i : Nat)]!).val < 2 ^ 31)
    (hval_lt : (nums.val[(i : Nat)]!).val < (nums.val.length : Int))
    (hi_lt : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (v : alloc.vec.Vec Std.I64) (j : Std.Usize),
      build_array_loop.body nums n ans i = ok (ControlFlow.cont (v, j)) ∧
      v.val = ans.val.concat (pushVal nums (i : Nat)) ∧
      (j : Nat) = (i : Nat) + 1 := by
  have hlt : i < n := (Bvify.Usize.lt_bv i n).mpr hin
  unfold build_array_loop.body
  rw [if_pos hlt]
  have hi1 : nums.index_usize i = ok (nums.val[(i : Nat)]!) :=
    slice_index_usize_pos nums i hlen
  have hidx : (IScalar.hcast UScalarTy.Usize (nums.val[(i : Nat)]!)).val
      = (nums.val[(i : Nat)]!).val.toNat :=
    hcast_val_of_nonneg _ h0 hbound
  rw [hi1]
  have hidxlt : ((IScalar.hcast UScalarTy.Usize (nums.val[(i : Nat)]!)).val : Nat)
      < nums.val.length := by
    rw [hidx]
    have : (nums.val[(i : Nat)]!).val.toNat < nums.val.length := by
      have h := hval_lt
      omega
    exact this
  have hi2 : nums.index_usize (IScalar.hcast UScalarTy.Usize (nums.val[(i : Nat)]!))
      = ok (nums.val[((IScalar.hcast UScalarTy.Usize (nums.val[(i : Nat)]!)).val : Nat)]!) :=
    slice_index_usize_pos _ _ hidxlt
  simp only [bind_ok, Aeneas.Std.lift]
  rw [hi2]
  simp only [bind_ok]
  rw [push_eq_ok ans _ hpush]
  simp only [bind_ok]
  -- now the `i + 1#usize` bind remains
  set j : Std.UScalar Std.UScalarTy.Usize :=
    Aeneas.Std.UScalar.ofNatCore ((i : Nat) + 1) hi_lt with hjdef
  have hij : (i + 1#usize : Result (Std.UScalar Std.UScalarTy.Usize)) = ok j :=
    add_one_usize_eq i hi_lt
  have hjval : (j : Nat) = (i : Nat) + 1 := by rfl
  -- rewrite the hcast index value into pushVal form
  have hpushval : nums.val[((IScalar.hcast UScalarTy.Usize (nums.val[(i : Nat)]!)).val : Nat)]!
      = pushVal nums (i : Nat) := by
    unfold pushVal
    rw [hidx]
  refine ⟨alloc.vec.Vec.from (ans.val.concat (pushVal nums (i : Nat))) (by
      simp only [List.length_concat]; omega), j, ?_, ?_, ?_⟩
  · rw [hpushval, hij]
    exact bind_tc_ok _ _
  · exact alloc.vec.Vec.from_val _ _
  · exact hjval

/-- One unfolding of `build_array_loop`. -/
theorem build_array_loop_step (nums : Slice Std.I64) (n : Std.Usize)
    (ans : alloc.vec.Vec Std.I64) (i : Std.Usize) :
    build_array_loop nums n ans i
      = (build_array_loop.body nums n ans i) >>= (fun r1 =>
          match r1 with
            | ControlFlow.cont p => build_array_loop nums n p.1 p.2
            | ControlFlow.done x => ok x) := by
  unfold build_array_loop
  rw [Aeneas.Std.loop.eq_1]
  congr 1
  funext r
  cases r with
  | cont p => rfl
  | done x => rfl

/-- The maximum value of a `Usize` is at least `1000`. -/
theorem thousand_le_usize_max : (1000 : Nat) ≤ Usize.max := by
  rw [Usize.max_def, Usize.numBits_eq]
  have h3 : (32 : ℕ) ≤ System.Platform.numBits := by
    have h2 : (↑(System.Platform.getNumBits ()) : ℕ) = System.Platform.numBits := rfl
    rcases (System.Platform.getNumBits ()).2 with h | h <;> omega
  have hpow : (2:ℕ) ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by norm_num) h3
  calc (1000 : Nat) ≤ 2 ^ 32 - 1 := by norm_num
    _ ≤ 2 ^ System.Platform.numBits - 1 := by omega

/-- Main induction lemma characterizing the result of `build_array_loop` after
    `m` further iterations. -/
theorem build_array_loop_iter (nums : Slice Std.I64)
    (hlen_le : nums.val.length ≤ 1000)
    (hperf : ∀ k : Nat, k < nums.val.length →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < (nums.val.length : Int)) :
    ∀ (m : Nat) (n i : Std.Usize) (ans r : alloc.vec.Vec Std.I64),
      (n : Nat) ≤ nums.val.length →
      (ans.val.length + m : Nat) ≤ Usize.max →
      (i : Nat) + m = (n : Nat) →
      build_array_loop nums n ans i = ok r →
      r.val = ans.val ++
        ((List.range m).map (fun t => pushVal nums ((i : Nat) + t))) := by
  intro m
  induction m with
  | zero =>
    intro n i ans r hnlen hcap hin hloop
    -- i = n, so the body takes the else branch
    have heq : (i : Nat) = (n : Nat) := by simpa using hin
    have hin' : ¬ (i < n) := by
      intro hlt
      have hlt' := (UScalar.lt_equiv i n).mp hlt
      omega
    -- unfold the loop once
    rw [build_array_loop_step] at hloop
    have hbody : build_array_loop.body nums n ans i = ok (ControlFlow.done ans) := by
      unfold build_array_loop.body
      rw [if_neg hin']
    rw [hbody] at hloop
    -- now hloop : (ok (done ans) >>= fun r1 => match ...) = ok r
    have hr : r = ans := by
      have h1 : (ok (ControlFlow.done ans) :
          Result (ControlFlow ((alloc.vec.Vec Std.I64) × Std.Usize) (alloc.vec.Vec Std.I64)))
          >>= (fun r1 => match r1 with
            | ControlFlow.cont p => build_array_loop nums n p.1 p.2
            | ControlFlow.done x => ok x) = ok ans := bind_tc_ok _ _
      rw [h1] at hloop
      exact (Result.ok_injective hloop).symm
    subst hr
    simp only [Nat.add_zero, List.range_zero, List.map_nil, List.append_nil]
  | succ m ih =>
    intro n i ans r hnlen hcap hin hloop
    -- i < n since (i:Nat) + (m+1) = n
    have hilt : (i : Nat) < (n : Nat) := by omega
    have hlen : (i : Nat) < nums.val.length := lt_of_lt_of_le hilt hnlen
    -- bounds on the current element
    obtain ⟨h0, hval_lt⟩ := hperf (i : Nat) hlen
    have hbound : (nums.val[(i : Nat)]!).val < 2 ^ 31 := by
      have hlt1000 : (nums.val[(i : Nat)]!).val < 1000 := by
        have : (nums.val[(i : Nat)]!).val < (nums.val.length : Int) := hval_lt
        have hle1000 : (nums.val.length : Int) ≤ 1000 := by exact_mod_cast hlen_le
        omega
      have h1000 : (1000 : Int) ≤ 2 ^ 31 := by norm_num
      omega
    -- bound for the index increment
    have hi_lt : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have h2 : (↑(System.Platform.getNumBits ()) : ℕ) = 32 ∨ (↑(System.Platform.getNumBits ()) : ℕ) = 64 :=
        (System.Platform.getNumBits ()).2
      have h3 : (↑(System.Platform.getNumBits ()) : ℕ) = System.Platform.numBits := rfl
      have hnum : UScalarTy.Usize.numBits = System.Platform.numBits := by
        unfold UScalarTy.numBits; rfl
      have hbig : 32 ≤ UScalarTy.Usize.numBits := by omega
      have hn_le : (n : Nat) ≤ nums.val.length := hnlen
      have hi1000 : (i : Nat) < 1000 := by omega
      have h2pow : (1000 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
        calc (1000 : ℕ) < 2 ^ 10 := by norm_num
          _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    -- capacity bound at this level
    have hpush : (ans.val.length + 1 : Nat) ≤ Usize.max := by
      have : ans.val.length + (m + 1) ≤ Usize.max := by omega
      omega
    -- run one body step
    obtain ⟨v, j, hbody_eq, hvval, hjval⟩ :=
      body_step nums n ans i hilt hlen hpush h0 hbound hval_lt hi_lt
    rw [build_array_loop_step, hbody_eq] at hloop
    -- reduce the bind on ok
    have hstep : ((ok (ControlFlow.cont (v, j)) :
          Result (ControlFlow ((alloc.vec.Vec Std.I64) × Std.Usize) (alloc.vec.Vec Std.I64)))
          >>= (fun r1 => match r1 with
            | ControlFlow.cont p => build_array_loop nums n p.1 p.2
            | ControlFlow.done x => ok x))
        = build_array_loop nums n v j := by
      exact bind_tc_ok _ _
    rw [hstep] at hloop
    -- apply the induction hypothesis at the new index
    have hin' : (j : Nat) + m = (n : Nat) := by omega
    have hcap' : (v.val.length + m : Nat) ≤ Usize.max := by
      rw [hvval]
      simp only [List.length_concat]
      omega
    have hr_eq := ih n j v r hnlen hcap' hin' hloop
    -- r.val = v.val.concat (map pushVal (i+1+·) (range m))
    -- and v.val = ans.concat (pushVal i)
    rw [hr_eq, hvval]
    -- goal: (ans.concat (pushVal i)) ++ (map (fun t => pushVal (j+t)) (range m))
    --      = ans ++ (map pushVal (i+·) (range (m+1)))
    rw [List.concat_eq_append]
    -- rewrite RHS map over range (m+1) as head :: tail
    have hrange : (List.range (m + 1)).map (fun t => pushVal nums ((i : Nat) + t))
        = pushVal nums (i : Nat) :: (List.range m).map (fun t => pushVal nums ((i : Nat) + 1 + t)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t _
      show pushVal nums ((i : Nat) + Nat.succ t) = pushVal nums ((i : Nat) + 1 + t)
      congr 1
      omega
    rw [hrange]
    -- LHS: ans ++ [pushVal i] ++ map (fun t => pushVal (j+t)) (range m)
    -- j = i + 1, so map (fun t => pushVal (j+t)) = map (fun t => pushVal (i+1+t))
    rw [show (fun x => pushVal nums ((j : Nat) + x))
          = (fun t => pushVal nums ((i : Nat) + 1 + t)) from by
        funext t; rw [hjval]]
    rw [List.append_assoc]
    rfl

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
    intro r hbuild i hi hval
    -- unfold build_array and apply the iteration lemma
    have hiter := Aegis.BuildArray.build_array_loop_iter nums hnums_le hnums_bounds
      (nums.val.length) (Slice.len nums) (0#usize) (alloc.vec.Vec.new Std.I64) r
      (by rw [Slice.len_val])
      (by
        have hnew : (alloc.vec.Vec.new Std.I64).val.length = 0 := rfl
        have hle : nums.val.length ≤ Usize.max := by
          have h1000 : (nums.val.length : Nat) ≤ 1000 := hnums_le
          have hbig : (1000 : Nat) ≤ Usize.max :=
            Aegis.BuildArray.thousand_le_usize_max
          omega
        simp only [hnew, Nat.zero_add]; exact hle)
      (by simp)
      hbuild
    -- hiter : r.val = new.val ++ (range len).map (pushVal nums (0 + t))
    have hnew : (alloc.vec.Vec.new Std.I64).val = ([] : List I64) := rfl
    rw [hnew, List.nil_append] at hiter
    -- r.val = (range len).map (fun t => pushVal nums t)
    -- length of r
    have hrlen : r.val.length = nums.val.length := by
      rw [hiter]; simp
    -- the element at offset i
    have hget : r.val[i]! = Aegis.BuildArray.pushVal nums i := by
      rw [hiter]
      have hzero : ((0#usize : Std.Usize) : Nat) = 0 := by
        exact UScalar.ofNatCore_val_eq
          (UScalar.bound_suffices UScalarTy.Usize 0 (of_decide_eq_true (id (Eq.refl true))))
      simp only [hzero, Nat.zero_add]
      -- (range len).map f [i]! where i < len
      have hidx : i < ((List.range nums.val.length).map (fun t => Aegis.BuildArray.pushVal nums t)).length := by
        rw [List.length_map, List.length_range]; exact hi
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      simp only [Option.getD_some]
      rw [List.getElem_map]
      congr 1
      -- (range len)[i] = i
      rw [List.getElem_range]
    -- pushVal nums i = nums.val[i]! since (nums.val[i]!).val = i ≥ 0
    have hpush : Aegis.BuildArray.pushVal nums i = nums.val[i]! := by
      unfold Aegis.BuildArray.pushVal
      rw [hval]
      simp
    rw [hget, hpush, hval]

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
