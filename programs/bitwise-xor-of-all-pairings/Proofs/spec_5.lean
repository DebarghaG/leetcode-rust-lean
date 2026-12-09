import Aegis.XorAllNums.Code.Funs

/-
Proof of `spec_5` (bitwise-xor-of-all-pairings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.XorAllNums.Dev

open Aeneas Aeneas.Std Result ControlFlow

namespace Aegis.XorAllNums

/-- Unfolding one iteration of the generated loop. -/
theorem loop0_step (nums1 : Slice Std.I64) (xor1 : Std.I64) (i : Std.Usize) :
    xor_all_nums_loop0 nums1 xor1 i =
      Aeneas.Std.bind (xor_all_nums_loop0.body nums1 xor1 i)
        (fun r => match r with
          | ControlFlow.cont (a, j) => xor_all_nums_loop0 nums1 a j
          | ControlFlow.done b => ok b) := by
  conv_lhs => unfold xor_all_nums_loop0 Aeneas.Std.loop
  dsimp only
  congr 1
  funext r
  rcases r with ⟨a, j⟩ | b
  · rfl
  · rfl

/-- Value of the increment `i + 1#usize` when the index is small. -/
theorem incr_val (i : Std.Usize) (hi : (i : UScalar UScalarTy.Usize).val + 1 ≤
    UScalar.cMax UScalarTy.Usize) :
    ((i + 1#usize : Result (UScalar UScalarTy.Usize)) >>= fun x => ok x.val) =
      ok ((i : UScalar UScalarTy.Usize).val + 1) := by
  -- the increment reduces to `tryMk (i.val + 1)`
  have hadd : (i + 1#usize : Result (UScalar UScalarTy.Usize)) =
      UScalar.tryMk UScalarTy.Usize ((i : UScalar UScalarTy.Usize).val + 1) := by
    rfl
  rw [hadd]
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  rw [Aeneas.Std.Result.ofOption.eq_def]
  -- the bounds check passes
  have hb : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize
      ((i : UScalar UScalarTy.Usize).val + 1) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    have hcm : UScalar.cMax UScalarTy.Usize < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
      show Aeneas.Std.UScalar.rMax UScalarTy.U32 < _
      unfold Aeneas.Std.UScalar.rMax
      dsimp only
      set_option pp.all true in
      have hu32 : Aeneas.Std.U32.rMax < 2 ^ 32 := by
        unfold Aeneas.Std.U32.rMax
        norm_num
      have h32 : (32 : ℕ) ≤ UScalarTy.numBits UScalarTy.Usize := by
        show (32 : ℕ) ≤ System.Platform.numBits
        exact System.Platform.le_numBits
      have : (2:ℕ)^32 ≤ 2 ^ UScalarTy.numBits UScalarTy.Usize := Nat.pow_le_pow_right (by norm_num) h32
      omega
    have h32 : (32 : ℕ) ≤ UScalarTy.numBits UScalarTy.Usize := by
      show (32 : ℕ) ≤ System.Platform.numBits
      exact System.Platform.le_numBits
    have hpow : (2:ℕ)^32 ≤ 2 ^ UScalarTy.numBits UScalarTy.Usize :=
      Nat.pow_le_pow_right (by norm_num) h32
    have hlt : (i : UScalar UScalarTy.Usize).val + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
      omega
    simpa using hlt
  rw [dif_pos hb]
  simp [UScalar.ofNatCore_val_eq]

/-- The index element lookup succeeds in bounds. -/
theorem index_usize_eq (nums1 : Slice Std.I64) (i : Std.Usize)
    (hlt : (i : UScalar UScalarTy.Usize).val < nums1.val.length) :
    nums1.index_usize i = ok (nums1.val[(i : UScalar UScalarTy.Usize).val]) := by
  unfold Aeneas.Std.Slice.index_usize
  have key : nums1[i]? = some (nums1.val[(i : UScalar UScalarTy.Usize).val]) := by
    have hlist : nums1[i]? = (nums1.val : List Std.I64)[(i : UScalar UScalarTy.Usize).val]? := rfl
    rw [hlist, List.getElem?_eq_getElem hlt]
  rw [key]

/-- The increment's value when small. -/
theorem incr_val' (i : Std.Usize) (hi : (i : UScalar UScalarTy.Usize).val + 1 ≤
    UScalar.cMax UScalarTy.Usize) :
    ((i + 1#usize : Result (UScalar UScalarTy.Usize)) >>= fun x => ok x.val) =
      ok ((i : UScalar UScalarTy.Usize).val + 1) := incr_val i hi

/-- Fold of a list of `Std.I64` with bitwise XOR, starting from `0`. -/
def foldI64 (l : List Std.I64) : Std.I64 := l.foldr (· ^^^ ·) (0#i64)

theorem foldI64_cons (a : Std.I64) (l : List Std.I64) :
    foldI64 (a :: l) = a ^^^ foldI64 l := rfl

/-- The value of the increment, as a `UScalar`, when the index is small. -/
def incVal (i : Std.Usize) (hi : (i : UScalar UScalarTy.Usize).val + 1 ≤
    UScalar.cMax UScalarTy.Usize) : UScalar UScalarTy.Usize :=
  UScalar.ofNatCore (ty := UScalarTy.Usize) ((i : UScalar UScalarTy.Usize).val + 1)
    (by
      have h32 : (32 : ℕ) ≤ UScalarTy.numBits UScalarTy.Usize := by
        show (32 : ℕ) ≤ System.Platform.numBits
        exact System.Platform.le_numBits
      have hpow : (2:ℕ)^32 ≤ 2 ^ UScalarTy.numBits UScalarTy.Usize :=
        Nat.pow_le_pow_right (by norm_num) h32
      have hcm : UScalar.cMax UScalarTy.Usize < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
        show Aeneas.Std.UScalar.rMax UScalarTy.U32 < _
        unfold Aeneas.Std.UScalar.rMax
        dsimp only
        set_option pp.all true in
        have hu32 : Aeneas.Std.U32.rMax < 2 ^ 32 := by
          unfold Aeneas.Std.U32.rMax
          norm_num
        omega
      omega)

theorem incVal_val (i : Std.Usize) (hi : (i : UScalar UScalarTy.Usize).val + 1 ≤
    UScalar.cMax UScalarTy.Usize) :
    (incVal i hi).val = (i : UScalar UScalarTy.Usize).val + 1 := by
  unfold incVal
  rfl

/-- The increment bind, when small, produces the increment value. -/
theorem incr_bind (i : Std.Usize) (hi : (i : UScalar UScalarTy.Usize).val + 1 ≤
    UScalar.cMax UScalarTy.Usize) (Z : Type) (g : UScalar UScalarTy.Usize → Result Z) :
    ((i + 1#usize : Result (UScalar UScalarTy.Usize)) >>= g) = g (incVal i hi) := by
  have hadd : (i + 1#usize : Result (UScalar UScalarTy.Usize)) =
      UScalar.tryMk UScalarTy.Usize ((i : UScalar UScalarTy.Usize).val + 1) := rfl
  rw [hadd]
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  rw [Aeneas.Std.Result.ofOption.eq_def]
  have hb : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize
      ((i : UScalar UScalarTy.Usize).val + 1) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    have h32 : (32 : ℕ) ≤ UScalarTy.numBits UScalarTy.Usize := by
      show (32 : ℕ) ≤ System.Platform.numBits
      exact System.Platform.le_numBits
    have hpow : (2:ℕ)^32 ≤ 2 ^ UScalarTy.numBits UScalarTy.Usize :=
      Nat.pow_le_pow_right (by norm_num) h32
    have hcm : UScalar.cMax UScalarTy.Usize < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
      show Aeneas.Std.UScalar.rMax UScalarTy.U32 < _
      unfold Aeneas.Std.UScalar.rMax
      dsimp only
      set_option pp.all true in
      have hu32 : Aeneas.Std.U32.rMax < 2 ^ 32 := by
        unfold Aeneas.Std.U32.rMax
        norm_num
      omega
    have hlt : (i : UScalar UScalarTy.Usize).val + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
      omega
    simpa using hlt
  rw [dif_pos hb]
  show Result.ok (UScalar.ofNatCore (ty := UScalarTy.Usize) _ _) >>= g = g (incVal i hi)
  simp only [incVal]
  exact bind_tc_ok _ _

/-- Unfolding one iteration of loop 1. -/
theorem loop1_step (nums2 : Slice Std.I64) (xor2 : Std.I64) (j : Std.Usize) :
    xor_all_nums_loop1 nums2 xor2 j =
      Aeneas.Std.bind (xor_all_nums_loop1.body nums2 xor2 j)
        (fun r => match r with
          | ControlFlow.cont (a, k) => xor_all_nums_loop1 nums2 a k
          | ControlFlow.done b => ok b) := by
  conv_lhs => unfold xor_all_nums_loop1 Aeneas.Std.loop
  dsimp only
  congr 1
  funext r
  rcases r with ⟨a, k⟩ | b
  · rfl
  · rfl

/-- The body of loop 1 at a valid index reduces to a `cont`. -/
theorem loop1_step_body_lt (nums2 : Slice Std.I64) (xor2 : Std.I64) (j : Std.Usize)
    (hlt : (j : UScalar UScalarTy.Usize).val < nums2.val.length)
    (hi : (j : UScalar UScalarTy.Usize).val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    xor_all_nums_loop1.body nums2 xor2 j =
      ok (cont (xor2 ^^^ nums2.val[(j : UScalar UScalarTy.Usize).val], incVal j hi)) := by
  unfold xor_all_nums_loop1.body
  have hcond : j < Slice.len nums2 := by
    show (j : UScalar UScalarTy.Usize).val < (Slice.len nums2 : UScalar UScalarTy.Usize).val
    rw [Slice.len_val]
    exact hlt
  simp only []
  rw [if_pos hcond]
  rw [index_usize_eq nums2 j hlt]
  unfold lift
  show ((ok (nums2.val[(j : UScalar UScalarTy.Usize).val]) : Result Std.I64) >>=
      fun i1 => (ok (xor2 ^^^ i1) : Result Std.I64) >>= fun xor21 =>
        ((j + 1#usize : Result (UScalar UScalarTy.Usize)) >>=
          fun j1 => ok (cont (xor21, j1)))) = _
  rw [bind_tc_ok, bind_tc_ok, incr_bind j hi]
  rfl

/-! ### Bit-level helper lemmas for `Std.I64` XOR -/

/-- BitVec XOR distributes over the underlying nat value. -/
theorem bitVec_xor_toNat {n : ℕ} (x y : BitVec n) :
    (x ^^^ y).toFin.val = x.toFin.val ^^^ y.toFin.val := by
  exact Eq.symm (Nat.add_zero (Nat.bitwise bne x.toFin y.toFin))

/-- The nat value of the bit representation of a scalar equals the scalar's val toNat,
    provided the scalar is nonnegative. -/
theorem bv_val (a : Std.I64) (ha : 0 ≤ a.val) :
    (Aeneas.Std.IScalar.bv a).toFin.val = a.val.toNat := by
  unfold Aeneas.Std.IScalar.bv Aeneas.Std.IScalar.val
  rw [BitVec.val_toFin]
  have hsle : BitVec.sle (0 : BitVec 64) a.1 := by
    rw [BitVec.sle_iff_toInt_le]
    show (0 : BitVec 64).toInt ≤ a.1.toInt
    have : (0 : BitVec 64).toInt = 0 := by decide
    rw [this]
    exact ha
  rw [← BitVec.toNat_toInt_of_sle hsle]

/-- `bv` of the zero scalar is the zero bit vector. -/
theorem bv_zero_I64 : (Aeneas.Std.IScalar.bv (0#i64) : BitVec 64) = 0#64 := by
  rfl

/-- XOR with zero on `Std.I64` is the identity. -/
theorem xor_zero_I64 (a : Std.I64) : a ^^^ (0#i64) = a := by
  have hbv : (a ^^^ (0#i64) : Std.I64).bv = a.bv := by
    show (Aeneas.Std.IScalar.bv a) ^^^ (Aeneas.Std.IScalar.bv (0#i64)) = a.bv
    rw [bv_zero_I64]
    exact BitVec.xor_zero
  exact I64.bv_eq_imp_eq_iff.mpr hbv

/-- XOR with zero on the left on `Std.I64` is the identity. -/
theorem xor_zero_left_I64 (a : Std.I64) : (0#i64) ^^^ a = a := by
  have hbv : ((0#i64) ^^^ a : Std.I64).bv = a.bv := by
    show (Aeneas.Std.IScalar.bv (0#i64)) ^^^ (Aeneas.Std.IScalar.bv a) = a.bv
    rw [bv_zero_I64]
    exact BitVec.zero_xor
  exact I64.bv_eq_imp_eq_iff.mpr hbv

/-- XOR is associative on `Std.I64`. -/
theorem xor_assoc_I64 (a b c : Std.I64) :
    (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  have hbv : ((a ^^^ b) ^^^ c : Std.I64).bv = (a ^^^ (b ^^^ c) : Std.I64).bv := by
    show ((Aeneas.Std.IScalar.bv a) ^^^ (Aeneas.Std.IScalar.bv b)) ^^^ (Aeneas.Std.IScalar.bv c)
        = (Aeneas.Std.IScalar.bv a) ^^^ ((Aeneas.Std.IScalar.bv b) ^^^ (Aeneas.Std.IScalar.bv c))
    exact BitVec.xor_assoc _ _ _
  exact I64.bv_eq_imp_eq_iff.mpr hbv

/-! ### Nonnegativity and value preservation for `Std.I64` XOR -/

/-- The value of the zero scalar is zero. -/
theorem zero_I64_val : (0#i64 : Std.I64).val = 0 := by
  show (Aeneas.Std.IScalar.bv (0#i64)).toInt = 0
  rw [bv_zero_I64]
  decide

/-- A scalar is nonnegative iff its bit vector has the most significant bit false. -/
theorem val_nonneg_iff_msb (a : Std.I64) :
    0 ≤ a.val ↔ (Aeneas.Std.IScalar.bv a).msb = false := by
  have h1 : a.val = (Aeneas.Std.IScalar.bv a).toInt := rfl
  rw [h1]
  rw [← BitVec.zero_sle_iff_msb_eq_false]
  rw [BitVec.sle_iff_toInt_le]
  constructor
  · intro h; simpa using h
  · intro h; simpa using h

/-- Bitwise XOR of two nonnegative scalars is nonnegative. -/
theorem xor_nonneg {a b : Std.I64} (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) :
    0 ≤ (a ^^^ b : Std.I64).val := by
  rw [val_nonneg_iff_msb] at ha hb ⊢
  show (Aeneas.Std.IScalar.bv (a ^^^ b)).msb = false
  show ((Aeneas.Std.IScalar.bv a) ^^^ (Aeneas.Std.IScalar.bv b)).msb = false
  rw [BitVec.msb_xor, ha, hb]
  rfl

/-- The nat value of a bitwise XOR of two nonnegative scalars is the nat XOR of values. -/
theorem xor_val_toNat {a b : Std.I64} (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) :
    ((a ^^^ b : Std.I64).val.toNat) = a.val.toNat ^^^ b.val.toNat := by
  have hab : 0 ≤ (a ^^^ b : Std.I64).val := xor_nonneg ha hb
  have e1 : (a ^^^ b : Std.I64).val.toNat
      = (Aeneas.Std.IScalar.bv (a ^^^ b)).toFin.val := (bv_val _ hab).symm
  rw [e1]
  show (Aeneas.Std.IScalar.bv a ^^^ Aeneas.Std.IScalar.bv b).toFin.val = _
  rw [bitVec_xor_toNat, bv_val a ha, bv_val b hb]

/-- The fold of a list of nonnegative `Std.I64` with XOR is nonnegative. -/
theorem foldI64_nonneg {l : List Std.I64} (hl : ∀ x ∈ l, 0 ≤ x.val) :
    0 ≤ (foldI64 l).val := by
  induction l with
  | nil =>
    show 0 ≤ (0#i64 : Std.I64).val
    rw [zero_I64_val]
  | cons a t ih =>
    have ha : 0 ≤ a.val := hl a (List.mem_cons_self)
    have ht : ∀ x ∈ t, 0 ≤ x.val := fun x hx => hl x (List.mem_cons_of_mem a hx)
    rw [foldI64_cons]
    exact xor_nonneg ha (ih ht)

/-- The fold of a list of nonnegative `Std.I64` with XOR has value equal to the
    nat foldr XOR of the values. -/
theorem foldI64_val_toNat {l : List Std.I64} (hl : ∀ x ∈ l, 0 ≤ x.val) :
    (foldI64 l).val.toNat = (l.map (fun x => x.val.toNat)).foldr (· ^^^ ·) 0 := by
  induction l with
  | nil =>
    simp only [foldI64, List.foldr_nil, List.map_nil]
    rw [zero_I64_val]
    rfl
  | cons a t ih =>
    have ha : 0 ≤ a.val := hl a (List.mem_cons_self)
    have ht : ∀ x ∈ t, 0 ≤ x.val := fun x hx => hl x (List.mem_cons_of_mem a hx)
    rw [foldI64_cons]
    rw [xor_val_toNat ha (foldI64_nonneg ht)]
    simp only [List.map_cons, List.foldr_cons]
    rw [ih ht]

/-- Evaluating loop 1 from a valid index: it folds the remaining tail with XOR. -/
theorem loop1_eval (nums2 : Slice Std.I64) :
    ∀ (n : ℕ) (j : Std.Usize) (xor2 : Std.I64),
      (j : UScalar UScalarTy.Usize).val + n = nums2.val.length →
      nums2.val.length ≤ UScalar.cMax UScalarTy.Usize →
      xor_all_nums_loop1 nums2 xor2 j =
        ok (xor2 ^^^ foldI64 (nums2.val.drop (j : UScalar UScalarTy.Usize).val)) := by
  intro n
  induction n with
  | zero =>
    intro j xor2 hlen _
    -- j.val = length, so the drop is empty
    have hje : (j : UScalar UScalarTy.Usize).val = nums2.val.length := by omega
    rw [loop1_step]
    have hbody : xor_all_nums_loop1.body nums2 xor2 j = ok (done xor2) := by
      unfold xor_all_nums_loop1.body
      have hcond : ¬ j < Slice.len nums2 := by
        have heq : (j : UScalar UScalarTy.Usize).val = (Slice.len nums2 : UScalar UScalarTy.Usize).val := by
          rw [Slice.len_val]; exact hje
        show ¬ (j : UScalar UScalarTy.Usize).val < (Slice.len nums2 : UScalar UScalarTy.Usize).val
        rw [heq]; omega
      simp only []
      rw [if_neg hcond]
    rw [hbody]
    have hdle : nums2.val.length ≤ (j : UScalar UScalarTy.Usize).val := le_of_eq hje.symm
    rw [List.drop_eq_nil_of_le hdle]
    rw [Std.pure_bind]
    show ok xor2 = ok (xor2 ^^^ foldI64 [])
    show ok xor2 = ok (xor2 ^^^ (0#i64))
    congr 1
    exact (xor_zero_I64 xor2).symm
  | succ m ih =>
    intro j xor2 hlen hcm
    have hlt : (j : UScalar UScalarTy.Usize).val < nums2.val.length := by omega
    have hi : (j : UScalar UScalarTy.Usize).val + 1 ≤ UScalar.cMax UScalarTy.Usize := by
      omega
    have hival : (incVal j hi : UScalar UScalarTy.Usize).val = (j : UScalar UScalarTy.Usize).val + 1 :=
      incVal_val j hi
    have hlen' : (incVal j hi : UScalar UScalarTy.Usize).val + m = nums2.val.length := by
      rw [hival]; omega
    rw [loop1_step, loop1_step_body_lt nums2 xor2 j hlt hi]
    -- reduce the bind over ok
    rw [Std.pure_bind]
    show xor_all_nums_loop1 nums2 (xor2 ^^^ nums2.val[(j : UScalar UScalarTy.Usize).val])
        (incVal j hi) = _
    rw [ih (incVal j hi) (xor2 ^^^ nums2.val[(j : UScalar UScalarTy.Usize).val]) hlen' hcm]
    -- now fold the drop relationship
    have hdrop : nums2.val.drop (j : UScalar UScalarTy.Usize).val =
        nums2.val[(j : UScalar UScalarTy.Usize).val] ::
          nums2.val.drop ((j : UScalar UScalarTy.Usize).val + 1) := by
      rw [List.drop_eq_getElem_cons hlt]
    have hdropidx : (incVal j hi : UScalar UScalarTy.Usize).val =
        (j : UScalar UScalarTy.Usize).val + 1 := hival
    rw [hdropidx, hdrop, foldI64_cons]
    congr 1
    exact xor_assoc_I64 _ _ _

/-- The body of loop 0 at a valid index reduces to a `cont`. -/
theorem loop0_step_body_lt (nums1 : Slice Std.I64) (xor1 : Std.I64) (j : Std.Usize)
    (hlt : (j : UScalar UScalarTy.Usize).val < nums1.val.length)
    (hi : (j : UScalar UScalarTy.Usize).val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    xor_all_nums_loop0.body nums1 xor1 j =
      ok (cont (xor1 ^^^ nums1.val[(j : UScalar UScalarTy.Usize).val], incVal j hi)) := by
  unfold xor_all_nums_loop0.body
  have hcond : j < Slice.len nums1 := by
    show (j : UScalar UScalarTy.Usize).val < (Slice.len nums1 : UScalar UScalarTy.Usize).val
    rw [Slice.len_val]
    exact hlt
  simp only []
  rw [if_pos hcond]
  rw [index_usize_eq nums1 j hlt]
  unfold lift
  show ((ok (nums1.val[(j : UScalar UScalarTy.Usize).val]) : Result Std.I64) >>=
      fun i1 => (ok (xor1 ^^^ i1) : Result Std.I64) >>= fun xor11 =>
        ((j + 1#usize : Result (UScalar UScalarTy.Usize)) >>=
          fun j1 => ok (cont (xor11, j1)))) = _
  rw [bind_tc_ok, bind_tc_ok, incr_bind j hi]
  rfl

/-- Evaluating loop 0 from a valid index: it folds the whole list with XOR. -/
theorem loop0_eval (nums1 : Slice Std.I64) :
    ∀ (n : ℕ) (j : Std.Usize) (xor1 : Std.I64),
      (j : UScalar UScalarTy.Usize).val + n = nums1.val.length →
      nums1.val.length ≤ UScalar.cMax UScalarTy.Usize →
      xor_all_nums_loop0 nums1 xor1 j =
        ok (xor1 ^^^ foldI64 (nums1.val.drop (j : UScalar UScalarTy.Usize).val)) := by
  intro n
  induction n with
  | zero =>
    intro j xor1 hlen _
    have hje : (j : UScalar UScalarTy.Usize).val = nums1.val.length := by omega
    rw [loop0_step]
    have hbody : xor_all_nums_loop0.body nums1 xor1 j = ok (done xor1) := by
      unfold xor_all_nums_loop0.body
      have hcond : ¬ j < Slice.len nums1 := by
        have heq : (j : UScalar UScalarTy.Usize).val = (Slice.len nums1 : UScalar UScalarTy.Usize).val := by
          rw [Slice.len_val]; exact hje
        show ¬ (j : UScalar UScalarTy.Usize).val < (Slice.len nums1 : UScalar UScalarTy.Usize).val
        rw [heq]; omega
      simp only []
      rw [if_neg hcond]
    rw [hbody]
    have hdle : nums1.val.length ≤ (j : UScalar UScalarTy.Usize).val := le_of_eq hje.symm
    rw [List.drop_eq_nil_of_le hdle, Std.pure_bind]
    have hz : foldI64 ([] : List Std.I64) = (0#i64 : Std.I64) := rfl
    rw [hz]
    show ok xor1 = ok (xor1 ^^^ (0#i64))
    congr 1
    exact (xor_zero_I64 xor1).symm
  | succ m ih =>
    intro j xor1 hlen hcm
    have hlt : (j : UScalar UScalarTy.Usize).val < nums1.val.length := by omega
    have hi : (j : UScalar UScalarTy.Usize).val + 1 ≤ UScalar.cMax UScalarTy.Usize := by
      omega
    have hival : (incVal j hi : UScalar UScalarTy.Usize).val = (j : UScalar UScalarTy.Usize).val + 1 :=
      incVal_val j hi
    have hlen' : (incVal j hi : UScalar UScalarTy.Usize).val + m = nums1.val.length := by
      rw [hival]; omega
    rw [loop0_step, loop0_step_body_lt nums1 xor1 j hlt hi]
    rw [Std.pure_bind]
    show xor_all_nums_loop0 nums1 (xor1 ^^^ nums1.val[(j : UScalar UScalarTy.Usize).val])
        (incVal j hi) = _
    rw [ih (incVal j hi) (xor1 ^^^ nums1.val[(j : UScalar UScalarTy.Usize).val]) hlen' hcm]
    have hdrop : nums1.val.drop (j : UScalar UScalarTy.Usize).val =
        nums1.val[(j : UScalar UScalarTy.Usize).val] ::
          nums1.val.drop ((j : UScalar UScalarTy.Usize).val + 1) := by
      rw [List.drop_eq_getElem_cons hlt]
    have hdropidx : (incVal j hi : UScalar UScalarTy.Usize).val =
        (j : UScalar UScalarTy.Usize).val + 1 := hival
    rw [hdropidx, hdrop, foldI64_cons]
    congr 1
    exact xor_assoc_I64 _ _ _

/-- The numeric value of `2#usize` as a `UScalar`. -/
theorem two_usize_val : ((2#usize : Std.Usize) : UScalar UScalarTy.Usize).val = 2 := by
  rfl

theorem mod_two_bind (n : UScalar UScalarTy.Usize) :
    (n % 2#usize : Result (UScalar UScalarTy.Usize)) >>= (fun x => ok x.val) =
      ok (n.val % 2) := by
  have h32 : (32 : ℕ) ≤ UScalarTy.numBits UScalarTy.Usize := by
    show (32 : ℕ) ≤ System.Platform.numBits
    exact System.Platform.le_numBits
  have hpow : (2:ℕ)^32 ≤ 2 ^ UScalarTy.numBits UScalarTy.Usize :=
    Nat.pow_le_pow_right (by norm_num) h32
  have hb : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize (n.val % 2) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    have hcm : UScalar.cMax UScalarTy.Usize < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
      show Aeneas.Std.UScalar.rMax UScalarTy.U32 < _
      unfold Aeneas.Std.UScalar.rMax
      dsimp only
      set_option pp.all true in
      have hu32 : Aeneas.Std.U32.rMax < 2 ^ 32 := by
        unfold Aeneas.Std.U32.rMax
        norm_num
      omega
    have hlt : n.val % 2 < 2 ^ UScalarTy.numBits UScalarTy.Usize := by omega
    simpa using hlt
  -- unfold the mod to its tryMk form
  have hmod : (n % 2#usize : Result (UScalar UScalarTy.Usize)) =
      UScalar.tryMk UScalarTy.Usize (n.val % 2) := by
    simp only [HMod.hMod, instHModUScalarResult]
    unfold Aeneas.Std.UScalar.rem
    have hc : (((2#usize : Std.Usize) : UScalar UScalarTy.Usize).val != 0) = true := by
      rw [two_usize_val]; rfl
    rw [if_pos hc]
    -- now LHS = ok (n.bv.umod 2#usize.bv#uscalar), RHS = tryMk (n.val % 2)
    unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    rw [Aeneas.Std.Result.ofOption.eq_def]
    rw [dif_pos (by exact hb)]
    congr 1
  rw [hmod]
  -- bind over tryMk, mirroring incr_bind
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  rw [Aeneas.Std.Result.ofOption.eq_def, dif_pos hb]
  rw [bind_tc_ok]
  congr 1

/-- The bounds-check fact reused across the value lemmas. -/
theorem check_bounds_two_lt (n : UScalar UScalarTy.Usize) :
    Aeneas.Std.UScalar.check_bounds UScalarTy.Usize (n.val % 2) = true := by
  have h32 : (32 : ℕ) ≤ UScalarTy.numBits UScalarTy.Usize := by
    show (32 : ℕ) ≤ System.Platform.numBits
    exact System.Platform.le_numBits
  have hpow : (2:ℕ)^32 ≤ 2 ^ UScalarTy.numBits UScalarTy.Usize :=
    Nat.pow_le_pow_right (by norm_num) h32
  unfold Aeneas.Std.UScalar.check_bounds
  have hcm : UScalar.cMax UScalarTy.Usize < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
    show Aeneas.Std.UScalar.rMax UScalarTy.U32 < _
    unfold Aeneas.Std.UScalar.rMax
    dsimp only
    set_option pp.all true in
    have hu32 : Aeneas.Std.U32.rMax < 2 ^ 32 := by
      unfold Aeneas.Std.U32.rMax
      norm_num
    omega
  have hlt : n.val % 2 < 2 ^ UScalarTy.numBits UScalarTy.Usize := by omega
  simpa using hlt

/-- When the nat value is even, the scalar mod yields `ok 0#usize`. -/
theorem mod_two_result_zero (n : UScalar UScalarTy.Usize) (h : n.val % 2 = 0) :
    (n % 2#usize : Result (UScalar UScalarTy.Usize)) = ok 0#usize := by
  have hb := check_bounds_two_lt n
  have hc : (((2#usize : Std.Usize) : UScalar UScalarTy.Usize).val != 0) = true := by
    rw [two_usize_val]; rfl
  simp only [HMod.hMod]
  unfold Aeneas.Std.UScalar.rem
  rw [if_pos hc]
  congr 1
  -- goal: ↑(n.bv.umod 2#usize.bv) = 0#usize  (a UScalar equality)
  exact UScalar.val_eq_imp_iff.mpr h

/-- When the nat value is odd, the scalar mod yields `ok 1#usize`. -/
theorem mod_two_result_one (n : UScalar UScalarTy.Usize) (h : n.val % 2 = 1) :
    (n % 2#usize : Result (UScalar UScalarTy.Usize)) = ok 1#usize := by
  have hb := check_bounds_two_lt n
  have hc : (((2#usize : Std.Usize) : UScalar UScalarTy.Usize).val != 0) = true := by
    rw [two_usize_val]; rfl
  simp only [HMod.hMod]
  unfold Aeneas.Std.UScalar.rem
  rw [if_pos hc]
  congr 1
  -- goal: ↑(n.bv.umod 2#usize.bv) = 1#usize  (a UScalar equality)
  exact UScalar.val_eq_imp_iff.mpr h

/-- `cMax` of `Usize` equals `rMax` of `U32`. -/
theorem cMax_Usize_eq : UScalar.cMax UScalarTy.Usize = Aeneas.Std.U32.rMax := by
  rfl

/-- `rMax` of `U32` is `2^32 - 1`. -/
theorem rMax_U32_eq : Aeneas.Std.U32.rMax = 2^32 - 1 := by
  unfold Aeneas.Std.U32.rMax
  norm_num

/-- A small natural number is at most `cMax` of `Usize`. -/
theorem small_le_cMax (n : ℕ) (hn : n ≤ 100000) :
    n ≤ UScalar.cMax UScalarTy.Usize := by
  rw [cMax_Usize_eq, rMax_U32_eq]
  omega

/-- The value of `xor_all_nums` when `len nums2` is even and `len nums1` is odd. -/
theorem xor_all_nums_eq_of_parity (nums1 nums2 : Slice Std.I64)
    (hcm1 : nums1.val.length ≤ UScalar.cMax UScalarTy.Usize)
    (hcm2 : nums2.val.length ≤ UScalar.cMax UScalarTy.Usize)
    (hpar2 : nums2.val.length % 2 = 0) (hpar1 : nums1.val.length % 2 = 1) :
    xor_all_nums nums1 nums2 =
      ok ((0#i64) ^^^ ((0#i64) ^^^ foldI64 nums2.val)) := by
  have hzero : ((0#usize : Std.Usize) : UScalar UScalarTy.Usize).val = 0 := by rfl
  have hloop0 : xor_all_nums_loop0 nums1 (0#i64) (0#usize) =
      ok ((0#i64) ^^^ foldI64 nums1.val) := by
    have key := loop0_eval nums1 nums1.val.length (0#usize) (0#i64) (by rw [hzero]; omega) hcm1
    simpa [hzero, List.drop_zero] using key
  have hloop1 : xor_all_nums_loop1 nums2 (0#i64) (0#usize) =
      ok ((0#i64) ^^^ foldI64 nums2.val) := by
    have key := loop1_eval nums2 nums2.val.length (0#usize) (0#i64) (by rw [hzero]; omega) hcm2
    simpa [hzero, List.drop_zero] using key
  unfold xor_all_nums
  rw [hloop0, Std.pure_bind, hloop1, Std.pure_bind]
  -- the two scalar mods
  have hmod2 : (((nums2.len : Std.Usize) : UScalar UScalarTy.Usize) % 2#usize :
      Result (UScalar UScalarTy.Usize)) = ok 0#usize := by
    apply mod_two_result_zero
    show ((nums2.len : Std.Usize) : UScalar UScalarTy.Usize).val % 2 = 0
    rw [Slice.len_val]; exact hpar2
  have hmod1 : (((nums1.len : Std.Usize) : UScalar UScalarTy.Usize) % 2#usize :
      Result (UScalar UScalarTy.Usize)) = ok 1#usize := by
    apply mod_two_result_one
    show ((nums1.len : Std.Usize) : UScalar UScalarTy.Usize).val % 2 = 1
    rw [Slice.len_val]; exact hpar1
  dsimp only
  rw [hmod2, hmod1]
  have h01 : ((0#usize : UScalar UScalarTy.Usize) = 1#usize) = False := by
    have hne : ((0#usize : UScalar UScalarTy.Usize)).val ≠ ((1#usize : UScalar UScalarTy.Usize)).val := by
      decide
    simpa using hne
  have h11 : ((1#usize : UScalar UScalarTy.Usize) = 1#usize) = True := by
    simp
  show ((ok (0#usize) : Result (UScalar UScalarTy.Usize)) >>= fun i1 =>
      (if i1 = 1#usize then ok (0#i64 ^^^ (0#i64 ^^^ foldI64 nums1)) else ok 0#i64) >>= fun ans =>
        (ok (1#usize) : Result (UScalar UScalarTy.Usize)) >>= fun i3 =>
          (if i3 = 1#usize then ok (ans ^^^ (0#i64 ^^^ foldI64 nums2)) else ok ans)) = _
  simp only [h01, h11, bind_tc_ok, if_false, if_true]

end Aegis.XorAllNums

end -- Aegis.XorAllNums.Dev

/-!
# Specifications of `Aegis.XorAllNums.xor_all_nums`

LeetCode problem `bitwise-xor-of-all-pairings`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.XorAllNums

  def vals (s : Slice Std.I64) : List Nat := s.val.map (fun x => x.val.toNat)

  def xorAll (l : List Nat) : Nat := l.foldr (fun x acc => x ^^^ acc) 0

  def sliceXor (s : Slice Std.I64) : Nat := xorAll (vals s)

  def pairXor (nums1 nums2 : Slice Std.I64) : Nat :=
    xorAll ((vals nums1).flatMap fun a => (vals nums2).map fun b => a ^^^ b)

  def nthBit (x : Nat) (k : Nat) : Nat := (x >>> k) % 2

  def pairBitOnes (nums1 nums2 : Slice Std.I64) (k : Nat) : Nat :=
    (((vals nums1).flatMap fun a => (vals nums2).map fun b => a ^^^ b).filter
        (fun x => nthBit x k = 1)).length

  def PermOf {α : Type} [DecidableEq α] (p nums : List α) : Prop :=
    ∀ v : α,
      (p.filter (fun x => decide (x = v))).length =
        (nums.filter (fun x => decide (x = v))).length

  /-- The function returns a result r and r is the bitwise XOR of all len(nums1)*len(nums2) integers of the form nums1[i] XOR nums2[j], where 0 <= i < len(nums1) and 0 <= j < len(nums2). The XOR over these integers is taken in any order; it is well-defined because bitwise XOR is associative and commutative.
    Preconditions: len(nums1) and len(nums2) are between 1 and 100000 inclusive; for every i with 0 <= i < len(nums1), 0 <= nums1[i] <= 1000000000; for every j with 0 <= j < len(nums2), 0 <= nums2[j] <= 1000000000. -/
  theorem spec_1 (nums1 nums2 : Slice Std.I64)
      (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
      (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
      (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
        0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
      (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
        0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000) :
      ∃ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r ∧ r.val = pairXor nums1 nums2 := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums1 nums2 : Slice Std.I64)
        (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
        (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
        (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
          0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
        (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
          0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000), ∃ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r ∧ r.val = pairXor nums1 nums2) := by
    sorry

  /-- For every nums1 and nums2 satisfying the preconditions, the function returns a result r; it does not fail, panic, go out of bounds, or overflow.
    Preconditions: len(nums1) and len(nums2) are between 1 and 100000 inclusive; for every i with 0 <= i < len(nums1), 0 <= nums1[i] <= 1000000000; for every j with 0 <= j < len(nums2), 0 <= nums2[j] <= 1000000000. -/
  theorem spec_2 (nums1 nums2 : Slice Std.I64)
      (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
      (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
      (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
        0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
      (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
        0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000) :
      ∃ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (nums1 nums2 : Slice Std.I64)
        (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
        (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
        (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
          0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
        (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
          0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000), ∃ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r) := by
    sorry

  /-- Whenever the function returns a result r, 0 <= r < 2^30, i.e. 0 <= r < 1073741824.
    Preconditions: len(nums1) and len(nums2) are between 1 and 100000 inclusive; for every i with 0 <= i < len(nums1), 0 <= nums1[i] <= 1000000000; for every j with 0 <= j < len(nums2), 0 <= nums2[j] <= 1000000000. -/
  theorem spec_3 (nums1 nums2 : Slice Std.I64)
      (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
      (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
      (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
        0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
      (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
        0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000) :
      ∀ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r →
        0 ≤ r.val ∧ r.val < 1073741824 := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (nums1 nums2 : Slice Std.I64)
        (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
        (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
        (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
          0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
        (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
          0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000), ∀ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r →
          0 ≤ r.val ∧ r.val < 1073741824) := by
    sorry

  /-- Whenever the function returns a result r, r = 0.
    Preconditions: len(nums1) and len(nums2) are between 1 and 100000 inclusive; for every i with 0 <= i < len(nums1), 0 <= nums1[i] <= 1000000000; for every j with 0 <= j < len(nums2), 0 <= nums2[j] <= 1000000000; len(nums1) is even; len(nums2) is even. -/
  theorem spec_4 (nums1 nums2 : Slice Std.I64)
      (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
      (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
      (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
        0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
      (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
        0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000)
      (hlen1_even : Even nums1.val.length) (hlen2_even : Even nums2.val.length) :
      ∀ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r → r.val = 0 := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums1 nums2 : Slice Std.I64)
        (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
        (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
        (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
          0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
        (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
          0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000)
        (hlen1_even : Even nums1.val.length) (hlen2_even : Even nums2.val.length), ∀ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r → r.val = 0) := by
    sorry

  /-- Let X2 be nums2[0] XOR nums2[1] XOR ... XOR nums2[len(nums2)-1]. Whenever the function returns a result r, r = X2.
    Preconditions: len(nums1) and len(nums2) are between 1 and 100000 inclusive; for every i with 0 <= i < len(nums1), 0 <= nums1[i] <= 1000000000; for every j with 0 <= j < len(nums2), 0 <= nums2[j] <= 1000000000; len(nums2) is even; len(nums1) is odd. -/
  theorem spec_5 (nums1 nums2 : Slice Std.I64)
      (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
      (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
      (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
        0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
      (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
        0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000)
      (hlen2_even : Even nums2.val.length) (hlen1_odd : Odd nums1.val.length) :
      ∀ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r → r.val = sliceXor nums2 := by
    intro r hr
    have hcm1 : nums1.val.length ≤ UScalar.cMax UScalarTy.Usize :=
      Aegis.XorAllNums.small_le_cMax _ hlen1_hi
    have hcm2 : nums2.val.length ≤ UScalar.cMax UScalarTy.Usize :=
      Aegis.XorAllNums.small_le_cMax _ hlen2_hi
    have hpar2 : nums2.val.length % 2 = 0 := Nat.even_iff.mp hlen2_even
    have hpar1 : nums1.val.length % 2 = 1 := Nat.odd_iff.mp hlen1_odd
    rw [Aegis.XorAllNums.xor_all_nums_eq_of_parity nums1 nums2 hcm1 hcm2 hpar2 hpar1] at hr
    have hr' : r = (0#i64) ^^^ ((0#i64) ^^^ Aegis.XorAllNums.foldI64 nums2.val) :=
      (Result.ok.injEq.mp hr).symm
    have hsimp : (0#i64) ^^^ ((0#i64) ^^^ Aegis.XorAllNums.foldI64 nums2.val)
        = Aegis.XorAllNums.foldI64 nums2.val := by
      rw [Aegis.XorAllNums.xor_zero_left_I64, Aegis.XorAllNums.xor_zero_left_I64]
    rw [hsimp] at hr'
    have hnn : ∀ x ∈ nums2.val, 0 ≤ x.val := by
      intro x hx
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hx
      have hlt : (j : ℕ) < nums2.val.length := j.isLt
      have hxj : nums2.val[(j : ℕ)] = x := by
        rw [← hj]; rfl
      rw [← hxj]
      exact (helem2 j hlt).1
    rw [hr']
    have hval : (Aegis.XorAllNums.foldI64 nums2.val).val.toNat
        = (nums2.val.map (fun x => x.val.toNat)).foldr (fun x acc => x ^^^ acc) 0 :=
      Aegis.XorAllNums.foldI64_val_toNat hnn
    have hnonneg : 0 ≤ (Aegis.XorAllNums.foldI64 nums2.val).val :=
      Aegis.XorAllNums.foldI64_nonneg hnn
    unfold sliceXor vals xorAll
    rw [← hval]
    exact (Int.toNat_of_nonneg hnonneg).symm


  theorem spec_5_neg :
      ¬ (∀ (nums1 nums2 : Slice Std.I64)
        (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
        (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
        (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
          0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
        (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
          0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000)
        (hlen2_even : Even nums2.val.length) (hlen1_odd : Odd nums1.val.length), ∀ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r → r.val = sliceXor nums2) := by
    sorry

  /-- Let X1 be nums1[0] XOR nums1[1] XOR ... XOR nums1[len(nums1)-1]. Whenever the function returns a result r, r = X1.
    Preconditions: len(nums1) and len(nums2) are between 1 and 100000 inclusive; for every i with 0 <= i < len(nums1), 0 <= nums1[i] <= 1000000000; for every j with 0 <= j < len(nums2), 0 <= nums2[j] <= 1000000000; len(nums1) is even; len(nums2) is odd. -/
  theorem spec_6 (nums1 nums2 : Slice Std.I64)
      (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
      (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
      (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
        0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
      (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
        0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000)
      (hlen1_even : Even nums1.val.length) (hlen2_odd : Odd nums2.val.length) :
      ∀ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r → r.val = sliceXor nums1 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums1 nums2 : Slice Std.I64)
        (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
        (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
        (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
          0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
        (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
          0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000)
        (hlen1_even : Even nums1.val.length) (hlen2_odd : Odd nums2.val.length), ∀ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r → r.val = sliceXor nums1) := by
    sorry

  /-- For any two slices b and b' of 64-bit integers such that len(b) = len(b') = len(nums2) and every element of b and b' is between 0 and 1000000000, if xor_all_nums(nums1,b) returns r and xor_all_nums(nums1,b') returns r', then r = r'.
    Preconditions: len(nums1) and len(nums2) are between 1 and 100000 inclusive; for every i with 0 <= i < len(nums1), 0 <= nums1[i] <= 1000000000; len(nums1) is even. -/
  theorem spec_7 (nums1 nums2 b b' : Slice Std.I64)
      (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
      (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
      (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
        0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
      (hlen1_even : Even nums1.val.length)
      (hb_len : b.val.length = nums2.val.length)
      (hb'_len : b'.val.length = nums2.val.length)
      (hb_elem : ∀ (j : Nat) (hj : j < b.val.length),
        0 ≤ (b.val[j]).val ∧ (b.val[j]).val ≤ 1000000000)
      (hb'_elem : ∀ (j : Nat) (hj : j < b'.val.length),
        0 ≤ (b'.val[j]).val ∧ (b'.val[j]).val ≤ 1000000000) :
      ∀ r r', Aegis.XorAllNums.xor_all_nums nums1 b = ok r →
        Aegis.XorAllNums.xor_all_nums nums1 b' = ok r' → r = r' := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums1 nums2 b b' : Slice Std.I64)
        (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
        (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
        (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
          0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
        (hlen1_even : Even nums1.val.length)
        (hb_len : b.val.length = nums2.val.length)
        (hb'_len : b'.val.length = nums2.val.length)
        (hb_elem : ∀ (j : Nat) (hj : j < b.val.length),
          0 ≤ (b.val[j]).val ∧ (b.val[j]).val ≤ 1000000000)
        (hb'_elem : ∀ (j : Nat) (hj : j < b'.val.length),
          0 ≤ (b'.val[j]).val ∧ (b'.val[j]).val ≤ 1000000000), ∀ r r', Aegis.XorAllNums.xor_all_nums nums1 b = ok r →
          Aegis.XorAllNums.xor_all_nums nums1 b' = ok r' → r = r') := by
    sorry

  /-- For any two slices a and a' of 64-bit integers such that len(a) = len(a') = len(nums1) and every element of a and a' is between 0 and 1000000000, if xor_all_nums(a,nums2) returns r and xor_all_nums(a',nums2) returns r', then r = r'.
    Preconditions: len(nums1) and len(nums2) are between 1 and 100000 inclusive; for every j with 0 <= j < len(nums2), 0 <= nums2[j] <= 1000000000; len(nums2) is even. -/
  theorem spec_8 (nums1 nums2 a a' : Slice Std.I64)
      (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
      (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
      (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
        0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000)
      (hlen2_even : Even nums2.val.length)
      (ha_len : a.val.length = nums1.val.length)
      (ha'_len : a'.val.length = nums1.val.length)
      (ha_elem : ∀ (i : Nat) (hi : i < a.val.length),
        0 ≤ (a.val[i]).val ∧ (a.val[i]).val ≤ 1000000000)
      (ha'_elem : ∀ (i : Nat) (hi : i < a'.val.length),
        0 ≤ (a'.val[i]).val ∧ (a'.val[i]).val ≤ 1000000000) :
      ∀ r r', Aegis.XorAllNums.xor_all_nums a nums2 = ok r →
        Aegis.XorAllNums.xor_all_nums a' nums2 = ok r' → r = r' := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums1 nums2 a a' : Slice Std.I64)
        (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
        (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
        (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
          0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000)
        (hlen2_even : Even nums2.val.length)
        (ha_len : a.val.length = nums1.val.length)
        (ha'_len : a'.val.length = nums1.val.length)
        (ha_elem : ∀ (i : Nat) (hi : i < a.val.length),
          0 ≤ (a.val[i]).val ∧ (a.val[i]).val ≤ 1000000000)
        (ha'_elem : ∀ (i : Nat) (hi : i < a'.val.length),
          0 ≤ (a'.val[i]).val ∧ (a'.val[i]).val ≤ 1000000000), ∀ r r', Aegis.XorAllNums.xor_all_nums a nums2 = ok r →
          Aegis.XorAllNums.xor_all_nums a' nums2 = ok r' → r = r') := by
    sorry

  /-- If xor_all_nums(nums1,nums2) returns r and xor_all_nums(nums2,nums1) returns r', then r = r'.
    Preconditions: len(nums1) and len(nums2) are between 1 and 100000 inclusive; for every i with 0 <= i < len(nums1), 0 <= nums1[i] <= 1000000000; for every j with 0 <= j < len(nums2), 0 <= nums2[j] <= 1000000000. -/
  theorem spec_9 (nums1 nums2 : Slice Std.I64)
      (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
      (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
      (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
        0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
      (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
        0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000) :
      ∀ r r', Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r →
        Aegis.XorAllNums.xor_all_nums nums2 nums1 = ok r' → r = r' := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums1 nums2 : Slice Std.I64)
        (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
        (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
        (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
          0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
        (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
          0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000), ∀ r r', Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r →
          Aegis.XorAllNums.xor_all_nums nums2 nums1 = ok r' → r = r') := by
    sorry

  /-- Let p be any slice of the same length as nums1 such that p is a permutation of nums1, meaning that for every integer v the number of indices i with p[i] = v equals the number of indices i with nums1[i] = v, and every element of p is between 0 and 1000000000. If xor_all_nums(nums1,nums2) returns r and xor_all_nums(p,nums2) returns r', then r = r'.
    Preconditions: len(nums1) and len(nums2) are between 1 and 100000 inclusive; for every i with 0 <= i < len(nums1), 0 <= nums1[i] <= 1000000000; for every j with 0 <= j < len(nums2), 0 <= nums2[j] <= 1000000000. -/
  theorem spec_10 (nums1 nums2 p : Slice Std.I64)
      (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
      (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
      (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
        0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
      (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
        0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000)
      (hp_len : p.val.length = nums1.val.length)
      (hp_perm : PermOf (vals p) (vals nums1))
      (hp_elem : ∀ (i : Nat) (hi : i < p.val.length),
        0 ≤ (p.val[i]).val ∧ (p.val[i]).val ≤ 1000000000) :
      ∀ r r', Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r →
        Aegis.XorAllNums.xor_all_nums p nums2 = ok r' → r = r' := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums1 nums2 p : Slice Std.I64)
        (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
        (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
        (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
          0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
        (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
          0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000)
        (hp_len : p.val.length = nums1.val.length)
        (hp_perm : PermOf (vals p) (vals nums1))
        (hp_elem : ∀ (i : Nat) (hi : i < p.val.length),
          0 ≤ (p.val[i]).val ∧ (p.val[i]).val ≤ 1000000000), ∀ r r', Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r →
          Aegis.XorAllNums.xor_all_nums p nums2 = ok r' → r = r') := by
    sorry

  /-- Whenever the function returns a result r, for every integer k with 0 <= k < 64, the k-th least-significant bit of r is 1 if and only if the number of pairs (i,j) with 0 <= i < len(nums1), 0 <= j < len(nums2), and the k-th bit of nums1[i] XOR nums2[j] equal to 1, is odd. The k-th bit of a non-negative integer x is (x >> k) mod 2.
    Preconditions: len(nums1) and len(nums2) are between 1 and 100000 inclusive; for every i with 0 <= i < len(nums1), 0 <= nums1[i] <= 1000000000; for every j with 0 <= j < len(nums2), 0 <= nums2[j] <= 1000000000. -/
  theorem spec_11 (nums1 nums2 : Slice Std.I64)
      (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
      (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
      (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
        0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
      (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
        0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000) :
      ∀ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r →
        ∀ k : Nat, k < 64 →
          (nthBit r.val.toNat k = 1 ↔ Odd (pairBitOnes nums1 nums2 k)) := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (nums1 nums2 : Slice Std.I64)
        (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
        (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
        (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
          0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
        (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
          0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000), ∀ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r →
          ∀ k : Nat, k < 64 →
            (nthBit r.val.toNat k = 1 ↔ Odd (pairBitOnes nums1 nums2 k))) := by
    sorry

  /-- Let X1 be nums1[0] XOR nums1[1] XOR ... XOR nums1[len(nums1)-1], and let X2 be nums2[0] XOR nums2[1] XOR ... XOR nums2[len(nums2)-1]. Whenever the function returns a result r, r = ((if len(nums2) is odd then X1 else 0) XOR (if len(nums1) is odd then X2 else 0)).
    Preconditions: len(nums1) and len(nums2) are between 1 and 100000 inclusive; for every i with 0 <= i < len(nums1), 0 <= nums1[i] <= 1000000000; for every j with 0 <= j < len(nums2), 0 <= nums2[j] <= 1000000000. -/
  theorem spec_12 (nums1 nums2 : Slice Std.I64)
      (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
      (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
      (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
        0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
      (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
        0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000) :
      ∀ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r →
        r.val = ((if Odd nums2.val.length then sliceXor nums1 else 0) ^^^
          (if Odd nums1.val.length then sliceXor nums2 else 0)) := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (nums1 nums2 : Slice Std.I64)
        (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
        (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
        (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
          0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
        (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
          0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000), ∀ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r →
          r.val = ((if Odd nums2.val.length then sliceXor nums1 else 0) ^^^
            (if Odd nums1.val.length then sliceXor nums2 else 0))) := by
    sorry

  /-- Let X1 be nums1[0] XOR nums1[1] XOR ... XOR nums1[len(nums1)-1], and let X2 be nums2[0] XOR nums2[1] XOR ... XOR nums2[len(nums2)-1]. Whenever the function returns a result r, r = X1 XOR X2. (This completes the case table of spec_4, spec_5, spec_6: both odd is the only remaining parity combination.)
    Preconditions: len(nums1) and len(nums2) are between 1 and 100000 inclusive; for every i with 0 <= i < len(nums1), 0 <= nums1[i] <= 1000000000; for every j with 0 <= j < len(nums2), 0 <= nums2[j] <= 1000000000; len(nums1) is odd; len(nums2) is odd. -/
  theorem spec_13 (nums1 nums2 : Slice Std.I64)
      (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
      (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
      (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
        0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
      (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
        0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000)
      (hlen1_odd : Odd nums1.val.length) (hlen2_odd : Odd nums2.val.length) :
      ∀ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r →
        r.val = (sliceXor nums1 ^^^ sliceXor nums2) := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (nums1 nums2 : Slice Std.I64)
        (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
        (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
        (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
          0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
        (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
          0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000)
        (hlen1_odd : Odd nums1.val.length) (hlen2_odd : Odd nums2.val.length), ∀ r, Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r →
          r.val = (sliceXor nums1 ^^^ sliceXor nums2)) := by
    sorry

  /-- Let p be any slice with len(p) = len(nums2) that is a permutation of nums2 (for every integer v, the number of indices j with p[j] = v equals the number of indices j with nums2[j] = v) and whose elements are all between 0 and 1000000000. If xor_all_nums(nums1,nums2) returns r and xor_all_nums(nums1,p) returns r', then r = r'. (Symmetric counterpart of spec_10, which only covers reordering nums1.)
    Preconditions: len(nums1) and len(nums2) are between 1 and 100000 inclusive; for every i with 0 <= i < len(nums1), 0 <= nums1[i] <= 1000000000; for every j with 0 <= j < len(nums2), 0 <= nums2[j] <= 1000000000. -/
  theorem spec_14 (nums1 nums2 p : Slice Std.I64)
      (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
      (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
      (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
        0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
      (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
        0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000)
      (hp_len : p.val.length = nums2.val.length)
      (hp_perm : PermOf (vals p) (vals nums2))
      (hp_elem : ∀ (j : Nat) (hj : j < p.val.length),
        0 ≤ (p.val[j]).val ∧ (p.val[j]).val ≤ 1000000000) :
      ∀ r r', Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r →
        Aegis.XorAllNums.xor_all_nums nums1 p = ok r' → r = r' := by
    sorry

  theorem spec_14_neg :
      ¬ (∀ (nums1 nums2 p : Slice Std.I64)
        (hlen1_lo : 1 ≤ nums1.val.length) (hlen1_hi : nums1.val.length ≤ 100000)
        (hlen2_lo : 1 ≤ nums2.val.length) (hlen2_hi : nums2.val.length ≤ 100000)
        (helem1 : ∀ (i : Nat) (hi : i < nums1.val.length),
          0 ≤ (nums1.val[i]).val ∧ (nums1.val[i]).val ≤ 1000000000)
        (helem2 : ∀ (j : Nat) (hj : j < nums2.val.length),
          0 ≤ (nums2.val[j]).val ∧ (nums2.val[j]).val ≤ 1000000000)
        (hp_len : p.val.length = nums2.val.length)
        (hp_perm : PermOf (vals p) (vals nums2))
        (hp_elem : ∀ (j : Nat) (hj : j < p.val.length),
          0 ≤ (p.val[j]).val ∧ (p.val[j]).val ≤ 1000000000), ∀ r r', Aegis.XorAllNums.xor_all_nums nums1 nums2 = ok r →
          Aegis.XorAllNums.xor_all_nums nums1 p = ok r' → r = r') := by
    sorry

  end AegisSpec.XorAllNums
