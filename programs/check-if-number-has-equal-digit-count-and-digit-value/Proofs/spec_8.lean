import Aegis.DigitCount.Code.Funs

/-
Proof of `spec_8` (check-if-number-has-equal-digit-count-and-digit-value).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.DigitCount.digit_count`

LeetCode problem `check-if-number-has-equal-digit-count-and-digit-value`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace AegisSpec.DigitCount

open Aegis.DigitCount (digit_count)
open Aegis.DigitCount

/-- The capacity bound `5 ≤ Usize.max` holds without `native_decide`:
    `Usize.max = 2 ^ numBits - 1` and `numBits ≥ 3`. -/
theorem five_le_max : (5:ℕ) ≤ Usize.max := by
  have hgb : 3 ≤ UScalarTy.Usize.numBits := by
    have h : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    rw [h]
    rcases System.Platform.numBits_eq with h32 | h64 <;> omega
  have h1 : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
    rw [← UScalar.max_USize_eq, UScalar.max_def]
  have h2 : (5:ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    calc (5:ℕ) < 2^3 := by norm_num
      _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hgb
  have h3 : (1:ℕ) ≤ 2 ^ UScalarTy.Usize.numBits := Nat.one_le_two_pow
  omega

def byteAt (l : List Std.U8) (i : Nat) : Nat := (l.getD i 0#u8).val

def countOf (l : List Std.U8) (b : Nat) : Nat := (l.filter (fun x => x.val = b)).length

def occursIn (l : List Std.U8) (b : Nat) : Prop := ∃ x ∈ l, x.val = b

def concreteSlice : Slice Std.U8 :=
  Slice.mk 5
    (Aeneas.Data.ListN.ListN.cons 50#u8
      (Aeneas.Data.ListN.ListN.cons 49#u8
        (Aeneas.Data.ListN.ListN.cons 50#u8
          (Aeneas.Data.ListN.ListN.cons 48#u8
            (Aeneas.Data.ListN.ListN.cons 48#u8
              Aeneas.Data.ListN.ListN.nil)))))
    five_le_max



theorem loop_step {α β : Type*} (body : α → Result (ControlFlow α β))
    (x x' : α) (h : body x = ok (ControlFlow.cont x')) :
    loop body x = loop body x' := by
  rw [loop.eq_def, h]
  simp only [bind_ok]

theorem loop_done {α β : Type*} (body : α → Result (ControlFlow α β))
    (x : α) (y : β) (h : body x = ok (ControlFlow.done y)) :
    loop body x = ok y := by
  rw [loop.eq_def, h]
  simp only [bind_ok]

theorem inner_step {α β : Type*} (body : α → Result (ControlFlow α β))
    (x x' : α) (h : body x = ok (ControlFlow.cont x')) :
    loop body x = loop body x' := by
  rw [loop.eq_def, h]
  simp only [bind_ok]

theorem inner_done {α β : Type*} (body : α → Result (ControlFlow α β))
    (x : α) (y : β) (h : body x = ok (ControlFlow.done y)) :
    loop body x = ok y := by
  rw [loop.eq_def, h]
  simp only [bind_ok]

set_option linter.tacticCheckInstances false in
/-- Monad addition of two small `UScalar`s succeeds and gives the honest sum. -/
theorem uscalar_add_ok (a b k : Std.Usize)
    (hk : k.val = a.val + b.val)
    (h : a.val + b.val < 2 ^ UScalarTy.Usize.numBits) :
    ((a + b : Result Std.Usize)) = ok k := by
  have hc : (@UScalar.add UScalarTy.Usize a b) = ok k := by
    simp only [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt]
    unfold UScalar.check_bounds
    rw [dite_eq_left (show decide (a.val + b.val < 2 ^ UScalarTy.Usize.numBits) = true
        from by rw [decide_eq_true_eq]; exact h)]
    show (@ok (Std.Usize) (UScalar.ofNatCore (a.val + b.val) _)) = ok k
    apply congrArg
    refine UScalar.val_eq_imp_iff.mpr ?_
    show (UScalar.ofNatCore (a.val + b.val) _).val = k.val
    rw [UScalar.ofNatCore_val_eq, hk]
  exact hc

theorem add_usize_step (a k : Std.Usize) (hk : k.val = a.val + 1)
    (h : a.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ((a + (1#usize) : Result Std.Usize)) = ok k :=
  uscalar_add_ok a (1#usize) k hk h

theorem idx0 : concreteSlice[(0#usize)]? = some (50#u8) := rfl
theorem idx1 : concreteSlice[1]? = some (49#u8) := rfl
theorem idx2 : concreteSlice[2]? = some (50#u8) := rfl
theorem idx3 : concreteSlice[3]? = some (48#u8) := rfl
theorem idx4 : concreteSlice[4]? = some (48#u8) := rfl

set_option linter.tacticCheckInstances false in
/-- Monad addition of two small `IScalar I64`s succeeds and gives the honest integer sum. -/
theorem i64_add_ok (a b k : Std.I64)
    (hk : (k.val : ℤ) = (a.val : ℤ) + (b.val : ℤ))
    (h : -2 ^ (64 - 1) ≤ (a.val : ℤ) + (b.val : ℤ) ∧
         (a.val : ℤ) + (b.val : ℤ) < 2 ^ (64 - 1)) :
    ((a + b : Result Std.I64)) = ok k := by
  have hc : (@IScalar.add IScalarTy.I64 a b) = ok k := by
    show IScalar.tryMk IScalarTy.I64 ((a : ℤ) + (b : ℤ)) = ok k
    unfold IScalar.tryMk IScalar.tryMkOpt
    have hb : IScalar.check_bounds IScalarTy.I64 ((a : ℤ) + (b : ℤ)) = true := by
      unfold IScalar.check_bounds
      rw [decide_eq_true_eq]
      constructor
      · simpa using h.1
      · simpa using h.2
    rw [dite_eq_left hb]
    show (@ok Std.I64 (IScalar.ofIntCore ((a:ℤ) + (b:ℤ)) _)) = ok k
    apply congrArg
    refine IScalar.val_eq_imp_iff.mpr ?_
    rw [IScalar.ofInt_val_eq, hk]
  exact hc

/-- General inner-body step equation. -/
theorem inner_body_step (num : Slice Std.U8) (n : Std.Usize) (target : Std.U8)
    (count : Std.I64) (j jn : Std.Usize) (hjn : j < n)
    (hj : (j + (1#usize) : Result Std.Usize) = ok jn)
    (b : Std.U8) (hb : Slice.index_usize num j = ok b)
    (v : Std.I64) (hv : (v.val : ℤ) = (count.val : ℤ) + 1)
    (hbound : -2 ^ (64 - 1) ≤ (count.val : ℤ) + 1 ∧ (count.val : ℤ) + 1 < 2 ^ (64 - 1)) :
    digit_count_loop0_loop0.body num n target count j
      = ok (ControlFlow.cont (if b = target then v else count, jn)) := by
  unfold digit_count_loop0_loop0.body
  rw [if_pos hjn]
  simp only [hb]
  rw [hj]
  by_cases hbt : b = target
  · have hadd : (count + 1#i64 : Result Std.I64) = ok v :=
      i64_add_ok count 1#i64 v hv (by simpa using hbound)
    simp only [bind_ok, hbt, if_true]
    rw [hadd]
    simp only [bind_ok]
  · simp only [bind_ok, hbt, if_false]

/-- UScalar increment facts used by the inner loop. -/
theorem usize_inc (a k : Std.Usize) (hk : k.val = a.val + 1)
    (h : a.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ((a + (1#usize) : Result Std.Usize)) = ok k := add_usize_step a k hk h

theorem i64_inc (c v : Std.I64) (hv : (v.val : ℤ) = (c.val : ℤ) + 1)
    (hbound : -2 ^ (64 - 1) ≤ (c.val : ℤ) + 1 ∧ (c.val : ℤ) + 1 < 2 ^ (64 - 1)) :
    ((c + (1#i64) : Result Std.I64)) = ok v :=
  i64_add_ok c 1#i64 v hv hbound

/-- UScalar index facts for the concrete slice. -/
theorem idxU0 : Slice.index_usize concreteSlice (0#usize) = ok (50#u8) := rfl
theorem idxU1 : Slice.index_usize concreteSlice (1#usize) = ok (49#u8) := rfl
theorem idxU2 : Slice.index_usize concreteSlice (2#usize) = ok (50#u8) := rfl
theorem idxU3 : Slice.index_usize concreteSlice (3#usize) = ok (48#u8) := rfl
theorem idxU4 : Slice.index_usize concreteSlice (4#usize) = ok (48#u8) := rfl

theorem numBits_ge3 : 3 ≤ UScalarTy.Usize.numBits := by
  have h : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [h]
  rcases System.Platform.numBits_eq with h32 | h64 <;> omega

theorem five_lt : (5:ℕ) < 2 ^ UScalarTy.Usize.numBits := by
  have h := numBits_ge3
  calc (5:ℕ) < 2^3 := by norm_num
    _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h

/-- UScalar increment facts. -/
theorem inc0 : ((0#usize) + (1#usize) : Result Std.Usize) = ok (1#usize) :=
  add_usize_step (0#usize) (1#usize) (by decide) (by
    have h := five_lt; show (0#usize).val + 1 < 2 ^ UScalarTy.Usize.numBits
    have : (0#usize).val = 0 := rfl; omega)
theorem inc1 : ((1#usize) + (1#usize) : Result Std.Usize) = ok (2#usize) :=
  add_usize_step (1#usize) (2#usize) (by decide) (by
    have h := five_lt; show (1#usize).val + 1 < 2 ^ UScalarTy.Usize.numBits
    have : (1#usize).val = 1 := rfl; omega)
theorem inc2 : ((2#usize) + (1#usize) : Result Std.Usize) = ok (3#usize) :=
  add_usize_step (2#usize) (3#usize) (by decide) (by
    have h := five_lt; show (2#usize).val + 1 < 2 ^ UScalarTy.Usize.numBits
    have : (2#usize).val = 2 := rfl; omega)
theorem inc3 : ((3#usize) + (1#usize) : Result Std.Usize) = ok (4#usize) :=
  add_usize_step (3#usize) (4#usize) (by decide) (by
    have h := five_lt; show (3#usize).val + 1 < 2 ^ UScalarTy.Usize.numBits
    have : (3#usize).val = 3 := rfl; omega)
theorem inc4 : ((4#usize) + (1#usize) : Result Std.Usize) = ok (5#usize) :=
  add_usize_step (4#usize) (5#usize) (by decide) (by
    have h := five_lt; show (4#usize).val + 1 < 2 ^ UScalarTy.Usize.numBits
    have : (4#usize).val = 4 := rfl; omega)

#print UScalar.hcast
theorem hcast_val0 : (UScalar.hcast .I64 (0#usize)).val = (0 : ℤ) := by
  show (BitVec.zeroExtend 64 (0#usize).bv).toInt = (0 : ℤ)
  simp [BitVec.zeroExtend_eq_setWidth]

theorem uscalar_bv_toNat0 : ((0#usize).bv).toNat = 0 := rfl
theorem uscalar_bv_toNat1 : ((1#usize).bv).toNat = 1 := rfl
theorem uscalar_bv_toNat2 : ((2#usize).bv).toNat = 2 := rfl
theorem uscalar_bv_toNat3 : ((3#usize).bv).toNat = 3 := rfl
theorem uscalar_bv_toNat4 : ((4#usize).bv).toNat = 4 := rfl

theorem hcast_val1 : (UScalar.hcast .I64 (1#usize)).val = (1 : ℤ) := by
  show (BitVec.zeroExtend 64 (1#usize).bv).toInt = (1 : ℤ)
  rw [BitVec.zeroExtend_eq_setWidth,
    BitVec.toInt_eq_toNat_of_lt (by
      rw [BitVec.toNat_setWidth_of_le System.Platform.numBits_le, uscalar_bv_toNat1]; norm_num),
    BitVec.toNat_setWidth_of_le System.Platform.numBits_le, uscalar_bv_toNat1]
  norm_num

theorem hcast_val2 : (UScalar.hcast .I64 (2#usize)).val = (2 : ℤ) := by
  show (BitVec.zeroExtend 64 (2#usize).bv).toInt = (2 : ℤ)
  rw [BitVec.zeroExtend_eq_setWidth,
    BitVec.toInt_eq_toNat_of_lt (by
      rw [BitVec.toNat_setWidth_of_le System.Platform.numBits_le, uscalar_bv_toNat2]; norm_num),
    BitVec.toNat_setWidth_of_le System.Platform.numBits_le, uscalar_bv_toNat2]
  norm_num

#eval (UScalarTy.U8.numBits : Nat)
example : UScalarTy.U8.numBits = 8 := rfl

theorem cast_u8_val0 : UScalar.cast UScalarTy.U8 (0#usize) = (0#u8 : Std.U8) := by
  refine UScalar.val_eq_imp_iff.mpr ?_
  simp only [UScalar.cast]
  show (BitVec.zeroExtend 8 (0#usize).bv).toNat = (0#u8).val
  rw [BitVec.toNat_setWidth]
  show (0#usize).bv.toNat % 2^8 = (0#u8).val
  rw [uscalar_bv_toNat0]
  rfl

theorem cast_u8_val1 : UScalar.cast UScalarTy.U8 (1#usize) = (1#u8 : Std.U8) := by
  refine UScalar.val_eq_imp_iff.mpr ?_
  simp only [UScalar.cast]
  show (BitVec.zeroExtend 8 (1#usize).bv).toNat = (1#u8).val
  rw [BitVec.toNat_setWidth]
  show (1#usize).bv.toNat % 2^8 = (1#u8).val
  rw [uscalar_bv_toNat1]; rfl

theorem cast_u8_val2 : UScalar.cast UScalarTy.U8 (2#usize) = (2#u8 : Std.U8) := by
  refine UScalar.val_eq_imp_iff.mpr ?_
  simp only [UScalar.cast]
  show (BitVec.zeroExtend 8 (2#usize).bv).toNat = (2#u8).val
  rw [BitVec.toNat_setWidth]
  show (2#usize).bv.toNat % 2^8 = (2#u8).val
  rw [uscalar_bv_toNat2]; rfl

theorem cast_u8_val3 : UScalar.cast UScalarTy.U8 (3#usize) = (3#u8 : Std.U8) := by
  refine UScalar.val_eq_imp_iff.mpr ?_
  simp only [UScalar.cast]
  show (BitVec.zeroExtend 8 (3#usize).bv).toNat = (3#u8).val
  rw [BitVec.toNat_setWidth]
  show (3#usize).bv.toNat % 2^8 = (3#u8).val
  rw [uscalar_bv_toNat3]; rfl

theorem cast_u8_val4 : UScalar.cast UScalarTy.U8 (4#usize) = (4#u8 : Std.U8) := by
  refine UScalar.val_eq_imp_iff.mpr ?_
  simp only [UScalar.cast]
  show (BitVec.zeroExtend 8 (4#usize).bv).toNat = (4#u8).val
  rw [BitVec.toNat_setWidth]
  show (4#usize).bv.toNat % 2^8 = (4#u8).val
  rw [uscalar_bv_toNat4]; rfl

/-- Inner count for target 48 (occurrences of '0' -> count 2). -/
theorem inner_count_48 :
    digit_count_loop0_loop0 concreteSlice (5#usize) (48#u8) 0#i64 0#usize = ok (2#i64) := by
  have b0 : digit_count_loop0_loop0.body concreteSlice (5#usize) (48#u8) (0#i64) (0#usize)
      = ok (ControlFlow.cont ((0#i64), (1#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (48#u8) (0#i64) (0#usize) (1#usize)
      (by decide) inc0 (50#u8) idxU0 (1#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this
    exact this
  have b1 : digit_count_loop0_loop0.body concreteSlice (5#usize) (48#u8) (0#i64) (1#usize)
      = ok (ControlFlow.cont ((0#i64), (2#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (48#u8) (0#i64) (1#usize) (2#usize)
      (by decide) inc1 (49#u8) idxU1 (1#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this
    exact this
  have b2 : digit_count_loop0_loop0.body concreteSlice (5#usize) (48#u8) (0#i64) (2#usize)
      = ok (ControlFlow.cont ((0#i64), (3#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (48#u8) (0#i64) (2#usize) (3#usize)
      (by decide) inc2 (50#u8) idxU2 (1#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this
    exact this
  have b3 : digit_count_loop0_loop0.body concreteSlice (5#usize) (48#u8) (0#i64) (3#usize)
      = ok (ControlFlow.cont ((1#i64), (4#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (48#u8) (0#i64) (3#usize) (4#usize)
      (by decide) inc3 (48#u8) idxU3 (1#i64) (by decide) (by norm_num)
    rw [if_pos (by decide)] at this
    exact this
  have b4 : digit_count_loop0_loop0.body concreteSlice (5#usize) (48#u8) (1#i64) (4#usize)
      = ok (ControlFlow.cont ((2#i64), (5#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (48#u8) (1#i64) (4#usize) (5#usize)
      (by decide) inc4 (48#u8) idxU4 (2#i64) (by decide) (by norm_num)
    rw [if_pos (by decide)] at this
    exact this
  have bd : digit_count_loop0_loop0.body concreteSlice (5#usize) (48#u8) (2#i64) (5#usize)
      = ok (ControlFlow.done (2#i64)) := by
    unfold digit_count_loop0_loop0.body
    rw [if_neg (by decide)]
  show loop (fun (count1, j1) => digit_count_loop0_loop0.body concreteSlice (5#usize) (48#u8) count1 j1) (0#i64, 0#usize) = ok (2#i64)
  rw [inner_step _ _ _ b0, inner_step _ _ _ b1, inner_step _ _ _ b2,
    inner_step _ _ _ b3, inner_step _ _ _ b4, inner_done _ _ _ bd]

/-- Inner count for target 49 (occurrences of '1') -> count 1. -/
theorem inner_count_49 :
    digit_count_loop0_loop0 concreteSlice (5#usize) (49#u8) 0#i64 0#usize = ok (1#i64) := by
  have b0 : digit_count_loop0_loop0.body concreteSlice (5#usize) (49#u8) (0#i64) (0#usize)
      = ok (ControlFlow.cont ((0#i64), (1#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (49#u8) (0#i64) (0#usize) (1#usize)
      (by decide) inc0 (50#u8) idxU0 (1#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have b1 : digit_count_loop0_loop0.body concreteSlice (5#usize) (49#u8) (0#i64) (1#usize)
      = ok (ControlFlow.cont ((1#i64), (2#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (49#u8) (0#i64) (1#usize) (2#usize)
      (by decide) inc1 (49#u8) idxU1 (1#i64) (by decide) (by norm_num)
    rw [if_pos (by decide)] at this; exact this
  have b2 : digit_count_loop0_loop0.body concreteSlice (5#usize) (49#u8) (1#i64) (2#usize)
      = ok (ControlFlow.cont ((1#i64), (3#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (49#u8) (1#i64) (2#usize) (3#usize)
      (by decide) inc2 (50#u8) idxU2 (2#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have b3 : digit_count_loop0_loop0.body concreteSlice (5#usize) (49#u8) (1#i64) (3#usize)
      = ok (ControlFlow.cont ((1#i64), (4#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (49#u8) (1#i64) (3#usize) (4#usize)
      (by decide) inc3 (48#u8) idxU3 (2#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have b4 : digit_count_loop0_loop0.body concreteSlice (5#usize) (49#u8) (1#i64) (4#usize)
      = ok (ControlFlow.cont ((1#i64), (5#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (49#u8) (1#i64) (4#usize) (5#usize)
      (by decide) inc4 (48#u8) idxU4 (2#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have bd : digit_count_loop0_loop0.body concreteSlice (5#usize) (49#u8) (1#i64) (5#usize)
      = ok (ControlFlow.done (1#i64)) := by
    unfold digit_count_loop0_loop0.body
    rw [if_neg (by decide)]
  show loop (fun (count1, j1) => digit_count_loop0_loop0.body concreteSlice (5#usize) (49#u8) count1 j1) (0#i64, 0#usize) = ok (1#i64)
  rw [inner_step _ _ _ b0, inner_step _ _ _ b1, inner_step _ _ _ b2,
    inner_step _ _ _ b3, inner_step _ _ _ b4, inner_done _ _ _ bd]

/-- Inner count for target 50 (occurrences of '2') -> count 2. -/
theorem inner_count_50 :
    digit_count_loop0_loop0 concreteSlice (5#usize) (50#u8) 0#i64 0#usize = ok (2#i64) := by
  have b0 : digit_count_loop0_loop0.body concreteSlice (5#usize) (50#u8) (0#i64) (0#usize)
      = ok (ControlFlow.cont ((1#i64), (1#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (50#u8) (0#i64) (0#usize) (1#usize)
      (by decide) inc0 (50#u8) idxU0 (1#i64) (by decide) (by norm_num)
    rw [if_pos (by decide)] at this; exact this
  have b1 : digit_count_loop0_loop0.body concreteSlice (5#usize) (50#u8) (1#i64) (1#usize)
      = ok (ControlFlow.cont ((1#i64), (2#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (50#u8) (1#i64) (1#usize) (2#usize)
      (by decide) inc1 (49#u8) idxU1 (2#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have b2 : digit_count_loop0_loop0.body concreteSlice (5#usize) (50#u8) (1#i64) (2#usize)
      = ok (ControlFlow.cont ((2#i64), (3#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (50#u8) (1#i64) (2#usize) (3#usize)
      (by decide) inc2 (50#u8) idxU2 (2#i64) (by decide) (by norm_num)
    rw [if_pos (by decide)] at this; exact this
  have b3 : digit_count_loop0_loop0.body concreteSlice (5#usize) (50#u8) (2#i64) (3#usize)
      = ok (ControlFlow.cont ((2#i64), (4#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (50#u8) (2#i64) (3#usize) (4#usize)
      (by decide) inc3 (48#u8) idxU3 (3#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have b4 : digit_count_loop0_loop0.body concreteSlice (5#usize) (50#u8) (2#i64) (4#usize)
      = ok (ControlFlow.cont ((2#i64), (5#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (50#u8) (2#i64) (4#usize) (5#usize)
      (by decide) inc4 (48#u8) idxU4 (3#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have bd : digit_count_loop0_loop0.body concreteSlice (5#usize) (50#u8) (2#i64) (5#usize)
      = ok (ControlFlow.done (2#i64)) := by
    unfold digit_count_loop0_loop0.body
    rw [if_neg (by decide)]
  show loop (fun (count1, j1) => digit_count_loop0_loop0.body concreteSlice (5#usize) (50#u8) count1 j1) (0#i64, 0#usize) = ok (2#i64)
  rw [inner_step _ _ _ b0, inner_step _ _ _ b1, inner_step _ _ _ b2,
    inner_step _ _ _ b3, inner_step _ _ _ b4, inner_done _ _ _ bd]

/-- Inner count for target 51 (no occurrences) -> count 0. -/
theorem inner_count_51 :
    digit_count_loop0_loop0 concreteSlice (5#usize) (51#u8) 0#i64 0#usize = ok (0#i64) := by
  have b0 : digit_count_loop0_loop0.body concreteSlice (5#usize) (51#u8) (0#i64) (0#usize)
      = ok (ControlFlow.cont ((0#i64), (1#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (51#u8) (0#i64) (0#usize) (1#usize)
      (by decide) inc0 (50#u8) idxU0 (1#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have b1 : digit_count_loop0_loop0.body concreteSlice (5#usize) (51#u8) (0#i64) (1#usize)
      = ok (ControlFlow.cont ((0#i64), (2#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (51#u8) (0#i64) (1#usize) (2#usize)
      (by decide) inc1 (49#u8) idxU1 (1#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have b2 : digit_count_loop0_loop0.body concreteSlice (5#usize) (51#u8) (0#i64) (2#usize)
      = ok (ControlFlow.cont ((0#i64), (3#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (51#u8) (0#i64) (2#usize) (3#usize)
      (by decide) inc2 (50#u8) idxU2 (1#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have b3 : digit_count_loop0_loop0.body concreteSlice (5#usize) (51#u8) (0#i64) (3#usize)
      = ok (ControlFlow.cont ((0#i64), (4#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (51#u8) (0#i64) (3#usize) (4#usize)
      (by decide) inc3 (48#u8) idxU3 (1#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have b4 : digit_count_loop0_loop0.body concreteSlice (5#usize) (51#u8) (0#i64) (4#usize)
      = ok (ControlFlow.cont ((0#i64), (5#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (51#u8) (0#i64) (4#usize) (5#usize)
      (by decide) inc4 (48#u8) idxU4 (1#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have bd : digit_count_loop0_loop0.body concreteSlice (5#usize) (51#u8) (0#i64) (5#usize)
      = ok (ControlFlow.done (0#i64)) := by
    unfold digit_count_loop0_loop0.body
    rw [if_neg (by decide)]
  show loop (fun (count1, j1) => digit_count_loop0_loop0.body concreteSlice (5#usize) (51#u8) count1 j1) (0#i64, 0#usize) = ok (0#i64)
  rw [inner_step _ _ _ b0, inner_step _ _ _ b1, inner_step _ _ _ b2,
    inner_step _ _ _ b3, inner_step _ _ _ b4, inner_done _ _ _ bd]

/-- Inner count for target 52 (no occurrences) -> count 0. -/
theorem inner_count_52 :
    digit_count_loop0_loop0 concreteSlice (5#usize) (52#u8) 0#i64 0#usize = ok (0#i64) := by
  have b0 : digit_count_loop0_loop0.body concreteSlice (5#usize) (52#u8) (0#i64) (0#usize)
      = ok (ControlFlow.cont ((0#i64), (1#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (52#u8) (0#i64) (0#usize) (1#usize)
      (by decide) inc0 (50#u8) idxU0 (1#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have b1 : digit_count_loop0_loop0.body concreteSlice (5#usize) (52#u8) (0#i64) (1#usize)
      = ok (ControlFlow.cont ((0#i64), (2#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (52#u8) (0#i64) (1#usize) (2#usize)
      (by decide) inc1 (49#u8) idxU1 (1#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have b2 : digit_count_loop0_loop0.body concreteSlice (5#usize) (52#u8) (0#i64) (2#usize)
      = ok (ControlFlow.cont ((0#i64), (3#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (52#u8) (0#i64) (2#usize) (3#usize)
      (by decide) inc2 (50#u8) idxU2 (1#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have b3 : digit_count_loop0_loop0.body concreteSlice (5#usize) (52#u8) (0#i64) (3#usize)
      = ok (ControlFlow.cont ((0#i64), (4#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (52#u8) (0#i64) (3#usize) (4#usize)
      (by decide) inc3 (48#u8) idxU3 (1#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have b4 : digit_count_loop0_loop0.body concreteSlice (5#usize) (52#u8) (0#i64) (4#usize)
      = ok (ControlFlow.cont ((0#i64), (5#usize))) := by
    have := inner_body_step concreteSlice (5#usize) (52#u8) (0#i64) (4#usize) (5#usize)
      (by decide) inc4 (48#u8) idxU4 (1#i64) (by decide) (by norm_num)
    rw [if_neg (by decide)] at this; exact this
  have bd : digit_count_loop0_loop0.body concreteSlice (5#usize) (52#u8) (0#i64) (5#usize)
      = ok (ControlFlow.done (0#i64)) := by
    unfold digit_count_loop0_loop0.body
    rw [if_neg (by decide)]
  show loop (fun (count1, j1) => digit_count_loop0_loop0.body concreteSlice (5#usize) (52#u8) count1 j1) (0#i64, 0#usize) = ok (0#i64)
  rw [inner_step _ _ _ b0, inner_step _ _ _ b1, inner_step _ _ _ b2,
    inner_step _ _ _ b3, inner_step _ _ _ b4, inner_done _ _ _ bd]

theorem u8_bv_toNat0 : ((0#u8).bv).toNat = 0 := rfl
theorem u8_bv_toNat1 : ((1#u8).bv).toNat = 1 := rfl
theorem u8_bv_toNat2 : ((2#u8).bv).toNat = 2 := rfl
theorem u8_bv_toNat3 : ((3#u8).bv).toNat = 3 := rfl
theorem u8_bv_toNat4 : ((4#u8).bv).toNat = 4 := rfl

theorem hcast_u8_val0 : (UScalar.hcast .I64 (0#u8)).val = (0 : ℤ) := by
  show (BitVec.zeroExtend 64 (0#u8).bv).toInt = (0 : ℤ)
  rw [BitVec.zeroExtend_eq_setWidth,
    BitVec.toInt_eq_toNat_of_lt (by
      rw [BitVec.toNat_setWidth_of_le (by norm_num : (8:Nat) ≤ 64), u8_bv_toNat0]; norm_num),
    BitVec.toNat_setWidth_of_le (by norm_num : (8:Nat) ≤ 64), u8_bv_toNat0]
  norm_num

theorem hcast_u8_val1 : (UScalar.hcast .I64 (1#u8)).val = (1 : ℤ) := by
  show (BitVec.zeroExtend 64 (1#u8).bv).toInt = (1 : ℤ)
  rw [BitVec.zeroExtend_eq_setWidth,
    BitVec.toInt_eq_toNat_of_lt (by
      rw [BitVec.toNat_setWidth_of_le (by norm_num : (8:Nat) ≤ 64), u8_bv_toNat1]; norm_num),
    BitVec.toNat_setWidth_of_le (by norm_num : (8:Nat) ≤ 64), u8_bv_toNat1]
  norm_num

theorem hcast_u8_val2 : (UScalar.hcast .I64 (2#u8)).val = (2 : ℤ) := by
  show (BitVec.zeroExtend 64 (2#u8).bv).toInt = (2 : ℤ)
  rw [BitVec.zeroExtend_eq_setWidth,
    BitVec.toInt_eq_toNat_of_lt (by
      rw [BitVec.toNat_setWidth_of_le (by norm_num : (8:Nat) ≤ 64), u8_bv_toNat2]; norm_num),
    BitVec.toNat_setWidth_of_le (by norm_num : (8:Nat) ≤ 64), u8_bv_toNat2]
  norm_num

theorem slice_len : Slice.len concreteSlice = (5#usize) := rfl

set_option linter.tacticCheckInstances false in
theorem u8_add_ok (a b k : Std.U8)
    (hk : k.val = a.val + b.val)
    (h : a.val + b.val < 2 ^ 8) :
    ((a + b : Result Std.U8)) = ok k := by
  have hc : (@UScalar.add UScalarTy.U8 a b) = ok k := by
    simp only [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt]
    unfold UScalar.check_bounds
    rw [dite_eq_left (show decide (a.val + b.val < 2 ^ UScalarTy.U8.numBits) = true
        from by rw [decide_eq_true_eq]; exact h)]
    show (@ok (Std.U8) (UScalar.ofNatCore (a.val + b.val) _)) = ok k
    apply congrArg
    refine UScalar.val_eq_imp_iff.mpr ?_
    show (UScalar.ofNatCore (a.val + b.val) _).val = k.val
    rw [UScalar.ofNatCore_val_eq, hk]
  exact hc

theorem lift_cast_eq (x : Std.Usize) :
    (lift (UScalar.cast UScalarTy.U8 x) : Result Std.U8)
      = ok (UScalar.cast UScalarTy.U8 x) := rfl

theorem lift_ok_general {α : Type*} (x : α) : (lift x : Result α) = ok x := rfl

theorem u8_sub_ok (a b k : Std.U8)
    (hk : k.val = a.val - b.val)
    (h : ¬ a.val < b.val)
    (ha : a.val < 256) :
    ((a - b : Result Std.U8)) = ok k := by
  show (if a.val < b.val then fail Error.integerOverflow
      else ok (BitVec.ofNat UScalarTy.U8.numBits (a.val - b.val)#uscalar))
      = ok k
  rw [if_neg h]
  apply congrArg
  refine UScalar.val_eq_imp_iff.mpr ?_
  show (BitVec.ofNat UScalarTy.U8.numBits (a.val - b.val)).toNat = k.val
  rw [BitVec.toNat_ofNat, hk]
  show (a.val - b.val) % 2 ^ UScalarTy.U8.numBits = a.val - b.val
  apply Nat.mod_eq_of_lt
  show a.val - b.val < 2 ^ 8
  omega

theorem o0 : digit_count_loop0.body concreteSlice (5#usize) (0#usize)
    = ok (ControlFlow.cont (1#usize)) := by
  unfold digit_count_loop0.body
  rw [if_pos (by decide)]
  rw [lift_cast_eq]
  simp only [cast_u8_val0, bind_ok]
  rw [u8_add_ok (48#u8) (0#u8) (48#u8) (by decide) (by decide)]
  simp only [bind_ok]
  rw [inner_count_48]
  rw [idxU0]
  simp only [bind_ok, lift_ok_general]
  rw [u8_sub_ok (50#u8) (48#u8) (2#u8) (by decide) (by decide) (by decide)]
  simp only [bind_ok, lift_ok_general]
  rw [if_neg (by decide)]
  rw [inc0]
  simp only [bind_ok]

theorem o1 : digit_count_loop0.body concreteSlice (5#usize) (1#usize)
    = ok (ControlFlow.cont (2#usize)) := by
  unfold digit_count_loop0.body
  rw [if_pos (by decide)]
  rw [lift_cast_eq]
  simp only [cast_u8_val1, bind_ok]
  rw [u8_add_ok (48#u8) (1#u8) (49#u8) (by decide) (by decide)]
  simp only [bind_ok]
  rw [inner_count_49]
  rw [idxU1]
  simp only [bind_ok, lift_ok_general]
  rw [u8_sub_ok (49#u8) (48#u8) (1#u8) (by decide) (by decide) (by decide)]
  simp only [bind_ok, lift_ok_general]
  rw [if_neg (by decide)]
  rw [inc1]
  simp only [bind_ok]

theorem o2 : digit_count_loop0.body concreteSlice (5#usize) (2#usize)
    = ok (ControlFlow.cont (3#usize)) := by
  unfold digit_count_loop0.body
  rw [if_pos (by decide)]
  rw [lift_cast_eq]
  simp only [cast_u8_val2, bind_ok]
  rw [u8_add_ok (48#u8) (2#u8) (50#u8) (by decide) (by decide)]
  simp only [bind_ok]
  rw [inner_count_50]
  rw [idxU2]
  simp only [bind_ok, lift_ok_general]
  rw [u8_sub_ok (50#u8) (48#u8) (2#u8) (by decide) (by decide) (by decide)]
  simp only [bind_ok, lift_ok_general]
  rw [if_neg (by decide)]
  rw [inc2]
  simp only [bind_ok]

theorem o3 : digit_count_loop0.body concreteSlice (5#usize) (3#usize)
    = ok (ControlFlow.cont (4#usize)) := by
  unfold digit_count_loop0.body
  rw [if_pos (by decide)]
  rw [lift_cast_eq]
  simp only [cast_u8_val3, bind_ok]
  rw [u8_add_ok (48#u8) (3#u8) (51#u8) (by decide) (by decide)]
  simp only [bind_ok]
  rw [inner_count_51]
  rw [idxU3]
  simp only [bind_ok, lift_ok_general]
  rw [u8_sub_ok (48#u8) (48#u8) (0#u8) (by decide) (by decide) (by decide)]
  simp only [bind_ok, lift_ok_general]
  rw [if_neg (by decide)]
  rw [inc3]
  simp only [bind_ok]

theorem o4 : digit_count_loop0.body concreteSlice (5#usize) (4#usize)
    = ok (ControlFlow.cont (5#usize)) := by
  unfold digit_count_loop0.body
  rw [if_pos (by decide)]
  rw [lift_cast_eq]
  simp only [cast_u8_val4, bind_ok]
  rw [u8_add_ok (48#u8) (4#u8) (52#u8) (by decide) (by decide)]
  simp only [bind_ok]
  rw [inner_count_52]
  rw [idxU4]
  simp only [bind_ok, lift_ok_general]
  rw [u8_sub_ok (48#u8) (48#u8) (0#u8) (by decide) (by decide) (by decide)]
  simp only [bind_ok, lift_ok_general]
  rw [if_neg (by decide)]
  rw [inc4]
  simp only [bind_ok]

theorem od : digit_count_loop0.body concreteSlice (5#usize) (5#usize)
    = ok (ControlFlow.done true) := by
  unfold digit_count_loop0.body
  rw [if_neg (by decide)]

theorem digit_count_concrete : digit_count concreteSlice = ok true := by
  unfold digit_count
  rw [slice_len]
  show loop (fun i1 => digit_count_loop0.body concreteSlice (5#usize) i1) (0#usize)
      = ok true
  rw [loop_step _ _ _ o0, loop_step _ _ _ o1, loop_step _ _ _ o2,
    loop_step _ _ _ o3, loop_step _ _ _ o4, loop_done _ _ _ od]

/-- The function returns a result r (it does not fail). For each i with 0 <= i < n, let cnt(i) be the number of indices j with 0 <= j < n and num[j] = 48 + i. Then r = true if and only for every i with 0 <= i < n, cnt(i) = num[i] - 48.
  Preconditions: Let n = len(num). Assume 1 <= n <= 10 and for every i with 0 <= i < n, 48 <= num[i] <= 57 (each byte is an ASCII decimal digit). -/
theorem spec_1 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∃ r : Bool, digit_count num = ok r ∧
      (r = true ↔ ∀ i, i < num.val.length →
        countOf num.val (48 + i) = byteAt num.val i - 48) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∃ r : Bool, digit_count num = ok r ∧
      (r = true ↔ ∀ i, i < num.val.length →
        countOf num.val (48 + i) = byteAt num.val i - 48)) := by
  sorry

/-- The function returns a result r; it does not panic, overflow, or go out of bounds.
  Preconditions: Let n = len(num). Assume 1 <= n <= 10 and for every i with 0 <= i < n, 48 <= num[i] <= 57 (each byte is an ASCII decimal digit). -/
theorem spec_2 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∃ r : Bool, digit_count num = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∃ r : Bool, digit_count num = ok r) := by
  sorry

/-- The function returns a result r with r = false.
  Preconditions: Let n = len(num). Assume 1 <= n <= 10, n = 1, and for every i with 0 <= i < n, 48 <= num[i] <= 57. -/
theorem spec_3 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hlen : num.val.length = 1)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∃ r : Bool, digit_count num = ok r ∧ r = false := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hlen : num.val.length = 1)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∃ r : Bool, digit_count num = ok r ∧ r = false) := by
  sorry

/-- The function returns a result r, and r = true if and only if the byte sequence num is exactly [49, 50, 49, 48] (the ASCII codes of "1210") or [50, 48, 50, 48] (the ASCII codes of "2020").
  Preconditions: Let n = len(num). Assume 1 <= n <= 10, n = 4, and for every i with 0 <= i < n, 48 <= num[i] <= 57. -/
theorem spec_4 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hlen : num.val.length = 4)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∃ r : Bool, digit_count num = ok r ∧
      (r = true ↔
        num.val = [49#u8, 50#u8, 49#u8, 48#u8] ∨
        num.val = [50#u8, 48#u8, 50#u8, 48#u8]) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hlen : num.val.length = 4)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∃ r : Bool, digit_count num = ok r ∧
      (r = true ↔
        num.val = [49#u8, 50#u8, 49#u8, 48#u8] ∨
        num.val = [50#u8, 48#u8, 50#u8, 48#u8])) := by
  sorry

/-- Whenever the function returns a result r with r = true, for every i with 0 <= i < n, the numeric value num[i] - 48 is at most n.
  Preconditions: Let n = len(num). Assume 1 <= n <= 10 and for every i with 0 <= i < n, 48 <= num[i] <= 57. -/
theorem spec_5 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∀ r : Bool, digit_count num = ok r → r = true →
      ∀ i, i < num.val.length → byteAt num.val i - 48 ≤ num.val.length := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∀ r : Bool, digit_count num = ok r → r = true →
      ∀ i, i < num.val.length → byteAt num.val i - 48 ≤ num.val.length) := by
  sorry

/-- Whenever the function returns a result r with r = true, the sum over i = 0 to n-1 of (num[i] - 48) equals the number of indices j with 0 <= j < n and (num[j] - 48) < n.
  Preconditions: Let n = len(num). Assume 1 <= n <= 10 and for every i with 0 <= i < n, 48 <= num[i] <= 57. -/
theorem spec_6 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∀ r : Bool, digit_count num = ok r → r = true →
      (∑ i ∈ Finset.range num.val.length, (byteAt num.val i - 48)) =
        ((List.range num.val.length).filter
          (fun j => byteAt num.val j - 48 < num.val.length)).length := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∀ r : Bool, digit_count num = ok r → r = true →
      (∑ i ∈ Finset.range num.val.length, (byteAt num.val i - 48)) =
        ((List.range num.val.length).filter
          (fun j => byteAt num.val j - 48 < num.val.length)).length) := by
  sorry

/-- Whenever the function returns a result r with r = true, for every i with 0 <= i < n, the ASCII character 48+i occurs at least once in num if and only if num[i] != 48.
  Preconditions: Let n = len(num). Assume 1 <= n <= 10 and for every i with 0 <= i < n, 48 <= num[i] <= 57. -/
theorem spec_7 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∀ r : Bool, digit_count num = ok r → r = true →
      ∀ i, i < num.val.length → (occursIn num.val (48 + i) ↔ byteAt num.val i ≠ 48) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∀ r : Bool, digit_count num = ok r → r = true →
      ∀ i, i < num.val.length → (occursIn num.val (48 + i) ↔ byteAt num.val i ≠ 48)) := by
  sorry

/-- The function returns a result r with r = true.
  Preconditions: num is the five-byte slice [50, 49, 50, 48, 48] (the ASCII codes of "21200"). -/
theorem spec_8 (num : Slice Std.U8)
    (hnum : num.val = [50#u8, 49#u8, 50#u8, 48#u8, 48#u8]) :
    ∃ r : Bool, digit_count num = ok r ∧ r = true := by
  refine ⟨true, ?_, rfl⟩
  have hns : num = concreteSlice :=
    (Slice.eq_iff num concreteSlice).mpr (by rw [hnum]; rfl)
  rw [hns]
  exact digit_count_concrete

theorem spec_8_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hnum : num.val = [50#u8, 49#u8, 50#u8, 48#u8, 48#u8]), ∃ r : Bool, digit_count num = ok r ∧ r = true) := by
  sorry

/-- The function returns a result r, and r = true if and only if the byte sequence num is exactly [54, 50, 49, 48, 48, 48, 49, 48, 48, 48] (the ASCII codes of "6210001000").
  Preconditions: Let n = len(num). Assume 1 <= n <= 10, n = 10, and for every i with 0 <= i < n, 48 <= num[i] <= 57. -/
theorem spec_9 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hlen : num.val.length = 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∃ r : Bool, digit_count num = ok r ∧
      (r = true ↔
        num.val = [54#u8, 50#u8, 49#u8, 48#u8, 48#u8, 48#u8, 49#u8, 48#u8, 48#u8, 48#u8]) := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hlen : num.val.length = 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∃ r : Bool, digit_count num = ok r ∧
      (r = true ↔
        num.val = [54#u8, 50#u8, 49#u8, 48#u8, 48#u8, 48#u8, 49#u8, 48#u8, 48#u8, 48#u8])) := by
  sorry

end AegisSpec.DigitCount
