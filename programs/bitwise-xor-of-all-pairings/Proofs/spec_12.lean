import Aegis.XorAllNums.Code.Funs

/-
Proof of `spec_12` (bitwise-xor-of-all-pairings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.XorAllNumsHelper

/-!
Helper lemmas for `Aegis.XorAllNums.xor_all_nums`.
-/

open Aeneas Aeneas.Std Result ControlFlow Aegis.XorAllNums

namespace Aegis.XorAllNumsHelper

/-- Generic equation for `Aeneas.Std.loop`. -/
theorem loop_eq {α β : Type} (body : α → Result (ControlFlow α β)) (z : α) :
    Aeneas.Std.loop body z = (body z) >>= fun r => match r with
      | ControlFlow.cont y => Aeneas.Std.loop body y
      | ControlFlow.done y => ok y := by
  conv_lhs => rw [Aeneas.Std.loop]
  congr 1

/-- In-bounds indexing of a slice via `index_usize`. -/
theorem index_usize_eq {α : Type} (nums : Slice α) (i : Usize)
    (h : (i : Nat) < nums.val.length) :
    Slice.index_usize nums i = ok (nums.val[i]'h) := by
  have hget : nums[i]? = some (nums.val[i]'h) := by
    change (nums.val)[(i:Nat)]? = some (nums.val[i]'h)
    rw [List.getElem?_eq_getElem h]
    rfl
  unfold Slice.index_usize
  rw [hget]

/-- Foldr bitwise XOR of a list of 64-bit integers (starting from 0). -/
def foldXor (l : List Std.I64) : Std.I64 := l.foldr (· ^^^ ·) (0#i64)

/-- Foldr bitwise XOR of the natural-number values of a list of 64-bit integers. -/
def foldXorNat (l : List Std.I64) : Nat :=
  (l.map (fun x => x.val.toNat)).foldr (· ^^^ ·) 0

/-- The scalar value of a 64-bit integer is its bit-vector's integer interpretation. -/
theorem val_eq_toInt (x : Std.I64) : x.val = x.bv.toInt := rfl

/-- A 64-bit integer is nonnegative iff its most significant bit is false. -/
theorem nonneg_iff_msb_false (x : Std.I64) : (0 ≤ x.val) ↔ x.bv.msb = false := by
  rw [val_eq_toInt, BitVec.msb_eq_toInt]
  by_cases h : x.bv.toInt < 0 <;> simp [h]

/-- For a nonnegative 64-bit integer, the scalar value equals the natural number
interpretation of its bit vector. -/
theorem val_eq_toNat_of_nonneg {x : Std.I64} (hx : 0 ≤ x.val) :
    x.val = (x.bv.toNat : ℤ) := by
  rw [val_eq_toInt]
  exact BitVec.toInt_eq_toNat_of_msb ((nonneg_iff_msb_false x).mp hx)

/-- Bitwise XOR of two nonnegative 64-bit integers is nonnegative. -/
theorem bv_xor (a b : Std.I64) : (a ^^^ b).bv = a.bv ^^^ b.bv := rfl

/-- Bitwise XOR on 64-bit integers is associative. -/
theorem xor_assoc (a b c : Std.I64) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply I64.bv_eq_imp_eq_iff.mpr
  show (((a.bv ^^^ b.bv) ^^^ c.bv) = (a.bv ^^^ (b.bv ^^^ c.bv)))
  exact BitVec.xor_assoc _ _ _

theorem xor_nonneg_of_nonneg {a b : Std.I64} (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) :
    0 ≤ (a ^^^ b).val := by
  rw [nonneg_iff_msb_false] at ha hb ⊢
  show (a.bv ^^^ b.bv).msb = false
  rw [BitVec.msb_xor, ha, hb]
  simp

/-- The scalar value of a bitwise XOR of two nonnegative integers equals the
natural-number XOR of their values. -/
theorem val_xor_of_nonneg {a b : Std.I64} (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) :
    (a ^^^ b).val = ((a.bv.toNat ^^^ b.bv.toNat : Nat) : ℤ) := by
  have hnonneg : 0 ≤ (a ^^^ b).val := xor_nonneg_of_nonneg ha hb
  rw [val_eq_toNat_of_nonneg hnonneg]
  show ((a.bv ^^^ b.bv).toNat : ℤ) = _
  rw [BitVec.toNat_xor]

/-- The foldr XOR over a list of nonnegative integers is nonnegative. -/
theorem foldXor_nonneg (l : List Std.I64) (hl : ∀ x ∈ l, 0 ≤ x.val) :
    0 ≤ (foldXor l).val := by
  induction l with
  | nil => simp [foldXor]
  | cons x xs ih =>
    have hx : 0 ≤ x.val := hl x (by simp)
    have hl' : ∀ y ∈ xs, 0 ≤ y.val := fun y hy => hl y (by simp [hy])
    have hxs : 0 ≤ (foldXor xs).val := ih hl'
    show 0 ≤ (x ^^^ foldXor xs).val
    exact xor_nonneg_of_nonneg hx hxs

/-- The main element-wise identity: the scalar value of the foldr XOR over a list
of nonnegative integers equals the natural-number foldr XOR of their values. -/
theorem foldXor_val_eq_foldXorNat (l : List Std.I64)
    (hl : ∀ x ∈ l, 0 ≤ x.val) :
    (foldXor l).val = ((foldXorNat l : Nat) : ℤ) := by
  induction l with
  | nil => simp [foldXor, foldXorNat]
  | cons x xs ih =>
    have hx : 0 ≤ x.val := hl x (by simp)
    have hl' : ∀ y ∈ xs, 0 ≤ y.val := fun y hy => hl y (by simp [hy])
    have hxs : 0 ≤ (foldXor xs).val := foldXor_nonneg xs hl'
    have heq : foldXor (x :: xs) = x ^^^ foldXor xs := rfl
    have hn : foldXorNat (x :: xs) = x.val.toNat ^^^ foldXorNat xs := rfl
    have hbv : (foldXor xs).bv.toNat = foldXorNat xs := by
      have h1 := val_eq_toNat_of_nonneg hxs
      have h2 := ih hl'
      have : ((foldXor xs).bv.toNat : ℤ) = (foldXorNat xs : ℤ) := by
        rw [← h1, h2]
      exact_mod_cast this
    have hxtoNat : x.val.toNat = x.bv.toNat := by
      have h := val_eq_toNat_of_nonneg hx
      have := congrArg Int.toNat h.symm
      simpa using this.symm
    rw [heq, hn, val_xor_of_nonneg hx hxs, hbv, hxtoNat]

@[simp] theorem foldXor_nil : foldXor ([] : List Std.I64) = 0#i64 := rfl

theorem foldXor_cons (x : Std.I64) (xs : List Std.I64) :
    foldXor (x :: xs) = x ^^^ foldXor xs := rfl

/-- One unfolding step of loop 0. -/
theorem xor_all_nums_loop0_step (nums1 : Slice Std.I64) (x : Std.I64) (i : Usize) :
    xor_all_nums_loop0 nums1 x i
      = ((xor_all_nums_loop0.body nums1 x i) >>= fun r => match r with
          | ControlFlow.cont y => xor_all_nums_loop0 nums1 y.1 y.2
          | ControlFlow.done y => ok y) := by
  unfold xor_all_nums_loop0
  rw [loop_eq (fun (xor11, i1) => xor_all_nums_loop0.body nums1 xor11 i1) (x, i)]
  simp only []
  congr 1
  funext r
  cases r with
  | cont y => rfl
  | done y => rfl

/-- The increment `i + 1#usize` in the Result monad reduces to `ok v` where the
natural-number value of `v` is `(i : Nat) + 1`, provided there is no overflow. -/
theorem usize_add_one_eq (i : Std.Usize)
    (h : (i : Nat) + 1 < 2 ^ (Std.UScalarTy.Usize).numBits) :
    ∃ v : Std.Usize, (i + 1#usize) = ok v ∧ ((v : Nat)) = (i : Nat) + 1 := by
  have hred : (Std.UScalar.tryMk Std.UScalarTy.Usize ((i:Nat) + ((1#usize : Std.UScalar Std.UScalarTy.Usize) : Nat)))
      = ok (Std.UScalar.ofNatCore ((i:Nat) + 1) h) := by
    unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    rw [dif_pos (by unfold Aeneas.Std.UScalar.check_bounds; simpa using h)]
    rfl
  refine ⟨Std.UScalar.ofNatCore ((i:Nat) + 1) h, ?_, ?_⟩
  · show Aeneas.Std.UScalar.add i (Std.Usize.ofNat 1 (by decide)) = _
    exact hred
  · rw [Std.UScalar.ofNatCore_val_eq]

/-- Reduction of one iteration of loop 0 when `i < len`. -/
theorem xor_all_nums_loop0_body_eq (nums1 : Slice Std.I64) (x : Std.I64) (i : Usize)
    (hi : (i : Nat) < nums1.val.length)
    (hov : (i : Nat) + 1 < 2 ^ (Std.UScalarTy.Usize).numBits) :
    ∃ inc : Std.Usize,
      xor_all_nums_loop0.body nums1 x i = ok (cont (x ^^^ (nums1.val[(i:Nat)]), inc)) ∧
      ((inc : Nat)) = (i : Nat) + 1 := by
  unfold xor_all_nums_loop0.body
  dsimp only
  have hi' : (i : Usize) < Slice.len nums1 := hi
  rw [if_pos hi']
  rw [index_usize_eq nums1 i hi]
  simp only [lift]
  obtain ⟨v, hv, hvNat⟩ := usize_add_one_eq i hov
  rw [hv, bind_ok, bind_ok, bind_ok]
  exact ⟨v, rfl, hvNat⟩

/-- Correctness of loop 0: it XORs all elements from index `i` to the end. -/
theorem xor_all_nums_loop0_eq (nums1 : Slice Std.I64)
    (helem : ∀ (i : Nat) (hi : i < nums1.val.length), 0 ≤ (nums1.val[i]).val)
    (x : Std.I64) (i : Usize) (hle : (i : Nat) ≤ nums1.val.length)
    (hs : nums1.val.length < 2 ^ (Std.UScalarTy.Usize).numBits) :
    xor_all_nums_loop0 nums1 x i = ok (x ^^^ foldXor (nums1.val.drop (i : Nat))) := by
  -- strong induction on the remaining length
  obtain ⟨n, hn⟩ : ∃ n, nums1.val.length = (i : Nat) + n := by
    exact ⟨nums1.val.length - (i : Nat), by omega⟩
  induction n generalizing i x with
  | zero =>
    -- i ≥ length, so drop i = []
    have hi : ¬ ((i : Usize) < nums1.len) := by
      show ¬ ((i : Nat) < nums1.val.length); omega
    rw [xor_all_nums_loop0_step]
    unfold xor_all_nums_loop0.body
    dsimp only
    have hdrop : nums1.val.drop (i : Nat) = [] := by
      apply List.drop_eq_nil_of_le; omega
    rw [hdrop, foldXor_nil]
    have hxz : x ^^^ (0#i64) = x := by
      apply I64.bv_eq_imp_eq_iff.mpr
      rw [bv_xor]
      exact BitVec.xor_zero
    rw [if_neg hi, bind_tc_ok, hxz]
  | succ n ih =>
    have hiNat : ((i : Nat) < nums1.val.length) := by omega
    have hi : ((i : Usize) < nums1.len) := hiNat
    have hov : (i : Nat) + 1 < 2 ^ (Std.UScalarTy.Usize).numBits := by omega
    rw [xor_all_nums_loop0_step]
    obtain ⟨inc, hbody, hincNat⟩ :=
      xor_all_nums_loop0_body_eq nums1 x i hiNat hov
    rw [hbody, bind_tc_ok]
    -- now goal: loop0 nums1 (x ^^^ elem) inc = ok (x ^^^ foldXor (drop i))
    show xor_all_nums_loop0 nums1 (x ^^^ nums1.val[(i:Nat)]) inc
      = ok (x ^^^ foldXor (nums1.val.drop (i : Nat)))
    have helem0 : 0 ≤ (nums1.val[(i:Nat)]).val := helem (i:Nat) hiNat
    have hinc_le : (inc : Nat) ≤ nums1.val.length := by omega
    have hrec := ih (x ^^^ nums1.val[(i:Nat)]) inc hinc_le
    have hdrop : nums1.val.drop (i : Nat)
        = nums1.val[(i:Nat)] :: nums1.val.drop (inc : Nat) := by
      have hd := List.drop_eq_getElem_cons (l := nums1.val) (i := (i:Nat)) hiNat
      rw [hd, hincNat]; rfl
    have hinc_n : nums1.val.length = (inc : Nat) + n := by omega
    have hrec := ih (x ^^^ nums1.val[(i:Nat)]) inc hinc_le hinc_n
    rw [hrec, hdrop, foldXor_cons]
    congr 1
    exact xor_assoc x (nums1.val[(i:Nat)]) (foldXor (nums1.val.drop (inc:Nat)))

/-- One unfolding step of loop 1. -/
theorem xor_all_nums_loop1_step (nums2 : Slice Std.I64) (x : Std.I64) (i : Usize) :
    xor_all_nums_loop1 nums2 x i
      = ((xor_all_nums_loop1.body nums2 x i) >>= fun r => match r with
          | ControlFlow.cont y => xor_all_nums_loop1 nums2 y.1 y.2
          | ControlFlow.done y => ok y) := by
  unfold xor_all_nums_loop1
  rw [loop_eq (fun (xor21, i1) => xor_all_nums_loop1.body nums2 xor21 i1) (x, i)]
  simp only []
  congr 1
  funext r
  cases r with
  | cont y => rfl
  | done y => rfl

/-- Reduction of one iteration of loop 1 when `i < len`. -/
theorem xor_all_nums_loop1_body_eq (nums2 : Slice Std.I64) (x : Std.I64) (i : Usize)
    (hi : (i : Nat) < nums2.val.length)
    (hov : (i : Nat) + 1 < 2 ^ (Std.UScalarTy.Usize).numBits) :
    ∃ inc : Std.Usize,
      xor_all_nums_loop1.body nums2 x i = ok (cont (x ^^^ (nums2.val[(i:Nat)]), inc)) ∧
      ((inc : Nat)) = (i : Nat) + 1 := by
  unfold xor_all_nums_loop1.body
  dsimp only
  have hi' : (i : Usize) < Slice.len nums2 := hi
  rw [if_pos hi']
  rw [index_usize_eq nums2 i hi]
  simp only [lift]
  obtain ⟨v, hv, hvNat⟩ := usize_add_one_eq i hov
  rw [hv, bind_ok, bind_ok, bind_ok]
  exact ⟨v, rfl, hvNat⟩

/-- Correctness of loop 1: it XORs all elements from index `i` to the end. -/
theorem xor_all_nums_loop1_eq (nums2 : Slice Std.I64)
    (helem : ∀ (i : Nat) (hi : i < nums2.val.length), 0 ≤ (nums2.val[i]).val)
    (x : Std.I64) (i : Usize) (hle : (i : Nat) ≤ nums2.val.length)
    (hs : nums2.val.length < 2 ^ (Std.UScalarTy.Usize).numBits) :
    xor_all_nums_loop1 nums2 x i = ok (x ^^^ foldXor (nums2.val.drop (i : Nat))) := by
  obtain ⟨n, hn⟩ : ∃ n, nums2.val.length = (i : Nat) + n := by
    exact ⟨nums2.val.length - (i : Nat), by omega⟩
  induction n generalizing i x with
  | zero =>
    have hi : ¬ ((i : Usize) < nums2.len) := by
      show ¬ ((i : Nat) < nums2.val.length); omega
    rw [xor_all_nums_loop1_step]
    unfold xor_all_nums_loop1.body
    dsimp only
    have hdrop : nums2.val.drop (i : Nat) = [] := by
      apply List.drop_eq_nil_of_le; omega
    rw [hdrop, foldXor_nil]
    have hxz : x ^^^ (0#i64) = x := by
      apply I64.bv_eq_imp_eq_iff.mpr
      rw [bv_xor]
      exact BitVec.xor_zero
    rw [if_neg hi, bind_tc_ok, hxz]
  | succ n ih =>
    have hiNat : ((i : Nat) < nums2.val.length) := by omega
    have hi : ((i : Usize) < nums2.len) := hiNat
    have hov : (i : Nat) + 1 < 2 ^ (Std.UScalarTy.Usize).numBits := by omega
    rw [xor_all_nums_loop1_step]
    obtain ⟨inc, hbody, hincNat⟩ :=
      xor_all_nums_loop1_body_eq nums2 x i hiNat hov
    rw [hbody, bind_tc_ok]
    show xor_all_nums_loop1 nums2 (x ^^^ nums2.val[(i:Nat)]) inc
      = ok (x ^^^ foldXor (nums2.val.drop (i : Nat)))
    have helem0 : 0 ≤ (nums2.val[(i:Nat)]).val := helem (i:Nat) hiNat
    have hinc_le : (inc : Nat) ≤ nums2.val.length := by omega
    have hrec := ih (x ^^^ nums2.val[(i:Nat)]) inc hinc_le
    have hdrop : nums2.val.drop (i : Nat)
        = nums2.val[(i:Nat)] :: nums2.val.drop (inc : Nat) := by
      have hd := List.drop_eq_getElem_cons (l := nums2.val) (i := (i:Nat)) hiNat
      rw [hd, hincNat]; rfl
    have hinc_n : nums2.val.length = (inc : Nat) + n := by omega
    have hrec := ih (x ^^^ nums2.val[(i:Nat)]) inc hinc_le hinc_n
    rw [hrec, hdrop, foldXor_cons]
    congr 1
    exact xor_assoc x (nums2.val[(i:Nat)]) (foldXor (nums2.val.drop (inc:Nat)))

/-- The scalar value of a `UScalar` is the natural-number value of its bit vector. -/
theorem usize_val_eq (u : Std.Usize) : (u : Nat) = u.bv.toNat := rfl

/-- Reducing `u % 2#usize` in the Result monad: it yields `ok v` where the value of
`v` is `(u : Nat) % 2`. -/
theorem usize_mod_two_eq_aux (u : Std.Usize) :
    ∃ v : Std.Usize, (u % 2#usize) = ok v ∧ ((v : Nat)) = (u : Nat) % 2 := by
  refine ⟨(⟨u.bv.umod (2#usize).bv⟩ : Std.UScalar Std.UScalarTy.Usize), ?_, ?_⟩
  · show Aeneas.Std.UScalar.rem u (2#usize) = _
    unfold Aeneas.Std.UScalar.rem
    rw [if_pos (by decide)]
  · show (u.bv.umod (2#usize).bv).toNat = (u : Nat) % 2
    have hnum : 2 ≤ 2 ^ (Std.UScalarTy.Usize).numBits := by
      have h32 : 1 ≤ (Std.UScalarTy.Usize).numBits := by
        rw [show (Std.UScalarTy.Usize).numBits = System.Platform.numBits from rfl]
        rcases System.Platform.numBits_eq with h | h <;> omega
      calc (2 : Nat) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (Std.UScalarTy.Usize).numBits := Nat.pow_le_pow_right (by norm_num) h32
    have h2 : ((2#usize : Std.Usize).bv).toNat = 2 := by decide
    rw [BitVec.umod_eq, BitVec.umod_def, usize_val_eq, BitVec.toNat_ofNat, h2]
    have hlt : u.bv.toNat % 2 < 2 ^ System.Platform.numBits := by
      have := Nat.mod_lt u.bv.toNat (show 0 < 2 by norm_num)
      have h32 : 1 ≤ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> omega
      omega
    rw [Nat.mod_eq_of_lt hlt]

end Aegis.XorAllNumsHelper

end -- Aegis.XorAllNumsHelper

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
    sorry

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
    intro r hr
    -- bounds: length ≤ 100000 < 2^32 ≤ 2^numBits
    have hnumBits : 32 ≤ (Std.UScalarTy.Usize).numBits := by
      rw [show (Std.UScalarTy.Usize).numBits = System.Platform.numBits from rfl]
      rcases System.Platform.numBits_eq with h | h <;> omega
    have hbound : ∀ (n : Nat), n ≤ 100000 →
        n < 2 ^ (Std.UScalarTy.Usize).numBits := by
      intro n hn
      calc n ≤ 100000 := hn
        _ < 2 ^ 32 := by norm_num
        _ ≤ 2 ^ (Std.UScalarTy.Usize).numBits := Nat.pow_le_pow_right (by norm_num) hnumBits
    have hs1 := hbound nums1.val.length hlen1_hi
    have hs2 := hbound nums2.val.length hlen2_hi
    -- reduce loop 0 and loop 1 at i = 0
    have hloop0 := Aegis.XorAllNumsHelper.xor_all_nums_loop0_eq nums1
      (fun i hi => (helem1 i hi).1) 0#i64 0#usize (by simp) hs1
    have hloop1 := Aegis.XorAllNumsHelper.xor_all_nums_loop1_eq nums2
      (fun j hj => (helem2 j hj).1) 0#i64 0#usize (by simp) hs2
    -- unfold the main function and reduce the bind chain
    unfold Aegis.XorAllNums.xor_all_nums at hr
    simp only [hloop0, hloop1, Aeneas.Std.bind_ok, bind_ok] at hr
    -- reduce the two `% 2` binds
    obtain ⟨v2, hv2, hv2nat⟩ := Aegis.XorAllNumsHelper.usize_mod_two_eq_aux nums2.len
    obtain ⟨v3, hv3, hv3nat⟩ := Aegis.XorAllNumsHelper.usize_mod_two_eq_aux nums1.len
    rw [hv2, hv3] at hr
    simp only [bind_ok] at hr
    -- parity equivalences
    have hlen2 : (nums2.len : Nat) = nums2.val.length := Slice.len_val nums2
    have hlen1 : (nums1.len : Nat) = nums1.val.length := Slice.len_val nums1
    have heq2 : (v2 = 1#usize) ↔ Odd nums2.val.length := by
      constructor
      · intro h
        have : (v2 : Nat) = 1 := by rw [h]; rfl
        rw [hv2nat, hlen2] at this
        exact Nat.odd_iff.mpr this
      · intro h
        have : (v2 : Nat) = 1 := by rw [hv2nat, hlen2, Nat.odd_iff.mp h]
        have h1 : ((1#usize : Std.Usize) : Nat) = 1 := rfl
        exact UScalar.val_eq_imp_iff.mpr (by rw [this, h1])
    have heq1 : (v3 = 1#usize) ↔ Odd nums1.val.length := by
      constructor
      · intro h
        have : (v3 : Nat) = 1 := by rw [h]; rfl
        rw [hv3nat, hlen1] at this
        exact Nat.odd_iff.mpr this
      · intro h
        have : (v3 : Nat) = 1 := by rw [hv3nat, hlen1, Nat.odd_iff.mp h]
        have h1 : ((1#usize : Std.Usize) : Nat) = 1 := rfl
        exact UScalar.val_eq_imp_iff.mpr (by rw [this, h1])
    -- case split on the two parity conditions
    have hd1 : List.drop (↑(0#usize : Std.Usize)) nums1.val = nums1.val := by
      simp
    have hd2 : List.drop (↑(0#usize : Std.Usize)) nums2.val = nums2.val := by
      simp
    -- xor with zero simplifies
    have hxz : ∀ a : Std.I64, (0#i64 : Std.I64) ^^^ a = a := by
      intro a
      apply I64.bv_eq_imp_eq_iff.mpr
      show ((0:BitVec 64) ^^^ a.bv) = a.bv
      rw [BitVec.xor_comm]
      exact BitVec.xor_zero
    -- nonnegativity of all elements, as a set-membership statement
    have hnn1 : ∀ x ∈ nums1.val, 0 ≤ x.val := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact (helem1 i hi).1
    have hnn2 : ∀ x ∈ nums2.val, 0 ≤ x.val := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact (helem2 j hj).1
    -- value of foldXor equals sliceXor (as Nat cast to Int)
    have hval1 : (Aegis.XorAllNumsHelper.foldXor nums1.val).val = (sliceXor nums1 : ℤ) := by
      have h := Aegis.XorAllNumsHelper.foldXor_val_eq_foldXorNat nums1.val hnn1
      show _ = ((sliceXor nums1 : Nat) : ℤ)
      rw [h]; rfl
    have hval2 : (Aegis.XorAllNumsHelper.foldXor nums2.val).val = (sliceXor nums2 : ℤ) := by
      have h := Aegis.XorAllNumsHelper.foldXor_val_eq_foldXorNat nums2.val hnn2
      show _ = ((sliceXor nums2 : Nat) : ℤ)
      rw [h]; rfl
    have nonneg_fold1 : 0 ≤ (Aegis.XorAllNumsHelper.foldXor nums1.val).val :=
      Aegis.XorAllNumsHelper.foldXor_nonneg nums1.val hnn1
    have nonneg_fold2 : 0 ≤ (Aegis.XorAllNumsHelper.foldXor nums2.val).val :=
      Aegis.XorAllNumsHelper.foldXor_nonneg nums2.val hnn2
    -- nat-level value of foldXor equals sliceXor
    have hnat1 : (Aegis.XorAllNumsHelper.foldXor nums1.val).bv.toNat = sliceXor nums1 := by
      have h1 := Aegis.XorAllNumsHelper.val_eq_toNat_of_nonneg nonneg_fold1
      have h2 := hval1
      have : ((Aegis.XorAllNumsHelper.foldXor nums1.val).bv.toNat : ℤ)
          = (sliceXor nums1 : ℤ) := by rw [← h1, h2]
      exact_mod_cast this
    have hnat2 : (Aegis.XorAllNumsHelper.foldXor nums2.val).bv.toNat = sliceXor nums2 := by
      have h1 := Aegis.XorAllNumsHelper.val_eq_toNat_of_nonneg nonneg_fold2
      have h2 := hval2
      have : ((Aegis.XorAllNumsHelper.foldXor nums2.val).bv.toNat : ℤ)
          = (sliceXor nums2 : ℤ) := by rw [← h1, h2]
      exact_mod_cast this
    -- now case split
    by_cases hc2 : v2 = 1#usize <;> by_cases hc3 : v3 = 1#usize
    · -- both odd: r = (0^^(0^^^X1)) ^^^ (0^^^X2) = X1 ^^^ X2
      simp only [if_pos hc2, if_pos hc3, bind_ok] at hr
      have hrval : r = Aegis.XorAllNumsHelper.foldXor nums1.val ^^^
          Aegis.XorAllNumsHelper.foldXor nums2.val := by
        have h := ok.injEq.mp hr
        rw [← h]
        simp only [hxz, hd1, hd2]
      rw [if_pos (heq2.mp hc2), if_pos (heq1.mp hc3)]
      rw [hrval, Aegis.XorAllNumsHelper.val_xor_of_nonneg nonneg_fold1 nonneg_fold2,
        hnat1, hnat2]
    · -- len2 odd, len1 even: r = (0^^(0^^^X1)) ^^^ 0 = X1
      simp only [if_pos hc2, if_neg hc3, bind_ok] at hr
      have hrval : r = Aegis.XorAllNumsHelper.foldXor nums1.val := by
        have h := ok.injEq.mp hr
        rw [← h]
        simp only [hxz, hd1]
      rw [if_pos (heq2.mp hc2), if_neg (heq1.not.mp hc3)]
      rw [hrval]
      simp only [Nat.xor_zero]
      rw [hval1]
    · -- len2 even, len1 odd: r = 0 ^^^ (0^^^X2) = X2
      simp only [if_neg hc2, if_pos hc3, bind_ok] at hr
      have hrval : r = Aegis.XorAllNumsHelper.foldXor nums2.val := by
        have h := ok.injEq.mp hr
        rw [← h]
        simp only [hxz, hd2]
      rw [if_neg (heq2.not.mp hc2), if_pos (heq1.mp hc3)]
      rw [hrval]
      simp only [Nat.zero_xor, Nat.cast_zero]
      rw [hval2]
    · -- neither odd: r = 0
      simp only [if_neg hc2, if_neg hc3, bind_ok] at hr
      have hrval : r = 0#i64 := (ok.injEq.mp hr).symm
      rw [if_neg (heq2.not.mp hc2), if_neg (heq1.not.mp hc3)]
      rw [hrval]
      simp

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
