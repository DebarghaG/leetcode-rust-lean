import Aegis.XorAllNums.Code.Funs

/-
Proof of `spec_6` (bitwise-xor-of-all-pairings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Proofs.XorLoop

open Aeneas Aeneas.Std Result

namespace Aegis.XorAllNums

/-- `check_bounds` evaluates to `true` when the value is in range. -/
theorem check_bounds_true (ty : UScalarTy) (x : ℕ) (h : x < 2 ^ ty.numBits) :
    UScalar.check_bounds ty x = true := by
  unfold UScalar.check_bounds
  simp [h]

/-- Value of `i + 1#usize` as a Result tree, when in range. -/
theorem usAdd_one (i : Std.Usize)
    (h : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Aeneas.Std.Result Std.Usize)
      = ok (Std.Usize.ofNatCore ((i:Nat) + 1) h) := by
  show UScalar.add i (1#usize) = _
  show UScalar.tryMk UScalarTy.Usize ((i:Nat) + 1) = _
  unfold UScalar.tryMk
  show Result.ofOption (UScalar.tryMkOpt UScalarTy.Usize ((i:Nat) + 1)) _ = _
  rw [UScalar.tryMkOpt, dif_pos (check_bounds_true _ _ h)]
  rfl

/-- `index_usize` returns the element when the index is in range. -/
theorem index_usize_eq_ok (s : Slice Std.I64) (i : Std.Usize)
    (h : (i:Nat) < s.val.length) :
    Slice.index_usize s i = ok s.val[(i:Nat)] := by
  unfold Slice.index_usize
  cases hget : s.val[(i:Nat)]? with
  | none =>
    rw [List.getElem?_eq_none_iff] at hget
    exact absurd hget (not_le.mpr h)
  | some x =>
    have hx : x = s.val[(i:Nat)] := by
      have heq := List.getElem?_eq_getElem h
      rw [hget] at heq
      exact Option.some.inj heq
    simp only [hx]

/-- Value of loop0 body when the index is in range. -/
theorem loop0_body_eq (nums1 : Slice Std.I64) (xor1 : Std.I64) (i : Std.Usize)
    (hlt : (i:Nat) < nums1.val.length)
    (h : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    xor_all_nums_loop0.body nums1 xor1 i
      = ok (ControlFlow.cont
          (xor1 ^^^ nums1.val[(i:Nat)],
            Std.Usize.ofNatCore ((i:Nat) + 1) h)) := by
  unfold xor_all_nums_loop0.body
  show (if i < Slice.len nums1 then (do
      let i2 ← Slice.index_usize nums1 i
      let xor11 ← lift (xor1 ^^^ i2)
      let i3 ← i + 1#usize
      ok (ControlFlow.cont (xor11, i3)))
    else ok (ControlFlow.done xor1)) = _
  rw [if_pos (by exact_mod_cast hlt)]
  rw [index_usize_eq_ok nums1 i hlt]
  show ((ok (nums1.val[(i:Nat)] : Std.I64) : Aeneas.Std.Result _) >>= fun i2 =>
      (ok (xor1 ^^^ i2) : Aeneas.Std.Result _) >>= fun xor11 =>
        (i + 1#usize : Aeneas.Std.Result _) >>= fun i3 =>
          ok (ControlFlow.cont (xor11, i3))) = _
  rw [bind_tc_ok, bind_tc_ok, usAdd_one i h]
  show ((ok (Std.Usize.ofNatCore ((i:Nat)+1) h) : Aeneas.Std.Result _) >>= fun i3 =>
      ok (ControlFlow.cont (xor1 ^^^ nums1.val[(i:Nat)], i3))) = _
  rw [bind_tc_ok]

/-- Value of loop0 body when the index is out of range. -/
theorem loop0_body_eq_done (nums1 : Slice Std.I64) (xor1 : Std.I64) (i : Std.Usize)
    (hlt : ¬ (i:Nat) < nums1.val.length) :
    xor_all_nums_loop0.body nums1 xor1 i
      = ok (ControlFlow.done xor1) := by
  unfold xor_all_nums_loop0.body
  show (if i < Slice.len nums1 then (do
      let i2 ← Slice.index_usize nums1 i
      let xor11 ← lift (xor1 ^^^ i2)
      let i3 ← i + 1#usize
      ok (ControlFlow.cont (xor11, i3)))
    else ok (ControlFlow.done xor1)) = _
  rw [if_neg (by exact fun hc => hlt (by exact_mod_cast hc))]

/-- Unfolding one step of loop0 when out of range. -/
theorem loop0_done (nums1 : Slice Std.I64) (xor1 : Std.I64) (i : Std.Usize)
    (hlt : ¬ (i:Nat) < nums1.val.length) :
    xor_all_nums_loop0 nums1 xor1 i = ok xor1 := by
  show Aeneas.Std.loop
    (fun (p : Std.I64 × Std.Usize) => xor_all_nums_loop0.body nums1 p.1 p.2) (xor1, i) = _
  unfold Aeneas.Std.loop
  rw [loop0_body_eq_done nums1 xor1 i hlt, Std.pure_bind]

/-- Unfolding one step of loop0 when in range. -/
theorem loop0_step (nums1 : Slice Std.I64) (xor1 : Std.I64) (i : Std.Usize)
    (hlt : (i:Nat) < nums1.val.length)
    (h : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    xor_all_nums_loop0 nums1 xor1 i
      = xor_all_nums_loop0 nums1 (xor1 ^^^ nums1.val[(i:Nat)])
          (Std.Usize.ofNatCore ((i:Nat) + 1) h) := by
  show Aeneas.Std.loop
    (fun (p : Std.I64 × Std.Usize) => xor_all_nums_loop0.body nums1 p.1 p.2) (xor1, i) = _
  unfold Aeneas.Std.loop
  rw [loop0_body_eq nums1 xor1 i hlt h, Std.pure_bind]
  rfl

/-- XOR of all elements of `nums1` starting from index `m`. -/
def suffixXor (nums1 : Slice Std.I64) (m : Nat) : Std.I64 :=
  (nums1.val.drop m).foldr (· ^^^ ·) (0#i64)

theorem i64_xor_assoc (a b c : Std.I64) :
    (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply I64.bv_eq_imp_eq_iff.mpr
  simp only [IScalar.bv_xor, BitVec.xor_assoc]

theorem i64_zero_bv : (0#i64 : Std.I64).bv = 0 := by
  simp only [IScalarTy.I64_numBits_eq, Bvify.I64.IScalar_bv, I64.ofInt_bv,
    BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat]

theorem i64_xor_zero (a : Std.I64) : a ^^^ (0#i64) = a := by
  apply I64.bv_eq_imp_eq_iff.mpr
  rw [IScalar.bv_xor, i64_zero_bv]
  simp

theorem i64_zero_xor (a : Std.I64) : (0#i64) ^^^ a = a := by
  apply I64.bv_eq_imp_eq_iff.mpr
  rw [IScalar.bv_xor, i64_zero_bv]
  simp

/-- The loop0 computes the XOR of the suffix of elements from index `i`. -/
theorem loop0_value (nums1 : Slice Std.I64) (n : Nat) (xor1 : Std.I64) (i : Std.Usize)
    (hi : (i:Nat) + n = nums1.val.length)
    (hlen : nums1.val.length < 2 ^ UScalarTy.Usize.numBits) :
    xor_all_nums_loop0 nums1 xor1 i
      = ok (xor1 ^^^ suffixXor nums1 (i:Nat)) := by
  induction n generalizing i xor1 with
  | zero =>
    -- i ≥ len, loop terminates
    have hlt : ¬ (i:Nat) < nums1.val.length := by omega
    rw [loop0_done nums1 xor1 i hlt]
    have hdrop : nums1.val.drop (i:Nat) = [] := by
      apply List.drop_eq_nil_of_le
      omega
    simp only [suffixXor, hdrop, List.foldr_nil]
    exact congrArg ok (i64_xor_zero xor1).symm
  | succ k ih =>
    have hlt : (i:Nat) < nums1.val.length := by omega
    have h : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
    rw [loop0_step nums1 xor1 i hlt h]
    -- new index
    set i' : Std.Usize := Std.Usize.ofNatCore ((i:Nat) + 1) h with hi'
    have hi'nat : (i':Nat) = (i:Nat) + 1 := by
      simp [hi']
    -- relate suffixXor at i and i+1
    have hdropcons : nums1.val.drop (i:Nat)
        = nums1.val[(i:Nat)] :: nums1.val.drop ((i:Nat)+1) :=
      List.drop_eq_getElem_cons hlt
    have hrec : (i':Nat) + k = nums1.val.length := by rw [hi'nat]; omega
    rw [ih (xor1 ^^^ nums1.val[(i:Nat)]) (i := i') hrec]
    rw [hi'nat]
    simp only [suffixXor]
    rw [hdropcons]
    simp only [List.foldr_cons]
    exact congrArg ok (i64_xor_assoc _ _ _)

/-- Value of loop1 body when the index is in range. -/
theorem loop1_body_eq (nums2 : Slice Std.I64) (xor2 : Std.I64) (j : Std.Usize)
    (hlt : (j:Nat) < nums2.val.length)
    (h : (j:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    xor_all_nums_loop1.body nums2 xor2 j
      = ok (ControlFlow.cont
          (xor2 ^^^ nums2.val[(j:Nat)],
            Std.Usize.ofNatCore ((j:Nat) + 1) h)) := by
  unfold xor_all_nums_loop1.body
  show (if j < Slice.len nums2 then (do
      let i1 ← Slice.index_usize nums2 j
      let xor21 ← lift (xor2 ^^^ i1)
      let j1 ← j + 1#usize
      ok (ControlFlow.cont (xor21, j1)))
    else ok (ControlFlow.done xor2)) = _
  rw [if_pos (by exact_mod_cast hlt)]
  rw [index_usize_eq_ok nums2 j hlt]
  show ((ok (nums2.val[(j:Nat)] : Std.I64) : Aeneas.Std.Result _) >>= fun i1 =>
      (ok (xor2 ^^^ i1) : Aeneas.Std.Result _) >>= fun xor21 =>
        (j + 1#usize : Aeneas.Std.Result _) >>= fun j1 =>
          ok (ControlFlow.cont (xor21, j1))) = _
  rw [bind_tc_ok, bind_tc_ok, usAdd_one j h]
  show ((ok (Std.Usize.ofNatCore ((j:Nat)+1) h) : Aeneas.Std.Result _) >>= fun j1 =>
      ok (ControlFlow.cont (xor2 ^^^ nums2.val[(j:Nat)], j1))) = _
  rw [bind_tc_ok]

/-- Value of loop1 body when the index is out of range. -/
theorem loop1_body_eq_done (nums2 : Slice Std.I64) (xor2 : Std.I64) (j : Std.Usize)
    (hlt : ¬ (j:Nat) < nums2.val.length) :
    xor_all_nums_loop1.body nums2 xor2 j
      = ok (ControlFlow.done xor2) := by
  unfold xor_all_nums_loop1.body
  show (if j < Slice.len nums2 then (do
      let i1 ← Slice.index_usize nums2 j
      let xor21 ← lift (xor2 ^^^ i1)
      let j1 ← j + 1#usize
      ok (ControlFlow.cont (xor21, j1)))
    else ok (ControlFlow.done xor2)) = _
  rw [if_neg (by exact fun hc => hlt (by exact_mod_cast hc))]

/-- Unfolding one step of loop1 when out of range. -/
theorem loop1_done (nums2 : Slice Std.I64) (xor2 : Std.I64) (j : Std.Usize)
    (hlt : ¬ (j:Nat) < nums2.val.length) :
    xor_all_nums_loop1 nums2 xor2 j = ok xor2 := by
  show Aeneas.Std.loop
    (fun (p : Std.I64 × Std.Usize) => xor_all_nums_loop1.body nums2 p.1 p.2) (xor2, j) = _
  unfold Aeneas.Std.loop
  rw [loop1_body_eq_done nums2 xor2 j hlt, Std.pure_bind]

/-- Unfolding one step of loop1 when in range. -/
theorem loop1_step (nums2 : Slice Std.I64) (xor2 : Std.I64) (j : Std.Usize)
    (hlt : (j:Nat) < nums2.val.length)
    (h : (j:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    xor_all_nums_loop1 nums2 xor2 j
      = xor_all_nums_loop1 nums2 (xor2 ^^^ nums2.val[(j:Nat)])
          (Std.Usize.ofNatCore ((j:Nat) + 1) h) := by
  show Aeneas.Std.loop
    (fun (p : Std.I64 × Std.Usize) => xor_all_nums_loop1.body nums2 p.1 p.2) (xor2, j) = _
  unfold Aeneas.Std.loop
  rw [loop1_body_eq nums2 xor2 j hlt h, Std.pure_bind]
  rfl

/-- The loop1 computes the XOR of the suffix of elements from index `j`. -/
theorem loop1_value (nums2 : Slice Std.I64) (n : Nat) (xor2 : Std.I64) (j : Std.Usize)
    (hi : (j:Nat) + n = nums2.val.length)
    (hlen : nums2.val.length < 2 ^ UScalarTy.Usize.numBits) :
    xor_all_nums_loop1 nums2 xor2 j
      = ok (xor2 ^^^ suffixXor nums2 (j:Nat)) := by
  induction n generalizing j xor2 with
  | zero =>
    have hlt : ¬ (j:Nat) < nums2.val.length := by omega
    rw [loop1_done nums2 xor2 j hlt]
    have hdrop : nums2.val.drop (j:Nat) = [] := by
      apply List.drop_eq_nil_of_le
      omega
    simp only [suffixXor, hdrop, List.foldr_nil]
    exact congrArg ok (i64_xor_zero xor2).symm
  | succ k ih =>
    have hlt : (j:Nat) < nums2.val.length := by omega
    have h : (j:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
    rw [loop1_step nums2 xor2 j hlt h]
    set j' : Std.Usize := Std.Usize.ofNatCore ((j:Nat) + 1) h with hj'
    have hj'nat : (j':Nat) = (j:Nat) + 1 := by
      simp [hj']
    have hdropcons : nums2.val.drop (j:Nat)
        = nums2.val[(j:Nat)] :: nums2.val.drop ((j:Nat)+1) :=
      List.drop_eq_getElem_cons hlt
    have hrec : (j':Nat) + k = nums2.val.length := by rw [hj'nat]; omega
    rw [ih (xor2 ^^^ nums2.val[(j:Nat)]) (j := j') hrec]
    rw [hj'nat]
    simp only [suffixXor]
    rw [hdropcons]
    simp only [List.foldr_cons]
    exact congrArg ok (i64_xor_assoc _ _ _)

/-- Value of the monadic `% 2#usize` result on a `Usize`. -/
theorem us_mod_two_val (i : Std.Usize) :
    ((i.bv.umod (2#usize).bv#uscalar : Std.Usize)).val = i.val % 2 := by
  have h1 : ((i.bv.umod (2#usize).bv#uscalar : Std.Usize)).val
      = (i.bv.umod (2#usize).bv).toNat := rfl
  have h2 : (i.bv.umod (2#usize).bv).toNat = i.bv.toNat % (2#usize).bv.toNat :=
    BitVec.toNat_umod
  rw [h1, h2, UScalar.bv_toNat]
  congr 1

/-- The monadic `% 2#usize` on a `Usize`, when the value is odd, yields `ok 1#usize`. -/
theorem us_mod_two_eq_one (i : Std.Usize) (h : Odd i.val) :
    (i % 2#usize : Aeneas.Std.Result Std.Usize) = ok 1#usize := by
  show i.rem 2#usize = _
  unfold Aeneas.Std.UScalar.rem
  rw [if_pos (by decide)]
  apply congrArg
  apply UScalar.val_eq_imp_iff.mpr
  rw [us_mod_two_val]
  exact Nat.odd_iff.mp h

/-- The monadic `% 2#usize` on a `Usize`, when the value is even, yields `ok 0#usize`. -/
theorem us_mod_two_eq_zero (i : Std.Usize) (h : Even i.val) :
    (i % 2#usize : Aeneas.Std.Result Std.Usize) = ok 0#usize := by
  show i.rem 2#usize = _
  unfold Aeneas.Std.UScalar.rem
  rw [if_pos (by decide)]
  apply congrArg
  apply UScalar.val_eq_imp_iff.mpr
  rw [us_mod_two_val]
  exact Nat.even_iff.mp h

/-- `0 ≤ x.val` iff the most significant bit of the underlying bit vector is clear. -/
theorem i64_nonneg_iff_msb (x : Std.I64) :
    0 ≤ x.val ↔ x.bv.msb = false := by
  have hv : x.val = (x.bv.toInt : ℤ) := rfl
  constructor
  · intro h
    by_contra hmsb
    have : x.bv.msb = true := by simpa using hmsb
    have := BitVec.toInt_neg_of_msb_true this
    rw [hv] at h
    omega
  · intro hmsb
    have : x.bv.toInt = (x.bv.toNat : ℤ) := BitVec.toInt_eq_toNat_of_msb hmsb
    rw [hv, this]
    exact Int.natCast_nonneg _

/-- The underlying bit vector of a nonnegative `Std.I64` has its most significant bit
    clear. -/
theorem i64_val_toNat_of_nonneg (x : Std.I64) (hx : 0 ≤ x.val) :
    x.val.toNat = x.bv.toNat := by
  have hv : x.val = (x.bv.toInt : ℤ) := rfl
  have hmsb : x.bv.msb = false := (i64_nonneg_iff_msb x).mp hx
  have h : x.bv.toInt = (x.bv.toNat : ℤ) := BitVec.toInt_eq_toNat_of_msb hmsb
  rw [hv, h]
  omega

/-- Bitwise XOR of two nonnegative `Std.I64`s is nonnegative. -/
theorem i64_xor_nonneg (x y : Std.I64) (hx : 0 ≤ x.val) (hy : 0 ≤ y.val) :
    0 ≤ (x ^^^ y).val := by
  rw [i64_nonneg_iff_msb]
  have hxy : I64.bv (x ^^^ y) = x.bv ^^^ y.bv := IScalar.bv_xor x y
  rw [hxy, BitVec.msb_xor]
  have hx' : x.bv.msb = false := (i64_nonneg_iff_msb x).mp hx
  have hy' : y.bv.msb = false := (i64_nonneg_iff_msb y).mp hy
  rw [hx', hy']
  decide

/-- Bitwise XOR of two nonnegative `Std.I64`s behaves, on `toNat`, like bitwise XOR
    of their natural-number values. -/
theorem i64_xor_val_toNat (x y : Std.I64) (hx : 0 ≤ x.val) (hy : 0 ≤ y.val) :
    (x ^^^ y).val.toNat = x.val.toNat ^^^ y.val.toNat := by
  have hxy : 0 ≤ (x ^^^ y).val := i64_xor_nonneg x y hx hy
  rw [i64_val_toNat_of_nonneg _ hxy, i64_val_toNat_of_nonneg _ hx,
    i64_val_toNat_of_nonneg _ hy]
  show (x.bv ^^^ y.bv).toNat = x.bv.toNat ^^^ y.bv.toNat
  exact BitVec.toNat_xor x.bv y.bv

/-- The `foldr` of XOR over a list of nonnegative `Std.I64`, with a nonnegative
    accumulator, stays nonnegative. -/
theorem i64_foldr_xor_nonneg (l : List Std.I64) (acc : Std.I64)
    (hacc : 0 ≤ acc.val) (hl : ∀ x ∈ l, 0 ≤ x.val) :
    0 ≤ (l.foldr (· ^^^ ·) acc).val := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a t ih =>
    rw [List.foldr_cons]
    have ha : 0 ≤ a.val := hl a (List.mem_cons_self)
    have ht : ∀ x ∈ t, 0 ≤ x.val := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    exact i64_xor_nonneg a _ ha (ih acc hacc ht)

/-- The `foldr` of XOR over a list of nonnegative `Std.I64`, read on `toNat`, equals
    the `foldr` of XOR over the list of natural-number values. -/
theorem i64_foldr_xor_toNat (l : List Std.I64) (acc : Std.I64)
    (hacc : 0 ≤ acc.val) (hl : ∀ x ∈ l, 0 ≤ x.val) :
    (l.foldr (· ^^^ ·) acc).val.toNat
      = (l.map (fun x => x.val.toNat)).foldr (fun x a => x ^^^ a) acc.val.toNat := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    have ha : 0 ≤ a.val := hl a (List.mem_cons_self)
    have ht : ∀ x ∈ t, 0 ≤ x.val := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hacc_t : 0 ≤ (t.foldr (· ^^^ ·) acc).val :=
      i64_foldr_xor_nonneg t acc hacc ht
    simp only [List.foldr_cons, List.map_cons]
    rw [i64_xor_val_toNat a _ ha hacc_t, ih acc hacc ht]

/-- A bound: lengths up to `100000` are below `2 ^ numBits`. -/
theorem small_lt_two_pow_numBits (n : Nat) (hn : n ≤ 100000) :
    n < 2 ^ UScalarTy.Usize.numBits := by
  have hlb : 32 ≤ UScalarTy.Usize.numBits := System.Platform.le_numBits
  have h1 : n < 2 ^ 32 := by omega
  have h2 : (2 : Nat) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
    Nat.pow_le_pow_right (by norm_num) hlb
  omega

theorem ok_injective {α : Type} {a b : α}
    (h : (ok a : Aeneas.Std.Result α) = ok b) : a = b := by
  unfold Aeneas.Std.Result at h
  exact Data.Coinductive.ret_inj.mp h

end Aegis.XorAllNums

end -- Proofs.XorLoop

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
    intro r hr
    have hlen1 : nums1.val.length < 2 ^ UScalarTy.Usize.numBits :=
      Aegis.XorAllNums.small_lt_two_pow_numBits _ hlen1_hi
    have hlen2 : nums2.val.length < 2 ^ UScalarTy.Usize.numBits :=
      Aegis.XorAllNums.small_lt_two_pow_numBits _ hlen2_hi
    have hloop0 : Aegis.XorAllNums.xor_all_nums_loop0 nums1 0#i64 0#usize
        = ok (0#i64 ^^^ Aegis.XorAllNums.suffixXor nums1 0) := by
      have := Aegis.XorAllNums.loop0_value nums1 nums1.val.length 0#i64 0#usize
        (by simp) hlen1
      simpa using this
    have hloop1 : Aegis.XorAllNums.xor_all_nums_loop1 nums2 0#i64 0#usize
        = ok (0#i64 ^^^ Aegis.XorAllNums.suffixXor nums2 0) := by
      have := Aegis.XorAllNums.loop1_value nums2 nums2.val.length 0#i64 0#usize
        (by simp) hlen2
      simpa using this
    have hpar2 : ((Slice.len nums2 : Std.Usize) % 2#usize : Aeneas.Std.Result Std.Usize)
        = ok 1#usize := by
      apply Aegis.XorAllNums.us_mod_two_eq_one
      show Odd (Slice.len nums2).val
      rw [Slice.len_val]
      exact hlen2_odd
    have hpar1 : ((Slice.len nums1 : Std.Usize) % 2#usize : Aeneas.Std.Result Std.Usize)
        = ok 0#usize := by
      apply Aegis.XorAllNums.us_mod_two_eq_zero
      show Even (Slice.len nums1).val
      rw [Slice.len_val]
      exact hlen1_even
    have hmain : Aegis.XorAllNums.xor_all_nums nums1 nums2
        = ok (0#i64 ^^^ (0#i64 ^^^ Aegis.XorAllNums.suffixXor nums1 0)) := by
      simp only [Aegis.XorAllNums.xor_all_nums, hloop0, hloop1, Std.pure_bind,
        hpar2, hpar1, if_true]
      rw [if_neg (by decide)]
    rw [hmain] at hr
    have hassoc : (0#i64 ^^^ (0#i64 ^^^ Aegis.XorAllNums.suffixXor nums1 0))
        = Aegis.XorAllNums.suffixXor nums1 0 := by
      rw [Aegis.XorAllNums.i64_zero_xor, Aegis.XorAllNums.i64_zero_xor]
    have hval : (0#i64 ^^^ (0#i64 ^^^ Aegis.XorAllNums.suffixXor nums1 0)).val.toNat
        = sliceXor nums1 := by
      rw [hassoc]
      show (Aegis.XorAllNums.suffixXor nums1 0).val.toNat = xorAll (vals nums1)
      have hdrop0 : nums1.val.drop 0 = nums1.val := List.drop_zero
      have hnonneg : ∀ x ∈ nums1.val, 0 ≤ x.val := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        exact (helem1 i hi).1
      have hfold := Aegis.XorAllNums.i64_foldr_xor_toNat nums1.val 0#i64
        (by simp) hnonneg
      simp only [Aegis.XorAllNums.suffixXor, hdrop0] at hfold ⊢
      rw [hfold]
      rfl
    -- goal: ↑r = ↑(sliceXor nums1)
    have heqr : (0#i64 ^^^ (0#i64 ^^^ Aegis.XorAllNums.suffixXor nums1 0)) = r := by
      exact Aegis.XorAllNums.ok_injective hr
    have hr_eq : r = Aegis.XorAllNums.suffixXor nums1 0 := by
      rw [← heqr, hassoc]
    have hrt : r.val.toNat = sliceXor nums1 := by rw [← heqr]; exact hval
    have hrnn : 0 ≤ r.val := by
      rw [hr_eq]
      exact Aegis.XorAllNums.i64_foldr_xor_nonneg nums1.val 0#i64
        (by simp) (by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          exact (helem1 i hi).1)
    have hval_eq : r.val = (r.val.toNat : ℤ) := by
      have h := Int.toNat_of_nonneg hrnn
      omega
    rw [hval_eq, hrt]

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
