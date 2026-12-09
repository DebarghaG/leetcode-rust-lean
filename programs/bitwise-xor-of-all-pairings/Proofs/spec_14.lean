import Aegis.XorAllNums.Code.Funs

/-
Proof of `spec_14` (bitwise-xor-of-all-pairings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.XorAllNums.XorAllNumsDev

/-!
# Helper lemmas for `Aegis.XorAllNums.xor_all_nums`

These compute the value of the two loops as folds over the slice data, and give
a closed-form description of `xor_all_nums` depending only on the lengths and
the two XOR totals.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.XorAllNumsDev

open Aegis.XorAllNums

theorem numBits_ge : (100000 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
  show (100000 : Nat) < 2 ^ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num

theorem slice_len_eq_of_val_length_eq (s t : Slice Std.I64)
    (h : s.val.length = t.val.length) (hs : s.val.length < 2 ^ UScalarTy.Usize.numBits) :
    s.len = t.len :=
  Usize.ofNatCore.congr_simp s.val.length t.val.length h (Slice.len._proof_2 s)

theorem i64_xor_comm (a b : Std.I64) : a ^^^ b = b ^^^ a := by
  have h : (a ^^^ b).bv = (b ^^^ a).bv := by
    show (a.bv) ^^^ (b.bv) = (b.bv) ^^^ (a.bv)
    exact BitVec.xor_comm (a.bv) (b.bv)
  exact (I64.eq_equiv_bv_eq _ _).mpr h

theorem i64_xor_assoc (a b c : Std.I64) :
    (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  have h : ((a ^^^ b) ^^^ c).bv = (a ^^^ (b ^^^ c)).bv := by
    show ((a.bv) ^^^ (b.bv)) ^^^ (c.bv) = (a.bv) ^^^ ((b.bv) ^^^ (c.bv))
    exact BitVec.xor_assoc _ _ _
  exact (I64.eq_equiv_bv_eq _ _).mpr h

/-- The `Std.I64` zero used by the loops. -/
def i64z : Std.I64 := (0#i64)

theorem i64z_xor (a : Std.I64) : i64z ^^^ a = a := by
  have h : (i64z ^^^ a).bv = a.bv := by
    show (i64z.bv) ^^^ (a.bv) = a.bv
    show (0 : BitVec 64) ^^^ (a.bv) = a.bv
    exact BitVec.zero_xor
  exact (I64.eq_equiv_bv_eq _ _).mpr h

/-- Foldr XOR over a list of `Std.I64`. -/
def xorAll64 (l : List Std.I64) : Std.I64 :=
  l.foldr (fun x acc => x ^^^ acc) i64z

theorem index_usize_eq (s : Slice Std.I64) (j : Std.Usize) (h : j < s.len) :
    s.index_usize j = ok (s.val[j.val]) := by
  have hjn : (j : Nat) < s.val.length := by
    have : (j : Nat) < s.len := by simpa [Slice.len] using h
    exact this
  unfold Slice.index_usize
  have key : s[j]? = some (s.val[j.val]) := by
    apply Eq.symm
    apply (some_getElem_eq_getElem?_iff _).mpr
    trivial
  rw [key]
  rfl

theorem lift_eq (x : α) : lift x = ok x := rfl

theorem uscalar_succ_eq (j : Std.Usize) (h : (j : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (j + 1#usize : Result (UScalar UScalarTy.Usize))
      = ok (⟨(j : Nat) + 1, h⟩ : UScalar UScalarTy.Usize) := by
  unfold instHAddUScalarResult
  have hb : UScalar.check_bounds UScalarTy.Usize ((j : Nat) + (↑(1#usize) : Nat)) = true := by
    simp only [UScalar.check_bounds, decide_eq_true_eq]
    have hone : (↑(1#usize) : Nat) = 1 := rfl
    rw [hone]; exact h
  simp only [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, Result.ofOption, hb, _root_.dite_true]
  rfl

theorem body_pos (nums2 : Slice Std.I64) (xor2 : Std.I64) (j : Std.Usize)
    (hcond : j < nums2.len) (j1 : Std.Usize) (hj1 : (j + 1#usize : Result (UScalar UScalarTy.Usize))
      = ok j1) :
    xor_all_nums_loop1.body nums2 xor2 j
      = ok (ControlFlow.cont (xor2 ^^^ nums2.val[j.val], j1)) := by
  have hjn : (j : Nat) < nums2.val.length := by
    have : (j : Nat) < nums2.len := by simpa [Slice.len] using hcond
    exact this
  unfold xor_all_nums_loop1.body
  rw [index_usize_eq nums2 j hcond, hj1, if_pos hcond]
  simp only [lift_eq]
  simp

theorem loop1_probe (nums2 : Slice Std.I64) (a : Std.I64) (i : Std.Usize) :
    xor_all_nums_loop1 nums2 a i = Aeneas.Std.loop
      (fun (x : Std.I64 × Std.Usize) =>
        match x with
        | (xor21, j1) => xor_all_nums_loop1.body nums2 xor21 j1) (a, i) := rfl

theorem loop1_eq (nums2 : Slice Std.I64)
    (hlen : nums2.val.length < 2 ^ UScalarTy.Usize.numBits) :
    ∀ (xor2 : Std.I64) (j : Std.Usize) (m : Nat),
      nums2.val.length = (j : Nat) + m →
      xor_all_nums_loop1 nums2 xor2 j = ok (xor2 ^^^ xorAll64 (nums2.val.drop (j : Nat))) := by
  intro xor2 j m
  induction m generalizing xor2 j with
  | zero =>
    intro hj
    -- j = length, drop is empty
    have hjlen : (j : Nat) = nums2.val.length := by omega
    have hdrop : List.drop (j : Nat) nums2.val = [] :=
      List.drop_eq_nil_of_le (by omega)
    have hcond : ¬ (j < nums2.len) := by
      intro hlt
      have : (j : Nat) < (nums2.val.length) := by
        simpa [Slice.len] using hlt
      omega
    unfold xor_all_nums_loop1 Aeneas.Std.loop xor_all_nums_loop1.body
    simp only [if_neg hcond, hdrop, xorAll64, List.foldr_nil]
    simp
    rw [i64_xor_comm, i64z_xor]
  | succ k ih =>
    intro hj
    have hcond : j < nums2.len := by
      have : (j : Nat) < (nums2.val.length) := by omega
      simpa [Slice.len] using this
    have hjlt : (j : Nat) < nums2.val.length := by omega
    -- bound facts
    have hbound : (j : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have := hlen; omega
    -- the successor index
    set j1 : UScalar UScalarTy.Usize := (⟨(j : Nat) + 1, hbound⟩ : UScalar UScalarTy.Usize)
      with hj1def
    have hj1val : (j1 : Nat) = (j : Nat) + 1 := rfl
    have hj1 : (j + 1#usize : Result (UScalar UScalarTy.Usize)) = ok j1 :=
      uscalar_succ_eq j hbound
    -- IH at the new index
    have key := ih (xor2 ^^^ nums2.val[j.val]) j1 (by rw [hj1val]; omega)
    -- goal LHS: unfold loop one step, reduce body of the first iteration
    unfold xor_all_nums_loop1 Aeneas.Std.loop
    have hstep : (match (xor2, j) with
            | (xor21, j1) => xor_all_nums_loop1.body nums2 xor21 j1)
          = ok (ControlFlow.cont (xor2 ^^^ nums2.val[j.val], j1)) :=
      body_pos nums2 xor2 j hcond j1 hj1
    simp only [hstep]
    -- reduce the monadic bind + match of loop
    simp only [bind_ok]
    -- now goal LHS should be loop1 in match form
    rw [show (Aeneas.Std.loop
        (fun (x : Std.I64 × Std.Usize) =>
          match x with
          | (xor21, j1) => xor_all_nums_loop1.body nums2 xor21 j1)
        (xor2 ^^^ nums2.val[j.val], j1))
        = xor_all_nums_loop1 nums2 (xor2 ^^^ nums2.val[j.val]) j1 from rfl, key]
    -- algebra: drop j = val[j] :: drop (j+1)
    have hdropj : nums2.val.drop (j : Nat)
        = nums2.val[j.val] :: nums2.val.drop ((j : Nat) + 1) :=
      List.drop_eq_getElem_cons hjlt
    rw [hdropj]
    simp only [xorAll64, List.foldr_cons]
    rw [← i64_xor_assoc, hj1val]

theorem loop0_probe (nums1 : Slice Std.I64) (a : Std.I64) (i : Std.Usize) :
    xor_all_nums_loop0 nums1 a i = Aeneas.Std.loop
      (fun (x : Std.I64 × Std.Usize) =>
        match x with
        | (xor11, i1) => xor_all_nums_loop0.body nums1 xor11 i1) (a, i) := rfl

theorem loop0_eq (nums1 : Slice Std.I64)
    (hlen : nums1.val.length < 2 ^ UScalarTy.Usize.numBits) :
    ∀ (xor1 : Std.I64) (i : Std.Usize) (m : Nat),
      nums1.val.length = (i : Nat) + m →
      xor_all_nums_loop0 nums1 xor1 i = ok (xor1 ^^^ xorAll64 (nums1.val.drop (i : Nat))) := by
  intro xor1 i m
  induction m generalizing xor1 i with
  | zero =>
    intro hi
    have hilen : (i : Nat) = nums1.val.length := by omega
    have hdrop : List.drop (i : Nat) nums1.val = [] :=
      List.drop_eq_nil_of_le (by omega)
    have hcond : ¬ (i < nums1.len) := by
      intro hlt
      have : (i : Nat) < (nums1.val.length) := by
        simpa [Slice.len] using hlt
      omega
    unfold xor_all_nums_loop0 Aeneas.Std.loop xor_all_nums_loop0.body
    simp only [if_neg hcond, hdrop, xorAll64, List.foldr_nil]
    simp
    rw [i64_xor_comm, i64z_xor]
  | succ k ih =>
    intro hi
    have hcond : i < nums1.len := by
      have : (i : Nat) < (nums1.val.length) := by omega
      simpa [Slice.len] using this
    have hilt : (i : Nat) < nums1.val.length := by omega
    have hbound : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have := hlen; omega
    set i1 : UScalar UScalarTy.Usize := (⟨(i : Nat) + 1, hbound⟩ : UScalar UScalarTy.Usize)
      with hi1def
    have hi1val : (i1 : Nat) = (i : Nat) + 1 := rfl
    have hi1 : (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok i1 :=
      uscalar_succ_eq i hbound
    have key := ih (xor1 ^^^ nums1.val[i.val]) i1 (by rw [hi1val]; omega)
    unfold xor_all_nums_loop0 Aeneas.Std.loop
    have hstep : (match (xor1, i) with
            | (xor11, i1) => xor_all_nums_loop0.body nums1 xor11 i1)
          = ok (ControlFlow.cont (xor1 ^^^ nums1.val[i.val], i1)) :=
      body_pos nums1 xor1 i hcond i1 hi1
    simp only [hstep]
    simp only [bind_ok]
    rw [show (Aeneas.Std.loop
        (fun (x : Std.I64 × Std.Usize) =>
          match x with
          | (xor11, i1) => xor_all_nums_loop0.body nums1 xor11 i1)
        (xor1 ^^^ nums1.val[i.val], i1))
        = xor_all_nums_loop0 nums1 (xor1 ^^^ nums1.val[i.val]) i1 from rfl, key]
    have hdropi : nums1.val.drop (i : Nat)
        = nums1.val[i.val] :: nums1.val.drop ((i : Nat) + 1) :=
      List.drop_eq_getElem_cons hilt
    rw [hdropi]
    simp only [xorAll64, List.foldr_cons]
    rw [← i64_xor_assoc, hi1val]

/-- `xor_all_nums` depends only on `nums1`, the length of `nums2`, and the XOR
total of `nums2`; reordering `nums2` (preserving length and the multiset of
entries) leaves the result unchanged. -/
theorem xor_all_nums_perm (nums1 nums2 p : Slice Std.I64)
    (h1 : nums1.val.length < 2 ^ UScalarTy.Usize.numBits)
    (h2 : nums2.val.length < 2 ^ UScalarTy.Usize.numBits)
    (hlen : p.val.length = nums2.val.length)
    (hxor : xorAll64 p.val = xorAll64 nums2.val) :
    xor_all_nums nums1 p = xor_all_nums nums1 nums2 := by
  have hp2 : p.val.length < 2 ^ UScalarTy.Usize.numBits := by rw [hlen]; exact h2
  unfold xor_all_nums
  -- reduce both loop0 and loop1 for p and nums2
  have e0p := loop0_eq nums1 h1 0#i64 0#usize (nums1.val.length) (by simp)
  have e1p := loop1_eq p hp2 0#i64 0#usize (p.val.length) (by simp)
  have e1n := loop1_eq nums2 h2 0#i64 0#usize (nums2.val.length) (by simp)
  have hd0 : List.drop (0#usize : Nat) nums1.val = nums1.val := List.drop_zero
  have hdp : List.drop (0#usize : Nat) p.val = p.val := List.drop_zero
  have hdn : List.drop (0#usize : Nat) nums2.val = nums2.val := List.drop_zero
  -- the two slices have equal length as UScalars
  have hlenUS : p.len = nums2.len :=
    slice_len_eq_of_val_length_eq p nums2 hlen hp2
  simp only [e0p, e1p, e1n, hd0, hdp, hdn] at *
  rw [hxor, hlenUS]

theorem i64_of_intCast_eq {y x : Std.I64} (h : (y.val : ℤ) = (x.val : ℤ)) : y = x := by
  have hv : y.val = x.val := Int.neg_inj.mp (congrArg Neg.neg h)
  exact IScalar.val_eq_imp y x h

/-- For a list of nonnegative `Std.I64`, the count of a nonnegative value `x`
equals the count of its natural value in the list of `toNat` images. -/
theorem count_eq_count_map_toNat (l : List Std.I64)
    (hneg : ∀ y ∈ l, 0 ≤ (y.val : ℤ)) (x : Std.I64) (hx : 0 ≤ (x.val : ℤ)) :
    l.count x = (l.map (fun i => (i.val : ℤ).toNat)).count (x.val.toNat) := by
  have hm : (l.map (fun i => (i.val : ℤ).toNat)).count (x.val.toNat)
      = l.countP ((fun b => b == x.val.toNat) ∘ (fun i => (i.val : ℤ).toNat)) := by
    rw [show (l.map (fun i => (i.val : ℤ).toNat)).count (x.val.toNat)
          = (l.map (fun i => (i.val : ℤ).toNat)).countP (· == x.val.toNat) from rfl,
        List.countP_map]
  have hself : l.count x = l.countP (· == x) := rfl
  rw [hm, hself]
  -- counts of x and the composed predicate agree
  apply List.countP_congr
  intro y hy
  have hyn : 0 ≤ (y.val : ℤ) := hneg y hy
  by_cases h : y = x
  · subst h; simp
  · have htn : (y.val : ℤ).toNat ≠ (x.val : ℤ).toNat := by
      intro heq
      apply h
      have h1 := Int.toNat_of_nonneg hyn
      have h2 := Int.toNat_of_nonneg hx
      have heqz : (y.val : ℤ) = (x.val : ℤ) := by omega
      exact i64_of_intCast_eq heqz
    simp only [Function.comp]
    have hynx : ¬ (y = x) := h
    have htn' : ¬ ((y.val : ℤ).toNat = (x.val : ℤ).toNat) := fun he => htn he
    simp only [beq_iff_eq, beq_iff_eq, ne_eq, hynx, htn', not_false_eq_true]

theorem result_ok_inj {α : Type*} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  unfold Aeneas.Std.Result at h
  have h2 := congrArg
    (fun t => Data.Coinductive.CoInd.unfold (Data.Coinductive.ITreeF RustEffect α) t) h
  exact (Data.Coinductive.ITreeF.ret.inj h2)

end AegisSpec.XorAllNumsDev

end -- Aegis.XorAllNums.XorAllNumsDev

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

  open AegisSpec.XorAllNumsDev in
  theorem permOf_imp_perm {p nums : Slice Std.I64}
    (h : PermOf (vals p) (vals nums)) : List.Perm (vals p) (vals nums) := by
    rw [List.perm_iff_count]
    intro v
    have hv := h v
    rw [List.count_eq_length_filter, List.count_eq_length_filter]
    convert hv using 3

open AegisSpec.XorAllNumsDev in
/-- Given a permutation of the natural-value lists and nonnegative element bounds,
the underlying lists of `Std.I64` are permutations of each other. -/
theorem perm_slice_of_permVals {p nums : Slice Std.I64}
    (hperm : List.Perm (vals p) (vals nums))
    (hp : ∀ y ∈ p.val, 0 ≤ (y.val : ℤ)) (hn : ∀ y ∈ nums.val, 0 ≤ (y.val : ℤ)) :
    List.Perm p.val nums.val := by
  rw [List.perm_iff_count]
  intro x
  by_cases hx : 0 ≤ (x.val : ℤ)
  · -- nonnegative x: relate counts through the toNat images
    have hcp := AegisSpec.XorAllNumsDev.count_eq_count_map_toNat p.val hp x hx
    have hcn := AegisSpec.XorAllNumsDev.count_eq_count_map_toNat nums.val hn x hx
    have hpx : p.val.map (fun i => (i.val : ℤ).toNat) = vals p := rfl
    have hnx : nums.val.map (fun i => (i.val : ℤ).toNat) = vals nums := rfl
    rw [hcp, hcn, hpx, hnx]
    exact (List.Perm.count hperm x.val.toNat)
  · -- negative x: neither list contains it
    have hp0 : p.val.count x = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      exact hx (hp x hmem)
    have hn0 : nums.val.count x = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      exact hx (hn x hmem)
    rw [hp0, hn0]

open AegisSpec.XorAllNumsDev in
/-- A permutation of the underlying `Std.I64` lists preserves the XOR total. -/
theorem xorAll64_eq_of_perm {p nums : Slice Std.I64}
    (hperm : List.Perm p.val nums.val) :
    xorAll64 p.val = xorAll64 nums.val := by
  apply hperm.foldr_eq'
  intro a _ b _ c
  show b ^^^ (a ^^^ c) = a ^^^ (b ^^^ c)
  rw [← i64_xor_assoc a b c, i64_xor_comm a b, i64_xor_assoc]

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
    intro r r' hr hp
    have hbound1 : nums1.val.length < 2 ^ UScalarTy.Usize.numBits :=
      lt_of_le_of_lt hlen1_hi AegisSpec.XorAllNumsDev.numBits_ge
    have hbound2 : nums2.val.length < 2 ^ UScalarTy.Usize.numBits :=
      lt_of_le_of_lt hlen2_hi AegisSpec.XorAllNumsDev.numBits_ge
    have hpermV : List.Perm (vals p) (vals nums2) := permOf_imp_perm hp_perm
    have hp_nonneg : ∀ y ∈ p.val, 0 ≤ (y.val : ℤ) := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
      exact (hp_elem j (by simpa using hj)).1
    have hn_nonneg : ∀ y ∈ nums2.val, 0 ≤ (y.val : ℤ) := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
      exact (helem2 j (by simpa using hj)).1
    have hperm : List.Perm p.val nums2.val :=
      perm_slice_of_permVals hpermV hp_nonneg hn_nonneg
    have hxor : AegisSpec.XorAllNumsDev.xorAll64 p.val
        = AegisSpec.XorAllNumsDev.xorAll64 nums2.val := xorAll64_eq_of_perm hperm
    have key := AegisSpec.XorAllNumsDev.xor_all_nums_perm nums1 nums2 p
      hbound1 hbound2 hp_len hxor
    rw [hp, hr] at key
    exact (AegisSpec.XorAllNumsDev.result_ok_inj key).symm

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
