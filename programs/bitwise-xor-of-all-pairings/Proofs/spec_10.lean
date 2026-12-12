import Aegis.XorAllNums.Code.Funs

/-
Proof of `spec_10` (bitwise-xor-of-all-pairings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.XorAllNums.SpecHelpers

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.XorAllNums


/-- Two `Std.I64` values are equal iff their underlying bit vectors agree. -/
theorem i64_ext {a b : Std.I64} (h : a.bv = b.bv) : a = b := by
  exact congrArg (fun bv => (bv#iscalar : Std.I64)) h

/-- The bit vector of a XOR equals the XOR of the bit vectors. -/
theorem i64_xor_bv (a b : Std.I64) :
    ((a ^^^ b : Std.I64)).bv = a.bv ^^^ b.bv := rfl

/-- The bit vector of `0#i64` is zero. -/
theorem i64_zero_bv : (0#i64 : Std.I64).bv = 0 := by
  simp only [IScalarTy.I64_numBits_eq, Bvify.I64.IScalar_bv, I64.ofInt_bv,
    BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat]

/-- XOR with zero on `Std.I64`. -/
theorem i64_xor_zero (a : Std.I64) : (a ^^^ (0#i64) : Std.I64) = a := by
  apply i64_ext
  simp only [i64_xor_bv]
  exact BitVec.xor_zero

/-- Associativity of XOR on `Std.I64`. -/
theorem i64_xor_assoc (a b c : Std.I64) :
    ((a ^^^ b) ^^^ c : Std.I64) = (a ^^^ (b ^^^ c) : Std.I64) := by
  apply i64_ext
  simp only [i64_xor_bv]
  exact BitVec.xor_assoc _ _ _

/-- Commutativity of XOR on `Std.I64`. -/
theorem i64_xor_comm (a b : Std.I64) : (a ^^^ b : Std.I64) = (b ^^^ a : Std.I64) := by
  apply i64_ext
  simp only [i64_xor_bv]
  exact BitVec.xor_comm _ _

/-- `tryMk` of an in-bounds natural is `ok`. -/
theorem tryMk_eq_ok (n : Nat) (h : n < 2 ^ Std.UScalarTy.Usize.numBits) :
    UScalar.tryMk Std.UScalarTy.Usize n = ok (⟨n, h⟩ : UScalar Std.UScalarTy.Usize) := by
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hcb : UScalar.check_bounds Std.UScalarTy.Usize n = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [decide_eq_true_eq]; exact h
  rw [dif_pos hcb]
  rfl

/-- The index update `i + 1#usize` evaluates to `ok` of the Usize with value `i.val + 1`. -/
theorem index_update_eq (i : Std.Usize)
    (hb : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits) :
    (i + 1#usize : Result (UScalar UScalarTy.Usize)) =
      ok (⟨i.val + 1, hb⟩ : UScalar UScalarTy.Usize) := by
  unfold Aeneas.Std.instHAddUScalarResult Aeneas.Std.UScalar.add
  show UScalar.tryMk UScalarTy.Usize (i.val + (Std.Usize.ofNat 1).val) = _
  rw [UScalar.ofNatCore_val_eq, tryMk_eq_ok]

/-- Evaluating `Slice.index_usize` at an in-range index gives the element. -/
theorem index_usize_eq (nums1 : Slice Std.I64) (i : Std.Usize)
    (h : (i : Nat) < nums1.val.length) :
    nums1.index_usize i = ok (nums1.val.get ⟨(i : Nat), h⟩) := by
  unfold Slice.index_usize
  rw [List.get_eq_getElem]
  have hpos := getElem?_pos nums1.val (i : Nat) h
  cases he : nums1.val[(i : Nat)]? with
    | none => rw [he] at hpos; simp at hpos
    | some x => rw [he] at hpos; injection hpos with hpos; subst hpos; rfl

/-- A length bounded by 100000 fits in the Usize address space. -/
theorem len_plus_one_lt_two_pow (len : Nat) (h : len ≤ 100000) :
    len + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
  have h32 : (32 : Nat) ≤ Std.UScalarTy.Usize.numBits := by
    rw [Std.UScalarTy.Usize_numBits_eq]; exact System.Platform.le_numBits
  calc len + 1 ≤ 100001 := by omega
    _ < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32

/-- Pure XOR fold used to characterize the loop. -/
def xorList (l : List Std.I64) : Std.I64 := l.foldr (· ^^^ ·) 0#i64

/-- `lift` of a value in the Result monad is `ok`. -/
theorem lift_eq_ok {α : Type} (v : α) : (lift v : Result α) = ok v := rfl

/-- One unfolding step of `loop0`. -/
theorem loop0_step (nums1 : Slice Std.I64) (xor1 : Std.I64) (i : Std.Usize)
    (hb : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits) :
    xor_all_nums_loop0 nums1 xor1 i =
      (if h : (i : Nat) < nums1.val.length then
        xor_all_nums_loop0 nums1 (xor1 ^^^ nums1.val.get ⟨(i : Nat), h⟩)
          (⟨(i : Nat) + 1, hb⟩ : UScalar UScalarTy.Usize)
      else ok xor1) := by
  have hbody : xor_all_nums_loop0.body nums1 xor1 i =
      (if hc : (i : Nat) < nums1.val.length then
        ok (cont (xor1 ^^^ nums1.val.get ⟨(i : Nat), hc⟩,
          (⟨(i : Nat) + 1, hb⟩ : UScalar UScalarTy.Usize)))
      else ok (done xor1)) := by
    unfold xor_all_nums_loop0.body
    by_cases hc : (i : Nat) < nums1.val.length
    · rw [if_pos (show i < nums1.len by exact hc)]
      rw [show (nums1.index_usize i) = ok (nums1.val.get ⟨(i : Nat), hc⟩) from
        index_usize_eq nums1 i hc]
      rw [dif_pos hc]
      simp only [bind_ok]
      have hadd : (i + 1#usize : Result (UScalar UScalarTy.Usize)) =
          ok (⟨i.val + 1, hb⟩ : UScalar UScalarTy.Usize) := index_update_eq i hb
      rw [hadd]
      simp only [bind_ok, lift_eq_ok]
    · rw [if_neg (show ¬ i < nums1.len by exact hc)]
      rw [dif_neg hc]
  conv_lhs => rw [xor_all_nums_loop0, Aeneas.Std.loop.eq_1]
  dsimp only
  rw [hbody]
  split_ifs with hc
  · simp only [bind_ok]
    conv_rhs => rw [xor_all_nums_loop0, Aeneas.Std.loop.eq_1]
    simp only
    exact Aeneas.Std.loop.eq_1 _ _
  · simp only [bind_ok]

/-- Characterization of `loop0` by a right fold over the suffix `drop n`. -/
theorem loop0_eq_foldr (nums1 : Slice Std.I64) :
    ∀ (xor1 : Std.I64) (k n : Nat) (i : Std.Usize), (i : Nat) = n → n ≤ nums1.val.length →
      nums1.val.length - n = k → nums1.val.length ≤ 100000 →
      xor_all_nums_loop0 nums1 xor1 i = ok (xor1 ^^^ xorList (nums1.val.drop n)) := by
  intro xor1 k
  induction k using Nat.strong_induction_on generalizing xor1 with
  | _ k ih =>
    intro n i hi hn hkn hlen
    by_cases hlt : n < nums1.val.length
    · -- n < length: one step, then recurse at n+1
      have hb : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
        have h1 : i.val ≤ 100000 := by rw [hi]; exact le_trans hn hlen
        have := len_plus_one_lt_two_pow (i.val) (by omega)
        omega
      have hget : nums1.val.get ⟨(i : Nat), by rw [hi]; exact hlt⟩
          = nums1.val[(i : Nat)] := by
        rw [List.get_eq_getElem]
      rw [loop0_step nums1 xor1 i hb]
      rw [dif_pos (by rw [hi]; exact hlt)]
      -- recursive call at index n+1
      have hkn' : nums1.val.length - (n + 1) < k := by omega
      have hrec := ih (nums1.val.length - (n + 1)) hkn' (xor1 ^^^ nums1.val.get ⟨(i : Nat), by rw [hi]; exact hlt⟩) (n + 1)
        (⟨(i : Nat) + 1, hb⟩ : UScalar UScalarTy.Usize) (show (i : Nat) + 1 = n + 1 by rw [hi])
        (by omega) rfl hlen
      rw [show xor_all_nums_loop0 nums1 (xor1 ^^^ nums1.val.get ⟨(i : Nat), by rw [hi]; exact hlt⟩)
            (⟨(i : Nat) + 1, hb⟩ : UScalar UScalarTy.Usize)
          = ok ((xor1 ^^^ nums1.val.get ⟨(i : Nat), by rw [hi]; exact hlt⟩)
              ^^^ xorList (nums1.val.drop (n + 1))) from hrec]
      -- now both sides over suffixes
      have hdrop : nums1.val.drop n = nums1.val[(i : Nat)] :: nums1.val.drop (n + 1) := by
        have hthis := List.drop_eq_getElem_cons (i := n) (l := nums1.val) hlt
        simp only [hi]
        exact hthis
      rw [hdrop, hget]
      simp only [xorList, List.foldr_cons]
      rw [i64_xor_assoc]
    · -- n = length
      have hne : n = nums1.val.length := le_antisymm hn (Nat.le_of_not_lt hlt)
      have hb : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
        have h1 : i.val ≤ 100000 := by rw [hi]; exact le_trans hn hlen
        have := len_plus_one_lt_two_pow (i.val) (by omega)
        omega
      rw [loop0_step nums1 xor1 i hb]
      rw [dif_neg (by rw [hi, hne]; exact fun h => lt_irrefl _ h)]
      -- drop n = [], xorList [] = 0
      have hd : nums1.val.drop n = [] := by
        exact List.drop_eq_nil_of_le (le_of_eq hne.symm)
      rw [hd]
      simp only [xorList, List.foldr_nil]
      congr 1
      exact (i64_xor_zero xor1).symm

/-- One unfolding step of `loop1`. -/
theorem loop1_step (nums2 : Slice Std.I64) (xor2 : Std.I64) (j : Std.Usize)
    (hb : j.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits) :
    xor_all_nums_loop1 nums2 xor2 j =
      (if h : (j : Nat) < nums2.val.length then
        xor_all_nums_loop1 nums2 (xor2 ^^^ nums2.val.get ⟨(j : Nat), h⟩)
          (⟨(j : Nat) + 1, hb⟩ : UScalar UScalarTy.Usize)
      else ok xor2) := by
  have hbody : xor_all_nums_loop1.body nums2 xor2 j =
      (if hc : (j : Nat) < nums2.val.length then
        ok (cont (xor2 ^^^ nums2.val.get ⟨(j : Nat), hc⟩,
          (⟨(j : Nat) + 1, hb⟩ : UScalar UScalarTy.Usize)))
      else ok (done xor2)) := by
    unfold xor_all_nums_loop1.body
    by_cases hc : (j : Nat) < nums2.val.length
    · rw [if_pos (show j < nums2.len by exact hc)]
      rw [show (nums2.index_usize j) = ok (nums2.val.get ⟨(j : Nat), hc⟩) from
        index_usize_eq nums2 j hc]
      rw [dif_pos hc]
      simp only [bind_ok]
      have hadd : (j + 1#usize : Result (UScalar UScalarTy.Usize)) =
          ok (⟨j.val + 1, hb⟩ : UScalar UScalarTy.Usize) := index_update_eq j hb
      rw [hadd]
      simp only [bind_ok, lift_eq_ok]
    · rw [if_neg (show ¬ j < nums2.len by exact hc)]
      rw [dif_neg hc]
  conv_lhs => rw [xor_all_nums_loop1, Aeneas.Std.loop.eq_1]
  dsimp only
  rw [hbody]
  split_ifs with hc
  · simp only [bind_ok]
    conv_rhs => rw [xor_all_nums_loop1, Aeneas.Std.loop.eq_1]
    simp only
    exact Aeneas.Std.loop.eq_1 _ _
  · simp only [bind_ok]

/-- Characterization of `loop1` by a right fold over the suffix `drop n`. -/
theorem loop1_eq_foldr (nums2 : Slice Std.I64) :
    ∀ (xor2 : Std.I64) (k n : Nat) (j : Std.Usize), (j : Nat) = n → n ≤ nums2.val.length →
      nums2.val.length - n = k → nums2.val.length ≤ 100000 →
      xor_all_nums_loop1 nums2 xor2 j = ok (xor2 ^^^ xorList (nums2.val.drop n)) := by
  intro xor2 k
  induction k using Nat.strong_induction_on generalizing xor2 with
  | _ k ih =>
    intro n j hj hn hkn hlen
    by_cases hlt : n < nums2.val.length
    · have hb : j.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
        have h1 : j.val ≤ 100000 := by rw [hj]; exact le_trans hn hlen
        have := len_plus_one_lt_two_pow (j.val) (by omega)
        omega
      have hget : nums2.val.get ⟨(j : Nat), by rw [hj]; exact hlt⟩
          = nums2.val[(j : Nat)] := by
        rw [List.get_eq_getElem]
      rw [loop1_step nums2 xor2 j hb]
      rw [dif_pos (by rw [hj]; exact hlt)]
      have hkn' : nums2.val.length - (n + 1) < k := by omega
      have hrec := ih (nums2.val.length - (n + 1)) hkn' (xor2 ^^^ nums2.val.get ⟨(j : Nat), by rw [hj]; exact hlt⟩) (n + 1)
        (⟨(j : Nat) + 1, hb⟩ : UScalar UScalarTy.Usize) (show (j : Nat) + 1 = n + 1 by rw [hj])
        (by omega) rfl hlen
      rw [show xor_all_nums_loop1 nums2 (xor2 ^^^ nums2.val.get ⟨(j : Nat), by rw [hj]; exact hlt⟩)
            (⟨(j : Nat) + 1, hb⟩ : UScalar UScalarTy.Usize)
          = ok ((xor2 ^^^ nums2.val.get ⟨(j : Nat), by rw [hj]; exact hlt⟩)
              ^^^ xorList (nums2.val.drop (n + 1))) from hrec]
      have hdrop : nums2.val.drop n = nums2.val[(j : Nat)] :: nums2.val.drop (n + 1) := by
        have hthis := List.drop_eq_getElem_cons (i := n) (l := nums2.val) hlt
        simp only [hj]
        exact hthis
      rw [hdrop, hget]
      simp only [xorList, List.foldr_cons]
      rw [i64_xor_assoc]
    · have hne : n = nums2.val.length := le_antisymm hn (Nat.le_of_not_lt hlt)
      have hb : j.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
        have h1 : j.val ≤ 100000 := by rw [hj]; exact le_trans hn hlen
        have := len_plus_one_lt_two_pow (j.val) (by omega)
        omega
      rw [loop1_step nums2 xor2 j hb]
      rw [dif_neg (by rw [hj, hne]; exact fun h => lt_irrefl _ h)]
      have hd : nums2.val.drop n = [] := by
        exact List.drop_eq_nil_of_le (le_of_eq hne.symm)
      rw [hd]
      simp only [xorList, List.foldr_nil]
      congr 1
      exact (i64_xor_zero xor2).symm

/-- `xorList` is invariant under permutation of the list. -/
theorem xorList_perm {l₁ l₂ : List Std.I64} (h : List.Perm l₁ l₂) :
    xorList l₁ = xorList l₂ := by
  unfold xorList
  refine List.Perm.foldr_eq' h ?_ 0#i64
  intro x _ y _ z
  rw [← i64_xor_assoc, i64_xor_comm y x, i64_xor_assoc]

/-- Count of a nonneg `Std.I64` value in a list of nonneg values equals the
count of its natural value in the mapped list. -/
theorem count_map_toNat {l : List Std.I64}
    (h : ∀ x ∈ l, 0 ≤ x.val) (a : Std.I64) (ha : 0 ≤ a.val) :
    (l.map (fun x => x.val.toNat)).count a.val.toNat = l.count a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 ≤ x.val := h x (by simp)
    have hxs : ∀ y ∈ xs, 0 ≤ y.val := fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.count_cons]
    rw [ih hxs]
    by_cases hxa : x = a
    · subst hxa
      simp [beq_self_eq_true]
    · have hne : x.val.toNat ≠ a.val.toNat := by
        intro heq
        apply hxa
        have hxv : x.val = a.val := by
          have e1 : (x.val.toNat : Int) = x.val := Int.toNat_of_nonneg hx
          have e2 : (a.val.toNat : Int) = a.val := Int.toNat_of_nonneg ha
          rw [← e1, ← e2, heq]
        exact IScalar.val_eq_imp x a hxv
      rw [if_neg (by simpa using hne), if_neg (by simpa using hxa)]

/-- An element of a list of nonneg `Std.I64` is nonneg. -/
theorem nonneg_of_mem {l : List Std.I64} (h : ∀ x ∈ l, 0 ≤ x.val)
    {a : Std.I64} (ha : a ∈ l) : 0 ≤ a.val := h a ha

/-- If two lists of nonneg `Std.I64` have the same natural-value counts, they
are permutations of each other. -/
theorem perm_of_count_eq {l₁ l₂ : List Std.I64}
    (h₁ : ∀ x ∈ l₁, 0 ≤ x.val) (h₂ : ∀ x ∈ l₂, 0 ≤ x.val)
    (hcount : ∀ v : Nat,
      (l₁.map (fun x => x.val.toNat)).count v = (l₂.map (fun x => x.val.toNat)).count v) :
    List.Perm l₁ l₂ := by
  rw [List.perm_iff_count]
  intro a
  by_cases ha : 0 ≤ a.val
  · rw [← count_map_toNat h₁ a ha, ← count_map_toNat h₂ a ha, hcount a.val.toNat]
  · -- a is negative: it cannot appear in either list
    have hnot1 : a ∉ l₁ := fun hmem => ha (nonneg_of_mem h₁ hmem)
    have hnot2 : a ∉ l₂ := fun hmem => ha (nonneg_of_mem h₂ hmem)
    rw [List.count_eq_zero_of_not_mem hnot1, List.count_eq_zero_of_not_mem hnot2]

/-- If two slices produce the same fold values over their (equal-length) data,
their `xor_all_nums` results agree. -/
theorem xor_all_nums_congr (a a' b : Slice Std.I64)
    (ha : a.val.length ≤ 100000) (ha' : a'.val.length ≤ 100000) (hb : b.val.length ≤ 100000)
    (hlen : a.val.length = a'.val.length)
    (hX : xorList a.val = xorList a'.val) :
    xor_all_nums a b = xor_all_nums a' b := by
  unfold xor_all_nums
  have hloop0a := loop0_eq_foldr a 0#i64 (a.val.length - 0) 0 (0#usize)
    (by rfl) (Nat.zero_le _) (by simp) ha
  have hloop0a' := loop0_eq_foldr a' 0#i64 (a'.val.length - 0) 0 (0#usize)
    (by rfl) (Nat.zero_le _) (by simp) ha'
  have hloop1b := loop1_eq_foldr b 0#i64 (b.val.length - 0) 0 (0#usize)
    (by rfl) (Nat.zero_le _) (by simp) hb
  rw [hloop0a, hloop0a', hloop1b]
  simp only [List.drop_zero, bind_ok]
  rw [hX]
  simp only [Slice.len, hlen]

end Aegis.XorAllNums

end -- Aegis.XorAllNums.SpecHelpers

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
    -- nonnegativity of elements of each slice
    have hnn1 : ∀ x ∈ nums1.val, 0 ≤ x.val := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact (helem1 i hi).1
    have hnnp : ∀ x ∈ p.val, 0 ≤ x.val := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact (hp_elem i hi).1
    -- count equality of natural values from the permutation hypothesis
    have hcount : ∀ v : Nat,
        (p.val.map (fun x => x.val.toNat)).count v
          = (nums1.val.map (fun x => x.val.toNat)).count v := by
      intro v
      have hv := hp_perm v
      simp only [vals] at hv
      rw [List.count_eq_length_filter, List.count_eq_length_filter]
      convert hv using 3
    -- the two slices are permutations of each other
    have hperm : List.Perm p.val nums1.val :=
      Aegis.XorAllNums.perm_of_count_eq hnnp hnn1 hcount
    -- hence their folds agree
    have hfolds : Aegis.XorAllNums.xorList p.val
        = Aegis.XorAllNums.xorList nums1.val :=
      Aegis.XorAllNums.xorList_perm hperm
    -- congruence of the function under the fold equality
    have hcong : Aegis.XorAllNums.xor_all_nums nums1 nums2
        = Aegis.XorAllNums.xor_all_nums p nums2 :=
      Aegis.XorAllNums.xor_all_nums_congr nums1 p nums2 hlen1_hi (hp_len ▸ hlen1_hi) hlen2_hi
        hp_len.symm hfolds.symm
    intro r r' h1 h2
    rw [h1, h2] at hcong
    rw [Result.ok.injEq] at hcong
    exact hcong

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
