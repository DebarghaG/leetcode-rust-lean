import Aegis.XorAllNums.Code.Funs

/-
Proof of `spec_13` (bitwise-xor-of-all-pairings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.XorAllNums.Code.Helpers

/-!
Helper lemmas for reverse-engineering `Aegis.XorAllNums.xor_all_nums`.
-/

open Aeneas Aeneas.Std Result

namespace AegisDev

/-- Injectivity of `Aeneas.Std.Result.ok` (which is `Data.Coinductive.ITree.ret`). -/
theorem ok_inj {α : Type} {a b : α} (h : Aeneas.Std.Result.ok a = Aeneas.Std.Result.ok b) : a = b := by
  unfold Aeneas.Std.Result at h
  exact Data.Coinductive.ret_inj.mp h

/-- One unfolding step of `Aeneas.Std.loop`. -/
theorem loop_step {α β : Type}
    (G : (α → Result β) → (α → Result β)) (hmo : Lean.Order.monotone G) (x : α) :
    Lean.Order.fix G hmo x = (G (Lean.Order.fix G hmo)) x := by
  conv_lhs => rw [Lean.Order.fix_eq hmo]

/-- The number of bits in `Usize` is positive. -/
theorem usize_numBits_pos : 0 < Aeneas.Std.UScalarTy.Usize.numBits := by
  by_contra h
  push_neg at h
  have h0 : Aeneas.Std.UScalarTy.Usize.numBits = 0 := by omega
  have h1 : (1#usize : Std.Usize).bv.toNat = 1 := rfl
  have hlt : (1#usize : Std.Usize).bv.toNat < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
    BitVec.toNat_lt_twoPow_of_le (le_refl _)
  rw [h1] at hlt
  have hpow : (2 : Nat) ^ Aeneas.Std.UScalarTy.Usize.numBits = 1 := by rw [h0]; ring
  rw [hpow] at hlt
  omega

/-- For an odd natural number, the residue modulo `2` as a `Usize` is `1`. -/
theorem usize_mod_two_odd (n : Nat) (hn : Odd n)
    (hpos : n < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    (⟨n, hpos⟩ : Std.Usize) % 2#usize = ok 1#usize := by
  show (⟨n, hpos⟩ : Std.Usize).rem 2#usize = ok 1#usize
  unfold Aeneas.Std.UScalar.rem
  have h2 : ((2#usize : Std.Usize).bv != 0) = true := by decide
  rw [if_pos (by exact h2)]
  apply congrArg
  rw [BitVec.umod_eq, BitVec.umod_def]
  have hX : ({ toFin := ⟨n, hpos⟩ }#uscalar.bv.toNat) = n := rfl
  have hY : (2#usize : Std.Usize).bv.toNat = 2 := rfl
  have hodd : n % 2 = 1 := Nat.odd_iff.mp hn
  rw [hX, hY, hodd]
  congr 1
  show BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits 1 = (1#usize).bv
  have hpb := usize_numBits_pos
  have : (1#usize : Std.Usize).bv = (1 : BitVec Aeneas.Std.UScalarTy.Usize.numBits) := by
    refine BitVec.toNat_inj.mp ?_
    show (1#usize : Std.Usize).bv.toNat = BitVec.toNat (1 : BitVec Aeneas.Std.UScalarTy.Usize.numBits)
    have h1 : (1#usize : Std.Usize).bv.toNat = 1 := rfl
    rw [h1]
    exact (BitVec.toNat_one hpb).symm
  rw [this]
  rfl

/-- Indexing in bounds returns the element. -/
theorem slice_index_usize_eq {α : Type} (s : Aeneas.Std.Slice α) (i : Aeneas.Std.Usize)
    (h : i < s.len) : Slice.index_usize s i = ok (s.val[i]) := by
  rw [Slice.index_usize]
  have h2 : (i : Nat) < s.val.length := by simpa using h
  have : s[i]? = some (s.val[i]) := List.getElem?_eq_getElem h2
  rw [this]
  rfl

/-- `check_bounds` for `Usize` is true under a bound. -/
theorem uscalar_check_bounds_true (n : ℕ) (h : n < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize n = true :=
  decide_eq_true h

/-- Reduction of a `Usize` addition into the monad when the sum fits. -/
theorem uscalar_add_ok (i : Aeneas.Std.Usize)
    (h : ((i : ℕ) + 1) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    (i + 1#usize) = (ok (⟨(i : ℕ) + 1, h⟩) : Result Aeneas.Std.Usize) := by
  show Aeneas.Std.UScalar.add i (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.check_bounds
  have hb : decide ((↑i + ↑(1#usize) : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) = true := by
    have : ((1#usize : Aeneas.Std.Usize) : ℕ) = 1 := rfl
    rw [this]
    exact decide_eq_true h
  simp only [hb, dif_pos]
  rfl

/-- One unfolding step of `Aeneas.Std.loop`, specialized. -/
theorem std_loop_step {α β : Type}
    (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do
        let r ← body x
        match r with
          | ControlFlow.cont y => Aeneas.Std.loop body y
          | ControlFlow.done y => ok y) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- In-bounds step for loop 0. -/
theorem xor_all_nums_loop0_cont (nums1 : Aeneas.Std.Slice Aeneas.Std.I64)
    (xor1 : Aeneas.Std.I64) (i : Aeneas.Std.Usize) (h : i < nums1.len)
    (hb : ((i : ℕ) + 1) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    Aegis.XorAllNums.xor_all_nums_loop0 nums1 xor1 i =
      Aegis.XorAllNums.xor_all_nums_loop0 nums1 (xor1 ^^^ nums1[i])
        (⟨(i : ℕ) + 1, hb⟩) := by
  have hidx : nums1.index_usize i = (ok (nums1.val[i]) : Result Std.I64) :=
    slice_index_usize_eq nums1 i h
  -- the body reduces to ok (cont (...))
  have hbody : Aegis.XorAllNums.xor_all_nums_loop0.body nums1 xor1 i
      = (ok (ControlFlow.cont (xor1 ^^^ nums1.val[i], ⟨(i : ℕ) + 1, hb⟩))
          : Result (ControlFlow (Std.I64 × Std.Usize) Std.I64)) := by
    unfold Aegis.XorAllNums.xor_all_nums_loop0.body
    simp only [if_pos h]
    rw [hidx]
    simp only [bind_ok, lift]
    rw [uscalar_add_ok i hb]
    simp only [bind_ok]
  -- now unfold the loop one step
  unfold Aegis.XorAllNums.xor_all_nums_loop0
  rw [std_loop_step]
  dsimp only
  rw [hbody]
  simp only [bind_ok]
  rfl

/-- Out-of-bounds step for loop 0. -/
theorem xor_all_nums_loop0_done (nums1 : Aeneas.Std.Slice Aeneas.Std.I64)
    (xor1 : Std.I64) (i : Std.Usize) (h : ¬ i < nums1.len) :
    Aegis.XorAllNums.xor_all_nums_loop0 nums1 xor1 i = ok xor1 := by
  have hbody : Aegis.XorAllNums.xor_all_nums_loop0.body nums1 xor1 i
      = (ok (ControlFlow.done xor1)
          : Result (ControlFlow (Std.I64 × Std.Usize) Std.I64)) := by
    unfold Aegis.XorAllNums.xor_all_nums_loop0.body
    simp only [if_neg h]
  unfold Aegis.XorAllNums.xor_all_nums_loop0
  rw [std_loop_step]
  dsimp only
  rw [hbody]
  simp only [bind_ok]

/-- Folded XOR over a list of `I64`. -/
def i64XorList (l : List Std.I64) : Std.I64 := l.foldr (· ^^^ ·) (0#i64)

theorem i64XorList_cons (x : Std.I64) (l : List Std.I64) :
    i64XorList (x :: l) = x ^^^ i64XorList l := rfl

theorem i64XorList_nil : i64XorList ([] : List Std.I64) = (0#i64) := rfl

theorem i64XorList_assoc (a b c : Std.I64) :
    (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply Aeneas.Std.I64.bv_eq_imp_eq_iff.mpr
  show (a.bv ^^^ b.bv) ^^^ c.bv = a.bv ^^^ (b.bv ^^^ c.bv)
  rw [BitVec.xor_assoc]

theorem i64_zero_xor (x : Std.I64) : (0#i64 ^^^ x) = x := by
  apply Aeneas.Std.I64.bv_eq_imp_eq_iff.mpr
  show (0 : BitVec 64) ^^^ x.bv = x.bv
  exact BitVec.zero_xor

/-- An element with nonnegative value has its top bit clear. -/
theorem i64_msb_false_of_nonneg (e : Std.I64) (h : 0 ≤ e.val) : e.bv.msb = false := by
  rw [BitVec.msb_eq_toInt]
  have hnt : ¬ (e.bv.toInt < 0) := by
    have : e.bv.toInt = e.val := rfl
    rw [this]; exact not_lt.mpr h
  rw [decide_eq_false_iff_not]; exact hnt

-- combined invariant: nonneg list ⇒ top bit clear AND toNat equals foldr XOR
theorem i64XorList_msb_and_toNat (l : List Std.I64)
    (hmem : ∀ e ∈ l, 0 ≤ e.val) :
    (i64XorList l).bv.msb = false ∧
      (i64XorList l).val.toNat = l.foldr (fun x acc => x.val.toNat ^^^ acc) 0 := by
  induction l with
  | nil =>
      constructor
      · show (0#i64).bv.msb = false
        rw [BitVec.msb_eq_toInt]
        rw [decide_eq_false_iff_not]
        show ¬ ((0#i64).bv.toInt < 0)
        simp
      · rfl
  | cons x l ih =>
      have hx : 0 ≤ x.val := hmem x (List.mem_cons_self ..)
      have hmem' : ∀ e ∈ l, 0 ≤ e.val := fun e he => hmem e (List.mem_cons_of_mem _ he)
      obtain ⟨hmsbL, htoNatL⟩ := ih hmem'
      have hxmsb : x.bv.msb = false := i64_msb_false_of_nonneg x hx
      constructor
      · show (x ^^^ i64XorList l).bv.msb = false
        rw [show ((x ^^^ i64XorList l).bv) = x.bv ^^^ (i64XorList l).bv from rfl,
            BitVec.msb_xor, hxmsb, hmsbL]
        rfl
      · show (x ^^^ i64XorList l).val.toNat = _
        have key : ∀ a b : Std.I64, (a ^^^ b).bv = a.bv ^^^ b.bv := fun a b => rfl
        have hmsbXor : (x ^^^ i64XorList l).bv.msb = false := by
          rw [show ((x ^^^ i64XorList l).bv) = x.bv ^^^ (i64XorList l).bv from rfl,
              BitVec.msb_xor, hxmsb, hmsbL]; rfl
        have hval : (x ^^^ i64XorList l).val.toNat
            = x.val.toNat ^^^ (i64XorList l).val.toNat := by
          have h1 : (x ^^^ i64XorList l).val.toNat = (x ^^^ i64XorList l).bv.toInt.toNat := rfl
          rw [h1, BitVec.toNat_toInt_of_msb _ hmsbXor, key, BitVec.toNat_xor]
          have hx0 : x.val.toNat = x.bv.toInt.toNat := rfl
          rw [hx0, BitVec.toNat_toInt_of_msb _ hxmsb]
          rw [show (i64XorList l).val.toNat = (i64XorList l).bv.toInt.toNat from rfl,
              BitVec.toNat_toInt_of_msb _ hmsbL]
        show (x ^^^ i64XorList l).val.toNat = x.val.toNat ^^^ (l.foldr (fun x acc => x.val.toNat ^^^ acc) 0)
        rw [hval, htoNatL]

/-- Characterization of loop 0 by strong induction on the remaining length. -/
theorem xor_all_nums_loop0_eq (nums1 : Aeneas.Std.Slice Std.I64)
    (xor1 : Std.I64) (i : Std.Usize) :
    Aegis.XorAllNums.xor_all_nums_loop0 nums1 xor1 i =
      ok (xor1 ^^^ i64XorList (nums1.val.drop (i : ℕ))) := by
  -- strong induction on `nums1.val.length - i.val`
  generalize hk : nums1.val.length - (i : ℕ) = k
  induction k using Nat.strong_induction_on generalizing i xor1 with
  | _ k ih =>
    by_cases h : i < nums1.len
    · -- in bounds: one step, then recurse
      have hb : ((i : ℕ) + 1) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
        have hlt : (i : ℕ) < nums1.val.length := by simpa using h
        have hub : (nums1.val.length : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
          simpa using Aeneas.Std.UScalar.hmax nums1.len
        omega
      have hlt : (i : ℕ) < nums1.val.length := by simpa using h
      have hrec := ih (nums1.val.length - ((i : ℕ) + 1)) (by omega)
        (xor1 ^^^ nums1[i]) (⟨(i : ℕ) + 1, hb⟩ : Std.Usize) rfl
      rw [xor_all_nums_loop0_cont nums1 xor1 i h hb]
      refine hrec.trans ?_
      -- the drop of the suffix matches
      have hdrop : nums1.val.drop (i : ℕ) = nums1.val[i] :: nums1.val.drop ((i : ℕ) + 1) :=
        List.drop_eq_getElem_cons hlt
      show ok ((xor1 ^^^ nums1[i]) ^^^ i64XorList (nums1.val.drop ((i : ℕ) + 1)))
        = ok (xor1 ^^^ i64XorList (nums1.val.drop (i : ℕ)))
      conv_rhs => rw [hdrop, i64XorList_cons]
      rw [i64XorList_assoc]
      rfl
    · -- out of bounds: done
      rw [xor_all_nums_loop0_done nums1 xor1 i h]
      have : nums1.val.drop (i : ℕ) = [] := by
        have : ¬ (i : ℕ) < nums1.val.length := by simpa using h
        exact List.drop_eq_nil_of_le (Nat.le_of_not_lt this)
      rw [this, i64XorList_nil]
      apply congrArg
      apply Aeneas.Std.I64.bv_eq_imp_eq_iff.mpr
      have key : ∀ x y : Std.I64, (x ^^^ y).bv = x.bv ^^^ y.bv := fun x y => rfl
      simp only [key]
      have h0 : Aeneas.Std.I64.bv (0#i64) = 0 := rfl
      rw [h0]
      simp [BitVec.xor_zero]

/-- In-bounds step for loop 1. -/
theorem xor_all_nums_loop1_cont (nums2 : Aeneas.Std.Slice Aeneas.Std.I64)
    (xor2 : Aeneas.Std.I64) (j : Aeneas.Std.Usize) (h : j < nums2.len)
    (hb : ((j : ℕ) + 1) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    Aegis.XorAllNums.xor_all_nums_loop1 nums2 xor2 j =
      Aegis.XorAllNums.xor_all_nums_loop1 nums2 (xor2 ^^^ nums2[j])
        (⟨(j : ℕ) + 1, hb⟩) := by
  have hidx : nums2.index_usize j = (ok (nums2.val[j]) : Result Std.I64) :=
    slice_index_usize_eq nums2 j h
  have hbody : Aegis.XorAllNums.xor_all_nums_loop1.body nums2 xor2 j
      = (ok (ControlFlow.cont (xor2 ^^^ nums2.val[j], ⟨(j : ℕ) + 1, hb⟩))
          : Result (ControlFlow (Std.I64 × Std.Usize) Std.I64)) := by
    unfold Aegis.XorAllNums.xor_all_nums_loop1.body
    simp only [if_pos h]
    rw [hidx]
    simp only [bind_ok, lift]
    rw [uscalar_add_ok j hb]
    simp only [bind_ok]
  unfold Aegis.XorAllNums.xor_all_nums_loop1
  rw [std_loop_step]
  dsimp only
  rw [hbody]
  simp only [bind_ok]
  rfl

/-- Out-of-bounds step for loop 1. -/
theorem xor_all_nums_loop1_done (nums2 : Aeneas.Std.Slice Std.I64)
    (xor2 : Std.I64) (j : Std.Usize) (h : ¬ j < nums2.len) :
    Aegis.XorAllNums.xor_all_nums_loop1 nums2 xor2 j = ok xor2 := by
  have hbody : Aegis.XorAllNums.xor_all_nums_loop1.body nums2 xor2 j
      = (ok (ControlFlow.done xor2)
          : Result (ControlFlow (Std.I64 × Std.Usize) Std.I64)) := by
    unfold Aegis.XorAllNums.xor_all_nums_loop1.body
    simp only [if_neg h]
  unfold Aegis.XorAllNums.xor_all_nums_loop1
  rw [std_loop_step]
  dsimp only
  rw [hbody]
  simp only [bind_ok]

/-- Characterization of loop 1 by strong induction on the remaining length. -/
theorem xor_all_nums_loop1_eq (nums2 : Aeneas.Std.Slice Std.I64)
    (xor2 : Std.I64) (j : Std.Usize) :
    Aegis.XorAllNums.xor_all_nums_loop1 nums2 xor2 j =
      ok (xor2 ^^^ i64XorList (nums2.val.drop (j : ℕ))) := by
  generalize hk : nums2.val.length - (j : ℕ) = k
  induction k using Nat.strong_induction_on generalizing j xor2 with
  | _ k ih =>
    by_cases h : j < nums2.len
    · have hb : ((j : ℕ) + 1) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
        have hlt : (j : ℕ) < nums2.val.length := by simpa using h
        have hub : (nums2.val.length : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
          simpa using Aeneas.Std.UScalar.hmax nums2.len
        omega
      have hlt : (j : ℕ) < nums2.val.length := by simpa using h
      have hrec := ih (nums2.val.length - ((j : ℕ) + 1)) (by omega)
        (xor2 ^^^ nums2[j]) (⟨(j : ℕ) + 1, hb⟩ : Std.Usize) rfl
      rw [xor_all_nums_loop1_cont nums2 xor2 j h hb]
      refine hrec.trans ?_
      have hdrop : nums2.val.drop (j : ℕ) = nums2.val[j] :: nums2.val.drop ((j : ℕ) + 1) :=
        List.drop_eq_getElem_cons hlt
      show ok ((xor2 ^^^ nums2[j]) ^^^ i64XorList (nums2.val.drop ((j : ℕ) + 1)))
        = ok (xor2 ^^^ i64XorList (nums2.val.drop (j : ℕ)))
      conv_rhs => rw [hdrop, i64XorList_cons]
      rw [i64XorList_assoc]
      rfl
    · rw [xor_all_nums_loop1_done nums2 xor2 j h]
      have : nums2.val.drop (j : ℕ) = [] := by
        have : ¬ (j : ℕ) < nums2.val.length := by simpa using h
        exact List.drop_eq_nil_of_le (Nat.le_of_not_lt this)
      rw [this, i64XorList_nil]
      apply congrArg
      apply Aeneas.Std.I64.bv_eq_imp_eq_iff.mpr
      have key : ∀ x y : Std.I64, (x ^^^ y).bv = x.bv ^^^ y.bv := fun x y => rfl
      simp only [key]
      have h0 : Aeneas.Std.I64.bv (0#i64) = 0 := rfl
      rw [h0]
      simp [BitVec.xor_zero]

end AegisDev

end -- Aegis.XorAllNums.Code.Helpers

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
    intro r hr
    unfold Aegis.XorAllNums.xor_all_nums at hr
    rw [AegisDev.xor_all_nums_loop0_eq nums1 0#i64 0#usize,
        AegisDev.xor_all_nums_loop1_eq nums2 0#i64 0#usize] at hr
    simp only [bind_ok] at hr
    have hub2 : nums2.val.length < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      simpa using Aeneas.Std.UScalar.hmax nums2.len
    have hc : (nums2.len : Std.Usize) % 2#usize = ok 1#usize := by
      show (nums2.len : Std.Usize).rem 2#usize = ok 1#usize
      unfold Aeneas.Std.UScalar.rem
      rw [if_pos ?hc]
      case hc => decide
      apply congrArg
      rw [BitVec.umod_eq, BitVec.umod_def]
      have hodd : nums2.val.length % 2 = 1 := Nat.odd_iff.mp hlen2_odd
      have hX : ((nums2.len : Std.Usize).bv.toNat) = nums2.val.length := rfl
      have hY : (2#usize : Std.Usize).bv.toNat = 2 := rfl
      rw [hX, hY, hodd]
      congr 1
      show BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits 1 = (1#usize).bv
      have hpb : 0 < Aeneas.Std.UScalarTy.Usize.numBits := by
        by_contra h
        push_neg at h
        have h0 : Aeneas.Std.UScalarTy.Usize.numBits = 0 := by omega
        have h1 : (1#usize : Std.Usize).bv.toNat = 1 := rfl
        have hlt : (1#usize : Std.Usize).bv.toNat < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
          BitVec.toNat_lt_twoPow_of_le (le_refl _)
        rw [h1, h0] at hlt
        simp at hlt
      have h1u : (1#usize : Std.Usize).bv = (1 : BitVec Aeneas.Std.UScalarTy.Usize.numBits) := by
        refine BitVec.toNat_inj.mp ?_
        show (1#usize : Std.Usize).bv.toNat = BitVec.toNat (1 : BitVec Aeneas.Std.UScalarTy.Usize.numBits)
        have h1 : (1#usize : Std.Usize).bv.toNat = 1 := rfl
        rw [h1]
        exact (BitVec.toNat_one hpb).symm
      rw [h1u]
      rfl
    have hub1 : nums1.val.length < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      simpa using Aeneas.Std.UScalar.hmax nums1.len
    have hc1 : (nums1.len : Std.Usize) % 2#usize = ok 1#usize := by
      show (nums1.len : Std.Usize).rem 2#usize = ok 1#usize
      unfold Aeneas.Std.UScalar.rem
      rw [if_pos ?hc]
      case hc => decide
      apply congrArg
      rw [BitVec.umod_eq, BitVec.umod_def]
      have hodd : nums1.val.length % 2 = 1 := Nat.odd_iff.mp hlen1_odd
      have hX : ((nums1.len : Std.Usize).bv.toNat) = nums1.val.length := rfl
      have hY : (2#usize : Std.Usize).bv.toNat = 2 := rfl
      rw [hX, hY, hodd]
      congr 1
      show BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits 1 = (1#usize).bv
      have hpb : 0 < Aeneas.Std.UScalarTy.Usize.numBits := by
        by_contra h
        push_neg at h
        have h0 : Aeneas.Std.UScalarTy.Usize.numBits = 0 := by omega
        have h1 : (1#usize : Std.Usize).bv.toNat = 1 := rfl
        have hlt : (1#usize : Std.Usize).bv.toNat < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
          BitVec.toNat_lt_twoPow_of_le (le_refl _)
        rw [h1, h0] at hlt
        simp at hlt
      have h1u : (1#usize : Std.Usize).bv = (1 : BitVec Aeneas.Std.UScalarTy.Usize.numBits) := by
        refine BitVec.toNat_inj.mp ?_
        show (1#usize : Std.Usize).bv.toNat = BitVec.toNat (1 : BitVec Aeneas.Std.UScalarTy.Usize.numBits)
        have h1 : (1#usize : Std.Usize).bv.toNat = 1 := rfl
        rw [h1]
        exact (BitVec.toNat_one hpb).symm
      rw [h1u]
      rfl
    rw [hc, hc1] at hr
    simp only [bind_ok, if_true] at hr
    -- hr : ok r = ok ((0#i64 ^^^ (0#i64 ^^^ A)) ^^^ (0#i64 ^^^ (0#i64 ^^^ B)))
    have hrval : r = (0#i64 ^^^ (0#i64 ^^^ AegisDev.i64XorList (nums1.val.drop ((0#usize : Std.Usize) : Nat))))
        ^^^ (0#i64 ^^^ AegisDev.i64XorList (nums2.val.drop ((0#usize : Std.Usize) : Nat))) := by
      exact (AegisDev.ok_inj hr).symm
    rw [AegisDev.i64_zero_xor, AegisDev.i64_zero_xor,
        AegisDev.i64_zero_xor] at hrval
    -- hrval : r = A ^^^ B  with A, B the i64XorLists
    set A := AegisDev.i64XorList (nums1.val.drop ((0#usize : Std.Usize) : Nat)) with hA
    set B := AegisDev.i64XorList (nums2.val.drop ((0#usize : Std.Usize) : Nat)) with hB
    -- nonnegativity of list elements
    have hmem1 : ∀ e ∈ nums1.val, 0 ≤ e.val := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact (helem1 i hi).1
    have hmem2 : ∀ e ∈ nums2.val, 0 ≤ e.val := by
      intro e he
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      exact (helem2 j hj).1
    -- drop 0 = full list
    have hdrop1 : nums1.val.drop ((0#usize : Std.Usize) : Nat) = nums1.val := by
      simp
    have hdrop2 : nums2.val.drop ((0#usize : Std.Usize) : Nat) = nums2.val := by
      simp
    -- get msb/toNat facts
    have hAval : A.bv.msb = false ∧ A.val.toNat = nums1.val.foldr (fun x acc => x.val.toNat ^^^ acc) 0 := by
      rw [hA, hdrop1]; exact AegisDev.i64XorList_msb_and_toNat _ hmem1
    have hBval : B.bv.msb = false ∧ B.val.toNat = nums2.val.foldr (fun x acc => x.val.toNat ^^^ acc) 0 := by
      rw [hB, hdrop2]; exact AegisDev.i64XorList_msb_and_toNat _ hmem2
    -- r = A ^^^ B, nonneg
    have hrAB : r = A ^^^ B := hrval
    -- r.val ≥ 0 since msb of A^^^B is false
    have hmsbAB : (A ^^^ B).bv.msb = false := by
      rw [show ((A ^^^ B).bv) = A.bv ^^^ B.bv from rfl, BitVec.msb_xor, hAval.1, hBval.1]; rfl
    -- the goal: r.val = ↑(sliceXor nums1 ^^^ sliceXor nums2)
    -- sliceXor nums1 = nums1.val.foldr (·.val.toNat ^^^ ·) 0
    have hsx1 : sliceXor nums1 = nums1.val.foldr (fun x acc => x.val.toNat ^^^ acc) 0 := by
      show AegisSpec.XorAllNums.xorAll (AegisSpec.XorAllNums.vals nums1) = _
      unfold AegisSpec.XorAllNums.xorAll AegisSpec.XorAllNums.vals
      rw [List.foldr_map]
    have hsx2 : sliceXor nums2 = nums2.val.foldr (fun x acc => x.val.toNat ^^^ acc) 0 := by
      show AegisSpec.XorAllNums.xorAll (AegisSpec.XorAllNums.vals nums2) = _
      unfold AegisSpec.XorAllNums.xorAll AegisSpec.XorAllNums.vals
      rw [List.foldr_map]
    -- compute r.val.toNat
    have hrval_toNat : r.val.toNat = sliceXor nums1 ^^^ sliceXor nums2 := by
      rw [hrAB]
      have key : ∀ x y : Std.I64, (x ^^^ y).bv = x.bv ^^^ y.bv := fun x y => rfl
      rw [show (A ^^^ B).val.toNat = (A ^^^ B).bv.toInt.toNat from rfl,
          BitVec.toNat_toInt_of_msb _ hmsbAB, key, BitVec.toNat_xor]
      have hAB1 : A.bv.toNat = A.val.toNat := by
        rw [show A.val = A.bv.toInt from rfl, BitVec.toNat_toInt_of_msb _ hAval.1]
      have hAB2 : B.bv.toNat = B.val.toNat := by
        rw [show B.val = B.bv.toInt from rfl, BitVec.toNat_toInt_of_msb _ hBval.1]
      rw [hAB1, hAB2, hsx1, hsx2, hAval.2, hBval.2]
    -- r.val is nonnegative so r.val = ↑r.val.toNat
    have hrnn : 0 ≤ r.val := by
      rw [hrAB]
      show (0 ≤ (A ^^^ B).val)
      have heq : (A ^^^ B).val = (A ^^^ B).bv.toInt := rfl
      rw [heq]
      have hmsb := hmsbAB
      rw [BitVec.msb_eq_toInt] at hmsb
      have hlt : ¬ ((A ^^^ B).bv.toInt < 0) := by
        rwa [decide_eq_false_iff_not] at hmsb
      omega
    rw [show r.val = (r.val.toNat : ℤ) from (Int.toNat_of_nonneg hrnn).symm, hrval_toNat]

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
