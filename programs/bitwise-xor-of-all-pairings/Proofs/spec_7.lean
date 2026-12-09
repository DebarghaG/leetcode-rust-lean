import Aegis.XorAllNums.Code.Funs

/-
Proof of `spec_7` (bitwise-xor-of-all-pairings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.XorAllNums.XorLoop

/-!
Helper lemmas characterizing the value computed by the generated loops
`xor_all_nums_loop0` / `xor_all_nums_loop1` in `Aegis.XorAllNums.Code.Funs`.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.XorAllNums

/-- Bitwise XOR of all elements of `l` starting from index `i` (inclusive). -/
def xorFrom (l : List Std.I64) : Nat → Std.I64
  | i =>
    if h : i < l.length then l[i]'h ^^^ xorFrom l (i + 1) else (0#i64 : Std.I64)
  termination_by i => l.length - i
  decreasing_by omega

/-- One-step unfolding of `Aeneas.Std.loop`. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x = (do
      let r ← body x
      match r with
        | ControlFlow.cont x => Aeneas.Std.loop body x
        | ControlFlow.done x => ok x) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- `Slice.index_usize` in range returns the corresponding element. -/
theorem index_usize_eq_of_lt (s : Slice Std.I64) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  unfold Slice.index_usize
  have hs : s.val[i.val]? = some s.val[i.val] := by simp [h]
  rw [show s[i]? = s.val[i.val]? from rfl, hs]

/-- The successor index in the generated code adds one to the value. -/
theorem usize_add_one_val (i : Std.Usize)
    (h : i.val + 1 < 2 ^ (Std.UScalarTy.Usize.numBits)) :
    (i + 1#usize : Result (Std.UScalar Std.UScalarTy.Usize))
      = ok ⟨i.val + 1, h⟩ := by
  show UScalar.add i (1#usize) = _
  show UScalar.tryMk Std.UScalarTy.Usize (i.val + (1#usize : Std.UScalar Std.UScalarTy.Usize).val) = _
  have hb : i.val + (1#usize : Std.UScalar Std.UScalarTy.Usize).val < 2 ^ (Std.UScalarTy.Usize.numBits) := h
  unfold UScalar.tryMk UScalar.tryMkOpt
  have hbtrue : UScalar.check_bounds Std.UScalarTy.Usize
      (i.val + (1#usize : Std.UScalar Std.UScalarTy.Usize).val) = true := by
    unfold UScalar.check_bounds; rw [decide_eq_true_eq]; exact hb
  rw [dif_pos hbtrue]
  rfl

/-- Bitwise XOR on `Std.I64` is associative. -/
theorem i64_xor_assoc (a b c : Std.I64) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply I64.bv_eq_imp_eq_iff.mpr
  show ((a ^^^ b) ^^^ c).bv = (a ^^^ (b ^^^ c)).bv
  show (((a.xor b).xor c).bv) = (((a.xor (b.xor c)).bv))
  unfold Aeneas.Std.IScalar.xor
  simp only [IScalar.bv_mk_apply]
  rw [BitVec.xor_assoc]

/-- `xor_all_nums_loop0` computes `xor1 ^^^` the XOR of all elements of `nums1`
    from index `i` onwards. -/
theorem xor_all_nums_loop0_eq (nums1 : Slice Std.I64)
    (hlen : nums1.val.length < 2 ^ (Std.UScalarTy.Usize.numBits)) :
    ∀ (n : Nat) (xor1 : Std.I64) (i : Std.Usize), nums1.val.length - i.val = n →
      xor_all_nums_loop0 nums1 xor1 i = ok (xor1 ^^^ xorFrom nums1.val i.val) := by
  intro n
  induction n with
  | zero =>
    intro xor1 i hi
    have hge : ¬ (i.val < nums1.val.length) := by omega
    have hcond : ¬ (i < Slice.len nums1) := by
      intro h
      apply hge
      unfold Slice.len at h
      exact h
    have hbody : xor_all_nums_loop0.body nums1 xor1 i = ok (ControlFlow.done xor1) := by
      unfold xor_all_nums_loop0.body
      rw [if_neg hcond]
    unfold xor_all_nums_loop0
    rw [loop_step]
    simp only []
    rw [hbody]
    simp only [bind_ok]
    have hf : xorFrom nums1.val i.val = (0#i64 : Std.I64) := by
      unfold xorFrom
      rw [dif_neg hge]
    rw [hf]
    apply congrArg
    apply I64.bv_eq_imp_eq_iff.mpr
    show xor1.bv = (xor1 ^^^ (0#i64 : Std.I64)).bv
    symm
    show (xor1.xor (0#i64 : Std.I64)).bv = xor1.bv
    unfold Aeneas.Std.IScalar.xor
    rw [show (0#i64 : Std.I64).bv = 0 from rfl]
    exact BitVec.xor_zero
  | succ m ih =>
    intro xor1 i hi
    have hlt : i.val < nums1.val.length := by omega
    have hcond : i < Slice.len nums1 := by
      show i.val < nums1.val.length
      exact hlt
    have hidx := index_usize_eq_of_lt nums1 i hlt
    have hbounds : i.val + 1 < 2 ^ (Std.UScalarTy.Usize.numBits) := by omega
    have hval := usize_add_one_val i hbounds
    -- the body performs one iteration and recurses with the successor index
    have hbody : xor_all_nums_loop0.body nums1 xor1 i
        = ok (ControlFlow.cont (xor1 ^^^ nums1.val[i.val], (⟨i.val + 1, hbounds⟩ : Std.Usize))) := by
      unfold xor_all_nums_loop0.body
      rw [if_pos hcond, hidx, hval]
      simp only [bind_ok, lift]
      rfl
    -- the loop body performs one iteration, then recurses
    have hiter : xor_all_nums_loop0 nums1 xor1 i
        = xor_all_nums_loop0 nums1 (xor1 ^^^ nums1.val[i.val])
            (⟨i.val + 1, hbounds⟩ : Std.Usize) := by
      unfold xor_all_nums_loop0
      rw [loop_step]
      simp only []
      rw [hbody]
      simp only [bind_ok]
    rw [hiter]
    -- apply the induction hypothesis at the successor index
    have hIH := ih (xor1 ^^^ nums1.val[i.val]) (⟨i.val + 1, hbounds⟩ : Std.Usize) (by
      show nums1.val.length - (i.val + 1) = m
      omega)
    rw [hIH]
    -- reassociate the XORs
    have hxf : xorFrom nums1.val i.val
        = nums1.val[i.val] ^^^ xorFrom nums1.val (i.val + 1) := by
      conv_lhs => unfold xorFrom
      rw [dif_pos hlt]
      rfl
    show ok ((xor1 ^^^ nums1.val[i.val]) ^^^ xorFrom nums1.val (i.val + 1))
        = ok (xor1 ^^^ xorFrom nums1.val i.val)
    rw [hxf, i64_xor_assoc]

/-- `xor_all_nums_loop1` computes `xor2 ^^^` the XOR of all elements of `nums2`
    from index `j` onwards. -/
theorem xor_all_nums_loop1_eq (nums2 : Slice Std.I64)
    (hlen : nums2.val.length < 2 ^ (Std.UScalarTy.Usize.numBits)) :
    ∀ (n : Nat) (xor2 : Std.I64) (j : Std.Usize), nums2.val.length - j.val = n →
      xor_all_nums_loop1 nums2 xor2 j = ok (xor2 ^^^ xorFrom nums2.val j.val) := by
  intro n
  induction n with
  | zero =>
    intro xor2 j hj
    have hge : ¬ (j.val < nums2.val.length) := by omega
    have hcond : ¬ (j < Slice.len nums2) := by
      intro h
      apply hge
      unfold Slice.len at h
      exact h
    have hbody : xor_all_nums_loop1.body nums2 xor2 j = ok (ControlFlow.done xor2) := by
      unfold xor_all_nums_loop1.body
      rw [if_neg hcond]
    unfold xor_all_nums_loop1
    rw [loop_step]
    simp only []
    rw [hbody]
    simp only [bind_ok]
    have hf : xorFrom nums2.val j.val = (0#i64 : Std.I64) := by
      unfold xorFrom
      rw [dif_neg hge]
    rw [hf]
    apply congrArg
    apply I64.bv_eq_imp_eq_iff.mpr
    show xor2.bv = (xor2 ^^^ (0#i64 : Std.I64)).bv
    symm
    show (xor2.xor (0#i64 : Std.I64)).bv = xor2.bv
    unfold Aeneas.Std.IScalar.xor
    rw [show (0#i64 : Std.I64).bv = 0 from rfl]
    exact BitVec.xor_zero
  | succ m ih =>
    intro xor2 j hj
    have hlt : j.val < nums2.val.length := by omega
    have hcond : j < Slice.len nums2 := by
      show j.val < nums2.val.length
      exact hlt
    have hidx := index_usize_eq_of_lt nums2 j hlt
    have hbounds : j.val + 1 < 2 ^ (Std.UScalarTy.Usize.numBits) := by omega
    have hval := usize_add_one_val j hbounds
    have hbody : xor_all_nums_loop1.body nums2 xor2 j
        = ok (ControlFlow.cont (xor2 ^^^ nums2.val[j.val], (⟨j.val + 1, hbounds⟩ : Std.Usize))) := by
      unfold xor_all_nums_loop1.body
      rw [if_pos hcond, hidx, hval]
      simp only [bind_ok, lift]
      rfl
    have hiter : xor_all_nums_loop1 nums2 xor2 j
        = xor_all_nums_loop1 nums2 (xor2 ^^^ nums2.val[j.val])
            (⟨j.val + 1, hbounds⟩ : Std.Usize) := by
      unfold xor_all_nums_loop1
      rw [loop_step]
      simp only []
      rw [hbody]
      simp only [bind_ok]
    rw [hiter]
    have hIH := ih (xor2 ^^^ nums2.val[j.val]) (⟨j.val + 1, hbounds⟩ : Std.Usize) (by
      show nums2.val.length - (j.val + 1) = m
      omega)
    rw [hIH]
    have hxf : xorFrom nums2.val j.val
        = nums2.val[j.val] ^^^ xorFrom nums2.val (j.val + 1) := by
      conv_lhs => unfold xorFrom
      rw [dif_pos hlt]
      rfl
    show ok ((xor2 ^^^ nums2.val[j.val]) ^^^ xorFrom nums2.val (j.val + 1))
        = ok (xor2 ^^^ xorFrom nums2.val j.val)
    rw [hxf, i64_xor_assoc]

/-- The modulo-2 index operation in the generated code returns the value
    `i.val % 2`. -/
theorem usize_mod_two_val (i : Std.Usize) (h : i.val % 2 < 2 ^ (Std.UScalarTy.Usize.numBits)) :
    (i % 2#usize : Result (Std.UScalar Std.UScalarTy.Usize))
      = ok ⟨i.val % 2, h⟩ := by
  unfold instHModUScalarResult
  rfl

/-- Evaluation of `xor_all_nums` when `len(nums1)` is even: the result is
    `if len(nums2) % 2 = 1 then (xor of all nums1) else 0`, depending on the
    second slice only through its length. -/
theorem i64_xor_zero (x : Std.I64) : (0#i64 : Std.I64) ^^^ x = x := by
  apply I64.bv_eq_imp_eq_iff.mpr
  show ((0#i64 : Std.I64) ^^^ x).bv = x.bv
  show ((0#i64 : Std.I64).xor x).bv = x.bv
  unfold Aeneas.Std.IScalar.xor
  simp only [IScalar.bv_mk_apply]
  rw [show (0#i64 : Std.I64).bv = 0 from rfl]
  exact BitVec.zero_xor

theorem xor_all_nums_even (nums1 nums2 : Slice Std.I64)
    (hlen1 : nums1.val.length < 2 ^ (Std.UScalarTy.Usize.numBits))
    (hlen2 : nums2.val.length < 2 ^ (Std.UScalarTy.Usize.numBits))
    (heven : nums1.val.length % 2 = 0) :
    xor_all_nums nums1 nums2 =
      ok (if nums2.val.length % 2 = 1 then (0#i64 ^^^ xorFrom nums1.val 0) else (0#i64 : Std.I64)) := by
  have hloop0 : xor_all_nums_loop0 nums1 0#i64 0#usize
      = ok (xorFrom nums1.val 0) := by
    have := xor_all_nums_loop0_eq nums1 hlen1 nums1.val.length 0#i64 0#usize (by
      show nums1.val.length - (0#usize).val = nums1.val.length
      simp)
    rw [this]
    apply congrArg
    show (0#i64 : Std.I64) ^^^ xorFrom nums1.val (0#usize).val = xorFrom nums1.val 0
    rw [show ((0#usize : Std.Usize)).val = 0 from rfl, i64_xor_zero]
  have hloop1 : xor_all_nums_loop1 nums2 0#i64 0#usize
      = ok (xorFrom nums2.val 0) := by
    have := xor_all_nums_loop1_eq nums2 hlen2 nums2.val.length 0#i64 0#usize (by
      show nums2.val.length - (0#usize).val = nums2.val.length
      simp)
    rw [this]
    apply congrArg
    show (0#i64 : Std.I64) ^^^ xorFrom nums2.val (0#usize).val = xorFrom nums2.val 0
    rw [show ((0#usize : Std.Usize)).val = 0 from rfl, i64_xor_zero]
  have hpow : (2:Nat) ≤ 2 ^ (Std.UScalarTy.Usize.numBits) := by
    have hb : 1 ≤ Std.UScalarTy.Usize.numBits := by
      have heq : Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl
      rw [heq]
      rcases System.Platform.numBits_eq with h | h <;> omega
    calc (2:Nat) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (Std.UScalarTy.Usize.numBits) := Nat.pow_le_pow_right (by norm_num) hb
  have hlt2 : nums2.val.length % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hlt1 : nums1.val.length % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hmodbound2 : (Slice.len nums2).val % 2 < 2 ^ (Std.UScalarTy.Usize.numBits) := by
    show nums2.val.length % 2 < 2 ^ (Std.UScalarTy.Usize.numBits)
    exact lt_of_lt_of_le hlt2 hpow
  have hmodbound1 : (Slice.len nums1).val % 2 < 2 ^ (Std.UScalarTy.Usize.numBits) := by
    show nums1.val.length % 2 < 2 ^ (Std.UScalarTy.Usize.numBits)
    exact lt_of_lt_of_le hlt1 hpow
  have hmod2 : (Slice.len nums2) % 2#usize
      = ok ⟨(Slice.len nums2).val % 2, hmodbound2⟩ := usize_mod_two_val _ hmodbound2
  have hmod1 : (Slice.len nums1) % 2#usize
      = ok ⟨(Slice.len nums1).val % 2, hmodbound1⟩ := usize_mod_two_val _ hmodbound1
  unfold xor_all_nums
  rw [hloop0, hloop1]
  simp only []
  rw [hmod2, hmod1]
  simp only [bind_ok]
  -- the outer `if` condition `(⟨nums1.len%2,_⟩ = 1#usize)` is false
  have hc1 : ¬ ((⟨(Slice.len nums1).val % 2, hmodbound1⟩ : Std.UScalar Std.UScalarTy.Usize) = 1#usize) := by
    intro hc
    have hval := congrArg Std.UScalar.val hc
    have : nums1.val.length % 2 = 1 := hval
    omega
  simp only [if_neg hc1]
  -- the inner condition `cond2` holds iff `nums2.val.length % 2 = 1`
  have hcond2 : ((⟨(Slice.len nums2).val % 2, hmodbound2⟩ : Std.UScalar Std.UScalarTy.Usize) = 1#usize)
      ↔ (nums2.val.length % 2 = 1) := by
    constructor
    · intro hc; exact congrArg Std.UScalar.val hc
    · intro hc
      have hval : (⟨(Slice.len nums2).val % 2, hmodbound2⟩ : Std.UScalar Std.UScalarTy.Usize).val
          = (1#usize).val := by
        show nums2.val.length % 2 = 1
        exact hc
      exact UScalar.val_eq_imp_iff.mpr hval
  simp only [hcond2]
  by_cases h2 : nums2.val.length % 2 = 1
  · simp only [if_pos h2, bind_ok]
  · simp only [if_neg h2, bind_ok]

end Aegis.XorAllNums

end -- Aegis.XorAllNums.XorLoop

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
    have hpow : (100000:Nat) < 2 ^ (Std.UScalarTy.Usize.numBits) := by
      have hb : 17 ≤ Std.UScalarTy.Usize.numBits := by
        have heq : Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl
        rw [heq]
        rcases System.Platform.numBits_eq with h | h <;> omega
      calc (100000:Nat) < 2 ^ 17 := by norm_num
        _ ≤ 2 ^ (Std.UScalarTy.Usize.numBits) := Nat.pow_le_pow_right (by norm_num) hb
    have hlen1 : nums1.val.length < 2 ^ (Std.UScalarTy.Usize.numBits) :=
      lt_of_le_of_lt (by omega) hpow
    have hlenb : b.val.length < 2 ^ (Std.UScalarTy.Usize.numBits) := by
      rw [hb_len]; exact lt_of_le_of_lt (by omega) hpow
    have hlenb' : b'.val.length < 2 ^ (Std.UScalarTy.Usize.numBits) := by
      rw [hb'_len]; exact lt_of_le_of_lt (by omega) hpow
    have heven : nums1.val.length % 2 = 0 := Nat.even_iff.mp hlen1_even
    have hcond : (b.val.length % 2 = 1) ↔ (b'.val.length % 2 = 1) := by
      rw [hb_len, hb'_len]
    intro r r' hr hr'
    rw [Aegis.XorAllNums.xor_all_nums_even nums1 b hlen1 hlenb heven] at hr
    rw [Aegis.XorAllNums.xor_all_nums_even nums1 b' hlen1 hlenb' heven] at hr'
    have ok_inj : ∀ {x y : Std.I64}, (ok x : Result Std.I64) = ok y → x = y := by
      intro x y heq
      unfold Aeneas.Std.Result at heq
      simp only [Aeneas.Std.Result.ok, Aeneas.Data.Coinductive.ITree.fold,
        Aeneas.Data.Coinductive.ITree.ret] at heq
      have h2 := congrArg (fun t : Data.Coinductive.CoInd (Data.Coinductive.ITreeF Aeneas.Std.RustEffect Std.I64) => t.approx 1) heq
      have h3 : (Data.Coinductive.ITreeF.ret x :
            Data.Coinductive.ITreeF Aeneas.Std.RustEffect Std.I64
              (Data.Coinductive.CoIndN _ 0)) = Data.Coinductive.ITreeF.ret y := h2
      exact (Data.Coinductive.ITreeF.ret.injEq x y).mp h3
    have hval : (if b.val.length % 2 = 1 then (0#i64 ^^^ Aegis.XorAllNums.xorFrom nums1.val 0)
          else (0#i64 : Std.I64))
        = (if b'.val.length % 2 = 1 then (0#i64 ^^^ Aegis.XorAllNums.xorFrom nums1.val 0)
          else (0#i64 : Std.I64)) := by
      by_cases h : b.val.length % 2 = 1
      · rw [if_pos h, if_pos (hcond.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hcond.mpr h'))]
    have e1 : (if b.val.length % 2 = 1 then (0#i64 ^^^ Aegis.XorAllNums.xorFrom nums1.val 0)
          else (0#i64 : Std.I64)) = r := ok_inj hr
    have e2 : (if b'.val.length % 2 = 1 then (0#i64 ^^^ Aegis.XorAllNums.xorFrom nums1.val 0)
          else (0#i64 : Std.I64)) = r' := ok_inj hr'
    rw [← e1, ← e2, hval]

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
