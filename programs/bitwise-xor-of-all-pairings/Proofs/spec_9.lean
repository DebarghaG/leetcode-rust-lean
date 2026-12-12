import Aegis.XorAllNums.Code.Funs

/-
Proof of `spec_9` (bitwise-xor-of-all-pairings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.XorAllNums.Helpers

namespace Aegis.XorAllNums

open Aeneas Aeneas.Std Result ControlFlow Error

/-- Every `I64` equals the scalar built from its own bitvector. -/
theorem eq_bv_mk (x : Std.I64) :
    x = Aeneas.Std.IScalar.mk (ty := Std.IScalarTy.I64) x.bv := rfl

/-- The underlying bitvector of the `I64` zero is the zero bitvector. -/
theorem bv_zero_i64 : ((0#i64 : Std.I64)).bv = (0 : BitVec 64) := by
  have h : (0#i64 : Std.I64) = Aeneas.Std.IScalar.mk (0 : BitVec (Std.IScalarTy.I64).numBits) :=
    rfl
  rw [h, IScalar.bv_mk_apply]

/-- XOR with zero is the identity on `I64`. -/
theorem xor_i64_def (x y : Std.I64) :
    x ^^^ y = Aeneas.Std.IScalar.mk (ty := Std.IScalarTy.I64) (x.bv ^^^ y.bv) := rfl

theorem xor_i64_zero (x : Std.I64) : x ^^^ (0#i64) = x := by
  have hb : ((0#i64 : Std.I64)).bv = (0 : BitVec 64) := bv_zero_i64
  rw [xor_i64_def, eq_bv_mk x]
  congr 1
  simp only [IScalar.bv_mk_apply, hb]
  exact BitVec.xor_zero

/-- XOR on `I64` is commutative. -/
theorem xor_i64_comm (x y : Std.I64) : x ^^^ y = y ^^^ x := by
  rw [xor_i64_def, xor_i64_def]
  congr 1
  exact BitVec.xor_comm _ _

/-- XOR on `I64` is associative. -/
theorem xor_i64_assoc (x y z : Std.I64) :
    x ^^^ (y ^^^ z) = (x ^^^ y) ^^^ z := by
  rw [xor_i64_def, xor_i64_def, xor_i64_def]
  congr 1
  exact (BitVec.xor_assoc _ _ _).symm

/-- Monadic increment of a `Usize` when the result stays below the word size. -/
theorem incr_eq_ok (i : Std.Usize) (h : (i:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize) = ok (⟨(i:ℕ) + 1, h⟩ : Std.Usize) := by
  show UScalar.add i (1#usize) = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  have hb : decide ((i:ℕ) + ↑(1#usize) < 2 ^ UScalarTy.Usize.numBits) = true := by
    simp only [decide_eq_true_eq]; exact h
  simp only [hb, dif_pos]
  rfl

/-- Indexing a slice at a valid index via `index_usize` returns the element. -/
theorem index_usize_eq_ok (s : Slice Std.I64) (i : Std.Usize) (h : (i:ℕ) < s.val.length) :
    Slice.index_usize s i = ok (s.val[(i:ℕ)]) := by
  unfold Slice.index_usize
  cases hres : s[(i:ℕ)]? with
  | none => simp_all
  | some x =>
    obtain ⟨h2, h3⟩ := List.getElem_of_getElem? (l := s.val) (i := (i:ℕ)) (a := x) hres
    simp_all

/-- One-step unfolding of an Aeneas `loop`. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x
          match r with
            | cont y => Aeneas.Std.loop body y
            | done y => ok y) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- Binding a `Result.ok` in Aeneas monads reduces to applying the function. -/
theorem bind_ok {α β : Type} (a : α) (f : α → Result β) :
    Aeneas.Std.bind (ok a) f = f a := Std.pure_bind a f

/-- The length of a slice is below the word size. -/
theorem len_lt_two_pow (s : Slice Std.I64) :
    s.val.length < 2 ^ UScalarTy.Usize.numBits := by
  have h := UScalar.hmax (Slice.len s)
  simpa [Slice.len] using h

/-- Foldr XOR of a list of `I64`, starting from `0`. -/
def xorList (l : List Std.I64) : Std.I64 := l.foldr (· ^^^ ·) (0#i64)

theorem xorList_nil : xorList ([] : List Std.I64) = (0#i64) := rfl

theorem xorList_cons (x : Std.I64) (l : List Std.I64) :
    xorList (x :: l) = x ^^^ xorList l := rfl

/-- One forward step of `loop0` when the index is in bounds: it advances the
    index by one and XORs the current element into the accumulator. -/
theorem loop0_step (nums1 : Slice Std.I64) (init : Std.I64) (i : Std.Usize)
    (hlt : (i : ℕ) < nums1.val.length) :
    xor_all_nums_loop0 nums1 init i =
      xor_all_nums_loop0 nums1 (init ^^^ nums1.val[(i : ℕ)])
        (⟨(i : ℕ) + 1, by
          have := len_lt_two_pow nums1; omega⟩ : Std.Usize) := by
  have hlen : (nums1.len : ℕ) = nums1.val.length := rfl
  have hcond_iff : (i < nums1.len) ↔ (i : ℕ) < nums1.val.length := by
    rw [← hlen]; rfl
  have hcond : i < nums1.len := hcond_iff.mpr hlt
  rw [show xor_all_nums_loop0 nums1 init i =
      Aeneas.Std.loop
        (fun x => match x with
          | (xor11, i1) => xor_all_nums_loop0.body nums1 xor11 i1) (init, i) from rfl,
      loop_step]
  simp only [xor_all_nums_loop0.body]
  rw [if_pos hcond]
  rw [index_usize_eq_ok nums1 i hlt]
  have hbound : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have := len_lt_two_pow nums1; omega
  rw [incr_eq_ok i hbound]
  simp only [lift, bind_ok]
  -- goal: loop body (init^^^elem, ⟨i+1⟩) = loop0 nums1 (init^^^elem) ⟨i+1⟩
  show Aeneas.Std.loop
        (fun x => if x.2 < nums1.len then do
          let i2 ← nums1.index_usize x.2
          let i3 ← x.2 + 1#usize
          ok (cont (x.1 ^^^ i2, i3))
        else ok (done x.1))
        (init ^^^ nums1.val[(i : ℕ)], ⟨(i : ℕ) + 1, hbound⟩) =
      Aeneas.Std.loop
        (fun x => match x with
          | (xor11, i1) => xor_all_nums_loop0.body nums1 xor11 i1)
        (init ^^^ nums1.val[(i : ℕ)], ⟨(i : ℕ) + 1, hbound⟩)
  simp only [xor_all_nums_loop0.body, lift]
  congr 1
  funext x
  simp only [bind_ok]

/-- Characterization of `loop0`: starting from index `i` with accumulator `init`,
    the loop returns `init` XORed with the XOR of the tail of the slice starting at `i`. -/
theorem loop0_eq (nums1 : Slice Std.I64) :
    ∀ (n : ℕ) (i : Std.Usize) (init : Std.I64),
      (i : ℕ) + n = nums1.val.length →
      xor_all_nums_loop0 nums1 init i = ok (init ^^^ xorList (nums1.val.drop (i : ℕ))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i init hn
    have hlen : (nums1.len : ℕ) = nums1.val.length := rfl
    by_cases hcond : (i : ℕ) < nums1.val.length
    · -- condition true: take one step and apply the IH
      have hstep := loop0_step nums1 init i hcond
      have hbound : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have := len_lt_two_pow nums1; omega
      have hn1 : ((⟨(i : ℕ) + 1, hbound⟩ : Std.Usize) : ℕ) + (n - 1) = nums1.val.length := by
        change (i : ℕ) + 1 + (n - 1) = nums1.val.length; omega
      have hres := ih (n - 1) (by omega)
        (⟨(i : ℕ) + 1, hbound⟩ : Std.Usize) (init ^^^ nums1.val[(i : ℕ)]) hn1
      rw [hstep, hres]
      have hdrop : nums1.val.drop (i : ℕ) =
          nums1.val[(i : ℕ)] :: nums1.val.drop ((i : ℕ) + 1) :=
        List.drop_eq_getElem_cons hcond
      rw [hdrop, xorList_cons, xor_i64_assoc]
      rfl
    · -- condition false: the loop terminates immediately
      have hcond_iff : (i < nums1.len) ↔ (i : ℕ) < nums1.val.length := by
        rw [← hlen]; rfl
      have hge : nums1.val.length ≤ (i : ℕ) := by
        omega
      have heq : (i : ℕ) = nums1.val.length := by omega
      rw [show xor_all_nums_loop0 nums1 init i =
          Aeneas.Std.loop
            (fun x => match x with
              | (xor11, i1) => xor_all_nums_loop0.body nums1 xor11 i1) (init, i) from rfl,
          loop_step]
      simp only [xor_all_nums_loop0.body]
      have hcond' : ¬ (i < nums1.len) := fun h => hcond (hcond_iff.mp h)
      rw [if_neg hcond']
      rw [List.drop_of_length_le (by rw [heq]), xorList_nil]
      rw [bind_ok]
      show ok init = ok (init ^^^ (0#i64))
      congr 1
      exact (xor_i64_zero init).symm

/-- One forward step of `loop1` when the index is in bounds. -/
theorem loop1_step (nums2 : Slice Std.I64) (init : Std.I64) (i : Std.Usize)
    (hlt : (i : ℕ) < nums2.val.length) :
    xor_all_nums_loop1 nums2 init i =
      xor_all_nums_loop1 nums2 (init ^^^ nums2.val[(i : ℕ)])
        (⟨(i : ℕ) + 1, by
          have := len_lt_two_pow nums2; omega⟩ : Std.Usize) := by
  have hlen : (nums2.len : ℕ) = nums2.val.length := rfl
  have hcond_iff : (i < nums2.len) ↔ (i : ℕ) < nums2.val.length := by
    rw [← hlen]; rfl
  have hcond : i < nums2.len := hcond_iff.mpr hlt
  rw [show xor_all_nums_loop1 nums2 init i =
      Aeneas.Std.loop
        (fun x => match x with
          | (xor11, i1) => xor_all_nums_loop1.body nums2 xor11 i1) (init, i) from rfl,
      loop_step]
  simp only [xor_all_nums_loop1.body]
  rw [if_pos hcond]
  rw [index_usize_eq_ok nums2 i hlt]
  have hbound : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have := len_lt_two_pow nums2; omega
  rw [incr_eq_ok i hbound]
  simp only [lift, bind_ok]
  show Aeneas.Std.loop
        (fun x => if x.2 < nums2.len then do
          let i2 ← nums2.index_usize x.2
          let i3 ← x.2 + 1#usize
          ok (cont (x.1 ^^^ i2, i3))
        else ok (done x.1))
        (init ^^^ nums2.val[(i : ℕ)], ⟨(i : ℕ) + 1, hbound⟩) =
      Aeneas.Std.loop
        (fun x => match x with
          | (xor11, i1) => xor_all_nums_loop1.body nums2 xor11 i1)
        (init ^^^ nums2.val[(i : ℕ)], ⟨(i : ℕ) + 1, hbound⟩)
  simp only [xor_all_nums_loop1.body, lift]
  congr 1
  funext x
  simp only [bind_ok]

/-- Characterization of `loop1`. -/
theorem loop1_eq (nums2 : Slice Std.I64) :
    ∀ (n : ℕ) (i : Std.Usize) (init : Std.I64),
      (i : ℕ) + n = nums2.val.length →
      xor_all_nums_loop1 nums2 init i = ok (init ^^^ xorList (nums2.val.drop (i : ℕ))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i init hn
    have hlen : (nums2.len : ℕ) = nums2.val.length := rfl
    by_cases hcond : (i : ℕ) < nums2.val.length
    · have hstep := loop1_step nums2 init i hcond
      have hbound : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have := len_lt_two_pow nums2; omega
      have hn1 : ((⟨(i : ℕ) + 1, hbound⟩ : Std.Usize) : ℕ) + (n - 1) = nums2.val.length := by
        change (i : ℕ) + 1 + (n - 1) = nums2.val.length; omega
      have hres := ih (n - 1) (by omega)
        (⟨(i : ℕ) + 1, hbound⟩ : Std.Usize) (init ^^^ nums2.val[(i : ℕ)]) hn1
      rw [hstep, hres]
      have hdrop : nums2.val.drop (i : ℕ) =
          nums2.val[(i : ℕ)] :: nums2.val.drop ((i : ℕ) + 1) :=
        List.drop_eq_getElem_cons hcond
      rw [hdrop, xorList_cons, xor_i64_assoc]
      rfl
    · have hcond_iff : (i < nums2.len) ↔ (i : ℕ) < nums2.val.length := by
        rw [← hlen]; rfl
      have hge : nums2.val.length ≤ (i : ℕ) := by omega
      have heq : (i : ℕ) = nums2.val.length := by omega
      rw [show xor_all_nums_loop1 nums2 init i =
          Aeneas.Std.loop
            (fun x => match x with
              | (xor11, i1) => xor_all_nums_loop1.body nums2 xor11 i1) (init, i) from rfl,
          loop_step]
      simp only [xor_all_nums_loop1.body]
      have hcond' : ¬ (i < nums2.len) := fun h => hcond (hcond_iff.mp h)
      rw [if_neg hcond']
      rw [List.drop_of_length_le (by rw [heq]), xorList_nil]
      rw [bind_ok]
      show ok init = ok (init ^^^ (0#i64))
      congr 1
      exact (xor_i64_zero init).symm

/-- The loop0 started at the initial state computes the XOR of the whole list. -/
theorem loop0_init (nums1 : Slice Std.I64) :
    xor_all_nums_loop0 nums1 (0#i64) (0#usize) = ok (xorList nums1.val) := by
  have h := loop0_eq nums1 nums1.val.length (0#usize) (0#i64) (by simp)
  rw [h]
  have hdrop : nums1.val.drop ((0#usize : Std.Usize) : ℕ) = nums1.val := by
    simp
  rw [hdrop]
  rw [show ok ((0#i64) ^^^ xorList nums1.val) = ok (xorList nums1.val) by
    rw [xor_i64_comm, xor_i64_zero]]

theorem loop1_init (nums2 : Slice Std.I64) :
    xor_all_nums_loop1 nums2 (0#i64) (0#usize) = ok (xorList nums2.val) := by
  have h := loop1_eq nums2 nums2.val.length (0#usize) (0#i64) (by simp)
  rw [h]
  have hdrop : nums2.val.drop ((0#usize : Std.Usize) : ℕ) = nums2.val := by
    simp
  rw [hdrop]
  rw [show ok ((0#i64) ^^^ xorList nums2.val) = ok (xorList nums2.val) by
    rw [xor_i64_comm, xor_i64_zero]]

/-- The bound for a `% 2` residue inside a `Usize`. -/
theorem two_le_two_pow : (2 : ℕ) ≤ 2 ^ UScalarTy.Usize.numBits := by
  have hpos : 1 ≤ UScalarTy.Usize.numBits := by
    have : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    rw [this]; exact System.Platform.numBits_pos
  calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hpos

/-- The length-mod-2 monadic operation returns the natural-number parity as a
    `Usize`. -/
theorem len_mod_two_eq_ok (s : Slice Std.I64) :
    (Slice.len s % 2#usize) = ok (⟨s.val.length % 2, by
      have := two_le_two_pow; omega⟩ : Std.Usize) := by
  rfl

/-- The residue equality reduces, as a proposition, to the nat parity. -/
@[simp]
theorem res_eq_one (k : ℕ) (hk : k < 2 ^ UScalarTy.Usize.numBits) :
    ((⟨k, hk⟩ : Std.Usize) = 1#usize) = (k = 1) := by
  apply propext
  constructor
  · intro h
    have := congrArg (fun (u : Std.Usize) => (u : ℕ)) h
    exact this
  · intro h
    have hk1 : k = 1 := h
    subst hk1
    rfl

/-- Closed form of `xor_all_nums`: it is the XOR combination of the two list
    XORs, controlled by the parities of the lengths. -/
theorem xor_all_nums_eq (nums1 nums2 : Slice Std.I64) :
    xor_all_nums nums1 nums2 =
      ok (((if (nums2.val.length % 2 = 1) then (0#i64) ^^^ xorList nums1.val
            else (0#i64)) ^^^
          (if (nums1.val.length % 2 = 1) then xorList nums2.val else (0#i64)))) := by
  rw [xor_all_nums]
  rw [loop0_init, loop1_init]
  simp only [len_mod_two_eq_ok, bind_ok, res_eq_one]
  by_cases hc2 : nums2.val.length % 2 = 1 <;> by_cases hc1 : nums1.val.length % 2 = 1
  · -- both odd
    simp only [if_pos hc2, if_pos hc1, bind_ok]
  · -- len2 odd, len1 even
    simp only [if_pos hc2, if_neg hc1, bind_ok]
    rw [xor_i64_zero]
  · -- len2 even, len1 odd
    simp only [if_neg hc2, if_pos hc1, bind_ok]
  · -- both even
    simp only [if_neg hc2, if_neg hc1, bind_ok]
    rw [xor_i64_zero]

/-- The result of `xor_all_nums` is invariant under swapping the two slices. -/
theorem xor_all_nums_comm (nums1 nums2 : Slice Std.I64) :
    xor_all_nums nums1 nums2 = xor_all_nums nums2 nums1 := by
  rw [xor_all_nums_eq, xor_all_nums_eq]
  congr 1
  by_cases h2 : nums2.val.length % 2 = 1 <;> by_cases h1 : nums1.val.length % 2 = 1
  · -- both odd
    rw [if_pos h2, if_pos h1, if_pos h2, if_pos h1]
    rw [← xor_i64_assoc, xor_i64_comm (xorList nums1.val), xor_i64_assoc]
  · -- len2 odd, len1 even
    rw [if_pos h2, if_neg h1, if_pos h2, if_neg h1]
    rw [xor_i64_zero]
  · -- len2 even, len1 odd
    rw [if_neg h2, if_pos h1, if_neg h2, if_pos h1]
    rw [xor_i64_zero]
  · -- both even
    rw [if_neg h2, if_neg h1, if_neg h2, if_neg h1]

end Aegis.XorAllNums

end -- Aegis.XorAllNums.Helpers

/-!
# Specifications of `Aegis.XorAllNums.xor_all_nums`

LeetCode problem `bitwise-xor-of-all-pairings`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

#check @Aegis.XorAllNums.xor_all_nums
#print Aegis.XorAllNums.xor_all_nums_loop0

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
    intro r r' h1 h2
    have hcomm := Aegis.XorAllNums.xor_all_nums_comm nums1 nums2
    rw [hcomm] at h1
    have heq : (ok r : Result Std.I64) = ok r' := h1.symm.trans h2
    exact (ok.injEq ..).mp heq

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
