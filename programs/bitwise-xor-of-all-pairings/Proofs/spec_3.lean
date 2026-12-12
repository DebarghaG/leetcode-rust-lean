import Aegis.XorAllNums.Code.Funs
import Aeneas

/-
Proof of `spec_3` (bitwise-xor-of-all-pairings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.XorAllNums.Helpers

/-!
Helper lemmas for reasoning about Aeneas `loop`-based computations.
-/

namespace Dev

open Aeneas Aeneas.Std Aegis.XorAllNums

/-- Unfolding equation for `Aeneas.Std.loop`. -/
theorem std_loop_eq {α β : Type}
    (body : α → Aeneas.Std.Result (Aeneas.Std.ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      Aeneas.Std.bind (body x) (fun r =>
        match r with
        | Aeneas.Std.ControlFlow.cont s => Aeneas.Std.loop body s
        | Aeneas.Std.ControlFlow.done y => Aeneas.Std.Result.ok y) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- XOR of the suffix of `l` starting at index `i`, with `n` elements, accumulating into `acc`. -/
def suffixXor (l : List Std.I64) (i n : Nat) (acc : Std.I64) : Std.I64 :=
  match n with
  | 0 => acc
  | n+1 => if h : i < l.length then suffixXor l (i+1) n (acc ^^^ l[i]) else acc

theorem suffixXor_succ (l : List Std.I64) (i n : Nat) (acc : Std.I64)
    (h : i < l.length) :
    suffixXor l i (n+1) acc = suffixXor l (i+1) n (acc ^^^ l[i]) := by
  conv_lhs => rw [suffixXor]
  rw [dif_pos h]

/-- Monadic successor of a `Usize` index reduces to `ok` of the plain successor value,
    provided the value stays below the word size. -/
theorem add_succ_ok (i : Std.Usize) (hlt : (i : Nat) + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize) :
    ∃ u : Std.Usize, (i + 1#usize : Aeneas.Std.Result Std.Usize) = Aeneas.Std.Result.ok u ∧ u.val = (i : Nat) + 1 := by
  refine ⟨⟨(i : Nat) + 1, hlt⟩, ?_, rfl⟩
  show UScalar.tryMk UScalarTy.Usize ((i : Nat) + 1) = _
  unfold UScalar.tryMk UScalar.tryMkOpt UScalar.ofNatCore
  rw [dif_pos (by simp only [UScalar.check_bounds, decide_eq_true_eq]; exact hlt)]
  rfl

/-- Characterization of `xor_all_nums_loop0`. -/

theorem loop0_eq (nums1 : Slice Std.I64) (acc : Std.I64) (i : Std.Usize) (n : Nat)
    (hlen : nums1.val.length ≤ 100000)
    (h : (i : Nat) + n = Slice.len nums1) :
    xor_all_nums_loop0 nums1 acc i = Aeneas.Std.Result.ok (suffixXor nums1.val (i : Nat) n acc) := by
  induction n generalizing i acc with
  | zero =>
      -- i = len, loop terminates immediately
      have hi : (i : Nat) = Slice.len nums1 := by omega
      rw [xor_all_nums_loop0, std_loop_eq]
      simp only [xor_all_nums_loop0.body]
      have hcond : ¬ (i < nums1.len) := by
        intro hlt
        have key : ∀ (a b : Std.Usize), (a < b) ↔ ((a : Nat) < (b : Nat)) :=
          fun a b => UScalar.lt_equiv a b
        have h2 : (i : Nat) < (nums1.len : Nat) := key i nums1.len |>.mp hlt
        omega
      rw [if_neg hcond]
      simp only [Std.pure_bind]
      rfl
  | succ n ih =>
      have hlt : (i : Nat) < Slice.len nums1 := by omega
      have hcond : i < nums1.len := by
        have key : ∀ (a b : Std.Usize), (a < b) ↔ ((a : Nat) < (b : Nat)) :=
          fun a b => UScalar.lt_equiv a b
        exact (key i nums1.len).mpr (by simpa using hlt)
      have hidx : (i : Nat) < nums1.val.length := by simpa using hlt
      -- unfolding equation for the body at a positive index
      have hbody : xor_all_nums_loop0.body nums1 acc i =
          Aeneas.Std.bind (Slice.index_usize nums1 i) (fun i2 =>
            Aeneas.Std.bind (lift (acc ^^^ i2)) (fun xor11 =>
              Aeneas.Std.bind (i + 1#usize) (fun i3 =>
                Aeneas.Std.Result.ok (ControlFlow.cont (xor11, i3))))) := by
        conv_lhs => rw [xor_all_nums_loop0.body]
        rw [if_pos hcond]
      rw [xor_all_nums_loop0, std_loop_eq]
      show Aeneas.Std.bind (xor_all_nums_loop0.body nums1 acc i) _ = _
      rw [hbody]
      -- reduce the inner binds: index_usize, lift, and the value coercion
      have hidx_usize : Slice.index_usize nums1 i =
          Aeneas.Std.Result.ok (nums1.val[(i : Nat)]) := by
        simp only [Slice.index_usize]
        rw [show nums1[i]? = (↑nums1 : List Std.I64)[(i:Nat)]? from rfl,
            List.getElem?_eq_getElem hidx]
      have hlift : ∀ (x : Std.I64), lift x = Aeneas.Std.Result.ok x := fun x => rfl
      -- bound: i.val + 1 < 2^numBits (since len ≤ 100000 < 2^32 ≤ 2^numBits)
      have hbits : (32 : Nat) ≤ UScalarTy.numBits UScalarTy.Usize := by
        show (32 : Nat) ≤ System.Platform.numBits
        exact System.Platform.le_numBits
      have hbound : (i : Nat) + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
        have h1 : (100001 : Nat) ≤ 2 ^ 32 := by norm_num
        have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.numBits UScalarTy.Usize :=
          Nat.pow_le_pow_right (by norm_num) hbits
        have h3 : (i : Nat) < nums1.val.length := hidx
        omega
      obtain ⟨u, hu_add, hu_val⟩ := add_succ_ok i hbound
      -- reduce inner binds
      simp only [hidx_usize, hlift, Std.pure_bind]
      -- now the outer match on cont: reduce the monadic add bind
      rw [hu_add]
      simp only [Std.pure_bind]
      -- goal: loop body (acc ^^^ nums1[i]) u = ok (suffixXor ... (n+1) acc)
      have hi3 : (u : Nat) + n = Slice.len nums1 := by
        rw [hu_val]; omega
      rw [suffixXor_succ _ _ _ _ hidx, ← hu_val]
      show xor_all_nums_loop0 nums1 (acc ^^^ nums1.val[(i : Nat)]) u = _
      exact ih (acc ^^^ nums1.val[(i : Nat)]) u hi3

/-- Characterization of `xor_all_nums_loop1`. -/

theorem loop1_eq (nums2 : Slice Std.I64) (acc : Std.I64) (j : Std.Usize) (n : Nat)
    (hlen : nums2.val.length ≤ 100000)
    (h : (j : Nat) + n = Slice.len nums2) :
    xor_all_nums_loop1 nums2 acc j = Aeneas.Std.Result.ok (suffixXor nums2.val (j : Nat) n acc) := by
  induction n generalizing j acc with
  | zero =>
      have hi : (j : Nat) = Slice.len nums2 := by omega
      rw [xor_all_nums_loop1, std_loop_eq]
      simp only [xor_all_nums_loop1.body]
      have hcond : ¬ (j < nums2.len) := by
        intro hlt
        have key : ∀ (a b : Std.Usize), (a < b) ↔ ((a : Nat) < (b : Nat)) :=
          fun a b => UScalar.lt_equiv a b
        have h2 : (j : Nat) < (nums2.len : Nat) := key j nums2.len |>.mp hlt
        omega
      rw [if_neg hcond]
      simp only [Std.pure_bind]
      rfl
  | succ n ih =>
      have hlt : (j : Nat) < Slice.len nums2 := by omega
      have hcond : j < nums2.len := by
        have key : ∀ (a b : Std.Usize), (a < b) ↔ ((a : Nat) < (b : Nat)) :=
          fun a b => UScalar.lt_equiv a b
        exact (key j nums2.len).mpr (by simpa using hlt)
      have hidx : (j : Nat) < nums2.val.length := by simpa using hlt
      have hbody : xor_all_nums_loop1.body nums2 acc j =
          Aeneas.Std.bind (Slice.index_usize nums2 j) (fun i2 =>
            Aeneas.Std.bind (lift (acc ^^^ i2)) (fun xor21 =>
              Aeneas.Std.bind (j + 1#usize) (fun j3 =>
                Aeneas.Std.Result.ok (ControlFlow.cont (xor21, j3))))) := by
        conv_lhs => rw [xor_all_nums_loop1.body]
        rw [if_pos hcond]
      rw [xor_all_nums_loop1, std_loop_eq]
      show Aeneas.Std.bind (xor_all_nums_loop1.body nums2 acc j) _ = _
      rw [hbody]
      have hidx_usize : Slice.index_usize nums2 j =
          Aeneas.Std.Result.ok (nums2.val[(j : Nat)]) := by
        simp only [Slice.index_usize]
        rw [show nums2[j]? = (↑nums2 : List Std.I64)[(j:Nat)]? from rfl,
            List.getElem?_eq_getElem hidx]
      have hlift : ∀ (x : Std.I64), lift x = Aeneas.Std.Result.ok x := fun x => rfl
      have hbits : (32 : Nat) ≤ UScalarTy.numBits UScalarTy.Usize := by
        show (32 : Nat) ≤ System.Platform.numBits
        exact System.Platform.le_numBits
      have hbound : (j : Nat) + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
        have h1 : (100001 : Nat) ≤ 2 ^ 32 := by norm_num
        have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.numBits UScalarTy.Usize :=
          Nat.pow_le_pow_right (by norm_num) hbits
        have h3 : (j : Nat) < nums2.val.length := hidx
        omega
      obtain ⟨u, hu_add, hu_val⟩ := add_succ_ok j hbound
      simp only [hidx_usize, hlift, Std.pure_bind]
      rw [hu_add]
      simp only [Std.pure_bind]
      have hi3 : (u : Nat) + n = Slice.len nums2 := by
        rw [hu_val]; omega
      rw [suffixXor_succ _ _ _ _ hidx, ← hu_val]
      show xor_all_nums_loop1 nums2 (acc ^^^ nums2.val[(j : Nat)]) u = _
      exact ih (acc ^^^ nums2.val[(j : Nat)]) u hi3

/-- For a nonnegative `I64`, the integer value equals the natural number of its bit vector. -/
theorem ival_eq (c : Std.I64) (h : 0 ≤ c.val) : c.val = (c.bv.toNat : ℤ) := by
  show c.bv.toInt = _
  apply BitVec.toInt_eq_toNat_of_lt
  have := (BitVec.toInt_pos_iff (w := 64) (x := c.bv)).mp h
  simpa using this

/-- The result of an `I64` bitwise XOR stays below `2^30` when both operands do. -/
theorem xor_bound (a b : Std.I64) (ha0 : 0 ≤ a.val) (ha : a.val < 2^30)
    (hb0 : 0 ≤ b.val) (hb : b.val < 2^30) :
    0 ≤ (a ^^^ b).val ∧ (a ^^^ b).val < 2^30 := by
  have hat : a.bv.toNat < 2^30 := by
    have := ival_eq a ha0; rw [this] at ha; exact_mod_cast ha
  have hbt : b.bv.toNat < 2^30 := by
    have := ival_eq b hb0; rw [this] at hb; exact_mod_cast hb
  have hxor : (a ^^^ b).bv.toNat = a.bv.toNat ^^^ b.bv.toNat := by
    show (a.bv ^^^ b.bv).toNat = _
    exact BitVec.toNat_xor _ _
  have hlt : (a ^^^ b).bv.toNat < 2^30 := by
    rw [hxor]; exact Nat.xor_lt_two_pow hat hbt
  have hbits : IScalarTy.I64.numBits = 64 := by rfl
  have hlt64 : (a ^^^ b).bv.toNat < 2 ^ 64 := by nlinarith [hlt]
  constructor
  · show (a ^^^ b).bv.toInt ≥ 0
    apply BitVec.toInt_pos_iff.mpr
    show 2 * (a ^^^ b).bv.toNat < 2 ^ 64
    nlinarith [hlt64]
  · show (a ^^^ b).bv.toInt < 2^30
    have h2 : 2 * (a ^^^ b).bv.toNat < 2 ^ IScalarTy.I64.numBits := by
      show 2 * (a ^^^ b).bv.toNat < 2 ^ 64; nlinarith [hlt64]
    rw [BitVec.toInt_eq_toNat_of_lt h2]
    exact_mod_cast hlt

/-- When the start index is already past the list length, the suffix XOR is just the accumulator. -/
theorem suffixXor_eob (l : List Std.I64) (i n : Nat) (acc : Std.I64) (h : l.length ≤ i) :
    suffixXor l i n acc = acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ m ihm =>
      conv_lhs => rw [suffixXor]
      rw [dif_neg (by omega)]

/-- The suffix XOR stays in `[0, 2^30)` when all elements do and the accumulator does. -/
theorem suffixXor_bound (l : List Std.I64) (i n : Nat) (acc : Std.I64)
    (hacc0 : 0 ≤ acc.val) (hacc : acc.val < 2^30)
    (helem : ∀ (k : Nat) (hk : k < l.length),
      0 ≤ l[k].val ∧ l[k].val < 2^30) :
    0 ≤ (suffixXor l i n acc).val ∧ (suffixXor l i n acc).val < 2^30 := by
  induction n generalizing i acc with
  | zero => exact ⟨hacc0, hacc⟩
  | succ n ih =>
      by_cases h : i < l.length
      · have hkk : i < l.length := h
        have he : 0 ≤ l[i].val ∧ l[i].val < 2^30 := helem i hkk
        have hacc'0 : 0 ≤ (acc ^^^ l[i]).val := (xor_bound acc l[i] hacc0 hacc he.1 he.2).1
        have hacc' : (acc ^^^ l[i]).val < 2^30 := (xor_bound acc l[i] hacc0 hacc he.1 he.2).2
        have := ih (i+1) (acc ^^^ l[i]) hacc'0 hacc'
        rw [suffixXor_succ l i n acc h]
        exact this
      · -- i ≥ length, suffix is empty, result is acc
        have hi : l.length ≤ i := Nat.le_of_not_lt h
        rw [suffixXor_eob l i (n+1) acc hi]; exact ⟨hacc0, hacc⟩

/-- The Result-mod by `2` reduces to `ok` of the `Usize` mod with value `n.val % 2`. -/
theorem mod_two_ok (n : Std.Usize) :
    (n % 2#usize : Aeneas.Std.Result Std.Usize) =
      Aeneas.Std.Result.ok (⟨n.val % 2, by
        have h2 : (2 : Nat) ≤ 2 ^ UScalarTy.numBits UScalarTy.Usize := by
          calc (2 : Nat) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ UScalarTy.numBits UScalarTy.Usize :=
              Nat.pow_le_pow_right (by norm_num)
                (by show (1:Nat) ≤ System.Platform.numBits;
                    exact Nat.one_le_iff_ne_zero.mpr (by
                      have : (32 : Nat) ≤ System.Platform.numBits := by
                        show (32 : Nat) ≤ System.Platform.numBits
                        exact System.Platform.le_numBits
                      omega))
        omega⟩ : Std.Usize) := rfl

/-- The Usize value `⟨v, hv⟩` equals `1#usize` iff `v = 1`. -/
theorem uscalar_mk_eq_one_iff (v : Nat) (hv : v < 2 ^ UScalarTy.numBits UScalarTy.Usize) :
    ((⟨v, hv⟩ : Std.Usize) = 1#usize) ↔ v = 1 := by
  constructor
  · intro h
    have hv1 := congrArg (fun x : Std.Usize => x.val) h
    have hv2 : ((⟨v, hv⟩ : Std.Usize)).val = v := rfl
    rw [hv2] at hv1
    exact hv1
  · intro h
    subst h
    rfl

end Dev

end -- Aegis.XorAllNums.Helpers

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
          intro r hr
          -- element bounds in [0, 2^30)
          have he1 : ∀ (k : Nat) (hk : k < nums1.val.length),
              0 ≤ (nums1.val[k]).val ∧ (nums1.val[k]).val < 2^30 := by
            intro k hk
            have := helem1 k hk
            refine ⟨this.1, ?_⟩
            have : (nums1.val[k]).val ≤ 1000000000 := this.2
            omega
          have he2 : ∀ (k : Nat) (hk : k < nums2.val.length),
              0 ≤ (nums2.val[k]).val ∧ (nums2.val[k]).val < 2^30 := by
            intro k hk
            have := helem2 k hk
            refine ⟨this.1, ?_⟩
            have : (nums2.val[k]).val ≤ 1000000000 := this.2
            omega
          -- characterize the two loops
          have hlen1 : (0#usize : Std.Usize).val + nums1.val.length = Slice.len nums1 := by
            show 0 + nums1.val.length = nums1.val.length
            omega
          have hlen2 : (0#usize : Std.Usize).val + nums2.val.length = Slice.len nums2 := by
            show 0 + nums2.val.length = nums2.val.length
            omega
          have hloop0 := Dev.loop0_eq nums1 0#i64 0#usize nums1.val.length hlen1_hi hlen1
          have hloop1 := Dev.loop1_eq nums2 0#i64 0#usize nums2.val.length hlen2_hi hlen2
          -- bounds on the two suffix XORs
          have hb1 : 0 ≤ (Dev.suffixXor nums1.val 0 nums1.val.length (0#i64)).val ∧
              (Dev.suffixXor nums1.val 0 nums1.val.length (0#i64)).val < 2^30 := by
            apply Dev.suffixXor_bound _ _ _ _ _ _ he1
            · show (0#i64 : Std.I64).val ≥ 0; rfl
            · show (0#i64 : Std.I64).val < 2^30; norm_num
          have hb2 : 0 ≤ (Dev.suffixXor nums2.val 0 nums2.val.length (0#i64)).val ∧
              (Dev.suffixXor nums2.val 0 nums2.val.length (0#i64)).val < 2^30 := by
            apply Dev.suffixXor_bound _ _ _ _ _ _ he2
            · show (0#i64 : Std.I64).val ≥ 0; rfl
            · show (0#i64 : Std.I64).val < 2^30; norm_num
          -- reduce the do-block in hr
          unfold Aegis.XorAllNums.xor_all_nums at hr
          rw [hloop0, hloop1] at hr
          simp only [Dev.mod_two_ok, Std.pure_bind] at hr
          -- now hr relates r to the if-then-else expression
          simp only [Dev.uscalar_mk_eq_one_iff] at hr
          split_ifs at hr with hP2 hP1 hP1 <;>
            simp only [Std.pure_bind] at hr
          · -- both parities odd: r = (0 ^^^ xor1) ^^^ xor2
            simp only [Result.ok.injEq] at hr
            rw [← hr]
            have hb01 : 0 ≤ ((0#i64 ^^^ Dev.suffixXor nums1.val (↑(0#usize)) nums1.val.length (0#i64))).val ∧
                ((0#i64 ^^^ Dev.suffixXor nums1.val (↑(0#usize)) nums1.val.length (0#i64))).val < 2^30 :=
              Dev.xor_bound (0#i64) (Dev.suffixXor nums1.val (↑(0#usize)) nums1.val.length (0#i64))
                (by rfl) (by norm_num) hb1.1 hb1.2
            have hb2' : 0 ≤ (Dev.suffixXor nums2.val (↑(0#usize)) nums2.val.length (0#i64)).val ∧
                (Dev.suffixXor nums2.val (↑(0#usize)) nums2.val.length (0#i64)).val < 2^30 := hb2
            have hbfin := Dev.xor_bound
              (0#i64 ^^^ Dev.suffixXor nums1.val (↑(0#usize)) nums1.val.length (0#i64))
              (Dev.suffixXor nums2.val (↑(0#usize)) nums2.val.length (0#i64))
              hb01.1 hb01.2 hb2'.1 hb2'.2
            refine ⟨hbfin.1, ?_⟩
            have h2 : (2:ℕ)^30 = 1073741824 := by norm_num
            omega
          · -- len2 odd, len1 even: r = (0 ^^^ xor1)
            simp only [Result.ok.injEq] at hr
            rw [← hr]
            exact Dev.xor_bound (0#i64) (Dev.suffixXor nums1.val (↑(0#usize)) nums1.val.length (0#i64))
              (by rfl) (by norm_num) hb1.1 hb1.2
          · -- len2 even, len1 odd: r = 0 ^^^ xor2
            simp only [Result.ok.injEq] at hr
            rw [← hr]
            exact Dev.xor_bound (0#i64) (Dev.suffixXor nums2.val (↑(0#usize)) nums2.val.length (0#i64))
              (by rfl) (by norm_num) hb2.1 hb2.2
          · -- both even: r = 0
            simp only [Result.ok.injEq] at hr
            rw [← hr]
            refine ⟨?_, ?_⟩
            · show (0:ℕ) ≤ (0#i64 : Std.I64).val; rfl
            · show (0#i64 : Std.I64).val < 1073741824; norm_num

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

  theorem probe_idx (s : Slice Std.I64) (i : Std.Usize)
      (h : (i : Nat) < s.val.length) : Slice.index_usize s i = ok (s.val[(i : Nat)]) := by
    by_cases hlt : (i : Nat) < s.val.length
    · have h2 : (i : Nat) < (↑s : List Std.I64).length := by exact_mod_cast hlt
      simp only [Slice.index_usize]
      rw [show s[i]? = (↑s : List Std.I64)[(i:Nat)]? from rfl,
          List.getElem?_eq_getElem h2]
    · exact absurd h (by exact_mod_cast hlt)

  end AegisSpec.XorAllNums
