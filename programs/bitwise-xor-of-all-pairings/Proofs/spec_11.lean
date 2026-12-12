import Aegis.XorAllNums.Code.Funs
import Aeneas

/-
Proof of `spec_11` (bitwise-xor-of-all-pairings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Specs.XorAllNumsCorrectness

/-!
Correctness lemmas for the loops of `Aegis.XorAllNums.xor_all_nums`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.XorAllNums

/-- The remainder of a `Usize` modulo 2 is `ok` of `i.val % 2`. -/
theorem umod_two_val (i : Std.Usize) : (i % 2#usize : Result Std.Usize)
    = ok ⟨i.val % 2, by
        have h1 : i.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have h2 : (2:ℕ) ≤ 2 ^ UScalarTy.Usize.numBits := by
          have hpos : 0 < UScalarTy.Usize.numBits := System.Platform.numBits_pos
          calc (2:ℕ) = 2^1 := by norm_num
            _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hpos
        omega⟩ := by
  show i.rem 2#usize = _
  unfold UScalar.rem
  rw [if_pos (by decide)]
  congr 1

/-- The parity condition `i % 2 = 1` as a `Result` equality holds iff `i.val % 2 = 1`. -/
theorem umod_two_eq_one (i : Std.Usize) :
    ((i % 2#usize : Result Std.Usize) = ok (1#usize)) ↔ i.val % 2 = 1 := by
  rw [umod_two_val, Result.ok.injEq, UScalar.val_eq_imp_iff]
  show i.val % 2 = (1#usize).val ↔ i.val % 2 = 1
  have hv1 : (1#usize : Std.Usize).val = 1 := rfl
  rw [hv1]

/-- A `Usize` built from `n` equals `1` iff `n = 1`. -/
theorem uscalar_mk_eq_one {n : Nat} (h : n < 2 ^ UScalarTy.Usize.numBits) :
    ((⟨n, h⟩ : Std.Usize) = 1#usize) ↔ n = 1 := by
  rw [UScalar.val_eq_imp_iff]
  show n = (1#usize).val ↔ n = 1
  have hv1 : (1#usize : Std.Usize).val = 1 := rfl
  rw [hv1]

/-- One unfolding step of `loop`. -/
theorem loop_step {α β : Type} (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a = (do
        let r ← f a
        match r with
          | ControlFlow.cont x => loop f x
          | ControlFlow.done x => ok x) := by
  conv_lhs => rw [loop]
  rfl

/-- `Slice.index_usize` at a valid index returns the element. -/
theorem index_usize_eq {α : Type} (s : Slice α) (i : Std.Usize)
    (h : (i : Nat) < s.val.length) :
    Slice.index_usize s i = ok s.val[i] := by
  unfold Slice.index_usize
  norm_num [List.getElem?_eq_getElem h]
  rfl

/-- Bitwise xor on `Std.I64` is associative. -/
theorem IS64_xor_assoc (a b c : Std.I64) :
    (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  rw [I64.bv_eq_imp_eq_iff]
  show (((a ^^^ b) ^^^ c).bv) = ((a ^^^ (b ^^^ c)).bv)
  have h1 : ((a ^^^ b) ^^^ c).bv = (a.bv ^^^ b.bv) ^^^ c.bv := rfl
  have h2 : (a ^^^ (b ^^^ c)).bv = a.bv ^^^ (b.bv ^^^ c.bv) := rfl
  rw [h1, h2]
  exact BitVec.xor_assoc _ _ _

/-- The successor index computed by the loop body binds to the USize whose value
is `i.val + 1`, provided that stays below the modulus. -/
theorem succ_val_bind {β : Type} (i : Std.Usize)
    (h : (i.val + 1) < 2 ^ (UScalarTy.numBits UScalarTy.Usize))
    (f : Std.Usize → Result β) :
    ((i + 1#usize : Result Std.Usize) >>= f)
      = f ((UScalar.ofNatCore (↑i + ↑(1#usize : Std.Usize))
            (by show i.val + 1 < 2 ^ (UScalarTy.numBits UScalarTy.Usize); exact h)) : Std.Usize) := by
  have key : (i + 1#usize : Result Std.Usize)
      = UScalar.tryMk UScalarTy.Usize (↑i + ↑(1#usize : Std.Usize)) := rfl
  rw [key]
  unfold UScalar.tryMk Result.ofOption
  have hb : UScalar.check_bounds UScalarTy.Usize (↑i + ↑(1#usize : Std.Usize)) = true := by
    rw [UScalar.check_bounds_eq_inBounds]; exact h
  rw [UScalar.tryMkOpt, dif_pos hb, bind_tc_ok]

/-- Bitwise xor on `Std.I64` with zero is the identity. -/
theorem IS64_xor_zero (a : Std.I64) :
    (a ^^^ (0#i64 : Std.I64)) = a := by
  rw [I64.bv_eq_imp_eq_iff]
  show (a ^^^ (0#i64 : Std.I64)).bv = a.bv
  have h1 : (a ^^^ (0#i64 : Std.I64)).bv = a.bv ^^^ (0 : BitVec 64) := rfl
  rw [h1]
  exact BitVec.xor_zero

/-- Bitwise xor on `Std.I64` with zero on the left is the identity. -/
theorem IS64_zero_xor (a : Std.I64) :
    ((0#i64 : Std.I64) ^^^ a) = a := by
  rw [I64.bv_eq_imp_eq_iff]
  show ((0#i64 : Std.I64) ^^^ a).bv = a.bv
  have h1 : ((0#i64 : Std.I64) ^^^ a).bv = (0 : BitVec 64) ^^^ a.bv := rfl
  rw [h1]
  exact BitVec.zero_xor

/-- The successor USize has value `i.val + 1`. -/
theorem succ_val_val (i : Std.Usize)
    (h : (i.val + 1) < 2 ^ (UScalarTy.numBits UScalarTy.Usize)) :
    ((UScalar.ofNatCore (↑i + ↑(1#usize : Std.Usize))
            (by show i.val + 1 < 2 ^ (UScalarTy.numBits UScalarTy.Usize); exact h)) : Std.Usize).val
      = i.val + 1 := by
  rw [UScalar.ofNatCore_val_eq]
  congr 1

/-- Correctness of `loop0`: starting from accumulator `a` at index `i`, the loop
returns `a` XOR'd with all elements from index `i` to the end. -/
theorem loop0_correct (nums1 : Slice Std.I64) (a : Std.I64) (i : Std.Usize)
    (hi : (i : Nat) ≤ nums1.val.length)
    (hbig : nums1.val.length < 2 ^ (UScalarTy.numBits UScalarTy.Usize)) :
    xor_all_nums_loop0 nums1 a i =
      ok (a ^^^ (nums1.val.drop (i : Nat)).foldr (fun x acc => x ^^^ acc) 0#i64) := by
  -- strong induction on the remaining length
  have key : ∀ n : Nat, ∀ (a : Std.I64) (i : Std.Usize),
      nums1.val.length - (i : Nat) = n → n ≤ nums1.val.length →
      xor_all_nums_loop0 nums1 a i =
        ok (a ^^^ (nums1.val.drop (i : Nat)).foldr (fun x acc => x ^^^ acc) 0#i64) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a i hin hle
      -- unfold one step of the loop
      show loop (fun (xor11, i1) => xor_all_nums_loop0.body nums1 xor11 i1) (a, i) = _
      rw [loop_step]
      simp only [bind_tc_ok]
      have hiv : (i : Nat) = i.val := rfl
      by_cases hlt : (i : Nat) < nums1.val.length
      · -- in bounds: read element and recurse
        set s : Std.Usize := UScalar.ofNatCore (↑i + ↑(1#usize : Std.Usize))
          (by show i.val + 1 < 2 ^ (UScalarTy.numBits UScalarTy.Usize); have := hlt; have := hbig; omega)
          with hsdef
        have hbound : i.val + 1 < 2 ^ (UScalarTy.numBits UScalarTy.Usize) := by
          have := hlt; have := hbig; omega
        have hbody : xor_all_nums_loop0.body nums1 a i =
            ok (ControlFlow.cont (a ^^^ nums1.val[i], s)) := by
          unfold xor_all_nums_loop0.body
          rw [if_pos (by exact_mod_cast hlt)]
          rw [index_usize_eq nums1 i hlt]
          show ((ok nums1.val[i] : Result Std.I64) >>= (fun i2 =>
              (lift (a ^^^ i2) : Result Std.I64) >>= (fun xor11 =>
                (i + 1#usize : Result Std.Usize) >>= (fun i3 =>
                  ok (ControlFlow.cont (xor11, i3)))))) = _
          rw [bind_tc_ok]
          rw [show (lift (a ^^^ nums1.val[i]) : Result (Std.I64)) = ok (a ^^^ nums1.val[i]) from rfl]
          rw [bind_tc_ok]
          exact succ_val_bind i hbound _
        rw [hbody]
        -- apply IH at successor index
        have hsval : (s : Nat) = (i : Nat) + 1 := by
          rw [hsdef]; exact succ_val_val i hbound
        have hlt' : (i : Nat) + 1 ≤ nums1.val.length := hlt
        have hih := ih (n - 1) (by omega) (a ^^^ nums1.val[i]) s (by omega) (by omega)
        -- foldr associativity: drop i = elem :: drop (i+1)
        have hdrop : nums1.val.drop (i : Nat) =
            nums1.val[(i : Nat)] :: nums1.val.drop ((i : Nat) + 1) := by
          rw [List.drop_eq_getElem_cons (l := nums1.val) (i := (i : Nat)) hlt]
        -- assemble
        have hcalc : xor_all_nums_loop0 nums1 (a ^^^ nums1.val[i]) s =
            ok (a ^^^ (nums1.val.drop (i : Nat)).foldr (fun x acc => x ^^^ acc) 0#i64) := by
          calc xor_all_nums_loop0 nums1 (a ^^^ nums1.val[i]) s
              = ok ((a ^^^ nums1.val[i]) ^^^
                  (nums1.val.drop (s : Nat)).foldr (fun x acc => x ^^^ acc) 0#i64) := hih
            _ = ok ((a ^^^ nums1.val[i]) ^^^
                  (nums1.val.drop ((i : Nat) + 1)).foldr (fun x acc => x ^^^ acc) 0#i64) := by
                  rw [hsval]
            _ = ok (a ^^^ ((nums1.val[i]) ^^^
                  (nums1.val.drop ((i : Nat) + 1)).foldr (fun x acc => x ^^^ acc) 0#i64)) := by
                  rw [← IS64_xor_assoc]
            _ = ok (a ^^^ (nums1.val.drop (i : Nat)).foldr (fun x acc => x ^^^ acc) 0#i64) := by
                  rw [hdrop]; simp only [List.foldr_cons]; congr
        -- the goal LHS reduces via bind_ok, then apply hcalc
        rw [bind_ok]
        exact hcalc
      · -- out of bounds: terminate
        have hbody : xor_all_nums_loop0.body nums1 a i = ok (done a) := by
          unfold xor_all_nums_loop0.body
          rw [if_neg (by exact_mod_cast hlt)]
        have hdrop : nums1.val.drop (i : Nat) = [] := by
          rw [List.drop_eq_nil_of_le]
          omega
        rw [hbody, hdrop]
        simp only [List.foldr_nil]
        rw [bind_ok]
        -- goal: (match done a with ...) = ok (a ^^^ 0#i64), defeq ok a = ok (a ^^^ 0#i64)
        exact congrArg ok (IS64_xor_zero a).symm
  exact key (nums1.val.length - (i : Nat)) a i rfl (by omega)

/-- Correctness of `loop1`: copy of `loop0_correct` for the second list. -/
theorem loop1_correct (nums2 : Slice Std.I64) (a : Std.I64) (j : Std.Usize)
    (hj : (j : Nat) ≤ nums2.val.length)
    (hbig : nums2.val.length < 2 ^ (UScalarTy.numBits UScalarTy.Usize)) :
    xor_all_nums_loop1 nums2 a j =
      ok (a ^^^ (nums2.val.drop (j : Nat)).foldr (fun x acc => x ^^^ acc) 0#i64) := by
  have key : ∀ n : Nat, ∀ (a : Std.I64) (j : Std.Usize),
      nums2.val.length - (j : Nat) = n → n ≤ nums2.val.length →
      xor_all_nums_loop1 nums2 a j =
        ok (a ^^^ (nums2.val.drop (j : Nat)).foldr (fun x acc => x ^^^ acc) 0#i64) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a j hin hle
      show loop (fun (xor21, j1) => xor_all_nums_loop1.body nums2 xor21 j1) (a, j) = _
      rw [loop_step]
      simp only [bind_tc_ok]
      have hvj : (j : Nat) = j.val := rfl
      by_cases hlt : (j : Nat) < nums2.val.length
      · set s : Std.Usize := UScalar.ofNatCore (↑j + ↑(1#usize : Std.Usize))
          (by show j.val + 1 < 2 ^ (UScalarTy.numBits UScalarTy.Usize); have := hlt; have := hbig; omega)
          with hsdef
        have hbound : j.val + 1 < 2 ^ (UScalarTy.numBits UScalarTy.Usize) := by
          have := hlt; have := hbig; omega
        have hbody : xor_all_nums_loop1.body nums2 a j =
            ok (ControlFlow.cont (a ^^^ nums2.val[j], s)) := by
          unfold xor_all_nums_loop1.body
          rw [if_pos (by exact_mod_cast hlt)]
          rw [index_usize_eq nums2 j hlt]
          show ((ok nums2.val[j] : Result Std.I64) >>= (fun j1 =>
              (lift (a ^^^ j1) : Result Std.I64) >>= (fun xor21 =>
                (j + 1#usize : Result Std.Usize) >>= (fun j3 =>
                  ok (ControlFlow.cont (xor21, j3)))))) = _
          rw [bind_tc_ok]
          rw [show (lift (a ^^^ nums2.val[j]) : Result (Std.I64)) = ok (a ^^^ nums2.val[j]) from rfl]
          rw [bind_tc_ok]
          exact succ_val_bind j hbound _
        rw [hbody]
        have hsval : (s : Nat) = (j : Nat) + 1 := by
          rw [hsdef]; exact succ_val_val j hbound
        have hlt' : (j : Nat) + 1 ≤ nums2.val.length := hlt
        have hih := ih (n - 1) (by omega) (a ^^^ nums2.val[j]) s (by omega) (by omega)
        have hdrop : nums2.val.drop (j : Nat) =
            nums2.val[(j : Nat)] :: nums2.val.drop ((j : Nat) + 1) := by
          rw [List.drop_eq_getElem_cons (l := nums2.val) (i := (j : Nat)) hlt]
        have hcalc : xor_all_nums_loop1 nums2 (a ^^^ nums2.val[j]) s =
            ok (a ^^^ (nums2.val.drop (j : Nat)).foldr (fun x acc => x ^^^ acc) 0#i64) := by
          calc xor_all_nums_loop1 nums2 (a ^^^ nums2.val[j]) s
              = ok ((a ^^^ nums2.val[j]) ^^^
                  (nums2.val.drop (s : Nat)).foldr (fun x acc => x ^^^ acc) 0#i64) := hih
            _ = ok ((a ^^^ nums2.val[j]) ^^^
                  (nums2.val.drop ((j : Nat) + 1)).foldr (fun x acc => x ^^^ acc) 0#i64) := by
                  rw [hsval]
            _ = ok (a ^^^ ((nums2.val[j]) ^^^
                  (nums2.val.drop ((j : Nat) + 1)).foldr (fun x acc => x ^^^ acc) 0#i64)) := by
                  rw [← IS64_xor_assoc]
            _ = ok (a ^^^ (nums2.val.drop (j : Nat)).foldr (fun x acc => x ^^^ acc) 0#i64) := by
                  rw [hdrop]; simp only [List.foldr_cons]; congr
        rw [bind_ok]
        exact hcalc
      · have hbody : xor_all_nums_loop1.body nums2 a j = ok (done a) := by
          unfold xor_all_nums_loop1.body
          rw [if_neg (by exact_mod_cast hlt)]
        have hdrop : nums2.val.drop (j : Nat) = [] := by
          rw [List.drop_eq_nil_of_le]
          omega
        rw [hbody, hdrop]
        simp only [List.foldr_nil]
        rw [bind_ok]
        exact congrArg ok (IS64_xor_zero a).symm
  exact key (nums2.val.length - (j : Nat)) a j rfl (by omega)

/-- The value produced by `xor_all_nums` as an explicit `I64` expression. -/
theorem xor_all_nums_value (nums1 nums2 : Slice Std.I64)
    (hbig1 : nums1.val.length < 2 ^ (UScalarTy.numBits UScalarTy.Usize))
    (hbig2 : nums2.val.length < 2 ^ (UScalarTy.numBits UScalarTy.Usize)) :
    xor_all_nums nums1 nums2 = ok
      (if ((nums1.val.length : Nat) % 2 = 1) then
          ((if ((nums2.val.length : Nat) % 2 = 1) then
              ((0#i64 : Std.I64) ^^^
                (nums1.val.foldr (fun x acc => x ^^^ acc) 0#i64))
            else 0#i64) ^^^
            (nums2.val.foldr (fun x acc => x ^^^ acc) 0#i64))
        else
          (if ((nums2.val.length : Nat) % 2 = 1) then
              ((0#i64 : Std.I64) ^^^
                (nums1.val.foldr (fun x acc => x ^^^ acc) 0#i64))
            else 0#i64)) := by
  -- loop0 / loop1 at index 0
  have h0 := loop0_correct nums1 0#i64 0#usize (by simp) hbig1
  have h1 := loop1_correct nums2 0#i64 0#usize (by simp) hbig2
  have hz0 : ((0#usize : Std.Usize) : Nat) = 0 := rfl
  rw [hz0, List.drop_zero] at h0 h1
  -- simplify 0 ^^^ x = x
  have h0' : xor_all_nums_loop0 nums1 0#i64 0#usize =
      ok (nums1.val.foldr (fun x acc => x ^^^ acc) 0#i64) := by
    rw [h0, IS64_zero_xor]
  have h1' : xor_all_nums_loop1 nums2 0#i64 0#usize =
      ok (nums2.val.foldr (fun x acc => x ^^^ acc) 0#i64) := by
    rw [h1, IS64_zero_xor]
  -- unfold the assembly
  unfold xor_all_nums
  rw [h0', h1']
  -- reduce the do-block binds
  simp only [bind_ok]
  -- length as Usize value
  have hl1 : (nums1.len : Std.Usize).val = nums1.val.length := rfl
  have hl2 : (nums2.len : Std.Usize).val = nums2.val.length := rfl
  -- reduce the two mod binds
  rw [umod_two_val, umod_two_val]
  simp only [bind_ok]
  -- the Usize equality conditions are decided by the parities
  have hc2 : ((⟨nums2.len.val % 2, by
        have h1 : nums2.len.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have h2 : (2:ℕ) ≤ 2 ^ UScalarTy.Usize.numBits := by
          have hpos : 0 < UScalarTy.Usize.numBits := System.Platform.numBits_pos
          calc (2:ℕ) = 2^1 := by norm_num
            _ ≤ 2 ^ UScalarTy.Usize.numBits :=
                Nat.pow_le_pow_right (by norm_num) hpos
        omega⟩ : Std.Usize) = 1#usize) = decide (nums2.val.length % 2 = 1) := by
    rw [eq_comm, decide_eq_true_eq, uscalar_mk_eq_one, hl2]
  have hc1 : ((⟨nums1.len.val % 2, by
        have h1 : nums1.len.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have h2 : (2:ℕ) ≤ 2 ^ UScalarTy.Usize.numBits := by
          have hpos : 0 < UScalarTy.Usize.numBits := System.Platform.numBits_pos
          calc (2:ℕ) = 2^1 := by norm_num
            _ ≤ 2 ^ UScalarTy.Usize.numBits :=
                Nat.pow_le_pow_right (by norm_num) hpos
        omega⟩ : Std.Usize) = 1#usize) = decide (nums1.val.length % 2 = 1) := by
    rw [eq_comm, decide_eq_true_eq, uscalar_mk_eq_one, hl1]
  simp only [hc1, hc2]
  -- now split on the two parities
  by_cases hp2 : nums2.val.length % 2 = 1 <;> by_cases hp1 : nums1.val.length % 2 = 1 <;>
    simp only [hp1, hp2, decide_true, decide_false, Bool.false_eq_true, if_true, if_false,
      bind_ok] <;> rfl

end Aegis.XorAllNums

end -- Specs.XorAllNumsCorrectness

section -- inlined from Specs.XorAllNumsBridge

/-!
Bridge lemmas connecting the `Std.I64`-valued computation of `xor_all_nums` to
the `Nat`-valued combinatorial expression `pairXor`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
namespace Aegis.XorAllNums

/-- For a nonnegative `Std.I64`, `val.toNat` equals the `BitVec.toNat` of its
bit vector. -/
theorem I64_toNat_eq (a : Std.I64) (ha : 0 ≤ a.val) :
    a.val.toNat = a.bv.toNat := by
  show a.bv.toInt.toNat = a.bv.toNat
  apply BitVec.toNat_toInt_of_sle
  exact BitVec.sle_iff_toInt_le.mpr ha

/-- A nonnegative `Std.I64` has `BitVec.toNat < 2 ^ 63`. -/
theorem I64_toNat_lt (a : Std.I64) (ha : 0 ≤ a.val) :
    a.bv.toNat < 2 ^ 63 := by
  have h := BitVec.toInt_pos_iff (w := 64) (x := a.bv)
  have : (0:ℤ) ≤ a.bv.toInt := ha
  have hlt : 2 * a.bv.toNat < 2 ^ 64 := h.mp this
  omega

/-- Bitwise xor on `Std.I64` respects `val.toNat` for nonnegative operands. -/
theorem I64_xor_toNat (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) :
    (a ^^^ b).val.toNat = a.val.toNat ^^^ b.val.toNat := by
  have haB : a.bv.toNat < 2 ^ 63 := I64_toNat_lt a ha
  have hbB : b.bv.toNat < 2 ^ 63 := I64_toNat_lt b hb
  -- result's toNat
  have hresB : (a ^^^ b).bv.toNat = a.bv.toNat ^^^ b.bv.toNat := by
    show ((a ^^^ b).bv).toNat = _
    exact BitVec.toNat_xor _ _
  have hreslt : (a ^^^ b).bv.toNat < 2 ^ 63 := by
    rw [hresB]; exact Nat.xor_lt_two_pow haB hbB
  -- result is nonnegative
  have hres : 0 ≤ (a ^^^ b).val := by
    show (0:ℤ) ≤ (a ^^^ b).bv.toInt
    apply BitVec.toInt_pos_iff.mpr
    have : (a ^^^ b).bv.toNat < 2 ^ 63 := hreslt
    calc 2 * (a ^^^ b).bv.toNat < 2 * 2 ^ 63 := by omega
      _ = 2 ^ 64 := by ring
  -- assemble
  rw [I64_toNat_eq a ha, I64_toNat_eq b hb, I64_toNat_eq (a ^^^ b) hres]
  exact hresB

/-- Bitwise xor on `Std.I64` preserves nonnegativity. -/
theorem I64_xor_nonneg (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) :
    0 ≤ (a ^^^ b).val := by
  have haB : a.bv.toNat < 2 ^ 63 := I64_toNat_lt a ha
  have hbB : b.bv.toNat < 2 ^ 63 := I64_toNat_lt b hb
  have hresB : (a ^^^ b).bv.toNat = a.bv.toNat ^^^ b.bv.toNat := by
    show ((a ^^^ b).bv).toNat = _
    exact BitVec.toNat_xor _ _
  show (0:ℤ) ≤ (a ^^^ b).bv.toInt
  apply BitVec.toInt_pos_iff.mpr
  rw [hresB]
  have : a.bv.toNat ^^^ b.bv.toNat < 2 ^ 63 := Nat.xor_lt_two_pow haB hbB
  calc 2 * (a.bv.toNat ^^^ b.bv.toNat) < 2 * 2 ^ 63 := by omega
    _ = 2 ^ 64 := by ring

/-- The XOR of a list of nonnegative `Std.I64` values is nonnegative, and its
`val.toNat` equals the natural-number XOR of their `toNat` values. -/
theorem foldr_xor_bridge (L : List Std.I64)
    (hmem : ∀ x ∈ L, 0 ≤ x.val) :
    0 ≤ (L.foldr (fun x acc => x ^^^ acc) 0#i64).val ∧
      (L.foldr (fun x acc => x ^^^ acc) 0#i64).val.toNat
        = (L.map (fun x => x.val.toNat)).foldr (fun x acc => x ^^^ acc) 0 := by
  induction L with
  | nil => constructor <;> simp
  | cons x xs ih =>
    have hx : 0 ≤ x.val := hmem x (List.mem_cons_self)
    have hxs : ∀ y ∈ xs, 0 ≤ y.val := fun y hy => hmem y (List.mem_cons_of_mem x hy)
    obtain ⟨hacc_neg, hacc_eq⟩ := ih hxs
    -- the accumulator is the foldr of the tail
    have hcons : (x :: xs).foldr (fun x acc => x ^^^ acc) 0#i64
        = x ^^^ xs.foldr (fun x acc => x ^^^ acc) 0#i64 := by
      simp only [List.foldr_cons]
    constructor
    · rw [hcons]
      exact I64_xor_nonneg x _ hx hacc_neg
    · rw [hcons]
      show (x ^^^ xs.foldr (fun x acc => x ^^^ acc) 0#i64).val.toNat = _
      rw [I64_xor_toNat x _ hx hacc_neg, hacc_eq]
      simp only [List.foldr_cons, List.map_cons]

/-- XOR of a list of natural numbers, abbreviating `foldr (·^^^·) 0`. -/
def natXor (l : List Nat) : Nat := l.foldr (fun x acc => x ^^^ acc) 0

theorem natXor_nil : natXor [] = 0 := rfl

theorem natXor_cons (x : Nat) (l : List Nat) :
    natXor (x :: l) = x ^^^ natXor l := by
  simp only [natXor, List.foldr_cons]

/-- XOR-ing `a ^^^ b` over all `b` in `L`: the result is `a ^^^ xorAll L` when
`L` has odd length, and `xorAll L` when `L` has even length. -/
theorem inner_xor_map (L : List Nat) (a : Nat) :
    (L.map (fun b => a ^^^ b)).foldr (fun x acc => x ^^^ acc) 0
      = if L.length % 2 = 1 then a ^^^ natXor L else natXor L := by
  induction L with
  | nil => simp [natXor]
  | cons b L ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    rw [ih]
    rcases Nat.even_or_odd L.length with he | ho
    · -- L even, so L.length % 2 = 0, (b::L).length % 2 = 1
      have hL0 : L.length % 2 = 0 := Nat.even_iff.mp he
      have hBL : (b :: L).length % 2 = 1 := by rw [List.length_cons]; omega
      rw [if_neg (by omega), if_pos (by omega)]
      -- goal: (a ^^^ b) ^^^ natXor L = a ^^^ natXor (b :: L)
      rw [natXor_cons, Nat.xor_assoc]
    · -- L odd, so L.length % 2 = 1, (b::L).length % 2 = 0
      have hL1 : L.length % 2 = 1 := Nat.odd_iff.mp ho
      have hBL : (b :: L).length % 2 = 0 := by rw [List.length_cons]; omega
      rw [if_pos (by omega), if_neg (by omega)]
      -- goal: (a ^^^ b) ^^^ (a ^^^ natXor L) = natXor (b :: L)
      rw [natXor_cons]
      have hrw : (a ^^^ b) ^^^ (a ^^^ natXor L)
          = (a ^^^ a) ^^^ (b ^^^ natXor L) := by
        rw [Nat.xor_assoc a b (a ^^^ natXor L), ← Nat.xor_assoc b a (natXor L),
          Nat.xor_comm b a]
        simp only [Nat.xor_assoc]
      rw [hrw, Nat.xor_self, Nat.zero_xor]

/-- Cancellation: `(a ^^^ C) ^^^ (b ^^^ C) = a ^^^ b`. -/
theorem xor_cancel (a b C : Nat) :
    (a ^^^ C) ^^^ (b ^^^ C) = a ^^^ b := by
  have hrw : (a ^^^ C) ^^^ (b ^^^ C)
      = (a ^^^ b) ^^^ (C ^^^ C) := by
    rw [Nat.xor_assoc a C (b ^^^ C), ← Nat.xor_assoc C b C,
      Nat.xor_comm C b]
    simp only [Nat.xor_assoc]
  rw [hrw, Nat.xor_self, Nat.xor_zero]

/-- Folding `C ^^^ ·` over a list: result is `C` if odd length, else `0`. -/
theorem const_fold (l : List Nat) (C : Nat) :
    l.foldr (fun a acc => C ^^^ acc) 0 = if l.length % 2 = 1 then C else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.length_cons]
    rw [ih]
    rcases Nat.even_or_odd l.length with he | ho
    · have hL0 : l.length % 2 = 0 := Nat.even_iff.mp he
      have hodd : (l.length + 1) % 2 = 1 := by omega
      rw [if_neg (by omega), if_pos hodd, Nat.xor_zero]
    · have hL1 : l.length % 2 = 1 := Nat.odd_iff.mp ho
      have heven : (l.length + 1) % 2 = 0 := by omega
      rw [if_pos (by omega), if_neg (by omega), Nat.xor_self]

/-- Folding `(a ^^^ C) ^^^ ·` over a list: result is `natXor l ^^^ C` if odd
length, else `natXor l`. -/
theorem const_xor_fold (l : List Nat) (C : Nat) :
    l.foldr (fun a acc => (a ^^^ C) ^^^ acc) 0
      = natXor l ^^^ (if l.length % 2 = 1 then C else 0) := by
  induction l with
  | nil => simp [natXor]
  | cons a l ih =>
    simp only [List.foldr_cons, List.length_cons]
    rw [ih]
    rcases Nat.even_or_odd l.length with he | ho
    · have hL0 : l.length % 2 = 0 := Nat.even_iff.mp he
      have hodd : (l.length + 1) % 2 = 1 := by omega
      -- inner if false, outer if true
      rw [if_neg (by omega), if_pos hodd, natXor_cons, Nat.xor_zero]
      -- goal: (a ^^^ C) ^^^ natXor l = (a ^^^ natXor l) ^^^ C
      rw [Nat.xor_assoc a C (natXor l), Nat.xor_comm C (natXor l),
        ← Nat.xor_assoc]
    · have hL1 : l.length % 2 = 1 := Nat.odd_iff.mp ho
      have heven : (l.length + 1) % 2 = 0 := by omega
      -- inner if true, outer if false
      rw [if_pos (by omega), if_neg (by omega), natXor_cons, Nat.xor_zero]
      -- goal: (a ^^^ C) ^^^ (natXor l ^^^ C) = a ^^^ natXor l
      exact xor_cancel a (natXor l) C

/-- A xor-foldr starting from a non-zero accumulator is the accumulator XOR'd
with the foldr starting from zero. -/
theorem foldr_xor_acc (l : List Nat) (acc : Nat) :
    l.foldr (fun x c => x ^^^ c) acc = acc ^^^ l.foldr (fun x c => x ^^^ c) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [ih]
    -- goal: a ^^^ (acc ^^^ X) = acc ^^^ (a ^^^ X)
    grind

/-- A constant xor-fold over a list, accumulator on the left. -/
theorem foldr_const_left (l : List Nat) (c : Nat) :
    l.foldr (fun a acc => acc ^^^ c) 0 = if l.length % 2 = 1 then c else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.length_cons]
    rw [ih]
    rcases Nat.even_or_odd l.length with he | ho
    · have hL0 : l.length % 2 = 0 := Nat.even_iff.mp he
      have hodd : (l.length + 1) % 2 = 1 := by omega
      rw [if_neg (by omega), if_pos hodd, Nat.zero_xor]
    · have hL1 : l.length % 2 = 1 := Nat.odd_iff.mp ho
      have heven : (l.length + 1) % 2 = 0 := by omega
      rw [if_pos (by omega), if_neg (by omega), Nat.xor_self]

/-- The inner foldr over `L2.map (a ^^^ ·)` starting from an arbitrary
accumulator. -/
theorem inner_from_acc (L2 : List Nat) (a : Nat) (acc : Nat) :
    (L2.map fun b => a ^^^ b).foldr (fun x c => x ^^^ c) acc
      = acc ^^^ (if L2.length % 2 = 1 then a ^^^ natXor L2 else natXor L2) := by
  rw [foldr_xor_acc, inner_xor_map]

/-- A xor-fold over a list where each element is XOR'd with a constant `c`,
accumulator on the left. -/
theorem foldr_xor_const_left (l : List Nat) (c : Nat) :
    l.foldr (fun a acc => acc ^^^ (a ^^^ c)) 0
      = natXor l ^^^ (if l.length % 2 = 1 then c else 0) := by
  induction l with
  | nil => simp [natXor]
  | cons a l ih =>
    simp only [List.foldr_cons, List.length_cons]
    rw [ih]
    rcases Nat.even_or_odd l.length with he | ho
    · have hL0 : l.length % 2 = 0 := Nat.even_iff.mp he
      have hodd : (l.length + 1) % 2 = 1 := by omega
      -- inner if false, outer if true
      rw [if_neg (by omega), if_pos hodd, natXor_cons, Nat.xor_zero]
      -- goal: natXor l ^^^ a ^^^ c = c ^^^ (a ^^^ natXor l)
      generalize natXor l = N
      -- (N ^^^ a) ^^^ c = c ^^^ (a ^^^ N)
      grind
    · have hL1 : l.length % 2 = 1 := Nat.odd_iff.mp ho
      have heven : (l.length + 1) % 2 = 0 := by omega
      -- inner if true, outer if false
      rw [if_pos (by omega), if_neg (by omega), natXor_cons, Nat.xor_zero]
      -- goal: natXor l ^^^ c ^^^ (a ^^^ c) = a ^^^ natXor l
      generalize natXor l = N
      -- ((N ^^^ c) ^^^ a) ^^^ c = a ^^^ N
      rw [Nat.xor_assoc, show c ^^^ (a ^^^ c) = a from by
            simp [Nat.xor_comm c (a ^^^ c), Nat.xor_assoc, Nat.xor_self]]
      rw [Nat.xor_comm]

/-- The combinatorial value of pairing every `a` in `L1` with every `b` in
`L2` and XOR-ing, in terms of the parities of the two list lengths. -/
theorem pairXor_eq (L1 L2 : List Nat) :
    ((L1.flatMap fun a => L2.map fun b => a ^^^ b)).foldr (fun x acc => x ^^^ acc) 0
      = if L2.length % 2 = 1 then
            natXor L1 ^^^ (if L1.length % 2 = 1 then natXor L2 else 0)
        else (if L1.length % 2 = 1 then natXor L2 else 0) := by
  rw [List.foldr_flatMap]
  -- the inner foldr over each mapped list, starting from the outer accumulator
  simp only [inner_from_acc]
  rcases Nat.even_or_odd L2.length with he | ho
  · -- L2 even: inner_a = B, step = acc ^^^ B
    have hp2 : ¬ L2.length % 2 = 1 := by
      have := Nat.even_iff.mp he; omega
    simp only [if_neg hp2]
    -- goal: L1.foldr (fun a acc => acc ^^^ B) 0 = if L1.length%2=1 then B else 0
    exact foldr_const_left L1 (natXor L2)
  · -- L2 odd: inner_a = a ^^^ B, step = acc ^^^ (a ^^^ B)
    have hp2 : L2.length % 2 = 1 := Nat.odd_iff.mp ho
    simp only [if_pos hp2]
    -- goal: L1.foldr (fun a acc => acc ^^^ (a ^^^ B)) 0 = natXor L1 ^^^ (if ...)
    exact foldr_xor_const_left L1 (natXor L2)

end Aegis.XorAllNums

end -- Specs.XorAllNumsBridge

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
    -- bounds
    have hle : 32 ≤ UScalarTy.Usize.numBits := System.Platform.le_numBits
    have hbig1 : nums1.val.length < 2 ^ (UScalarTy.numBits UScalarTy.Usize) := by
      have h100000 : (100000 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
        calc (100000 : ℕ) < 2 ^ 17 := by norm_num
          _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
          _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hle
      omega
    have hbig2 : nums2.val.length < 2 ^ (UScalarTy.numBits UScalarTy.Usize) := by
      have h100000 : (100000 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
        calc (100000 : ℕ) < 2 ^ 17 := by norm_num
          _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
          _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hle
      omega
    -- element nonnegativity
    have hmem1 : ∀ x ∈ nums1.val, 0 ≤ x.val := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact (helem1 i hi).1
    have hmem2 : ∀ x ∈ nums2.val, 0 ≤ x.val := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      exact (helem2 j hj).1
    -- bridge facts for the two folds
    have hb1 := Aegis.XorAllNums.foldr_xor_bridge nums1.val hmem1
    have hb2 := Aegis.XorAllNums.foldr_xor_bridge nums2.val hmem2
    set F1 := nums1.val.foldr (fun x acc => x ^^^ acc) 0#i64 with hF1def
    set F2 := nums2.val.foldr (fun x acc => x ^^^ acc) 0#i64 with hF2def
    -- natXor of vals equals the toNat of the folds
    have hA : Aegis.XorAllNums.natXor (vals nums1) = F1.val.toNat := (hb1.2).symm
    have hB : Aegis.XorAllNums.natXor (vals nums2) = F2.val.toNat := (hb2.2).symm
    -- the value
    refine ⟨_, Aegis.XorAllNums.xor_all_nums_value nums1 nums2 hbig1 hbig2, ?_⟩
    have hF1nn : 0 ≤ F1.val := hb1.1
    have hF2nn : 0 ≤ F2.val := hb2.1
    -- pairXor computed via pairXor_eq
    have hpair : pairXor nums1 nums2 =
        if nums2.val.length % 2 = 1 then
          F1.val.toNat ^^^ (if nums1.val.length % 2 = 1 then F2.val.toNat else 0)
        else (if nums1.val.length % 2 = 1 then F2.val.toNat else 0) := by
      show ((vals nums1).flatMap fun a => (vals nums2).map fun b => a ^^^ b).foldr
            (fun x acc => x ^^^ acc) 0 = _
      rw [Aegis.XorAllNums.pairXor_eq (vals nums1) (vals nums2)]
      have hlen1 : (vals nums1).length = nums1.val.length := by simp [vals]
      have hlen2 : (vals nums2).length = nums2.val.length := by simp [vals]
      rw [hlen1, hlen2, hA, hB]
    rw [hpair]
    -- it suffices to match toNat and nonnegativity of the value V
    have hnn : 0 ≤ (if nums1.val.length % 2 = 1 then
          ((if nums2.val.length % 2 = 1 then ((0#i64 : Std.I64) ^^^ F1) else 0#i64) ^^^ F2)
        else (if nums2.val.length % 2 = 1 then ((0#i64 : Std.I64) ^^^ F1) else 0#i64)).val := by
      rcases Nat.even_or_odd nums1.val.length with he1 | ho1 <;>
        rcases Nat.even_or_odd nums2.val.length with he2 | ho2
      · have hp1 : ¬ nums1.val.length % 2 = 1 := by have := Nat.even_iff.mp he1; omega
        have hp2 : ¬ nums2.val.length % 2 = 1 := by have := Nat.even_iff.mp he2; omega
        simp only [hp1, hp2, if_false]
        show 0 ≤ ((0#i64 : Std.I64)).val
        simp
      · have hp1 : ¬ nums1.val.length % 2 = 1 := by have := Nat.even_iff.mp he1; omega
        have hp2 : nums2.val.length % 2 = 1 := Nat.odd_iff.mp ho2
        simp only [hp1, hp2, if_true, if_false]
        exact Aegis.XorAllNums.I64_xor_nonneg (0#i64 : Std.I64) F1 (by simp) hF1nn
      · have hp1 : nums1.val.length % 2 = 1 := Nat.odd_iff.mp ho1
        have hp2 : ¬ nums2.val.length % 2 = 1 := by have := Nat.even_iff.mp he2; omega
        simp only [hp1, hp2, if_true, if_false]
        exact Aegis.XorAllNums.I64_xor_nonneg (0#i64 : Std.I64) F2 (by simp) hF2nn
      · have hp1 : nums1.val.length % 2 = 1 := Nat.odd_iff.mp ho1
        have hp2 : nums2.val.length % 2 = 1 := Nat.odd_iff.mp ho2
        simp only [hp1, hp2, if_true]
        exact Aegis.XorAllNums.I64_xor_nonneg _ F2 (Aegis.XorAllNums.I64_xor_nonneg (0#i64 : Std.I64) F1 (by simp) hF1nn) hF2nn
    have htn : (if nums1.val.length % 2 = 1 then
          ((if nums2.val.length % 2 = 1 then ((0#i64 : Std.I64) ^^^ F1) else 0#i64) ^^^ F2)
        else (if nums2.val.length % 2 = 1 then ((0#i64 : Std.I64) ^^^ F1) else 0#i64)).val.toNat =
        if nums2.val.length % 2 = 1 then
          F1.val.toNat ^^^ (if nums1.val.length % 2 = 1 then F2.val.toNat else 0)
        else (if nums1.val.length % 2 = 1 then F2.val.toNat else 0) := by
      rcases Nat.even_or_odd nums1.val.length with he1 | ho1 <;>
        rcases Nat.even_or_odd nums2.val.length with he2 | ho2
      · have hp1 : ¬ nums1.val.length % 2 = 1 := by have := Nat.even_iff.mp he1; omega
        have hp2 : ¬ nums2.val.length % 2 = 1 := by have := Nat.even_iff.mp he2; omega
        simp only [hp1, hp2, if_false]
        show ((0#i64 : Std.I64)).val.toNat = 0
        simp
      · have hp1 : ¬ nums1.val.length % 2 = 1 := by have := Nat.even_iff.mp he1; omega
        have hp2 : nums2.val.length % 2 = 1 := Nat.odd_iff.mp ho2
        simp only [hp1, hp2, if_true, if_false, Nat.xor_zero]
        show ((0#i64 : Std.I64) ^^^ F1).val.toNat = F1.val.toNat
        rw [Aegis.XorAllNums.IS64_zero_xor]
      · have hp1 : nums1.val.length % 2 = 1 := Nat.odd_iff.mp ho1
        have hp2 : ¬ nums2.val.length % 2 = 1 := by have := Nat.even_iff.mp he2; omega
        simp only [hp1, hp2, if_true, if_false]
        show ((0#i64 : Std.I64) ^^^ F2).val.toNat = F2.val.toNat
        rw [Aegis.XorAllNums.IS64_zero_xor]
      · have hp1 : nums1.val.length % 2 = 1 := Nat.odd_iff.mp ho1
        have hp2 : nums2.val.length % 2 = 1 := Nat.odd_iff.mp ho2
        simp only [hp1, hp2, if_true]
        rw [Aegis.XorAllNums.I64_xor_toNat _ F2 (Aegis.XorAllNums.I64_xor_nonneg (0#i64 : Std.I64) F1 (by simp) hF1nn) hF2nn,
          Aegis.XorAllNums.IS64_zero_xor]
    -- conclude: goal is V.val = ↑pairXor
    rw [← htn]
    exact (Int.toNat_of_nonneg hnn).symm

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

  /-- `nthBit x k` is `1` when the `k`-th bit of `x` is set, else `0`. -/
  theorem nthBit_eq_testBit (x k : Nat) :
      nthBit x k = if x.testBit k then 1 else 0 := by
    unfold nthBit
    rw [Nat.shiftRight_eq_div_pow]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : x / 2 ^ k % 2 = 1
    · simp [h]
    · rw [if_neg (by simpa using h)]
      omega

  /-- The `k`-th bit of a bitwise xor of naturals is the mod-2 sum of the bits. -/
  theorem nthBit_xor (x y k : Nat) :
      nthBit (x ^^^ y) k = (nthBit x k + nthBit y k) % 2 := by
    rw [nthBit_eq_testBit, nthBit_eq_testBit, nthBit_eq_testBit, Nat.testBit_xor]
    by_cases hx : x.testBit k <;> by_cases hy : y.testBit k <;>
      simp [hx, hy] <;> decide

  /-- The `k`-th bit of `xorAll l` equals the number of elements of `l` whose
    `k`-th bit is set, modulo 2. -/
  theorem xorAll_nthBit (l : List Nat) (k : Nat) :
      nthBit (xorAll l) k = (l.filter (fun x => nthBit x k = 1)).length % 2 := by
    induction l with
    | nil => simp [xorAll, nthBit]
    | cons a xs ih =>
        show nthBit (a ^^^ xorAll xs) k = _
        rw [nthBit_xor, ih, List.filter_cons]
        have hlt : nthBit a k < 2 := by
          rw [nthBit_eq_testBit]; split <;> norm_num
        rcases (by omega : nthBit a k = 0 ∨ nthBit a k = 1) with ha | ha
        · rw [ha]
          norm_num
        · rw [ha]
          norm_num
          omega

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
    intro r hr k hk
    -- Obtain the value of the function from spec_1.
    obtain ⟨r', hr', hr'eq⟩ := spec_1 nums1 nums2 hlen1_lo hlen1_hi hlen2_lo hlen2_hi helem1 helem2
    -- The result is unique, so r.val = pairXor.
    have hval : r.val.toNat = pairXor nums1 nums2 := by
      have hrr : r = r' := by
        have h := hr.symm.trans hr'
        exact (Result.ok.injEq ..).mp h
      rw [hrr]
      have hcast : (r'.val : ℤ) = ((pairXor nums1 nums2 : Nat) : ℤ) := by
        exact_mod_cast hr'eq
      have := congrArg Int.toNat hcast
      simpa using this
    rw [hval]
    -- pairXor is the xorAll of the flatMap list; pairBitOnes is the filter length.
    rw [pairXor, pairBitOnes, xorAll_nthBit]
    -- Now goal: (count % 2 = 1) ↔ Odd count
    rw [Nat.odd_iff]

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
