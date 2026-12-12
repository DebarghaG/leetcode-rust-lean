import Aegis.XorGame.Code.Funs

/-
Proof of `spec_9` (chalkboard-xor-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.XorGame.XorGameHelper

/-!
Helper lemmas computing the `xor_game_loop` and characterizing `xor_game`.
-/

open Aeneas Aeneas.Std Result Aegis.XorGame

namespace Aegis.XorGame

/-- Bitwise XOR of all elements of a list, as a 64-bit bit vector. -/
def bitXor (l : List Std.I64) : BitVec 64 :=
  l.foldr (fun x acc => x.bv ^^^ acc) (0 : BitVec 64)

/-- Coerce a 64-bit bit vector into a 64-bit integer scalar. -/
def toI64 (bv : BitVec 64) : Std.I64 := bv#iscalar

/-- One unfolding step of the loop body in the in-bounds case. -/
theorem body_eq {nums : Slice Std.I64} {total : Std.I64} {i : Std.Usize}
    (hi : i < Slice.len nums) :
    xor_game_loop.body nums total i
      = (do
          let i2 ← Slice.index_usize nums i
          let total1 ← lift (total ^^^ i2)
          let i3 ← i + 1#usize
          ok (ControlFlow.cont (total1, i3))) := by
  unfold xor_game_loop.body
  simp only []
  rw [if_pos hi]

/-- One unfolding step of the loop body in the out-of-bounds case. -/
theorem body_eq_of_neg {nums : Slice Std.I64} {total : Std.I64} {i : Std.Usize}
    (hi : ¬ (i < Slice.len nums)) :
    xor_game_loop.body nums total i
      = ok (ControlFlow.done total) := by
  unfold xor_game_loop.body
  simp only []
  rw [if_neg hi]

/-- In-bounds index access via `index_usize`. -/
theorem index_usize_eq {nums : Slice Std.I64} {i : Std.Usize} (hi : i < Slice.len nums) :
    Slice.index_usize nums i
      = ok (nums.val[i.val]'(by
          unfold Aeneas.Std.Slice.len at hi
          exact Nat.lt_of_succ_le hi)) := by
  have hb : i.val < (nums.val).length := by
    unfold Aeneas.Std.Slice.len at hi; exact Nat.lt_of_succ_le hi
  have hpos : nums[i.val]? = some (nums[i.val]'hb) := by
    show (nums.val : List Std.I64)[i.val]? = some _
    rw [getElem?_pos (nums.val : List Std.I64) i.val hb]; rfl
  unfold Aeneas.Std.Slice.index_usize
  split
  · rename_i heq
    exfalso
    have hnone : (nums.val)[i.val]? = none := heq
    rw [List.getElem?_eq_getElem (l := nums.val) (i := i.val) hb] at hnone
    exact absurd hnone (by simp)
  · rename_i x heq
    congr 1
    have h2 : (nums.val)[i.val]? = some x := heq
    rw [List.getElem?_eq_getElem (l := nums.val) (i := i.val) hb] at h2
    exact (Option.some.injEq _ _ ▸ h2).symm

/-- The value of `i + 1#usize` as a `Result`, when the result does not
overflow. -/
theorem usize_add_one_eq {i : Std.Usize}
    (h : i.val + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize) :
    (i + 1#usize : Aeneas.Std.Result Std.Usize)
      = ok (⟨i.val + 1, h⟩ : Std.Usize) := by
  show Aeneas.Std.UScalar.add i (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hb : UScalar.check_bounds UScalarTy.Usize (↑i + ↑(1#usize)) = true := by
    unfold UScalar.check_bounds
    simp only [decide_eq_true_eq]
    have h1 : (↑(1#usize) : ℕ) = 1 := rfl
    rw [h1]
    exact h
  rw [dif_pos hb]
  rfl

/-- The loop computes, starting from index `i`, the XOR of the suffix
`nums.val.drop i`, XORed into `total`. -/
theorem loop_eq {nums : Slice Std.I64} {total : Std.I64} (i : Std.Usize)
    (hi : i.val ≤ (Slice.len nums).val) :
    xor_game_loop nums total i
      = ok (toI64 (total.bv ^^^ bitXor (nums.val.drop i.val))) := by
  -- strong induction on the remaining length, generalizing `total` and `i`
  generalize hn : (Slice.len nums).val - i.val = n
  induction n using Nat.strong_induction_on generalizing i total with
  | _ n ih =>
    rcases Nat.lt_or_ge i.val (Slice.len nums).val with hlt | hge
    · -- in bounds: one step
      have hi : i < Slice.len nums :=
        (Bvify.Usize.lt_bv i nums.len).mpr hlt
      -- unfold one iteration of the loop
      conv_lhs => rw [show xor_game_loop nums total i
          = loop (fun x => match x with | (total1, i1) => xor_game_loop.body nums total1 i1) (total, i) from rfl]
      unfold loop
      simp only []
      have hbound : i.val < (nums.val).length := by
        unfold Aeneas.Std.Slice.len at hi; exact Nat.lt_of_succ_le hi
      rw [body_eq hi, index_usize_eq hi]
      -- reduce the binds over `ok`
      simp
      simp only [lift, bind_ok]
      -- the index value is `i.val + 1`
      have hlenlt : (Slice.len nums).val < 2 ^ UScalarTy.numBits UScalarTy.Usize :=
        UScalar.hmax nums.len
      have hsmall : i.val + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
        have hiv : i.val < (Slice.len nums).val := hlt
        omega
      have hidx : (i + 1#usize : Aeneas.Std.Result Std.Usize)
          = ok (⟨i.val + 1, hsmall⟩ : Std.Usize) := usize_add_one_eq hsmall
      rw [hidx]
      simp only [bind_ok]
      -- fold `loop F ...` back into `xor_game_loop ...`
      show xor_game_loop nums (total ^^^ (nums.val[i.val]'hbound))
            (⟨i.val + 1, hsmall⟩ : Std.Usize)
          = ok (toI64 (total.bv ^^^ bitXor (List.drop ↑i ↑nums)))
      -- apply the induction hypothesis at index `i.val + 1`
      have key := ih ((Slice.len nums).val - (i.val + 1)) (by omega)
        (total := total ^^^ (nums.val[i.val]'hbound))
        (⟨i.val + 1, hsmall⟩ : Std.Usize)
        (by
          have hiv : i.val < (Slice.len nums).val := hlt
          exact_mod_cast Nat.succ_le_of_lt hiv)
        (by show (Slice.len nums).val - (i.val + 1) = _; rfl)
      rw [key]
      congr 1
      -- abbreviations
      have hdropsz : (⟨i.val + 1, hsmall⟩ : Std.Usize).val = i.val + 1 := rfl
      rw [hdropsz]
      -- drop i = nums[i] :: drop (i+1)
      have hdrop : nums.val.drop i.val
          = (nums.val[i.val]'hbound) :: nums.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons _
      rw [hdrop]
      -- unfold bitXor on the cons
      simp only [bitXor, List.foldr_cons]
      -- reduce to a BitVec equality
      apply congrArg toI64
      -- (a ^^^ b).bv = a.bv ^^^ b.bv
      have hxorbv : ∀ a b : Std.I64, I64.bv (a ^^^ b) = a.bv ^^^ b.bv := fun a b => rfl
      rw [hxorbv, BitVec.xor_assoc]
    · -- at or past the end: terminates with `total`
      have hieq : i.val = (Slice.len nums).val := le_antisymm hi hge
      have hge' : ¬ (i < Slice.len nums) := by
        intro hlt
        have : i.val < (Slice.len nums).val := (Bvify.Usize.lt_bv i nums.len).mp hlt
        rw [hieq] at this
        exact absurd this (lt_irrefl _)
      -- unfold one iteration of the loop
      conv_lhs => rw [show xor_game_loop nums total i
          = loop (fun x => match x with | (total1, i1) => xor_game_loop.body nums total1 i1) (total, i) from rfl]
      unfold loop
      simp only []
      rw [body_eq_of_neg hge']
      simp only [bind_ok]
      -- RHS: drop i.val = [], bitXor [] = 0
      have hdropempty : nums.val.drop i.val = [] := by
        apply List.drop_eq_nil_of_le
        rw [hieq]; rfl
      rw [hdropempty]
      simp only [bitXor, List.foldr_nil]
      have hxor0 : (total.bv ^^^ (0 : BitVec 64)) = total.bv := by
        simp
      congr 1
      rw [hxor0]
      rfl

/-- `bitXor` of the empty list is zero. -/
theorem bitXor_nil : bitXor ([] : List Std.I64) = 0 := rfl

/-- `bitXor` of a cons. -/
theorem bitXor_cons (x : Std.I64) (l : List Std.I64) :
    bitXor (x :: l) = x.bv ^^^ bitXor l := rfl

/-- The loop starting from index 0 with total 0 computes `bitXor nums.val`. -/
theorem loop_eq_zero {nums : Slice Std.I64} :
    xor_game_loop nums 0#i64 0#usize
      = ok (toI64 (bitXor nums.val)) := by
  have h := loop_eq (total := 0#i64) (0#usize) (by
    show (0#usize : Std.Usize).val ≤ (Slice.len nums).val
    exact Nat.zero_le _)
  -- 0#usize has value 0
  have hval : (0#usize : Std.Usize).val = 0 := rfl
  rw [hval] at h
  -- drop 0 = id
  rw [List.drop_zero] at h
  rw [h]
  congr 1
  show toI64 (I64.bv (0#i64) ^^^ bitXor nums.val) = toI64 (bitXor nums.val)
  have hbv : I64.bv (0#i64 : Std.I64) = (0 : BitVec 64) := rfl
  rw [hbv, show ((0 : BitVec 64) ^^^ bitXor nums.val) = bitXor nums.val from by simp]

/-- The value of `x % 2#usize` as a `Result`, when it does not overflow. -/
theorem usize_mod_two (x : Std.Usize) :
    (x % 2#usize : Aeneas.Std.Result Std.Usize)
      = ok (⟨x.val % 2, lt_of_le_of_lt (Nat.mod_le _ _) (UScalar.hmax x)⟩ : Std.Usize) := by
  show (x % 2#usize : Aeneas.Std.Result Std.Usize) = _
  simp only [HMod.hMod]
  show Aeneas.Std.UScalar.rem x (2#usize) = _
  unfold Aeneas.Std.UScalar.rem
  have hcond : ((↑(2#usize) : ℕ) != 0) = true := by decide
  rw [if_pos hcond]
  -- now: ok (x.bv.umod (2#usize).bv#uscalar) = ok ⟨x.val % 2, _⟩
  congr 1

/-- Characterization of `xor_game`: it returns `true` iff the total XOR is zero
or the length is even. -/
theorem xor_game_eq {nums : Slice Std.I64} :
    xor_game nums
      = ok (if bitXor nums.val = 0 then true
            else decide ((Slice.len nums).val % 2 = 0)) := by
  unfold xor_game
  rw [loop_eq_zero]
  simp only [bind_ok]
  by_cases hx : bitXor nums.val = 0
  · rw [if_pos hx]
    have h0 : toI64 (bitXor nums.val) = (0#i64 : Std.I64) := by
      rw [hx]; rfl
    rw [if_pos h0]
  · rw [if_neg hx]
    have hne : toI64 (bitXor nums.val) ≠ (0#i64 : Std.I64) := by
      intro h
      apply hx
      have hbv : (toI64 (bitXor nums.val)).bv = (0#i64 : Std.I64).bv := by rw [h]
      -- (toI64 bv).bv = bv  and (0#i64).bv = 0
      have hinj : (toI64 (bitXor nums.val)).bv = bitXor nums.val := rfl
      have h0 : (0#i64 : Std.I64).bv = (0 : BitVec 64) := rfl
      rw [hinj, h0] at hbv
      exact hbv
    rw [if_neg hne]
    -- reduce the mod bind
    have hmod := usize_mod_two (Slice.len nums)
    rw [hmod]
    simp only [bind_ok]
    congr 1
    congr 1
    have h0 : (0#usize : Std.Usize).val = 0 := rfl
    have hval : (⟨(Slice.len nums).val % 2,
        lt_of_le_of_lt (Nat.mod_le _ _) (UScalar.hmax _)⟩ : Std.Usize).val
        = (Slice.len nums).val % 2 := rfl
    have hiff : ((⟨(Slice.len nums).val % 2,
        lt_of_le_of_lt (Nat.mod_le _ _) (UScalar.hmax _)⟩ : Std.Usize) = 0#usize)
        ↔ ((Slice.len nums).val % 2 = 0) := by
      constructor
      · intro h
        have hv : (⟨(Slice.len nums).val % 2,
            lt_of_le_of_lt (Nat.mod_le _ _) (UScalar.hmax _)⟩ : Std.Usize).val
            = (0#usize : Std.Usize).val := congrArg (fun u : Std.Usize => u.val) h
        rw [hval, h0] at hv
        exact hv
      · intro h
        congr 1
        congr 1
        apply Fin.ext
        show (Slice.len nums).val % 2 = (0 : ℕ)
        rw [h]
    exact propext hiff

/-- For a nonnegative 64-bit integer, the `toNat` of its bit vector equals
the `toNat` of its integer value. -/
theorem bv_toNat_of_nonneg (x : Std.I64) (hx : 0 ≤ x.val) :
    x.bv.toNat = x.val.toNat := by
  -- `x.val = x.bv.toInt` definitionally; use the bound from nonnegativity
  have hpos : 0 ≤ BitVec.toInt x.bv := hx
  have hbound : 2 * x.bv.toNat < 2 ^ 64 := by
    have := (BitVec.toInt_pos_iff (w := 64) (x := x.bv)).mp hpos
    simpa using this
  have hkey : BitVec.toInt x.bv = x.bv.toNat := BitVec.toInt_eq_toNat_of_lt hbound
  have : (x.val : Int) = BitVec.toInt x.bv := rfl
  omega

/-- The natural-number XOR of all elements (as in `xorAll`) equals the
`toNat` of the bitwise `bitXor`. -/
theorem bitXor_toNat_aux (l : List Std.I64) (h : ∀ x ∈ l, 0 ≤ x.val) :
    (bitXor l).toNat = l.foldr (fun x acc => x.val.toNat ^^^ acc) 0 := by
  induction l with
  | nil => simp [bitXor]
  | cons x l ih =>
    have hx : 0 ≤ x.val := h x (List.mem_cons_self)
    have hl : ∀ y ∈ l, 0 ≤ y.val := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [bitXor_cons, BitVec.toNat_xor, ih hl, List.foldr_cons]
    congr 1
    exact bv_toNat_of_nonneg x hx

/-- `bitXor` of a list is zero iff the natural-number XOR of its elements is
zero. -/
theorem bitXor_eq_zero_iff (l : List Std.I64) (h : ∀ x ∈ l, 0 ≤ x.val) :
    bitXor l = 0 ↔ l.foldr (fun x acc => x.val.toNat ^^^ acc) 0 = 0 := by
  rw [← bitXor_toNat_aux l h]
  constructor
  · intro h0; rw [h0]; rfl
  · intro h0
    apply BitVec.toNat_injective
    rw [h0]; rfl

end Aegis.XorGame

end -- Aegis.XorGame.XorGameHelper

/-!
# Specifications of `Aegis.XorGame.xor_game`

LeetCode problem `chalkboard-xor-game`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.XorGame

def xorAll (l : List Std.I64) : ℕ :=
  l.foldr (fun x acc => x.val.toNat ^^^ acc) 0

/-- The function returns a result r and r is true if and only if X = 0 or len(nums) is even, where X is the bitwise XOR of all elements of nums: X = nums[0] XOR nums[1] XOR ... XOR nums[len(nums)-1]. Thus r is exactly the truth value of Alice winning the chalkboard game under optimal play.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). -/
theorem spec_1 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16) :
    ∃ r, Aegis.XorGame.xor_game nums = ok r ∧
      (r = true ↔ xorAll nums.val = 0 ∨ Even (Slice.len nums).val) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16), ∃ r, Aegis.XorGame.xor_game nums = ok r ∧
      (r = true ↔ xorAll nums.val = 0 ∨ Even (Slice.len nums).val)) := by
  sorry

/-- For every input satisfying the preconditions, the function returns a result r and does not fail: there is no arithmetic overflow, out-of-bounds access, or panic.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). -/
theorem spec_2 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16) :
    ∃ r, Aegis.XorGame.xor_game nums = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16), ∃ r, Aegis.XorGame.xor_game nums = ok r) := by
  sorry

/-- The function returns true.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). Let X be the bitwise XOR of all elements of nums, and assume X = 0. -/
theorem spec_3 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hxor : xorAll nums.val = 0) :
    ∃ r, Aegis.XorGame.xor_game nums = ok r ∧ r = true := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hxor : xorAll nums.val = 0), ∃ r, Aegis.XorGame.xor_game nums = ok r ∧ r = true) := by
  sorry

/-- The function returns true if and only if X = 0, where X is the bitwise XOR of all elements of nums.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). Assume len(nums) is odd. -/
theorem spec_4 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hodd : Odd (Slice.len nums).val) :
    ∃ r, Aegis.XorGame.xor_game nums = ok r ∧
      (r = true ↔ xorAll nums.val = 0) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hodd : Odd (Slice.len nums).val), ∃ r, Aegis.XorGame.xor_game nums = ok r ∧
      (r = true ↔ xorAll nums.val = 0)) := by
  sorry

/-- If the function returns false, then len(nums) is odd and X != 0, where X is the bitwise XOR of all elements of nums.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). -/
theorem spec_5 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16) :
    ∀ r, Aegis.XorGame.xor_game nums = ok r → r = false →
      Odd (Slice.len nums).val ∧ xorAll nums.val ≠ 0 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16), ∀ r, Aegis.XorGame.xor_game nums = ok r → r = false →
      Odd (Slice.len nums).val ∧ xorAll nums.val ≠ 0) := by
  sorry

/-- The function returns true if and only if len(nums) is even.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). Let X be the bitwise XOR of all elements of nums, and assume X != 0. -/
theorem spec_6 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hxor : xorAll nums.val ≠ 0) :
    ∃ r, Aegis.XorGame.xor_game nums = ok r ∧
      (r = true ↔ Even (Slice.len nums).val) := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hxor : xorAll nums.val ≠ 0), ∃ r, Aegis.XorGame.xor_game nums = ok r ∧
      (r = true ↔ Even (Slice.len nums).val)) := by
  sorry

/-- For every slice ys of 64-bit integers that is a permutation of nums (same length and same multiset of values), the function returns the same Boolean on nums and on ys: if r is the result for nums and s is the result for ys, then r = s.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). -/
theorem spec_7 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (ys : Slice Std.I64) (hperm : List.Perm nums.val ys.val) :
    ∀ r s, Aegis.XorGame.xor_game nums = ok r → Aegis.XorGame.xor_game ys = ok s →
      r = s := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (ys : Slice Std.I64) (hperm : List.Perm nums.val ys.val), ∀ r s, Aegis.XorGame.xor_game nums = ok r → Aegis.XorGame.xor_game ys = ok s →
      r = s) := by
  sorry

/-- For every integer x with 0 <= x < 2^16, if ys is the slice obtained by appending x twice to nums, then the function returns the same Boolean on nums and on ys.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). Assume len(nums) <= 998. -/
theorem spec_8 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hlen : (Slice.len nums).val ≤ 998) :
    ∀ (x : Std.I64), 0 ≤ x.val → x.val < 2 ^ 16 →
      ∀ (ys : Slice Std.I64), ys.val = nums.val ++ [x, x] →
        ∀ r s, Aegis.XorGame.xor_game nums = ok r → Aegis.XorGame.xor_game ys = ok s →
          r = s := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hlen : (Slice.len nums).val ≤ 998), ∀ (x : Std.I64), 0 ≤ x.val → x.val < 2 ^ 16 →
      ∀ (ys : Slice Std.I64), ys.val = nums.val ++ [x, x] →
        ∀ r s, Aegis.XorGame.xor_game nums = ok r → Aegis.XorGame.xor_game ys = ok s →
          r = s) := by
  sorry

/-- For every slice ys of 64-bit integers satisfying the same constraints, if the bitwise XOR of all elements of ys equals the bitwise XOR of all elements of nums and len(ys) has the same parity as len(nums), then the function returns the same Boolean on nums and on ys.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). -/
theorem spec_9 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (ys : Slice Std.I64)
    (hlen_lo' : 1 ≤ (Slice.len ys).val)
    (hlen_hi' : (Slice.len ys).val ≤ 1000)
    (hval' : ∀ (i : ℕ) (hi : i < (Slice.len ys).val),
      0 ≤ (ys.val[i]'hi).val ∧ (ys.val[i]'hi).val < 2 ^ 16)
    (hxor : xorAll ys.val = xorAll nums.val)
    (hpar : Even (Slice.len ys).val ↔ Even (Slice.len nums).val) :
    ∀ r s, Aegis.XorGame.xor_game nums = ok r → Aegis.XorGame.xor_game ys = ok s →
      r = s := by
  intro r s hr hs
  -- helper: turn the slice value hypothesis into a membership hypothesis
  have mem_nonneg : ∀ (w : Slice Std.I64),
      (∀ (i : ℕ) (hi : i < (Slice.len w).val),
        0 ≤ (w.val[i]'hi).val ∧ (w.val[i]'hi).val < 2 ^ 16) →
      ∀ x ∈ w.val, 0 ≤ x.val := by
    intro w hw x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    -- `hi : i < w.val.length`, and `Slice.len w = w.val.length`
    have hi' : i < (Slice.len w).val := hi
    exact (hw i hi').1
  -- characterize both games
  rw [Aegis.XorGame.xor_game_eq] at hr hs
  -- extract r and s
  have hr' : r = (if Aegis.XorGame.bitXor nums.val = 0 then true
      else decide ((Slice.len nums).val % 2 = 0)) := by
    simp only [Result.ok.injEq] at hr; exact hr.symm
  have hs' : s = (if Aegis.XorGame.bitXor ys.val = 0 then true
      else decide ((Slice.len ys).val % 2 = 0)) := by
    simp only [Result.ok.injEq] at hs; exact hs.symm
  -- relate bitXor = 0 to xorAll = 0
  have hzero_nums : Aegis.XorGame.bitXor nums.val = 0 ↔ xorAll nums.val = 0 := by
    rw [Aegis.XorGame.bitXor_eq_zero_iff nums.val (mem_nonneg nums hval)]
    rfl
  have hzero_ys : Aegis.XorGame.bitXor ys.val = 0 ↔ xorAll ys.val = 0 := by
    rw [Aegis.XorGame.bitXor_eq_zero_iff ys.val (mem_nonneg ys hval')]
    rfl
  -- parity: len ys % 2 = 0 ↔ len nums % 2 = 0
  have hparmod : ((Slice.len ys).val % 2 = 0) ↔ ((Slice.len nums).val % 2 = 0) := by
    rw [Nat.even_iff, Nat.even_iff] at hpar
    exact hpar
  -- the two conditions inside the if are equivalent
  have hiffc : (Aegis.XorGame.bitXor nums.val = 0) ↔ (Aegis.XorGame.bitXor ys.val = 0) := by
    rw [hzero_nums, hzero_ys, hxor]
  -- conclude r = s
  rw [hr', hs']
  by_cases h : Aegis.XorGame.bitXor nums.val = 0
  · rw [if_pos h, if_pos (hiffc.mp h)]
  · rw [if_neg h, if_neg (fun hy => h (hiffc.mpr hy))]
    -- the decide branches: lengths have same parity
    congr 1
    exact propext hparmod.symm

theorem spec_9_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (ys : Slice Std.I64)
    (hlen_lo' : 1 ≤ (Slice.len ys).val)
    (hlen_hi' : (Slice.len ys).val ≤ 1000)
    (hval' : ∀ (i : ℕ) (hi : i < (Slice.len ys).val),
      0 ≤ (ys.val[i]'hi).val ∧ (ys.val[i]'hi).val < 2 ^ 16)
    (hxor : xorAll ys.val = xorAll nums.val)
    (hpar : Even (Slice.len ys).val ↔ Even (Slice.len nums).val), ∀ r s, Aegis.XorGame.xor_game nums = ok r → Aegis.XorGame.xor_game ys = ok s →
      r = s) := by
  sorry

end AegisSpec.XorGame
