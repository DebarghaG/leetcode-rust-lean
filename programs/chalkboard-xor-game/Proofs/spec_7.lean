import Aegis.XorGame.Code.Funs

/-
Proof of `spec_7` (chalkboard-xor-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.XorGamePerm

/-!
# Permutation-invariance helper lemmas for `Aegis.XorGame.xor_game`

This module develops the computational correctness of the XOR game loop, in terms
of the underlying list, so that permutation-invariance of the xor-fold can be used
to prove `spec_7`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.XorGame

/-- The XOR-fold of a list of 64-bit integers. -/
def xorList (l : List Std.I64) : Std.I64 := l.foldr (· ^^^ ·) (0#i64)

/-- On `Std.I64` the operator `^^^` is the bitwise operation on the underlying
`BitVec`, so it is associative. -/
theorem xor_assoc_I64 (a b c : Std.I64) :
    (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  show IScalar.mk _ = IScalar.mk _
  rw [IScalar.mk.injEq]
  exact BitVec.xor_assoc _ _ _

/-- On `Std.I64` the operator `^^^` with zero is the identity. -/
theorem xor_zero_I64 (a : Std.I64) : a ^^^ (0#i64) = a := by
  show IScalar.mk _ = IScalar.mk _
  rw [IScalar.mk.injEq]
  have h0 : ((0#i64 : Std.I64).bv) = (0 : BitVec 64) := rfl
  rw [h0]
  exact BitVec.xor_zero

/-- On `Std.I64` zero XOR'd on the left is the identity. -/
theorem zero_xor_I64 (a : Std.I64) : (0#i64) ^^^ a = a := by
  show IScalar.mk _ = IScalar.mk _
  rw [IScalar.mk.injEq]
  have h0 : ((0#i64 : Std.I64).bv) = (0 : BitVec 64) := rfl
  rw [h0]
  exact BitVec.zero_xor

/-- Definitional unfolding of `xor_game_loop` to `loop`. -/
theorem xor_game_loop_def (nums : Slice Std.I64) (total : Std.I64) (i : Std.Usize) :
    xor_game_loop nums total i =
      loop (fun (total1, i1) => xor_game_loop.body nums total1 i1) (total, i) := rfl

/-- One unfolding of the loop. -/
theorem xor_game_loop_step (nums : Slice Std.I64) (total : Std.I64) (i : Std.Usize) :
    xor_game_loop nums total i =
      (do
        let r ← xor_game_loop.body nums total i
        match r with
        | cont y => loop (fun p => xor_game_loop.body nums p.1 p.2) y
        | done y => ok y) := by
  rw [xor_game_loop_def, loop]
  dsimp only
  congr 1
  funext r
  cases r <;> rfl

/-- The element accessed by the loop body at index `i`, when in bounds. -/
theorem index_usize_eq (nums : Slice Std.I64) (i : Std.Usize) (hi : (i : ℕ) < nums.val.length) :
    Slice.index_usize nums i = ok (nums.val[i]'hi) := by
  unfold Slice.index_usize
  rw [show nums[i]? = nums.val[i.val]? from rfl]
  rw [List.getElem?_eq_getElem hi]
  rfl

/-- Comparison with `Slice.len` in terms of the underlying list length. -/
theorem lt_len_iff (nums : Slice Std.I64) (i : Std.Usize) :
    i < Slice.len nums ↔ (i : ℕ) < nums.val.length := by
  rw [UScalar.lt_equiv]
  unfold Slice.len
  rw [Usize.ofNatCore_val_eq]

/-- The Result-valued increment of the loop index computes, when in range, the
natural-number successor of the index value. -/
theorem usize_inc_eq (i : Std.Usize)
    (h : i.val + 1 < 2 ^ (Aeneas.Std.UScalarTy.numBits Std.UScalarTy.Usize)) :
    (i + 1#usize : Result Std.Usize) =
      ok (Std.Usize.ofNatCore (i.val + 1)
        (Aeneas.Std.UScalar.check_bounds_imp_inBounds
          (ty := Std.UScalarTy.Usize) (x := i.val + 1)
          (by simp only [Aeneas.Std.UScalar.check_bounds]; exact decide_eq_true h))) := by
  show @Aeneas.Std.UScalar.add Std.UScalarTy.Usize i (1#usize) = _
  unfold Aeneas.Std.UScalar.add
  show (Std.Result.ofOption (Std.UScalar.tryMkOpt Std.UScalarTy.Usize (i.val + (1#usize).val)) _) = _
  rw [show (1#usize : Std.Usize).val = 1 from rfl]
  unfold Std.UScalar.tryMkOpt
  have hc : Std.UScalar.check_bounds Std.UScalarTy.Usize (i.val + 1) = true := by
    simp only [Aeneas.Std.UScalar.check_bounds]; exact decide_eq_true h
  rw [dite_eq_left hc]
  rfl

/-- The computation of one loop body step, split on bounds. -/
theorem body_eq (nums : Slice Std.I64) (total : Std.I64) (i : Std.Usize)
    (hbit : i.val + 1 < 2 ^ (Aeneas.Std.UScalarTy.numBits Std.UScalarTy.Usize)) :
    xor_game_loop.body nums total i =
      (if hlen : i < Slice.len nums then
        ok (cont (total ^^^ nums.val[(i : ℕ)]'((lt_len_iff nums i).mp hlen),
          (Std.Usize.ofNatCore (i.val + 1)
            (Aeneas.Std.UScalar.check_bounds_imp_inBounds
              (ty := Std.UScalarTy.Usize) (x := i.val + 1)
              (by simp only [Aeneas.Std.UScalar.check_bounds]; exact decide_eq_true hbit)))))
        else ok (done total)) := by
  unfold xor_game_loop.body
  dsimp only
  split
  · rename_i hlen
    have hi : (i : ℕ) < nums.val.length := (lt_len_iff nums i).mp hlen
    rw [index_usize_eq nums i hi]
    rw [show (i + 1#usize : Result Std.Usize) =
        ok (Std.Usize.ofNatCore (i.val + 1)
          (Aeneas.Std.UScalar.check_bounds_imp_inBounds
            (ty := Std.UScalarTy.Usize) (x := i.val + 1)
            (by simp only [Aeneas.Std.UScalar.check_bounds]; exact decide_eq_true hbit)))
        from usize_inc_eq i hbit]
    simp only [bind_ok, lift]
    rfl
  · rename_i hlen
    rfl

/-- Out of bounds: the body terminates immediately, without needing the range
bound on the index. -/
theorem body_eq_oob (nums : Slice Std.I64) (total : Std.I64) (i : Std.Usize)
    (hlen : ¬ i < Slice.len nums) :
    xor_game_loop.body nums total i = ok (done total) := by
  unfold xor_game_loop.body
  dsimp only
  split
  · exact absurd ‹i < nums.len› hlen
  · rfl

/-- When the index is in bounds, one loop step on the actual `loop` reduces to a
call of `xor_game_loop` with the updated total and index. -/
theorem xor_game_loop_step_inbounds (nums : Slice Std.I64) (total : Std.I64) (i : Std.Usize)
    (hi : (i : ℕ) < nums.val.length)
    (hbit : i.val + 1 < 2 ^ (Aeneas.Std.UScalarTy.numBits Std.UScalarTy.Usize)) :
    xor_game_loop nums total i =
      xor_game_loop nums (total ^^^ nums.val[i]'hi)
        (Std.Usize.ofNatCore (i.val + 1)
          (Aeneas.Std.UScalar.check_bounds_imp_inBounds
            (ty := Std.UScalarTy.Usize) (x := i.val + 1)
            (by simp only [Aeneas.Std.UScalar.check_bounds]; exact decide_eq_true hbit))) := by
  rw [xor_game_loop_step, body_eq nums total i hbit]
  have hlen : i < Slice.len nums := (lt_len_iff nums i).mpr hi
  rw [dif_pos hlen]
  simp only [bind_ok]
  rfl

/-- Correctness of the loop: starting from `total` and index `i`, it computes
`total` XOR'd with the XOR-fold of the sublist `drop i`. -/
theorem xor_game_loop_correct (nums : Slice Std.I64) (total : Std.I64) (i : Std.Usize)
    (hlen : (i : ℕ) < nums.val.length) :
    xor_game_loop nums total i =
      ok (total ^^^ xorList (nums.val.drop i.val)) := by
  have hbit : i.val + 1 < 2 ^ (Aeneas.Std.UScalarTy.numBits Std.UScalarTy.Usize) := by
    have hlenb := Aeneas.Std.Slice.len._proof_2 nums
    omega
  -- strong induction on the number of remaining elements
  generalize hn : nums.val.length - i.val = n
  induction n using Nat.strong_induction_on generalizing i total with
  | _ n ih =>
    by_cases hi : (i : ℕ) < nums.val.length
    · -- in bounds: one step, then recurse
      have hstep := xor_game_loop_step_inbounds nums total i hi hbit
      set NEXT : Std.Usize := Std.Usize.ofNatCore (i.val + 1)
        (Aeneas.Std.UScalar.check_bounds_imp_inBounds
          (ty := Std.UScalarTy.Usize) (x := i.val + 1)
          (by simp only [Aeneas.Std.UScalar.check_bounds]; exact decide_eq_true hbit)) with hNEXT
      have hNEXTval : NEXT.val = i.val + 1 := by rw [hNEXT, Usize.ofNatCore_val_eq]
      have hlt : nums.val.length - NEXT.val < n := by
        have h1 : nums.val.length - (i.val + 1) < n := by
          have := hn; have := hi; omega
        rw [hNEXTval]; exact h1
      -- the recursion result at NEXT
      have hrec : xor_game_loop nums (total ^^^ nums.val[i]'hi) NEXT =
          ok ((total ^^^ nums.val[i]'hi) ^^^ xorList (nums.val.drop NEXT.val)) := by
        by_cases hNEXTlt : NEXT.val < nums.val.length
        · have hbitNEXT : NEXT.val + 1 < 2 ^ (Aeneas.Std.UScalarTy.numBits Std.UScalarTy.Usize) := by
            have hlenb := Aeneas.Std.Slice.len._proof_2 nums
            rw [hNEXTval] at hNEXTlt ⊢
            omega
          exact ih (nums.val.length - NEXT.val) hlt (total ^^^ nums.val[i]'hi) NEXT hNEXTlt hbitNEXT rfl
        · -- NEXT is at the end: recursion returns the running total
          have hge : nums.val.length ≤ NEXT.val := Nat.le_of_not_lt hNEXTlt
          have hdropempty : nums.val.drop NEXT.val = [] := List.drop_eq_nil_of_le hge
          have hNEXTltUsize : ¬ NEXT < Slice.len nums :=
            fun hc => hNEXTlt ((lt_len_iff nums NEXT).mp hc)
          have hbodyN : xor_game_loop.body nums (total ^^^ nums.val[i]'hi) NEXT
              = ok (done (total ^^^ nums.val[i]'hi)) := by
            rw [body_eq_oob nums (total ^^^ nums.val[i]'hi) NEXT hNEXTltUsize]
          rw [xor_game_loop_step, hbodyN]
          simp only [bind_ok]
          rw [hdropempty]
          simp only [xorList, List.foldr_nil]
          rw [xor_zero_I64]
      rw [hstep, hrec]
      -- now combine the xor-folds
      have hdrop : nums.val[i]'hi :: nums.val.drop (i.val + 1) = nums.val.drop i.val :=
        List.getElem_cons_drop_succ_eq_drop hi
      have hdropval : nums.val.drop NEXT.val = nums.val.drop (i.val + 1) := by rw [hNEXTval]
      rw [hdropval]
      rw [show nums.val.drop i.val = nums.val[i]'hi :: nums.val.drop (i.val + 1) from hdrop.symm]
      simp only [xorList, List.foldr_cons]
      rw [xor_assoc_I64]
    · -- out of bounds: loop terminates
      have hlen : ¬ i < Slice.len nums := fun hc => hi ((lt_len_iff nums i).mp hc)
      have hbody : xor_game_loop.body nums total i = ok (done total) := by
        rw [body_eq nums total i hbit, dif_neg hlen]
      rw [xor_game_loop_step, hbody]
      simp only [bind_ok]
      have hge : nums.val.length ≤ i.val := Nat.le_of_not_lt hi
      have hdropempty : nums.val.drop i.val = [] := List.drop_eq_nil_of_le hge
      rw [hdropempty]
      simp only [xorList, List.foldr_nil]
      rw [xor_zero_I64]

/-- The xor-game loop started from zero computes the XOR-fold of the whole list. -/
theorem xor_game_loop_zero (nums : Slice Std.I64) :
    xor_game_loop nums 0#i64 0#usize = ok (xorList nums.val) := by
  have h0 : (0#usize : Std.Usize).val = 0 := rfl
  by_cases hlen : (0#usize : Std.Usize).val < nums.val.length
  · have := xor_game_loop_correct nums 0#i64 0#usize hlen
    rw [this, h0, List.drop_zero, zero_xor_I64]
  · -- empty list: loop terminates immediately
    have hlen' : ¬ (0#usize : Std.Usize) < Slice.len nums :=
      fun hc => hlen ((lt_len_iff nums 0#usize).mp hc)
    have hbody : xor_game_loop.body nums 0#i64 0#usize = ok (done 0#i64) := by
      rw [body_eq_oob nums 0#i64 0#usize hlen']
    rw [xor_game_loop_step, hbody]
    simp only [bind_ok]
    have hge : nums.val.length ≤ (0#usize : Std.Usize).val := Nat.le_of_not_lt hlen
    have hempty : nums.val = [] := by
      have : nums.val.length = 0 := Nat.le_zero.mp (by simpa [h0] using hge)
      exact List.length_eq_zero_iff.mp this
    rw [hempty]
    simp only [xorList, List.foldr_nil]

/-- The reduction of the `%`-modulo on UScalar by the literal `2`. -/
theorem mod_two_reduce (a : Std.Usize) (ha : a.val < 2 ^ Std.UScalarTy.Usize.numBits) :
    (a % 2#usize : Result Std.Usize) =
      ok (Std.Usize.ofNatCore (a.val % 2)
        (lt_of_le_of_lt (Nat.mod_le (a.val) 2)
          (Aeneas.Std.UScalar.check_bounds_imp_inBounds
            (ty := Std.UScalarTy.Usize) (x := a.val)
            (by
              simp only [Aeneas.Std.UScalar.check_bounds]
              exact decide_eq_true ha)))) := by
  show a.rem (2#usize) = _
  unfold Aeneas.Std.UScalar.rem
  have hb : ((2#usize : Std.Usize).val != 0) = true := rfl
  rw [if_pos hb]
  rfl

/-- The value of `Slice.len` equals the underlying list length. -/
theorem slice_len_val (nums : Slice Std.I64) : (Slice.len nums).val = nums.val.length := rfl

/-- The length of `Slice.len` is bounded by the word size. -/
theorem slice_len_lt (nums : Slice Std.I64) :
    (Slice.len nums).val < 2 ^ Std.UScalarTy.Usize.numBits :=
  Aeneas.Std.Slice.len._proof_2 nums

/-- The Boolean result of the xor-game, when it succeeds. -/
theorem xor_game_result (nums : Slice Std.I64) (r : Bool)
    (hr : xor_game nums = ok r) :
    (xorList nums.val = (0#i64) ∧ r = true) ∨
      (xorList nums.val ≠ (0#i64) ∧ r = decide ((Slice.len nums).val % 2 = 0)) := by
  unfold xor_game at hr
  rw [xor_game_loop_zero nums] at hr
  dsimp only at hr
  simp only [bind_ok] at hr
  by_cases hz : xorList nums.val = (0#i64)
  · left
    rw [if_pos hz] at hr
    rw [Result.ok.injEq] at hr
    exact ⟨hz, hr.symm⟩
  · right
    rw [if_neg hz] at hr
    rw [mod_two_reduce (Slice.len nums) (slice_len_lt nums)] at hr
    simp only [bind_ok] at hr
    rw [Result.ok.injEq] at hr
    refine ⟨hz, ?_⟩
    -- the proposition inside `decide` agrees: `ofNatCore x _ = 0#usize ↔ x = 0`
    have hprop : (Std.Usize.ofNatCore ((Slice.len nums).val % 2)
          (lt_of_le_of_lt (Nat.mod_le _ _) (slice_len_lt nums))
        = (0#usize : Std.Usize)) ↔ ((Slice.len nums).val % 2 = 0) := by
      constructor
      · intro h
        exact congrArg Aeneas.Std.UScalar.val h
      · intro h
        have hbv : (Std.Usize.ofNatCore ((Slice.len nums).val % 2)
            (lt_of_le_of_lt (Nat.mod_le _ _) (slice_len_lt nums))).bv
            = (0#usize : Std.Usize).bv := by
          apply BitVec.eq_of_toNat_eq
          show ((Slice.len nums).val % 2) = 0
          exact h
        exact congrArg UScalar.mk hbv
    rw [Bool.decide_congr (hprop)] at hr
    exact hr.symm

/-- On `Std.I64` the operator `^^^` commutes. -/
theorem xor_comm_I64 (a b : Std.I64) : a ^^^ b = b ^^^ a := by
  show IScalar.mk _ = IScalar.mk _
  rw [IScalar.mk.injEq]
  exact BitVec.xor_comm _ _

/-- The XOR-fold is invariant under permutation of the list. -/
theorem xorList_perm {l₁ l₂ : List Std.I64} (h : List.Perm l₁ l₂) :
    xorList l₁ = xorList l₂ := by
  unfold xorList
  refine h.foldr_eq' (f := (· ^^^ ·)) ?_ (0#i64)
  intro x _ y _ z
  -- goal: y ^^^ (x ^^^ z) = x ^^^ (y ^^^ z)
  rw [← xor_assoc_I64, xor_comm_I64 y x, xor_assoc_I64]

/-- `Slice.len` is invariant under permutation of the underlying list. -/
theorem slice_len_perm {nums ys : Slice Std.I64} (h : List.Perm nums.val ys.val) :
    (Slice.len nums).val = (Slice.len ys).val := by
  show nums.val.length = ys.val.length
  exact h.length_eq

end Aegis.XorGame

end -- Aegis.XorGamePerm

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
  intro r s hr hs
  have hxor : Aegis.XorGame.xorList nums.val = Aegis.XorGame.xorList ys.val :=
    Aegis.XorGame.xorList_perm hperm
  have hlen : (Slice.len nums).val = (Slice.len ys).val :=
    Aegis.XorGame.slice_len_perm hperm
  rcases Aegis.XorGame.xor_game_result nums r hr with ⟨hn1, hr1⟩ | ⟨hn1, hr1⟩ <;>
    rcases Aegis.XorGame.xor_game_result ys s hs with ⟨hy1, hs1⟩ | ⟨hy1, hs1⟩
  · rw [hr1, hs1]
  · exact absurd (hxor ▸ hn1) hy1
  · exact absurd (hxor.symm ▸ hy1) hn1
  · rw [hr1, hs1, hlen]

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
  sorry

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
