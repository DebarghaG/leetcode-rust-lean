import Aegis.XorGame.Code.Funs

/-
Proof of `spec_8` (chalkboard-xor-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.XorGame.Code.XorGameLoop

/-!
Helper lemmas characterizing `Aegis.XorGame.xor_game_loop`.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.XorGame

/-- Injectivity of the `ok` constructor of `Aeneas.Std.Result`. -/
theorem result_ok_inj {α : Type} (r s : α) (h : (ok r : Result α) = ok s) : r = s := by
  unfold Result at h
  have h1 := (Data.Coinductive.CoInd.mk.injEq _ _ _ _).mp h
  have h2 := congrFun h1 1
  exact Data.Coinductive.ITreeF.ret.injEq r s ▸ h2

/-- XORing any `Std.I64` value with zero leaves it unchanged. -/
theorem i64_xor_zero (t : Std.I64) : t ^^^ (0#i64) = t := by
  apply I64.bv_eq_imp_eq_iff.mpr
  exact BitVec.xor_zero

/-- XORing zero on the left with any `Std.I64` value leaves it unchanged. -/
theorem i64_zero_xor (t : Std.I64) : (0#i64) ^^^ t = t := by
  apply I64.bv_eq_imp_eq_iff.mpr
  show (0 : BitVec 64) ^^^ t.bv = t.bv
  exact BitVec.zero_xor

/-- XORing a `Std.I64` value with itself yields zero. -/
theorem i64_xor_self (t : Std.I64) : t ^^^ t = (0#i64) := by
  apply I64.bv_eq_imp_eq_iff.mpr
  exact BitVec.xor_self

/-- XOR associativity for `Std.I64`. -/
theorem i64_xor_assoc (a b c : Std.I64) :
    a ^^^ (b ^^^ c) = (a ^^^ b) ^^^ c := by
  apply I64.bv_eq_imp_eq_iff.mpr
  show a.bv ^^^ (b.bv ^^^ c.bv) = (a.bv ^^^ b.bv) ^^^ c.bv
  exact (BitVec.xor_assoc _ _ _).symm

/-- Value of `Slice.index_usize` when the index is in bounds. -/
theorem index_usize_eq_of_lt {α : Type} (nums : Slice α) (i : Std.Usize)
    (hlt : (i.val : ℕ) < nums.val.length) :
    nums.index_usize i = ok (nums.val[i.val]'hlt) := by
  unfold Slice.index_usize
  show (match nums.val[i.val]? with
    | none => fail Error.arrayOutOfBounds
    | some x => ok x) = ok (nums.val[i.val]'hlt)
  rw [List.getElem?_eq_getElem hlt]

/-- The stack word size is large enough that small nat literals fit in a `Std.Usize`. -/
theorem usize_numBits_big : 1000 < 2 ^ UScalarTy.Usize.numBits := by
  have h := System.Platform.numBits_eq
  unfold UScalarTy.numBits
  rcases h with h | h <;> rw [h] <;> norm_num

/-- Reducing `n % 2` as a `Std.Usize` computation yields the nat remainder `n.val % 2`. -/
theorem usize_mod_two (n : Std.Usize) :
    (n % 2#usize : Result Std.Usize) = ok (⟨n.val % 2, by have := usize_numBits_big; omega⟩ : Std.Usize) := by
  -- unfold the mod into UScalar.rem
  show (UScalar.rem n (2#usize) : Result Std.Usize) = _
  unfold UScalar.rem
  have hy : ((2#usize : Std.Usize).val : ℕ) ≠ 0 := by
    show ((UScalar.ofNat 2).val : ℕ) ≠ 0
    simp [UScalar.ofNat]
  rw [if_pos (by simpa using hy)]
  congr 1

/-- Adding `1` to a `Std.Usize` that is well below the word size succeeds. -/
theorem usize_add_one_of_lt (u : Std.Usize) (h : (u.val : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (u + 1#usize : Result Std.Usize) = ok (⟨u.val + 1, h⟩ : Std.Usize) := by
  show UScalar.add u (1#usize) = _
  show UScalar.tryMk UScalarTy.Usize (u.val + 1) = _
  unfold UScalar.tryMk
  have hb : UScalar.check_bounds UScalarTy.Usize (u.val + 1) = true := by
    unfold UScalar.check_bounds
    exact decide_eq_true h
  rw [UScalar.tryMkOpt, dif_pos hb]
  rfl

/-- Reduction of the inner do-block of `xor_game_loop.body` at an in-bounds index:
it succeeds with `cont (total ^^^ nums[i], succ)` where `succ = i + 1`. -/
theorem inner_block_reduce (nums : Slice Std.I64) (total : Std.I64) (i : Std.Usize)
    (hlt : (i.val : ℕ) < nums.val.length) (hbound : (i.val : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (do let i2 ← ok (nums.val[i.val]'hlt)
        let total1 ← lift (total ^^^ i2)
        let i3 ← i + 1#usize
        ok (ControlFlow.cont (total1, i3) : ControlFlow (Std.I64 × Std.Usize) Std.I64))
      = ok (ControlFlow.cont (total ^^^ (nums.val[i.val]'hlt), ⟨i.val + 1, hbound⟩) :
            ControlFlow (Std.I64 × Std.Usize) Std.I64) := by
  have hadd : (i + 1#usize : Result Std.Usize) = ok (⟨i.val + 1, hbound⟩ : Std.Usize) :=
    usize_add_one_of_lt i hbound
  rw [show (i + 1#usize : Result Std.Usize) = ok (⟨i.val + 1, hbound⟩ : Std.Usize) from hadd]
  refine Eq.trans (bind_tc_ok (nums.val[i.val]'hlt) _) ?_
  show Std.bind (lift (total ^^^ (nums.val[i.val]'hlt)))
      (fun t1 => Std.bind (ok (⟨i.val + 1, hbound⟩ : Std.Usize))
        (fun i3 => ok (ControlFlow.cont (t1, i3) :
          ControlFlow (Std.I64 × Std.Usize) Std.I64))) = _
  rw [show (lift (total ^^^ (nums.val[i.val]'hlt)) : Result Std.I64)
        = ok (total ^^^ (nums.val[i.val]'hlt)) from rfl]
  exact Eq.trans (bind_tc_ok (total ^^^ (nums.val[i.val]'hlt)) _)
    (bind_tc_ok (⟨i.val + 1, hbound⟩ : Std.Usize)
      (fun i3 => ok (ControlFlow.cont (total ^^^ (nums.val[i.val]'hlt), i3) :
        ControlFlow (Std.I64 × Std.Usize) Std.I64)))

/-- The loop computes the XOR (over `Std.I64`) of `total` with all elements of
`nums` from index `i` to the end, provided the length is at most `1000`. -/
theorem xor_game_loop_eq (nums : Slice Std.I64) (hlen : nums.val.length ≤ 1000)
    (total : Std.I64) (i : Std.Usize) :
    xor_game_loop nums total i =
      ok (total ^^^ List.foldr (fun x acc => x ^^^ acc) (0#i64) (nums.val.drop i.val)) := by
  -- strong induction on the remaining length
  generalize hn : nums.val.length - i.val = n
  induction n using Nat.strong_induction_on generalizing i total with
  | _ n ih =>
    rw [xor_game_loop, loop.eq_def]
    unfold xor_game_loop.body
    dsimp only
    -- iff for the loop-condition
    have hiff : ∀ (j : Std.Usize), (j < nums.len) ↔ ((j.val : ℕ) < nums.val.length) := by
      intro j
      unfold Slice.len
      simp [Usize.ofNatCore]
    by_cases hlt : (i.val : ℕ) < nums.val.length
    · -- in bounds: one step then recurse
      have hcond : i < nums.len := (hiff i).2 hlt
      rw [if_pos hcond]
      have hidx : nums.index_usize i = ok (nums.val[i.val]'hlt) :=
        index_usize_eq_of_lt nums i hlt
      rw [hidx]
      -- the successor index value
      have hbound : (i.val : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have := usize_numBits_big
        omega
      set succ : Std.Usize := ⟨i.val + 1, hbound⟩ with hsucc
      -- reduce the inner do-block to a single `ok (cont ...)`
      rw [inner_block_reduce nums total i hlt hbound]
      -- goal: loop body (total ^^^ nums[i], succ) = ok (...)
      -- apply the induction hypothesis at the successor index
      have hrec : xor_game_loop nums (total ^^^ (nums.val[i.val]'hlt)) succ =
          ok ((total ^^^ (nums.val[i.val]'hlt)) ^^^
            List.foldr (fun x acc => x ^^^ acc) (0#i64) (nums.val.drop succ.val)) := by
        have hval : succ.val = i.val + 1 := rfl
        apply ih
        · -- (length - succ.val) < n
          show (nums.val.length - succ.val) < n
          rw [← hn, hval]
          omega
        · rfl
      -- the loop body reduces to the recursive call, which gives the result
      refine Eq.trans (bind_tc_ok _ _) (Eq.trans (Eq.trans ?_ hrec) ?_)
      · -- match on cont reduces definitionally to the recursive loop call
        rfl
      · -- arithmetic: decompose the drop and use associativity
        congr 1
        show (total ^^^ (nums.val[i.val]'hlt)) ^^^
            List.foldr (fun x acc => x ^^^ acc) (0#i64) (nums.val.drop succ.val)
          = total ^^^ List.foldr (fun x acc => x ^^^ acc) (0#i64) (nums.val.drop i.val)
        have hdrop : nums.val.drop i.val =
            nums.val[i.val]'hlt :: nums.val.drop (i.val + 1) := by
          rw [List.drop_eq_getElem_cons]
        rw [hdrop, List.foldr_cons, i64_xor_assoc]
        rfl
    · -- out of bounds: terminates
      have hcond : ¬ (i < nums.len) := fun h => hlt ((hiff i).1 h)
      rw [if_neg hcond]
      have hdrop : nums.val.drop i.val = [] := by
        apply List.drop_eq_nil_of_le
        omega
      rw [hdrop, List.foldr_nil]
      have hzero : ok (total ^^^ (0#i64 : Std.I64)) = ok total := by
        congr 1
        exact i64_xor_zero total
      rw [hzero]
      exact bind_tc_ok (ControlFlow.done total) _

/-- The total computed by `xor_game_loop nums 0 0` is the XOR of all elements. -/
theorem xor_game_loop_zero (nums : Slice Std.I64) (hlen : nums.val.length ≤ 1000) :
    xor_game_loop nums 0#i64 0#usize = ok (List.foldr (fun x acc => x ^^^ acc) 0#i64 nums.val) := by
  rw [xor_game_loop_eq nums hlen 0#i64 0#usize, i64_zero_xor,
    show ((0#usize : Std.Usize).val : ℕ) = 0 from rfl, List.drop_zero]

/-- Characterization of `xor_game` as a `Result Bool`. -/
theorem xor_game_eq (nums : Slice Std.I64) (hlen : nums.val.length ≤ 1000) :
    xor_game nums =
      ok (if List.foldr (fun x acc => x ^^^ acc) (0#i64) nums.val = 0#i64
            then true else decide ((Slice.len nums).val % 2 = 0)) := by
  unfold xor_game
  rw [xor_game_loop_zero nums hlen]
  set t : Std.I64 := List.foldr (fun x acc => x ^^^ acc) (0#i64) nums.val with ht
  -- reduce the bind over `ok t`
  refine Eq.trans (bind_tc_ok t _) ?_
  by_cases h0 : t = 0#i64
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    -- else branch: have i := len; do let i1 ← len % 2; ok (decide (i1 = 0))
    show (Std.bind ((Slice.len nums) % 2#usize)
          (fun i1 => (ok (decide (i1 = 0#usize)) : Result Bool))) = _
    rw [show ((Slice.len nums) % 2#usize : Result Std.Usize)
          = ok (⟨(Slice.len nums).val % 2, by have := usize_numBits_big; omega⟩ : Std.Usize)
          from usize_mod_two (Slice.len nums)]
    refine Eq.trans (bind_tc_ok (⟨(Slice.len nums).val % 2, by have := usize_numBits_big; omega⟩ : Std.Usize)
      (fun i1 => ok (decide (i1 = 0#usize)))) ?_
    congr 1
    -- both decide the same nat condition
    apply Bool.decide_congr
    constructor
    · intro h
      exact congrArg UScalar.val h
    · intro h
      rw [show (0#usize : Std.Usize) = ⟨0, by have := usize_numBits_big; omega⟩ from rfl,
        UScalar.mk.injEq]
      simpa using h

end Aegis.XorGame

end -- Aegis.XorGame.Code.XorGameLoop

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
  intro x hx_lo hx_hi ys hys r s hr hs
  -- length facts
  have hlenNums : (Slice.len nums).val = nums.val.length := by
    unfold Slice.len; simp [Usize.ofNatCore]
  have hlenHi' : nums.val.length ≤ 1000 := by rw [← hlenNums]; exact hlen_hi
  have hlenYs : ys.val.length = nums.val.length + 2 := by rw [hys]; simp
  have hlenYs' : ys.val.length ≤ 1000 := by rw [hlenYs]; omega
  have hlenYsVal : (Slice.len ys).val = ys.val.length := by
    unfold Slice.len; simp [Usize.ofNatCore]
  -- the XOR totals agree
  have htotal : List.foldr (fun y acc => y ^^^ acc) (0#i64) ys.val
      = List.foldr (fun y acc => y ^^^ acc) (0#i64) nums.val := by
    rw [hys, List.foldr_append]
    -- foldr over nums starts from accumulator foldr [x,x] 0 = 0
    have hxx : List.foldr (fun y acc => y ^^^ acc) (0#i64) [x, x] = (0#i64 : Std.I64) := by
      show x ^^^ (x ^^^ (0#i64 : Std.I64)) = 0#i64
      rw [Aegis.XorGame.i64_xor_zero, Aegis.XorGame.i64_xor_self]
    rw [hxx]
  -- the two results are equal
  have heq : Aegis.XorGame.xor_game nums = Aegis.XorGame.xor_game ys := by
    rw [Aegis.XorGame.xor_game_eq nums hlenHi', Aegis.XorGame.xor_game_eq ys hlenYs']
    congr 1
    by_cases h0 : List.foldr (fun y acc => y ^^^ acc) (0#i64) nums.val = 0#i64
    · rw [if_pos h0, if_pos (by rw [htotal]; exact h0)]
    · rw [if_neg h0, if_neg (by rw [htotal]; exact h0)]
      -- parities agree since lengths differ by 2
      have hpar : (Slice.len ys).val % 2 = (Slice.len nums).val % 2 := by
        rw [hlenYsVal, hlenNums, hlenYs]; omega
      rw [hpar]
  -- conclude r = s
  have hrs : (ok r : Result Bool) = ok s := hr.symm.trans heq |>.trans hs
  exact Aegis.XorGame.result_ok_inj r s hrs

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
