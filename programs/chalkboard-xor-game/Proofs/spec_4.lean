import Aegis.XorGame.Code.Funs

/-
Proof of `spec_4` (chalkboard-xor-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.XorGame.XorGameHelpers

/-!
Helper lemmas about `Aegis.XorGame.xor_game_loop`.
-/

open Aegis.XorGame Aeneas Aeneas.Std Result

namespace Aegis.XorGame

/-- The XOR of a list of 64-bit integers, defined as a right fold with `^^^`
    starting from `0`. This matches the `xorAll` specification for the game. -/
def sufXor (l : List Std.I64) : Std.I64 :=
  l.foldr (fun x acc => x ^^^ acc) 0#i64

/-- One-step unfolding of the loop. -/
theorem xor_game_loop_step (nums : Slice Std.I64) (total : Std.I64) (i : Usize) :
    xor_game_loop nums total i =
      (xor_game_loop.body nums total i >>= fun r =>
        match r with
        | Aeneas.Std.ControlFlow.cont x =>
            Aeneas.Std.loop (fun p => xor_game_loop.body nums p.1 p.2) x
        | Aeneas.Std.ControlFlow.done x => ok x) := by
  conv_lhs => unfold xor_game_loop Aeneas.Std.loop
  dsimp only
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- One-step increment of a `Usize` index, when the value is small. -/
theorem usize_add_one (i : Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok (⟨i.val + 1, h⟩ : Usize) := by
  have h1 : ((1#usize : Usize)).val = 1 := by decide
  rw [show (i + 1#usize : Result (UScalar UScalarTy.Usize))
      = UScalar.add i (1#usize) from rfl]
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  simp only [UScalar.check_bounds, h1]
  have hlt : decide (i.val + 1 < 2 ^ UScalarTy.Usize.numBits) = true := by
    simp only [decide_eq_true_eq]; exact h
  simp only [hlt, ite_true]
  rfl

/-- In-bounds index of a slice via `index_usize`. -/
theorem index_usize_eq (v : Slice Std.I64) (i : Usize) (h : i.val < v.len.val) :
    v.index_usize i = ok (v[i]) := by
  unfold Aeneas.Std.Slice.index_usize
  have hv : (i:ℕ) < ((v : List Std.I64)).length := by
    have he : ((v : List Std.I64)).length = v.len.val := (Slice.len_val v).symm
    rw [he]; exact h
  have he2 : (v : List Std.I64)[(i:ℕ)]? = some ((v : List Std.I64)[(i:ℕ)]) := by
    rw [getElem?_pos]
  rw [show (v[i]? : Option Std.I64) = (v.val)[(i:ℕ)]? from rfl, he2]
  rfl

/-- The Bitwise XOR step on `I64` in terms of `toNat`, under nonnegativity. -/
theorem i64_xor_toNat (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) :
    (a ^^^ b).toNat = a.toNat ^^^ b.toNat ∧ 0 ≤ (a ^^^ b).val := by
  have iff : ∀ c : Std.I64, 0 ≤ c.val ↔ c.bv.msb = false := by
    intro c
    constructor
    · intro h
      rcases hc : c.bv.msb with _ | _
      · rfl
      · exact absurd h (not_le.mpr (BitVec.toInt_neg_of_msb_true hc))
    · intro h
      show 0 ≤ c.bv.toInt
      exact BitVec.toInt_nonneg_of_msb_false h
  have haM : a.bv.msb = false := (iff a).mp ha
  have hbM : b.bv.msb = false := (iff b).mp hb
  have habM : (a ^^^ b).bv.msb = false := by
    rw [show (a ^^^ b).bv = a.bv ^^^ b.bv from rfl, BitVec.msb_xor, haM, hbM]; rfl
  have key : ∀ c : Std.I64, 0 ≤ c.val → c.toNat = c.bv.toNat := by
    intro c hc
    have hcM := (iff c).mp hc
    have hcoe : ((c.val : ℤ)).toNat = c.bv.toNat := by
      rw [show ((c.val : ℤ)) = c.bv.toInt from rfl, BitVec.toInt_eq_toNat_of_msb hcM]
      exact Int.toNat_natCast c.bv.toNat
    exact hcoe
  have hab : 0 ≤ (a ^^^ b).val := by
    exact (iff _).mpr habM
  refine ⟨?_, hab⟩
  · calc (a ^^^ b).toNat = (a ^^^ b).bv.toNat := key (a ^^^ b) hab
      _ = (a.bv ^^^ b.bv).toNat := by rw [show (a ^^^ b).bv = a.bv ^^^ b.bv from rfl]
      _ = (a.bv).toNat ^^^ (b.bv).toNat := BitVec.toNat_xor a.bv b.bv
      _ = a.toNat ^^^ b.toNat := by rw [← key a ha, ← key b hb]

/-- Bitwise XOR on `I64` is associative. -/
theorem i64_xor_assoc (a b c : Std.I64) :
    (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply congrArg (fun bv => (@IScalar.mk _ bv))
  show (a.bv ^^^ b.bv) ^^^ c.bv = a.bv ^^^ (b.bv ^^^ c.bv)
  exact BitVec.xor_assoc _ _ _

/-- Bitwise XOR on `I64` with zero on the left is identity. -/
theorem i64_xor_zero (a : Std.I64) : (0#i64) ^^^ a = a := by
  apply congrArg (fun bv => (@IScalar.mk _ bv))
  show (0 : BitVec 64) ^^^ a.bv = a.bv
  exact BitVec.zero_xor

/-- Bitwise XOR on `I64` with zero on the right is identity. -/
theorem i64_xor_zero_right (a : Std.I64) : a ^^^ (0#i64) = a := by
  apply congrArg (fun bv => (@IScalar.mk _ bv))
  show a.bv ^^^ (0 : BitVec 64) = a.bv
  exact BitVec.xor_zero

/-- The main loop specification: after starting from index `i`, the loop computes
    the XOR of `total` with all elements from index `i` onward. -/
theorem loop_spec (nums : Slice Std.I64) (total : Std.I64) (i : Usize)
    (h : i.val ≤ nums.len.val) (hbig : nums.len.val < 2 ^ 63) :
    xor_game_loop nums total i = ok (total ^^^ sufXor (nums.val.drop i.val)) := by
  -- strong induction on the number of remaining indices
  obtain ⟨n, hn⟩ : ∃ n, nums.len.val = i.val + n := ⟨nums.len.val - i.val, by omega⟩
  clear h
  induction n using Nat.strong_induction_on generalizing i total with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · -- i.val = len.val: loop terminates
      subst hn0
      have heq : nums.len.val = i.val := by omega
      have hinot : ¬ (i < Slice.len nums) := by
        intro hc
        have hh : (i : ℕ) < (Slice.len nums : ℕ) := Iff.mp (UScalar.lt_equiv i (Slice.len nums)) hc
        omega
      rw [xor_game_loop_step]
      have hbody : xor_game_loop.body nums total i = ok (ControlFlow.done total) := by
        unfold xor_game_loop.body
        rw [if_neg hinot]
      rw [hbody]
      have hlen : nums.val.length = i.val := by
        have hv : ((nums : List Std.I64)).length = nums.len.val := (Slice.len_val nums).symm
        omega
      have hd : nums.val.drop i.val = [] := by
        apply List.drop_of_length_le
        omega
      rw [hd]
      simp only [bind_tc_ok, sufXor, List.foldr_nil]
      rw [i64_xor_zero_right]
    · -- i.val < len.val: one iteration
      have hil : i.val < nums.len.val := by omega
      have hi : i < Slice.len nums := by
        simp only [LT.lt, UScalar.lt_equiv]; exact hil
      have hbound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have hlen : nums.len.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax (Slice.len nums)
        omega
      rw [xor_game_loop_step]
      have hbody : xor_game_loop.body nums total i
          = ok (ControlFlow.cont (total ^^^ nums[i], (⟨i.val + 1, hbound⟩ : Usize))) := by
        unfold xor_game_loop.body
        rw [if_pos hi]
        rw [index_usize_eq nums i hil]
        rw [show (i + 1#usize : Result Usize) = ok (⟨i.val + 1, hbound⟩ : Usize) from
          usize_add_one i hbound]
        show (ok nums[i] >>= fun i2 =>
              (lift (total ^^^ i2) >>= fun total1 =>
                (ok (⟨i.val + 1, hbound⟩ : Usize) >>= fun i3 =>
                  ok (ControlFlow.cont (total1, i3))))) = _
        simp only [bind_tc_ok, lift]
      rw [hbody]
      simp only [bind_tc_ok]
      -- recursive call
      have hival : ((⟨i.val + 1, hbound⟩ : Usize)).val = i.val + 1 := rfl
      have hrec := ih (n - 1) (by omega) (total ^^^ nums[i]) (⟨i.val + 1, hbound⟩ : Usize)
        (by rw [hival]; omega)
      rw [show (nums.val.drop (⟨i.val + 1, hbound⟩ : Usize).val)
            = nums.val.drop (i.val + 1) from rfl] at hrec
      show xor_game_loop nums (total ^^^ nums[i]) (⟨i.val + 1, hbound⟩ : Usize)
          = ok (total ^^^ sufXor (nums.val.drop i.val))
      rw [hrec]
      -- reassociate XOR
      have hdrop : nums.val.drop i.val = nums[i]'hil :: nums.val.drop (i.val + 1) := by
        have hle : i.val < nums.val.length := by
          have hv : ((nums : List Std.I64)).length = nums.len.val := (Slice.len_val nums).symm
          omega
        have := List.drop_eq_getElem_cons (l := nums.val) (i := i.val) hle
        exact this
      rw [hdrop]
      show ok ((total ^^^ nums[i]) ^^^ sufXor (nums.val.drop (i.val + 1)))
        = ok (total ^^^ sufXor ((nums[i]'hil :: nums.val.drop (i.val + 1))))
      rw [show sufXor (nums[i]'hil :: nums.val.drop (i.val + 1))
            = nums[i]'hil ^^^ sufXor (nums.val.drop (i.val + 1)) from rfl]
      rw [i64_xor_assoc]

/-- If every element of `l` is nonnegative, then `sufXor l` is nonnegative and
    its `toNat` matches the natural-number XOR fold `xorAll`. -/
theorem sufXor_spec (l : List Std.I64) (hl : ∀ x ∈ l, 0 ≤ x.val) :
    0 ≤ (sufXor l).val ∧ (sufXor l).toNat = l.foldr (fun x acc => x.val.toNat ^^^ acc) 0 := by
  induction l with
  | nil => constructor <;> simp [sufXor]
  | cons x xs ih =>
    obtain ⟨hnonneg, htoNat⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have hx : 0 ≤ x.val := hl x (List.mem_cons_self)
    obtain ⟨hstep, hstepnn⟩ := i64_xor_toNat x (sufXor xs) hx hnonneg
    constructor
    · exact hstepnn
    · show (x ^^^ sufXor xs).toNat = _
      rw [hstep, htoNat]
      rfl

/-- Under the nonnegativity hypothesis, `sufXor l = 0#i64` iff the natural-number
    XOR fold is zero. -/
theorem sufXor_eq_zero_iff (l : List Std.I64) (hl : ∀ x ∈ l, 0 ≤ x.val) :
    sufXor l = 0#i64 ↔ l.foldr (fun x acc => x.val.toNat ^^^ acc) 0 = 0 := by
  obtain ⟨hnonneg, htoNat⟩ := sufXor_spec l hl
  have hzero : (0#i64).val = 0 := rfl
  constructor
  · intro h
    have htn : (sufXor l).toNat = 0 := by rw [h]; rfl
    rw [htoNat] at htn
    exact htn
  · intro h
    have htn : (sufXor l).toNat = 0 := by rw [htoNat]; exact h
    have hval : (sufXor l).val = 0 := by
      have h := Int.toNat_of_nonneg hnonneg
      have hlink : (sufXor l).toNat = (↑(sufXor l) : ℤ).toNat := rfl
      rw [hlink] at htn
      rw [← h, htn]; rfl
    have hzeroS : (sufXor l).val = (0#i64).val := by rw [hzero]; exact hval
    exact IScalar.val_eq_imp _ _ hzeroS

theorem usize_mod_two_eq_one (n : Usize) (h : n.val % 2 = 1) :
    (n % 2#usize : Result Usize) = ok (1#usize) := by
  have hbd : n.val % 2 < 2 ^ UScalarTy.Usize.numBits := by
    have hn := UScalar.hmax n
    omega
  show (do let r := n.val % 2; ok (⟨r, hbd⟩ : Usize) : Result Usize) = ok 1#usize
  show (ok (⟨n.val % 2, hbd⟩ : Usize) : Result Usize) = ok 1#usize
  congr 1
  apply UScalar.val_eq_imp_iff.mpr
  show n.val % 2 = (1#usize).val
  rw [show ((1#usize : Usize)).val = 1 from by decide]
  exact h

end Aegis.XorGame

end -- Aegis.XorGame.XorGameHelpers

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
  -- nonnegativity of every element of `nums.val`
  have hmem : ∀ x ∈ nums.val, 0 ≤ x.val := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
    have hiv : i < (Slice.len nums).val := by
      have hv : ((nums : List Std.I64)).length = nums.len.val := (Slice.len_val nums).symm
      omega
    subst hix
    exact (hval i hiv).1
  -- bounds on the length
  have hbig : nums.len.val < 2 ^ 63 := by
    have := hlen_hi; omega
  -- evaluate the loop
  have hloop := Aegis.XorGame.loop_spec nums 0#i64 0#usize (by simp) hbig
  have hz : ((0#usize : Usize)).val = 0 := by decide
  rw [hz] at hloop
  simp only [List.drop_zero] at hloop
  rw [Aegis.XorGame.i64_xor_zero] at hloop
  -- so the total is `sufXor nums.val`
  set total : Std.I64 := Aegis.XorGame.sufXor nums.val with htot
  -- the game result
  have hgame : Aegis.XorGame.xor_game nums = ok (decide (total = 0#i64)) := by
    have hloop' : Aegis.XorGame.xor_game_loop nums 0#i64 0#usize = ok total := hloop
    have hbind : (ok total >>= fun t =>
            if t = 0#i64 then ok true
            else do let i := Slice.len nums; let i1 ← i % 2#usize; ok (decide (i1 = 0#usize)))
          = (if total = 0#i64 then ok true
            else do let i := Slice.len nums; let i1 ← i % 2#usize; ok (decide (i1 = 0#usize))) :=
      bind_tc_ok _ _
    unfold Aegis.XorGame.xor_game
    rw [hloop']
    calc (ok total >>= fun t =>
            if t = 0#i64 then ok true
            else do let i := Slice.len nums; let i1 ← i % 2#usize; ok (decide (i1 = 0#usize)))
          = (if total = 0#i64 then ok true
            else do let i := Slice.len nums; let i1 ← i % 2#usize; ok (decide (i1 = 0#usize))) :=
            hbind
      _ = ok (decide (total = 0#i64)) := by
            by_cases hc : total = 0#i64
            · rw [if_pos hc, hc]; rfl
            · rw [if_neg hc]
              -- else branch: result is `(len % 2 = 0)` which is false since len is odd
              have hodd2 : (Slice.len nums).val % 2 = 1 := Nat.odd_iff.mp hodd
              have hmod : (((Slice.len nums) % 2#usize : Result Usize)) = ok (1#usize) :=
                Aegis.XorGame.usize_mod_two_eq_one _ hodd2
              simp only []
              rw [hmod]
              have hbind2 : (ok (1#usize) >>= fun i1 => ok (decide (i1 = 0#usize)))
                  = ok (decide ((1#usize : Usize) = 0#usize)) := bind_tc_ok _ _
              have hl : decide ((1#usize : Usize) = 0#usize) = false := by decide
              have hr : decide (total = 0#i64) = false := by
                rw [decide_eq_false_iff_not]; exact hc
              exact hbind2.trans (by rw [hl, hr])
  refine ⟨decide (total = 0#i64), hgame, ?_⟩
  -- iff part
  rw [decide_eq_true_eq]
  rw [show xorAll nums.val = nums.val.foldr (fun x acc => x.val.toNat ^^^ acc) 0 from rfl]
  exact Aegis.XorGame.sufXor_eq_zero_iff nums.val hmem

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
