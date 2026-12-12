import Aegis.XorGame.Code.Funs

/-
Proof of `spec_3` (chalkboard-xor-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.XorGame.xor_game`

LeetCode problem `chalkboard-xor-game`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.XorGame

def xorAll (l : List Std.I64) : ℕ :=
  l.foldr (fun x acc => x.val.toNat ^^^ acc) 0

namespace Dev.XorGame

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.XorGame

/-- Foldr XOR over a list of `Std.I64` (operating in `Std.I64`). -/
def xorListI64 (l : List Std.I64) : Std.I64 :=
  l.foldr (fun x acc => x ^^^ acc) (0#i64)

/-- `val` of an element equals its `BitVec` natural value when nonnegative. -/
theorem val_toNat_eq (a : Std.I64) (ha : 0 ≤ a.val) : a.val.toNat = a.bv.toNat := by
  have hv : a.val = a.bv.toInt := rfl
  have hmsb : a.bv.msb = false := by
    by_contra h
    have : a.bv.msb = true := by simpa using h
    have := BitVec.toInt_neg_of_msb_true this
    rw [← hv] at this
    omega
  rw [hv, ← BitVec.toNat_toInt_of_msb a.bv hmsb]

/-- The `val` of an `Std.I64` xor is the `toInt` of the underlying bitvector xor. -/
theorem val_xor_eq (a b : Std.I64) : (a ^^^ b).val = (a.bv ^^^ b.bv).toInt := by
  show (a ^^^ b).bv.toInt = _
  rw [Aeneas.Std.IScalar.bv_xor]

/-- The identity element for XOR in `Std.I64`. -/
theorem xor_zero_i64 (a : Std.I64) : a ^^^ (0#i64 : Std.I64) = a := by
  apply IScalar.val_eq_imp
  show (a ^^^ (0#i64 : Std.I64)).val = a.val
  rw [val_xor_eq]
  have h0 : (Std.I64.bv (0#i64 : Std.I64)) = (0 : BitVec 64) := rfl
  rw [h0]
  simp

/-- XORing two nonnegative 16-bit values stays nonnegative and its `toNat` is the
  natural-number xor. -/
theorem xor_step (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val)
    (ha16 : a.val < 2 ^ 16) (hb16 : b.val < 2 ^ 16) :
    0 ≤ (a ^^^ b).val ∧ (a ^^^ b).val.toNat = a.val.toNat ^^^ b.val.toNat ∧
      (a ^^^ b).val < 2 ^ 16 := by
  have hba : a.bv.toNat < 2 ^ 16 := by rw [← val_toNat_eq a ha]; omega
  have hbb : b.bv.toNat < 2 ^ 16 := by rw [← val_toNat_eq b hb]; omega
  have hxorlt : (a.bv ^^^ b.bv).toNat < 2 ^ 16 := by
    rw [BitVec.toNat_xor]; exact Nat.xor_lt_two_pow hba hbb
  have hnonneg : 0 ≤ (a ^^^ b).val := by
    rw [val_xor_eq, BitVec.toInt_pos_iff]
    have : (a.bv ^^^ b.bv).toNat < 2 ^ 64 := lt_trans hxorlt (by norm_num)
    omega
  have hmsb : (a.bv ^^^ b.bv).msb = false := by
    by_contra h
    have ht : (a.bv ^^^ b.bv).msb = true := by simpa using h
    have := BitVec.toInt_neg_of_msb_true ht
    rw [← val_xor_eq] at this
    omega
  have htoNatlt : (a ^^^ b).val.toNat < 2 ^ 16 := by
    rw [val_xor_eq, BitVec.toNat_toInt_of_msb _ hmsb, BitVec.toNat_xor]
    exact hxorlt
  have hlt : (a ^^^ b).val < 2 ^ 16 := by omega
  refine ⟨hnonneg, ?_, hlt⟩
  rw [val_xor_eq, BitVec.toNat_toInt_of_msb _ hmsb, BitVec.toNat_xor,
    ← val_toNat_eq a ha, ← val_toNat_eq b hb]

/-- The `loop` combinator unfolds one iteration. -/
theorem loop_unfold {α : Type} {β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (do let r ← body x; match r with
      | cont y => loop body y
      | done y => ok y) := by
  conv_lhs => rw [loop]
  rfl

/-- `Slice.index_usize` succeeds for an in-bounds index. -/
theorem index_usize_eq (nums : Slice Std.I64) (i : Usize) (h : i.val < nums.len.val) :
    nums.index_usize i = ok (nums.val[i.val]'h) := by
  unfold Aeneas.Std.Slice.index_usize
  have key : nums[i]? = some (nums.val[i.val]'h) := by
    show (↑nums : List Std.I64)[i.val]? = some (nums.val[i.val]'h)
    exact List.getElem?_eq_getElem h
  rw [key]

theorem contCont_eq_contCont' (nums : Slice Std.I64) :
    (fun (y : ControlFlow (Std.I64 × Usize) Std.I64) =>
        match y with
          | cont y => loop (fun x => match x with |(a, b) => xor_game_loop.body nums a b) y
          | done z => ok z) =
      (fun (y : ControlFlow (Std.I64 × Usize) Std.I64) =>
        match y with
          | cont (t, j) => xor_game_loop nums t j
          | done z => ok z) := by
  funext y
  cases y with
  | cont p => rfl
  | done z => rfl

/-- Unfolding one iteration of `xor_game_loop`. -/
theorem xor_game_loop_def (nums : Slice Std.I64) (total : Std.I64) (i : Usize) :
    xor_game_loop nums total i =
      (do let r ← xor_game_loop.body nums total i;
          match r with
            | cont (t, j) => xor_game_loop nums t j
            | done y => ok y) := by
  conv_lhs => rw [xor_game_loop]
  rw [loop_unfold]
  refine congrArg (fun d => Std.bind (xor_game_loop.body nums total i) d) ?_
  congr 1
  funext r
  cases r with
  | cont y => rfl
  | done y => rfl

/-- The increment `i + 1#usize` succeeds and yields a `Usize` with value `i.val + 1`,
  provided `i.val + 1` is below the word size (which always holds for small indices). -/
theorem incr_usize (i : Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ u : Usize, (i + 1#usize : Result (Usize)) = ok u ∧ u.val = i.val + 1 := by
  refine ⟨Aeneas.Std.UScalar.ofNatCore (ty := UScalarTy.Usize) (i.val + 1) h, ?_, ?_⟩
  · show Aeneas.Std.UScalar.add i (1#usize) = _
    have hbound : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize (i.val + 1) = true := by
      unfold Aeneas.Std.UScalar.check_bounds
      apply decide_eq_true_eq.mpr
      exact h
    show Aeneas.Std.UScalar.tryMk UScalarTy.Usize (i.val + 1) = _
    unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    rw [dif_pos hbound]
    rfl
  · rfl

/-- One iteration of the loop body, in the in-bounds (cont) case. -/
theorem body_cont (nums : Slice Std.I64) (total : Std.I64) (i : Usize)
    (hiff : i < nums.len) (hlt : i.val < nums.len.val)
    (hu : ∃ u : Usize, (i + 1#usize : Result (Usize)) = ok u ∧ u.val = i.val + 1) :
    xor_game_loop.body nums total i =
      (do let i3 ← i + 1#usize;
          ok (cont (total ^^^ nums.val[i.val]'hlt, i3))) := by
  unfold xor_game_loop.body
  rw [if_pos hiff]
  rw [index_usize_eq nums i hlt]
  unfold lift
  simp

/-- One iteration of the loop body, in the out-of-bounds (done) case. -/
theorem body_done (nums : Slice Std.I64) (total : Std.I64) (i : Usize)
    (hiff : ¬ (i < nums.len)) :
    xor_game_loop.body nums total i = ok (done total) := by
  unfold xor_game_loop.body
  rw [if_neg hiff]

/-- Bitwise XOR is associative on `Std.I64`. -/
theorem xor_assoc (a b c : Std.I64) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply IScalar.val_eq_imp
  show ((a ^^^ b) ^^^ c).val = (a ^^^ (b ^^^ c)).val
  rw [val_xor_eq, val_xor_eq]
  congr 1
  rw [show I64.bv (a ^^^ b) = a.bv ^^^ b.bv from Aeneas.Std.IScalar.bv_xor a b,
    show I64.bv (b ^^^ c) = b.bv ^^^ c.bv from Aeneas.Std.IScalar.bv_xor b c]
  exact BitVec.xor_assoc _ _ _

/-- The suffix XOR computed by `xor_game_loop`, in `Std.I64`. -/
theorem xor_game_loop_eq_aux (nums : Slice Std.I64)
    (hlen : nums.len.val ≤ 1000) :
    ∀ (n : ℕ) (total : Std.I64) (i : Usize), i.val + n = nums.len.val →
      xor_game_loop nums total i = ok (total ^^^ xorListI64 (nums.val.drop i.val)) := by
  intro n
  induction n with
  | zero =>
    intro total i hi
    have hieq : i.val = nums.len.val := by omega
    rw [xor_game_loop_def]
    have hbody : xor_game_loop.body nums total i = ok (done total) := by
      apply body_done
      show ¬ (i < nums.len)
      rw [UScalar.lt_equiv]
      omega
    rw [hbody]
    have hdrop : nums.val.drop i.val = [] := by
      have hlen_eq : nums.val.length = nums.len.val := nums.len_val.symm
      rw [List.drop_eq_nil_of_le (by omega)]
    rw [hdrop]
    simp only [bind_ok, xorListI64, List.foldr_nil]
    rw [xor_zero_i64]
  | succ m ih =>
    intro total i hi
    have hlt : i.val < nums.len.val := by omega
    have hbits : (16 : ℕ) ≤ UScalarTy.Usize.numBits := by
      have hn : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
      have := System.Platform.sixteen_le_numBits
      omega
    have hbound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have h1 : (1000 : ℕ) < 2 ^ 16 := by norm_num
      have h2 : (2 : ℕ) ^ 16 ≤ 2 ^ UScalarTy.Usize.numBits :=
        Nat.pow_le_pow_right (by norm_num) hbits
      omega
    obtain ⟨u₀, hu_eq, hu_val⟩ := incr_usize i hbound
    rw [xor_game_loop_def]
    have hiff : i < nums.len := by show i < nums.len; rw [UScalar.lt_equiv]; omega
    have hbody : xor_game_loop.body nums total i =
        (do let i3 ← i + 1#usize;
            ok (cont (total ^^^ nums.val[i.val]'hlt, i3))) :=
      body_cont nums total i hiff hlt ⟨u₀, hu_eq, hu_val⟩
    rw [hbody]
    rw [hu_eq]
    simp only [bind_ok]
    have hrec : xor_game_loop nums (total ^^^ nums.val[i.val]'hlt) u₀
        = ok ((total ^^^ nums.val[i.val]'hlt) ^^^
              xorListI64 (nums.val.drop u₀.val)) := by
      apply ih
      rw [hu_val]
      omega
    rw [hrec]
    have hdropcons : nums.val.drop i.val = nums.val[i.val]'hlt :: nums.val.drop u₀.val := by
      rw [hu_val]
      have hlen_eq : nums.val.length = nums.len.val := nums.len_val.symm
      exact List.drop_eq_getElem_cons (by omega)
    rw [hdropcons]
    simp only [xorListI64, List.foldr_cons]
    rw [xor_assoc]

/-- If every element of `l` is a nonnegative 16-bit value, the `val` of the
  `I64` foldr XOR equals the natural-number foldr XOR, and stays in range. -/
theorem xorListI64_val (l : List Std.I64)
    (hb : ∀ x ∈ l, 0 ≤ x.val ∧ x.val < 2 ^ 16) :
    (xorListI64 l).val = l.foldr (fun (x : Std.I64) (acc : ℕ) => x.val.toNat ^^^ acc) 0 ∧
      0 ≤ (xorListI64 l).val ∧ (xorListI64 l).val < 2 ^ 16 := by
  induction l with
  | nil =>
    simp only [xorListI64, List.foldr_nil]
    refine ⟨?_, ?_, ?_⟩ <;> decide
  | cons a t ih =>
    have ha : 0 ≤ a.val ∧ a.val < 2 ^ 16 := hb a (by simp)
    have hbt : ∀ x ∈ t, 0 ≤ x.val ∧ x.val < 2 ^ 16 := fun x hx => hb x (by simp [hx])
    obtain ⟨iha, iha0, iha16⟩ := ih hbt
    obtain ⟨hstep0, hstepmid, hstep16⟩ := xor_step a (xorListI64 t) ha.1 iha0 ha.2 iha16
    refine ⟨?_, hstep0, hstep16⟩
    show (a ^^^ xorListI64 t).val = _
    rw [List.foldr_cons]
    have hmid := hstepmid
    rw [iha] at hmid
    rw [← Int.toNat_of_nonneg hstep0, hmid]
    simp

/-- The main loop computes the full suffix XOR from index 0. -/
theorem xor_game_loop_eq (nums : Slice Std.I64) (total : Std.I64) (i : Usize)
    (hlen : nums.len.val ≤ 1000) (hi : i.val ≤ nums.len.val) :
    xor_game_loop nums total i = ok (total ^^^ xorListI64 (nums.val.drop i.val)) :=
  xor_game_loop_eq_aux nums hlen (nums.len.val - i.val) total i (by omega)

end Dev.XorGame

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
  -- The loop starting from index 0 computes `0 ^^^ xorListI64 (drop 0)`.
  have hdrop0 : nums.val.drop (0#usize).val = nums.val := by
    simp
  have hz : (0#usize : Usize).val ≤ (Slice.len nums).val := by
    have : (0#usize : Usize).val = 0 := rfl
    omega
  have hloop := Dev.XorGame.xor_game_loop_eq nums (0#i64) (0#usize) hlen_hi hz
  rw [hdrop0] at hloop
  -- `xor_game` unfolds to the loop followed by a test on `total`.
  unfold Aegis.XorGame.xor_game
  rw [hloop]
  -- the total is `0 ^^^ xorListI64 nums.val`, whose `val` is `xorAll nums.val = 0`.
  have hbnd : ∀ x ∈ nums.val, 0 ≤ x.val ∧ x.val < 2 ^ 16 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact hval i hi
  obtain ⟨hval_eq, _, _⟩ := Dev.XorGame.xorListI64_val nums.val hbnd
  -- `xorAll` is exactly the natural-number foldr appearing in `xorListI64_val`.
  have hzero : (Dev.XorGame.xorListI64 nums.val).val = 0 := by
    rw [hval_eq, ← xorAll]
    exact_mod_cast hxor
  -- so the total equals `0#i64`.
  have hx0 : Dev.XorGame.xorListI64 nums.val = (0#i64 : Std.I64) := by
    apply Aeneas.Std.IScalar.val_eq_imp
    show (Dev.XorGame.xorListI64 nums.val).val = (0#i64 : Std.I64).val
    rw [hzero]; rfl
  rw [hx0, Dev.XorGame.xor_zero_i64]
  refine ⟨true, ?_, rfl⟩
  simp only [bind_ok, if_true]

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
