import Aegis.XorGame.Code.Funs

/-
Proof of `spec_6` (chalkboard-xor-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.XorGame.xor_game`

LeetCode problem `chalkboard-xor-game`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

theorem lift_eq (x : Std.I64) : (lift x : Result Std.I64) = ok x := rfl

namespace Aegis.XorGameDev

/-- The fixpoint characterization of the Aeneas `Std.loop`. -/
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      Aeneas.Std.bind (body x) (fun r =>
        match r with
        | cont y => Aeneas.Std.loop body y
        | done y => (ok y : Result β)) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- Successor value in the Result monad for UScalar. -/
theorem usucc_eq (i : Std.Usize) (hlt : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits) :
    (i + 1#usize : Result (Std.UScalar Std.UScalarTy.Usize)) = ok ⟨i.val + 1, hlt⟩ := by
  have hb : (1 : ℕ) < 2 ^ Std.UScalarTy.Usize.numBits := by
    have hpos : 0 < Std.UScalarTy.Usize.numBits := System.Platform.numBits_pos
    calc (1 : ℕ) < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hpos
  unfold instHAddUScalarResult
  simp only [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt]
  rw [dif_pos (by unfold UScalar.check_bounds; exact decide_eq_true_eq.mpr hlt)]
  rfl

/-- The suffix XOR starting at index `i` of list `l`. -/
def suffixXor (l : List Std.I64) (i : ℕ) : Std.I64 :=
  (l.drop i).foldr (fun x acc => x ^^^ acc) (0#i64)

open Aegis.XorGame in
/-- The body of `xor_game_loop`, reduced for an in-bounds index. -/
theorem body_lt (nums : Slice Std.I64) (total : Std.I64) (i : Std.Usize)
    (h : i.val < (Slice.len nums).val)
    (hlt : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits) :
    xor_game_loop.body nums total i =
      ok (cont ((total ^^^ nums.val[i.val]'h, ⟨i.val + 1, hlt⟩) : Std.I64 × Std.Usize)) := by
  unfold xor_game_loop.body
  rw [if_pos (by exact_mod_cast h)]
  have key : nums[i]? = some (nums.val[i.val]'h) := by
    show (nums.val)[i.val]? = some (nums.val[i.val]'h)
    exact List.getElem?_eq_getElem h
  simp only [Slice.index_usize, key, usucc_eq i hlt, lift_eq, bind_ok]

/-- XOR-ing with the zero element leaves an `I64` unchanged. -/
theorem xor_zero_eq (x : Std.I64) : x ^^^ (0#i64) = x := by
  have hbv : ∀ y : Std.I64, y.bv = 0 → x ^^^ y = x := by
    intro y hy
    show @Aeneas.Std.IScalar.mk Std.IScalarTy.I64 (x.bv ^^^ y.bv) = x
    rw [hy]
    apply congrArg
    exact BitVec.xor_zero
  exact hbv (0#i64) rfl

/-- XOR is commutative on `Std.I64`. -/
theorem xor_comm_i64 (a b : Std.I64) : a ^^^ b = b ^^^ a := by
  show @Aeneas.Std.IScalar.mk Std.IScalarTy.I64 (a.bv ^^^ b.bv)
      = @Aeneas.Std.IScalar.mk Std.IScalarTy.I64 (b.bv ^^^ a.bv)
  apply congrArg
  exact BitVec.xor_comm a.bv b.bv

/-- XOR-ing with the zero element on the left leaves an `I64` unchanged. -/
theorem zero_xor_eq (x : Std.I64) : (0#i64) ^^^ x = x := by
  rw [xor_comm_i64, xor_zero_eq]

/-- Past the end of the list the suffix XOR is zero. -/
theorem suffixXor_eq_zero (l : List Std.I64) (n : ℕ) (hn : l.length ≤ n) :
    suffixXor l n = (0#i64) := by
  unfold suffixXor
  rw [List.drop_eq_nil_of_le hn]
  rfl

/-- Head recursion for the suffix XOR. -/
theorem suffixXor_cons (l : List Std.I64) (i : ℕ) (h : i < l.length) :
    suffixXor l i = l[i]'h ^^^ suffixXor l (i + 1) := by
  unfold suffixXor
  have hd : l.drop i = l[i]'h :: l.drop (i + 1) := List.drop_eq_getElem_cons h
  rw [hd]
  simp only [List.foldr_cons]

/-- XOR is associative on `Std.I64`. -/
theorem xor_assoc_i64 (a b c : Std.I64) :
    (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  show @Aeneas.Std.IScalar.mk Std.IScalarTy.I64 _ = @Aeneas.Std.IScalar.mk Std.IScalarTy.I64 _
  unfold Aeneas.Std.instHXorIScalar Aeneas.Std.IScalar.xor
  apply congrArg
  exact BitVec.xor_assoc a.bv b.bv c.bv

open Aegis.XorGame in
/-- Characterization of `xor_game_loop`: it XORs the suffix `nums.val[i..]` into `total`. -/
theorem xor_game_loop_eq (nums : Slice Std.I64) (total : Std.I64) (i : Std.Usize)
    (hi : i.val ≤ (Slice.len nums).val) (hlen_hi : (Slice.len nums).val ≤ 1000) :
    xor_game_loop nums total i =
      ok (total ^^^ suffixXor nums.val i.val) := by
  -- strong induction on the remaining number of iterations
  induction m : (Slice.len nums).val - i.val using Nat.strong_induction_on
    generalizing total i with
  | _ k ih =>
    by_cases hlt : i.val < (Slice.len nums).val
    · -- in bounds: one iteration then recurse
      have hbound : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
        have hlb : 32 ≤ Std.UScalarTy.Usize.numBits := System.Platform.le_numBits
        have hle : i.val + 1 ≤ (Slice.len nums).val := Nat.succ_le_of_lt hlt
        have h1000 : i.val + 1 ≤ 1000 := le_trans hle hlen_hi
        calc i.val + 1 ≤ 1000 := h1000
          _ < 2 ^ 32 := by norm_num
          _ ≤ 2 ^ Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hlb
      -- body reduces to one iteration
      have hbody := body_lt nums total i hlt hbound
      unfold xor_game_loop
      rw [loop_unfold]
      -- the body returns ok (cont (...))
      have hidx : (⟨i.val + 1, hbound⟩ : Std.Usize).val = i.val + 1 := rfl
      dsimp only
      rw [hbody, bind_ok]
      dsimp only
      -- recurse via IH on the new index
      have hsmall : (Slice.len nums).val - (⟨i.val + 1, hbound⟩ : Std.Usize).val < k := by
        rw [hidx]; omega
      have ihc := ih ((Slice.len nums).val - (⟨i.val + 1, hbound⟩ : Std.Usize).val) hsmall
        (total ^^^ nums.val[i.val]'hlt) ⟨i.val + 1, hbound⟩ (by omega) rfl
      show xor_game_loop nums (total ^^^ nums.val[i.val]'hlt) ⟨i.val + 1, hbound⟩ = _
      rw [ihc]
      -- now prove the XOR associativity rearrangement
      have hcons := suffixXor_cons nums.val i.val hlt
      rw [hcons, xor_assoc_i64, hidx]
    · -- at or past the end: loop terminates
      have heq : i.val = (Slice.len nums).val := le_antisymm hi (by omega)
      have hbody : xor_game_loop.body nums total i = ok (done total) := by
        unfold xor_game_loop.body
        rw [if_neg (by exact not_lt.mpr (by exact_mod_cast le_of_eq heq.symm))]
      unfold xor_game_loop
      rw [loop_unfold]
      dsimp only
      rw [hbody, bind_ok]
      have hz : suffixXor nums.val i.val = (0#i64) :=
        suffixXor_eq_zero nums.val i.val (by rw [heq]; rfl)
      rw [hz, xor_zero_eq]

end Aegis.XorGameDev

namespace AegisSpec.XorGame

def xorAll (l : List Std.I64) : ℕ :=
  l.foldr (fun x acc => x.val.toNat ^^^ acc) 0

/-- The underlying BitVec of an I64 XOR is the XOR of the underlying BitVecs. -/
theorem bv_xor_i64 (a b : Std.I64) :
    (a ^^^ b).bv = a.bv ^^^ b.bv := rfl

/-- A nonnegative `I64` has its sign bit clear. -/
theorem msb_false_of_sle {a : Std.I64} (ha : BitVec.sle (0 : BitVec 64) a.bv) :
    a.bv.msb = false := by
  have ha' : BitVec.toInt (0 : BitVec 64) ≤ a.bv.toInt := BitVec.sle_iff_toInt_le.mp ha
  have hneg : ¬ (a.bv.toInt < 0) := by simpa using ha'
  simp only [BitVec.msb_eq_toInt, hneg, decide_false]

/-- The sign bit of a nonnegative I64 stays zero after XOR-ing with another. -/
theorem sle_xor {a b : Std.I64} (ha : BitVec.sle (0 : BitVec 64) a.bv)
    (hb : BitVec.sle (0 : BitVec 64) b.bv) :
    BitVec.sle (0 : BitVec 64) (a ^^^ b).bv := by
  rw [BitVec.sle_iff_toInt_le]
  have hma := msb_false_of_sle ha
  have hmb := msb_false_of_sle hb
  have hmsb : (a ^^^ b).bv.msb = false := by
    rw [bv_xor_i64, BitVec.msb_xor, hma, hmb]; rfl
  have hnn := BitVec.toInt_nonneg_of_msb_false hmsb
  simpa using hnn

/-- The foldr-XOR of a list of nonnegative `I64`s is nonnegative. -/
theorem foldr_xor_sle (l : List Std.I64)
    (h : ∀ x ∈ l, BitVec.sle (0 : BitVec 64) x.bv) :
    BitVec.sle (0 : BitVec 64) (l.foldr (fun x acc => x ^^^ acc) (0#i64)).bv := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    have ha : BitVec.sle (0 : BitVec 64) a.bv := h a (by simp)
    have ht : ∀ x ∈ t, BitVec.sle (0 : BitVec 64) x.bv := fun x hx => h x (by simp [hx])
    exact sle_xor ha (ih ht)

/-- Converting the I64 foldr-XOR to a natural number gives the ℕ foldr-XOR,
    for a list of nonnegative integers. -/
theorem toNat_foldr_xor (l : List Std.I64)
    (h : ∀ x ∈ l, BitVec.sle (0 : BitVec 64) x.bv) :
    (l.foldr (fun x acc => x ^^^ acc) (0#i64)).val.toNat
      = l.foldr (fun x acc => x.val.toNat ^^^ acc) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons]
    have ha : BitVec.sle (0 : BitVec 64) a.bv := h a (by simp)
    have ht : ∀ x ∈ t, BitVec.sle (0 : BitVec 64) x.bv := fun x hx => h x (by simp [hx])
    have hacc : BitVec.sle (0 : BitVec 64) (t.foldr (fun x acc => x ^^^ acc) (0#i64)).bv :=
      foldr_xor_sle t ht
    have hres : BitVec.sle (0 : BitVec 64) ((a ^^^ t.foldr (fun x acc => x ^^^ acc) (0#i64)).bv) :=
      sle_xor ha hacc
    show (((a ^^^ t.foldr (fun x acc => x ^^^ acc) (0#i64)) : Std.I64).bv.toInt).toNat = _
    rw [BitVec.toNat_toInt_of_sle hres, bv_xor_i64, BitVec.toNat_xor]
    show a.bv.toNat ^^^ (t.foldr (fun x acc => x ^^^ acc) (0#i64)).bv.toNat = _
    rw [show a.val.toNat = a.bv.toNat from BitVec.toNat_toInt_of_sle ha,
      ← BitVec.toNat_toInt_of_sle hacc]
    exact congrArg (fun z => a.bv.toNat ^^^ z) (ih ht)

/-- Converting the suffix XOR (starting at `i`) to a natural number gives the
    ℕ foldr-XOR of the dropped list. -/
theorem toNat_suffixXor (l : List Std.I64) (i : ℕ)
    (h : ∀ x ∈ l.drop i, BitVec.sle (0 : BitVec 64) x.bv) :
    (Aegis.XorGameDev.suffixXor l i).val.toNat = xorAll (l.drop i) := by
  unfold Aegis.XorGameDev.suffixXor xorAll
  exact toNat_foldr_xor _ h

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

/-- Monadic mod of UScalar in the Result monad, for a nonzero divisor. -/
theorem uscalar_mod_result (a b : Std.Usize) (hb : b.val ≠ 0)
    (h : a.val % b.val < 2 ^ Std.UScalarTy.Usize.numBits) :
    (a % b : Result (Std.UScalar Std.UScalarTy.Usize))
      = ok ⟨a.val % b.val, h⟩ := by
  show (a.rem b : Result (Std.UScalar Std.UScalarTy.Usize)) = _
  unfold Aeneas.Std.UScalar.rem
  rw [if_pos (by show ((b.val != 0 : Bool)) = true; simp [hb])]
  congr 1

/-- A UScalar built from a value `< 2^numBits` equals zero iff that value is zero. -/
theorem uscalar_eq_zero_iff (v : ℕ) (hv : v < 2 ^ Std.UScalarTy.Usize.numBits) :
    (⟨v, hv⟩ : Std.UScalar Std.UScalarTy.Usize) = (0#usize : Std.UScalar Std.UScalarTy.Usize)
      ↔ v = 0 := by
  have hzero : (0#usize : Std.UScalar Std.UScalarTy.Usize) = ⟨0, by positivity⟩ := by
    exact rfl
  have hval_lhs : (⟨v, hv⟩ : Std.UScalar Std.UScalarTy.Usize).val = v := rfl
  constructor
  · intro he
    have := congrArg Std.UScalar.val he
    rw [hval_lhs] at this
    simpa using this
  · intro he
    subst he
    rw [hzero]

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
  -- nonnegativity of all elements, needed for the foldr lemmas
  have hnn : ∀ x ∈ nums.val, BitVec.sle (0 : BitVec 64) x.bv := by
    intro x hx
    rw [BitVec.sle_iff_toInt_le]
    obtain ⟨i, hi, hxeq⟩ := List.mem_iff_getElem.mp hx
    have := hval i hi
    rw [hxeq] at this
    simpa using this.1
  -- the loop starting at index 0 XORs the whole list into total
  have hloop := Aegis.XorGameDev.xor_game_loop_eq nums 0#i64 0#usize
    (by simp) hlen_hi
  -- total value: 0 ^^^ suffixXor = suffixXor
  have hzx : (0#i64) ^^^ Aegis.XorGameDev.suffixXor nums.val 0
      = Aegis.XorGameDev.suffixXor nums.val 0 :=
    Aegis.XorGameDev.zero_xor_eq _
  -- suffixXor at index 0 is nonzero because xorAll ≠ 0
  have hsuf_ne : Aegis.XorGameDev.suffixXor nums.val 0 ≠ (0#i64) := by
    intro hzero
    apply hxor
    have htn : (Aegis.XorGameDev.suffixXor nums.val 0).val.toNat = xorAll nums.val := by
      rw [toNat_suffixXor nums.val 0 (fun x hx => hnn x (by simpa using hx))]
      rw [List.drop_zero]
    rw [hzero] at htn
    simpa using htn.symm
  -- compute xor_game; the loop body reduces to `decide (len % 2 = 0)` on ℕ
  refine ⟨decide (((Slice.len nums).val % 2 = 0)), ?_, ?_⟩
  · show Aegis.XorGame.xor_game nums = ok (decide (((Slice.len nums).val % 2 = 0)))
    unfold Aegis.XorGame.xor_game
    rw [hloop, bind_ok]
    show (if (0#i64) ^^^ Aegis.XorGameDev.suffixXor nums.val ((0#usize).val) = 0#i64
        then ok true else _) = _
    rw [show ((0#usize : Std.Usize).val) = 0 from rfl]
    rw [if_neg (fun h => hsuf_ne (hzx ▸ h))]
    have hlb : 32 ≤ Std.UScalarTy.Usize.numBits := System.Platform.le_numBits
    have hb2 : (2#usize : Std.Usize).val ≠ 0 := by decide
    have hbound : (nums.len).val % (2#usize : Std.Usize).val
        < 2 ^ Std.UScalarTy.Usize.numBits :=
      lt_of_lt_of_le (Nat.mod_lt _ (by norm_num))
        (show (2 : ℕ) ≤ 2 ^ Std.UScalarTy.Usize.numBits by
          calc (2 : ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ Std.UScalarTy.Usize.numBits :=
                Nat.pow_le_pow_right (by norm_num) (by omega))
    have hmod := uscalar_mod_result nums.len (2#usize) hb2 hbound
    show (do let i1 ← nums.len % 2#usize; ok (decide (i1 = 0#usize))) = _
    rw [hmod]
    have hval2 : ((2#usize : Std.Usize).val) = 2 := by decide
    show Std.bind (ok (⟨nums.len.val % (2#usize).val, hbound⟩ : Std.UScalar Std.UScalarTy.Usize))
        (fun i1 => ok (decide (i1 = 0#usize))) = ok (decide (nums.len.val % 2 = 0))
    rw [bind_ok]
    congr 1
    apply decide_eq_decide.mpr
    exact uscalar_eq_zero_iff _ hbound
  · constructor
    · intro h
      have hmod : (Slice.len nums).val % 2 = 0 := by simpa using h
      exact Nat.even_iff.mpr hmod
    · intro h
      have hmod : (Slice.len nums).val % 2 = 0 := Nat.even_iff.mp h
      simpa using hmod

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
