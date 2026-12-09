import Aegis.XorGame.Code.Funs

/-
Proof of `spec_5` (chalkboard-xor-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.XorGame.XorGameHelpers

open Aeneas Aeneas.Std Result

namespace Aegis.XorGame



/-- The index increment `i + 1#usize` reduces to `ok (i+1)` as a value, as long
    as there is no overflow. -/
theorem usize_add_one (i : Std.Usize) (h : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    ∃ j : UScalar UScalarTy.Usize,
      (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok j ∧ j.val = i.val + 1 := by
  have hb : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have hcmax : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by decide
    have h32 : (32 : ℕ) ≤ UScalarTy.Usize.numBits := by
      show 32 ≤ System.Platform.numBits
      have h := System.Platform.numBits_eq
      cases h with
      | inl h => omega
      | inr h => omega
    have hle : i.val + 1 ≤ 2 ^ 32 - 1 := by rw [hcmax] at h; exact h
    have hpow : (2 : ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
      Nat.pow_le_pow_right (by norm_num) h32
    omega
  refine ⟨UScalar.ofNatCore (i.val + 1) hb, ?_, rfl⟩
  show (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok _
  simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt,
    UScalar.ofNatCore, UScalar.check_bounds]
  have h1 : (1 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by omega
  have hlit : (({ toFin := ⟨1, h1⟩ }#uscalar) : UScalar UScalarTy.Usize).val = 1 := rfl
  have hcond : decide (Add.add (i.val) (({ toFin := ⟨1, h1⟩ }#uscalar) : UScalar UScalarTy.Usize).val
      < 2 ^ UScalarTy.Usize.numBits) = true := by
    rw [hlit]
    exact decide_eq_true_eq.mpr hb
  rw [dif_pos hcond]
  rfl

theorem index_usize_eq (α : Type) (v : Slice α) (i : Usize) (h : i.val < v.len.val) :
    Slice.index_usize v i = ok (v.val[i.val]'h) := by
  unfold Slice.index_usize
  have h' : i.val < (v.val).length := h
  have key : v[i]? = some (v.val[i.val]'h) := List.getElem?_eq_getElem h'
  rw [key]

/-- XOR on `Std.I64` is commutative. -/
theorem i64_xor_comm (a b : Std.I64) : a ^^^ b = b ^^^ a := by
  have : (a ^^^ b).bv = (b ^^^ a).bv := by
    show a.bv ^^^ b.bv = b.bv ^^^ a.bv
    exact BitVec.xor_comm a.bv b.bv
  exact congrArg Aeneas.Std.IScalar.mk this

/-- XOR on `Std.I64` is associative. -/
theorem i64_xor_assoc (a b c : Std.I64) :
    (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  have : ((a ^^^ b) ^^^ c).bv = (a ^^^ (b ^^^ c)).bv := by
    show (a.bv ^^^ b.bv) ^^^ c.bv = a.bv ^^^ (b.bv ^^^ c.bv)
    exact BitVec.xor_assoc a.bv b.bv c.bv
  exact congrArg Aeneas.Std.IScalar.mk this

/-- Folding XOR commutes with pre-combining an extra element. -/
theorem foldr_xor_comm (total v : Std.I64) (rest : List Std.I64) :
    rest.foldr (· ^^^ ·) (total ^^^ v) = v ^^^ rest.foldr (· ^^^ ·) total := by
  induction rest with
  | nil => exact i64_xor_comm total v
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih]
    rw [← i64_xor_assoc, ← i64_xor_assoc, i64_xor_comm x v]

/-- Correctness of the xor loop: starting from `total`, iterating from index `i`
    up to the end of the slice, yields the XOR of `total` with all elements
    `nums[i...]`. -/
theorem xor_game_loop_eq (nums : Slice Std.I64)
    (hlen : (Slice.len nums).val ≤ UScalar.cMax UScalarTy.Usize) :
    ∀ (n : ℕ) (i : Std.Usize) (total : Std.I64),
      (Slice.len nums).val - i.val = n → i.val ≤ (Slice.len nums).val →
      xor_game_loop nums total i =
        ok ((nums.val.drop i.val).foldr (· ^^^ ·) total) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i total hn hle
    show xor_game_loop nums total i = _
    unfold xor_game_loop xor_game_loop.body loop
    by_cases hi : i.val < (Slice.len nums).val
    · -- one iteration
      dsimp only
      have hi' : i < nums.len := hi
      rw [if_pos hi']
      rw [index_usize_eq Std.I64 nums i hi]
      simp only [bind_ok]
      -- bound for the index increment: i.val + 1 ≤ cMax
      have hib : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize := by omega
      obtain ⟨j, hj, hjval⟩ := usize_add_one i hib
      -- reduce the index increment inside the goal
      rw [hj]
      simp only [bind_ok, lift]
      -- now goal: loop f (total^^^val, j) = ok (foldr (drop i.val) total)
      -- apply IH at index j
      have hjle : j.val ≤ (Slice.len nums).val := by omega
      have hjn : (Slice.len nums).val - j.val = n - 1 := by
        rw [hjval]; omega
      have hlt : n - 1 < n := by omega
      have hih := ih (n - 1) hlt j (total ^^^ ((nums.val)[i.val]'hi)) hjn hjle
      -- normalize hih's loop body to match the goal's reduced body
      unfold xor_game_loop xor_game_loop.body at hih
      simp only [bind_ok, lift] at hih
      rw [hih]
      -- convert drop j.val to drop (i.val+1)
      rw [hjval]
      -- foldr identity: drop i.val = val :: drop (i.val+1)
      have hcons : nums.val.drop i.val =
          (nums.val)[i.val]'hi :: nums.val.drop (i.val + 1) := by
        exact List.drop_eq_getElem_cons hi
      rw [hcons]
      simp only [List.foldr_cons]
      rw [foldr_xor_comm]
    · -- termination
      dsimp only
      have hi' : ¬ i < nums.len := hi
      rw [if_neg hi']
      simp only [bind_ok]
      have hdrop : (nums.val).drop i.val = [] := by
        apply List.drop_eq_nil_of_le
        exact not_lt.mp hi
      rw [hdrop]
      rfl

/-- For any `Std.I64`, its integer value equals the natural number value of its
    underlying bit vector (the sign bit is always `0`). -/
theorem i64_val_toNat (a : Std.I64) (h : 0 ≤ a.val) :
    a.val.toNat = a.bv.toNat := by
  have hmsb : a.bv.msb = false := by
    rw [BitVec.msb_eq_toInt]
    have : a.bv.toInt = a.val := rfl
    rw [this]
    simp [not_lt.mpr h]
  have hlt : a.bv.toNat < 2 ^ 64 := BitVec.toNat_lt_twoPow_of_le (le_refl 64)
  have heq : a.bv.toInt.toNat = a.bv.toNat := BitVec.toNat_toInt_of_msb a.bv hmsb
  show a.val.toNat = a.bv.toNat
  rw [show a.val = a.bv.toInt from rfl, heq]

/-- If the natural number value of the bit vector of `a` is below `2^63`, then `a`
    is nonnegative. -/
theorem i64_nonneg_of_toNat_lt (a : Std.I64) (h : a.bv.toNat < 2 ^ 63) :
    0 ≤ a.val := by
  have hcond : 2 * a.bv.toNat < 2 ^ 64 := by omega
  have heq : a.bv.toInt = (a.bv.toNat : ℤ) := BitVec.toInt_eq_toNat_of_lt hcond
  show 0 ≤ a.bv.toInt
  rw [heq]
  positivity

/-- A `Std.I64` is determined by its integer value. -/
theorem i64_ext_val {a b : Std.I64} (h : a.val = b.val) : a = b := by
  have hbv : a.bv.toInt = b.bv.toInt := h
  have hbveq : a.bv = b.bv := BitVec.eq_of_toInt_eq hbv
  exact congrArg Aeneas.Std.IScalar.mk hbveq

/-- A `Std.I64` with zero integer value is zero. -/
theorem i64_val_zero_eq_zero (a : Std.I64) (h : a.val = 0) : a = 0#i64 := by
  apply i64_ext_val
  have hz : (0#i64).val = 0 := rfl
  rw [hz, h]

/-- Folding XOR over a list of nonnegative elements bounded below `2^16`, starting
    from a bounded nonnegative total, stays nonnegative and bounded below `2^16`. -/
theorem foldr_xor_bounds (l : List Std.I64) (total : Std.I64)
    (htotal : 0 ≤ total.val) (htotaln : total.val.toNat < 2 ^ 16)
    (hmem : ∀ x ∈ l, 0 ≤ x.val ∧ x.val.toNat < 2 ^ 16) :
    0 ≤ (l.foldr (· ^^^ ·) total).val ∧ (l.foldr (· ^^^ ·) total).val.toNat < 2 ^ 16 := by
  induction l generalizing total with
  | nil => exact ⟨htotal, htotaln⟩
  | cons x xs ih =>
    have hx : 0 ≤ x.val ∧ x.val.toNat < 2 ^ 16 := hmem x (by simp)
    have hxs : ∀ y ∈ xs, 0 ≤ y.val ∧ y.val.toNat < 2 ^ 16 :=
      fun y hy => hmem y (by simp [hy])
    obtain ⟨hacc_nonneg, haccn⟩ := ih total htotal htotaln hxs
    simp only [List.foldr_cons]
    -- bounds on x and acc as bit vectors
    have hxval : x.val.toNat = x.bv.toNat := i64_val_toNat x hx.1
    have hxlt : x.bv.toNat < 2 ^ 16 := by rw [← hxval]; exact hx.2
    have haccval : (List.foldr (fun a b => a ^^^ b) total xs).val.toNat
        = (List.foldr (fun a b => a ^^^ b) total xs).bv.toNat :=
      i64_val_toNat _ hacc_nonneg
    have hacc_lt : (List.foldr (fun a b => a ^^^ b) total xs).bv.toNat < 2 ^ 16 := by
      rw [← haccval]; exact haccn
    -- the xor result
    have hxorlt : (x ^^^ List.foldr (fun a b => a ^^^ b) total xs).bv.toNat < 2 ^ 16 := by
      show (x.bv ^^^ (List.foldr (fun a b => a ^^^ b) total xs).bv).toNat < 2 ^ 16
      exact Nat.xor_lt_two_pow hxlt hacc_lt
    have hxor_nonneg : 0 ≤ (x ^^^ List.foldr (fun a b => a ^^^ b) total xs).val := by
      apply i64_nonneg_of_toNat_lt
      have hle : (2 : ℕ) ^ 16 ≤ 2 ^ 63 := by norm_num
      have heq : (x ^^^ List.foldr (fun a b => a ^^^ b) total xs).bv.toNat
          = (x.bv ^^^ (List.foldr (fun a b => a ^^^ b) total xs).bv).toNat := rfl
      rw [heq] at hxorlt ⊢
      omega
    refine ⟨hxor_nonneg, ?_⟩
    have hxorval : (x ^^^ List.foldr (fun a b => a ^^^ b) total xs).val.toNat
        = (x ^^^ List.foldr (fun a b => a ^^^ b) total xs).bv.toNat :=
      i64_val_toNat _ hxor_nonneg
    rw [hxorval]; exact hxorlt

/-- The natural-number foldr XOR equals the `.val.toNat` of the `Std.I64` foldr XOR,
    provided all elements are bounded below `2^16`. -/
theorem foldr_xor_val (l : List Std.I64) (total : Std.I64)
    (htotal : 0 ≤ total.val) (htotaln : total.val.toNat < 2 ^ 16)
    (hmem : ∀ x ∈ l, 0 ≤ x.val ∧ x.val.toNat < 2 ^ 16) :
    (l.foldr (· ^^^ ·) total).val.toNat =
      l.foldr (fun x acc => x.val.toNat ^^^ acc) total.val.toNat := by
  induction l generalizing total with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 ≤ x.val ∧ x.val.toNat < 2 ^ 16 := hmem x (by simp)
    have hxs : ∀ y ∈ xs, 0 ≤ y.val ∧ y.val.toNat < 2 ^ 16 :=
      fun y hy => hmem y (by simp [hy])
    -- abbreviate the accumulator
    set acc : Std.I64 := List.foldr (fun a b => a ^^^ b) total xs with hacc
    -- nonnegativity of x and total give bv values < 2^16
    have hxval : x.val.toNat = x.bv.toNat := i64_val_toNat x hx.1
    have hxlt : x.bv.toNat < 2 ^ 16 := by rw [← hxval]; exact hx.2
    -- bounds on acc, from the bounds lemma
    obtain ⟨hacc_nonneg, haccn⟩ :=
      foldr_xor_bounds xs total htotal htotaln hxs
    -- the xor result has small natural value
    have hxorlt : (x ^^^ acc).bv.toNat < 2 ^ 16 := by
      show (x.bv ^^^ acc.bv).toNat < 2 ^ 16
      exact Nat.xor_lt_two_pow hxlt (by
        have : acc.bv.toNat = acc.val.toNat := (i64_val_toNat acc hacc_nonneg).symm
        rw [this]; exact haccn)
    have hxorlt63 : (x ^^^ acc).bv.toNat < 2 ^ 63 := by
      have : (2 : ℕ) ^ 16 ≤ 2 ^ 63 := by norm_num
      omega
    have hxor_nonneg : 0 ≤ (x ^^^ acc).val :=
      i64_nonneg_of_toNat_lt (x ^^^ acc) hxorlt63
    -- key: toNat of xor equals xor of toNats, for arbitrary second argument
    have key : (x ^^^ acc).val.toNat = x.val.toNat ^^^ acc.val.toNat := by
      have e1 : (x ^^^ acc).val.toNat = (x ^^^ acc).bv.toNat :=
        i64_val_toNat (x ^^^ acc) hxor_nonneg
      have e2 : (x ^^^ acc).bv.toNat = (x.bv ^^^ acc.bv).toNat := rfl
      have e3 : (x.bv ^^^ acc.bv).toNat = x.bv.toNat ^^^ acc.bv.toNat :=
        BitVec.toNat_xor x.bv acc.bv
      rw [e1, e2, e3, ← i64_val_toNat x hx.1, ← i64_val_toNat acc hacc_nonneg]
    -- rewrite goal: foldr (x::xs) total = x ^^^ acc, and the nat foldr
    simp only [List.foldr_cons, ← hacc]
    rw [key, ih total htotal htotaln hxs]

/-- The UScalar modulo in the `Result` monad reduces to `ok` of the nat modulo,
    when the divisor is nonzero. -/
theorem usize_mod_reduce (a b : UScalar UScalarTy.Usize) (hb : b.val ≠ 0) :
    (a % b : Result (UScalar UScalarTy.Usize)) = ok ⟨a.val % b.val, by
      have ha : a.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax a
      have h1 : a.val % b.val ≤ a.val := Nat.mod_le _ _
      omega⟩ := by
  show (a % b : Result (UScalar UScalarTy.Usize)) = _
  rw [show (a % b) = UScalar.rem a b from rfl, UScalar.rem]
  have hcond : ((b.val : ℕ) != 0) = true := by simp [hb]
  rw [if_pos hcond]
  rfl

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
  intro r hgame hrfalse
  -- bound on length (≤ cMax of usize)
  have hlen_cmax : (Slice.len nums).val ≤ UScalar.cMax UScalarTy.Usize := by
    have hcmax : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by decide
    rw [hcmax]
    omega
  -- evaluate the loop
  have hloop := Aegis.XorGame.xor_game_loop_eq nums hlen_cmax
    (Slice.len nums).val 0#usize 0#i64 (by simp) (by simp)
  -- drop 0 = whole list
  have hidx0 : (0#usize).val = 0 := rfl
  have hdrop0 : nums.val.drop ((0#usize).val) = nums.val := by
    rw [hidx0]; simp
  rw [hdrop0] at hloop
  -- compute xor_game
  have hgame_eq : Aegis.XorGame.xor_game nums =
      ok (if (List.foldr (· ^^^ ·) (0#i64) nums.val) = 0#i64 then true
        else ((Slice.len nums).val % 2 = 0)) := by
    unfold Aegis.XorGame.xor_game
    rw [hloop]
    simp only [bind_ok]
    split_ifs with hc
    · rfl
    · rw [Aegis.XorGame.usize_mod_reduce _ _ (by decide)]
      simp only [bind_ok]
      congr 1
      rw [decide_eq_decide]
      constructor
      · intro h
        exact congrArg UScalar.val h
      · intro h
        congr 1
        exact BitVec.eq_of_toNat_eq h
  -- let total be the foldr result
  set total : Std.I64 := List.foldr (· ^^^ ·) (0#i64) nums.val with htotal_def
  rw [hgame_eq] at hgame
  -- extract the boolean equality
  have hbeq : r = (if total = 0#i64 then true else ((Slice.len nums).val % 2 = 0)) := by
    exact ((Result.ok.injEq).mp hgame).symm
  by_cases hzero : total = 0#i64
  · -- then result is true, contradicting r = false
    rw [if_pos hzero] at hbeq
    rw [hbeq] at hrfalse
    exact absurd hrfalse (by decide)
  · -- else branch
    rw [if_neg hzero] at hbeq
    rw [hbeq] at hrfalse
    -- r = (len % 2 = 0); r = false means len % 2 ≠ 0
    have hmod : ¬ ((Slice.len nums).val % 2 = 0) := by
      simpa using hrfalse
    have hodd : Odd (Slice.len nums).val := by
      rcases Nat.even_or_odd (Slice.len nums).val with he | ho
      · exact absurd he.two_dvd (by
          intro hdvd
          exact hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd))
      · exact ho
    refine ⟨hodd, ?_⟩
    -- bounds: all elements nonneg and < 2^16
    have hmem : ∀ x ∈ nums.val, 0 ≤ x.val ∧ x.val.toNat < 2 ^ 16 := by
      intro x hx
      obtain ⟨idx, hidx, hxeq⟩ := List.getElem_of_mem hx
      subst hxeq
      have hv := hval idx hidx
      refine ⟨hv.1, ?_⟩
      have := hv.2
      omega
    -- total.val.toNat = xorAll nums.val
    have hval_eq : total.val.toNat = xorAll nums.val := by
      have hb := Aegis.XorGame.foldr_xor_val nums.val 0#i64 (by simp) (by simp) hmem
      rw [htotal_def, hb]
      simp [xorAll]
    intro hxor0
    rw [hxor0] at hval_eq
    have htn : total.val.toNat = 0 := hval_eq
    have hnonneg : 0 ≤ total.val :=
      (Aegis.XorGame.foldr_xor_bounds nums.val 0#i64 (by simp) (by simp) hmem).1
    have hval0 : total.val = 0 := by omega
    exact hzero (Aegis.XorGame.i64_val_zero_eq_zero total hval0)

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
