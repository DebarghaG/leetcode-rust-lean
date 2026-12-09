import Aegis.IsGood.Code.Funs

/-
Proof of `spec_3` (check-if-array-is-good).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsGood.Code.Spec3Helper

open Aeneas Aeneas.Std Result

namespace Aegis.IsGood

/-- The integer value of `UScalar.hcast I64 x` for a small natural `x` is `x` itself. -/
theorem hcast_val_eq (nums : Slice Std.I64)
    (h2 : nums.val.length < 9223372036854775808) :
    ((UScalar.hcast IScalarTy.I64 nums.len : IScalar IScalarTy.I64) : ℤ)
      = (nums.val.length : ℤ) := by
  simp only [UScalar.hcast_val_eq, Usize.ofNatCore_val_eq, IScalarTy.I64_numBits_eq, Nat.reducePow]
  rw [Int.bmod_eq_emod_of_lt, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (by omega : nums.val.length < 18446744073709551616))]
  push_cast
  omega

/-- The Result-monad addition `m + 1#i64` either overflows or yields some value `v`;
    if it does not overflow then `v = m + 1`. -/
theorem add_one_reduce (m : I64) :
    (m + 1#i64 : Result (IScalar IScalarTy.I64)) = fail Error.integerOverflow
      ∨ (∃ v : IScalar IScalarTy.I64,
          (m + 1#i64 : Result (IScalar IScalarTy.I64)) = ok v ∧ (v : ℤ) = (m : ℤ) + 1) := by
  unfold Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalar.add
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  simp only [IScalar.check_bounds, IScalarTy.I64_numBits_eq]
  by_cases hb : decide (-(2 : ℤ) ^ (63 : ℕ) ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 < (2 : ℤ) ^ (63 : ℕ)) = true
  · right
    have hcond : decide (-(2 : ℤ) ^ (64 - 1) ≤ (m : ℤ) + ((1#i64 : I64) : ℤ) ∧
        (m : ℤ) + ((1#i64 : I64) : ℤ) < (2 : ℤ) ^ (64 - 1)) = true := by
      have h63 : (64 - 1 : ℕ) = 63 := rfl
      rw [h63]
      have heq : (-(2 : ℤ) ^ 63 ≤ (m : ℤ) + ((1#i64 : I64) : ℤ) ∧
          (m : ℤ) + ((1#i64 : I64) : ℤ) < (2 : ℤ) ^ 63)
          ↔ (-(2 : ℤ) ^ 63 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 < (2 : ℤ) ^ 63) := by
        constructor <;> intro h <;> simp_all
      simp only [heq]
      exact hb
    rw [dif_pos hcond]
    have hbt := hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbt
    have hbpro : -(2 : ℤ) ^ (IScalarTy.I64.numBits - 1) ≤ (m : ℤ) + 1 ∧
        (m : ℤ) + 1 < (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) := by
      rw [IScalarTy.I64_numBits_eq]; exact hbt
    refine ⟨IScalar.ofIntCore ((m : ℤ) + 1) hbpro, rfl, ?_⟩
    have hb : (IScalar.ofIntCore (ty := IScalarTy.I64) ((m : ℤ) + 1) hbpro).bv
        = BitVec.ofInt 64 ((m : ℤ) + 1) := by
      unfold Aeneas.Std.IScalar.ofIntCore; congr 1
    show (IScalar.ofIntCore (ty := IScalarTy.I64) ((m : ℤ) + 1) hbpro).bv.toInt = (m : ℤ) + 1
    rw [hb]
    rw [IScalarTy.I64_numBits_eq] at hbpro
    exact BitVec.toInt_ofInt_eq_self (by norm_num) hbpro.1 hbpro.2
  · left
    have hcond : decide (-(2 : ℤ) ^ (64 - 1) ≤ (m : ℤ) + ((1#i64 : I64) : ℤ) ∧
        (m : ℤ) + ((1#i64 : I64) : ℤ) < (2 : ℤ) ^ (64 - 1)) = false := by
      have h63 : (64 - 1 : ℕ) = 63 := rfl
      rw [h63]
      have heq : (-(2 : ℤ) ^ 63 ≤ (m : ℤ) + ((1#i64 : I64) : ℤ) ∧
          (m : ℤ) + ((1#i64 : I64) : ℤ) < (2 : ℤ) ^ 63)
          ↔ (-(2 : ℤ) ^ 63 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 < (2 : ℤ) ^ 63) := by
        constructor <;> intro h <;> simp_all
      simp only [heq]
      simp only [Bool.not_eq_true] at hb ⊢
      exact hb
    rw [dif_neg (by simpa using hcond)]
    rfl

/-- Helper for spec_3: if `is_good nums = ok true` then `2 ≤ nums.val.length`. -/
theorem spec3_helper (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100) (r : Bool)
    (hr : is_good nums = ok r) (hrtrue : r = true) :
    2 ≤ nums.val.length := by
  subst hrtrue
  unfold is_good at hr
  dsimp only at hr
  cases h0 : is_good_loop0 nums nums.len 0#i64 0#usize with
  | ret n =>
    rw [h0, Std.pure_bind] at hr
    by_cases hlen0 : nums.len = 0#usize
    · -- len = 0 : ok1 = ok false, ok2 = ok false, ok3 = ok false, final = ok false
      simp only [if_pos hlen0, Std.pure_bind] at hr
      have hc2 : (if n < 1#i64 then (ok false : Result Bool) else ok false) = ok false := by
        split <;> rfl
      rw [hc2, Std.pure_bind] at hr
      simp only [ite_self, Bool.false_eq_true, if_false, lift, Std.pure_bind] at hr
      -- hr : (do let _ ← n + 1#i64; ok false) = ok true
      rcases add_one_reduce n with hf | ⟨v, hv, -⟩
      · have key : ((do let _ ← (fail Error.integerOverflow : Result (IScalar IScalarTy.I64)); (ok false : Result Bool)) : Result Bool) = fail Error.integerOverflow := bind_tc_fail Error.integerOverflow (fun _ => ok false)
        rw [hf, key] at hr
        exact absurd hr (by simp)
      · have key : ((do let _ ← (ok v : Result (IScalar IScalarTy.I64)); (ok false : Result Bool)) : Result Bool) = ok false := bind_tc_ok v (fun _ => ok false)
        rw [hv, key] at hr
        exact absurd hr (by simp)
    · by_cases hn : n < 1#i64
      · -- n < 1 : ok1 = ok true, ok2 = ok false, ok3 = ok false, final = ok false
        simp only [if_neg hlen0, if_pos hn, lift, bind_tc_ok, Std.pure_bind] at hr
        -- hr : do let i1 ← n + 1#i64; let ok3 ← if (hcast len != i1) then ok false else ok false;
        --        if ok3 then Big else ok ok3 = ok true
        rcases add_one_reduce n with hf | ⟨v, hv, -⟩
        · -- overflow: the inner bind fails
          rw [hf, bind_fail Error.integerOverflow] at hr
          exact absurd hr (by simp)
        · -- no overflow: i1 = ok v, ok3 = ok false, final = ok false
          rw [hv, Std.pure_bind] at hr
          -- now hr : do let ok3 ← if (hcast len != v) then ok false else ok false; if ok3 then Big else ok ok3 = ok true
          have hc3 : (if ((UScalar.hcast IScalarTy.I64 nums.len) != v) = true
              then (ok false : Result Bool) else ok false) = ok false := by split <;> rfl
          rw [hc3, Std.pure_bind] at hr
          -- hr : if ok false = true then Big else ok ok false = ok true
          simp only [Bool.false_eq_true, if_false] at hr
          exact absurd hr (by simp)
      · -- good branch: ok1 = ok true, ok2 = ok ok true
        simp only [if_neg hlen0, if_neg hn, lift, bind_tc_ok, Std.pure_bind, pure_bind] at hr
        -- hr : do let i1 ← n + 1#i64; let ok3 ← if (hcast len != i1) then ok false else ok true;
        --        if ok3 then Big else ok ok3 = ok true
        rcases add_one_reduce n with hf | ⟨v, hv, hvval⟩
        · -- overflow: final = fail, contradiction
          rw [hf, bind_fail Error.integerOverflow] at hr
          exact absurd hr (by simp)
        · -- no overflow: i1 = ok v
          rw [hv, Std.pure_bind] at hr
          -- now hr : let ok3 ← if (hcast len != v) then ok false else ok true; if ok3 then Big else ok ok3 = ok true
          by_cases hne : ((UScalar.hcast IScalarTy.I64 nums.len) != v) = true
          · -- ok3 = ok false, final = ok false, contradiction
            have hc3 : (if ((UScalar.hcast IScalarTy.I64 nums.len) != v) = true
                then (ok false : Result Bool) else ok true) = ok false := by
              rw [if_pos hne]
            rw [hc3] at hr
            -- hr : do let ok3 ← ok false; if ok3 then Big else ok ok3 = ok true
            simp only [Std.pure_bind, Bool.false_eq_true, if_false] at hr
            exact absurd hr (by simp)
          · -- ok3 = ok true, final = Big block; derive hcast len = v and n ≥ 1
            have heq : (UScalar.hcast IScalarTy.I64 nums.len) = v := by
              have h1 : ((UScalar.hcast IScalarTy.I64 nums.len) != v) = false := by
                cases hb : ((UScalar.hcast IScalarTy.I64 nums.len) != v) <;> simp_all
              simpa using h1
            -- value of hcast len = length, and = v = n + 1, with n ≥ 1
            have hlen_lt : nums.val.length < 9223372036854775808 := by omega
            have hcast_val := hcast_val_eq nums hlen_lt
            have hvlen : ((UScalar.hcast IScalarTy.I64 nums.len) : ℤ) = (n : ℤ) + 1 := by
              rw [heq]; exact hvval
            have hlen_eq : (nums.val.length : ℤ) = (n : ℤ) + 1 := by
              rw [← hcast_val, hvlen]
            have hn1 : (1 : ℤ) ≤ (n : ℤ) := by
              have : ¬ (n < 1#i64) := hn
              have hni : (n : ℤ) ≥ 1 := by
                by_contra hc
                push_neg at hc
                apply this
                have : n < 1#i64 := by
                  have h1 : (n : ℤ) < (1 : ℤ) := by omega
                  exact_mod_cast (by simpa using h1 : (n : ℤ) < ((1#i64 : I64) : ℤ))
                exact this
              exact hni
            have : (nums.val.length : ℤ) ≥ 2 := by omega
            exact_mod_cast this
  | vis i k =>
    rw [h0, Std.bind_vis] at hr
    exact absurd hr (by simp)
  | div =>
    rw [h0, Std.bind_div] at hr
    exact absurd hr (by simp)

end Aegis.IsGood

end -- Aegis.IsGood.Code.Spec3Helper

/-!
# Specifications of `Aegis.IsGood.is_good`

LeetCode problem `check-if-array-is-good`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.IsGood

  def vals (nums : Slice I64) : List Int := nums.val.map (fun v => v.val)

  def countIn (l : List Int) (x : Int) : Nat :=
    (l.filter (fun v => decide (v = x))).length

  def IsMaxOf (l : List Int) (m : Int) : Prop := m ∈ l ∧ ∀ x ∈ l, x ≤ m

  /-- Whenever the function returns a result r, r is true if and only if len(nums) >= 2 and, with n = len(nums) - 1, for every integer x, the number of indices i with 0 <= i < len(nums) and nums[i] = x is: 2 if x = n; 1 if 1 <= x < n; and 0 otherwise. Equivalently, r is true exactly when nums is a permutation of base[n] = [1, 2, ..., n-1, n, n] for n = len(nums) - 1.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_1 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r →
        (r = true ↔ 2 ≤ nums.val.length ∧
          ∀ x : Int, countIn (vals nums) x =
            (if x = (nums.val.length : Int) - 1 then 2
             else if 1 ≤ x ∧ x < (nums.val.length : Int) - 1 then 1 else 0)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r →
          (r = true ↔ 2 ≤ nums.val.length ∧
            ∀ x : Int, countIn (vals nums) x =
              (if x = (nums.val.length : Int) - 1 then 2
               else if 1 ≤ x ∧ x < (nums.val.length : Int) - 1 then 1 else 0))) := by
    sorry

  /-- The function returns a result (some Bool) and does not fail: no panic, out-of-bounds access, or arithmetic overflow occurs on this input.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_2 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∃ r : Bool, Aegis.IsGood.is_good nums = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∃ r : Bool, Aegis.IsGood.is_good nums = ok r) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then len(nums) >= 2.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_3 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true → 2 ≤ nums.val.length := by
    intro r hr hrtrue
    exact Aegis.IsGood.spec3_helper nums hlen_lo hlen_hi r hr hrtrue

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true → 2 ≤ nums.val.length) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then, letting n = len(nums) - 1, the maximum element of nums (the greatest value among nums[0], ..., nums[len(nums)-1]) is exactly n.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_4 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
        IsMaxOf (vals nums) ((nums.val.length : Int) - 1) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
          IsMaxOf (vals nums) ((nums.val.length : Int) - 1)) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then for every index i with 0 <= i < len(nums), 1 <= nums[i] <= len(nums) - 1.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_5 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
        ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ (nums.val.length : Int) - 1 := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
          ∀ (i : Nat) (hi : i < nums.val.length),
            1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ (nums.val.length : Int) - 1) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then, letting n = len(nums) - 1, exactly two indices i satisfy 0 <= i < len(nums) and nums[i] = n.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_6 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
        countIn (vals nums) ((nums.val.length : Int) - 1) = 2 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
          countIn (vals nums) ((nums.val.length : Int) - 1) = 2) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then, letting n = len(nums) - 1, for every integer x with 1 <= x < n, exactly one index i satisfies 0 <= i < len(nums) and nums[i] = x.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_7 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
        ∀ x : Int, 1 ≤ x → x < (nums.val.length : Int) - 1 → countIn (vals nums) x = 1 := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
          ∀ x : Int, 1 ≤ x → x < (nums.val.length : Int) - 1 → countIn (vals nums) x = 1) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then the sum of all elements of nums equals (len(nums) - 1) * (len(nums) + 2) / 2.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_8 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
        (vals nums).sum = ((nums.val.length : Int) - 1) * ((nums.val.length : Int) + 2) / 2 := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
          (vals nums).sum = ((nums.val.length : Int) - 1) * ((nums.val.length : Int) + 2) / 2) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then the cardinality of the set {nums[i] | 0 <= i < len(nums)} is exactly len(nums) - 1.
    Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200. -/
  theorem spec_9 (nums : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200) :
      ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
        (vals nums).toFinset.card = nums.val.length - 1 := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200), ∀ r : Bool, Aegis.IsGood.is_good nums = ok r → r = true →
          (vals nums).toFinset.card = nums.val.length - 1) := by
    sorry

  /-- For any two slices nums and nums' satisfying the constraints, if for every integer x the number of indices i with 0 <= i < len(nums) and nums[i] = x equals the number of indices i with 0 <= i < len(nums') and nums'[i] = x, then whenever is_good(nums) returns r and is_good(nums') returns r', we have r = r'.
    Preconditions: 1 <= len(nums) <= 100, 1 <= len(nums') <= 100, for every i with 0 <= i < len(nums), 1 <= nums[i] <= 200, and for every i with 0 <= i < len(nums'), 1 <= nums'[i] <= 200. -/
  theorem spec_10 (nums nums' : Slice I64)
      (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
      (hlen_lo' : 1 ≤ nums'.val.length) (hlen_hi' : nums'.val.length ≤ 100)
      (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
        1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200)
      (hbound' : ∀ (i : Nat) (hi : i < nums'.val.length),
        1 ≤ (nums'.val[i]'hi).val ∧ (nums'.val[i]'hi).val ≤ 200)
      (hsame : ∀ x : Int, countIn (vals nums) x = countIn (vals nums') x) :
      ∀ (r r' : Bool), Aegis.IsGood.is_good nums = ok r →
        Aegis.IsGood.is_good nums' = ok r' → r = r' := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums nums' : Slice I64)
        (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
        (hlen_lo' : 1 ≤ nums'.val.length) (hlen_hi' : nums'.val.length ≤ 100)
        (hbound : ∀ (i : Nat) (hi : i < nums.val.length),
          1 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val ≤ 200)
        (hbound' : ∀ (i : Nat) (hi : i < nums'.val.length),
          1 ≤ (nums'.val[i]'hi).val ∧ (nums'.val[i]'hi).val ≤ 200)
        (hsame : ∀ x : Int, countIn (vals nums) x = countIn (vals nums') x), ∀ (r r' : Bool), Aegis.IsGood.is_good nums = ok r →
          Aegis.IsGood.is_good nums' = ok r' → r = r') := by
    sorry

  end AegisSpec.IsGood
