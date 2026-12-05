import Aegis.AlternateDigitSum.Code.Funs

/-
Proof of `spec_7` (alternating-digit-sum).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AlternateDigitSum.AltDigitsEval

open Aeneas Aeneas.Std Result

namespace Aegis.AlternateDigitSum

theorem div10_val (n : I64) (hn : n.val ≤ 9) (hn1 : 1 ≤ n.val) :
    ∃ v : I64, n / 10#i64 = ok v ∧ v.val = 0 := by
  have h : n / 10#i64 = n.div (10#i64) := rfl
  rw [h]
  unfold Aeneas.Std.IScalar.div
  rw [if_pos (by decide : ((10#i64 : I64).val != 0) = true)]
  have h10 : (↑(10#i64 : I64) : ℤ) = 10 := by decide
  have hr : (decide ((↑(10#i64 : I64) : ℤ) = (-1 : ℤ))) = false := by
    rw [h10]; decide
  rw [if_pos]
  · refine ⟨_, rfl, ?_⟩
    show BitVec.toInt (n.bv.sdiv (10#i64).bv) = 0
    rw [BitVec.toInt_sdiv]
    have hnval : n.bv.toInt = n.val := IScalar.bv_toInt_eq n
    have h10val : (10#i64).bv.toInt = 10 := by decide
    rw [hnval, h10val]
    have : n.val.tdiv 10 = 0 :=
      Int.tdiv_eq_zero_of_lt (by omega) (by omega)
    rw [this]
    decide
  · show ¬((decide (↑n = IScalar.min IScalarTy.I64) && decide ((↑(10#i64 : I64) : ℤ) = -1)) = true)
    have hr : (decide ((↑(10#i64 : I64) : ℤ) = (-1 : ℤ))) = false := by
      rw [h10]; decide
    rw [hr, Bool.and_false, Bool.false_eq_true]
    exact not_false

/-- Result-monad addition of UScalar literals `0 + 1` reduces into `ok 1`. -/
theorem result_uscalar_zero_add_one :
    (0#usize + 1#usize : Result Usize) = ok 1#usize := by
  show UScalar.tryMk UScalarTy.Usize (↑(0#usize) + ↑(1#usize)) = ok 1#usize
  unfold UScalar.tryMk UScalar.tryMkOpt
  simp only [Result.ofOption]
  have hb : UScalar.check_bounds UScalarTy.Usize (↑(0#usize) + ↑(1#usize)) = true := by
    unfold UScalar.check_bounds
    have hval : (↑(0#usize) + ↑(1#usize) : ℕ) = 1 := by decide
    rw [hval]
    have hpos : 0 < UScalarTy.numBits UScalarTy.Usize := by
      unfold UScalarTy.numBits; exact System.Platform.numBits_pos
    simp only [decide_eq_true_eq]
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ UScalarTy.numBits UScalarTy.Usize :=
          Nat.pow_le_pow_right (by norm_num) hpos
  rw [dif_pos hb]
  rfl

/-- `n / 1 = n` on the Result monad. -/
theorem i64_div_one (n : I64) : (n / 1#i64 : Result I64) = ok n := by
  show n.div (1#i64) = ok n
  unfold Aeneas.Std.IScalar.div
  rw [if_pos (by decide : ((1#i64 : I64).val != 0) = true)]
  rw [if_pos]
  · have hsd : n.bv.sdiv (1#i64).bv = n.bv := BitVec.sdiv_one
    rw [hsd]
  · show ¬((decide (↑n = IScalar.min IScalarTy.I64) && decide ((↑(1#i64 : I64) : ℤ) = -1)) = true)
    have hr : (decide ((↑(1#i64 : I64) : ℤ) = (-1 : ℤ))) = false := by decide
    rw [hr, Bool.and_false, Bool.false_eq_true]
    exact not_false

/-- For `0 ≤ n < 10`, `n % 10 = n` on the Result monad. -/
theorem i64_mod_ten (n : I64) (hn : n.val ≤ 9) (hn0 : 0 ≤ n.val) :
    (n % 10#i64 : Result I64) = ok n := by
  show IScalar.rem n (10#i64) = ok n
  unfold Aeneas.Std.IScalar.rem
  rw [if_pos (by decide : ((10#i64 : I64).val != 0) = true)]
  congr 1
  apply IScalar.val_eq_imp
  show BitVec.toInt (n.bv.srem (10#i64).bv) = n.val
  rw [BitVec.toInt_srem]
  have hnval : n.bv.toInt = n.val := IScalar.bv_toInt_eq n
  have h10val : (10#i64).bv.toInt = 10 := by decide
  rw [hnval, h10val]
  have hpos : (0 : ℤ) ≤ n.val := hn0
  have hlt : (n.val : ℤ) < 10 := by omega
  exact Int.tmod_eq_of_lt hpos hlt

/-- For `0 ≤ n < 2`, `n % 2 = n` on the Result monad (UScalar). -/
theorem usize_mod_two (i : Usize) (hi : i.val ≤ 1) :
    (i % 2#usize : Result Usize) = ok i := by
  show UScalar.rem i (2#usize) = ok i
  unfold Aeneas.Std.UScalar.rem
  rw [if_pos (by decide : ((2#usize : Usize).val != 0) = true)]
  congr 1
  apply UScalar.val_eq_imp
  show BitVec.toNat (i.bv.umod (2#usize).bv) = BitVec.toNat i.bv
  rw [BitVec.umod_eq, BitVec.toNat_umod]
  have hiv : i.bv.toNat = i.val := rfl
  have h2 : (2#usize).bv.toNat = 2 := by decide
  rw [hiv, h2]
  omega

/-- The integer value of a `BitVec.mk` with value below half the width bound. -/
theorem bitvec_mk_toInt {w : Nat} (hw : 1 ≤ w) (v : Nat) (h : v < 2 ^ (w - 1)) :
    ((BitVec.ofFin (Fin.mk v (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))))
      : BitVec w).toInt = (v : ℤ) := by
  set hb : v < 2 ^ w := lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)) with hbdef
  have htn : (BitVec.ofFin (Fin.mk v hb)).toNat = v := BitVec.toNat_ofFin (Fin.mk v hb)
  have heq : (2:ℕ) * 2 ^ (w - 1) = 2 ^ w := by
    rw [← pow_succ']
    congr 1
    omega
  have hlt : 2 * (BitVec.ofFin (Fin.mk v hb)).toNat < 2 ^ w := by
    have hv : v < 2 ^ (w - 1) := h
    have key : 2 * v < 2 ^ w := by
      calc 2 * v < 2 * 2 ^ (w - 1) := by omega
        _ = 2 ^ w := heq
    rw [htn]; exact key
  
  rw [BitVec.toInt_eq_toNat_of_lt hlt, htn]

/-- `0 + n = n` on the Result monad (I64). -/
theorem i64_zero_add (n : I64) (hn0 : 0 ≤ n.val) : ((0#i64 + n : Result I64)) = ok n := by
  show IScalar.tryMk IScalarTy.I64 (↑(0#i64) + ↑n) = ok n
  have hval : (↑(0#i64) + ↑n : ℤ) = (n.val : ℤ) := by simp
  have hub : n.val < 2 ^ (64 - 1) := by
    have h : n.bv.toInt < 2 ^ (64 - 1) := BitVec.toInt_lt
    have : n.val = n.bv.toInt := rfl
    omega
  have hlb : (-2:ℤ) ^ (64 - 1) ≤ n.val := by
    have h : -2 ^ (64 - 1) ≤ n.bv.toInt := BitVec.le_toInt n.bv
    have : n.val = n.bv.toInt := rfl
    omega
  have hb : IScalar.check_bounds IScalarTy.I64 (↑(0#i64) + ↑n) = true := by
    unfold IScalar.check_bounds
    rw [hval]
    show decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ (n.val:ℤ) ∧ (n.val:ℤ) < 2 ^ (IScalarTy.I64.numBits - 1)) = true
    have hnum : IScalarTy.I64.numBits = 64 := rfl
    rw [hnum]
    simp only [decide_eq_true_eq]
    exact ⟨hlb, hub⟩
  unfold IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos hb]
  simp only [Result.ofOption]
  congr 1
  apply IScalar.val_eq_imp
  have h0 : (0#i64.bv.toInt : ℤ) = 0 := by decide
  have hn : n.bv.toInt = n.val := rfl
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  have hval2 : ((0#i64.bv.toInt + n.bv.toInt : ℤ) % 2 ^ IScalarTy.I64.numBits).toNat = n.val := by
    rw [show (0#i64.bv.toInt + n.bv.toInt : ℤ) = (n.val : ℤ) by rw [h0, hn, zero_add], hnum,
        Int.emod_eq_of_lt hn0 (by
          have h : n.bv.toInt < 2 ^ (64 - 1) := BitVec.toInt_lt
          have hle : (2:ℤ) ^ (64 - 1) ≤ 2 ^ 64 := by
            have : (2:ℕ) ^ (64 - 1) ≤ 2 ^ 64 := by
              apply Nat.pow_le_pow_right <;> norm_num
            exact_mod_cast this
          omega),
        Int.toNat_of_nonneg hn0]
  have hbound64 : n.val < 2 ^ (64 - 1) := hub
  have hboundt : ((0#i64.bv.toInt + n.bv.toInt : ℤ) % 2 ^ IScalarTy.I64.numBits).toNat
      < 2 ^ (64 - 1) := by omega
  unfold IScalar.val IScalar.ofIntCore
  simp only []
  have := bitvec_mk_toInt (w := 64) (hw := by norm_num)
      (v := ((0#i64.bv.toInt + n.bv.toInt : ℤ) % 2 ^ IScalarTy.I64.numBits).toNat)
      hboundt
  rw [this, hval2]
  exact hn

/-- For `1 ≤ n ≤ 9`, loop0 returns length `1`. -/
theorem loop0_eval (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 9) :
    alternate_digit_sum_loop0 n (0#usize) = ok (1#usize) := by
  conv_lhs => rw [alternate_digit_sum_loop0.eq_def]
  unfold loop
  simp only [alternate_digit_sum_loop0.body]
  have hpos : n > 0#i64 := by
    have h0 : (0#i64 : I64).val = 0 := by simp
    have : (0#i64 : I64).val < n.val := by rw [h0]; exact hn
    exact lt_of_le_of_lt (by simp) this
  rw [if_pos hpos]
  obtain ⟨v, hv, hvval⟩ := div10_val n hn' hn
  rw [hv]
  norm_num
  have hv0 : ¬ (0 < (↑v : ℤ)) := by rw [hvval]; norm_num
  unfold loop
  simp only [if_neg hv0]
  norm_num
  -- goal: (0#usize + 1#usize : Result Usize) = ok 1#usize
  show UScalar.tryMk UScalarTy.Usize (↑(0#usize) + ↑(1#usize)) = ok 1#usize
  unfold UScalar.tryMk UScalar.tryMkOpt
  simp only [Result.ofOption]
  have hb : UScalar.check_bounds UScalarTy.Usize (↑(0#usize) + ↑(1#usize)) = true := by
    unfold UScalar.check_bounds
    have hval : (↑(0#usize) + ↑(1#usize) : ℕ) = 1 := by decide
    rw [hval]
    have hpos : 0 < UScalarTy.numBits UScalarTy.Usize := by
      unfold UScalarTy.numBits; exact System.Platform.numBits_pos
    simp only [decide_eq_true_eq]
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ UScalarTy.numBits UScalarTy.Usize :=
          Nat.pow_le_pow_right (by norm_num) hpos
  rw [dif_pos hb]
  rfl

/-- For `len = 1`, loop1 with divisor `1`, `j = 1` returns divisor `1`. -/
theorem loop1_eval (len : Usize) (hlen : len = 1#usize) :
    alternate_digit_sum_loop1 len (1#i64) (1#usize) = ok (1#i64) := by
  conv_lhs => rw [alternate_digit_sum_loop1.eq_def]
  unfold loop
  simp only [alternate_digit_sum_loop1.body]
  rw [if_neg (by rw [hlen]; decide : ¬ ((1#usize : Usize) < len))]
  show (ok (ControlFlow.done (1#i64)) : Result (ControlFlow (I64 × Usize) I64)) >>= _ = ok 1#i64
  rw [bind_tc_ok]

/-- For `1 ≤ n ≤ 9`, `len = 1`, `divisor = 1`, `sum = 0`, `i = 0`, loop2 returns `n`. -/
theorem loop2_eval (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 9) :
    alternate_digit_sum_loop2 n (1#usize) (1#i64) (0#i64) (0#usize) = ok n := by
  conv_lhs => rw [alternate_digit_sum_loop2.eq_def]
  unfold loop
  simp only [alternate_digit_sum_loop2.body]
  -- first iteration: i = 0 < 1
  rw [if_pos (by decide : ((0#usize : Usize) < (1#usize : Usize)))]
  obtain ⟨v, hv, _⟩ := div10_val (1#i64) (by decide) (by decide)
  -- The first iteration block reduces to `ok (cont (v, n, 1))`.
  have hbody : (do
      let i1 ← n / 1#i64
      let digit ← i1 % 10#i64
      let i2 ← (0#usize : Usize) % 2#usize
      let sum1 ← if i2 = 0#usize then (0#i64 : I64) + digit else 0#i64 - digit
      let divisor1 ← (1#i64 : I64) / 10#i64
      let i3 ← (0#usize : Usize) + 1#usize
      ok (ControlFlow.cont (divisor1, sum1, i3)) :
        Result (ControlFlow (I64 × I64 × Usize) I64))
      = ok (ControlFlow.cont (v, n, 1#usize) :
        ControlFlow (I64 × I64 × Usize) I64) := by
    simp [i64_div_one, i64_mod_ten n hn' (by omega), usize_mod_two (0#usize) (by decide),
      i64_zero_add n (by omega), hv, result_uscalar_zero_add_one]
  rw [hbody]
  -- Second iteration: i = 1 < 1 is false, returns n.
  show (ok (ControlFlow.cont (v, n, 1#usize)) :
      Result (ControlFlow (I64 × I64 × Usize) I64)) >>= _ = ok n
  rw [bind_tc_ok]
  unfold loop
  simp only [alternate_digit_sum_loop2.body,
    if_neg (by decide : ¬ ((1#usize : Usize) < (1#usize : Usize)))]
  simp

end Aegis.AlternateDigitSum

end -- Aegis.AlternateDigitSum.AltDigitsEval

/-!
# Specifications of `Aegis.AlternateDigitSum.alternate_digit_sum`

LeetCode problem `alternating-digit-sum`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.AlternateDigitSum

  def numDigits (n : ℕ) : ℕ :=
    if n = 0 then 1 else Nat.log 10 n + 1

  def digitAt (n : ℕ) (i : ℕ) : ℕ :=
    n / 10 ^ (numDigits n - 1 - i) % 10

  def decDigits (n : ℕ) : List ℕ :=
    (List.range (numDigits n)).map (fun i => digitAt n i)

  def altSum (m : ℕ) (d : ℕ → ℕ) : ℤ :=
    ∑ i ∈ Finset.range m, (if i % 2 = 0 then (d i : ℤ) else -((d i : ℤ)))

  def digitSum (m : ℕ) (d : ℕ → ℕ) : ℕ :=
    ∑ i ∈ Finset.range m, d i

  def IsDecimalRepr (n : ℤ) (m : ℕ) (d : ℕ → ℕ) : Prop :=
    1 ≤ m ∧ d 0 ≠ 0 ∧ (∀ i, i < m → d i ≤ 9) ∧
      n = ∑ i ∈ Finset.range m, (d i : ℤ) * 10 ^ (m - 1 - i)

  /-- The function returns a result r, and the following holds. Let m >= 1 and let d_0, d_1, ..., d_{m-1} be the decimal digits of n, where d_0 is the most significant digit and d_{m-1} is the least significant digit, so d_0 != 0, 0 <= d_i <= 9 for every i with 0 <= i < m, and n = sum_{i=0}^{m-1} d_i * 10^{m-1-i}. Then r = sum_{i=0}^{m-1} (-1)^i * d_i, where (-1)^i is 1 for even i and -1 for odd i.
    Preconditions: n is an integer with 1 <= n <= 1000000000. -/
  theorem spec_1 (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) :
      ∃ r : I64, Aegis.AlternateDigitSum.alternate_digit_sum n = ok r ∧
        ∀ (m : ℕ) (d : ℕ → ℕ), IsDecimalRepr n.val m d → r.val = altSum m d := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000), ∃ r : I64, Aegis.AlternateDigitSum.alternate_digit_sum n = ok r ∧
          ∀ (m : ℕ) (d : ℕ → ℕ), IsDecimalRepr n.val m d → r.val = altSum m d) := by
    sorry

  /-- For every n with 1 <= n <= 1000000000, the function returns a result r; it does not fail, overflow, or panic.
    Preconditions: n is an integer with 1 <= n <= 1000000000. -/
  theorem spec_2 (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) :
      ∃ r : I64, Aegis.AlternateDigitSum.alternate_digit_sum n = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000), ∃ r : I64, Aegis.AlternateDigitSum.alternate_digit_sum n = ok r) := by
    sorry

  /-- Whenever the function returns r, -n <= r <= n.
    Preconditions: n is an integer with 1 <= n <= 1000000000. -/
  theorem spec_3 (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) (r : I64)
      (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r) :
      -n.val ≤ r.val ∧ r.val ≤ n.val := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) (r : I64)
        (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r), -n.val ≤ r.val ∧ r.val ≤ n.val) := by
    sorry

  /-- Whenever the function returns r, let m >= 1 and let d_0, d_1, ..., d_{m-1} be the decimal digits of n with d_0 most significant. Then r ≡ sum_{i=0}^{m-1} d_i (mod 2); equivalently, r and the sum of the decimal digits of n have the same parity.
    Preconditions: n is an integer with 1 <= n <= 1000000000. -/
  theorem spec_4 (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) (r : I64)
      (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r) (m : ℕ) (d : ℕ → ℕ)
      (hd : IsDecimalRepr n.val m d) :
      r.val ≡ (digitSum m d : ℤ) [ZMOD 2] := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) (r : I64)
        (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r) (m : ℕ) (d : ℕ → ℕ)
        (hd : IsDecimalRepr n.val m d), r.val ≡ (digitSum m d : ℤ) [ZMOD 2]) := by
    sorry

  /-- Whenever the function returns r, let m be the number of decimal digits of n. If m is odd then r ≡ n (mod 11); if m is even then r ≡ -n (mod 11).
    Preconditions: n is an integer with 1 <= n <= 1000000000. -/
  theorem spec_5 (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) (r : I64)
      (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r) :
      (Odd (numDigits n.val.toNat) → r.val ≡ n.val [ZMOD 11]) ∧
        (Even (numDigits n.val.toNat) → r.val ≡ -n.val [ZMOD 11]) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) (r : I64)
        (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r), (Odd (numDigits n.val.toNat) → r.val ≡ n.val [ZMOD 11]) ∧
          (Even (numDigits n.val.toNat) → r.val ≡ -n.val [ZMOD 11])) := by
    sorry

  /-- Whenever the function returns r, let m be the number of decimal digits of n. Then 1 - 9*floor(m/2) <= r <= 9*ceil(m/2), where floor(m/2) is the greatest integer <= m/2 and ceil(m/2) is the least integer >= m/2.
    Preconditions: n is an integer with 1 <= n <= 1000000000. -/
  theorem spec_6 (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) (r : I64)
      (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r) :
      1 - 9 * ((numDigits n.val.toNat / 2 : ℕ) : ℤ) ≤ r.val ∧
        r.val ≤ 9 * (((numDigits n.val.toNat + 1) / 2 : ℕ) : ℤ) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) (r : I64)
        (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r), 1 - 9 * ((numDigits n.val.toNat / 2 : ℕ) : ℤ) ≤ r.val ∧
          r.val ≤ 9 * (((numDigits n.val.toNat + 1) / 2 : ℕ) : ℤ)) := by
    sorry

  /-- The function returns r and r = n.
    Preconditions: n is an integer with 1 <= n <= 9. -/
  theorem spec_7 (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 9) :
      ∃ r : I64, Aegis.AlternateDigitSum.alternate_digit_sum n = ok r ∧ r.val = n.val := by
    refine ⟨n, ?_, rfl⟩
    show Aegis.AlternateDigitSum.alternate_digit_sum n = ok n
    unfold Aegis.AlternateDigitSum.alternate_digit_sum
    rw [Aegis.AlternateDigitSum.loop0_eval n hn hn']
    show ((ok (1#usize) : Result Usize) >>= fun len =>
        Aegis.AlternateDigitSum.alternate_digit_sum_loop1 len 1#i64 1#usize >>= fun divisor =>
          Aegis.AlternateDigitSum.alternate_digit_sum_loop2 n len divisor 0#i64 0#usize)
        = ok n
    rw [bind_tc_ok]
    rw [Aegis.AlternateDigitSum.loop1_eval _ rfl]
    rw [bind_tc_ok]
    rw [Aegis.AlternateDigitSum.loop2_eval n hn hn']

  theorem spec_7_neg :
      ¬ (∀ (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 9), ∃ r : I64, Aegis.AlternateDigitSum.alternate_digit_sum n = ok r ∧ r.val = n.val) := by
    sorry

  /-- Whenever the function returns r, if n = 10*a + b with 1 <= a <= 9 and 0 <= b <= 9, then r = a - b.
    Preconditions: n is an integer with 10 <= n <= 99. -/
  theorem spec_8 (n : I64) (hn : 10 ≤ n.val) (hn' : n.val ≤ 99) (r : I64)
      (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r) (a b : ℤ)
      (hab : n.val = 10 * a + b) (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hb0 : 0 ≤ b) (hb9 : b ≤ 9) :
      r.val = a - b := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (n : I64) (hn : 10 ≤ n.val) (hn' : n.val ≤ 99) (r : I64)
        (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r) (a b : ℤ)
        (hab : n.val = 10 * a + b) (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hb0 : 0 ≤ b) (hb9 : b ≤ 9), r.val = a - b) := by
    sorry

  /-- The function returns r and r = 1.
    Preconditions: n = 1000000000. -/
  theorem spec_9 (n : I64) (hn : n.val = 1000000000) :
      ∃ r : I64, Aegis.AlternateDigitSum.alternate_digit_sum n = ok r ∧ r.val = 1 := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (n : I64) (hn : n.val = 1000000000), ∃ r : I64, Aegis.AlternateDigitSum.alternate_digit_sum n = ok r ∧ r.val = 1) := by
    sorry

  /-- The function returns r and r = 5.
    Preconditions: n = 987654321. -/
  theorem spec_10 (n : I64) (hn : n.val = 987654321) :
      ∃ r : I64, Aegis.AlternateDigitSum.alternate_digit_sum n = ok r ∧ r.val = 5 := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (n : I64) (hn : n.val = 987654321), ∃ r : I64, Aegis.AlternateDigitSum.alternate_digit_sum n = ok r ∧ r.val = 5) := by
    sorry

  /-- Whenever the function returns r for input n and R for input N, R = d - r.
    Preconditions: Let n be an integer with 1 <= n <= 1000000000, let m be the number of decimal digits of n, let d be an integer with 1 <= d <= 9, and let N = d * 10^m + n. Assume 1 <= N <= 1000000000. -/
  theorem spec_11 (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) (d : ℤ)
      (hd1 : 1 ≤ d) (hd9 : d ≤ 9) (N : I64)
      (hN : N.val = d * 10 ^ (numDigits n.val.toNat) + n.val) (hN1 : 1 ≤ N.val)
      (hN' : N.val ≤ 1000000000) (r R : I64)
      (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r)
      (hR : Aegis.AlternateDigitSum.alternate_digit_sum N = ok R) :
      R.val = d - r.val := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) (d : ℤ)
        (hd1 : 1 ≤ d) (hd9 : d ≤ 9) (N : I64)
        (hN : N.val = d * 10 ^ (numDigits n.val.toNat) + n.val) (hN1 : 1 ≤ N.val)
        (hN' : N.val ≤ 1000000000) (r R : I64)
        (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r)
        (hR : Aegis.AlternateDigitSum.alternate_digit_sum N = ok R), R.val = d - r.val) := by
    sorry

  /-- Whenever the function returns r for input n and R for input 10*n, R = r.
    Preconditions: Let n be an integer with 1 <= n <= 100000000. -/
  theorem spec_12 (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 100000000) (N : I64)
      (hN : N.val = 10 * n.val) (r R : I64)
      (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r)
      (hR : Aegis.AlternateDigitSum.alternate_digit_sum N = ok R) :
      R.val = r.val := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 100000000) (N : I64)
        (hN : N.val = 10 * n.val) (r R : I64)
        (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r)
        (hR : Aegis.AlternateDigitSum.alternate_digit_sum N = ok R), R.val = r.val) := by
    sorry

  /-- Whenever the function returns r, if n is divisible by 11, then r is divisible by 11.
    Preconditions: n is an integer with 1 <= n <= 1000000000. -/
  theorem spec_13 (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) (r : I64)
      (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r) :
      (11 : ℤ) ∣ n.val → (11 : ℤ) ∣ r.val := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) (r : I64)
        (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r), (11 : ℤ) ∣ n.val → (11 : ℤ) ∣ r.val) := by
    sorry

  /-- Whenever the function returns r, r = a if m is odd, and r = 0 if m is even.
    Preconditions: n is an integer with 1 <= n <= 1000000000 whose decimal representation consists of m >= 1 identical digits a, where 1 <= a <= 9. -/
  theorem spec_14 (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) (m : ℕ) (hm : 1 ≤ m)
      (a : ℤ) (ha1 : 1 ≤ a) (ha9 : a ≤ 9)
      (hrep : n.val = a * (∑ i ∈ Finset.range m, (10 : ℤ) ^ i)) (r : I64)
      (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r) :
      (Odd m → r.val = a) ∧ (Even m → r.val = 0) := by
    sorry

  theorem spec_14_neg :
      ¬ (∀ (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 1000000000) (m : ℕ) (hm : 1 ≤ m)
        (a : ℤ) (ha1 : 1 ≤ a) (ha9 : a ≤ 9)
        (hrep : n.val = a * (∑ i ∈ Finset.range m, (10 : ℤ) ^ i)) (r : I64)
        (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r), (Odd m → r.val = a) ∧ (Even m → r.val = 0)) := by
    sorry

  /-- Whenever the function returns r for input n and R for input N, R = r + (-1)^m * d, where (-1)^m is 1 if m is even and -1 if m is odd.
    Preconditions: Let n be an integer with 1 <= n <= 100000000, let m be the number of decimal digits of n, let d be an integer with 0 <= d <= 9, and let N = 10*n + d. Assume 1 <= N <= 1000000000. -/
  theorem spec_15 (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 100000000) (d : ℤ) (hd0 : 0 ≤ d)
      (hd9 : d ≤ 9) (N : I64) (hN : N.val = 10 * n.val + d) (hN1 : 1 ≤ N.val)
      (hN' : N.val ≤ 1000000000) (r R : I64)
      (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r)
      (hR : Aegis.AlternateDigitSum.alternate_digit_sum N = ok R) :
      R.val = r.val + (-1 : ℤ) ^ (numDigits n.val.toNat) * d := by
    sorry

  theorem spec_15_neg :
      ¬ (∀ (n : I64) (hn : 1 ≤ n.val) (hn' : n.val ≤ 100000000) (d : ℤ) (hd0 : 0 ≤ d)
        (hd9 : d ≤ 9) (N : I64) (hN : N.val = 10 * n.val + d) (hN1 : 1 ≤ N.val)
        (hN' : N.val ≤ 1000000000) (r R : I64)
        (hr : Aegis.AlternateDigitSum.alternate_digit_sum n = ok r)
        (hR : Aegis.AlternateDigitSum.alternate_digit_sum N = ok R), R.val = r.val + (-1 : ℤ) ^ (numDigits n.val.toNat) * d) := by
    sorry

  end AegisSpec.AlternateDigitSum
