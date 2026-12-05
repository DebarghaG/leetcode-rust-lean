import Aegis.AlternateDigitSum.Code.Funs

/-
Proof of `spec_10` (alternating-digit-sum).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AlternateDigitSum.Axe

open Aeneas Aeneas.Std Result
open Aeneas.Data.Coinductive

namespace AegisAux

/-- Characterization of monadic addition on UScalar when there is no overflow. -/
theorem uscalar_add_ok {x y : Std.Usize}
    (h : x.val + y.val < 2 ^ Std.UScalarTy.Usize.numBits) :
    x + y = ok (⟨x.val + y.val, h⟩ : Std.Usize) := by
  have hx : x + y = Aeneas.Std.UScalar.tryMk Std.UScalarTy.Usize (↑x + ↑y) := rfl
  rw [hx]
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.check_bounds
  rw [dif_pos (by rw [decide_eq_true_eq]; exact h)]
  rfl

/-- A small natural bound: anything below 2^32 is below 2^numBits for Usize. -/
theorem lt_two_pow_numBits {n : ℕ} (hn : n < 2 ^ 32) :
    n < 2 ^ Std.UScalarTy.Usize.numBits := by
  have hb : Std.UScalarTy.Usize.numBits = 32 ∨ Std.UScalarTy.Usize.numBits = 64 := by
    show System.Platform.numBits = 32 ∨ _ = 64
    exact System.Platform.numBits_eq
  rcases hb with h | h <;> rw [h]
  · exact hn
  · exact lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by norm_num))

/-- Concrete monadic addition of small UScalar literals. -/
theorem uscalar_add_lit (a b c : ℕ) (hc : c = a + b) (h : a + b < 2 ^ 32) :
    (a#usize + b#usize : Result Std.Usize) = ok (c#usize) := by
  have hb : (a#usize : Std.Usize).val + (b#usize : Std.Usize).val < 2 ^ Std.UScalarTy.Usize.numBits := by
    show a + b < 2 ^ Std.UScalarTy.Usize.numBits
    exact lt_two_pow_numBits h
  rw [uscalar_add_ok hb]
  congr 1
  apply UScalar.val_eq_imp_iff.mpr
  show a + b = (c#usize : Std.Usize).val
  change a + b = c
  exact hc.symm

/-- One unfolding step of loop0 on concrete values. -/
theorem loop0_one_step (t : Std.I64) (l : Std.Usize) (h : t > (0#i64 : Std.I64))
    (t' : Std.I64) (l' : Std.Usize)
    (ht : (t / 10#i64 : Result Std.I64) = ok t') (hl : (l + 1#usize : Result Std.Usize) = ok l') :
    Aegis.AlternateDigitSum.alternate_digit_sum_loop0 t l =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop0 t' l' := by
  conv_lhs => unfold Aegis.AlternateDigitSum.alternate_digit_sum_loop0
  rw [Aeneas.Std.loop.eq_1]
  simp only [Aegis.AlternateDigitSum.alternate_digit_sum_loop0.body, if_pos h]
  rw [hl, ht]
  simp only [bind_ok]
  rfl

/-- Concrete I64 division facts used in the digit computation. -/
theorem div10_987654321 : ((987654321#i64) / (10#i64) : Result Std.I64) = ok (98765432#i64) := by
  have h : ((987654321#i64) / (10#i64) : Result Std.I64) = IScalar.div (987654321#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl

theorem div10_98765432 : ((98765432#i64) / (10#i64) : Result Std.I64) = ok (9876543#i64) := by
  have h : ((98765432#i64) / (10#i64) : Result Std.I64) = IScalar.div (98765432#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl

theorem div10_9876543 : ((9876543#i64) / (10#i64) : Result Std.I64) = ok (987654#i64) := by
  have h : ((9876543#i64) / (10#i64) : Result Std.I64) = IScalar.div (9876543#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl

theorem div10_987654 : ((987654#i64) / (10#i64) : Result Std.I64) = ok (98765#i64) := by
  have h : ((987654#i64) / (10#i64) : Result Std.I64) = IScalar.div (987654#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl

theorem div10_98765 : ((98765#i64) / (10#i64) : Result Std.I64) = ok (9876#i64) := by
  have h : ((98765#i64) / (10#i64) : Result Std.I64) = IScalar.div (98765#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl

theorem div10_9876 : ((9876#i64) / (10#i64) : Result Std.I64) = ok (987#i64) := by
  have h : ((9876#i64) / (10#i64) : Result Std.I64) = IScalar.div (9876#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl

theorem div10_987 : ((987#i64) / (10#i64) : Result Std.I64) = ok (98#i64) := by
  have h : ((987#i64) / (10#i64) : Result Std.I64) = IScalar.div (987#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl

theorem div10_98 : ((98#i64) / (10#i64) : Result Std.I64) = ok (9#i64) := by
  have h : ((98#i64) / (10#i64) : Result Std.I64) = IScalar.div (98#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl

theorem div10_9 : ((9#i64) / (10#i64) : Result Std.I64) = ok (0#i64) := by
  have h : ((9#i64) / (10#i64) : Result Std.I64) = IScalar.div (9#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl

/-- Concrete UScalar `x + 1` facts for small x. -/
theorem uscalar_succ_lit (a : ℕ) (h : a + 1 < 2 ^ 32) :
    (a#usize + 1#usize : Result Std.Usize) = ok ((a + 1)#usize) :=
  uscalar_add_lit a 1 (a + 1) rfl h

theorem zero_lt_nine : (987654321#i64 : Std.I64) > 0#i64 := by decide
theorem zero_lt_eight : (98765432#i64 : Std.I64) > 0#i64 := by decide
theorem zero_lt_seven : (9876543#i64 : Std.I64) > 0#i64 := by decide
theorem zero_lt_six : (987654#i64 : Std.I64) > 0#i64 := by decide
theorem zero_lt_five : (98765#i64 : Std.I64) > 0#i64 := by decide
theorem zero_lt_four : (9876#i64 : Std.I64) > 0#i64 := by decide
theorem zero_lt_three : (987#i64 : Std.I64) > 0#i64 := by decide
theorem zero_lt_two : (98#i64 : Std.I64) > 0#i64 := by decide
theorem zero_lt_one : (9#i64 : Std.I64) > 0#i64 := by decide

/-- loop0 computes the number of digits: 9. -/
theorem loop0_compute :
    Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (987654321#i64) (0#usize) = ok (9#usize) := by
  have s0 : Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (987654321#i64) (0#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (98765432#i64) (1#usize) :=
    loop0_one_step _ _ zero_lt_nine _ _ div10_987654321 (by have := uscalar_succ_lit 0 (by norm_num); simpa using this)
  have s1 : Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (98765432#i64) (1#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (9876543#i64) (2#usize) :=
    loop0_one_step _ _ zero_lt_eight _ _ div10_98765432 (by have := uscalar_succ_lit 1 (by norm_num); simpa using this)
  have s2 : Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (9876543#i64) (2#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (987654#i64) (3#usize) :=
    loop0_one_step _ _ zero_lt_seven _ _ div10_9876543 (by have := uscalar_succ_lit 2 (by norm_num); simpa using this)
  have s3 : Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (987654#i64) (3#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (98765#i64) (4#usize) :=
    loop0_one_step _ _ zero_lt_six _ _ div10_987654 (by have := uscalar_succ_lit 3 (by norm_num); simpa using this)
  have s4 : Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (98765#i64) (4#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (9876#i64) (5#usize) :=
    loop0_one_step _ _ zero_lt_five _ _ div10_98765 (by have := uscalar_succ_lit 4 (by norm_num); simpa using this)
  have s5 : Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (9876#i64) (5#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (987#i64) (6#usize) :=
    loop0_one_step _ _ zero_lt_four _ _ div10_9876 (by have := uscalar_succ_lit 5 (by norm_num); simpa using this)
  have s6 : Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (987#i64) (6#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (98#i64) (7#usize) :=
    loop0_one_step _ _ zero_lt_three _ _ div10_987 (by have := uscalar_succ_lit 6 (by norm_num); simpa using this)
  have s7 : Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (98#i64) (7#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (9#i64) (8#usize) :=
    loop0_one_step _ _ zero_lt_two _ _ div10_98 (by have := uscalar_succ_lit 7 (by norm_num); simpa using this)
  have s8 : Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (9#i64) (8#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (0#i64) (9#usize) :=
    loop0_one_step _ _ zero_lt_one _ _ div10_9 (by have := uscalar_succ_lit 8 (by norm_num); simpa using this)
  have s9 : Aegis.AlternateDigitSum.alternate_digit_sum_loop0 (0#i64) (9#usize) = ok (9#usize) := by
    conv_lhs => unfold Aegis.AlternateDigitSum.alternate_digit_sum_loop0
    rw [Aeneas.Std.loop.eq_1]
    simp only [Aegis.AlternateDigitSum.alternate_digit_sum_loop0.body, if_neg (by decide : ¬ (0#i64 : Std.I64) > 0#i64)]
    rw [bind_ok]
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]

/-- One unfolding step of loop1 on concrete values. -/
theorem loop1_one_step (len : Std.Usize) (divisor : Std.I64) (j : Std.Usize)
    (h : j < len) (divisor' : Std.I64) (j' : Std.Usize)
    (hd : (divisor * 10#i64 : Result Std.I64) = ok divisor') (hj : (j + 1#usize : Result Std.Usize) = ok j') :
    Aegis.AlternateDigitSum.alternate_digit_sum_loop1 len divisor j =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop1 len divisor' j' := by
  conv_lhs => unfold Aegis.AlternateDigitSum.alternate_digit_sum_loop1
  rw [Aeneas.Std.loop.eq_1]
  simp only [Aegis.AlternateDigitSum.alternate_digit_sum_loop1.body, if_pos h]
  rw [hj, hd]
  simp only [bind_ok]
  rfl

/-- Concrete I64 multiplication facts used in loop1. -/
theorem mul10_1 : ((1#i64) * (10#i64) : Result Std.I64) = ok (10#i64) := by
  have h : ((1#i64) * (10#i64) : Result Std.I64) = IScalar.mul (1#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.mul; norm_num; rfl
theorem mul10_10 : ((10#i64) * (10#i64) : Result Std.I64) = ok (100#i64) := by
  have h : ((10#i64) * (10#i64) : Result Std.I64) = IScalar.mul (10#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.mul; norm_num; rfl
theorem mul10_100 : ((100#i64) * (10#i64) : Result Std.I64) = ok (1000#i64) := by
  have h : ((100#i64) * (10#i64) : Result Std.I64) = IScalar.mul (100#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.mul; norm_num; rfl
theorem mul10_1000 : ((1000#i64) * (10#i64) : Result Std.I64) = ok (10000#i64) := by
  have h : ((1000#i64) * (10#i64) : Result Std.I64) = IScalar.mul (1000#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.mul; norm_num; rfl
theorem mul10_10000 : ((10000#i64) * (10#i64) : Result Std.I64) = ok (100000#i64) := by
  have h : ((10000#i64) * (10#i64) : Result Std.I64) = IScalar.mul (10000#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.mul; norm_num; rfl
theorem mul10_100000 : ((100000#i64) * (10#i64) : Result Std.I64) = ok (1000000#i64) := by
  have h : ((100000#i64) * (10#i64) : Result Std.I64) = IScalar.mul (100000#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.mul; norm_num; rfl
theorem mul10_1000000 : ((1000000#i64) * (10#i64) : Result Std.I64) = ok (10000000#i64) := by
  have h : ((1000000#i64) * (10#i64) : Result Std.I64) = IScalar.mul (1000000#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.mul; norm_num; rfl
theorem mul10_10000000 : ((10000000#i64) * (10#i64) : Result Std.I64) = ok (100000000#i64) := by
  have h : ((10000000#i64) * (10#i64) : Result Std.I64) = IScalar.mul (10000000#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.mul; norm_num; rfl

/-- loop1 computes divisor = 10^8 = 100000000. -/
theorem loop1_compute :
    Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (1#i64) (1#usize) = ok (100000000#i64) := by
  have len9 : (1#usize : Std.Usize) < 9#usize := by decide
  have len8 : (2#usize : Std.Usize) < 9#usize := by decide
  have len7 : (3#usize : Std.Usize) < 9#usize := by decide
  have len6 : (4#usize : Std.Usize) < 9#usize := by decide
  have len5 : (5#usize : Std.Usize) < 9#usize := by decide
  have len4 : (6#usize : Std.Usize) < 9#usize := by decide
  have len3 : (7#usize : Std.Usize) < 9#usize := by decide
  have len2 : (8#usize : Std.Usize) < 9#usize := by decide
  have s0 : Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (1#i64) (1#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (10#i64) (2#usize) :=
    loop1_one_step _ _ _ len9 _ _ mul10_1 (by have := uscalar_succ_lit 1 (by norm_num); simpa using this)
  have s1 : Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (10#i64) (2#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (100#i64) (3#usize) :=
    loop1_one_step _ _ _ len8 _ _ mul10_10 (by have := uscalar_succ_lit 2 (by norm_num); simpa using this)
  have s2 : Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (100#i64) (3#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (1000#i64) (4#usize) :=
    loop1_one_step _ _ _ len7 _ _ mul10_100 (by have := uscalar_succ_lit 3 (by norm_num); simpa using this)
  have s3 : Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (1000#i64) (4#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (10000#i64) (5#usize) :=
    loop1_one_step _ _ _ len6 _ _ mul10_1000 (by have := uscalar_succ_lit 4 (by norm_num); simpa using this)
  have s4 : Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (10000#i64) (5#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (100000#i64) (6#usize) :=
    loop1_one_step _ _ _ len5 _ _ mul10_10000 (by have := uscalar_succ_lit 5 (by norm_num); simpa using this)
  have s5 : Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (100000#i64) (6#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (1000000#i64) (7#usize) :=
    loop1_one_step _ _ _ len4 _ _ mul10_100000 (by have := uscalar_succ_lit 6 (by norm_num); simpa using this)
  have s6 : Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (1000000#i64) (7#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (10000000#i64) (8#usize) :=
    loop1_one_step _ _ _ len3 _ _ mul10_1000000 (by have := uscalar_succ_lit 7 (by norm_num); simpa using this)
  have s7 : Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (10000000#i64) (8#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (100000000#i64) (9#usize) :=
    loop1_one_step _ _ _ len2 _ _ mul10_10000000 (by have := uscalar_succ_lit 8 (by norm_num); simpa using this)
  have s8 : Aegis.AlternateDigitSum.alternate_digit_sum_loop1 (9#usize) (100000000#i64) (9#usize) = ok (100000000#i64) := by
    conv_lhs => unfold Aegis.AlternateDigitSum.alternate_digit_sum_loop1
    rw [Aeneas.Std.loop.eq_1]
    simp only [Aegis.AlternateDigitSum.alternate_digit_sum_loop1.body, if_neg (by decide : ¬ ((9#usize : Std.Usize) < 9#usize))]
    rw [bind_ok]
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8]

/-- One unfolding step of loop2 on concrete values. -/
theorem loop2_one_step (n : Std.I64) (len : Std.Usize) (divisor : Std.I64) (sum : Std.I64)
    (i : Std.Usize) (h : i < len)
    (i1 : Std.I64) (digit : Std.I64) (i2 : Std.Usize) (sum1 : Std.I64) (divisor1 : Std.I64)
    (i3 : Std.Usize)
    (hi1 : (n / divisor : Result Std.I64) = ok i1) (hdig : (i1 % 10#i64 : Result Std.I64) = ok digit)
    (hi2 : (i % 2#usize : Result Std.Usize) = ok i2)
    (hsum : ((if i2 = 0#usize then sum + digit else sum - digit) : Result Std.I64) = ok sum1)
    (hdiv1 : (divisor / 10#i64 : Result Std.I64) = ok divisor1)
    (hi3 : (i + 1#usize : Result Std.Usize) = ok i3) :
    Aegis.AlternateDigitSum.alternate_digit_sum_loop2 n len divisor sum i =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop2 n len divisor1 sum1 i3 := by
  conv_lhs => unfold Aegis.AlternateDigitSum.alternate_digit_sum_loop2; rw [Aeneas.Std.loop.eq_1]
  simp only [Aegis.AlternateDigitSum.alternate_digit_sum_loop2.body, if_pos h]
  rw [hi1, bind_ok, hdig, bind_ok, hi2, bind_ok, hsum, bind_ok, hdiv1, bind_ok, hi3, bind_ok]
  conv_rhs => unfold Aegis.AlternateDigitSum.alternate_digit_sum_loop2
  simp only [bind_ok, Aegis.AlternateDigitSum.alternate_digit_sum_loop2.body]

/-- Concrete `n / divisor` facts for loop2. -/
theorem ndiv_100000000 : ((987654321#i64) / (100000000#i64) : Result Std.I64) = ok (9#i64) := by
  have h : ((987654321#i64) / (100000000#i64) : Result Std.I64) = IScalar.div (987654321#i64) (100000000#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ndiv_10000000 : ((987654321#i64) / (10000000#i64) : Result Std.I64) = ok (98#i64) := by
  have h : ((987654321#i64) / (10000000#i64) : Result Std.I64) = IScalar.div (987654321#i64) (10000000#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ndiv_1000000 : ((987654321#i64) / (1000000#i64) : Result Std.I64) = ok (987#i64) := by
  have h : ((987654321#i64) / (1000000#i64) : Result Std.I64) = IScalar.div (987654321#i64) (1000000#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ndiv_100000 : ((987654321#i64) / (100000#i64) : Result Std.I64) = ok (9876#i64) := by
  have h : ((987654321#i64) / (100000#i64) : Result Std.I64) = IScalar.div (987654321#i64) (100000#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ndiv_10000 : ((987654321#i64) / (10000#i64) : Result Std.I64) = ok (98765#i64) := by
  have h : ((987654321#i64) / (10000#i64) : Result Std.I64) = IScalar.div (987654321#i64) (10000#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ndiv_1000 : ((987654321#i64) / (1000#i64) : Result Std.I64) = ok (987654#i64) := by
  have h : ((987654321#i64) / (1000#i64) : Result Std.I64) = IScalar.div (987654321#i64) (1000#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ndiv_100 : ((987654321#i64) / (100#i64) : Result Std.I64) = ok (9876543#i64) := by
  have h : ((987654321#i64) / (100#i64) : Result Std.I64) = IScalar.div (987654321#i64) (100#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ndiv_10 : ((987654321#i64) / (10#i64) : Result Std.I64) = ok (98765432#i64) := by
  have h : ((987654321#i64) / (10#i64) : Result Std.I64) = IScalar.div (987654321#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ndiv_1 : ((987654321#i64) / (1#i64) : Result Std.I64) = ok (987654321#i64) := by
  have h : ((987654321#i64) / (1#i64) : Result Std.I64) = IScalar.div (987654321#i64) (1#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl

/-- Concrete `divisor / 10` facts for loop2. -/
theorem ddiv_100000000 : ((100000000#i64) / (10#i64) : Result Std.I64) = ok (10000000#i64) := by
  have h : ((100000000#i64) / (10#i64) : Result Std.I64) = IScalar.div (100000000#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ddiv_10000000 : ((10000000#i64) / (10#i64) : Result Std.I64) = ok (1000000#i64) := by
  have h : ((10000000#i64) / (10#i64) : Result Std.I64) = IScalar.div (10000000#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ddiv_1000000 : ((1000000#i64) / (10#i64) : Result Std.I64) = ok (100000#i64) := by
  have h : ((1000000#i64) / (10#i64) : Result Std.I64) = IScalar.div (1000000#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ddiv_100000 : ((100000#i64) / (10#i64) : Result Std.I64) = ok (10000#i64) := by
  have h : ((100000#i64) / (10#i64) : Result Std.I64) = IScalar.div (100000#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ddiv_10000 : ((10000#i64) / (10#i64) : Result Std.I64) = ok (1000#i64) := by
  have h : ((10000#i64) / (10#i64) : Result Std.I64) = IScalar.div (10000#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ddiv_1000 : ((1000#i64) / (10#i64) : Result Std.I64) = ok (100#i64) := by
  have h : ((1000#i64) / (10#i64) : Result Std.I64) = IScalar.div (1000#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ddiv_100 : ((100#i64) / (10#i64) : Result Std.I64) = ok (10#i64) := by
  have h : ((100#i64) / (10#i64) : Result Std.I64) = IScalar.div (100#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ddiv_10 : ((10#i64) / (10#i64) : Result Std.I64) = ok (1#i64) := by
  have h : ((10#i64) / (10#i64) : Result Std.I64) = IScalar.div (10#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl
theorem ddiv_1 : ((1#i64) / (10#i64) : Result Std.I64) = ok (0#i64) := by
  have h : ((1#i64) / (10#i64) : Result Std.I64) = IScalar.div (1#i64) (10#i64) := rfl
  rw [h]; unfold IScalar.div; norm_num; rfl

/-- Concrete `i1 % 10` facts for loop2. -/
theorem mod_9 : ((9#i64) % (10#i64) : Result Std.I64) = ok (9#i64) := by rfl
theorem mod_98 : ((98#i64) % (10#i64) : Result Std.I64) = ok (8#i64) := by rfl
theorem mod_987 : ((987#i64) % (10#i64) : Result Std.I64) = ok (7#i64) := by rfl
theorem mod_9876 : ((9876#i64) % (10#i64) : Result Std.I64) = ok (6#i64) := by rfl
theorem mod_98765 : ((98765#i64) % (10#i64) : Result Std.I64) = ok (5#i64) := by rfl
theorem mod_987654 : ((987654#i64) % (10#i64) : Result Std.I64) = ok (4#i64) := by rfl
theorem mod_9876543 : ((9876543#i64) % (10#i64) : Result Std.I64) = ok (3#i64) := by rfl
theorem mod_98765432 : ((98765432#i64) % (10#i64) : Result Std.I64) = ok (2#i64) := by rfl
theorem mod_987654321 : ((987654321#i64) % (10#i64) : Result Std.I64) = ok (1#i64) := by rfl

/-- Concrete `i % 2` facts for loop2. -/
theorem mod2_0 : ((0#usize) % (2#usize) : Result Std.Usize) = ok (0#usize) := by rfl
theorem mod2_1 : ((1#usize) % (2#usize) : Result Std.Usize) = ok (1#usize) := by rfl
theorem mod2_2 : ((2#usize) % (2#usize) : Result Std.Usize) = ok (0#usize) := by rfl
theorem mod2_3 : ((3#usize) % (2#usize) : Result Std.Usize) = ok (1#usize) := by rfl
theorem mod2_4 : ((4#usize) % (2#usize) : Result Std.Usize) = ok (0#usize) := by rfl
theorem mod2_5 : ((5#usize) % (2#usize) : Result Std.Usize) = ok (1#usize) := by rfl
theorem mod2_6 : ((6#usize) % (2#usize) : Result Std.Usize) = ok (0#usize) := by rfl
theorem mod2_7 : ((7#usize) % (2#usize) : Result Std.Usize) = ok (1#usize) := by rfl
theorem mod2_8 : ((8#usize) % (2#usize) : Result Std.Usize) = ok (0#usize) := by rfl

theorem lt_9_zero : (0#usize : Std.Usize) < 9#usize := by decide
theorem lt_9_one : (1#usize : Std.Usize) < 9#usize := by decide
theorem lt_9_two : (2#usize : Std.Usize) < 9#usize := by decide
theorem lt_9_three : (3#usize : Std.Usize) < 9#usize := by decide
theorem lt_9_four : (4#usize : Std.Usize) < 9#usize := by decide
theorem lt_9_five : (5#usize : Std.Usize) < 9#usize := by decide
theorem lt_9_six : (6#usize : Std.Usize) < 9#usize := by decide
theorem lt_9_seven : (7#usize : Std.Usize) < 9#usize := by decide
theorem lt_9_eight : (8#usize : Std.Usize) < 9#usize := by decide

/-- loop2 computes the alternating digit sum = 5. -/
theorem loop2_compute :
    Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
      (100000000#i64) (0#i64) (0#usize) = ok (5#i64) := by
  have s0 : Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
      (100000000#i64) (0#i64) (0#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
        (10000000#i64) (9#i64) (1#usize) :=
    loop2_one_step _ _ _ _ _ lt_9_zero _ _ _ _ _ _
      ndiv_100000000 mod_9 mod2_0 (by rw [if_pos (by rfl)]; rfl) ddiv_100000000
      (by have := uscalar_succ_lit 0 (by norm_num); simpa using this)
  have s1 : Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
      (10000000#i64) (9#i64) (1#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
        (1000000#i64) (1#i64) (2#usize) :=
    loop2_one_step _ _ _ _ _ lt_9_one _ _ _ _ _ _
      ndiv_10000000 mod_98 mod2_1 (by rw [if_neg (by decide)]; rfl) ddiv_10000000
      (by have := uscalar_succ_lit 1 (by norm_num); simpa using this)
  have s2 : Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
      (1000000#i64) (1#i64) (2#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
        (100000#i64) (8#i64) (3#usize) :=
    loop2_one_step _ _ _ _ _ lt_9_two _ _ _ _ _ _
      ndiv_1000000 mod_987 mod2_2 (by rw [if_pos (by rfl)]; rfl) ddiv_1000000
      (by have := uscalar_succ_lit 2 (by norm_num); simpa using this)
  have s3 : Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
      (100000#i64) (8#i64) (3#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
        (10000#i64) (2#i64) (4#usize) :=
    loop2_one_step _ _ _ _ _ lt_9_three _ _ _ _ _ _
      ndiv_100000 mod_9876 mod2_3 (by rw [if_neg (by decide)]; rfl) ddiv_100000
      (by have := uscalar_succ_lit 3 (by norm_num); simpa using this)
  have s4 : Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
      (10000#i64) (2#i64) (4#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
        (1000#i64) (7#i64) (5#usize) :=
    loop2_one_step _ _ _ _ _ lt_9_four _ _ _ _ _ _
      ndiv_10000 mod_98765 mod2_4 (by rw [if_pos (by rfl)]; rfl) ddiv_10000
      (by have := uscalar_succ_lit 4 (by norm_num); simpa using this)
  have s5 : Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
      (1000#i64) (7#i64) (5#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
        (100#i64) (3#i64) (6#usize) :=
    loop2_one_step _ _ _ _ _ lt_9_five _ _ _ _ _ _
      ndiv_1000 mod_987654 mod2_5 (by rw [if_neg (by decide)]; rfl) ddiv_1000
      (by have := uscalar_succ_lit 5 (by norm_num); simpa using this)
  have s6 : Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
      (100#i64) (3#i64) (6#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
        (10#i64) (6#i64) (7#usize) :=
    loop2_one_step _ _ _ _ _ lt_9_six _ _ _ _ _ _
      ndiv_100 mod_9876543 mod2_6 (by rw [if_pos (by rfl)]; rfl) ddiv_100
      (by have := uscalar_succ_lit 6 (by norm_num); simpa using this)
  have s7 : Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
      (10#i64) (6#i64) (7#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
        (1#i64) (4#i64) (8#usize) :=
    loop2_one_step _ _ _ _ _ lt_9_seven _ _ _ _ _ _
      ndiv_10 mod_98765432 mod2_7 (by rw [if_neg (by decide)]; rfl) ddiv_10
      (by have := uscalar_succ_lit 7 (by norm_num); simpa using this)
  have s8 : Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
      (1#i64) (4#i64) (8#usize) =
      Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
        (0#i64) (5#i64) (9#usize) :=
    loop2_one_step _ _ _ _ _ lt_9_eight _ _ _ _ _ _
      ndiv_1 mod_987654321 mod2_8 (by rw [if_pos (by rfl)]; rfl) ddiv_1
      (by have := uscalar_succ_lit 8 (by norm_num); simpa using this)
  have s9 : Aegis.AlternateDigitSum.alternate_digit_sum_loop2 (987654321#i64) (9#usize)
      (0#i64) (5#i64) (9#usize) = ok (5#i64) := by
    conv_lhs => unfold Aegis.AlternateDigitSum.alternate_digit_sum_loop2
    rw [Aeneas.Std.loop.eq_1]
    simp only [Aegis.AlternateDigitSum.alternate_digit_sum_loop2.body,
      if_neg (by decide : ¬ ((9#usize : Std.Usize) < 9#usize))]
    rw [bind_ok]
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]

/-- The full function computes the alternating digit sum of 987654321 to be 5. -/
theorem alternate_digit_sum_compute :
    Aegis.AlternateDigitSum.alternate_digit_sum (987654321#i64) = ok (5#i64) := by
  unfold Aegis.AlternateDigitSum.alternate_digit_sum
  rw [loop0_compute, bind_ok, loop1_compute, bind_ok, loop2_compute]

end AegisAux

end -- Aegis.AlternateDigitSum.Axe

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
    sorry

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
    obtain ⟨bv⟩ := n
    refine ⟨(⟨5⟩ : Std.I64), ?_, ?_⟩
    · have hbv : bv = (⟨987654321⟩ : Std.I64).val := by
        apply BitVec.eq_of_toInt_eq
        have hb : bv.toInt = 987654321 := hn
        rw [hb]
        decide
      have hstr : (⟨bv⟩ : Std.I64) = (987654321#i64 : Std.I64) := by
        congr 1
      show Aegis.AlternateDigitSum.alternate_digit_sum (⟨bv⟩ : Std.I64) = ok (⟨5⟩ : Std.I64)
      rw [hstr]
      exact AegisAux.alternate_digit_sum_compute
    · rfl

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
