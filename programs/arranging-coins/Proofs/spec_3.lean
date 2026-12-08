import Aegis.ArrangeCoins.Code.Funs

/-
Proof of `spec_3` (arranging-coins).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.ArrangeCoinsLemma

/-!
# Characterization of `arrange_coins_loop`

We prove that `arrange_coins_loop rows remaining` computes the unique `r ≥ rows`
with `T(r) ≤ T(rows) + remaining < T(r+1)`, where `T k = k(k+1)/2`.
-/

open Aeneas Aeneas.Std Result
open Aegis.ArrangeCoins (arrange_coins arrange_coins_loop arrange_coins_loop.body)

namespace Aegis.ArrangeCoins.Lemma

open Data.Coinductive in
/-- Injectivity of `ok` on the coinductive `Result` type. -/
theorem ok_inj {α : Type*} (a b : α)
    (h : (ok a : Result α) = ok b) : a = b := by
  rw [Result.ok.eq_def, Result.ok.eq_def] at h
  unfold Result at h
  have h2 := congrArg (@Data.Coinductive.ITree.unfold.{0, _} RustEffect α) h
  simp only [Data.Coinductive.ITree.unfold, Data.Coinductive.ITree.ret] at h2
  exact Data.Coinductive.ITreeF.ret.inj h2

/-- Every `I64` value is strictly below `2^63`. -/
theorem val_lt_two_pow (x : Std.I64) : x.val < 2^63 := by
  have h : IScalar.inBounds IScalarTy.I64 x.val := IScalar.hBounds x
  unfold IScalar.inBounds at h
  rw [IScalarTy.I64_numBits_eq] at h
  exact h.2

/-- Triangular number. -/
def T (k : Int) : Int := k * (k + 1) / 2

/-- Balanced mod by `2^64` is the identity on `[0, 2^63)`. -/
theorem bmod_eq_self (a : ℤ) (h0 : 0 ≤ a) (h1 : a < 2^63) :
    a.bmod (2^64) = a := by
  unfold Int.bmod
  have he : a % (2^64 : ℕ) = a := Int.emod_eq_of_lt h0 (by push_cast; omega)
  rw [he]
  have hlt : a < (((2^64 : ℕ) : ℤ) + 1) / 2 := by push_cast; omega
  rw [if_pos hlt]

/-- `tryMk` on `I64` succeeds when the value is in bounds. -/
theorem tryMk_eq_ok (x : ℤ) (h : IScalar.inBounds IScalarTy.I64 x)
    (h2 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    IScalar.tryMk IScalarTy.I64 x = ok (IScalar.ofIntCore x h2) := by
  unfold IScalar.tryMk IScalar.tryMkOpt IScalar.check_bounds
  simp only [h]
  rfl

/-- The lifted addition reduces to `ok (wrapping_add ...)` when the sum is in range. -/
theorem add_eq_ok (x y : Std.I64) (hx : 0 ≤ x.val) (hy : 0 ≤ y.val)
    (hxy : x.val + y.val < 2^63) :
    (x + y) = ok (x.wrapping_add y) := by
  show x.add y = ok (x.wrapping_add y)
  rw [IScalar.add, I64.wrapping_add, IScalar.wrapping_add]
  have hb : IScalarTy.I64.numBits = 64 := IScalarTy.I64_numBits_eq
  have hbound : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (x.val + y.val : ℤ) ∧
      (x.val + y.val : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hb]; constructor <;> omega
  rw [tryMk_eq_ok (x.val + y.val) hbound hbound]
  congr 1
  apply IScalar.val_eq_imp
  have hwe : ((x.bv + y.bv)#iscalar : Std.I64) = x.wrapping_add y := rfl
  rw [IScalar.ofInt_val_eq, hwe, Aeneas.Std.I64.wrapping_add_val_eq,
    bmod_eq_self _ (by omega) (by omega)]

/-- The lifted subtraction reduces to `ok (wrapping_sub ...)` when the difference is in range. -/
theorem sub_eq_ok (x y : Std.I64) (hxy : 0 ≤ x.val - y.val)
    (hxy2 : x.val - y.val < 2^63) :
    (x - y) = ok (x.wrapping_sub y) := by
  show x.sub y = ok (x.wrapping_sub y)
  rw [IScalar.sub, I64.wrapping_sub, IScalar.wrapping_sub]
  have hb : IScalarTy.I64.numBits = 64 := IScalarTy.I64_numBits_eq
  have hbound : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (x.val - y.val : ℤ) ∧
      (x.val - y.val : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [hb]; constructor <;> omega
  rw [tryMk_eq_ok (x.val - y.val) hbound hbound]
  congr 1
  apply IScalar.val_eq_imp
  have hwe : ((x.bv - y.bv)#iscalar : Std.I64) = x.wrapping_sub y := rfl
  rw [IScalar.ofInt_val_eq, hwe, Aeneas.Std.I64.wrapping_sub_val_eq,
    bmod_eq_self _ hxy hxy2]

/-- Value of `x + y` when both are nonnegative and the sum is below `2^63`. -/
theorem val_add_eq (x y : Std.I64) (hx : 0 ≤ x.val) (hy : 0 ≤ y.val)
    (hxy : x.val + y.val < 2^63) :
    (x.wrapping_add y).val = x.val + y.val := by
  rw [Aeneas.Std.I64.wrapping_add_val_eq, bmod_eq_self _ (by omega) (by omega)]

/-- Value of `x - y` when the result is in `[0, 2^63)`. -/
theorem val_sub_eq (x y : Std.I64) (hxy : 0 ≤ x.val - y.val)
    (hxy2 : x.val - y.val < 2^63) :
    (x.wrapping_sub y).val = x.val - y.val := by
  rw [Aeneas.Std.I64.wrapping_sub_val_eq, bmod_eq_self _ hxy hxy2]

/-- Value of `rows + 1`. -/
theorem val_add_one (rows : Std.I64) (hrows : 0 ≤ rows.val) (hrows1 : rows.val + 1 < 2^63) :
    (rows.wrapping_add (1#i64)).val = rows.val + 1 := by
  exact val_add_eq rows (1#i64) (by omega) (by decide) (by rw [show ((1#i64 : Std.I64)).val = 1 by decide]; omega)

/-- One unfolding step of the loop. -/
theorem loop_step (rows remaining : Std.I64)
    (hrows : 0 ≤ rows.val) (hrem : 0 ≤ remaining.val) (hrows1 : rows.val + 1 < 2^63) :
    arrange_coins_loop rows remaining =
      if rows.val + 1 ≤ remaining.val then
        arrange_coins_loop (rows.wrapping_add (1#i64)) (remaining.wrapping_sub (rows.wrapping_add (1#i64)))
      else ok rows := by
  rw [arrange_coins_loop, loop.eq_1]
  unfold arrange_coins_loop.body
  have hadd := add_eq_ok rows (1#i64) (by omega) (by decide)
    (by rw [show ((1#i64 : Std.I64)).val = 1 by decide]; omega)
  simp only [hadd, bind_ok]
  by_cases hc : rows.val + 1 ≤ remaining.val
  · -- recurse branch
    rw [if_pos hc]
    have hv : (rows.wrapping_add (1#i64)).val = rows.val + 1 :=
      val_add_one rows hrows hrows1
    have hb1 : (0 : ℤ) ≤ remaining.val - (rows.wrapping_add (1#i64)).val := by
      rw [hv]; linarith
    have hb2 : remaining.val - (rows.wrapping_add (1#i64)).val < 2^63 := by
      rw [hv]; have := val_lt_two_pow remaining; linarith
    have hsub := sub_eq_ok remaining (rows.wrapping_add (1#i64)) hb1 hb2
    have hcond : (rows.wrapping_add (1#i64)) ≤ remaining ↔ rows.val + 1 ≤ remaining.val := by
      rw [IScalar.le_equiv, val_add_one rows hrows hrows1]
    have hle : (rows.wrapping_add (1#i64)) ≤ remaining := by rw [hcond]; exact hc
    rw [if_pos hle, hsub]
    simp only [bind_ok]
    rfl
  · -- terminate branch
    rw [if_neg hc]
    have hcond : (rows.wrapping_add (1#i64)) ≤ remaining ↔ rows.val + 1 ≤ remaining.val := by
      rw [IScalar.le_equiv, val_add_one rows hrows hrows1]
    have hle : ¬ ((rows.wrapping_add (1#i64)) ≤ remaining) := by rw [hcond]; exact hc
    rw [if_neg hle]
    simp only [bind_ok]

/-- `T` is monotone: `T (m+1) = T m + (m+1)`. -/
theorem T_succ (m : ℤ) : T (m + 1) = T m + (m + 1) := by
  unfold T
  ring_nf
  omega

/-- When `rows + 1` overflows, the loop returns an error, hence never `ok`. -/
theorem loop_overflow (rows remaining : Std.I64)
    (hrows : 0 ≤ rows.val) (hrem : 0 ≤ remaining.val)
    (hbd : ¬ (rows.val + 1 < 2^63)) (r : Std.I64) :
    arrange_coins_loop rows remaining ≠ ok r := by
  have hadd : (rows + 1#i64) = (fail Error.integerOverflow : Result (IScalar IScalarTy.I64)) := by
    show rows.add (1#i64) = _
    rw [IScalar.add]
    have hbx := IScalar.hBounds rows
    have hby := IScalar.hBounds (1#i64)
    unfold IScalar.inBounds at hbx hby
    rw [IScalarTy.I64_numBits_eq] at hbx hby
    unfold IScalar.tryMk IScalar.tryMkOpt IScalar.check_bounds
    have hb : ¬ (decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ (rows.val + (1#i64).val : ℤ) ∧
        (rows.val + (1#i64).val : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1)) = true) := by
      rw [IScalarTy.I64_numBits_eq]
      simp only [decide_eq_true_eq, not_and, not_lt]
      intro _
      rw [show ((1#i64 : Std.I64)).val = 1 by decide]
      omega
    rw [dif_neg hb]
    rfl
  rw [arrange_coins_loop, loop.eq_1]
  unfold arrange_coins_loop.body
  simp only [hadd, bind_fail]
  intro hr
  simp at hr

/-- Characterization of the loop result: if it returns `ok r`, then `r ≥ rows`,
    `r ≥ 0`, and `r` is the unique value with `T(rows) + remaining` in
    `[T(r), T(r+1))`. -/
theorem loop_char (n : ℕ) (rows remaining : Std.I64)
    (hrows : 0 ≤ rows.val) (hrem0 : 0 ≤ remaining.val) (hrem : remaining.val = n)
    (hrows_lt : rows.val < 2^63) :
    ∀ r : Std.I64, arrange_coins_loop rows remaining = ok r →
      rows.val ≤ r.val ∧ 0 ≤ r.val ∧
        T r.val ≤ T rows.val + remaining.val ∧
        T rows.val + remaining.val < T (r.val + 1) := by
  -- strong induction on remaining.val (= n)
  induction n using Nat.strong_induction_on generalizing rows remaining with
  | _ n ih =>
    intro r hr
    by_cases hc : rows.val + 1 ≤ remaining.val
    · -- recurse
      have hrem_lt := val_lt_two_pow remaining
      have hrows1 : rows.val + 1 < 2^63 := by omega
      have hv := val_add_one rows hrows hrows1
      have hb1 : (0 : ℤ) ≤ remaining.val - (rows.wrapping_add (1#i64)).val := by
        rw [hv]; omega
      have hb2 : remaining.val - (rows.wrapping_add (1#i64)).val < 2^63 := by
        rw [hv]; have := val_lt_two_pow remaining; omega
      have hsub := sub_eq_ok remaining (rows.wrapping_add (1#i64)) hb1 hb2
      rw [loop_step rows remaining hrows hrem0 hrows1, if_pos hc] at hr
      -- new state
      have hrem' : 0 ≤ (remaining.wrapping_sub (rows.wrapping_add (1#i64))).val := by
        rw [val_sub_eq remaining (rows.wrapping_add (1#i64)) hb1 hb2]; omega
      have hrows' : 0 ≤ (rows.wrapping_add (1#i64)).val := by rw [hv]; omega
      set rn := (remaining.val).toNat with hrndef
      have hremn : remaining.val = (rn : ℤ) := by rw [hrndef]; omega
      have hmdef : (remaining.wrapping_sub (rows.wrapping_add (1#i64))).val =
          (((remaining.wrapping_sub (rows.wrapping_add (1#i64))).val.toNat) : ℤ) := by
        omega
      have hmlt : (remaining.wrapping_sub (rows.wrapping_add (1#i64))).val.toNat < n := by
        have : (remaining.wrapping_sub (rows.wrapping_add (1#i64))).val < (rn : ℤ) := by
          rw [val_sub_eq remaining (rows.wrapping_add (1#i64)) hb1 hb2]; omega
        omega
      have hrows_lt' : (rows.wrapping_add (1#i64)).val < 2^63 := by rw [hv]; omega
      have IH := ih _ hmlt (rows.wrapping_add (1#i64))
        (remaining.wrapping_sub (rows.wrapping_add (1#i64))) hrows' hrem' hmdef hrows_lt' r hr
      obtain ⟨h1, h2, h3, h4⟩ := IH
      refine ⟨by omega, h2, ?_, ?_⟩
      · -- T r.val ≤ T rows.val + remaining.val
        have hM : T (rows.wrapping_add (1#i64)).val +
            (remaining.wrapping_sub (rows.wrapping_add (1#i64))).val =
            T rows.val + remaining.val := by
          rw [hv, val_sub_eq remaining (rows.wrapping_add (1#i64)) hb1 hb2]
          have := T_succ rows.val
          omega
        omega
      · have hM : T (rows.wrapping_add (1#i64)).val +
            (remaining.wrapping_sub (rows.wrapping_add (1#i64))).val =
            T rows.val + remaining.val := by
          rw [hv, val_sub_eq remaining (rows.wrapping_add (1#i64)) hb1 hb2]
          have := T_succ rows.val
          omega
        omega
    · -- terminate: either rows.val + 1 < 2^63 (normal) or overflow (contradiction)
      by_cases hbd : rows.val + 1 < 2^63
      · rw [loop_step rows remaining hrows hrem0 hbd, if_neg hc] at hr
        have hreq : r = rows := (ok_inj rows r hr).symm
        subst hreq
        refine ⟨le_refl _, hrows, by omega, ?_⟩
        -- T r.val + remaining.val < T (r.val + 1)
        have hts := T_succ r.val
        have hgt : r.val + 1 > remaining.val := by omega
        omega
      · exact absurd hr (loop_overflow rows remaining hrows hrem0 hbd r)

end Aegis.ArrangeCoins.Lemma

end -- Aegis.ArrangeCoinsLemma

/-!
# Specifications of `Aegis.ArrangeCoins.arrange_coins`

LeetCode problem `arranging-coins`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.ArrangeCoins (arrange_coins)

namespace AegisSpec.ArrangeCoins

def T (k : Int) : Int := k * (k + 1) / 2

def IsTriangular (m : Int) : Prop := ∃ k : Int, 1 ≤ k ∧ m = T k

def succ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) : Std.I64 :=
  Std.I64.ofInt (n.val + 1) (by
    simp [Aeneas.Std.IScalar.cMin, Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin,
      Aeneas.Std.IScalar.rMax, Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax]
    omega)

@[simp]
theorem succ_val (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) :
    (succ n h1 h2).val = n.val + 1 := by
  rw [succ]
  simp only [Aeneas.Std.I64.ofInt, Aeneas.Std.IScalar.ofInt, Aeneas.Std.IScalar.val,
    Aeneas.Std.IScalar.ofIntCore_bv, BitVec.toInt_ofInt, Aeneas.Std.IScalarTy.numBits]
  have hv : n.bv.toInt = (n.val : Int) := Aeneas.Std.IScalar.bv_toInt_eq n
  have h3 : n.bv.toInt + 1 < 2 ^ 63 := by omega
  have h4 : -(2 ^ 63) ≤ n.bv.toInt + 1 := by omega
  exact
    Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds' 64 (n.bv.toInt + 1) (by norm_num)
      (by simpa using h4) (by simpa using h3)

/-- Let T(k) = k(k+1)/2 for integer k >= 0. The function returns a result r and r is the unique integer such that r >= 0, T(r) <= n, and n < T(r+1). Equivalently, r is the number of complete rows in the staircase built with n coins, where row i contains i coins for each complete row i.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_1 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) :
    ∃ r : Std.I64, arrange_coins n = ok r ∧ 0 ≤ r.val ∧ T r.val ≤ n.val ∧
      n.val < T (r.val + 1) ∧
      ∀ r' : Int, 0 ≤ r' → T r' ≤ n.val → n.val < T (r' + 1) → r' = r.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647), ∃ r : Std.I64, arrange_coins n = ok r ∧ 0 ≤ r.val ∧ T r.val ≤ n.val ∧
      n.val < T (r.val + 1) ∧
      ∀ r' : Int, 0 ≤ r' → T r' ≤ n.val → n.val < T (r' + 1) → r' = r.val) := by
  sorry

/-- For every such n, the function returns some result r; it does not fail, panic, or overflow.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_2 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) :
    ∃ r : Std.I64, arrange_coins n = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647), ∃ r : Std.I64, arrange_coins n = ok r) := by
  sorry

/-- Whenever the function returns a result r, we have 1 <= r.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_3 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    1 ≤ r.val := by
  -- unfold to the loop and apply the characterization lemma
  have hloop : Aegis.ArrangeCoins.arrange_coins_loop (0#i64) n = ok r := hr
  have hrows : (0#i64 : Std.I64).val = 0 := by decide
  have hchar := Aegis.ArrangeCoins.Lemma.loop_char n.val.toNat (0#i64) n (by decide) (by omega)
    (by push_cast; omega) (by rw [hrows]; norm_num) r hloop
  obtain ⟨_, _, _, h4⟩ := hchar
  -- h4 : T (Lemma) 0 + n.val < T (Lemma) (r.val + 1)
  -- T 0 = 0, so n.val < T (r.val + 1)
  by_contra hcon
  push_neg at hcon
  -- hcon : r.val < 1, so r.val = 0
  have hr0 : r.val = 0 := by omega
  rw [hr0] at h4
  -- h4 : T 0 + n.val < T 1 = 1, so n.val < 1, contradicting h1
  have hT0 : Aegis.ArrangeCoins.Lemma.T (0 : Int) = 0 := by
    unfold Aegis.ArrangeCoins.Lemma.T; norm_num
  have hT1 : Aegis.ArrangeCoins.Lemma.T (1 : Int) = 1 := by
    unfold Aegis.ArrangeCoins.Lemma.T; norm_num
  have hval0 : ((0#i64 : Std.I64).val : Int) = 0 := by decide
  rw [hval0, hT0, show ((0 : Int) + 1) = (1 : Int) by norm_num, hT1] at h4
  omega

theorem spec_3_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r), 1 ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, we have r <= n.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_4 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    r.val ≤ n.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r), r.val ≤ n.val) := by
  sorry

/-- Whenever the function returns a result r, we have r <= 65535.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_5 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    r.val ≤ 65535 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r), r.val ≤ 65535) := by
  sorry

/-- The function returns the result r = 1.
  Preconditions: n = 1. -/
theorem spec_6 (n : Std.I64) (h : n.val = 1) :
    ∃ r : Std.I64, arrange_coins n = ok r ∧ r.val = 1 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (n : Std.I64) (h : n.val = 1), ∃ r : Std.I64, arrange_coins n = ok r ∧ r.val = 1) := by
  sorry

/-- The function returns the result r = 65535.
  Preconditions: n = 2147483647. -/
theorem spec_7 (n : Std.I64) (h : n.val = 2147483647) :
    ∃ r : Std.I64, arrange_coins n = ok r ∧ r.val = 65535 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (n : Std.I64) (h : n.val = 2147483647), ∃ r : Std.I64, arrange_coins n = ok r ∧ r.val = 65535) := by
  sorry

/-- Let T(k) = k(k+1)/2. For every integer k with 2 <= k <= 65535, if n = T(k), then whenever the function returns a result r, we have r = k.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_8 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    r.val = k := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k) (r : Std.I64)
    (hr : arrange_coins n = ok r), r.val = k) := by
  sorry

/-- Let T(k) = k(k+1)/2. For every integer k with 2 <= k <= 65535, if n = T(k) - 1, then whenever the function returns a result r, we have r = k - 1.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_9 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k - 1) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    r.val = k - 1 := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k - 1) (r : Std.I64)
    (hr : arrange_coins n = ok r), r.val = k - 1) := by
  sorry

/-- Let T(k) = k(k+1)/2. For every integer k with 2 <= k <= 65535, if n = T(k) + 1, then whenever the function returns a result r, we have r = k.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_10 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k + 1) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    r.val = k := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k + 1) (r : Std.I64)
    (hr : arrange_coins n = ok r), r.val = k) := by
  sorry

/-- Let T(k) = k(k+1)/2. Whenever the function returns a result r, let m = n - T(r). Then 0 <= m <= r; m is exactly the number of coins left after r complete rows, and these m coins form the next incomplete row if m > 0, or no incomplete row exists if m = 0.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_11 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    0 ≤ n.val - T r.val ∧ n.val - T r.val ≤ r.val := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r), 0 ≤ n.val - T r.val ∧ n.val - T r.val ≤ r.val) := by
  sorry

/-- Whenever arrange_coins(n1) returns r1 and arrange_coins(n2) returns r2, we have r1 <= r2.
  Preconditions: n1 and n2 are integers with 1 <= n1 <= n2 <= 2147483647. -/
theorem spec_12 (n1 n2 : Std.I64) (h1 : 1 ≤ n1.val) (h12 : n1.val ≤ n2.val)
    (h2 : n2.val ≤ 2147483647) (r1 r2 : Std.I64) (hr1 : arrange_coins n1 = ok r1)
    (hr2 : arrange_coins n2 = ok r2) :
    r1.val ≤ r2.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (n1 n2 : Std.I64) (h1 : 1 ≤ n1.val) (h12 : n1.val ≤ n2.val)
    (h2 : n2.val ≤ 2147483647) (r1 r2 : Std.I64) (hr1 : arrange_coins n1 = ok r1)
    (hr2 : arrange_coins n2 = ok r2), r1.val ≤ r2.val) := by
  sorry

/-- Whenever arrange_coins(n) returns r and arrange_coins(n+1) returns s, the difference s - r is either 0 or 1.
  Preconditions: The value of n is an integer with 1 <= n < 2147483647. -/
theorem spec_13 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) (r s : Std.I64)
    (hr : arrange_coins n = ok r) (hs : arrange_coins (succ n h1 h2) = ok s) :
    s.val - r.val = 0 ∨ s.val - r.val = 1 := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) (r s : Std.I64)
    (hr : arrange_coins n = ok r) (hs : arrange_coins (succ n h1 h2) = ok s), s.val - r.val = 0 ∨ s.val - r.val = 1) := by
  sorry

/-- Let T(k) = k(k+1)/2. Whenever arrange_coins(n) returns r and arrange_coins(n+1) returns s, we have s = r + 1 if and only if n + 1 = T(k) for some integer k >= 1; otherwise s = r.
  Preconditions: The value of n is an integer with 1 <= n < 2147483647. -/
theorem spec_14 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) (r s : Std.I64)
    (hr : arrange_coins n = ok r) (hs : arrange_coins (succ n h1 h2) = ok s) :
    (s.val = r.val + 1 ↔ IsTriangular (n.val + 1)) ∧
      (¬ IsTriangular (n.val + 1) → s.val = r.val) := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) (r s : Std.I64)
    (hr : arrange_coins n = ok r) (hs : arrange_coins (succ n h1 h2) = ok s), (s.val = r.val + 1 ↔ IsTriangular (n.val + 1)) ∧
      (¬ IsTriangular (n.val + 1) → s.val = r.val)) := by
  sorry

/-- Let T(k) = k(k+1)/2. Whenever the function returns a result r, for every integer k with r < k <= 65536, we have T(k) > n.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_15 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) (k : Int) (hk1 : r.val < k) (hk2 : k ≤ 65536) :
    T k > n.val := by
  sorry

theorem spec_15_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) (k : Int) (hk1 : r.val < k) (hk2 : k ≤ 65536), T k > n.val) := by
  sorry

end AegisSpec.ArrangeCoins
