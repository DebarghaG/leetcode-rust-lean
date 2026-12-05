import Aegis.ArrangeCoins.Code.Funs

/-
Proof of `spec_5` (arranging-coins).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.ArrangeCoins.arrange_coins`

LeetCode problem `arranging-coins`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.ArrangeCoins (arrange_coins)

namespace ArrangeCoinsHelper

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.ArrangeCoins (arrange_coins_loop arrange_coins_loop.body)

theorem cMin : (Aeneas.Std.IScalar.cMin IScalarTy.I64 : Int) = -(2^63) := by decide
theorem cMax : (Aeneas.Std.IScalar.cMax IScalarTy.I64 : Int) = 2^63 - 1 := by decide

theorem ofInt_val {v : Int} (h : Aeneas.Std.IScalar.cMin IScalarTy.I64 ≤ v ∧ v ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64) :
    (Std.I64.ofInt v h).val = v := by
  have hb := IScalar.bound_suffices IScalarTy.I64 v h
  show (IScalar.ofIntCore v hb).val = v
  exact IScalar.ofInt_val_eq hb

/-- Canonical bound proof for a value in range, built from omega-provable bounds. -/
theorem bound63 {v : Int} (h1 : -(2^63) ≤ v) (h2 : v ≤ 2^63 - 1) :
    Aeneas.Std.IScalar.cMin IScalarTy.I64 ≤ v ∧ v ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 :=
  ⟨by rw [cMin]; exact h1, by rw [cMax]; exact h2⟩

/-- Canonical I64 value from an integer, taking an explicit bound proof. -/
def mkInt (v : Int) (h : Aeneas.Std.IScalar.cMin IScalarTy.I64 ≤ v ∧ v ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64) : Std.I64 :=
  Std.I64.ofInt v h

theorem mkInt_val {v : Int} (h : Aeneas.Std.IScalar.cMin IScalarTy.I64 ≤ v ∧ v ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64) :
    (@Aeneas.Std.IScalar.val IScalarTy.I64 (mkInt v h)) = v := by
  exact ofInt_val h

theorem add_eq {x y : Std.I64}
    (hxy : -(2^63) ≤ x.val + y.val ∧ x.val + y.val < 2^63) :
    x + y = ok (mkInt (x.val + y.val) (bound63 hxy.1 (by omega))) := by
  show IScalar.add x y = _
  show IScalar.tryMk IScalarTy.I64 (x.val + y.val) = _
  unfold IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · simp only [IScalar.check_bounds, IScalarTy.numBits, decide_eq_true_eq]; omega

theorem sub_eq {x y : Std.I64}
    (hxy : -(2^63) ≤ x.val - y.val ∧ x.val - y.val < 2^63) :
    x - y = ok (mkInt (x.val - y.val) (bound63 hxy.1 (by omega))) := by
  show IScalar.sub x y = _
  show IScalar.tryMk IScalarTy.I64 (x.val - y.val) = _
  unfold IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · simp only [IScalar.check_bounds, IScalarTy.numBits, decide_eq_true_eq]; omega

theorem val_lt63 (x : Std.I64) : x.val < 2^63 := by
  have h := (IScalar.hBounds x).2
  simpa using h

/-- Injectivity of the `ok`/`ITree.ret` constructor. -/
theorem ok_inj {a b : Std.I64}
    (h : (ok a : Result Std.I64) = ok b) : a = b := by
  unfold Aeneas.Std.Result at h
  have h2 := congrArg Data.Coinductive.CoInd.approx h
  have h3 := congrFun h2 1
  simp only [Data.Coinductive.ITree.ret, Data.Coinductive.ITree.fold,
    Data.Coinductive.CoInd.fold_approx] at h3
  injection h3

theorem val_ge63 (x : Std.I64) : -(2^63) ≤ x.val := by
  have h := (IScalar.hBounds x).1
  simpa using h

theorem sub_eq_step (rows remaining : Std.I64) (hcase : rows.val + 1 ≤ remaining.val)
    (hrows : 0 ≤ rows.val) (hrows_small : rows.val + 1 < 2^63)
    (hrem_small : remaining.val < 2^63) :
    remaining - mkInt (rows.val + 1) (bound63 (by omega) (by omega)) =
      ok (mkInt (remaining.val - (rows.val + 1)) (bound63 (by omega) (by omega))) := by
  have key := sub_eq (x := remaining)
    (y := mkInt (rows.val + 1) (bound63 (by omega) (by omega)))
    ⟨by rw [mkInt_val]; omega, by rw [mkInt_val]; omega⟩
  convert key using 4
  exact (mkInt_val _).symm

set_option maxRecDepth 4096 in
theorem loop_step (rows remaining : Std.I64) :
    arrange_coins_loop rows remaining =
      (arrange_coins_loop.body rows remaining) >>= (fun r => match r with
        | cont x => loop (fun p => arrange_coins_loop.body p.1 p.2) x
        | done x => ok x) := by
  rw [arrange_coins_loop.eq_1, loop.eq_1]
  simp only []
  congr 1
  funext r
  match r with
  | cont x => rfl
  | done x => rfl

def T (k : Int) : Int := k * (k + 1) / 2

theorem T_zero : T 0 = 0 := by decide
theorem T_succ (k : Int) : T (k + 1) = T k + (k + 1) := by
  unfold T
  have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  have hdvd : (2 : Int) ∣ k * (k + 1) := by
    rcases Int.even_or_odd k with he | ho
    · obtain ⟨c, hc⟩ := he; exact ⟨c * (k+1), by rw [hc]; ring⟩
    · obtain ⟨c, hc⟩ := ho; exact ⟨k * (c+1), by rw [hc]; ring⟩
  omega

theorem T_mono_aux {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : T a ≤ T b := by
  unfold T
  have hdvdA : (2 : Int) ∣ a * (a + 1) := by
    rcases Int.even_or_odd a with he | ho
    · obtain ⟨c, hc⟩ := he; exact ⟨c * (a+1), by rw [hc]; ring⟩
    · obtain ⟨c, hc⟩ := ho; exact ⟨a * (c+1), by rw [hc]; ring⟩
  have hdvdB : (2 : Int) ∣ b * (b + 1) := by
    rcases Int.even_or_odd b with he | ho
    · obtain ⟨c, hc⟩ := he; exact ⟨c * (b+1), by rw [hc]; ring⟩
    · obtain ⟨c, hc⟩ := ho; exact ⟨b * (c+1), by rw [hc]; ring⟩
  have hprod : a * (a + 1) ≤ b * (b + 1) := by nlinarith
  omega

theorem T65536 : T 65536 = 2147516416 := by decide

theorem one_val : ((1#i64 : Std.I64)).val = 1 := by decide

theorem zero_val : ((0#i64 : Std.I64)).val = 0 := by decide

/-- Characterization of the loop: starting from `rows, remaining` with the invariant
`T(rows.val) + remaining.val = N`, the loop terminates with a result `res` such that
`0 ≤ res.val`, `T(res.val) ≤ N`, and `N < T(res.val + 1)`. -/
theorem char_loop (N : Int) (hN : N ≤ 2^31 - 1) :
    ∀ (m : ℕ) (rows remaining : Std.I64), remaining.val = (m : Int) →
      0 ≤ rows.val → 0 ≤ remaining.val → T rows.val + remaining.val = N →
      ∀ res, arrange_coins_loop rows remaining = ok res →
        0 ≤ res.val ∧ T res.val ≤ N ∧ N < T (res.val + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro rows remaining hm hrows hrem hinv res hres
    rw [loop_step, arrange_coins_loop.body.eq_1] at hres
    have hrows_small : rows.val + 1 < 2^63 := by
      by_contra h
      push_neg at h
      have hge : (65536 : Int) ≤ rows.val := by omega
      have := T_mono_aux (by norm_num) hge
      rw [T65536] at this
      omega
    have hadd : rows + (1#i64 : Std.I64) =
        ok (mkInt (rows.val + 1) (bound63 (by omega) (by omega))) := by
      have h := add_eq (x := rows) (y := (1#i64 : Std.I64))
        ⟨by rw [one_val]; omega, by rw [one_val]; omega⟩
      simp only [one_val] at h
      convert h using 2
    rw [hadd] at hres
    simp only [bind_ok] at hres
    have hoval : (mkInt (rows.val + 1) (bound63 (by omega) (by omega))).val
        = rows.val + 1 := mkInt_val _
    rcases le_or_gt (rows.val + 1) remaining.val with hcase | hcase
    · have hcond : mkInt (rows.val + 1) (bound63 (by omega) (by omega))
          ≤ remaining := by
        rw [IScalar.le_equiv, hoval]; exact hcase
      rw [if_pos hcond] at hres
      have hrs := val_lt63 remaining
      have hsub : remaining - mkInt (rows.val + 1) (bound63 (by omega) (by omega)) =
          ok (mkInt (remaining.val - (rows.val + 1)) (bound63 (by omega) (by omega))) := by
        exact sub_eq_step rows remaining hcase hrows hrows_small (val_lt63 remaining)
      rw [hsub] at hres
      simp only [bind_ok, bind_tc_ok] at hres
      have hi_val : (mkInt (rows.val + 1)
          (bound63 (by omega) (by omega))).val = rows.val + 1 := hoval
      have hrem1_val : (mkInt (remaining.val - (rows.val + 1))
          (bound63 (by omega) (by omega))).val = remaining.val - (rows.val + 1) := mkInt_val _
      have hnew_inv : T (mkInt (rows.val + 1)
          (bound63 (by omega) (by omega))).val +
          (mkInt (remaining.val - (rows.val + 1))
            (bound63 (by omega) (by omega))).val = N := by
        rw [hi_val, hrem1_val, T_succ]; omega
      have hm' : ((mkInt (remaining.val - (rows.val + 1))
          (bound63 (by omega) (by omega))).val).toNat < m := by
        have hlt : (mkInt (remaining.val - (rows.val + 1))
            (bound63 (by omega) (by omega))).val < (m : Int) := by
          rw [hrem1_val, ← hm]; omega
        omega
      have hnn : 0 ≤ (mkInt (remaining.val - (rows.val + 1))
          (bound63 (by omega) (by omega))).val := by rw [hrem1_val]; omega
      have hi_nonneg : 0 ≤ (mkInt (rows.val + 1)
          (bound63 (by omega) (by omega))).val := by rw [hi_val]; omega
      have hres' : arrange_coins_loop (mkInt (rows.val + 1)
          (bound63 (by omega) (by omega))) (mkInt (remaining.val - (rows.val + 1))
          (bound63 (by omega) (by omega))) = ok res := hres
      exact IH _ hm' _ _ (Int.toNat_of_nonneg hnn).symm hi_nonneg hnn hnew_inv res hres'
    · have hcond : ¬ mkInt (rows.val + 1) (bound63 (by omega) (by omega))
          ≤ remaining := by
        rw [IScalar.le_equiv, hoval]; exact not_le.mpr hcase
      rw [if_neg hcond] at hres
      simp only [bind_ok, bind_tc_ok] at hres
      have hresrows : res = rows := by
        refine ok_inj (a := res) (b := rows) ?_
        exact hres.symm
      subst hresrows
      refine ⟨hrows, ?_, ?_⟩
      · omega
      · rw [T_succ]
        omega

end ArrangeCoinsHelper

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
  sorry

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
  have hloop : Aegis.ArrangeCoins.arrange_coins_loop 0#i64 n = ok r := hr
  have hn_nonneg : (0 : Int) ≤ n.val := by omega
  have hm : n.val = ((n.val.toNat : Int)) := (Int.toNat_of_nonneg hn_nonneg).symm
  have hN : n.val ≤ 2^31 - 1 := by omega
  have hinv : ArrangeCoinsHelper.T (0#i64).val + n.val = n.val := by
    have h0 : ((0#i64 : Std.I64)).val = 0 := by decide
    rw [h0, ArrangeCoinsHelper.T_zero]; omega
  obtain ⟨_, hTle, _⟩ :=
    ArrangeCoinsHelper.char_loop n.val hN n.val.toNat (0#i64) n hm
      (by decide) hn_nonneg hinv r hloop
  by_contra hcon
  push_neg at hcon
  have hmono := ArrangeCoinsHelper.T_mono_aux (by norm_num : (0 : Int) ≤ 65536) hcon
  rw [ArrangeCoinsHelper.T65536] at hmono
  omega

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
