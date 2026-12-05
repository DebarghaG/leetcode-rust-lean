import Aegis.ArrangeCoins.Code.Funs

/-
Proof of `spec_14` (arranging-coins).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.ArrangeCoins.Dev.Helpers

open Aegis.ArrangeCoins
open Aeneas Aeneas.Std Result ControlFlow

namespace ArrangeCoinsDev

def T (k : Int) : Int := k * (k + 1) / 2

theorem T_succ_sub (k : Int) : T (k + 1) - T k = k + 1 := by
  unfold T
  have he1 : 2 ∣ k * (k + 1) := by
    rcases Int.even_or_odd k with he | ho
    · exact Dvd.dvd.mul_right he.two_dvd _
    · have : Even (k + 1) := by simpa [Int.even_add_one] using ho
      exact Dvd.dvd.mul_left this.two_dvd _
  have he2 : 2 ∣ (k + 1) * (k + 1 + 1) := by
    rcases Int.even_or_odd (k + 1) with he | ho
    · exact Dvd.dvd.mul_right he.two_dvd _
    · have : Even (k + 1 + 1) := by simpa [Int.even_add_one] using ho
      exact Dvd.dvd.mul_left this.two_dvd _
  have hrel : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

theorem T_zero : T 0 = 0 := by unfold T; decide

theorem T_mono {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) : T x ≤ T y := by
  have hy : 0 ≤ y := le_trans hx hxy
  unfold T
  have hdvd1 : (2:ℤ) ∣ x * (x + 1) := by
    rcases Int.even_or_odd x with he | ho
    · exact Dvd.dvd.mul_right he.two_dvd _
    · have : Even (x + 1) := by simpa [Int.even_add_one] using ho
      exact Dvd.dvd.mul_left this.two_dvd _
  have hdvd2 : (2:ℤ) ∣ y * (y + 1) := by
    rcases Int.even_or_odd y with he | ho
    · exact Dvd.dvd.mul_right he.two_dvd _
    · have : Even (y + 1) := by simpa [Int.even_add_one] using ho
      exact Dvd.dvd.mul_left this.two_dvd _
  have hle : x * (x + 1) ≤ y * (y + 1) := by nlinarith
  omega

theorem T_lt {x y : Int} (hx : 0 ≤ x) (hxy : x < y) : T x < T y := by
  have h1 : T (x + 1) ≤ T y := T_mono (by omega) (by omega)
  have hd := T_succ_sub x
  omega

theorem T_unique {a b m : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha1 : T a ≤ m) (ha2 : m < T (a + 1)) (hb1 : T b ≤ m) (hb2 : m < T (b + 1)) :
    a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have : T (a + 1) ≤ T b := T_mono (by omega) (by omega)
    omega
  · exact h
  · have : T (b + 1) ≤ T a := T_mono (by omega) (by omega)
    omega

-- loop unfold equation
theorem loop_unfold {γ δ : Type} (body : γ → Aeneas.Std.Result (ControlFlow γ δ)) (p : γ) :
    Aeneas.Std.loop body p =
      body p >>= fun r =>
        match r with
          | ControlFlow.cont x => Aeneas.Std.loop body x
          | ControlFlow.done x => Result.ok x := by
  rw [Aeneas.Std.loop]
  rfl

-- unfold of arrange_coins_loop into loop over pairs
theorem arrange_coins_loop_eq (rows remaining : Aeneas.Std.I64) :
    arrange_coins_loop rows remaining =
      Aeneas.Std.loop (fun (p : Aeneas.Std.I64 × Aeneas.Std.I64) =>
        arrange_coins_loop.body p.1 p.2) (rows, remaining) := by
  rfl

theorem body_eq (rows remaining : Aeneas.Std.I64) :
    arrange_coins_loop.body rows remaining =
      (rows + 1#i64) >>= fun i =>
        if i ≤ remaining then
          (remaining - i) >>= fun m => Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.cont (i, m))
        else Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.done rows) := by
  rfl

-- bind of ok reduces
theorem bind_ok {α β : Type} (val : α) (f : α → Result β) :
    (Result.ok val >>= f) = f val := by simp

-- value of ofInt
theorem ofInt_val_eq (x : Int)
    (h : Aeneas.Std.IScalar.cMin IScalarTy.I64 ≤ x ∧ x ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64) :
    (Aeneas.Std.I64.ofInt x h).val = x :=
  IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 x h)

-- I64 bounds
theorem I64_bounds (v : Aeneas.Std.I64) : -(2^63) ≤ v.val ∧ v.val ≤ 2^63 - 1 := by
  have hv : v.bv.toInt = (v.val : Int) := Aeneas.Std.IScalar.bv_toInt_eq v
  have h1 : -(2 ^ (64 - 1)) ≤ v.bv.toInt := BitVec.le_toInt (x := v.bv)
  have h2 : v.bv.toInt < 2 ^ (64 - 1) := BitVec.toInt_lt (x := v.bv)
  constructor <;> omega

theorem cMin_eq : Aeneas.Std.IScalar.cMin IScalarTy.I64 = -9223372036854775808 := by
  rfl

theorem cMax_eq : Aeneas.Std.IScalar.cMax IScalarTy.I64 = 9223372036854775807 := by
  rfl

theorem add_one_val (rows : Aeneas.Std.I64) (h : (rows.val : Int) + 1 ≤ 9223372036854775807) :
    ((rows + 1#i64 : Aeneas.Std.Result Aeneas.Std.I64)) =
      Aeneas.Std.Result.ok (Aeneas.Std.I64.ofInt ((rows.val : Int) + 1)
        (by constructor
            · have := (I64_bounds rows).1; rw [cMin_eq]; omega
            · have := h; rw [cMax_eq]; omega)) := by
  unfold Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk
  simp only [Aeneas.Std.IScalar.tryMkOpt, Aeneas.Std.IScalar.check_bounds]
  have hb : (Aeneas.Std.IScalarTy.I64.numBits : Nat) = 64 := rfl
  rw [dite_eq_left]
  · rfl
  · rw [hb]
    have hv1 : ((1#i64 : Aeneas.Std.I64) : Int) = 1 := rfl
    rw [hv1]
    have h1 := (I64_bounds rows).1
    have h2 := (I64_bounds rows).2
    simp only [decide_eq_true_eq]
    constructor <;> omega

theorem sub_val (rows remaining : Aeneas.Std.I64) (i : Aeneas.Std.I64)
    (hi0 : 0 ≤ i.val) (hi : i.val ≤ remaining.val)
    (hrm : remaining.val ≤ 9223372036854775807) :
    ((remaining - i : Aeneas.Std.Result Aeneas.Std.I64)) =
      Aeneas.Std.Result.ok (Aeneas.Std.I64.ofInt ((remaining.val : Int) - (i.val : Int))
        (by constructor
            · have := (I64_bounds remaining).1; have := (I64_bounds i).1; rw [cMin_eq]; omega
            · have := hrm; rw [cMax_eq]; omega)) := by
  unfold Aeneas.Std.instHSubIScalarResult Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk
  simp only [Aeneas.Std.IScalar.tryMkOpt, Aeneas.Std.IScalar.check_bounds]
  have hb : (Aeneas.Std.IScalarTy.I64.numBits : Nat) = 64 := rfl
  rw [dite_eq_left]
  · rfl
  · rw [hb]
    have hv1 : ((i : Aeneas.Std.I64) : Int) = i.val := rfl
    have hv2 : ((remaining : Aeneas.Std.I64) : Int) = remaining.val := rfl
    rw [hv1, hv2]
    have h1 := (I64_bounds remaining).1
    have h2 := (I64_bounds remaining).2
    have h3 := (I64_bounds i).1
    simp only [decide_eq_true_eq]
    constructor <;> omega

theorem I64_coe_val (v : Aeneas.Std.I64) : ((v : Aeneas.Std.I64) : Int) = (v.val : Int) := rfl

theorem loop_forward_aux (k : Nat) :
    ∀ (rows remaining : Aeneas.Std.I64), remaining.val = (k : ℤ) → (0#i64) ≤ remaining →
      0 ≤ rows.val → rows.val ≤ 2147483647 → remaining.val ≤ 2147483647 →
    ∀ r : Aeneas.Std.I64,
      arrange_coins_loop rows remaining = Aeneas.Std.Result.ok r →
      (rows : Int) ≤ (r : Int) ∧ T (r : Int) - T (rows : Int) ≤ (remaining : Int) ∧
        (remaining : Int) < T ((r : Int) + 1) - T (rows : Int) := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro rows remaining hrem_k hrem hrows_nonneg hrows_small hsmall r hr
    rw [arrange_coins_loop_eq, loop_unfold, body_eq] at hr
    dsimp only at hr
    have hb1v : -(2^63) ≤ (rows.val : Int) := (I64_bounds rows).1
    have hb2v : (rows.val : Int) ≤ 2^63 - 1 := (I64_bounds rows).2
    have hpow1 : -(2:ℤ)^63 = -9223372036854775808 := by norm_num
    have hpow2 : ((2:ℤ)^63 - 1) = 9223372036854775807 := by norm_num
    have hbridgeR : ((rows : Aeneas.Std.I64) : Int) = (rows.val : Int) := rfl
    have hbridgeRem : ((remaining : Aeneas.Std.I64) : Int) = (remaining.val : Int) := rfl
    have hbounds0 : Aeneas.Std.IScalar.cMin IScalarTy.I64 ≤ (rows.val : Int) + 1 ∧
        (rows.val : Int) + 1 ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 := by
      have hbR : ((rows : Aeneas.Std.I64) : Int) = (rows.val : Int) := rfl
      constructor
      · have h := (I64_bounds rows).1; rw [cMin_eq, ← hpow1]; omega
      · have h := (I64_bounds rows).2; rw [cMax_eq, ← hpow2]; omega
    set i0 : Aeneas.Std.I64 := Aeneas.Std.I64.ofInt ((rows.val : Int) + 1) hbounds0 with hi0def
    have hi0val : ((i0 : Aeneas.Std.I64) : Int) = (rows.val : Int) + 1 := by
      rw [hi0def]; exact ofInt_val_eq _ _
    have hi0valN : i0.val = rows.val + 1 := by
      have e : (i0.val : Int) = (rows.val : Int) + 1 := by
        have hv := hi0val
        rwa [I64_coe_val i0, I64_coe_val rows] at hv
      exact_mod_cast e
    have hi0pos : (0:ℤ) ≤ ((i0 : Aeneas.Std.I64) : Int) := by
      rw [hi0val]; omega
    have hts : T ((rows.val : Int) + 1) - T (rows.val : Int) = (rows.val : Int) + 1 :=
      T_succ_sub (rows.val : Int)
    have hrm : remaining.val ≤ 9223372036854775807 := (I64_bounds remaining).2
    have hrmP : ((remaining : Aeneas.Std.I64) : Int) ≤ 9223372036854775807 := by
      rw [hbridgeRem]; omega
    by_cases hcond : i0 ≤ remaining
    · -- cont case
      have hcondvalN : i0.val ≤ remaining.val := hcond
      have hbound : (rows.val : Int) + 1 ≤ 9223372036854775807 := by
        have hr1 : (i0.val : Int) ≤ (remaining.val : Int) := hcondvalN
        omega
      rw [add_one_val rows hbound, bind_ok, if_pos hcond] at hr
      have hi0leN : i0.val ≤ remaining.val := hcondvalN
      rw [sub_val rows remaining i0 hi0pos hi0leN hrm, bind_ok] at hr
      set rem' : Aeneas.Std.I64 := Aeneas.Std.I64.ofInt ((remaining.val : Int) - i0.val) _ with hrem'def
      have hrem'val : ((rem' : Aeneas.Std.I64) : Int)
          = ((remaining.val : Int) - i0.val : Int) := by
        rw [hrem'def]; exact ofInt_val_eq _ _
      have hrem'valN : rem'.val = remaining.val - (rows.val + 1) := by
        have h := hrem'val
        have hb : ((rem' : Aeneas.Std.I64) : Int) = (rem'.val : Int) := rfl
        rw [hi0valN] at h; omega
      have hrem'nonneg : (0#i64) ≤ rem' := by
        show (0#i64).val ≤ rem'.val
        have h0 : (0#i64 : Aeneas.Std.I64).val = (0:ℤ) := rfl
        rw [h0, hrem'valN]
        have hc := hcondvalN
        rw [hi0valN] at hc
        omega
      have hrem'nn : (0:ℤ) ≤ rem'.val := by
        rw [hrem'valN]; have hc := hcondvalN; rw [hi0valN] at hc; omega
      have hltN : rem'.val.toNat < k := by
        have hA := hrem'valN; have hB := hcondvalN; have hC := hrem_k
        have hCc : remaining.val = (k : ℤ) := by rw [← hbridgeRem]; exact hrem_k
        have : rem'.val < (k : ℤ) := by omega
        omega
      have hmeq : rem'.val = ((rem'.val.toNat : Nat) : ℤ) := (Int.toNat_of_nonneg hrem'nn).symm
      have hrem'small : rem'.val ≤ 2147483647 := by
        have hA := hrem'valN; have hS := hsmall; omega
      have hi0small : i0.val ≤ 2147483647 := by rw [hi0valN]; omega
      have hi0_nonneg : (0:ℤ) ≤ i0.val := by rw [hi0valN]; omega
      have hrloop : arrange_coins_loop i0 rem' = Aeneas.Std.Result.ok r := by
        rw [arrange_coins_loop_eq]
        simpa only [bind_ok] using hr
      have hIH := IH rem'.val.toNat hltN i0 rem' hmeq hrem'nonneg hi0_nonneg hi0small hrem'small r hrloop
      obtain ⟨h1, h2, h3⟩ := hIH
      have hrw1 : T ((i0 : Aeneas.Std.I64) : Int) = T ((rows.val : Int) + 1) := by rw [hi0val]
      have hrw2 : ((rem' : Aeneas.Std.I64) : Int)
          = ((remaining.val : Int) - ((rows.val : Int)+1)) := by
        rw [hrem'val, hi0valN]
      rw [hrw1, hrw2] at h2 h3
      have htsr : T ((r : Int) + 1) - T (r : Int) = (r : Int) + 1 := T_succ_sub (r : Int)
      have hi0v : ((i0 : Aeneas.Std.I64) : Int) = (rows.val : Int) + 1 := hi0val
      have hbridgeRr : ((rows : Aeneas.Std.I64) : Int) = (rows.val : Int) := rfl
      have hbridgeRr2 : ((r : Aeneas.Std.I64) : Int) = (r : Int) := rfl
      refine ⟨?_, ?_, ?_⟩ <;>
        omega
    · -- done case
      have hcondvalN : ¬ (i0.val ≤ remaining.val) := hcond
      have hbound : (rows.val : Int) + 1 ≤ 9223372036854775807 := by omega
      rw [add_one_val rows hbound, bind_ok, if_neg hcond] at hr
      rw [bind_ok] at hr
      have hrrows : rows = r := by
        have hr2 : Aeneas.Std.Result.ok rows = Aeneas.Std.Result.ok r := hr
        exact Aeneas.Std.Result.ok.injEq.mp hr2
      subst hrrows
      have hremle : remaining.val ≤ rows.val := by
        have hv := hi0valN
        omega
      refine ⟨le_refl _, ?_, ?_⟩
      · have hz : T ((rows : Aeneas.Std.I64) : Int) - T ((rows : Aeneas.Std.I64) : Int) = 0 := by ring
        have hge : (0:ℤ) ≤ ((remaining : Aeneas.Std.I64) : Int) := by
          rw [hbridgeRem]; exact hrem
        rw [hz]; exact hge
      · have heq : T (((rows : Aeneas.Std.I64) : Int) + 1) - T ((rows : Aeneas.Std.I64) : Int)
            = ((rows : Aeneas.Std.I64).val : Int) + 1 := T_succ_sub ((rows : Aeneas.Std.I64).val)
        have hlt : ((remaining : Aeneas.Std.I64) : Int) < ((rows : Aeneas.Std.I64).val : Int) + 1 := by
          rw [hbridgeRem]; omega
        rw [heq]; exact hlt

/-- Specialized invariant for the top-level call with `rows = 0`. -/
theorem arrange_coins_spec (n : Aeneas.Std.I64) (hn0 : (0:ℤ) ≤ n.val)
    (hnb : n.val ≤ 2147483647) (r : Aeneas.Std.I64)
    (hr : arrange_coins n = Aeneas.Std.Result.ok r) :
    (0:ℤ) ≤ (r : Int) ∧ T (r : Int) ≤ (n : Int) ∧ (n : Int) < T ((r : Int) + 1) := by
  have hloop : arrange_coins_loop (0#i64) n = Aeneas.Std.Result.ok r := hr
  have hk : n.val = ((n.val.toNat : Nat) : ℤ) := (Int.toNat_of_nonneg hn0).symm
  have hrem : (0#i64 : Aeneas.Std.I64) ≤ n := by
    show (0#i64).val ≤ n.val; exact hn0
  have h0nn : (0:ℤ) ≤ (0#i64 : Aeneas.Std.I64).val := by
    show (0#i64).val ≤ (0#i64).val; omega
  have h0small : (0#i64 : Aeneas.Std.I64).val ≤ 2147483647 := by
    show (0#i64).val ≤ (2147483647:ℤ); norm_num
  have hspec := loop_forward_aux n.val.toNat (0#i64) n hk hrem h0nn h0small hnb r hloop
  obtain ⟨ha, hb, hc⟩ := hspec
  refine ⟨?_, ?_, ?_⟩
  · simpa using ha
  · simpa [T_zero] using hb
  · simpa [T_zero] using hc

end ArrangeCoinsDev

end -- Aegis.ArrangeCoins.Dev.Helpers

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
  -- Bounds on n.
  have hn0 : (0:ℤ) ≤ (n.val : ℤ) := by omega
  have hnb : (n.val : ℤ) ≤ 2147483647 := by omega
  -- Invariant for n giving level r.
  have hR := ArrangeCoinsDev.arrange_coins_spec n hn0 hnb r hr
  -- Invariant for n+1 giving level s.
  have hsval := succ_val n h1 h2
  have hn10 : (0:ℤ) ≤ ((succ n h1 h2).val : ℤ) := by rw [hsval]; omega
  have hn1b : ((succ n h1 h2).val : ℤ) ≤ 2147483647 := by rw [hsval]; omega
  have hS := ArrangeCoinsDev.arrange_coins_spec (succ n h1 h2) hn10 hn1b s hs
  obtain ⟨hR0, hRle, hRlt⟩ := hR
  obtain ⟨hS0, hSle, hSlt⟩ := hS
  rw [hsval] at hSle hSlt
  -- Abbreviations.
  set R : Int := (r.val : Int) with hRdef
  set S : Int := (s.val : Int) with hSdef
  set N : Int := (n.val : Int) with hNdef
  -- Characterization: n+1 triangular ↔ n+1 = Dev.T (R+1).
  have htri : IsTriangular ((n.val : Int) + 1) ↔ ((n.val : Int) + 1) = ArrangeCoinsDev.T (R + 1) := by
    constructor
    · rintro ⟨k, hk1, hkeq⟩
      -- hkeq : n+1 = T_spec k = Dev.T k
      have hkeq' : ((n.val : Int) + 1) = ArrangeCoinsDev.T k := hkeq
      -- From hR: Dev.T R ≤ n < Dev.T (R+1). So n+1 ∈ (Dev.T R, Dev.T (R+1)].
      -- And n+1 = Dev.T k with k ≥ 1. Strict mono forces k = R+1.
      -- R < k: since Dev.T R ≤ n < n+1 = Dev.T k, so Dev.T R < Dev.T k, hence R < k.
      have hRk : R < k := by
        by_contra hle
        push_neg at hle
        have hmono : ArrangeCoinsDev.T k ≤ ArrangeCoinsDev.T R :=
          ArrangeCoinsDev.T_mono (by omega) hle
        have hd := ArrangeCoinsDev.T_succ_sub R
        omega
      -- k ≤ R+1: since Dev.T k = n+1 ≤ Dev.T (R+1) (as n < Dev.T (R+1)), so k ≤ R+1.
      have hkR : k ≤ R + 1 := by
        by_contra hgt
        push_neg at hgt
        have hstrict : ArrangeCoinsDev.T (R + 1) < ArrangeCoinsDev.T k :=
          ArrangeCoinsDev.T_lt (by omega) hgt
        omega
      have hkeqR : k = R + 1 := by omega
      rw [hkeqR] at hkeq'; exact hkeq'
    · intro h
      exact ⟨R + 1, by omega, h⟩
  -- Now split on triangularity.
  refine ⟨?_, ?_⟩
  · -- s.val = r.val + 1 ↔ IsTriangular (n+1)
    rw [htri]
    constructor
    · -- s.val = r.val +1 ⇒ n+1 = Dev.T (R+1)
      intro hsR
      -- s.val = r.val + 1 means S = R + 1
      have hSR : S = R + 1 := by
        have : (s.val : Int) = (r.val : Int) + 1 := by exact_mod_cast hsR
        rw [← hSdef, ← hRdef] at this; exact this
      -- From hSle: Dev.T S ≤ n+1, hSlt: n+1 < Dev.T (S+1). With S = R+1.
      rw [hSR] at hSle hSlt
      -- n+1 = Dev.T (R+1): from Dev.T (R+1) ≤ n+1 (hSle) and n < Dev.T (R+1) (hRlt).
      have h1 : ArrangeCoinsDev.T (R + 1) ≤ (n.val : Int) + 1 := hSle
      have h2 : (n.val : Int) < ArrangeCoinsDev.T (R + 1) := hRlt
      omega
    · -- n+1 = Dev.T (R+1) ⇒ s.val = r.val + 1
      intro h
      -- level of n+1 is R+1 by uniqueness with S.
      have huniq : S = R + 1 := by
        apply ArrangeCoinsDev.T_unique hS0 (by omega) hSle hSlt
        · -- Dev.T (R+1) ≤ n+1
          omega
        · -- n+1 < Dev.T (R+1+1)
          have hd := ArrangeCoinsDev.T_succ_sub (R + 1)
          omega
      have : (s.val : Int) = (r.val : Int) + 1 := by rw [← hSdef, ← hRdef]; exact huniq
      exact_mod_cast this
  · -- ¬ triangular → s.val = r.val
    intro hntri
    -- then n+1 ≠ Dev.T (R+1), and Dev.T R ≤ n < Dev.T (R+1) so Dev.T R < n+1 ≤ Dev.T(R+1), ≠ gives <
    have hne : ((n.val : Int) + 1) ≠ ArrangeCoinsDev.T (R + 1) := by
      intro he; exact hntri (he ▸ htri.mpr he)
    have hle1 : ArrangeCoinsDev.T R ≤ (n.val : Int) := hRle
    have hlt1 : (n.val : Int) < ArrangeCoinsDev.T (R + 1) := hRlt
    -- so Dev.T R < n+1 ≤ Dev.T (R+1), and ≠ ⇒ n+1 < Dev.T (R+1)
    have hltN : (n.val : Int) + 1 < ArrangeCoinsDev.T (R + 1) := by omega
    have hgeN : ArrangeCoinsDev.T R ≤ (n.val : Int) + 1 := by omega
    -- uniqueness: level of n+1 is R (both S and R characterize it)
    have huniq : S = R := by
      apply ArrangeCoinsDev.T_unique hS0 (by omega) hSle hSlt hgeN hltN
    have : (s.val : Int) = (r.val : Int) := by rw [← hSdef, ← hRdef]; exact huniq
    exact_mod_cast this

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
