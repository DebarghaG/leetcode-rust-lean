import Aegis.ArrangeCoins.Code.Funs
import Aeneas

/-
Proof of `spec_12` (arranging-coins).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.ArrangeCoins.Code.Helpers

/-!
# Helper lemmas for `arrange_coins_loop`
-/

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.ArrangeCoins

namespace Aegis.ArrangeCoins.Dev

theorem tryMk_eq_ok (v : ℤ)
    (h : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ v ∧ v ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64) :
    Aeneas.Std.IScalar.tryMk Std.IScalarTy.I64 v = ok (Std.I64.ofInt v h) := by
  have hb : Aeneas.Std.IScalar.inBounds Std.IScalarTy.I64 v := by
    unfold Aeneas.Std.IScalar.inBounds
    simp only [Aeneas.Std.IScalarTy.numBits, Aeneas.Std.IScalar.cMin,
      Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin, Aeneas.Std.IScalar.rMax,
      Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax] at h ⊢
    omega
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb2 : Aeneas.Std.IScalar.check_bounds Std.IScalarTy.I64 v = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [decide_eq_true_iff]; exact hb
  simp only [hb2, dite_eq_left]
  rfl

theorem val_ofInt (v : ℤ)
    (h : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ v ∧ v ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64) :
    (Std.I64.ofInt v h).val = v := by
  have hb := Aeneas.Std.IScalar.bound_suffices Std.IScalarTy.I64 v h
  simpa only [Std.I64.ofInt, Aeneas.Std.IScalar.ofInt] using
    Aeneas.Std.IScalar.ofInt_val_eq (ty := Std.IScalarTy.I64) hb

theorem ofInt_congr (x y : ℤ) (hxy : x = y)
    (hx : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ x ∧ x ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64)
    (hy : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ y ∧ y ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64) :
    Std.I64.ofInt x hx = Std.I64.ofInt y hy := by
  subst hxy
  rfl

theorem add_def_eq (a b : Std.I64) :
    Aeneas.Std.IScalar.add a b
      = Aeneas.Std.IScalar.tryMk Std.IScalarTy.I64 (a.val + b.val) := rfl

theorem add_one_eq_ok (a : Std.I64)
    (ha : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ a.val + 1 ∧
      a.val + 1 ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64) :
    (a + 1#i64 : Result (Std.IScalar Std.IScalarTy.I64))
      = ok (Std.I64.ofInt (a.val + 1) ha) := by
  have hv : (Std.IScalar.val ((1#i64 : Std.I64)) : ℤ) = 1 := by decide
  rw [show (a + 1#i64 : Result (Std.IScalar Std.IScalarTy.I64))
      = Aeneas.Std.IScalar.add a (1#i64) from rfl, add_def_eq]
  rw [hv]
  exact tryMk_eq_ok (a.val + 1) ha

theorem sub_eq_ok (a b : Std.I64)
    (h : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ (a.val - b.val) ∧
      a.val - b.val ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64) :
    (a - b : Result (Std.IScalar Std.IScalarTy.I64))
      = ok (Std.I64.ofInt (a.val - b.val) h) := by
  show Aeneas.Std.IScalar.sub a b = _
  show Aeneas.Std.IScalar.tryMk Std.IScalarTy.I64 (a.val - b.val) = _
  exact tryMk_eq_ok (a.val - b.val) h

/-- The done-case reduction of the loop body: when the condition fails the loop
returns `ok (done rows)`. -/
theorem body_eq_done (a b : Std.I64)
    (hb : ¬ (a.val + 1 ≤ b.val))
    (hr : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ a.val + 1 ∧
      a.val + 1 ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64) :
    arrange_coins_loop.body a b = ok (done a) := by
  rw [arrange_coins_loop.body.eq_def, add_one_eq_ok a hr, bind_ok]
  rw [if_neg]
  rw [Aeneas.Std.IScalar.le_equiv, val_ofInt]
  exact hb

/-- The cont-case reduction of the loop body: when the condition holds the loop
continues with `(rows+1, remaining-(rows+1))`. -/
theorem body_eq_cont (a b : Std.I64)
    (hb : a.val + 1 ≤ b.val)
    (hr : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ a.val + 1 ∧
      a.val + 1 ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64)
    (hs : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ (b.val - (a.val + 1)) ∧
      b.val - (a.val + 1) ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64) :
    arrange_coins_loop.body a b = ok (cont (Std.I64.ofInt (a.val + 1) hr,
      Std.I64.ofInt (b.val - (a.val + 1)) hs)) := by
  have hs' : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤
        (b.val - (Std.I64.ofInt (a.val + 1) hr).val) ∧
      b.val - (Std.I64.ofInt (a.val + 1) hr).val ≤
        Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 := by
    rw [val_ofInt]; exact hs
  rw [arrange_coins_loop.body.eq_def, add_one_eq_ok a hr, bind_ok]
  rw [if_pos]
  · rw [sub_eq_ok b (Std.I64.ofInt (a.val + 1) hr) hs', bind_ok]
    apply congrArg ok
    apply congrArg cont
    rw [Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    exact ofInt_congr _ _ (by rw [val_ofInt]) _ _
  · rw [Aeneas.Std.IScalar.le_equiv, val_ofInt]
    exact hb

/-- The unfolding/recurrence equation for the loop. -/
theorem loop_eq_rec (a b : Std.I64) :
    arrange_coins_loop a b =
      (do let r ← arrange_coins_loop.body a b
          match r with
          | cont x => arrange_coins_loop x.1 x.2
          | done x => ok x) := by
  conv_lhs => rw [arrange_coins_loop.eq_def]
  show Aeneas.Std.loop (fun p => arrange_coins_loop.body p.1 p.2) (a, b) = _
  unfold Aeneas.Std.loop
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- Triangular number: the sum `0 + 1 + ... + k`. -/
def Tt (k : Int) : Int := k * (k + 1) / 2

theorem cMin_val : (Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 : Int) = -9223372036854775808 := rfl
theorem cMax_val : (Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 : Int) = 9223372036854775807 := rfl

/-- One step of the `arrange_coins` loop, specified by its terminating row count.
Strong induction on the measure `toNat (b - a)`. -/
theorem loop_spec : ∀ (m : Nat) (a b : Std.I64), Int.toNat (b.val - a.val) = m →
    0 ≤ a.val → 0 ≤ b.val →
    (Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ a.val ∧
      a.val ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64) →
    (Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ b.val ∧
      b.val ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64) →
    b.val ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 - 2 →
    (Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ a.val + 1 ∧
      a.val + 1 ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64) →
    ∃ r : Std.I64, arrange_coins_loop a b = ok r ∧ a.val ≤ r.val ∧
      Tt r.val ≤ b.val + Tt a.val ∧ b.val + Tt a.val < Tt (r.val + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b hmeas ha0 hb0 hA hB hbig hr0
    rw [loop_eq_rec]
    by_cases hc : a.val + 1 ≤ b.val
    · -- cont case
      obtain ⟨hA1, hA2⟩ := hA
      obtain ⟨hB1, hB2⟩ := hB
      have hr0 : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ a.val + 1 ∧
          a.val + 1 ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 := by
        simp only [Aeneas.Std.IScalarTy.numBits, Aeneas.Std.IScalar.cMin,
          Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin, Aeneas.Std.IScalar.rMax,
          Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax]
        have := cMin_val; have := cMax_val; have := cMin_val; have := cMax_val
        constructor <;> omega
      have hs0 : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ (b.val - (a.val + 1)) ∧
          b.val - (a.val + 1) ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 := by
        simp only [Aeneas.Std.IScalarTy.numBits, Aeneas.Std.IScalar.cMin,
          Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin, Aeneas.Std.IScalar.rMax,
          Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax]
        have := cMin_val; have := cMax_val; have := cMin_val; have := cMax_val
        constructor <;> omega
      set na : Std.I64 := Std.I64.ofInt (a.val + 1) hr0 with hna
      set nb : Std.I64 := Std.I64.ofInt (b.val - (a.val + 1)) hs0 with hnb
      have hna_val : na.val = a.val + 1 := val_ofInt _ _
      have hnb_val : nb.val = b.val - (a.val + 1) := val_ofInt _ _
      have hrA : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ na.val ∧
          na.val ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 := by
        rw [hna_val]
        simp only [Aeneas.Std.IScalarTy.numBits, Aeneas.Std.IScalar.cMin,
          Aeneas.Std.IScalar.cMin, Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin, Aeneas.Std.IScalar.rMax,
          Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax]
        have := cMin_val; have := cMax_val; have := cMin_val; have := cMax_val
        constructor <;> omega
      have hrBnew : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ nb.val ∧
          nb.val ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 := by
        rw [hnb_val]
        simp only [Aeneas.Std.IScalarTy.numBits, Aeneas.Std.IScalar.cMin,
          Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin, Aeneas.Std.IScalar.rMax,
          Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax]
        have := cMin_val; have := cMax_val; have := cMin_val; have := cMax_val
        constructor <;> omega
      have hmeas' : Int.toNat (nb.val - na.val) < m := by
        rw [hna_val, hnb_val]; omega
      have hr0na : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ na.val + 1 ∧
          na.val + 1 ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 := by
        have hlo : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ na.val + 1 := by
          have h := cMin_val
          omega
        have hhi : na.val + 1 ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 := by
          have hab : a.val + 1 ≤ b.val := hc
          have hbb : b.val ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 - 2 := hbig
          have hna' : na.val = a.val + 1 := hna_val
          have hmax : (Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 : Int) = 9223372036854775807 := cMax_val
          rw [hna', hmax]
          linarith
        exact ⟨hlo, hhi⟩
      have hnbig : nb.val ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 - 2 := by
        rw [hnb_val]; omega
      have key := ih _ hmeas' na nb rfl (by rw [hna_val]; omega)
        (by rw [hnb_val]; omega) hrA hrBnew hnbig hr0na
      obtain ⟨r, hloop, hr1, hr2, hr3⟩ := key
      rw [body_eq_cont a b hc hr0 hs0]
      simp only [bind_ok]
      rw [hloop]
      refine ⟨r, rfl, ?_, ?_, ?_⟩
      · rw [hna_val] at hr1; omega
      · have hT : Tt (a.val + 1) = Tt a.val + (a.val + 1) := by
          simp only [Tt]; ring_nf; omega
        have hr2' : Tt r.val ≤ (b.val - (a.val + 1)) + Tt (a.val + 1) := by
          rw [← hnb_val, ← hna_val]; exact hr2
        rw [hT] at hr2'
        omega
      · have hT : Tt (a.val + 1) = Tt a.val + (a.val + 1) := by
          simp only [Tt]; ring_nf; omega
        have hr3' : (b.val - (a.val + 1)) + Tt (a.val + 1) < Tt (r.val + 1) := by
          rw [← hnb_val, ← hna_val]; exact hr3
        rw [hT] at hr3'
        omega
    · -- done case
      obtain ⟨hA1, hA2⟩ := hA
      obtain ⟨hB1, hB2⟩ := hB
      have hrB : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ a.val + 1 ∧
          a.val + 1 ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 := hr0
      rw [body_eq_done a b hc hrB]
      simp only [bind_ok]
      refine ⟨a, rfl, le_refl _, ?_, ?_⟩
      · show Tt a.val ≤ b.val + Tt a.val
        omega
      · have hba : b.val ≤ a.val := by omega
        have hT : Tt (a.val + 1) = Tt a.val + (a.val + 1) := by
          simp only [Tt]; ring_nf; omega
        rw [hT]; omega

theorem Tt_mono {m k : Int} (hm : 0 ≤ m) (hmk : m ≤ k) : Tt m ≤ Tt k := by
  have hmpos : 0 ≤ m * (m + 1) := by nlinarith
  have hkpos : 0 ≤ k * (k + 1) := by nlinarith
  have hle : m * (m + 1) ≤ k * (k + 1) := by nlinarith
  unfold Tt
  omega

theorem Tt_lt_succ (k : Int) (hk : 0 ≤ k) : Tt k < Tt (k + 1) := by
  simp only [Tt]; ring_nf; omega

end Aegis.ArrangeCoins.Dev

end -- Aegis.ArrangeCoins.Code.Helpers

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
  have cmin : (Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 : Int) = -9223372036854775808 := rfl
  have cmax : (Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 : Int) = 9223372036854775807 := rfl
  have hz : ((0#i64 : Std.I64)).val = 0 := rfl
  -- bounds helper
  have bounds_of : ∀ x : Std.I64, 0 ≤ x.val → x.val ≤ 2147483647 →
      (Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ x.val ∧
        x.val ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64) := by
    intro x hx0 hx2; rw [cmin, cmax]; omega
  have hbig_of : ∀ x : Std.I64, x.val ≤ 2147483647 →
      x.val ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 - 2 := by
    intro x hx2; rw [cmax]; omega
  -- apply loop_spec to n1
  have hr0n1 : (Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ (0#i64 : Std.I64).val ∧
      (0#i64 : Std.I64).val ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64) := by
    rw [hz, cmin, cmax]; omega
  have hr0one1 : (Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ (0#i64 : Std.I64).val + 1 ∧
      (0#i64 : Std.I64).val + 1 ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64) := by
    rw [hz, cmax]; omega
  have harr1 : arrange_coins n1 = Aegis.ArrangeCoins.arrange_coins_loop 0#i64 n1 := rfl
  obtain ⟨r1', hl1, _, ht1l, ht1u⟩ :=
    Aegis.ArrangeCoins.Dev.loop_spec (Int.toNat (n1.val - (0#i64).val)) (0#i64) n1
      rfl (by rw [hz]) (by omega) hr0n1
      (bounds_of n1 (by omega) (by omega)) (hbig_of n1 (by omega)) hr0one1
  rw [harr1] at hr1
  have he1 : r1 = r1' := by
    have := hr1; rw [hl1] at this; exact (Result.ok.injEq ..).mp this.symm
  subst he1
  -- apply loop_spec to n2
  have hr0n2 : (Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ (0#i64 : Std.I64).val ∧
      (0#i64 : Std.I64).val ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64) := by
    rw [hz, cmin, cmax]; omega
  have hr0one2 : (Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ (0#i64 : Std.I64).val + 1 ∧
      (0#i64 : Std.I64).val + 1 ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64) := by
    rw [hz, cmax]; omega
  have harr2 : arrange_coins n2 = Aegis.ArrangeCoins.arrange_coins_loop 0#i64 n2 := rfl
  obtain ⟨r2', hl2, _, ht2l, ht2u⟩ :=
    Aegis.ArrangeCoins.Dev.loop_spec (Int.toNat (n2.val - (0#i64).val)) (0#i64) n2
      rfl (by rw [hz]) (by omega) hr0n2
      (bounds_of n2 (by omega) h2) (hbig_of n2 h2) hr0one2
  rw [harr2] at hr2
  have he2 : r2 = r2' := by
    have := hr2; rw [hl2] at this; exact (Result.ok.injEq ..).mp this.symm
  subst he2
  -- now prove r1 ≤ r2 by contradiction
  by_contra hcon
  push_neg at hcon
  have hlt : r2.val + 1 ≤ r1.val := by omega
  have hmono : Aegis.ArrangeCoins.Dev.Tt (r2.val + 1) ≤ Aegis.ArrangeCoins.Dev.Tt r1.val :=
    Aegis.ArrangeCoins.Dev.Tt_mono (by omega) hlt
  omega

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
