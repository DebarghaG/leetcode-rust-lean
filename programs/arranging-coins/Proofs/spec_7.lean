import Aegis.ArrangeCoins.Code.Funs

/-
Proof of `spec_7` (arranging-coins).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.ArrangeCoins.LoopAnalysis

/-!
# Operational analysis of `arrange_coins_loop`

This module develops the loop semantics of `Aegis.ArrangeCoins.arrange_coins`
and proves the concrete value returned on large inputs, used to discharge
`AegisSpec.ArrangeCoins.spec_7`.
-/

open Aeneas Aeneas.Std Result
open Aegis.ArrangeCoins

/-- Canonical conversion ℤ → Std.I64 given range bounds. -/
def ofIntZ (v : ℤ) (h1 : -(2^63) ≤ v) (h2 : v < 2^63) : Std.I64 :=
  Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) v ⟨h1, h2⟩

@[simp] theorem ofIntZ_val (v : ℤ) (h1 : -(2^63) ≤ v) (h2 : v < 2^63) :
    (ofIntZ v h1 h2).val = v := Aeneas.Std.IScalar.ofInt_val_eq _

/-- Sum of the first `t` step increments starting at row value `s`:
    stepsum s t = Σ_{j=0}^{t-1} (s + j + 1). -/
def stepsum (s : ℤ) : ℕ → ℤ
  | 0 => 0
  | (t+1) => stepsum s t + (s + t + 1)

theorem stepsum_succ (s : ℤ) (t : ℕ) :
    stepsum s (t+1) = stepsum s t + (s + t + 1) := rfl

theorem stepsum_nonneg (s : ℤ) (t : ℕ) (hs : 0 ≤ s) : 0 ≤ stepsum s t := by
  induction t with
  | zero => simp [stepsum]
  | succ k ih =>
    rw [stepsum_succ]
    have hk : (0:ℤ) ≤ (k : ℤ) := by positivity
    linarith

theorem stepsum_succ_succ (s : ℤ) (t : ℕ) :
    stepsum (s+1) t + (s+1) = stepsum s (t+1) := by
  induction t with
  | zero => simp [stepsum]
  | succ k ih =>
    rw [stepsum_succ (s+1) k, stepsum_succ s (k+1)]
    push_cast
    push_cast at ih
    linarith

theorem stepsum_zero_double (t : ℕ) :
    2 * stepsum 0 t = (t : ℤ) * ((t : ℤ) + 1) := by
  induction t with
  | zero => simp [stepsum]
  | succ k ih =>
    rw [stepsum_succ]
    push_cast
    push_cast at ih
    ring_nf
    ring_nf at ih
    linarith

theorem stepsum_zero_65535 : stepsum 0 65535 = 2147450880 := by
  have h := stepsum_zero_double 65535
  norm_num at h
  omega

theorem ofIntCore_val_congr (v1 v2 : ℤ)
    (p1 : -(2^((Aeneas.Std.IScalarTy.I64).numBits-1)) ≤ v1 ∧ v1 < 2^((Aeneas.Std.IScalarTy.I64).numBits-1))
    (p2 : -(2^((Aeneas.Std.IScalarTy.I64).numBits-1)) ≤ v2 ∧ v2 < 2^((Aeneas.Std.IScalarTy.I64).numBits-1))
    (h : v1 = v2) :
    Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) v1 p1 =
      Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) v2 p2 := by
  subst h; rfl

theorem i64_val_bounds (x : Std.I64) :
    -(2^63) ≤ x.val ∧ x.val < 2^63 := by
  have hw : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
  have h1 : x.val < 2^63 := by
    have := BitVec.toInt_lt (x := x.bv)
    simp only [Aeneas.Std.IScalar.val]
    norm_num at this ⊢
    exact this
  have h2 : -(2^63) ≤ x.val := by
    have := BitVec.le_toInt (x := x.bv)
    simp only [Aeneas.Std.IScalar.val]
    norm_num at this ⊢
    exact this
  exact ⟨h2, h1⟩

theorem tryMk_ok_of_bounds (v : ℤ) (h1 : -(2^63) ≤ v) (h2 : v < 2^63) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 v =
      ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) v ⟨h1, h2⟩) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt Aeneas.Std.IScalar.check_bounds
  rw [dif_pos (by norm_num [Aeneas.Std.IScalarTy.numBits] at h1 h2 ⊢; exact ⟨h1, h2⟩)]
  rfl

theorem sub_eq (x y : Std.I64) :
    (x - y) = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val - y.val) := rfl

theorem body_eq (rows remaining : Std.I64) :
    arrange_coins_loop.body rows remaining =
      (do let i ← rows + 1#i64
          if i ≤ remaining then
            let remaining1 ← remaining - i
            ok (ControlFlow.cont (i, remaining1))
          else ok (ControlFlow.done rows)) := rfl

theorem add_one_eq (rows : Std.I64) (h2 : rows.val + 1 < 2^63) :
    (rows + 1#i64) =
      ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (rows.val + 1)
        ⟨by have := (i64_val_bounds rows).1; show -(2^(Aeneas.Std.IScalarTy.I64.numBits-1)) ≤ _;
            rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num; omega,
          show _ < 2^(Aeneas.Std.IScalarTy.I64.numBits-1) by
            rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num; omega⟩) := by
  have hb := tryMk_ok_of_bounds (rows.val + 1)
    (by have := (i64_val_bounds rows).1; omega)
    (by omega)
  rw [← hb]; rfl

-- BASE CASE
theorem loop_base (rows remaining : Std.I64) (hb : rows.val + 1 < 2^63)
    (h : remaining.val ≤ rows.val) :
    arrange_coins_loop rows remaining = ok rows := by
  rw [arrange_coins_loop.eq_def, Aeneas.Std.loop.eq_def]
  dsimp only
  rw [body_eq]
  rw [add_one_eq rows hb]
  simp only [bind_ok]
  have hcond : ¬ ((Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (rows.val + 1)
      ⟨by show -(2^(Aeneas.Std.IScalarTy.I64.numBits-1)) ≤ _; rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num; have := (i64_val_bounds rows).1; omega,
          show _ < 2^(Aeneas.Std.IScalarTy.I64.numBits-1) by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num; omega⟩ : Std.I64) ≤ remaining) := by
    rw [Aeneas.Std.IScalar.le_equiv]
    simp only [Aeneas.Std.IScalar.ofInt_val_eq]
    omega
  rw [if_neg hcond]
  simp only [bind_ok]

-- STEP CASE
theorem loop_step (rows remaining : Std.I64) (hpos : 0 ≤ rows.val) (hb : rows.val + 1 < 2^63)
    (h : rows.val + 1 ≤ remaining.val) (hr : remaining.val < 2^63) :
    arrange_coins_loop rows remaining =
      arrange_coins_loop
        (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (rows.val + 1)
          ⟨by show -(2^(Aeneas.Std.IScalarTy.I64.numBits-1)) ≤ _; rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num; have := (i64_val_bounds rows).1; omega,
            show _ < 2^(Aeneas.Std.IScalarTy.I64.numBits-1) by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num; omega⟩)
        (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (remaining.val - (rows.val + 1))
          ⟨by show -(2^(Aeneas.Std.IScalarTy.I64.numBits-1)) ≤ _; rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num; have := (i64_val_bounds remaining).1; omega,
            show _ < 2^(Aeneas.Std.IScalarTy.I64.numBits-1) by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num; have := (i64_val_bounds remaining).2; omega⟩) := by
  rw [arrange_coins_loop.eq_def, Aeneas.Std.loop.eq_def]
  dsimp only
  rw [body_eq]
  rw [add_one_eq rows hb]
  simp only [bind_ok]
  have hcond : ((Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (rows.val + 1)
      ⟨by show -(2^(Aeneas.Std.IScalarTy.I64.numBits-1)) ≤ _; rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num; have := (i64_val_bounds rows).1; omega,
          show _ < 2^(Aeneas.Std.IScalarTy.I64.numBits-1) by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num; omega⟩ : Std.I64) ≤ remaining) := by
    rw [Aeneas.Std.IScalar.le_equiv]
    simp only [Aeneas.Std.IScalar.ofInt_val_eq]
    omega
  rw [if_pos hcond]
  -- reduce the remaining - i bind
  set i : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (rows.val + 1)
    ⟨by show -(2^(Aeneas.Std.IScalarTy.I64.numBits-1)) ≤ _; rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num; have := (i64_val_bounds rows).1; omega,
        show _ < 2^(Aeneas.Std.IScalarTy.I64.numBits-1) by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num; omega⟩ with hi
  have hival : i.val = rows.val + 1 := by rw [hi]; exact Aeneas.Std.IScalar.ofInt_val_eq _
  rw [sub_eq remaining i]
  have hbnd1 : -(2^63) ≤ remaining.val - i.val := by rw [hival]; have := (i64_val_bounds remaining).1; omega
  have hbnd2 : remaining.val - i.val < 2^63 := by rw [hival]; have := (i64_val_bounds remaining).2; omega
  rw [tryMk_ok_of_bounds _ hbnd1 hbnd2]
  simp only [bind_ok]
  congr 1
  refine Prod.ext rfl ?_
  apply ofIntCore_val_congr
  · show -(2^63) ≤ _ ∧ _ < 2^63; omega
  · show -(2^63) ≤ _ ∧ _ < 2^63; omega
  · omega

/-- Bounds for the canonical integer value `s` given `0 ≤ s` and `s + t < 2^63`. -/
theorem ofIntZ_bounds_s (s : ℤ) (hs : 0 ≤ s) (ht : s < 2^63) :
    -(2^63) ≤ s ∧ s < 2^63 := ⟨by omega, by omega⟩

/-- Iterating the loop `t` times from row value `s` and coin count `n`. -/
theorem loop_iter (s : ℤ) (t : ℕ) (n : ℤ)
    (hs : 0 ≤ s) (ht : s + (t : ℤ) + 1 < 2^63) (hn : n < 2^63)
    (hstep : stepsum s t ≤ n) (hle : n ≤ stepsum s t + (s + (t : ℤ))) :
    arrange_coins_loop (ofIntZ s (by omega) (by omega))
        (ofIntZ n (by have := stepsum_nonneg s t hs; omega) hn) =
      ok (ofIntZ (s + (t : ℤ)) (by omega) (by omega)) := by
  induction t generalizing s n with
  | zero =>
    -- base: n ≤ s so remaining ≤ rows
    simp only [Nat.cast_zero, add_zero]
    have hs0 : stepsum s 0 = 0 := rfl
    apply loop_base
    · -- rows.val + 1 < 2^63, i.e. s + 1 < 2^63
      simp only [ofIntZ_val]; push_cast at ht ⊢; omega
    · -- remaining.val ≤ rows.val, i.e. n ≤ s
      simp only [ofIntZ_val]; rw [hs0] at hle; push_cast at hle ⊢; omega
  | succ k ih =>
    -- apply loop_step then ih
    have hbs := hs
    have hstep1 : s + 1 ≤ n := by
      have hnn := stepsum_nonneg s k hs
      have := hstep
      rw [stepsum_succ] at this
      push_cast at this
      omega
    have hbnd_s : -(2^63) ≤ s ∧ s < 2^63 := ⟨by omega, by omega⟩
    have hbnd_n : -(2^63) ≤ n ∧ n < 2^63 := ⟨by omega, hn⟩
    -- rewrite first loop via loop_step
    have hstep_eq := loop_step (ofIntZ s (by omega) (by omega)) (ofIntZ n (by omega) hn)
      (by simp only [ofIntZ_val]; omega)
      (by simp only [ofIntZ_val]; push_cast; omega)
      (by simp only [ofIntZ_val]; omega)
      (by simp only [ofIntZ_val]; omega)
    rw [hstep_eq]
    -- bounds needed for ih at (s+1, n-(s+1))
    have hnn := stepsum_nonneg s k hs
    have hstep_succ : stepsum (s+1) k + (s+1) = stepsum s (k+1) := stepsum_succ_succ s k
    have hsucc_cast : ((k : ℤ) + 1) = ((k+1 : ℕ) : ℤ) := by push_cast; ring
    have hr_val : n - (s + 1) < 2^63 := by omega
    have hr_lb : -(2^63) ≤ n - (s + 1) := by omega
    -- apply ih
    have key := ih (s+1) (n - (s+1)) (by omega) (by push_cast; omega) hr_val
      (by
        have : stepsum (s+1) k + (s+1) = stepsum s (k+1) := stepsum_succ_succ s k
        have hsk : stepsum s (k+1) ≤ n := hstep
        omega)
      (by
        have : stepsum (s+1) k + (s+1) = stepsum s (k+1) := stepsum_succ_succ s k
        omega)
    -- convert key to match goal
    convert key using 2
    · apply ofIntCore_val_congr <;> simp only [ofIntZ_val] <;> omega
    · apply ofIntCore_val_congr <;> simp only [ofIntZ_val] <;> omega
    · push_cast; ring

/-- `0#i64` is the canonical integer zero. -/
theorem zero_eq_ofIntZ :
    (0#i64 : Std.I64) = ofIntZ 0 (by norm_num) (by norm_num) := rfl

/-- The concrete computation for `spec_7`: with `n = 2147483647`, the function
    returns `65535`. -/
theorem spec_7_aux (n : Std.I64) (h : n.val = 2147483647) :
    ∃ r : Std.I64, arrange_coins n = ok r ∧ r.val = 65535 := by
  have hn_eq : n = ofIntZ 2147483647 (by norm_num) (by norm_num) := by
    have hv : n.val = (ofIntZ 2147483647 (by norm_num) (by norm_num)).val := by
      rw [ofIntZ_val, h]
    exact IScalar.val_eq_imp n (ofIntZ 2147483647 (by norm_num) (by norm_num)) hv
  refine ⟨ofIntZ 65535 (by norm_num) (by norm_num), ?_, ?_⟩
  · show arrange_coins_loop (0#i64) n = _
    rw [zero_eq_ofIntZ, hn_eq]
    have := loop_iter 0 65535 2147483647 (by norm_num) (by norm_num) (by norm_num)
      (by rw [stepsum_zero_65535]; norm_num)
      (by rw [stepsum_zero_65535]; norm_num)
    simp only [Nat.cast_ofNat] at this
    convert this using 3 <;> norm_num
  · exact ofIntZ_val 65535 _ _

end -- Aegis.ArrangeCoins.LoopAnalysis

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
    ∃ r : Std.I64, arrange_coins n = ok r ∧ r.val = 65535 :=
  spec_7_aux n h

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
