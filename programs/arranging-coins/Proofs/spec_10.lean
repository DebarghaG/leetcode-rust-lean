import Aegis.ArrangeCoins.Code.Funs

/-
Proof of `spec_10` (arranging-coins).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.ArrangeCoins.Code.Helpers

/-!
# Helper lemmas for `Aegis.ArrangeCoins.arrange_coins`

These develop the one-step unfolding and the characterization of
`arrange_coins_loop` by well-founded recursion on the remaining number of coins.
-/

open Aeneas Aeneas.Std Result
open Aegis.ArrangeCoins (arrange_coins arrange_coins_loop arrange_coins_loop.body)

namespace AegisDev.ArrangeCoins

/-- In-bounds value of the saturating addition of two 64-bit scalars. -/
theorem add_ok_inBounds (a b : Std.I64)
    (hlo : -2 ^ 63 ≤ a.val + b.val) (hhi : a.val + b.val < 2 ^ 63) :
    (a + b : Result Std.I64) =
      ok (Aeneas.Std.IScalar.ofIntCore (a.val + b.val) ⟨hlo, hhi⟩) := by
  show Aeneas.Std.IScalar.tryMk _ (a.val + b.val) = _
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [Aeneas.Std.Result.ofOption.eq_def]
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val + b.val) = true := by
    simp only [Aeneas.Std.IScalar.check_bounds, Aeneas.Std.IScalarTy.numBits]
    rw [decide_eq_true_eq]
    norm_num
    omega
  rw [dif_pos hb]

/-- In-bounds value of the saturating subtraction of two 64-bit scalars. -/
theorem sub_ok_inBounds (a b : Std.I64)
    (hlo : -2 ^ 63 ≤ a.val - b.val) (hhi : a.val - b.val < 2 ^ 63) :
    (a - b : Result Std.I64) =
      ok (Aeneas.Std.IScalar.ofIntCore (a.val - b.val) ⟨hlo, hhi⟩) := by
  show Aeneas.Std.IScalar.sub _ _ = _
  unfold Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [Aeneas.Std.Result.ofOption.eq_def]
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val - b.val) = true := by
    simp only [Aeneas.Std.IScalar.check_bounds, Aeneas.Std.IScalarTy.numBits]
    rw [decide_eq_true_eq]
    norm_num
    omega
  rw [dif_pos hb]

/-- Value of `I64.ofInt` is the given integer. -/
theorem val_ofInt (x : ℤ)
    (h : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ x ∧ x ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64) :
    (Aeneas.Std.I64.ofInt x h : Std.I64).val = x :=
  Aeneas.Std.IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 x h)

/-- Value of `ofIntCore` is the given integer. -/
theorem val_ofIntCore (x : ℤ)
    (h : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
    (Aeneas.Std.IScalar.ofIntCore x h : Std.I64).val = x := by
  have hbound : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ x ∧ x ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 := by
    simp only [Aeneas.Std.IScalar.cMin, Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin,
      Aeneas.Std.IScalar.rMax, Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax,
      Aeneas.Std.IScalarTy.numBits] at h ⊢
    omega
  exact val_ofInt x hbound

/-- Upper bound on the value of a 64-bit scalar. -/
theorem val_lt_two_pow63 (a : Std.I64) : a.val < 2 ^ 63 := by
  show a.bv.toInt < 2 ^ 63
  have := BitVec.toInt_lt (w := 64) (x := a.bv)
  simpa using this

/-- Lower bound on the value of a 64-bit scalar. -/
theorem neg_two_pow63_le_val (a : Std.I64) : -2 ^ 63 ≤ a.val := by
  show -2 ^ 63 ≤ a.bv.toInt
  have := BitVec.le_toInt (w := 64) (x := a.bv)
  simpa using this

/-- One-step unfolding of the loop, in "raw" match form matching the compiled body. -/
theorem loop_step_raw (rows rem : Std.I64) :
    arrange_coins_loop rows rem =
      (do
        let i ← rows + 1#i64
        if i ≤ rem then do
            let rm1 ← rem - i
            ok (ControlFlow.cont (i, rm1))
          else ok (ControlFlow.done rows)) >>= fun r =>
      match r with
        | ControlFlow.cont (a, b) => arrange_coins_loop a b
        | ControlFlow.done x => ok x := by
  obtain ⟨rows, rem⟩ := rows, rem
  conv_lhs => unfold arrange_coins_loop arrange_coins_loop.body
  conv_rhs => unfold arrange_coins_loop arrange_coins_loop.body
  rw [Aeneas.Std.loop]
  dsimp only
  congr 1
  funext r
  rcases r with ⟨a, b⟩
  · rfl
  · rfl

/-- Generic bind rearrangement over an abstract result value. -/
theorem bind_rearr (q : Result Std.I64) (rem rows : Std.I64) :
    ((q >>= fun i => if i ≤ rem then
          (rem - i : Result Std.I64) >>= fun rm1 => ok (ControlFlow.cont (i, rm1))
        else ok (ControlFlow.done rows)) >>= fun r =>
      match r with
        | ControlFlow.cont (a, b) => arrange_coins_loop a b
        | ControlFlow.done x => ok x) =
      q >>= fun i => if i ≤ rem then
          (rem - i : Result Std.I64) >>= fun rm1 => arrange_coins_loop i rm1
        else ok rows := by
  induction q using Aeneas.Std.Result.cases with
  | ret x =>
      rw [bind_tc_ok]
      by_cases hcond : x ≤ rem
      · simp only [if_pos hcond, bind_assoc, bind_tc_ok]
      · simp only [if_neg hcond, bind_tc_ok]
  | div => simp only [bind_tc_div]
  | vis i k =>
      rw [bind_assoc]
      congr 1
      funext out
      by_cases h : out ≤ rem
      · simp only [if_pos h, bind_tc_ok, bind_assoc]
      · simp only [if_neg h, bind_tc_ok]

/-- One-step unfolding of the loop, in cleaned-up monadic form. -/
theorem loop_step (rows rem : Std.I64) :
    arrange_coins_loop rows rem =
      (rows + 1#i64 : Result Std.I64) >>= fun i =>
        if i ≤ rem then (rem - i : Result Std.I64) >>= fun rm1 => arrange_coins_loop i rm1
        else ok rows := by
  rw [loop_step_raw]
  exact bind_rearr (rows + 1#i64) rem rows

/-- Triangular-number recurrence. -/
theorem T_succ (k : Int) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + k + 1 := by
  have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

theorem one_val : (1#i64 : Std.I64).val = 1 := by rfl

/-- Value of `rows + 1#i64` when `rows.val ≥ 0`. -/
theorem add_one_val (rows : Std.I64) (hrows : 0 ≤ rows.val)
    (hrows_b : rows.val + 1 < 2 ^ 63) :
    ∃ v : Std.I64, (rows + 1#i64 : Result Std.I64) = ok v ∧ v.val = rows.val + 1 := by
  have hv1 : (1#i64 : Std.I64).val = 1 := one_val
  have hlo : -2 ^ 63 ≤ rows.val + (1#i64 : Std.I64).val := by omega
  have hhi : rows.val + (1#i64 : Std.I64).val < 2 ^ 63 := by omega
  have hbound : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ rows.val + 1 ∧
      rows.val + 1 < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) := by
    simp only [Aeneas.Std.IScalarTy.numBits]
    constructor <;> omega
  refine ⟨Aeneas.Std.IScalar.ofIntCore (rows.val + 1) hbound, ?_, ?_⟩
  · rw [add_ok_inBounds]
    congr 2
    · exact hlo
    · exact hhi
  · exact val_ofIntCore _ _

/-- Characterization of the loop, with an explicit bound on the remaining
number of coins to enable strong induction. -/
theorem char_aux (N : ℕ) :
    ∀ rows rem : Std.I64, 0 ≤ rows.val → rows.val + rem.val + 1 < 2 ^ 62 → 0 ≤ rem.val →
    rem.val.toNat ≤ N →
    ∃ r : Std.I64, arrange_coins_loop rows rem = ok r ∧ 0 ≤ r.val ∧
      (r.val + 1) * (r.val + 2) / 2 > rows.val * (rows.val + 1) / 2 + rem.val ∧
      r.val * (r.val + 1) / 2 ≤ rows.val * (rows.val + 1) / 2 + rem.val := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro rows rem hrows hrows_b hrem hmeas
    have hpow2 : (2 : ℤ) ^ 62 = 4611686018427387904 := by norm_num
    have hpow63 : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
    have hrows_b63 : rows.val + 1 < 2 ^ 63 := by
      rw [hpow63]; rw [hpow2] at hrows_b; omega
    -- the value carried by the first coin probe
    obtain ⟨v, hv_eq, hv_val⟩ := add_one_val rows hrows hrows_b63
    -- decide whether the first step places a coin
    by_cases hcond : v ≤ rem
    · -- step: place coin `v`, recurse on `(v, rem-v)`
      -- value of the subtraction `rem - v`
      have hv_le_rem : v.val ≤ rem.val := IScalar.le_equiv v rem |>.mp hcond
      have hrem_hi : rem.val < 2 ^ 63 := val_lt_two_pow63 rem
      have hv_rem_nonneg : -2 ^ 63 ≤ rem.val - v.val := by
        have := neg_two_pow63_le_val v
        omega
      have hv_rem_hi : rem.val - v.val < 2 ^ 63 := by
        omega
      set w : Std.I64 := Aeneas.Std.IScalar.ofIntCore (rem.val - v.val)
        ⟨hv_rem_nonneg, hv_rem_hi⟩ with hw_def
      have hw_eq : (rem - v : Result Std.I64) = ok w :=
        sub_ok_inBounds rem v hv_rem_nonneg hv_rem_hi
      have hw_val : w.val = rem.val - v.val := by
        rw [hw_def]; exact val_ofIntCore _ _
      have hw_nonneg : 0 ≤ w.val := by rw [hw_val]; omega
      -- new measure is strictly smaller
      have hw_lt : w.val < rem.val := by rw [hw_val]; omega
      have hlt : w.val.toNat < N := by
        have hrem_nat : 0 ≤ rem.val := hrem
        have hwnat : w.val.toNat = w.val := Int.toNat_of_nonneg hw_nonneg
        have hremnat : rem.val.toNat = rem.val := Int.toNat_of_nonneg hrem_nat
        have : w.val < (N : ℤ) := by
          calc w.val < rem.val := hw_lt
            _ ≤ (N : ℤ) := by rw [← hremnat]; exact_mod_cast hmeas
        omega
      -- apply the induction hypothesis at `(v, w)`
      have hpow : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
      have hrem_hi' : rem.val < 9223372036854775808 := by rw [← hpow]; exact hrem_hi
      have hrows_v : 0 ≤ v.val := by rw [hv_val]; omega
      -- new bound: v.val + w.val + 1 < 2^62, which reduces to rem.val + 1 < 2^62
      have hbound_vw : v.val + w.val + 1 < 2 ^ 62 := by
        rw [hv_val, hw_val, hpow2]; omega
      obtain ⟨r', hr'_eq, hr'_nonneg, hr'_hi, hr'_le⟩ :=
        ih w.val.toNat hlt v w hrows_v hbound_vw hw_nonneg (le_refl _)
      have hvsucc := T_succ rows.val
      have hv_le_rem' : v.val ≤ rem.val := IScalar.le_equiv v rem |>.mp hcond
      have hTv : v.val * (v.val + 1) / 2 =
          rows.val * (rows.val + 1) / 2 + rows.val + 1 := by
        have hprod : v.val * (v.val + 1) = (rows.val + 1) * (rows.val + 2) := by
          rw [hv_val]; ring
        omega
      refine ⟨r', ?_, hr'_nonneg, ?_, ?_⟩
      · -- rewrite the loop execution
        rw [loop_step, hv_eq, bind_tc_ok, if_pos hcond, hw_eq, bind_tc_ok]
        exact hr'_eq
      · -- upper inequality
        omega
      · omega
    · -- termination: result is `rows`
      refine ⟨rows, ?_, hrows, ?_, ?_⟩
      · rw [loop_step, hv_eq]
        simp only [bind_tc_ok, if_neg hcond]
      · -- T(rows+1) > T(rows) + rem
        have hT := T_succ rows.val
        have hv_rem : ¬ (rows.val + 1 ≤ rem.val) := by
          intro hle
          apply hcond
          refine IScalar.le_equiv v rem |>.mpr ?_
          rw [hv_val]
          exact hle
        omega
      · -- T(rows) ≤ T(rows) + rem
        omega

/-- Characterization of the loop: starting from `rows` coins already placed and
`rem` coins remaining, the loop terminates with a result `r` whose value is the
total number of coins placed, satisfying `T(r) ≤ T(rows) + rem < T(r+1)`. -/
theorem char (rows rem : Std.I64) (hrows : 0 ≤ rows.val)
    (hbound : rows.val + rem.val + 1 < 2 ^ 62) (hrem : 0 ≤ rem.val) :
    ∃ r : Std.I64, arrange_coins_loop rows rem = ok r ∧ 0 ≤ r.val ∧
      (r.val + 1) * (r.val + 2) / 2 > rows.val * (rows.val + 1) / 2 + rem.val ∧
      r.val * (r.val + 1) / 2 ≤ rows.val * (rows.val + 1) / 2 + rem.val :=
  char_aux rem.val.toNat rows rem hrows hbound hrem le_rfl

/-- Extraction of the value carried by an `ok` result, ignoring divergent or
intermediate computations. -/
def resVal {α : Type} : Result α → Option α := fun t =>
  Aeneas.Std.Result.cases (motive := fun _ => Option α) t
    (fun a => some a) (fun _ _ => none) none

theorem resVal_ok {α : Type} (a : α) : resVal (ok a) = some a := rfl

/-- Injectivity of the `ok` constructor on results. -/
theorem ok_inj {α : Type} (a b : α) (h : (ok a : Result α) = ok b) : a = b := by
  have hh := congrArg resVal h
  rw [resVal_ok, resVal_ok] at hh
  exact Option.some.inj hh

/-- Characterization of the loop for a *given* result `r`: if the loop starting
from `rows`, `rem` terminates in `ok r`, then `r` lies in the interval
`[T(rows), T(rows)+rem, T(rows)+rem)`.  Proved directly by strong induction on
the remaining number of coins, destructuring the single computation step. -/
theorem char_res (N : ℕ) :
    ∀ rows rem r : Std.I64, 0 ≤ rows.val → rows.val + rem.val + 1 < 2 ^ 62 →
      0 ≤ rem.val → rem.val.toNat ≤ N →
      arrange_coins_loop rows rem = ok r →
      0 ≤ r.val ∧
        (r.val + 1) * (r.val + 2) / 2 > rows.val * (rows.val + 1) / 2 + rem.val ∧
        r.val * (r.val + 1) / 2 ≤ rows.val * (rows.val + 1) / 2 + rem.val := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro rows rem r hrows hbound hrem hmeas heq
    have hpow2 : (2 : ℤ) ^ 62 = 4611686018427387904 := by norm_num
    have hpow63 : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
    have hrows_b63 : rows.val + 1 < 2 ^ 63 := by
      rw [hpow63]; rw [hpow2] at hbound; omega
    obtain ⟨v, hv_eq, hv_val⟩ := add_one_val rows hrows hrows_b63
    rw [loop_step, hv_eq, bind_tc_ok] at heq
    by_cases hcond : v ≤ rem
    · -- place coin `v`, recurse on `(v, rem-v)`
      have hv_le_rem : v.val ≤ rem.val := IScalar.le_equiv v rem |>.mp hcond
      have hrem_hi : rem.val < 2 ^ 63 := val_lt_two_pow63 rem
      have hv_rem_nonneg : -2 ^ 63 ≤ rem.val - v.val := by
        have := neg_two_pow63_le_val v; omega
      have hv_rem_hi : rem.val - v.val < 2 ^ 63 := by omega
      set w : Std.I64 := Aeneas.Std.IScalar.ofIntCore (rem.val - v.val)
        ⟨hv_rem_nonneg, hv_rem_hi⟩ with hw_def
      have hw_eq : (rem - v : Result Std.I64) = ok w :=
        sub_ok_inBounds rem v hv_rem_nonneg hv_rem_hi
      have hw_val : w.val = rem.val - v.val := by
        rw [hw_def]; exact val_ofIntCore _ _
      rw [if_pos hcond, hw_eq, bind_tc_ok] at heq
      -- new measure smaller
      have hw_nonneg : 0 ≤ w.val := by rw [hw_val]; omega
      have hw_lt : w.val < rem.val := by rw [hw_val]; omega
      have hlt : w.val.toNat < N := by
        have hrem_nat : 0 ≤ rem.val := hrem
        have hwnat : w.val.toNat = w.val := Int.toNat_of_nonneg hw_nonneg
        have hremnat : rem.val.toNat = rem.val := Int.toNat_of_nonneg hrem_nat
        have : w.val < (N : ℤ) := by
          calc w.val < rem.val := hw_lt
            _ ≤ (N : ℤ) := by rw [← hremnat]; exact_mod_cast hmeas
        omega
      -- recurse
      have hrows_v : 0 ≤ v.val := by rw [hv_val]; omega
      have hbound_vw : v.val + w.val + 1 < 2 ^ 62 := by
        rw [hv_val, hw_val, hpow2]; omega
      obtain ⟨hr1, hr2, hr3⟩ :=
        ih w.val.toNat hlt v w r hrows_v hbound_vw hw_nonneg (le_refl _) heq
      -- translate inequalities back to `(rows, rem)`
      have hTv : v.val * (v.val + 1) / 2 =
          rows.val * (rows.val + 1) / 2 + rows.val + 1 := by
        have hT := T_succ rows.val
        have heqv : v.val * (v.val + 1) = (rows.val + 1) * (rows.val + 2) := by
          rw [hv_val]; ring
        rw [heqv]
        exact hT
      -- key: T(v) + (rem - v) = T(rows) + rem, since v = rows+1
      have hTv2 : v.val * (v.val + 1) / 2 + w.val
          = rows.val * (rows.val + 1) / 2 + rem.val := by
        omega
      refine ⟨hr1, ?_, ?_⟩
      · omega
      · omega
    · -- termination: result is `rows`, so r = rows
      rw [if_neg hcond] at heq
      have hrr : r = rows := ok_inj r rows heq.symm
      rw [hrr]
      have hT := T_succ rows.val
      have hv_rem : ¬ (rows.val + 1 ≤ rem.val) := by
        intro hle
        apply hcond
        refine IScalar.le_equiv v rem |>.mpr ?_
        rw [hv_val]; exact hle
      refine ⟨hrows, ?_, ?_⟩
      · omega
      · omega

/-- Monotonicity of the triangular number on nonnegative integers. -/
theorem T_mono {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * (a + 1) / 2 ≤ b * (b + 1) / 2 := by
  have hprod : a * (a + 1) ≤ b * (b + 1) := by nlinarith
  omega

/-- Uniqueness of the "staircase row" number: if both `a` and `b` (nonnegative)
lie in the interval `[T(·), T(·+1))` at the same `n`, they are equal. -/
theorem T_unique {a b n : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hla : a * (a + 1) / 2 ≤ n) (hla' : n < (a + 1) * (a + 2) / 2)
    (hlb : b * (b + 1) / 2 ≤ n) (hlb' : n < (b + 1) * (b + 2) / 2) :
    a = b := by
  rcases lt_trichotomy a b with h | h | h
  · -- a < b ⟹ T(a+1) ≤ T(b) ≤ n < T(a+1), contradiction
    have h1 : (a + 1) * (a + 2) / 2 ≤ b * (b + 1) / 2 := by
      have h := T_mono (a := a + 1) (b := b) (by omega) (by omega)
      have heq : (a + 1) * (a + 1 + 1) = (a + 1) * (a + 2) := by ring
      rwa [heq] at h
    omega
  · exact h
  · -- b < a ⟹ T(b+1) ≤ T(a) ≤ n < T(b+1), contradiction
    have h1 : (b + 1) * (b + 2) / 2 ≤ a * (a + 1) / 2 := by
      have h := T_mono (a := b + 1) (b := a) (by omega) (by omega)
      have heq : (b + 1) * (b + 1 + 1) = (b + 1) * (b + 2) := by ring
      rwa [heq] at h
    omega

end AegisDev.ArrangeCoins

end -- Aegis.ArrangeCoins.Code.Helpers

/-!
# Specifications of `Aegis.ArrangeCoins.arrange_coins`

LeetCode problem `arranging-coins`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.ArrangeCoins (arrange_coins arrange_coins_loop)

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
  have hpow : (2 : ℤ) ^ 62 = 4611686018427387904 := by norm_num
  -- unfold the loop
  have hloop : arrange_coins n = arrange_coins_loop 0#i64 n := rfl
  -- bounds on n
  have hn_lo : 0 ≤ n.val := by omega
  have hn_bound : (0#i64 : Std.I64).val + n.val + 1 < 2 ^ 62 := by
    have : (0#i64 : Std.I64).val = 0 := rfl
    rw [this, hpow]; omega
  -- the loop execution equals `ok r`
  have heq : arrange_coins_loop (0#i64) n = ok r := by rw [← hloop]; exact hr
  -- apply the characterization (for a given result) at rows = 0, rem = n
  obtain ⟨hr_nonneg, hr_hi, hr_le⟩ :=
    AegisDev.ArrangeCoins.char_res n.val.toNat (0#i64) n r (by simp) hn_bound hn_lo
      (le_rfl) heq
  -- the two triangular inequalities, with T(0) = 0
  have hT0 : (0#i64 : Std.I64).val * ((0#i64 : Std.I64).val + 1) / 2 = 0 := by
    have : (0#i64 : Std.I64).val = 0 := rfl
    rw [this]; norm_num
  have hle : r.val * (r.val + 1) / 2 ≤ n.val := by
    have h := hr_le
    rw [hT0] at h
    omega
  have hlt : n.val < (r.val + 1) * (r.val + 2) / 2 := by
    have h := hr_hi
    rw [hT0] at h
    omega
  -- k lies in the same interval
  have hk_T_le : k * (k + 1) / 2 ≤ n.val := by
    have : T k = k * (k + 1) / 2 := rfl
    rw [this] at hn; omega
  have hk_T_lt : n.val < (k + 1) * (k + 2) / 2 := by
    have hsucc := AegisDev.ArrangeCoins.T_succ k
    have hTk : T k = k * (k + 1) / 2 := rfl
    rw [hTk] at hn
    omega
  -- uniqueness gives r.val = k
  exact AegisDev.ArrangeCoins.T_unique hr_nonneg (by omega) hle hlt hk_T_le hk_T_lt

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

section Probe
example (r rem : Std.I64) : arrange_coins_loop r rem = arrange_coins_loop r rem := rfl
end Probe

end AegisSpec.ArrangeCoins
