import Aegis.BulbSwitch.Code.Funs

/-
Proof of `spec_1` (bulb-switcher).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BulbSwitch.Code.Char

/-!
# Operational characterization of `bulb_switch`

This module develops a denotational/operational characterization of the
`bulb_switch` function defined in `Aegis.BulbSwitch.Code.Funs`.

The function is built on the Aeneas effect monad `Result α = ITree RustEffect α`
where `Std.I64 = IScalar IScalarTy.I64` (a value-with-side-effects type whose
operations go through `IScalar.tryMk` with bounds checking).  We show that, for
in-range inputs, the computation is deterministic and computes `Nat.sqrt n` when
searching from `0`.
-/

open Aeneas Aeneas.Std Result ControlFlow Data.Coinductive

namespace Aegis.BulbSwitch

set_option maxRecDepth 100000

/-- Bounds proof for an integer strictly inside the 64-bit signed range. -/
theorem i64_bounds {x : ℤ} (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) :
    -2 ^ (64 - 1) ≤ x ∧ x < 2 ^ (64 - 1) := ⟨h1, h2⟩

/-- `tryMk` on a value inside the range reduces to `ok` of the core value. -/
theorem tryMk_eq_ok {x : ℤ} (h : -2 ^ (64 - 1) ≤ x ∧ x < 2 ^ (64 - 1)) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x
      = ok (Aeneas.Std.IScalar.ofIntCore x h) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [decide_eq_true_eq]
    exact h
  simp only [hb, dif_pos]
  rfl

/-- Coercion of a core value back to the integer we inserted (when in range). -/
theorem val_ofIntCore {x : ℤ} (h : -2 ^ (64 - 1) ≤ x ∧ x < 2 ^ (64 - 1)) :
    ((Aeneas.Std.IScalar.ofIntCore x h : Std.I64) : ℤ) = x := by
  have h1 := h.1
  have h2 := h.2
  show ((Aeneas.Std.IScalar.ofIntCore x h : Std.I64).bv.toInt : ℤ) = x
  exact BitVec.toInt_ofInt_eq_self (by norm_num) h1 h2

/-- Adding `1` to an in-range integer reduces, in the effect monad, to `ok` of the
core value of `r.val + 1`. -/
theorem add_one_eq_ok (r : Std.I64) (h : -2 ^ (64 - 1) ≤ r.val + 1 ∧ r.val + 1 < 2 ^ (64 - 1)) :
    r + 1#i64 = ok (Aeneas.Std.IScalar.ofIntCore (r.val + 1) h) := by
  show Aeneas.Std.IScalar.add r (1#i64) = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (↑r + ↑(1#i64)) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [decide_eq_true_eq]
    have e1 : ((1#i64 : Std.I64) : ℤ) = 1 := rfl
    have e2 : ((r : Std.I64) : ℤ) = r.val := rfl
    rw [e1, e2]
    exact h
  simp only [hb, dif_pos]
  rfl

/-- Multiplying two in-range integers reduces, in the effect monad, to `ok` of the
core value of the product. -/
theorem mul_eq_ok (a b : Std.I64)
    (h : -2 ^ (64 - 1) ≤ (a : ℤ) * (b : ℤ) ∧ (a : ℤ) * (b : ℤ) < 2 ^ (64 - 1)) :
    a * b = ok (Aeneas.Std.IScalar.ofIntCore ((a : ℤ) * (b : ℤ)) h) := by
  show Aeneas.Std.IScalar.mul a b = _
  unfold Aeneas.Std.IScalar.mul Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 ((a : ℤ) * (b : ℤ)) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [decide_eq_true_eq]
    exact h
  simp only [hb, dif_pos]
  rfl

/-- Unfolding equation for the loop: one step of the fixpoint. -/
theorem loop_step (n r : Std.I64) :
    bulb_switch_loop n r =
      (bulb_switch_loop.body n r >>= fun r =>
        match r with
          | cont x => bulb_switch_loop n x
          | done x => ok x) := by
  rw [bulb_switch_loop.eq_def, Aeneas.Std.loop.eq_1]
  simp only [← bulb_switch_loop.eq_def]
  congr 1
  funext r
  cases r <;> rfl

/-- A value whose absolute value is at most `10^18` sits strictly inside the 64-bit range. -/
theorem in_i64_range {v : ℤ} (h1 : -10^18 ≤ v) (h2 : v ≤ 10^18) :
    -2 ^ (64 - 1) ≤ v ∧ v < 2 ^ (64 - 1) := by
  have hbig : (10:ℤ)^18 < 2 ^ (64 - 1) := by norm_num
  refine ⟨?_, ?_⟩
  · linarith
  · linarith

/-- Bounds proof that the square-root value sits in the 64-bit range. -/
theorem sqrt_in_i64_range (N : ℕ) (hNub : N ≤ 10^18) :
    -2 ^ (64 - 1) ≤ (Nat.sqrt N : ℤ) ∧ (Nat.sqrt N : ℤ) < 2 ^ (64 - 1) := by
  have hsqrub : (Nat.sqrt N : ℤ) ≤ 10^18 := by
    have h1 : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
    have h2 : (Nat.sqrt N : ℤ) ≤ (N : ℤ) := by exact_mod_cast h1
    have h3 : (N : ℤ) ≤ 10^18 := by exact_mod_cast hNub
    linarith
  exact in_i64_range (by linarith) hsqrub

/-- One step of the loop body, when the comparison succeeds: we continue with the
core value of `r.val + 1`. -/
theorem body_step_cont (n r : Std.I64)
    (hr1 : -2 ^ (64 - 1) ≤ r.val + 1 ∧ r.val + 1 < 2 ^ (64 - 1))
    (hmul : -2 ^ (64 - 1) ≤ (r.val + 1) * (r.val + 1) ∧ (r.val + 1) * (r.val + 1) < 2 ^ (64 - 1))
    (hcond : (r.val + 1) * (r.val + 1) ≤ n.val) :
    bulb_switch_loop.body n r =
      ok (cont (Aeneas.Std.IScalar.ofIntCore (r.val + 1) hr1)) := by
  show (r + 1#i64 >>= fun i => i * i >>= fun i1 => if i1 ≤ n then ok (cont i) else ok (done r)) = _
  rw [add_one_eq_ok r hr1]
  rw [bind_tc_ok]
  have hmul' : -2 ^ (64 - 1) ≤
        ((Aeneas.Std.IScalar.ofIntCore (r.val + 1) hr1 : Std.I64) : ℤ) *
          ((Aeneas.Std.IScalar.ofIntCore (r.val + 1) hr1 : Std.I64) : ℤ) ∧
      ((Aeneas.Std.IScalar.ofIntCore (r.val + 1) hr1 : Std.I64) : ℤ) *
          ((Aeneas.Std.IScalar.ofIntCore (r.val + 1) hr1 : Std.I64) : ℤ) < 2 ^ (64 - 1) := by
    rw [val_ofIntCore hr1]; exact hmul
  rw [mul_eq_ok (Aeneas.Std.IScalar.ofIntCore (r.val + 1) hr1)
    (Aeneas.Std.IScalar.ofIntCore (r.val + 1) hr1) hmul']
  rw [bind_tc_ok]
  simp only [IScalar.le_equiv, show ((Aeneas.Std.IScalar.ofIntCore ((r.val + 1) * (r.val + 1)) _ : Std.I64) : ℤ) = (r.val + 1) * (r.val + 1) from val_ofIntCore hmul, val_ofIntCore hr1]
  rw [if_pos hcond]

/-- One step of the loop body, when the comparison fails: we are done, returning `r`. -/
theorem body_step_done (n r : Std.I64)
    (hr1 : -2 ^ (64 - 1) ≤ r.val + 1 ∧ r.val + 1 < 2 ^ (64 - 1))
    (hmul : -2 ^ (64 - 1) ≤ (r.val + 1) * (r.val + 1) ∧ (r.val + 1) * (r.val + 1) < 2 ^ (64 - 1))
    (hcond : ¬ ((r.val + 1) * (r.val + 1) ≤ n.val)) :
    bulb_switch_loop.body n r = ok (done r) := by
  show (r + 1#i64 >>= fun i => i * i >>= fun i1 => if i1 ≤ n then ok (cont i) else ok (done r)) = _
  rw [add_one_eq_ok r hr1]
  rw [bind_tc_ok]
  have hmul' : -2 ^ (64 - 1) ≤
        ((Aeneas.Std.IScalar.ofIntCore (r.val + 1) hr1 : Std.I64) : ℤ) *
          ((Aeneas.Std.IScalar.ofIntCore (r.val + 1) hr1 : Std.I64) : ℤ) ∧
      ((Aeneas.Std.IScalar.ofIntCore (r.val + 1) hr1 : Std.I64) : ℤ) *
          ((Aeneas.Std.IScalar.ofIntCore (r.val + 1) hr1 : Std.I64) : ℤ) < 2 ^ (64 - 1) := by
    rw [val_ofIntCore hr1]; exact hmul
  rw [mul_eq_ok (Aeneas.Std.IScalar.ofIntCore (r.val + 1) hr1)
    (Aeneas.Std.IScalar.ofIntCore (r.val + 1) hr1) hmul']
  rw [bind_tc_ok]
  simp only [IScalar.le_equiv, show ((Aeneas.Std.IScalar.ofIntCore ((r.val + 1) * (r.val + 1)) _ : Std.I64) : ℤ) = (r.val + 1) * (r.val + 1) from val_ofIntCore hmul, val_ofIntCore hr1]
  rw [if_neg hcond]

/-- Characterization of the loop by strong induction on the gap to `Nat.sqrt n`.
We state the conclusion existentially to avoid elaborating the embedded bounds
proof (which triggers deep recursion) inside the quantified goal. -/
theorem loop_char (n : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 10^18)
    (N : ℕ) (hN : N = n.val.toNat) (hNub : N ≤ 10^18) :
    ∀ (r : Std.I64), 0 ≤ r.val → r.val ≤ (Nat.sqrt N : ℤ) →
      ∃ v : Std.I64, v.val = (Nat.sqrt N : ℤ) ∧ bulb_switch_loop n r = ok v := by
  -- strong induction on the gap `Nat.sqrt N - r.val.toNat`
  have key : ∀ d : ℕ, ∀ (r : Std.I64), r.val.toNat + d = Nat.sqrt N →
      0 ≤ r.val → r.val ≤ (Nat.sqrt N : ℤ) →
      ∃ v : Std.I64, v.val = (Nat.sqrt N : ℤ) ∧ bulb_switch_loop n r = ok v := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d IH =>
      intro r hr_eq hr0 hrsqrt
      -- `r.val ≤ sqrt N ≤ 10^9`.
      have hr_le_sqrt : r.val ≤ (Nat.sqrt N : ℤ) := hrsqrt
      have hNval : (N : ℤ) = n.val := by
        rw [hN]; exact Int.toNat_of_nonneg hn
      -- r.val.toNat ≤ sqrt N
      have hle : r.val.toNat ≤ Nat.sqrt N := by
        have h : (r.val.toNat : ℤ) ≤ (Nat.sqrt N : ℤ) := by
          have e : ((r.val.toNat : ℤ)) = r.val := Int.toNat_of_nonneg hr0
          rw [e]; exact hrsqrt
        exact_mod_cast h
      -- sqrt N ≤ 10^9, hence r.val ≤ 10^9
      have hsqrt9 : Nat.sqrt N ≤ 10^9 := by
        nlinarith [Nat.sqrt_le' N, Nat.zero_le N, hNub]
      have hr_le_9 : r.val ≤ (10^9 : ℤ) := by
        have h : (Nat.sqrt N : ℤ) ≤ (10^9 : ℤ) := by exact_mod_cast hsqrt9
        linarith
      -- bounds on r.val + 1 and its square
      have hr1_lo : -2 ^ (64 - 1) ≤ r.val + 1 := by
        have hbig : -(2:ℤ)^(64-1) ≤ -10^9 := by norm_num
        linarith
      have hr1_hi : r.val + 1 < 2 ^ (64 - 1) := by
        have hbig : (10:ℤ)^9 + 1 < 2 ^ (64 - 1) := by norm_num
        linarith
      have hsq_hi : (r.val + 1) * (r.val + 1) < 2 ^ (64 - 1) := by
        have hbig : (10:ℤ)^18 + 2 * 10^9 + 1 < 2 ^ (64 - 1) := by norm_num
        nlinarith [hr0, hr1_hi, hr_le_9]
      have hsq_lo : -2 ^ (64 - 1) ≤ (r.val + 1) * (r.val + 1) := by
        nlinarith [hr0, hr1_lo]
      by_cases hcond : (r.val + 1) * (r.val + 1) ≤ n.val
      · -- condition true: continue
        -- gap decreases: r.val.toNat < sqrt N
        have hlt : r.val.toNat < Nat.sqrt N := by
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · -- r.val.toNat = sqrt N: then (r.val+1)^2 = (sqrt N + 1)^2 > N = n.val
            exfalso
            have hge : ¬ ((r.val + 1) * (r.val + 1) ≤ n.val) := by
              -- r.val.toNat = sqrt N so r.val = sqrt N (as nonneg ints)
              have hr_eq_val : r.val = (Nat.sqrt N : ℤ) := by
                have e : ((r.val.toNat : ℤ)) = r.val := Int.toNat_of_nonneg hr0
                rw [← e, h]
              -- (sqrt N + 1)^2 > N
              have hlt' : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
              have hNlt : (N : ℤ) < ((Nat.sqrt N : ℤ) + 1) * ((Nat.sqrt N : ℤ) + 1) := by
                have : ((N : ℤ)) < (((Nat.sqrt N + 1) ^ 2 : ℕ) : ℤ) := by exact_mod_cast hlt'
                push_cast at this; nlinarith
              rw [hr_eq_val]
              rw [hNval] at hNlt
              nlinarith
            exact hge hcond
        -- apply IH to ofIntCore (r.val+1)
        set r' : Std.I64 := Aeneas.Std.IScalar.ofIntCore (r.val + 1) ⟨hr1_lo, hr1_hi⟩ with hr'_def
        have hr'_val : r'.val = r.val + 1 := val_ofIntCore _
        have hr'_toNat : r'.val.toNat = r.val.toNat + 1 := by
          have : (0:ℤ) ≤ r.val + 1 := by linarith
          omega
        have hd1 : 1 ≤ d := by
          rcases Nat.eq_zero_or_pos d with h0 | h0
          · exfalso; rw [h0] at hr_eq; omega
          · exact h0
        have hdle : d ≤ Nat.sqrt N := by
          have h0 : 0 ≤ r.val.toNat := Nat.zero_le _
          omega
        have hgap : r'.val.toNat + (d - 1) = Nat.sqrt N := by
          rw [hr'_toNat]
          omega
        have hr0' : 0 ≤ r'.val := by rw [hr'_val]; linarith
        have hrsqrt' : r'.val ≤ (Nat.sqrt N : ℤ) := by
          rw [hr'_val]
          -- r.val.toNat < sqrt N ⟹ r.val + 1 ≤ sqrt N
          have e : ((r.val.toNat : ℤ)) = r.val := Int.toNat_of_nonneg hr0
          omega
        have hdlt : d - 1 < d := by omega
        obtain ⟨v, hv_val, hv_eq⟩ := IH (d - 1) hdlt r' hgap hr0' hrsqrt'
        refine ⟨v, hv_val, ?_⟩
        rw [loop_step n r, body_step_cont n r ⟨hr1_lo, hr1_hi⟩ ⟨hsq_lo, hsq_hi⟩ hcond,
          bind_tc_ok]
        exact hv_eq
      · -- condition false: done, r.val = sqrt N
        -- must have r.val.toNat = sqrt N
        have heq : r.val.toNat = Nat.sqrt N := by
          by_contra hne
          have hlt : r.val.toNat < Nat.sqrt N := lt_of_le_of_ne hle hne
          apply hcond
          have h1 : (r.val.toNat + 1) ≤ Nat.sqrt N := by omega
          have h2 : ((r.val.toNat + 1 : ℕ) : ℤ) ≤ (Nat.sqrt N : ℤ) := by exact_mod_cast h1
          have hsq : (Nat.sqrt N) ^ 2 ≤ N := Nat.sqrt_le' N
          have hrval : ((r.val.toNat : ℤ)) = r.val := Int.toNat_of_nonneg hr0
          have hprod : (r.val + 1) * (r.val + 1) = ((r.val.toNat + 1 : ℕ) : ℤ) ^ 2 := by
            push_cast; rw [hrval]; ring
          have hsqZ : (Nat.sqrt N : ℤ) ^ 2 ≤ (N : ℤ) := by exact_mod_cast hsq
          have hle2 : ((r.val.toNat + 1 : ℕ) : ℤ) ^ 2 ≤ (Nat.sqrt N : ℤ) ^ 2 := by
            apply pow_le_pow_left₀ (by positivity) h2
          have hnN : (N : ℤ) = n.val := hNval
          nlinarith [hprod, hle2, hsqZ, hnN]
        refine ⟨r, ?_, ?_⟩
        · show r.val = (Nat.sqrt N : ℤ)
          have e : ((r.val.toNat : ℤ)) = r.val := Int.toNat_of_nonneg hr0
          rw [← e, heq]
        · rw [loop_step n r, body_step_done n r ⟨hr1_lo, hr1_hi⟩ ⟨hsq_lo, hsq_hi⟩ hcond,
            bind_tc_ok]
  intro r hr0 hrsqrt
  have hle : r.val.toNat ≤ Nat.sqrt N := by
    have h : (r.val.toNat : ℤ) ≤ (Nat.sqrt N : ℤ) := by
      have : ((r.val.toNat : ℤ)) = r.val := Int.toNat_of_nonneg hr0
      rw [this]; exact hrsqrt
    exact_mod_cast h
  exact key (Nat.sqrt N - r.val.toNat) r (by omega) hr0 hrsqrt

/-- The value `0#i64` sits at zero. -/
theorem val_zero_i64 : (0#i64 : Std.I64).val = 0 := rfl

/-- Operational characterization of `bulb_switch` for nonnegative inputs:
it computes `Nat.sqrt (n.val.toNat)`. -/
theorem bulb_switch_eq (n : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 10^18) :
    ∃ v : Std.I64, v.val = (Nat.sqrt n.val.toNat : ℤ) ∧ bulb_switch n = ok v := by
  by_cases hpos : n ≤ 0#i64
  · -- n ≤ 0 and 0 ≤ n.val force n.val = 0
    have hn0 : n.val = 0 := by
      have hle : n.val ≤ 0 := by
        have hiff := Aeneas.Std.IScalar.le_equiv n (0#i64)
        have := hiff.mp hpos
        simpa using this
      omega
    have hN0 : n.val.toNat = 0 := by omega
    refine ⟨0#i64, ?_, ?_⟩
    · rw [val_zero_i64, hN0]; rfl
    · show (dite (n ≤ 0#i64) (fun _ => ok (0#i64)) (fun _ => bulb_switch_loop n 0#i64)) = ok 0#i64
      exact dif_pos hpos
  · -- n > 0: run the loop from 0
    have hNub : n.val.toNat ≤ 10^18 := by
      have : (n.val.toNat : ℤ) ≤ 10^18 := by
        rw [Int.toNat_of_nonneg hn]; exact hn_ub
      exact_mod_cast this
    have h0val : (0#i64 : Std.I64).val = 0 := rfl
    have hsqrt0 : (0#i64 : Std.I64).val ≤ (Nat.sqrt n.val.toNat : ℤ) := by
      rw [h0val]; positivity
    obtain ⟨v, hv_val, hv_eq⟩ :=
      loop_char n hn hn_ub n.val.toNat rfl hNub (0#i64) (by rw [h0val]) hsqrt0
    refine ⟨v, hv_val, ?_⟩
    show (dite (n ≤ 0#i64) (fun _ => ok (0#i64)) (fun _ => bulb_switch_loop n 0#i64)) = ok v
    rw [dif_neg hpos]
    exact hv_eq

end Aegis.BulbSwitch

end -- Aegis.BulbSwitch.Code.Char

section -- inlined from Aegis.BulbSwitch.Code.ResultInj

open Aeneas Aeneas.Std Result Data.Coinductive

namespace Aegis.BulbSwitch

/-- Injectivity at the coinductive fold level. -/
theorem fold_ret_inj {α : Type u} {a b : α}
    (h : @ITree.fold RustEffect α (ITreeF.ret a) = @ITree.fold RustEffect α (ITreeF.ret b)) :
    a = b :=
  (ITreeF.ret.injEq a b).mp (ITree.fold_injective h)

/-- Injectivity of `ok` on the Aeneas result monad. -/
theorem ok_inj {α : Type u} {a b : α} (h : ok a = ok b) : a = b := by
  unfold Aeneas.Std.Result at h
  exact fold_ret_inj h

end Aegis.BulbSwitch

end -- Aegis.BulbSwitch.Code.ResultInj

/-!
# Specifications of `Aegis.BulbSwitch.bulb_switch`

LeetCode problem `bulb-switcher`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.BulbSwitch

open Aegis.BulbSwitch (bulb_switch)

def isSquare (z : ℤ) : Prop := ∃ k : ℤ, z = k * k

noncomputable def squareCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter (fun (i : ℕ) => isSquare (i : ℤ))).card

noncomputable def posDivisorCount (i : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 i).filter (fun d => d ∣ i)).card

noncomputable def oddDivisorCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter (fun i => Odd (posDivisorCount i))).card

/-- The number of perfect squares in `[1, N]` is `Nat.sqrt N`. -/
theorem squareCount_eq_sqrt (N : ℕ) : squareCount N = Nat.sqrt N := by
  classical
  unfold squareCount
  have hset : ((Finset.Icc 1 N).filter (fun (i : ℕ) => isSquare (i : ℤ)))
      = (Finset.Icc 1 (Nat.sqrt N)).image (fun k => k * k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hi1, hiN⟩, k, hk⟩
      -- `hk : (i : ℤ) = k * k`; use `m = k.natAbs`
      refine ⟨k.natAbs, ⟨?_, ?_⟩, ?_⟩
      · -- 1 ≤ k.natAbs
        rcases eq_or_ne k 0 with hk0 | hk0
        · subst hk0; simp at hk; omega
        · have : k.natAbs ≠ 0 := by
            simpa [Int.natAbs_eq_zero] using hk0
          omega
      · -- k.natAbs ≤ sqrt N
        rw [Nat.le_sqrt]
        have hcast : ((k.natAbs : ℕ) : ℤ) * ((k.natAbs : ℕ) : ℤ) = k * k :=
          Int.natAbs_mul_self' k
        have : ((k.natAbs * k.natAbs : ℕ) : ℤ) ≤ (N : ℤ) := by
          rw [Nat.cast_mul, hcast, ← hk]; exact_mod_cast hiN
        exact_mod_cast this
      · -- k.natAbs * k.natAbs = i
        have hcast : ((k.natAbs : ℕ) : ℤ) * ((k.natAbs : ℕ) : ℤ) = k * k :=
          Int.natAbs_mul_self' k
        have : ((k.natAbs * k.natAbs : ℕ) : ℤ) = (i : ℤ) := by
          rw [Nat.cast_mul, hcast, hk]
        exact_mod_cast this
    · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
      refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩, (k : ℤ), ?_⟩
      · have : k * k ≤ N := Nat.le_sqrt.mp hkN
        exact this
      · push_cast; ring
  rw [hset, Finset.card_image_of_injective _ (fun a b h => Nat.mul_self_inj.mp h),
    Nat.card_Icc]
  omega

/-- Whenever bulb_switch(n) returns a result r, r equals the number of integers i with 1 <= i <= n for which there exists an integer k such that i = k*k. Equivalently, r is the number of perfect squares in the interval [1, n] (this count is 0 when n = 0).
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_1 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    r.val = (squareCount n.val.toNat : ℤ) := by
  obtain ⟨v, hv_val, hv_eq⟩ := Aegis.BulbSwitch.bulb_switch_eq n hn (by linarith)
  have huv : ok r = ok v := hr.symm.trans hv_eq
  have hrv : r = v := Aegis.BulbSwitch.ok_inj huv
  rw [hrv, hv_val, squareCount_eq_sqrt]

theorem spec_1_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), r.val = (squareCount n.val.toNat : ℤ)) := by
  sorry

/-- For every n with 0 <= n <= 1000000000, the call bulb_switch(n) returns some result r; it does not fail, panic, or overflow.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_2 (n : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000) :
    ∃ r : Std.I64, bulb_switch n = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (n : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000), ∃ r : Std.I64, bulb_switch n = ok r) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, 0 <= r <= n and r <= 31622.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_3 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    0 ≤ r.val ∧ r.val ≤ n.val ∧ r.val ≤ 31622 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), 0 ≤ r.val ∧ r.val ≤ n.val ∧ r.val ≤ 31622) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, r*r <= n.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_4 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    r.val * r.val ≤ n.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), r.val * r.val ≤ n.val) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, n < (r+1)*(r+1).
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_5 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    n.val < (r.val + 1) * (r.val + 1) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), n.val < (r.val + 1) * (r.val + 1)) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, r = 0 if and only if n = 0.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_6 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    r.val = 0 ↔ n.val = 0 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), r.val = 0 ↔ n.val = 0) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, r = 1 if and only if 1 <= n <= 3.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_7 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    r.val = 1 ↔ 1 ≤ n.val ∧ n.val ≤ 3 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), r.val = 1 ↔ 1 ≤ n.val ∧ n.val ≤ 3) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, r equals the number of integers i with 1 <= i <= n whose number of positive divisors is odd.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_8 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    r.val = (oddDivisorCount n.val.toNat : ℤ) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), r.val = (oddDivisorCount n.val.toNat : ℤ)) := by
  sorry

/-- If bulb_switch(a) returns ra and bulb_switch(b) returns rb, then ra <= rb.
  Preconditions: 0 <= a <= b <= 1000000000. -/
theorem spec_9 (a b ra rb : Std.I64) (ha : 0 ≤ a.val) (hab : a.val ≤ b.val)
    (hb_ub : b.val ≤ 1000000000) (hra : bulb_switch a = ok ra) (hrb : bulb_switch b = ok rb) :
    ra.val ≤ rb.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (a b ra rb : Std.I64) (ha : 0 ≤ a.val) (hab : a.val ≤ b.val)
    (hb_ub : b.val ≤ 1000000000) (hra : bulb_switch a = ok ra) (hrb : bulb_switch b = ok rb), ra.val ≤ rb.val) := by
  sorry

/-- If bulb_switch(n) returns r and bulb_switch(n-1) returns rprev, then r = rprev + 1 when n is a perfect square (that is, when n = k*k for some integer k), and r = rprev otherwise.
  Preconditions: 1 <= n <= 1000000000. -/
theorem spec_10 (n m r rprev : Std.I64) (hn : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hm : m.val = n.val - 1) (hr : bulb_switch n = ok r) (hrprev : bulb_switch m = ok rprev) :
    (isSquare n.val → r.val = rprev.val + 1) ∧
      (¬ isSquare n.val → r.val = rprev.val) := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (n m r rprev : Std.I64) (hn : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hm : m.val = n.val - 1) (hr : bulb_switch n = ok r) (hrprev : bulb_switch m = ok rprev), (isSquare n.val → r.val = rprev.val + 1) ∧
      (¬ isSquare n.val → r.val = rprev.val)) := by
  sorry

end AegisSpec.BulbSwitch
