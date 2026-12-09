import Aegis.Flipgame.Code.Funs
import Aeneas

/-
Proof of `spec_6` (card-flipping-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.FlipgameSemantics

/-!
# Semantics of `Aegis.Flipgame.flipgame`

This module develops a clean Nat-level characterization of the flipgame search
and uses it to prove spec_6.
-/

set_option linter.deprecated false

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.Flipgame

namespace Aegis.FlipgameSemantics

/-- Binding `ok` with a function reduces to applying the function. -/
lemma result_bind_ok {γ : Type} (v : γ) (f : γ → Result γ) :
    (ok v : Result γ) >>= f = f v := by
  rw [show (ok v : Result γ) = pure _ from rfl, LawfulMonad.pure_bind]

/-- Value of `1#usize` as a Usize. -/
lemma one_usize_val : (1#usize : Aeneas.Std.Usize).val = 1 := rfl

/-- The Result-monad addition `i + 1#usize` evaluates, when there is no
overflow, to `ok` of the Usize with value `i.val + 1`. -/
lemma add_one_eq (i : Aeneas.Std.Usize)
    (h : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Aeneas.Std.Usize) =
      ok (Aeneas.Std.UScalar.ofNatCore (i.val + 1) h) := by
  show Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize (i.val + 1) = _
  unfold Aeneas.Std.UScalar.tryMk
  rw [Aeneas.Std.UScalar.tryMkOpt]
  simp only [Aeneas.Std.UScalar.check_bounds, decide_eq_true_eq, dif_pos h]
  rfl

/-- `index_usize` succeeds with the element when the index is in range. -/
lemma index_usize_eq {α} (v : Aeneas.Std.Slice α) (i : Aeneas.Std.Usize)
    (h : i.val < v.val.length) :
    Aeneas.Std.Slice.index_usize v i = ok (v.val[i]) := by
  have hval : v[i]? = some v.val[i] := by
    show v.val[i.val]? = some v.val[i]
    simp only [List.getElem?_eq_getElem, h]
    rfl
  show (match v[i]? with | none => fail _ | some x => ok x) = _
  rw [hval]

/-- Lower bound on the value of an `I64`. -/
lemma i64_lower (y : Aeneas.Std.I64) : -2 ^ 63 ≤ (y.val : ℤ) := by
  have h := BitVec.le_toInt (x := y.bv)
  simpa [Aeneas.Std.I64.numBits_eq] using h

/-- Upper bound on the value of an `I64`. -/
lemma i64_upper (y : Aeneas.Std.I64) : (y.val : ℤ) < 2 ^ 63 := by
  have h := BitVec.toInt_lt (x := y.bv)
  simpa [Aeneas.Std.I64.numBits_eq] using h

/-- The Result-monad addition `y + 1#i64` evaluates, when `0 ≤ y.val ≤ 2000`,
to `ok` of an `I64` with value `y.val + 1`. -/
lemma i64_add_one_eq (y : Aeneas.Std.I64) (hx0 : 0 ≤ y.val) (hy : y.val ≤ 2000) :
    ∃ w : Aeneas.Std.I64, (y + 1#i64 : Result Aeneas.Std.I64) = ok w ∧ w.val = y.val + 1 := by
  have hhi : (y.val : ℤ) + 1 < 2 ^ 63 := by nlinarith [i64_upper y]
  have hx0' : (0:ℤ) ≤ (y.val : ℤ) + 1 := by linarith
  set x : ℤ := y.val + 1 with hxdef
  have hpow63 : (2:ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
  have hbnd : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [show IScalarTy.I64.numBits = 64 from rfl, hpow63]
    refine ⟨by linarith, hhi⟩
  refine ⟨Aeneas.Std.IScalar.ofIntCore x hbnd, ?_, ?_⟩
  · have key : (y + 1#i64 : Result Aeneas.Std.I64) =
        Aeneas.Std.IScalar.tryMk IScalarTy.I64 (↑y + ↑(1#i64)) := rfl
    rw [key]
    unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    have hcb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (↑y + ↑(1#i64)) = true := by
      unfold Aeneas.Std.IScalar.check_bounds
      rw [show IScalarTy.I64.numBits = 64 from rfl]
      have h1 : (↑(1#i64) : ℤ) = 1 := rfl
      rw [h1, hpow63, decide_eq_true_eq]
      refine ⟨by linarith, hhi⟩
    simp only [dif_pos hcb]
    rfl
  · unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val BitVec.toInt
    simp only [show IScalarTy.I64.numBits = 64 from rfl]
    have hmod : (x % 2 ^ 64) = x := by
      have hdiv : x / 2 ^ 64 = 0 := by
        apply Int.ediv_eq_zero_of_lt <;> nlinarith [pow_pos (by norm_num : (0:ℤ) < 2) 64]
      rw [Int.emod_def, hdiv]; ring
    have htoNat : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0'
    have hlt : 2 * x.toNat < 2 ^ 64 := by nlinarith [htoNat, hhi]
    show (if 2 * ((x % 2 ^ 64).toNat) < 2 ^ 64 then ((x % 2 ^ 64).toNat : ℤ)
          else ((x % 2 ^ 64).toNat : ℤ) - (2^64 : ℕ)) = x
    rw [hmod, htoNat, if_pos hlt]

section Inner

variable (fronts backs : Aeneas.Std.Slice Aeneas.Std.I64) (n : Aeneas.Std.Usize)
    (hl : n.val = fronts.val.length) (hb : n.val = backs.val.length) (x : Aeneas.Std.I64)

/-- Appears predicate over indices in `[i, n)`. -/
def AppearRange (ap : Bool) (i : Aeneas.Std.Usize) : Prop :=
  ap ∨ ∃ j : ℕ, i.val ≤ j ∧ j < n.val ∧
    (fronts.val[j]? = some x ∨ backs.val[j]? = some x)

/-- Forbidden (locked) predicate over indices in `[i, n)`. -/
def ForbiddenRange (fb : Bool) (i : Aeneas.Std.Usize) : Prop :=
  fb ∨ ∃ j : ℕ, i.val ≤ j ∧ j < n.val ∧
    (fronts.val[j]? = some x ∧ backs.val[j]? = some x)

include hl hb in
/-- `AppearRange` at the next index (with the updated boolean) is equivalent to
`AppearRange` at the current index. -/
lemma appearRange_succ (ap : Bool) (i : Aeneas.Std.Usize)
    (iinc : Aeneas.Std.Usize) (hiinc : iinc.val = i.val + 1)
    (i1 i2 : Aeneas.Std.I64)
    (hfi : fronts.val[i.val]? = some i1) (hbi : backs.val[i.val]? = some i2) :
    AppearRange fronts backs n x (if i1 = x then true else (if i2 = x then true else ap)) iinc
      ↔ AppearRange fronts backs n x ap i := by
  unfold AppearRange
  rw [hiinc]
  -- derive in-bounds facts from the `some` observations
  have hi_lt : i.val < n.val := by
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hfi
    omega
  constructor
  · rintro (h1 | ⟨j, hj1, hj2, hjcard⟩)
    · -- ap₁ = true means card x at index i
      by_cases hc : i1 = x ∨ i2 = x
      · refine Or.inr ⟨i.val, le_refl _, hi_lt, ?_⟩
        rcases hc with hc | hc
        · left; rw [hfi, hc]
        · right; rw [hbi, hc]
      · -- otherwise ap must be true
        have hne1 : ¬ i1 = x := fun h => hc (Or.inl h)
        have hne2 : ¬ i2 = x := fun h => hc (Or.inr h)
        have hap : ap = true := by
          rw [if_neg hne1, if_neg hne2] at h1
          exact h1
        exact Or.inl hap
    · exact Or.inr ⟨j, by omega, hj2, hjcard⟩
  · rintro (h1 | ⟨j, hj1, hj2, hjcard⟩)
    · exact Or.inl (by simp [h1])
    · by_cases hji : j = i.val
      · -- witness is index i: card x at i means i1=x ∨ i2=x
        subst hji
        refine Or.inl ?_
        have hcard : i1 = x ∨ i2 = x := by
          rcases hjcard with hc | hc
          · left; exact Option.some_injective (α := Aeneas.Std.I64) (hfi.symm.trans hc)
          · right; exact Option.some_injective (α := Aeneas.Std.I64) (hbi.symm.trans hc)
        rcases hcard with hc | hc
        · simp [hc]
        · simp [hc]
      · -- witness j > i, so j ≥ i+1
        refine Or.inr ⟨j, by omega, hj2, hjcard⟩

include hl hb in
/-- `ForbiddenRange` at the next index (with the updated boolean) is equivalent to
`ForbiddenRange` at the current index. -/
lemma forbiddenRange_succ (fb : Bool) (i : Aeneas.Std.Usize)
    (iinc : Aeneas.Std.Usize) (hiinc : iinc.val = i.val + 1)
    (i1 i2 : Aeneas.Std.I64)
    (hfi : fronts.val[i.val]? = some i1) (hbi : backs.val[i.val]? = some i2) :
    ForbiddenRange fronts backs n x (if i1 = x then (if i2 = x then true else fb) else fb) iinc
      ↔ ForbiddenRange fronts backs n x fb i := by
  unfold ForbiddenRange
  rw [hiinc]
  have hi_lt : i.val < n.val := by
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hfi
    omega
  constructor
  · rintro (h1 | ⟨j, hj1, hj2, hjcard⟩)
    · by_cases hc : i1 = x ∧ i2 = x
      · refine Or.inr ⟨i.val, le_refl _, hi_lt, ?_⟩
        rcases hc with ⟨hc1, hc2⟩
        · refine ⟨?_, ?_⟩
          · rw [hfi, hc1]
          · rw [hbi, hc2]
      · have hfb : fb = true := by
          by_cases h1x : i1 = x
          · by_cases h2x : i2 = x
            · exact absurd ⟨h1x, h2x⟩ hc
            · rw [if_pos h1x, if_neg h2x] at h1; exact h1
          · rw [if_neg h1x] at h1; exact h1
        exact Or.inl hfb
    · exact Or.inr ⟨j, by omega, hj2, hjcard⟩
  · rintro (h1 | ⟨j, hj1, hj2, hjcard⟩)
    · exact Or.inl (by simp [h1])
    · by_cases hji : j = i.val
      · subst hji
        refine Or.inl ?_
        have hcard : i1 = x ∧ i2 = x := by
          constructor
          · exact Option.some_injective (α := Aeneas.Std.I64) (hfi.symm.trans hjcard.1)
          · exact Option.some_injective (α := Aeneas.Std.I64) (hbi.symm.trans hjcard.2)
        obtain ⟨hc1, hc2⟩ := hcard
        simp [hc1, hc2]
      · refine Or.inr ⟨j, by omega, hj2, hjcard⟩

/-- Reduction of the "appears" boolean computation in one loop iteration. -/
lemma appears_calc (i1 i2 x : Aeneas.Std.I64) (ap : Bool) :
    (if i1 = x then (ok true : Result Bool)
        else do let i2 ← ok i2; if i2 = x then ok true else ok ap)
      = ok (if i1 = x then true else if i2 = x then true else ap) := by
  by_cases h1 : i1 = x
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    have hred : (do let i2 ← ok i2; if i2 = x then (ok true : Result Bool) else ok ap)
        = (if i2 = x then (ok true : Result Bool) else ok ap) := by
      simp
    rw [hred]
    by_cases h2 : i2 = x
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]

/-- Reduction of the "forbidden" boolean computation in one loop iteration. -/
lemma forbidden_calc (i1 i2 x : Aeneas.Std.I64) (fb : Bool) :
    (if i1 = x then (do let i2 ← ok i2; if i2 = x then ok true else ok fb : Result Bool)
        else ok fb)
      = ok (if i1 = x then if i2 = x then true else fb else fb) := by
  by_cases h1 : i1 = x
  · rw [if_pos h1, if_pos h1]
    have hred : (do let i2 ← ok i2; if i2 = x then (ok true : Result Bool) else ok fb)
        = (if i2 = x then (ok true : Result Bool) else ok fb) := by
      simp
    rw [hred]
    by_cases h2 : i2 = x
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]
  · rw [if_neg h1, if_neg h1]

include hl hb in
/-- The inner loop computes the appears/forbidden booleans over indices `[i, n)`. -/
lemma inner_loop_eq (ap fb : Bool) (i : Aeneas.Std.Usize) :
    ∃ a f : Bool, flipgame_loop0_loop0 fronts backs n x ap fb i = ok (a, f) ∧
      (a = true ↔ AppearRange fronts backs n x ap i) ∧
      (f = true ↔ ForbiddenRange fronts backs n x fb i) := by
  -- strong induction on n.val - i.val
  induction hm : (n.val - i.val) using Nat.strong_induction_on generalizing i ap fb with
  | _ m IH =>
    subst hm
    by_cases hin : i < n
    · -- one iteration
      have hi1 : i.val < n.val := hin
      have hi1f : i.val < fronts.val.length := hl ▸ hi1
      have hi1b : i.val < backs.val.length := hb ▸ hi1
      have hnbits : n.val < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := Aeneas.Std.UScalar.hmax n
      have hobuf : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by omega
      -- the incremented index
      set iinc : Aeneas.Std.Usize :=
        (UScalar.ofNatCore (i.val + 1) hobuf) with hiincdef
      have hiinc_val : iinc.val = i.val + 1 := rfl
      have hinc_eq : (i + 1#usize : Result Aeneas.Std.Usize) = ok iinc :=
        add_one_eq i hobuf
      -- values computed at index i
      have hfi : fronts.val[i.val]? = some (fronts.val[i.val]'hi1f) :=
        List.getElem?_eq_getElem hi1f
      have hbi : backs.val[i.val]? = some (backs.val[i.val]'hi1b) :=
        List.getElem?_eq_getElem hi1b
      set i1 : Aeneas.Std.I64 := fronts.val[i.val]'hi1f with hi1def
      set i2 : Aeneas.Std.I64 := backs.val[i.val]'hi1b with hi2def
      set ap₁ : Bool := if i1 = x then true else (if i2 = x then true else ap) with hap1
      set fb₁ : Bool := if i1 = x then (if i2 = x then true else fb) else fb with hfb1
      -- the step equation
      have hstep : flipgame_loop0_loop0 fronts backs n x ap fb i
          = flipgame_loop0_loop0 fronts backs n x ap₁ fb₁ iinc := by
        rw [flipgame_loop0_loop0.eq_1, Aeneas.Std.loop.eq_def]
        simp only [flipgame_loop0_loop0.body, hin, if_true]
        rw [show (fronts.index_usize i : Result Aeneas.Std.I64) = ok i1 from
              index_usize_eq fronts i hi1f]
        rw [show (backs.index_usize i : Result Aeneas.Std.I64) = ok i2 from
              index_usize_eq backs i hi1b]
        rw [hinc_eq]
        -- reduce the nested binds coming from the body
        simp only [hap1, hfb1, appears_calc, forbidden_calc]
        simp
        rfl
      rw [hstep]
      -- apply IH at iinc
      have hlt : n.val - iinc.val < n.val - i.val := by
        rw [hiinc_val]; omega
      obtain ⟨a, f, heq, ha, hf⟩ := IH (n.val - iinc.val) hlt ap₁ fb₁ iinc rfl
      refine ⟨a, f, heq, ?_, ?_⟩
      · exact ha.trans
          (appearRange_succ fronts backs n hl hb x ap i iinc hiinc_val i1 i2 hfi hbi)
      · exact hf.trans
          (forbiddenRange_succ fronts backs n hl hb x fb i iinc hiinc_val i1 i2 hfi hbi)
    · -- terminated
      have hnin : ¬ i.val < n.val := fun h => hin (by exact h)
      have heq : flipgame_loop0_loop0 fronts backs n x ap fb i = ok (ap, fb) := by
        have hb : flipgame_loop0_loop0.body fronts backs n x ap fb i
            = ok (ControlFlow.done (ap, fb)) := by
          simp only [flipgame_loop0_loop0.body, hin, if_false]
        rw [flipgame_loop0_loop0.eq_1, Aeneas.Std.loop.eq_def]
        simp only [flipgame_loop0_loop0.body, hin, if_false]
        exact bind_tc_ok _ _
      refine ⟨ap, fb, heq, ?_, ?_⟩
      · constructor
        · intro h; exact Or.inl h
        · intro h
          rcases h with h | ⟨j, hj1, hj2, _⟩
          · exact h
          · omega
      · constructor
        · intro h; exact Or.inl h
        · intro h
          rcases h with h | ⟨j, hj1, hj2, _⟩
          · exact h
          · omega

end Inner

section Outer

variable (fronts backs : Aeneas.Std.Slice Aeneas.Std.I64) (n : Aeneas.Std.Usize)
    (hl : n.val = fronts.val.length) (hb : n.val = backs.val.length)

/-- One step of the outer loop body, when `x ≤ 2000`. -/
lemma outer_body_step (x : Aeneas.Std.I64) (hx : x ≤ 2000#i64) :
    flipgame_loop0.body fronts backs n x =
      (do let (appears, forbidden) ←
            flipgame_loop0_loop0 fronts backs n x false false 0#usize
          if appears then if forbidden
                           then let x1 ← x + 1#i64
                                ok (cont x1)
                           else ok (done x)
           else let x1 ← x + 1#i64
                ok (cont x1) :
            Result (ControlFlow Aeneas.Std.I64 Aeneas.Std.I64)) := by
  simp only [flipgame_loop0.body, if_pos hx]

include hl hb in
/-- Semantics of the outer loop.  If the loop starting at `y` terminates with
result `ok r`, then either `r = 0` (no good value found), or `r` is a value with
`y ≤ r ≤ 2000` that appears and is not locked (in the sense of
`AppearRange`/`ForbiddenRange` at index `0`). -/
lemma outer_loop_eq :
    ∀ k : ℕ, ∀ (y : Aeneas.Std.I64), (2001 - y.val).toNat = k → 0 ≤ y.val →
      ∀ (r : Aeneas.Std.I64),
        flipgame_loop0 fronts backs n y = ok r →
        r.val = 0 ∨
          (y.val ≤ r.val ∧ r.val ≤ 2000 ∧
            AppearRange fronts backs n r false 0#usize ∧
            ¬ ForbiddenRange fronts backs n r false 0#usize) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro y hk hy0 r h
    rw [flipgame_loop0.eq_1, Aeneas.Std.loop.eq_def] at h
    by_cases hy : y ≤ 2000#i64
    · -- `y ≤ 2000`: unfold the body one step
      rw [outer_body_step fronts backs n y hy] at h
      -- the inner loop computes the appears/forbidden booleans
      obtain ⟨a, f, hinner, ha, hf⟩ :=
        inner_loop_eq fronts backs n hl hb y false false 0#usize
      rw [hinner] at h
      -- now reduce the binds/match
      simp at h
      -- the next state value, from the monadic addition
      obtain ⟨w, hw_eq, hw_val⟩ := i64_add_one_eq y hy0 (by exact_mod_cast hy)
      have hy2000 : y.val ≤ 2000 := by exact_mod_cast hy
      have hlt : (2001 - w.val).toNat < k := by
        have hy1 : w.val = y.val + 1 := hw_val
        omega
      by_cases hac : a = true
      · by_cases hfc : f = true
        · -- appears but locked: continue to w (= y+1)
          rw [if_pos hac, if_pos hfc] at h
          have hrec : flipgame_loop0 fronts backs n w = ok r := by
            rw [hw_eq] at h
            simpa [flipgame_loop0] using h
          have hy0w : (0 : ℤ) ≤ w.val := by rw [hw_val]; omega
          rcases IH (2001 - w.val).toNat hlt w rfl hy0w r hrec with h0 | ⟨h1, h2, h3, h4⟩
          · exact Or.inl h0
          · refine Or.inr ⟨?_, h2, h3, h4⟩
            have hyw : y.val ≤ w.val := by rw [hw_val]; omega
            omega
        · -- appears and not locked: terminate with y
          rw [if_pos hac, if_neg hfc] at h
          have hr : r = y := by
            have hyr : (y : Aeneas.Std.I64) = r := by simpa using h
            exact hyr.symm
          subst hr
          refine Or.inr ⟨le_refl _, by exact_mod_cast hy, ?_, ?_⟩
          · exact ha.mp hac
          · intro hfr
            exact hfc (hf.mpr hfr)
      · -- does not appear: continue to w (= y+1)
        rw [if_neg hac] at h
        have hrec : flipgame_loop0 fronts backs n w = ok r := by
          rw [hw_eq] at h
          simpa [flipgame_loop0] using h
        have hy0w : (0 : ℤ) ≤ w.val := by rw [hw_val]; omega
        rcases IH (2001 - w.val).toNat hlt w rfl hy0w r hrec with h0 | ⟨h1, h2, h3, h4⟩
        · exact Or.inl h0
        · refine Or.inr ⟨?_, h2, h3, h4⟩
          have hyw : y.val ≤ w.val := by rw [hw_val]; omega
          omega
    · -- `y > 2000`: body terminates immediately with 0
      have hb0 : flipgame_loop0.body fronts backs n y = ok (ControlFlow.done (0#i64)) := by
        simp only [flipgame_loop0.body, if_neg hy]
      rw [hb0] at h
      simp at h
      have hr0 : r = 0#i64 := by simpa using h.symm
      exact Or.inl (by rw [hr0]; rfl)

end Outer

end Aegis.FlipgameSemantics

end -- Aegis.FlipgameSemantics

/-!
# Specifications of `Aegis.Flipgame.flipgame`

LeetCode problem `card-flipping-game`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.Flipgame

 /-- Two `Std.I64` integers with equal value are equal. -/
lemma i64_val_inj {a b : Std.I64} (h : a.val = b.val) : a = b :=
  Aeneas.Std.IScalar.val_eq_imp a b h

  def vals (s : Slice Std.I64) : List Int := s.val.map fun v => v.val

  def Appears (fronts backs : Slice Std.I64) (x : Int) : Prop :=
    ∃ i : Nat, (vals fronts)[i]? = some x ∨ (vals backs)[i]? = some x

  def Locked (fronts backs : Slice Std.I64) (x : Int) : Prop :=
    ∃ i : Nat, (vals fronts)[i]? = some x ∧ (vals backs)[i]? = some x

  def candidates (fronts backs : Slice Std.I64) : Set Int :=
    {x | Appears fronts backs x ∧ ¬ Locked fronts backs x}

  def IsIndexSet (n : Nat) (S : Finset Nat) : Prop := S ⊆ Finset.range n

  def upVal (fronts backs : Slice Std.I64) (S : Finset Nat) (i : Nat) : Option Int :=
    match (vals fronts)[i]?, (vals backs)[i]? with
    | some f, some b => some (if i ∈ S then b else f)
    | _, _ => none

  def downVal (fronts backs : Slice Std.I64) (S : Finset Nat) (i : Nat) : Option Int :=
    match (vals fronts)[i]?, (vals backs)[i]? with
    | some f, some b => some (if i ∈ S then f else b)
    | _, _ => none

  def Good (fronts backs : Slice Std.I64) (S : Finset Nat) (x : Int) : Prop :=
    (∃ i : Nat, downVal fronts backs S i = some x) ∧
      ∀ i : Nat, upVal fronts backs S i ≠ some x

  def swapCard (fronts backs : List Std.I64) (i : Nat) : List Std.I64 × List Std.I64 :=
    match fronts[i]?, backs[i]? with
    | some f, some b => (fronts.set i b, backs.set i f)
    | _, _ => (fronts, backs)

  def reindex (l : List Std.I64) (p : Nat → Nat) : List Std.I64 :=
    (List.range l.length).filterMap fun i => l[p i]?

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r, the following holds. Define a value x to appear if there is some i with 0 <= i < n and (fronts[i] = x or backs[i] = x), and define x to be locked if there is some i with 0 <= i < n and fronts[i] = x and backs[i] = x. Let A be the set of all integers x that appear and are not locked. If A is nonempty, then r is the least integer in A: r is in A and r <= x for every x in A. If A is empty, then r = 0.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_1 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
        (((candidates fronts backs).Nonempty →
            r.val ∈ candidates fronts backs ∧
              ∀ x ∈ candidates fronts backs, r.val ≤ x) ∧
          (candidates fronts backs = ∅ → r.val = 0)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
          (((candidates fronts backs).Nonempty →
              r.val ∈ candidates fronts backs ∧
                ∀ x ∈ candidates fronts backs, r.val ≤ x) ∧
            (candidates fronts backs = ∅ → r.val = 0))) := by
    sorry

  /-- For every input satisfying the preconditions, flipgame(fronts, backs) returns a result r (it does not fail).
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_2 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∃ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∃ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r) := by
    sorry

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r, we have 0 <= r <= 2000.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_3 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
        0 ≤ r.val ∧ r.val ≤ 2000 := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
          0 ≤ r.val ∧ r.val ≤ 2000) := by
    sorry

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r with r != 0, there exists an index i with 0 <= i < n such that fronts[i] = r or backs[i] = r.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_4 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
        Appears fronts backs r.val := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
          Appears fronts backs r.val) := by
    sorry

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r with r != 0, for every i with 0 <= i < n, it is not the case that both fronts[i] = r and backs[i] = r.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_5 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
        ∀ (i : Nat) (hi : i < fronts.val.length) (hi' : i < backs.val.length),
          ¬ ((fronts.val[i]'hi).val = r.val ∧ (backs.val[i]'hi').val = r.val) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
          ∀ (i : Nat) (hi : i < fronts.val.length) (hi' : i < backs.val.length),
            ¬ ((fronts.val[i]'hi).val = r.val ∧ (backs.val[i]'hi').val = r.val)) := by
    sorry

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r with r != 0, there exists a set S of indices with S subset of {0,...,n-1} such that: (i) for some i in {0,...,n-1}, the down-facing value of card i under S is r, meaning fronts[i] = r if i is in S and backs[i] = r if i is not in S; and (ii) for every j in {0,...,n-1}, the up-facing value of card j under S is not r, meaning backs[j] != r if j is in S and fronts[j] != r if j is not in S.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_6 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
        ∃ S : Finset Nat, IsIndexSet fronts.val.length S ∧ Good fronts backs S r.val := by
    intro r hflip hr0
    -- flipgame unfolds to the outer loop starting at `1#i64`
    have hloop : Aegis.Flipgame.flipgame_loop0 fronts backs (Slice.len fronts) 1#i64 = ok r :=
      hflip
    -- apply the semantic characterization
    have key := Aegis.FlipgameSemantics.outer_loop_eq fronts backs (Slice.len fronts)
      rfl hl 2000 (1#i64) (by decide) (by decide) r hloop
    rcases key with h0 | ⟨hy1, hy2, hap, hlock⟩
    · exact absurd h0 hr0
    -- build the index set of indices whose front side shows `r`
    set n := fronts.val.length with hndef
    classical
    refine ⟨(Finset.range n).filter (fun i => fronts.val[i]? = some r), ?_, ?_⟩
    · -- IsIndexSet
      intro i hi
      simp only [Finset.mem_filter] at hi
      exact hi.1
    · -- Good
      -- bridge: `(vals fronts)[i]? = some r.val ↔ fronts.val[i]? = some r`
      have bridgeF : ∀ i : Nat,
          (vals fronts)[i]? = some r.val ↔ fronts.val[i]? = some r := by
        intro i
        show (fronts.val.map fun v => v.val)[i]? = some r.val ↔ _
        rw [List.getElem?_map]
        constructor
        · intro h
          rcases hfr : fronts.val[i]? with _ | a
          · rw [hfr] at h; simp at h
          · rw [hfr] at h
            have hav : a.val = r.val := by simpa using h
            have har : a = r := i64_val_inj hav
            exact congrArg some har
        · intro h; rw [h]; rfl
      have bridgeB : ∀ i : Nat,
          (vals backs)[i]? = some r.val ↔ backs.val[i]? = some r := by
        intro i
        show (backs.val.map fun v => v.val)[i]? = some r.val ↔ _
        rw [List.getElem?_map]
        constructor
        · intro h
          rcases hfr : backs.val[i]? with _ | a
          · rw [hfr] at h; simp at h
          · rw [hfr] at h
            have hav : a.val = r.val := by simpa using h
            have har : a = r := i64_val_inj hav
            exact congrArg some har
        · intro h; rw [h]; rfl
      -- from `hlock`, no index in range has both fronts = r and backs = r
      have hlock' : ∀ j : Nat, j < n →
          ¬ (fronts.val[j]? = some r ∧ backs.val[j]? = some r) := by
        intro j hjn hboth
        apply hlock
        exact Or.inr ⟨j, Nat.zero_le _, hjn, hboth⟩
      constructor
      · -- some card has `r` facing down
        rcases hap with hap0 | ⟨j, hj0, hjn, hjcard⟩
        · exact absurd hap0 (by decide)
        · have hjn' : j < n := hjn
          have hjb : j < backs.val.length := hl ▸ hjn'
          rcases hjcard with hfr | hba
          · -- front side at j is r: j ∈ S, downVal = fronts[j] = r
            refine ⟨j, ?_⟩
            have hjS : j ∈ (Finset.range n).filter (fun i => fronts.val[i]? = some r) := by
              simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨hjn', hfr⟩
            have hvf : (vals fronts)[j]? = some r.val := (bridgeF j).mpr hfr
            have hvb : (vals backs)[j]? = some (backs.val[j]'hjb).val := by
              show (backs.val.map fun v => v.val)[j]? = _
              rw [List.getElem?_map, List.getElem?_eq_getElem hjb]; rfl
            have hfrval : fronts.val[j]'hjn' = r := by
              have h1 : fronts.val[j]? = some (fronts.val[j]'hjn') :=
                List.getElem?_eq_getElem hjn'
              have : (fronts.val[j]'hjn') = r := by
                have := Option.some_injective (α := Std.I64) (h1.symm.trans hfr)
                exact this
              exact this
            show downVal fronts backs
                ((Finset.range n).filter (fun i => fronts.val[i]? = some r)) j = some r.val
            rw [downVal, hvf, hvb]
            simp only [if_pos hjS, hfrval]
          · -- back side at j is r; fronts[j] ≠ r so j ∉ S, downVal = backs[j] = r
            refine ⟨j, ?_⟩
            have hjnotS : j ∉ (Finset.range n).filter (fun i => fronts.val[i]? = some r) := by
              intro hmem
              simp only [Finset.mem_filter, Finset.mem_range] at hmem
              -- if fronts[j]? = some r and backs[j]? = some r then locked
              exact hlock' j hjn' ⟨hmem.2, hba⟩
            have hvf : (vals fronts)[j]? = some (fronts.val[j]'hjn').val := by
              show (fronts.val.map fun v => v.val)[j]? = _
              rw [List.getElem?_map, List.getElem?_eq_getElem hjn']; rfl
            have hvb : (vals backs)[j]? = some r.val := (bridgeB j).mpr hba
            have hbval : backs.val[j]'hjb = r := by
              have h1 : backs.val[j]? = some (backs.val[j]'hjb) :=
                List.getElem?_eq_getElem hjb
              have := Option.some_injective (α := Std.I64) (h1.symm.trans hba)
              exact this
            show downVal fronts backs
                ((Finset.range n).filter (fun i => fronts.val[i]? = some r)) j = some r.val
            rw [downVal, hvf, hvb]
            simp only [if_neg hjnotS, hbval]
      · -- no card has `r` facing up
        intro i hup
        -- analyze upVal at i
        rcases hfi : (vals fronts)[i]? with _ | f
        · -- fronts[i] none ⇒ upVal none, contradiction
          rw [upVal, hfi] at hup; exact absurd hup (by simp)
        · rcases hbi : (vals backs)[i]? with _ | b
          · rw [upVal, hfi, hbi] at hup; exact absurd hup (by simp)
          · -- upVal = some (if i∈S then b else f) = some r
            rw [upVal, hfi, hbi] at hup
            simp only at hup
            have hup' : (if i ∈ (Finset.range n).filter
                (fun i => fronts.val[i]? = some r) then b else f) = r.val :=
              Option.some_injective (α := Int) hup
            -- raw value of fronts.val[i]
            have hfrONT : ∃ c : Std.I64, fronts.val[i]? = some c ∧ c.val = f := by
              rcases hff : fronts.val[i]? with _ | c
              · exfalso
                have hmap : (vals fronts)[i]? = none := by
                  show (fronts.val.map fun v => v.val)[i]? = none
                  rw [List.getElem?_map, hff]; rfl
                rw [hmap] at hfi; exact absurd hfi (by simp)
              · refine ⟨c, rfl, ?_⟩
                have hmap : (vals fronts)[i]? = some c.val := by
                  show (fronts.val.map fun v => v.val)[i]? = _
                  rw [List.getElem?_map, hff]; rfl
                rw [hmap] at hfi
                exact Option.some_injective (α := Int) hfi
            -- raw value of backs.val[i]
            have hBACK : ∃ c : Std.I64, backs.val[i]? = some c ∧ c.val = b := by
              rcases hbf : backs.val[i]? with _ | c
              · exfalso
                have hmap : (vals backs)[i]? = none := by
                  show (backs.val.map fun v => v.val)[i]? = none
                  rw [List.getElem?_map, hbf]; rfl
                rw [hmap] at hbi; exact absurd hbi (by simp)
              · refine ⟨c, rfl, ?_⟩
                have hmap : (vals backs)[i]? = some c.val := by
                  show (backs.val.map fun v => v.val)[i]? = _
                  rw [List.getElem?_map, hbf]; rfl
                rw [hmap] at hbi
                exact Option.some_injective (α := Int) hbi
            by_cases hiS : i ∈ (Finset.range n).filter (fun i => fronts.val[i]? = some r)
            · -- i ∈ S ⇒ value is b = backs[i] = r; fronts[i]=r too (i∈S) ⇒ locked
              rw [if_pos hiS] at hup'
              obtain ⟨cf, hcf_eq, hcf_val⟩ := hfrONT
              obtain ⟨cb, hcb_eq, hcb_val⟩ := hBACK
              have hfr : fronts.val[i]? = some r := by
                simp only [Finset.mem_filter, Finset.mem_range] at hiS
                exact hiS.2
              -- cb.val = b = r.val ⇒ cb = r ⇒ backs[i] = some r
              have hback : backs.val[i]? = some r := by
                have : cb = r := i64_val_inj (by rw [hcb_val, hup'])
                rw [hcb_eq, this]
              exact hlock' i (by
                simp only [Finset.mem_filter, Finset.mem_range] at hiS; exact hiS.1)
                ⟨hfr, hback⟩
            · -- i ∉ S ⇒ value is f = fronts[i] = r, but i∉S means fronts[i] ≠ r
              rw [if_neg hiS] at hup'
              obtain ⟨cf, hcf_eq, hcf_val⟩ := hfrONT
              have hfval : fronts.val[i]? = some r := by
                have : cf = r := i64_val_inj (by rw [hcf_val, hup'])
                rw [hcf_eq, this]
              apply hiS
              simp only [Finset.mem_filter, Finset.mem_range]
              -- need i < n
              have hlt : i < fronts.val.length := by
                obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hcf_eq
                exact hlt
              exact ⟨hlt, hfval⟩

  theorem spec_6_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
          ∃ S : Finset Nat, IsIndexSet fronts.val.length S ∧ Good fronts backs S r.val) := by
    sorry

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r with r != 0, for every integer x with 1 <= x < r and every set S of indices with S subset of {0,...,n-1}, x is not good under S. That is, it is not the case that both (a) some card has x facing down under S and (b) no card has x facing up under S, where under S the up value of card i is backs[i] if i is in S and fronts[i] otherwise, and the down value is the other side.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_7 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
        ∀ x : Int, 1 ≤ x → x < r.val → ∀ S : Finset Nat, IsIndexSet fronts.val.length S →
          ¬ Good fronts backs S x := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
          ∀ x : Int, 1 ≤ x → x < r.val → ∀ S : Finset Nat, IsIndexSet fronts.val.length S →
            ¬ Good fronts backs S x) := by
    sorry

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r, r = 0 if and only if there is no integer x and no set S of indices with S subset of {0,...,n-1} such that x is good under S, where under S the up value of card i is backs[i] if i is in S and fronts[i] otherwise, and x is good under S if x is the down value of some card and is not the up value of any card.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_8 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
        (r.val = 0 ↔ ¬ ∃ x : Int, ∃ S : Finset Nat,
          IsIndexSet fronts.val.length S ∧ Good fronts backs S x) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
          (r.val = 0 ↔ ¬ ∃ x : Int, ∃ S : Finset Nat,
            IsIndexSet fronts.val.length S ∧ Good fronts backs S x)) := by
    sorry

  /-- For every input satisfying the preconditions and every index i with 0 <= i < n, let fronts' and backs' be the arrays obtained from fronts and backs by swapping the two entries of card i: fronts'[i] = backs[i], backs'[i] = fronts[i], and for every j with 0 <= j < n and j != i, fronts'[j] = fronts[j] and backs'[j] = backs[j]. Whenever flipgame(fronts, backs) returns a result r and flipgame(fronts', backs') returns a result r', we have r = r'.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_9 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ (i : Nat) (_hi : i < fronts.val.length) (fronts' backs' : Slice Std.I64),
        fronts'.val = (swapCard fronts.val backs.val i).1 →
        backs'.val = (swapCard fronts.val backs.val i).2 →
        ∀ r r' : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
          Aegis.Flipgame.flipgame fronts' backs' = ok r' → r.val = r'.val := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ (i : Nat) (_hi : i < fronts.val.length) (fronts' backs' : Slice Std.I64),
          fronts'.val = (swapCard fronts.val backs.val i).1 →
          backs'.val = (swapCard fronts.val backs.val i).2 →
          ∀ r r' : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
            Aegis.Flipgame.flipgame fronts' backs' = ok r' → r.val = r'.val) := by
    sorry

  /-- For every input satisfying the preconditions and every permutation p of the index set {0,...,n-1}, define fronts' and backs' by fronts'[i] = fronts[p(i)] and backs'[i] = backs[p(i)] for every i with 0 <= i < n. Whenever flipgame(fronts, backs) returns a result r and flipgame(fronts', backs') returns a result r', we have r = r'.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_10 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ (p : Nat → Nat),
        (∀ i, i < fronts.val.length → p i < fronts.val.length) →
        (∀ j, j < fronts.val.length → ∃ i, i < fronts.val.length ∧ p i = j) →
        ∀ (fronts' backs' : Slice Std.I64),
          fronts'.val = reindex fronts.val p →
          backs'.val = reindex backs.val p →
          ∀ r r' : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
            Aegis.Flipgame.flipgame fronts' backs' = ok r' → r.val = r'.val := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ (p : Nat → Nat),
          (∀ i, i < fronts.val.length → p i < fronts.val.length) →
          (∀ j, j < fronts.val.length → ∃ i, i < fronts.val.length ∧ p i = j) →
          ∀ (fronts' backs' : Slice Std.I64),
            fronts'.val = reindex fronts.val p →
            backs'.val = reindex backs.val p →
            ∀ r r' : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
              Aegis.Flipgame.flipgame fronts' backs' = ok r' → r.val = r'.val) := by
    sorry

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r, for every integer x with 1 <= x <= 2000, if x appears in fronts or backs and is not locked, then r != 0 and r <= x. Here x appears if there is i with 0 <= i < n and (fronts[i] = x or backs[i] = x), and x is locked if there is i with 0 <= i < n and fronts[i] = x and backs[i] = x.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_11 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
        ∀ x : Int, 1 ≤ x → x ≤ 2000 → Appears fronts backs x →
          ¬ Locked fronts backs x → r.val ≠ 0 ∧ r.val ≤ x := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
          ∀ x : Int, 1 ≤ x → x ≤ 2000 → Appears fronts backs x →
            ¬ Locked fronts backs x → r.val ≠ 0 ∧ r.val ≤ x) := by
    sorry

  end AegisSpec.Flipgame
