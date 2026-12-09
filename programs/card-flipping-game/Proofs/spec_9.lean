import Aegis.Flipgame.Code.Funs

/-
Proof of `spec_9` (card-flipping-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.Flipgame.Dev.Flipgame

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.Flipgame

theorem usize_max_val (i : Std.Usize) : i.val < 2 ^ UScalarTy.numBits UScalarTy.Usize :=
  UScalar.hmax i

theorem usize_add_one_val (i : Std.Usize)
    (h : i.val + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize) :
    (i + 1#usize) = ok (⟨i.val + 1, h⟩ : Std.Usize) := by
  show UScalar.add i (1#usize) = ok _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  rw [dif_pos (show decide (i.val + ↑(1#usize) < 2 ^ UScalarTy.Usize.numBits) = true by
    simp only [decide_eq_true_eq]; exact h)]
  rfl

theorem loop_one_step (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x =
      (do
        let r ← body x
        match r with
          | cont x => loop body x
          | done x => ok x) := by
  conv_lhs => unfold loop
  rfl

def vals (s : Slice Std.I64) : List Int := s.val.map fun v => v.val

/-- appears in range `[start, n)` -/
def appR (fronts backs : Slice Std.I64) (x : Std.I64) (start n : Nat) : Prop :=
  ∃ j, start ≤ j ∧ j < n ∧
    ((vals fronts)[j]? = some x.val ∨ (vals backs)[j]? = some x.val)

def forbR (fronts backs : Slice Std.I64) (x : Std.I64) (start n : Nat) : Prop :=
  ∃ j, start ≤ j ∧ j < n ∧
    ((vals fronts)[j]? = some x.val) ∧ ((vals backs)[j]? = some x.val)

theorem vals_getElem (s : Slice Std.I64) (j : Nat) (y : Std.I64) :
    (vals s)[j]? = some y.val ↔ s.val[j]? = some y := by
  unfold vals
  rw [List.getElem?_map]
  generalize s.val[j]? = o
  cases o with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.some.injEq]
    exact Iff.symm IScalar.val_eq_imp_iff

theorem index_usize_inBounds (s : Slice Std.I64) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s[i] := by
  unfold Slice.index_usize
  have h1 : s[i]? = some s[i] := by
    show s.val[i.val]? = some (s.val[i.val]'h)
    rw [List.getElem?_eq_getElem h]
  rw [h1]

-- body equation
theorem body_eq (fronts backs : Slice Std.I64) (n : Std.Usize)
    (x : Std.I64) (appears forbidden : Bool) (i : Std.Usize) :
    flipgame_loop0_loop0.body fronts backs n x appears forbidden i =
      (if i < n then
        do
          let i1 ← Slice.index_usize fronts i
          let appears1 ← if i1 = x then ok true else
            (do let i2 ← Slice.index_usize backs i
                if i2 = x then ok true else ok appears)
          let forbidden1 ← if i1 = x then
            (do let i2 ← Slice.index_usize backs i
                if i2 = x then ok true else ok forbidden) else ok forbidden
          let i2 ← i + 1#usize
          ok (cont (appears1, forbidden1, i2))
        else ok (done (appears, forbidden))) := by
  rfl

theorem body_inBounds (fronts backs : Slice Std.I64) (n : Std.Usize)
    (x : Std.I64) (appears forbidden : Bool) (i : Std.Usize) (h : i < n)
    (hf : i.val < fronts.val.length) (hb : i.val < backs.val.length) :
    flipgame_loop0_loop0.body fronts backs n x appears forbidden i =
      (if i < n then
        do
          let i1 ← Slice.index_usize fronts i
          let appears1 ← if i1 = x then ok true else
            (do let i2 ← Slice.index_usize backs i
                if i2 = x then ok true else ok appears)
          let forbidden1 ← if i1 = x then
            (do let i2 ← Slice.index_usize backs i
                if i2 = x then ok true else ok forbidden) else ok forbidden
          let i2 ← i + 1#usize
          ok (cont (appears1, forbidden1, i2))
        else ok (done (appears, forbidden))) := by
  rw [body_eq, if_pos h]

theorem appR_split (fronts backs : Slice Std.I64) (x : Std.I64) (s n : Nat) :
    (s < n → (appR fronts backs x s n ↔
      ((vals fronts)[s]? = some x.val ∨ (vals backs)[s]? = some x.val) ∨
        appR fronts backs x (s+1) n)) := by
  intro hs
  unfold appR
  constructor
  · rintro ⟨j, hj1, hj2, hj3⟩
    rcases Nat.lt_or_ge s j with h | h
    · right
      exact ⟨j, by omega, hj2, hj3⟩
    · left
      have : j = s := by omega
      subst this
      exact hj3
  · rintro (h | h)
    · exact ⟨s, le_refl s, hs, h⟩
    · obtain ⟨j, hj1, hj2, hj3⟩ := h
      exact ⟨j, by omega, hj2, hj3⟩

theorem forbR_split (fronts backs : Slice Std.I64) (x : Std.I64) (s n : Nat) :
    (s < n → (forbR fronts backs x s n ↔
      ((vals fronts)[s]? = some x.val) ∧ ((vals backs)[s]? = some x.val) ∨
        forbR fronts backs x (s+1) n)) := by
  intro hs
  unfold forbR
  constructor
  · rintro ⟨j, hj1, hj2, hj3, hj4⟩
    rcases Nat.lt_or_ge s j with h | h
    · right
      exact ⟨j, by omega, hj2, hj3, hj4⟩
    · left
      have : j = s := by omega
      subst this
      exact ⟨hj3, hj4⟩
  · rintro (h | h)
    · exact ⟨s, le_refl s, hs, h.1, h.2⟩
    · obtain ⟨j, hj1, hj2, hj3, hj4⟩ := h
      exact ⟨j, by omega, hj2, hj3, hj4⟩

/-- One in-bounds step of the inner loop. -/
theorem step_eq (fronts backs : Slice Std.I64) (n : Std.Usize) (x : Std.I64)
    (ap fo : Bool) (i : Std.Usize) (hlt : i < n)
    (hbf : i.val < fronts.val.length) (hbb : i.val < backs.val.length) :
    flipgame_loop0_loop0 fronts backs n x ap fo i =
      flipgame_loop0_loop0 fronts backs n x
        (if fronts[i] = x then true else if backs[i] = x then true else ap)
        (if fronts[i] = x then if backs[i] = x then true else fo else fo)
        ⟨i.val + 1, by
          have hub := usize_max_val n
          have hib : i.val < n.val := by rw [← UScalar.lt_equiv]; exact hlt
          omega⟩ := by
  have hbody := body_inBounds fronts backs n x ap fo i hlt hbf hbb
  have hiN : (i + 1#usize) = ok (⟨i.val + 1, by
      have hub := usize_max_val n
      have hib : i.val < n.val := by rw [← UScalar.lt_equiv]; exact hlt
      omega⟩ : Std.Usize) := usize_add_one_val i (by
      have hub := usize_max_val n
      have hib : i.val < n.val := by rw [← UScalar.lt_equiv]; exact hlt
      omega)
  show loop (fun (appears1, forbidden1, i1) =>
      flipgame_loop0_loop0.body fronts backs n x appears1 forbidden1 i1) (ap, fo, i) = _
  rw [loop_one_step]
  dsimp only
  rw [hbody, if_pos hlt, hiN, index_usize_inBounds fronts i hbf,
    index_usize_inBounds backs i hbb]
  by_cases h1 : fronts[i] = x <;> by_cases h2 : backs[i] = x <;>
    simp only [h1, h2, if_pos, reduceIte, bind_ok] <;> rfl

-- inner loop characterization
theorem inner_loop_eq (fronts backs : Slice Std.I64) (n : Std.Usize)
    (hn : n.val = fronts.val.length) (hl : fronts.val.length = backs.val.length)
    (hn2 : n.val ≤ 1000) (x : Std.I64) :
    ∀ (ap : Bool) (fo : Bool) (i : Std.Usize),
      ∃ bA bF : Bool,
        flipgame_loop0_loop0 fronts backs n x ap fo i = ok (bA, bF) ∧
          (bA = true ↔ (ap = true ∨ appR fronts backs x i.val n.val)) ∧
          (bF = true ↔ (fo = true ∨ forbR fronts backs x i.val n.val)) := by
  intro ap fo i
  -- strong induction on n.val - i.val
  induction k : (n.val - i.val) using Nat.strong_induction_on generalizing ap fo i with
  | _ k ih =>
    by_cases hb : i.val < n.val
    · -- in bounds: i.val < n.val = fronts.val.length
      have hbf : i.val < fronts.val.length := by rw [← hn]; exact hb
      have hbb : i.val < backs.val.length := by rw [← hl]; exact hbf
      have hlt : i < n := by rw [UScalar.lt_equiv]; exact hb
      have hnbits : i.val + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
        have hub := usize_max_val n
        have hib : i.val < n.val := hb
        omega
      -- successor index value
      let iNext : Std.Usize := ⟨i.val + 1, hnbits⟩
      have hiN : (i + 1#usize) = ok iNext := usize_add_one_val i hnbits
      -- the body value
      have hbody := body_inBounds fronts backs n x ap fo i hlt hbf hbb
      -- recursive result for the next state
      have hiNext : iNext.val = i.val + 1 := rfl
      have hrec := ih (n.val - iNext.val) (by
            rw [hiNext]
            omega)
        (if fronts[i] = x then true
          else if backs[i] = x then true else ap)
        (if fronts[i] = x then
            (if backs[i] = x then true else fo) else fo)
        iNext rfl
      obtain ⟨bA, bF, hres, hiffA, hiffF⟩ := hrec
      refine ⟨bA, bF, ?_, ?_, ?_⟩
      · -- result equality
        rw [step_eq fronts backs n x ap fo i hlt hbf hbb]
        exact hres
      · -- appears iff
        have hsplit := appR_split fronts backs x i.val n.val hlt
        -- relate fronts[i]=x to getElem?
        have hfront : (fronts[i] = x) ↔ ((vals fronts)[i.val]? = some x.val) := by
          rw [vals_getElem, ← List.getElem_eq_iff hbf]
          rfl
        have hback : (backs[i] = x) ↔ ((vals backs)[i.val]? = some x.val) := by
          rw [vals_getElem, ← List.getElem_eq_iff hbb]
          rfl
        -- value of appears1
        have ha1 : (if fronts[i] = x then true
            else if backs[i] = x then true else ap) = true ↔
            ((vals fronts)[i.val]? = some x.val ∨ (vals backs)[i.val]? = some x.val) ∨ ap = true := by
          rw [← hfront, ← hback]
          by_cases h1 : fronts[i] = x
          · rw [if_pos h1]; exact iff_of_true rfl (Or.inl (Or.inl h1))
          · rw [if_neg h1]
            by_cases h2 : backs[i] = x
            · rw [if_pos h2]; exact iff_of_true rfl (Or.inl (Or.inr h2))
            · rw [if_neg h2, show (fronts[i] = x) = False from eq_false h1,
                  show (backs[i] = x) = False from eq_false h2]
              cases ap <;> simp
        -- combine with ih iff and appR_split
        have hiffA' : (bA = true ↔
            ((if fronts[i] = x then true
                else if backs[i] = x then true else ap) = true) ∨
              appR fronts backs x iNext.val n.val) := hiffA
        rw [show iNext.val = i.val + 1 from rfl] at hiffA'
        constructor
        · intro h
          rcases hiffA'.mp h with h' | h'
          · rcases ha1.mp h' with hP | hA
            · exact Or.inr (hsplit.mpr (Or.inl hP))
            · exact Or.inl hA
          · exact Or.inr (hsplit.mpr (Or.inr h'))
        · intro h
          apply hiffA'.mpr
          rcases h with hA | hR
          · exact Or.inl (ha1.mpr (Or.inr hA))
          · rcases hsplit.mp hR with hP | hQ
            · exact Or.inl (ha1.mpr (Or.inl hP))
            · exact Or.inr hQ
      · -- forbidden iff
        have hsplit := forbR_split fronts backs x i.val n.val hlt
        have hfront : (fronts[i] = x) ↔ ((vals fronts)[i.val]? = some x.val) := by
          rw [vals_getElem, ← List.getElem_eq_iff hbf]
          rfl
        have hback : (backs[i] = x) ↔ ((vals backs)[i.val]? = some x.val) := by
          rw [vals_getElem, ← List.getElem_eq_iff hbb]
          rfl
        have hf1 : (if fronts[i] = x then
              (if backs[i] = x then true else fo) else fo) = true ↔
              (((vals fronts)[i.val]? = some x.val) ∧ ((vals backs)[i.val]? = some x.val)) ∨
                fo = true := by
          rw [← hfront, ← hback]
          by_cases h1 : fronts[i] = x
          · rw [if_pos h1]
            by_cases h2 : backs[i] = x
            · rw [if_pos h2]; exact iff_of_true rfl (Or.inl ⟨h1, h2⟩)
            · rw [if_neg h2, show (backs[i] = x) = False from eq_false h2]
              cases fo <;> simp
          · rw [if_neg h1, show (fronts[i] = x) = False from eq_false h1]
            simp
        have hiffF' : (bF = true ↔
            ((if fronts[i] = x then
                (if backs[i] = x then true else fo) else fo) = true) ∨
              forbR fronts backs x iNext.val n.val) := hiffF
        rw [show iNext.val = i.val + 1 from rfl] at hiffF'
        constructor
        · intro h
          rcases hiffF'.mp h with h' | h'
          · rcases hf1.mp h' with hQ | hFo
            · exact Or.inr (hsplit.mpr (Or.inl hQ))
            · exact Or.inl hFo
          · exact Or.inr (hsplit.mpr (Or.inr h'))
        · intro h
          apply hiffF'.mpr
          rcases h with hFo | hR
          · exact Or.inl (hf1.mpr (Or.inr hFo))
          · rcases hsplit.mp hR with hQ | hQ
            · exact Or.inl (hf1.mpr (Or.inl hQ))
            · exact Or.inr hQ
    · -- out of bounds
      refine ⟨ap, fo, ?_, ?_, ?_⟩
      · unfold flipgame_loop0_loop0
        rw [loop_one_step]
        simp only []
        rw [body_eq]
        have hnot : ¬ (i < n) := by
          rw [UScalar.lt_equiv]; exact hb
        rw [ite_eq_right hnot]
        simp
      · have hfalse : ¬ appR fronts backs x i.val n.val := by
          rintro ⟨j, hj1, hj2, _⟩
          omega
        constructor
        · exact fun h => Or.inl h
        · rintro (h | h)
          · exact h
          · exact absurd h hfalse
      · have hfalse : ¬ forbR fronts backs x i.val n.val := by
          rintro ⟨j, hj1, hj2, _⟩
          omega
        constructor
        · exact fun h => Or.inl h
        · rintro (h | h)
          · exact h
          · exact absurd h hfalse

/-- If two configurations have the same `appR`/`forbR` predicates, their inner
loops agree. -/
theorem inner_congr (fronts backs fronts' backs' : Slice Std.I64) (n : Std.Usize)
    (hn : n.val = fronts.val.length) (hn' : n.val = fronts'.val.length)
    (hl : fronts.val.length = backs.val.length) (hl' : fronts'.val.length = backs'.val.length)
    (hn2 : n.val ≤ 1000)
    (x : Std.I64) (ap fo : Bool) (i : Std.Usize)
    (hA : ∀ s nn', appR fronts backs x s nn' ↔ appR fronts' backs' x s nn')
    (hF : ∀ s nn', forbR fronts backs x s nn' ↔ forbR fronts' backs' x s nn') :
    flipgame_loop0_loop0 fronts backs n x ap fo i =
      flipgame_loop0_loop0 fronts' backs' n x ap fo i := by
  obtain ⟨bA, bF, hres, hiffA, hiffF⟩ :=
    inner_loop_eq fronts backs n hn hl hn2 x ap fo i
  obtain ⟨bA', bF', hres', hiffA', hiffF'⟩ :=
    inner_loop_eq fronts' backs' n hn' hl' hn2 x ap fo i
  have hba : bA = bA' := by
    have key : (bA = true) ↔ (bA' = true) := by
      rw [hiffA, hiffA', hA ↑i ↑n]
    cases bA <;> cases bA' <;> simp_all
  have hbf : bF = bF' := by
    have key : (bF = true) ↔ (bF' = true) := by
      rw [hiffF, hiffF', hF ↑i ↑n]
    cases bF <;> cases bF' <;> simp_all
  rw [hres, hres', hba, hbf]

/-- The outer loop body equation. -/
theorem loop0_body_eq (fronts backs : Slice Std.I64) (n : Std.Usize) (x : Std.I64) :
    flipgame_loop0.body fronts backs n x =
      (if x ≤ 2000#i64 then
        (do
          let (appears, forbidden) ←
            flipgame_loop0_loop0 fronts backs n x false false 0#usize
          if appears
          then if forbidden then let x1 ← x + 1#i64; ok (cont x1)
               else ok (done x)
          else let x1 ← x + 1#i64; ok (cont x1))
       else ok (done 0#i64)) := by
  rfl

/-- If the inner loops agree at `x` with the given appR/forbR invariance, the
outer loop bodies agree. -/
theorem loop0_body_congr (fronts backs fronts' backs' : Slice Std.I64) (n : Std.Usize)
    (hn : n.val = fronts.val.length) (hn' : n.val = fronts'.val.length)
    (hl : fronts.val.length = backs.val.length) (hl' : fronts'.val.length = backs'.val.length)
    (hn2 : n.val ≤ 1000) (x : Std.I64)
    (hA : ∀ s nn', appR fronts backs x s nn' ↔ appR fronts' backs' x s nn')
    (hF : ∀ s nn', forbR fronts backs x s nn' ↔ forbR fronts' backs' x s nn') :
    flipgame_loop0.body fronts backs n x = flipgame_loop0.body fronts' backs' n x := by
  rw [loop0_body_eq, loop0_body_eq]
  by_cases hx : x ≤ 2000#i64
  · rw [if_pos hx, if_pos hx]
    -- inner loop congr at ap=fo=false, i=0
    have hinner := inner_congr fronts backs fronts' backs' n hn hn' hl hl' hn2
      x false false 0#usize hA hF
    rw [hinner]
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- The outer loops agree when the appR/forbR predicates are preserved for
every value. -/
theorem loop0_congr (fronts backs fronts' backs' : Slice Std.I64) (n : Std.Usize)
    (hn : n.val = fronts.val.length) (hn' : n.val = fronts'.val.length)
    (hl : fronts.val.length = backs.val.length) (hl' : fronts'.val.length = backs'.val.length)
    (hn2 : n.val ≤ 1000)
    (hA : ∀ x s nn', appR fronts backs x s nn' ↔ appR fronts' backs' x s nn')
    (hF : ∀ x s nn', forbR fronts backs x s nn' ↔ forbR fronts' backs' x s nn') :
    flipgame_loop0 fronts backs n = flipgame_loop0 fronts' backs' n := by
  have hb : (fun y => flipgame_loop0.body fronts backs n y) =
      (fun y => flipgame_loop0.body fronts' backs' n y) :=
    funext (fun y => loop0_body_congr fronts backs fronts' backs' n hn hn' hl hl' hn2 y
      (fun s nn' => hA y s nn') (fun s nn' => hF y s nn'))
  funext x
  show loop (fun y => flipgame_loop0.body fronts backs n y) x =
    loop (fun y => flipgame_loop0.body fronts' backs' n y) x
  rw [hb]

/-- Characterization of `appR` in terms of slice access. -/
theorem appR_iff (fronts backs : Slice Std.I64) (x : Std.I64) (s n : Nat) :
    appR fronts backs x s n ↔
      ∃ j, s ≤ j ∧ j < n ∧ (fronts.val[j]? = some x ∨ backs.val[j]? = some x) := by
  unfold appR
  constructor
  · rintro ⟨j, hj1, hj2, hj3⟩
    refine ⟨j, hj1, hj2, ?_⟩
    rcases hj3 with h | h
    · exact Or.inl ((vals_getElem fronts j x).mp h)
    · exact Or.inr ((vals_getElem backs j x).mp h)
  · rintro ⟨j, hj1, hj2, hj3⟩
    refine ⟨j, hj1, hj2, ?_⟩
    rcases hj3 with h | h
    · exact Or.inl ((vals_getElem fronts j x).mpr h)
    · exact Or.inr ((vals_getElem backs j x).mpr h)

/-- Characterization of `forbR` in terms of slice access. -/
theorem forbR_iff (fronts backs : Slice Std.I64) (x : Std.I64) (s n : Nat) :
    forbR fronts backs x s n ↔
      ∃ j, s ≤ j ∧ j < n ∧ fronts.val[j]? = some x ∧ backs.val[j]? = some x := by
  unfold forbR
  constructor
  · rintro ⟨j, hj1, hj2, hj3, hj4⟩
    exact ⟨j, hj1, hj2, (vals_getElem fronts j x).mp hj3, (vals_getElem backs j x).mp hj4⟩
  · rintro ⟨j, hj1, hj2, hj3, hj4⟩
    exact ⟨j, hj1, hj2, (vals_getElem fronts j x).mpr hj3, (vals_getElem backs j x).mpr hj4⟩

/-- Per-index equivalence for the swap-swap of `fronts`/`backs` at index `i`. -/
theorem swap_index_iff (fronts backs : List Std.I64) (i : Nat)
    (hi : i < fronts.length) (hl : fronts.length = backs.length) (x : Std.I64) (j : Nat) :
    (fronts.set i (backs[i]'(by omega)))[j]? = some x ∨
      (backs.set i (fronts[i]'hi))[j]? = some x ↔
    fronts[j]? = some x ∨ backs[j]? = some x := by
  have hfl : i < fronts.length := hi
  have hbl : i < backs.length := by omega
  by_cases hj : j = i
  · subst hj
    rw [List.getElem?_set_self hfl, List.getElem?_set_self hbl,
      List.getElem?_eq_getElem hfl, List.getElem?_eq_getElem hbl]
    tauto
  · have hij : i ≠ j := fun h => hj h.symm
    rw [List.getElem?_set_ne hij, List.getElem?_set_ne hij]

/-- Per-index equivalence (both sides) for the swap of `fronts`/`backs` at index `i`. -/
theorem swap_index_iff_forb (fronts backs : List Std.I64) (i : Nat)
    (hi : i < fronts.length) (hl : fronts.length = backs.length) (x : Std.I64) (j : Nat) :
    ((fronts.set i (backs[i]'(by omega)))[j]? = some x) ∧
      ((backs.set i (fronts[i]'hi))[j]? = some x) ↔
    (fronts[j]? = some x) ∧ (backs[j]? = some x) := by
  have hfl : i < fronts.length := hi
  have hbl : i < backs.length := by omega
  by_cases hj : j = i
  · subst hj
    rw [List.getElem?_set_self hfl, List.getElem?_set_self hbl,
      List.getElem?_eq_getElem hfl, List.getElem?_eq_getElem hbl]
    tauto
  · have hij : i ≠ j := fun h => hj h.symm
    rw [List.getElem?_set_ne hij, List.getElem?_set_ne hij]

/-- The swap of `fronts`/`backs` at index `i` preserves `appR`. -/
theorem appR_swap (fronts backs : Slice Std.I64) (i : Nat)
    (hi : i < fronts.val.length) (hl : fronts.val.length = backs.val.length)
    (fronts' backs' : Slice Std.I64)
    (hf' : fronts'.val = fronts.val.set i (backs.val[i]'(by omega)))
    (hb' : backs'.val = backs.val.set i (fronts.val[i]'hi))
    (x : Std.I64) (s n : Nat) :
    appR fronts backs x s n ↔ appR fronts' backs' x s n := by
  rw [appR_iff, appR_iff]
  constructor
  · rintro ⟨j, hj1, hj2, hj3⟩
    refine ⟨j, hj1, hj2, ?_⟩
    rw [hf', hb']
    exact (swap_index_iff fronts.val backs.val i hi hl x j).mpr hj3
  · rintro ⟨j, hj1, hj2, hj3⟩
    refine ⟨j, hj1, hj2, ?_⟩
    rw [hf', hb'] at hj3
    exact (swap_index_iff fronts.val backs.val i hi hl x j).mp hj3

/-- The swap of `fronts`/`backs` at index `i` preserves `forbR`. -/
theorem forbR_swap (fronts backs : Slice Std.I64) (i : Nat)
    (hi : i < fronts.val.length) (hl : fronts.val.length = backs.val.length)
    (fronts' backs' : Slice Std.I64)
    (hf' : fronts'.val = fronts.val.set i (backs.val[i]'(by omega)))
    (hb' : backs'.val = backs.val.set i (fronts.val[i]'hi))
    (x : Std.I64) (s n : Nat) :
    forbR fronts backs x s n ↔ forbR fronts' backs' x s n := by
  rw [forbR_iff, forbR_iff]
  constructor
  · rintro ⟨j, hj1, hj2, hj3, hj4⟩
    refine ⟨j, hj1, hj2, ?_, ?_⟩
    · rw [hf']; exact (swap_index_iff_forb fronts.val backs.val i hi hl x j).mpr ⟨hj3, hj4⟩ |>.1
    · rw [hb']; exact (swap_index_iff_forb fronts.val backs.val i hi hl x j).mpr ⟨hj3, hj4⟩ |>.2
  · rintro ⟨j, hj1, hj2, hj3, hj4⟩
    refine ⟨j, hj1, hj2, ?_, ?_⟩
    · rw [hf'] at hj3; rw [hb'] at hj4
      exact (swap_index_iff_forb fronts.val backs.val i hi hl x j).mp ⟨hj3, hj4⟩ |>.1
    · rw [hf'] at hj3; rw [hb'] at hj4
      exact (swap_index_iff_forb fronts.val backs.val i hi hl x j).mp ⟨hj3, hj4⟩ |>.2

end Aegis.Flipgame

end -- Aegis.Flipgame.Dev.Flipgame

/-!
# Specifications of `Aegis.Flipgame.flipgame`

LeetCode problem `card-flipping-game`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.Flipgame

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
          (r.val = 0 ↔ ¬ ∃ x : Int, ∃ S : Finset Nat,
            IsIndexSet fronts.val.length S ∧ Good fronts backs S x)) := by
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
    sorry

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
    intro i hi fronts' backs' hfronts hbacks r r' hr hr'
    -- fronts[i] and backs[i] both exist since i < length.
    have hbl : i < backs.val.length := by omega
    -- Reduce swapCard at index i.
    have hsf : swapCard fronts.val backs.val i =
        (fronts.val.set i (backs.val[i]'hbl), backs.val.set i (fronts.val[i]'hi)) := by
      unfold swapCard
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hbl]
    have hf' : fronts'.val = fronts.val.set i (backs.val[i]'hbl) := by
      rw [hfronts, hsf]
    have hb' : backs'.val = backs.val.set i (fronts.val[i]'hi) := by
      rw [hbacks, hsf]
    -- Length facts.
    have hl' : fronts'.val.length = backs'.val.length := by
      rw [hf', hb', List.length_set, List.length_set]; exact hl
    have hn'' : (Slice.len fronts').val = fronts'.val.length := Slice.len_val fronts'
    have hlenfront : fronts'.val.length = fronts.val.length := by
      rw [hf', List.length_set]
    have hnF : (Slice.len fronts').val = fronts.val.length := by
      rw [hn'', hlenfront]
    have hlen : Slice.len fronts = Slice.len fronts' := by
      have hv : (Slice.len fronts).val = (Slice.len fronts').val := by
        rw [Slice.len_val, hn'']
        exact hlenfront.symm
      exact Usize.ofNatCore.congr_simp _ _ hv (Slice.len._proof_2 fronts)
    have hn2' : (Slice.len fronts').val ≤ 1000 := by rw [hnF]; exact hn2
    -- The two games agree.
    have key : Aegis.Flipgame.flipgame fronts backs =
        Aegis.Flipgame.flipgame fronts' backs' := by
      unfold Aegis.Flipgame.flipgame
      simp only []
      rw [hlen]
      have hcong := Aegis.Flipgame.loop0_congr fronts backs fronts' backs' (Slice.len fronts')
        hnF hn'' hl hl' hn2'
        (fun x s nn' => Aegis.Flipgame.appR_swap fronts backs i hi hl fronts' backs' hf' hb' x s nn')
        (fun x s nn' => Aegis.Flipgame.forbR_swap fronts backs i hi hl fronts' backs' hf' hb' x s nn')
      exact congrFun hcong (1#i64)
    -- Conclude r.val = r'.val.
    rw [key] at hr
    rw [hr] at hr'
    have hrr : r = r' := by
      exact Aeneas.Std.Result.ok.injEq.mp hr'
    exact congrArg (fun z : Std.I64 => z.val) hrr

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
