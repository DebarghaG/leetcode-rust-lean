import Aegis.Flipgame.Code.Funs

/-
Proof of `spec_7` (card-flipping-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Specs.FlipgameSemantics

/-!
# Semantics of `Aegis.Flipgame.flipgame`

This module establishes the computational semantics of the flipgame function,
used to prove the specification lemmas in `Specs.lean`.
-/

open Aeneas Aeneas.Std Result Aegis.Flipgame

namespace AegisDev.Flipgame

/-- Local reduction lemma for the Aeneas bind over `ok`. -/
theorem b_ok {α β : Type} (f : α) (g : α → Result β) :
    Aeneas.Std.bind (ok f) g = g f := bind_tc_ok f g

/-- Local reduction lemma for the Aeneas bind over `fail`. -/
theorem b_fail {α β : Type} (e : Error) (g : α → Result β) :
    Aeneas.Std.bind (fail e) g = fail e := bind_tc_fail e g

/-- Local reduction lemma for the Aeneas bind over `vis`. -/
theorem b_vis {α β : Type} (e : RustEffect.Input) (k : RustEffect.Output e → Result α)
    (g : α → Result β) :
    Aeneas.Std.bind (vis e k) g = vis e fun x => Aeneas.Std.bind (k x) g := bind_tc_vis e k g

/-- `cMax` of the `Usize` type is strictly below `2 ^ numBits`. -/
theorem cMax_lt (ty : UScalarTy) : UScalar.rMax ty < 2 ^ ty.numBits := by
  cases ty with
  | Usize =>
    show Usize.rMax < 2 ^ System.Platform.numBits
    unfold Usize.rMax
    have : 1 ≤ 2 ^ System.Platform.numBits := Nat.one_le_two_pow
    omega
  | U8 => decide
  | U16 => decide
  | U32 => decide
  | U64 => decide
  | U128 => decide

/-- The successor of a `Usize` index, when it does not wrap. -/
theorem succ_val (i : Std.Usize)
    (h : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    (i + 1#usize : Result Std.Usize) = ok (UScalar.ofNat (i.val + 1) h) := by
  show UScalar.add i (UScalar.ofNat 1) = ok (UScalar.ofNat (i.val + 1) h)
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.cMax
  rw [dif_pos]
  · rfl
  · unfold UScalar.check_bounds
    simp only [UScalar.ofNat]
    rw [decide_eq_true_eq]
    have hmax : UScalar.cMax UScalarTy.Usize < 2 ^ UScalarTy.Usize.numBits := by
      show UScalar.rMax UScalarTy.U32 < 2 ^ System.Platform.numBits
      show 2 ^ 32 - 1 < 2 ^ System.Platform.numBits
      have hge : (32:ℕ) ≤ System.Platform.numBits := System.Platform.le_numBits
      calc 2 ^ 32 - 1 < 2 ^ 32 := by
            have : 1 ≤ 2 ^ 32 := Nat.one_le_two_pow; omega
        _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hge
    show i.val + 1 < 2 ^ UScalarTy.Usize.numBits
    omega

/-! ### Integer (I64) helper lemmas -/

theorem hbound1 (v : ℤ) (h1 : -2 ^ 63 ≤ v) :
    -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ v := by
  show (-2:ℤ) ^ 63 ≤ v; exact h1

theorem hbound2 (v : ℤ) (h2 : v ≤ 2 ^ 63 - 1) :
    v < 2 ^ (Std.IScalarTy.I64.numBits - 1) := by
  show v < (2:ℤ) ^ 63; omega

theorem tryMk_eq_ok (v : ℤ) (h1 : -2 ^ 63 ≤ v) (h2 : v ≤ 2 ^ 63 - 1) :
    Std.IScalar.tryMk Std.IScalarTy.I64 v =
      ok (Std.IScalar.ofIntCore v ⟨hbound1 v h1, hbound2 v h2⟩) := by
  unfold Std.IScalar.tryMk Std.IScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · unfold Std.IScalar.check_bounds
    rw [decide_eq_true_eq]
    constructor
    · show Std.IScalar.cMin Std.IScalarTy.I64 ≤ v
      rw [show Std.IScalar.cMin Std.IScalarTy.I64 = -2^63 from rfl]; omega
    · show v < 2 ^ (Std.IScalarTy.I64.numBits - 1)
      show v < (2:ℤ) ^ 63; omega

theorem ofIntCore_val (v : ℤ) (h0 : 0 ≤ v) (h2 : v ≤ 2 ^ 63 - 1) :
    (Std.IScalar.ofIntCore v ⟨hbound1 v (by omega), hbound2 v h2⟩).val = v := by
  have hvlt : v < 2 ^ 64 := by show v < (2:ℤ)^64; omega
  unfold Std.IScalar.ofIntCore
  show BitVec.toInt ({ toFin := ⟨(v % 2 ^ Std.IScalarTy.I64.numBits).toNat, _⟩ } : BitVec 64) = v
  have hval : ((v % 2 ^ Std.IScalarTy.I64.numBits).toNat : ℤ) = v := by
    show ((v % 2 ^ 64).toNat : ℤ) = v
    rw [Int.emod_eq_of_lt h0 hvlt, Int.toNat_of_nonneg h0]
  have hlt : (v % 2 ^ Std.IScalarTy.I64.numBits).toNat < 2 ^ 64 := by
    have hh : ((v % 2 ^ Std.IScalarTy.I64.numBits).toNat : ℤ) = v := hval
    have := Int.toNat_of_nonneg h0
    omega
  rw [show ({ toFin := ⟨(v % 2 ^ Std.IScalarTy.I64.numBits).toNat,
      hlt⟩ } : BitVec 64) = BitVec.ofFin
      ⟨(v % 2 ^ Std.IScalarTy.I64.numBits).toNat, hlt⟩ from rfl,
      BitVec.toInt_ofFin]
  show ((((v % 2 ^ Std.IScalarTy.I64.numBits).toNat : ℤ))).bmod (2 ^ 64) = v
  rw [hval]
  apply Int.bmod_eq_of_le <;> show _ <;> omega

/-- One unfolding step of the outer loop. -/
theorem flipgame_loop0_step (fronts backs : Slice Std.I64) (n : Usize) (x : Std.I64) :
    flipgame_loop0 fronts backs n x =
      (do let r ← flipgame_loop0.body fronts backs n x
          match r with
            | ControlFlow.cont z => flipgame_loop0 fronts backs n z
            | ControlFlow.done v => ok v) := by
  conv_lhs => rw [flipgame_loop0.eq_def, Aeneas.Std.loop.eq_1]
  congr 1
  funext r
  cases r <;> rfl

/-- One unfolding step of the inner loop. -/
theorem flipgame_loop0_loop0_step (fronts backs : Slice Std.I64) (n : Usize) (x : Std.I64)
    (appears forbidden : Bool) (i : Std.Usize) :
    flipgame_loop0_loop0 fronts backs n x appears forbidden i =
      (do let r ← flipgame_loop0_loop0.body fronts backs n x appears forbidden i
          match r with
            | ControlFlow.cont z => flipgame_loop0_loop0 fronts backs n x z.1 z.2.1 z.2.2
            | ControlFlow.done v => ok v) := by
  conv_lhs => rw [flipgame_loop0_loop0.eq_def, Aeneas.Std.loop.eq_1]
  congr 1
  funext r
  cases r <;> rfl

/-- Body of the inner loop, when the index is in range, with the successor value
    spelled out via `succ_val`. -/
theorem flipgame_loop0_loop0_body_lt (fronts backs : Slice Std.I64) (n : Usize) (x : Std.I64)
    (appears forbidden : Bool) (i : Std.Usize) (hi : i < n)
    (hwrap : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize)
    (f b : Std.I64) (hf : fronts.val[i]? = some f) (hb : backs.val[i]? = some b) :
    flipgame_loop0_loop0.body fronts backs n x appears forbidden i =
      ok (ControlFlow.cont
        (if (fronts.val[i]? = some x) then true
         else (if (backs.val[i]? = some x) then true else appears),
         if (fronts.val[i]? = some x) then
            (if (backs.val[i]? = some x) then true else forbidden)
         else forbidden,
         UScalar.ofNat (i.val + 1) hwrap)) := by
  have hfr : fronts.index_usize i = ok f := by
    have h : fronts[i]? = some f := hf
    unfold Slice.index_usize
    rw [h]
  have hba : backs.index_usize i = ok b := by
    have h : backs[i]? = some b := hb
    unfold Slice.index_usize
    rw [h]
  unfold flipgame_loop0_loop0.body
  simp only [if_pos hi]
  rw [hfr, hba, succ_val i hwrap]
  by_cases hfx : f = x <;> by_cases hbx : b = x <;>
    simp only [b_ok, hf, hb, hfx, hbx, Option.some.injEq, if_true, if_false]

/-- Body of the inner loop, when the index is out of range. -/
theorem flipgame_loop0_loop0_body_ge (fronts backs : Slice Std.I64) (n : Usize) (x : Std.I64)
    (appears forbidden : Bool) (i : Std.Usize) (hi : ¬ i < n) :
    flipgame_loop0_loop0.body fronts backs n x appears forbidden i =
      ok (ControlFlow.done (appears, forbidden)) := by
  unfold flipgame_loop0_loop0.body
  simp only [hi, if_false]

/-- A card at index `j` has value `x` on some side. -/
def cardHas (fronts backs : Slice Std.I64) (x : Std.I64) (j : Nat) : Prop :=
  (fronts.val[j]?) = some x ∨ (backs.val[j]?) = some x

/-- A card at index `j` has value `x` on both sides. -/
def cardLocked (fronts backs : Slice Std.I64) (x : Std.I64) (j : Nat) : Prop :=
  (fronts.val[j]?) = some x ∧ (backs.val[j]?) = some x

/-- Characterization of the inner loop: starting from index `i` with given
    `appears`/`forbidden` flags, the loop terminates with flags that are the
    original ones ORed over all indices `j` with `i ≤ j < n`. -/
theorem flipgame_loop0_loop0_char (fronts backs : Slice Std.I64) (n : Usize) (x : Std.I64)
    (hn : n.val ≤ 1000) (hln : n.val = backs.val.length) (hlnf : n.val = fronts.val.length)
    (appears forbidden : Bool) (i : Std.Usize) :
    ∃ app' forb' : Bool,
      flipgame_loop0_loop0 fronts backs n x appears forbidden i = ok (app', forb') ∧
      (app' = true ↔ (appears = true ∨ ∃ j : Nat, i.val ≤ j ∧ j < n.val ∧
          cardHas fronts backs x j)) ∧
      (forb' = true ↔ (forbidden = true ∨ ∃ j : Nat, i.val ≤ j ∧ j < n.val ∧
          cardLocked fronts backs x j)) := by
  -- strong induction on the measure `n.val - i.val`, generalizing the flags too
  induction hm : n.val - i.val using Nat.strong_induction_on generalizing i appears forbidden with
  | _ m IH =>
    subst hm
    by_cases hi : i < n
    · -- in range: one step then recurse on `i+1`
      have hiv : i.val < n.val := hi
      have hwrap : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize := by
        have hle : i.val + 1 ≤ n.val := by omega
        have hmax : (1000 : ℕ) ≤ UScalar.cMax UScalarTy.Usize := by
          show (1000 : ℕ) ≤ 2 ^ 32 - 1
          norm_num
        omega
      have hfn : i.val < fronts.val.length := by omega
      have hbn : i.val < backs.val.length := by omega
      -- extract card values at index i
      obtain ⟨f, hfx⟩ : ∃ f, fronts.val[i.val]? = some f :=
        ⟨fronts.val[i.val], List.getElem?_eq_getElem hfn⟩
      obtain ⟨b, hbx⟩ : ∃ b, backs.val[i.val]? = some b :=
        ⟨backs.val[i.val], List.getElem?_eq_getElem hbn⟩
      -- abbreviations for the card-has/locked predicate at index `i`
      have hci : cardHas fronts backs x i.val ↔ (f = x ∨ b = x) := by
        unfold cardHas
        rw [hfx, hbx]; simp
      have hli : cardLocked fronts backs x i.val ↔ (f = x ∧ b = x) := by
        unfold cardLocked
        rw [hfx, hbx]; simp
      -- one step of the inner loop
      rw [flipgame_loop0_loop0_step,
          flipgame_loop0_loop0_body_lt fronts backs n x appears forbidden i hi hwrap f b hfx hbx]
      simp only [b_ok]
      -- the successor index and the updated flags
      set v : Std.Usize := UScalar.ofNat (i.val + 1) hwrap with hv
      have hvval : v.val = i.val + 1 := rfl
      set app1 : Bool := if (fronts.val[i.val]? = some x) then true
        else (if (backs.val[i.val]? = some x) then true else appears) with happ1def
      set forb1 : Bool := if (fronts.val[i.val]? = some x) then
        (if (backs.val[i.val]? = some x) then true else forbidden) else forbidden with hforb1def
      -- the flags after one step, as propositions
      have happ1 : app1 = true ↔ (appears = true ∨ (f = x ∨ b = x)) := by
        rw [happ1def, hfx, hbx]
        by_cases hfx' : f = x <;> by_cases hbx' : b = x <;>
          simp [hfx', hbx']
      have hforb1 : forb1 = true ↔ (forbidden = true ∨ (f = x ∧ b = x)) := by
        rw [hforb1def, hfx, hbx]
        by_cases hfx' : f = x <;> by_cases hbx' : b = x <;>
          simp [hfx', hbx']
      -- apply the induction hypothesis to `v` with the new flags
      have hlt : n.val - v.val < n.val - i.val := by omega
      obtain ⟨app'', forb'', heq, happ, hforb⟩ :=
        IH (n.val - v.val) hlt app1 forb1 v rfl
      refine ⟨app'', forb'', heq, ?_, ?_⟩
      · rw [happ]
        constructor
        · rintro (h1 | ⟨j, hj1, hj2, hj3⟩)
          · -- app1 true at index i ⇒ cardHas at i.val or appears
            have := happ1.mp h1
            rcases this with h | h
            · exact Or.inl h
            · refine Or.inr ⟨i.val, by omega, hiv, ?_⟩
              rw [hci]; exact h
          · exact Or.inr ⟨j, by omega, hj2, hj3⟩
        · rintro (h | ⟨j, hj1, hj2, hj3⟩)
          · exact Or.inl (happ1.mpr (Or.inl h))
          · rcases Nat.lt_or_ge i.val j with hji | hji
            · exact Or.inr ⟨j, by omega, hj2, hj3⟩
            · have hje : j = i.val := by omega
              subst hje
              exact Or.inl (happ1.mpr (Or.inr (hci.mp hj3)))
      · rw [hforb]
        constructor
        · rintro (h1 | ⟨j, hj1, hj2, hj3⟩)
          · have := hforb1.mp h1
            rcases this with h | h
            · exact Or.inl h
            · refine Or.inr ⟨i.val, by omega, hiv, ?_⟩
              rw [hli]; exact h
          · exact Or.inr ⟨j, by omega, hj2, hj3⟩
        · rintro (h | ⟨j, hj1, hj2, hj3⟩)
          · exact Or.inl (hforb1.mpr (Or.inl h))
          · rcases Nat.lt_or_ge i.val j with hji | hji
            · exact Or.inr ⟨j, by omega, hj2, hj3⟩
            · have hje : j = i.val := by omega
              subst hje
              exact Or.inl (hforb1.mpr (Or.inr (hli.mp hj3)))
    · -- out of range: loop terminates immediately
      refine ⟨appears, forbidden, ?_, ?_, ?_⟩
      · rw [flipgame_loop0_loop0_step]
        rw [flipgame_loop0_loop0_body_ge fronts backs n x appears forbidden i hi]
        simp only [b_ok]
      · constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨j, hj1, hj2, _⟩)
          · exact h
          · exact absurd (lt_of_le_of_lt hj1 hj2) hi
      · constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨j, hj1, hj2, _⟩)
          · exact h
          · exact absurd (lt_of_le_of_lt hj1 hj2) hi

/-- The predicate `P` used by the outer loop: `x` appears on some card and is not
    locked on any card. -/
def Pred (fronts backs : Slice Std.I64) (n : Usize) (x : Std.I64) : Prop :=
  (∃ j : Nat, j < n.val ∧ cardHas fronts backs x j) ∧
    ¬ (∃ j : Nat, j < n.val ∧ cardLocked fronts backs x j)

/-- Semantics of the outer loop: starting from `x ≥ 1`, the loop returns either
    `0` (no good value in `[x, 2000]`), or the least `r ∈ [x, 2000]` with
    `Pred fronts backs n r` holding, with no smaller value in `[x, r)` satisfying
    `Pred`. -/
theorem flipgame_loop0_char (fronts backs : Slice Std.I64) (n : Usize)
    (hn : n.val ≤ 1000) (hln : n.val = backs.val.length) (hlnf : n.val = fronts.val.length)
    (x : Std.I64) (hx1 : 1 ≤ x.val) :
    ∀ m : ℕ, ∀ r : Std.I64,
      (2000 - x.val ≤ m) →
      flipgame_loop0 fronts backs n x = ok r →
      ((r.val = 0 ∧ ∀ z : Std.I64, x.val ≤ z.val → z.val ≤ 2000 →
          ¬ Pred fronts backs n z) ∨
       (x.val ≤ r.val ∧ r.val ≤ 2000 ∧ Pred fronts backs n r ∧
          ∀ z : Std.I64, x.val ≤ z.val → z.val < r.val → ¬ Pred fronts backs n z)) := by
  intro m
  induction m using Nat.strong_induction_on generalizing x with
  | _ m IH =>
    intro r hm hloop
    by_cases hx2000 : x ≤ 2000#i64
    · -- inner loop over all indices
      obtain ⟨app, forb, hinner, happ_iff, hforb_iff⟩ :=
        flipgame_loop0_loop0_char fronts backs n x hn hln hlnf false false 0#usize
      -- the body, with the inner loop result substituted, reduces to a control-flow value
      have hbody : flipgame_loop0.body fronts backs n x =
          (if app then if forb then (do let x1 ← x + 1#i64; ok (ControlFlow.cont x1))
            else ok (ControlFlow.done x)
           else (do let x1 ← x + 1#i64; ok (ControlFlow.cont x1))) := by
        unfold flipgame_loop0.body
        rw [hinner]
        simp only [hx2000, if_true, b_ok]
        rfl
      -- app and forb in terms of Pred
      have hzero : (0#usize : Std.Usize).val = 0 := rfl
      have happ_iff' : app = true ↔ ∃ j : Nat, j < n.val ∧ cardHas fronts backs x j := by
        rw [happ_iff]; constructor
        · rintro (h | ⟨j, hj1, hj2, hj3⟩)
          · exact absurd h (by decide)
          · exact ⟨j, hj2, hj3⟩
        · rintro ⟨j, hj1, hj2⟩
          exact Or.inr ⟨j, by rw [hzero]; exact Nat.zero_le _, hj1, hj2⟩
      have hforb_iff' : forb = true ↔ ∃ j : Nat, j < n.val ∧ cardLocked fronts backs x j := by
        rw [hforb_iff]; constructor
        · rintro (h | ⟨j, hj1, hj2, hj3⟩)
          · exact absurd h (by decide)
          · exact ⟨j, hj2, hj3⟩
        · rintro ⟨j, hj1, hj2⟩
          exact Or.inr ⟨j, by rw [hzero]; exact Nat.zero_le _, hj1, hj2⟩
      -- unfold one iteration of the outer loop
      rw [flipgame_loop0.eq_def, Aeneas.Std.loop.eq_1, hbody] at hloop
      -- case split on whether `x` is a good value
      by_cases hP : Pred fronts backs n x
      · -- stop at x: app = true, forb = false, so hloop reduces to `ok x = ok r`
        have happ_t : app = true := by
          rw [happ_iff']; exact hP.1
        have hforb_f : forb = false := by
          cases forb with
          | false => rfl
          | true => exact absurd (hforb_iff'.mp rfl) hP.2
        rw [if_pos happ_t, if_neg (by rw [hforb_f]; decide)] at hloop
        simp only [b_ok] at hloop
        have hr : r = x := by
          have := hloop
          simpa using this.symm
        right
        have hxle : x.val ≤ 2000 := by
          have := hx2000; rw [IScalar.le_equiv] at this; simpa using this
        subst hr
        refine ⟨le_refl _, by omega, hP, ?_⟩
        intro z hz1 hz2
        omega
      · -- recurse at x+1
        have hxlt : x.val + 1 ≤ 2 ^ 63 - 1 := by
          have : x.val ≤ 2000 := by
            have := hx2000
            rw [IScalar.le_equiv] at this
            simpa using this
          omega
        set xsucc : Std.I64 :=
          Std.IScalar.ofIntCore (x.val + 1) ⟨hbound1 (x.val + 1) (by omega),
            hbound2 (x.val + 1) hxlt⟩ with hxsucc
        have hxsuccval : xsucc.val = x.val + 1 := by
          rw [hxsucc]; exact ofIntCore_val (x.val + 1) (by omega) hxlt
        have hxsucc_eq : x + 1#i64 = ok xsucc := by
          show Std.IScalar.tryMk Std.IScalarTy.I64 (x.val + 1) = ok xsucc
          rw [tryMk_eq_ok (x.val + 1) (by omega) hxlt]
        have hloop1 : flipgame_loop0 fronts backs n xsucc = ok r := by
          by_cases ha : app = true
          · by_cases hb : forb = true
            · rw [if_pos ha, if_pos hb, hxsucc_eq] at hloop
              rw [flipgame_loop0.eq_def]
              simpa only [b_ok] using hloop
            · -- app ∧ ¬forb ⇒ Pred x, contradiction with ¬hP
              exact absurd ⟨happ_iff'.mp ha, fun hlock => hb (hforb_iff'.mpr hlock)⟩ hP
          · rw [if_neg ha, hxsucc_eq] at hloop
            rw [flipgame_loop0.eq_def]
            simpa only [b_ok] using hloop
        -- apply the induction hypothesis at x+1 (only when m ≥ 1)
        rcases Nat.eq_zero_or_pos m with hm0 | hmpos
        · -- m = 0 ⇒ x.val = 2000 ⇒ xsucc out of range ⇒ r = 0
          subst hm0
          have hxv2000 : x.val = 2000 := by
            have hxle : x.val ≤ 2000 := by
              have := hx2000; rw [IScalar.le_equiv] at this; simpa using this
            have hxge : 2000 ≤ x.val := by
              have := hm; omega
            omega
          -- xsucc.val = 2001 > 2000, so the loop returns 0
          have hr0 : r.val = 0 := by
            have hbody0 : flipgame_loop0.body fronts backs n xsucc
                = ok (ControlFlow.done (0#i64)) := by
              unfold flipgame_loop0.body
              have hxgt : ¬ xsucc ≤ 2000#i64 := by
                rw [IScalar.le_equiv, hxsuccval, hxv2000]
                show ¬ (2000 + 1 ≤ (2000#i64).val)
                have : (2000#i64).val = 2000 := rfl
                rw [this]; omega
              simp only [hxgt, if_false]
            rw [flipgame_loop0.eq_def, Aeneas.Std.loop.eq_1, hbody0] at hloop1
            simp only [b_ok] at hloop1
            have : (0#i64 : Std.I64) = r := by simpa using hloop1
            rw [← this]; rfl
          refine Or.inl ⟨hr0, ?_⟩
          intro z hz1 hz2 hPz
          have hzx : z = x := by
            apply le_antisymm
            · rw [IScalar.le_equiv]; omega
            · rw [IScalar.le_equiv]; omega
          subst hzx; exact hP hPz
        · have hm1 : 2000 - xsucc.val ≤ m - 1 := by rw [hxsuccval]; omega
          have hm1' : 2000 - xsucc.val ≤ (m - 1 : ℕ) := by
            rw [Nat.cast_sub hmpos]; omega
          have := IH (m - 1) (by omega) xsucc (by omega) r hm1' hloop1
          rcases this with ⟨hz, hforall⟩ | ⟨hle, hr2000, hPr, hmin⟩
          · left
            refine ⟨hz, ?_⟩
            intro z hz1 hz2 hPz
            rcases eq_or_lt_of_le hz1 with hzeq | hzlt
            · -- z.val = x.val ⇒ use hP
              have hzx : z = x := by
                apply le_antisymm
                · rw [IScalar.le_equiv]; exact le_of_eq hzeq.symm
                · rw [IScalar.le_equiv]; exact le_of_eq hzeq
              subst hzx; exact hP hPz
            · -- z.val > x.val ⇒ z.val ≥ xsucc.val
              exact hforall z (by rw [hxsuccval]; omega) hz2 hPz
          · right
            refine ⟨by omega, hr2000, hPr, ?_⟩
            intro z hz1 hz2
            rcases eq_or_lt_of_le hz1 with hzeq | hzlt
            · -- z.val = x.val ⇒ use hP
              have hzx : z = x := by
                apply le_antisymm
                · rw [IScalar.le_equiv]; exact le_of_eq hzeq.symm
                · rw [IScalar.le_equiv]; exact le_of_eq hzeq
              subst hzx; exact hP
            · -- z.val > x.val ⇒ z.val ≥ xsucc.val
              exact hmin z (by rw [hxsuccval]; omega) hz2
    · -- x > 2000: body returns 0
      have hb0 : flipgame_loop0.body fronts backs n x = ok (ControlFlow.done (0#i64)) := by
        unfold flipgame_loop0.body
        simp only [hx2000, if_false]
      rw [flipgame_loop0.eq_def, Aeneas.Std.loop.eq_1, hb0] at hloop
      simp only [b_ok] at hloop
      have hr0 : r.val = 0 := by
        have h0 : (0#i64 : Std.I64) = r := by simpa using hloop
        rw [← h0]; rfl
      left
      refine ⟨hr0, ?_⟩
      intro z hz1 hz2 hP
      have hxv : ¬ x.val ≤ 2000 := by
        intro hv
        apply hx2000
        rw [IScalar.le_equiv]
        exact hv
      exact absurd (le_trans hz1 hz2) hxv

end AegisDev.Flipgame

end -- Specs.FlipgameSemantics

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
    intro r hfg hr0 x hx1 hxr S hS
    -- the index count
    set n := Slice.len fronts with hn_def
    have hlnf : n.val = fronts.val.length := Slice.len_val fronts
    have hln : n.val = backs.val.length := by rw [hlnf]; exact hl
    -- characterize the outer loop starting from `1`
    have h1val : (1#i64 : Std.I64).val = 1 := rfl
    have hchar := AegisDev.Flipgame.flipgame_loop0_char fronts backs n
      (by omega) hln hlnf (1#i64) (by rw [h1val]) 2000 r (by rw [h1val]; omega) hfg
    -- `r.val ≠ 0` rules out the empty left disjunct
    rcases hchar with ⟨hrz, _⟩ | ⟨hle, hr2000, hPrd, hmin⟩
    · exact absurd hrz hr0
    -- assume some set makes `x` good and derive a contradiction
    intro hGood
    obtain ⟨⟨i, hi⟩, hup⟩ := hGood
    -- the I64 value corresponding to the integer `x`
    have hx0 : (0:ℤ) ≤ x := by omega
    have hx2 : x ≤ 2 ^ 63 - 1 := by omega
    set xi : Std.I64 :=
      Std.IScalar.ofIntCore x ⟨AegisDev.Flipgame.hbound1 x (by omega),
        AegisDev.Flipgame.hbound2 x hx2⟩ with hxi
    have hxival : xi.val = x :=
      AegisDev.Flipgame.ofIntCore_val x hx0 hx2
    -- helper: indexing of `vals`
    have hvalfront : ∀ j (hj : j < fronts.val.length),
        (vals fronts)[j]? = some (fronts.val[j]'hj).val := by
      intro j hj
      unfold vals
      rw [List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
    have hvalback : ∀ j (hj : j < backs.val.length),
        (vals backs)[j]? = some (backs.val[j]'hj).val := by
      intro j hj
      unfold vals
      rw [List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
    -- injectivity of the Int↔I64 value on the relevant range
    have val_inj : ∀ (v w : Std.I64), v.val = w.val → v = w := by
      intro v w hvw
      apply le_antisymm
      · rw [IScalar.le_equiv]; exact le_of_eq hvw
      · rw [IScalar.le_equiv]; exact le_of_eq hvw.symm
    -- establish `Pred fronts backs n xi`
    have hPred : AegisDev.Flipgame.Pred fronts backs n xi := by
      constructor
      · -- appearance from the down-value witness
        -- the witness index must be in range
        rcases Nat.lt_or_ge i fronts.val.length with hin | hin
        · -- in range: extract the match
          -- downVal = some x forces both sides present
          have hd := hi
          simp only [downVal] at hd
          -- determine which side shows `x`
          have hinb : i < backs.val.length := by rw [← hl]; exact hin
          by_cases hiS : i ∈ S
          · -- i ∈ S ⇒ front shows `x`
            have hfi : (fronts.val[i]'hin).val = x := by
              have hfr := hvalfront i hin
              have hba := hvalback i hinb
              rw [hfr, hba] at hd
              simpa [hiS] using hd
            refine ⟨i, by omega, Or.inl ?_⟩
            show fronts.val[i]? = some xi
            rw [List.getElem?_eq_getElem hin]
            exact Option.some_inj.mpr (val_inj _ _ (by show (fronts.val[i]'hin).val = xi.val; rw [hxival]; exact hfi))
          · -- i ∉ S ⇒ back shows `x`
            have hbi : (backs.val[i]'hinb).val = x := by
              have hfr := hvalfront i hin
              have hba := hvalback i hinb
              rw [hfr, hba] at hd
              simpa [hiS] using hd
            refine ⟨i, by omega, Or.inr ?_⟩
            show backs.val[i]? = some xi
            rw [List.getElem?_eq_getElem hinb]
            exact Option.some_inj.mpr (val_inj _ _ (by show (backs.val[i]'hinb).val = xi.val; rw [hxival]; exact hbi))
        · -- out of range: downVal = none, contradiction
          exfalso
          have hvlen : (vals fronts).length = fronts.val.length := by
            unfold vals; simp
          have hfr : (vals fronts)[i]? = none := by
            rw [List.getElem?_eq_none]; rw [hvlen]; omega
          have hdnone : downVal fronts backs S i = none := by
            simp only [downVal, hfr]
          rw [hdnone] at hi
          exact absurd hi (by simp)
      · -- not locked: contradicts that every up-value avoids `x`
        rintro ⟨j, hj, hfr, hba⟩
        have hjf : j < fronts.val.length := by rw [← hlnf]; exact hj
        have hjb : j < backs.val.length := by rw [← hln]; exact hj
        -- cardLocked means both sides equal xi ⇒ value x
        have hfrv : (fronts.val[j]'hjf).val = x := by
          have hh : fronts.val[j]? = some xi := hfr
          rw [List.getElem?_eq_getElem hjf] at hh
          have hh2 : fronts.val[j] = xi := Option.some_inj.mp hh
          have := congrArg (fun w : Std.I64 => w.val) hh2
          simpa [hxival] using this
        have hbav : (backs.val[j]'hjb).val = x := by
          have hh : backs.val[j]? = some xi := hba
          rw [List.getElem?_eq_getElem hjb] at hh
          have hh2 : backs.val[j] = xi := Option.some_inj.mp hh
          have := congrArg (fun w : Std.I64 => w.val) hh2
          simpa [hxival] using this
        -- upVal at j is some x, contradicting hup
        have hfr' := hvalfront j hjf
        have hba' := hvalback j hjb
        have hupj := hup j
        simp only [upVal, hfr', hba'] at hupj
        apply hupj
        by_cases hjS : j ∈ S
        · simpa [hjS, hfrv, hbav] using rfl
        · simpa [hjS, hfrv, hbav] using rfl
    -- minimality of the result contradicts `Pred` at `xi`
    exact hmin xi (by rw [hxival]; omega) (by rw [hxival]; exact hxr) hPred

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
