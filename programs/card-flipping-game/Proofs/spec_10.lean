import Aegis.Flipgame.Code.Funs

/-
Proof of `spec_10` (card-flipping-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.Flipgame.Dev.Flipgame

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.Flipgame

theorem index_usize_eq (s : Slice Std.I64) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]!) := by
  unfold Slice.index_usize
  have hs : s[i]? = some (s.val[i.val]!) := by
    simp [List.getElem?_eq_getElem h]
  rw [hs]

/-- The inner loop body, when `i < n`, advances to the next index and updates the
    `appears`/`forbidden` accumulators. -/
theorem body_in (fronts backs : Slice Std.I64) (n : Std.Usize) (hn : n.val = fronts.val.length)
    (hn' : n.val = backs.val.length) (x : Std.I64) (appears forbidden : Bool) (i : Std.Usize)
    (hi : i.val < n.val) :
    flipgame_loop0_loop0.body fronts backs n x appears forbidden i =
      (do
        let i2 ← i + 1#usize
        ok (cont (appears || decide (fronts.val[i.val]! = x ∨ backs.val[i.val]! = x),
          forbidden || decide (fronts.val[i.val]! = x ∧ backs.val[i.val]! = x), i2))) := by
  simp only [flipgame_loop0_loop0.body, if_pos (show i < n by simpa using hi)]
  have hf := index_usize_eq fronts i (by rw [hn] at hi; exact hi)
  have hb := index_usize_eq backs i (by rw [hn'] at hi; exact hi)
  simp only [bind_ok, hf, hb]
  by_cases h1 : fronts.val[i.val]! = x <;> by_cases h2 : backs.val[i.val]! = x <;>
    simp only [h1, h2, if_true, if_false, bind_ok, reduceIte, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq, Bool.decide_or, Bool.decide_and] <;>
    simp [bind_assoc]

/-- The inner loop body, when `i ≥ n`, terminates. -/
theorem body_out (fronts backs : Slice Std.I64) (n : Std.Usize) (x : Std.I64)
    (appears forbidden : Bool) (i : Std.Usize) (hi : ¬ i < n) :
    flipgame_loop0_loop0.body fronts backs n x appears forbidden i =
      ok (done (appears, forbidden)) := by
  simp only [flipgame_loop0_loop0.body, if_neg hi]

theorem inner_one_step (fronts backs : Slice Std.I64) (n : Std.Usize) (x : Std.I64)
    (appears forbidden : Bool) (i : Std.Usize) :
    flipgame_loop0_loop0 fronts backs n x appears forbidden i =
      (do let r ← flipgame_loop0_loop0.body fronts backs n x appears forbidden i
          match r with
          | cont y =>
            Aeneas.Std.loop
              (fun x_2 =>
                match x_2 with
                | (appears1, forbidden1, i1) =>
                  flipgame_loop0_loop0.body fronts backs n x appears1 forbidden1 i1) y
          | done v => ok v) := by
  conv_lhs => unfold flipgame_loop0_loop0
  rw [Aeneas.Std.loop.eq_1 _ _]
  dsimp only
  congr 1
  funext r
  cases r <;> rfl

/-- When `i ≥ n`, the inner loop terminates immediately. -/
theorem inner_base (fronts backs : Slice Std.I64) (n : Std.Usize) (x : Std.I64)
    (appears forbidden : Bool) (i : Std.Usize) (hi : ¬ i < n) :
    flipgame_loop0_loop0 fronts backs n x appears forbidden i =
      ok (appears, forbidden) := by
  conv_lhs => unfold flipgame_loop0_loop0
  rw [Aeneas.Std.loop.eq_1 _ _]
  dsimp only
  rw [body_out fronts backs n x appears forbidden i hi]
  simp only [bind_ok]

theorem usize_lt_iff_val (i n : Std.Usize) : i < n ↔ i.val < n.val := Iff.rfl

theorem usize_add_one_eq (i : Std.Usize)
    (hb : i.val + 1 < 2 ^ System.Platform.numBits) :
    (i + 1#usize : Result (UScalar UScalarTy.Usize)) =
      ok (UScalar.mk ⟨i.val + 1, by
        have h := hb
        show i.val + 1 < 2 ^ UScalarTy.Usize.numBits
        simpa using h⟩ : UScalar UScalarTy.Usize) := by
  show (i : UScalar UScalarTy.Usize).add (1#usize) = _
  have hbound : (i.val + ((1#usize : Std.Usize) : ℕ)) < 2 ^ System.Platform.numBits := by
    simpa [show ((1#usize : Std.Usize) : ℕ) = 1 from rfl] using hb
  show UScalar.tryMk UScalarTy.Usize (↑i + ↑(1#usize)) = _
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  rw [dif_pos]
  · show ofOption (some _) integerOverflow = _
    unfold ofOption
    dsimp only
    rfl
  · show UScalar.check_bounds UScalarTy.Usize (↑i + ↑(1#usize)) = true
    unfold Aeneas.Std.UScalar.check_bounds
    rw [decide_eq_true_eq]
    exact hbound



/-- Closed form for the inner loop: it accumulates the `appears`/`forbidden`
    predicates over indices `i, i+1, ..., n-1`. -/
theorem inner_loop_eq (fronts backs : Slice Std.I64) (n : Std.Usize)
    (hnlt : n.val < 2 ^ System.Platform.numBits)
    (hn : n.val = fronts.val.length) (hn' : n.val = backs.val.length)
    (x : Std.I64) (appears forbidden : Bool) (i : Std.Usize) :
    flipgame_loop0_loop0 fronts backs n x appears forbidden i =
      ok (appears || decide (∃ j < n.val, i.val ≤ j ∧
            (fronts.val[j]! = x ∨ backs.val[j]! = x)),
        forbidden || decide (∃ j < n.val, i.val ≤ j ∧
            (fronts.val[j]! = x ∧ backs.val[j]! = x))) := by
  -- strong induction on n.val - i.val
  have key : ∀ d : Nat, ∀ i : Std.Usize, ∀ appears forbidden : Bool,
      n.val - i.val ≤ d →
      flipgame_loop0_loop0 fronts backs n x appears forbidden i =
        ok (appears || decide (∃ j < n.val, i.val ≤ j ∧
              (fronts.val[j]! = x ∨ backs.val[j]! = x)),
          forbidden || decide (∃ j < n.val, i.val ≤ j ∧
              (fronts.val[j]! = x ∧ backs.val[j]! = x))) := by
    intro d
    induction d with
    | zero =>
      intro i appears forbidden hi
      -- n.val - i.val ≤ 0 means i.val ≥ n.val
      have hni : ¬ i.val < n.val := by omega
      have hni' : ¬ i < n := by rw [usize_lt_iff_val]; exact hni
      rw [inner_base fronts backs n x appears forbidden i hni']
      have h1 : ¬ (∃ j < n.val, i.val ≤ j ∧
          (fronts.val[j]! = x ∨ backs.val[j]! = x)) := by
        rintro ⟨j, hj2, hj1, _⟩; omega
      have h2 : ¬ (∃ j < n.val, i.val ≤ j ∧
          (fronts.val[j]! = x ∧ backs.val[j]! = x)) := by
        rintro ⟨j, hj2, hj1, _⟩; omega
      rw [decide_eq_false h1, decide_eq_false h2]
      simp
    | succ d ih =>
      intro i appears forbidden hi
      by_cases hni : i.val < n.val
      · -- one step, then recurse from i+1
        have hbound : i.val + 1 < 2 ^ System.Platform.numBits := by
          have h32 : 32 ≤ System.Platform.numBits := by
            rcases System.Platform.numBits_eq with h | h <;> omega
          have hle : n.val ≤ 2 ^ System.Platform.numBits - 1 := by
            have : 1 ≤ 2 ^ System.Platform.numBits := Nat.one_le_two_pow
            omega
          omega
        rw [inner_one_step, body_in fronts backs n hn hn' x appears forbidden i hni,
          usize_add_one_eq i hbound]
        simp only [bind_ok]
        -- goal: loop body (cont (P_i) (Q_i) ⟨i.val+1⟩) = ok (appears || ..., forbidden || ...)
        -- IH applied at next index with updated accumulators
        have hnext := ih (⟨i.val + 1, by
          show i.val + 1 < 2 ^ UScalarTy.Usize.numBits
          simpa using hbound⟩) (appears || decide (fronts.val[i.val]! = x ∨ backs.val[i.val]! = x))
          (forbidden || decide (fronts.val[i.val]! = x ∧ backs.val[i.val]! = x)) (by
            show n.val - (i.val + 1) ≤ d
            omega)
        -- loop body on `cont` is definitionally the next iteration of the loop
        rw [show loop (fun x_2 => flipgame_loop0_loop0.body fronts backs n x x_2.1 x_2.2.1 x_2.2.2)
              (appears || decide (fronts.val[i.val]! = x ∨ backs.val[i.val]! = x),
                forbidden || decide (fronts.val[i.val]! = x ∧ backs.val[i.val]! = x),
                (⟨i.val + 1, by show i.val + 1 < 2 ^ UScalarTy.Usize.numBits; simpa using hbound⟩ :
                  UScalar UScalarTy.Usize))
            = flipgame_loop0_loop0 fronts backs n x
                (appears || decide (fronts.val[i.val]! = x ∨ backs.val[i.val]! = x))
                (forbidden || decide (fronts.val[i.val]! = x ∧ backs.val[i.val]! = x))
                ⟨i.val + 1, by show i.val + 1 < 2 ^ UScalarTy.Usize.numBits; simpa using hbound⟩
            from rfl]
        rw [hnext]
        -- now a pure Bool/exists identity
        have e1 : (∃ j < n.val, i.val ≤ j ∧
            (fronts.val[j]! = x ∨ backs.val[j]! = x)) ↔
            ((fronts.val[i.val]! = x ∨ backs.val[i.val]! = x) ∨
              ∃ j < n.val, i.val + 1 ≤ j ∧
                (fronts.val[j]! = x ∨ backs.val[j]! = x)) := by
          constructor
          · rintro ⟨j, hj2, hj1, hP⟩
            rcases Nat.lt_or_ge i.val j with h | h
            · exact Or.inr ⟨j, hj2, by omega, hP⟩
            · refine Or.inl ?_
              have hji : j = i.val := by omega
              subst hji
              exact hP
          · rintro (hP | ⟨j, hj2, hj1, hP⟩)
            · exact ⟨i.val, by omega, le_refl _, hP⟩
            · exact ⟨j, hj2, by omega, hP⟩
        have e2 : (∃ j < n.val, i.val ≤ j ∧
            (fronts.val[j]! = x ∧ backs.val[j]! = x)) ↔
            ((fronts.val[i.val]! = x ∧ backs.val[i.val]! = x) ∨
              ∃ j < n.val, i.val + 1 ≤ j ∧
                (fronts.val[j]! = x ∧ backs.val[j]! = x)) := by
          constructor
          · rintro ⟨j, hj2, hj1, hP⟩
            rcases Nat.lt_or_ge i.val j with h | h
            · exact Or.inr ⟨j, hj2, by omega, hP⟩
            · refine Or.inl ?_
              have hji : j = i.val := by omega
              subst hji
              exact hP
          · rintro (hP | ⟨j, hj2, hj1, hP⟩)
            · exact ⟨i.val, by omega, le_refl _, hP⟩
            · exact ⟨j, hj2, by omega, hP⟩
        have hval : ((⟨i.val + 1, by
            show i.val + 1 < 2 ^ UScalarTy.Usize.numBits; simpa using hbound⟩ :
              UScalar UScalarTy.Usize)).val = i.val + 1 := rfl
        simp only [decide_eq_true_eq, e1, e2, Bool.or_assoc, hval, ← Bool.decide_or]
      · -- i ≥ n, same as base
        have hni' : ¬ i < n := by rw [usize_lt_iff_val]; exact hni
        rw [inner_base fronts backs n x appears forbidden i hni']
        have h1 : ¬ (∃ j < n.val, i.val ≤ j ∧
            (fronts.val[j]! = x ∨ backs.val[j]! = x)) := by
          rintro ⟨j, hj2, hj1, _⟩; omega
        have h2 : ¬ (∃ j < n.val, i.val ≤ j ∧
            (fronts.val[j]! = x ∧ backs.val[j]! = x)) := by
          rintro ⟨j, hj2, hj1, _⟩; omega
        rw [decide_eq_false h1, decide_eq_false h2]
        simp
  exact key (n.val) i appears forbidden (by omega)

/-- Appears predicate for the whole range, starting at index 0. -/
theorem inner_start_eq (fronts backs : Slice Std.I64) (n : Std.Usize)
    (hnlt : n.val < 2 ^ System.Platform.numBits)
    (hn : n.val = fronts.val.length) (hn' : n.val = backs.val.length) (x : Std.I64) :
    flipgame_loop0_loop0 fronts backs n x false false 0#usize =
      ok (decide (∃ j < n.val, fronts.val[j]! = x ∨ backs.val[j]! = x),
        decide (∃ j < n.val, fronts.val[j]! = x ∧ backs.val[j]! = x)) := by
  have h := inner_loop_eq fronts backs n hnlt hn hn' x false false 0#usize
  simpa using h

theorem ok_inj {α : Type*} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  simp only [ok] at h
  have h3 : Data.Coinductive.CoInd.approx (F := Data.Coinductive.ITreeF RustEffect α) (n := 1)
      (Data.Coinductive.ITree.ret (E := RustEffect) a) =
      Data.Coinductive.CoInd.approx (F := Data.Coinductive.ITreeF RustEffect α) (n := 1)
      (Data.Coinductive.ITree.ret (E := RustEffect) b) := by
    rw [h]
  simp only [Data.Coinductive.ITree.ret, Data.Coinductive.ITree.fold] at h3
  rw [show (1 : ℕ) = 0 + 1 from rfl, Data.Coinductive.CoInd.fold_approx,
    Data.Coinductive.CoInd.fold_approx] at h3
  simp only [Data.Coinductive.PF.map] at h3
  exact Data.Coinductive.ITreeF.ret.inj h3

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
    intro p hp_tot hp_surj fronts' backs' hfr hbk r r' hr hr'
    set n := fronts.val.length with hn
    have hbn : n = backs.val.length := hl
    -- The reindexed list equals the map of `fronts.val ∘ p` over `range n`.
    have hreindex : ∀ (l : List Std.I64) (hl : l.length = n),
        reindex l p = (List.range n).map (fun i => l[p i]!) := by
      intro l hl
      rw [reindex]
      rw [show n = l.length from hl.symm]
      rw [List.filterMap_eq_map_iff_forall_eq_some]
      intro x hx
      rw [List.mem_range] at hx
      have hpx : p x < l.length := by
        have h := hp_tot x (show x < n by rw [← hl]; exact hx)
        omega
      simp [List.getElem?_eq_getElem hpx]
    -- Element of reindexed list.
    have hfr_get : ∀ j (hj : j < n),
        fronts'.val[j]! = fronts.val[p j]'(hp_tot j hj) := by
      intro j hj
      rw [hfr, hreindex fronts.val rfl]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hj, Option.map_some, Option.getD_some,
        List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (show p j < fronts.val.length by rw [← hn]; exact hp_tot j hj),
        Option.getD_some]
    have hbk_get : ∀ j (hj : j < n),
        backs'.val[j]! = backs.val[p j]'(by rw [← hbn]; exact hp_tot j hj) := by
      intro j hj
      rw [hbk, hreindex backs.val hbn.symm]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hj, Option.map_some, Option.getD_some,
        List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (show p j < backs.val.length by rw [← hbn]; exact hp_tot j hj),
        Option.getD_some]
    -- `getElem!` agrees with `getElem` for in-bounds indices.
    have gf : ∀ (k : Nat) (hk : k < fronts.val.length),
        fronts.val[k]! = fronts.val[k] := by
      intro k hk
      rw [List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem hk, Option.getD_some]
    have gb : ∀ (k : Nat) (hk : k < backs.val.length),
        backs.val[k]! = backs.val[k] := by
      intro k hk
      rw [List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem hk, Option.getD_some]
    -- Permutation invariance of the "appears" predicate over the whole range.
    have happ : ∀ x : Std.I64,
        ((∃ j < n, fronts'.val[j]! = x ∨ backs'.val[j]! = x) ↔
          (∃ i < n, fronts.val[i]! = x ∨ backs.val[i]! = x)) := by
      intro x
      constructor
      · rintro ⟨j, hj, hP⟩
        rw [hfr_get j hj, hbk_get j hj] at hP
        refine ⟨p j, hp_tot j hj, ?_⟩
        rw [List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (show p j < fronts.val.length by rw [← hn]; exact hp_tot j hj),
          Option.getD_some,
          List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (show p j < backs.val.length by rw [← hbn]; exact hp_tot j hj),
          Option.getD_some]
        exact hP
      · rintro ⟨i, hi, hP⟩
        obtain ⟨j, hj, hpj⟩ := hp_surj i hi
        subst hpj
        refine ⟨j, hj, ?_⟩
        rw [hfr_get j hj, hbk_get j hj]
        rw [gf (p j) (hp_tot j hj), gb (p j) (by rw [← hbn]; exact hp_tot j hj)] at hP
        exact hP
    have hforb : ∀ x : Std.I64,
        ((∃ j < n, fronts'.val[j]! = x ∧ backs'.val[j]! = x) ↔
          (∃ i < n, fronts.val[i]! = x ∧ backs.val[i]! = x)) := by
      intro x
      constructor
      · rintro ⟨j, hj, hP⟩
        rw [hfr_get j hj, hbk_get j hj] at hP
        refine ⟨p j, hp_tot j hj, ?_⟩
        rw [List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (show p j < fronts.val.length by rw [← hn]; exact hp_tot j hj),
          Option.getD_some,
          List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (show p j < backs.val.length by rw [← hbn]; exact hp_tot j hj),
          Option.getD_some]
        exact hP
      · rintro ⟨i, hi, hP⟩
        obtain ⟨j, hj, hpj⟩ := hp_surj i hi
        subst hpj
        refine ⟨j, hj, ?_⟩
        rw [hfr_get j hj, hbk_get j hj]
        rw [gf (p j) (hp_tot j hj), gb (p j) (by rw [← hbn]; exact hp_tot j hj)] at hP
        exact hP
    -- The loop length as a Usize.
    have hNval : (Slice.len fronts).val = n := rfl
    have hNlt : (Slice.len fronts).val < 2 ^ System.Platform.numBits := by
      have h32 : 32 ≤ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> omega
      have hone : 1 ≤ 2 ^ System.Platform.numBits := Nat.one_le_two_pow
      have h2 : (2 : ℕ) ^ 32 ≤ 2 ^ System.Platform.numBits :=
        Nat.pow_le_pow_right (by norm_num) h32
      have h1000 : (1000 : ℕ) < 2 ^ 32 := by norm_num
      have hnlt_n : n < 2 ^ System.Platform.numBits := by omega
      rw [hNval]; exact hnlt_n
    -- Lengths of the reindexed lists.
    have hFlen : fronts'.val.length = n := by
      rw [hfr]
      show (reindex fronts.val p).length = n
      rw [reindex]
      have hlen : (List.filterMap (fun i => fronts.val[p i]?)
          (List.range fronts.val.length)).length = (List.range fronts.val.length).length := by
        refine List.filterMap_length_eq_length.mpr ?_
        intro a ha
        rw [List.mem_range] at ha
        have hpa : p a < fronts.val.length := hp_tot a ha
        rw [List.getElem?_eq_getElem hpa]
        rfl
      rw [hlen, List.length_range, ← hn]
    have hBlen : backs'.val.length = n := by
      rw [hbk]
      show (reindex backs.val p).length = n
      rw [reindex]
      have hlen : (List.filterMap (fun i => backs.val[p i]?)
          (List.range backs.val.length)).length = (List.range backs.val.length).length := by
        refine List.filterMap_length_eq_length.mpr ?_
        intro a ha
        rw [List.mem_range] at ha
        have hpa : p a < backs.val.length := by
          have := hp_tot a (by rw [hbn]; exact ha)
          rwa [hbn] at this
        rw [List.getElem?_eq_getElem hpa]
        rfl
      rw [hlen, List.length_range, ← hbn]
    -- Body equality for every starting value x.
    have hbody : ∀ x : Std.I64,
        Aegis.Flipgame.flipgame_loop0.body fronts backs (Slice.len fronts) x =
          Aegis.Flipgame.flipgame_loop0.body fronts' backs' (Slice.len fronts') x := by
      intro x
      have hN'val : (Slice.len fronts').val = fronts'.val.length := rfl
      have hN''val : (Slice.len fronts').val = backs'.val.length := by
        rw [hN'val, hFlen, hBlen]
      have hN'lt : (Slice.len fronts').val < 2 ^ System.Platform.numBits := by
        show fronts'.val.length < 2 ^ System.Platform.numBits
        rw [hFlen]; exact hNlt
      -- compute the inner loop start for both
      simp only [Aegis.Flipgame.flipgame_loop0.body]
      by_cases hx : x ≤ 2000#i64
      · rw [if_pos hx, if_pos hx]
        rw [Aegis.Flipgame.inner_start_eq fronts backs (Slice.len fronts) hNlt hNval (hNval.trans hbn) x]
        rw [Aegis.Flipgame.inner_start_eq fronts' backs' (Slice.len fronts') hN'lt hN'val hN''val x]
        have he1 : (∃ j < (Slice.len fronts).val,
              fronts.val[j]! = x ∨ backs.val[j]! = x) =
            (∃ j < (Slice.len fronts').val,
              fronts'.val[j]! = x ∨ backs'.val[j]! = x) := by
          rw [hNval, hN'val, hFlen]
          exact eq_iff_iff.mpr (happ x).symm
        have he2 : (∃ j < (Slice.len fronts).val,
                fronts.val[j]! = x ∧ backs.val[j]! = x) =
            (∃ j < (Slice.len fronts').val,
              fronts'.val[j]! = x ∧ backs'.val[j]! = x) := by
          rw [hNval, hN'val, hFlen]
          exact eq_iff_iff.mpr (hforb x).symm
        simp only [he1, he2]
      · rw [if_neg hx, if_neg hx]
    -- The outer loops agree since their bodies agree.
    have hloop : Aegis.Flipgame.flipgame_loop0 fronts backs (Slice.len fronts) =
        Aegis.Flipgame.flipgame_loop0 fronts' backs' (Slice.len fronts') := by
      have hfun : (fun x1 => Aegis.Flipgame.flipgame_loop0.body fronts backs (Slice.len fronts) x1) =
          (fun x1 => Aegis.Flipgame.flipgame_loop0.body fronts' backs' (Slice.len fronts') x1) :=
        funext hbody
      unfold Aegis.Flipgame.flipgame_loop0
      rw [hfun]
    have hfg : Aegis.Flipgame.flipgame fronts backs =
        Aegis.Flipgame.flipgame fronts' backs' := by
      simp only [Aegis.Flipgame.flipgame]
      rw [hloop]
    rw [hfg] at hr
    rw [hr] at hr'
    -- now `ok r = ok r'`
    have hrr : r = r' := Aegis.Flipgame.ok_inj hr'
    exact congrArg (·.val) hrr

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
