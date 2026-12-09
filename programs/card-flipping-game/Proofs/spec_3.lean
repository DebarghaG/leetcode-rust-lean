import Aegis.Flipgame.Code.Funs

/-
Proof of `spec_3` (card-flipping-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.Flipgame.flipgame`

LeetCode problem `card-flipping-game`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

/-- In-bounds indexing into a slice succeeds in the Result monad. -/
theorem index_usize_ok (s : Slice Std.I64) (i : Std.Usize)
    (h : i.val < s.val.length) : ∃ v : Std.I64, Slice.index_usize s i = ok v := by
  refine ⟨s[i], ?_⟩
  unfold Aeneas.Std.Slice.index_usize
  have hs : s[i]? = some s[i] := by
    show s.val[i.val]? = some s.val[i.val]
    exact getElem?_pos s.val i.val h
  rw [hs]

theorem succ_usize_val (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ w : Std.Usize, (i + 1#usize : Result Std.Usize) = ok w ∧ w.val = i.val + 1 := by
  refine ⟨⟨i.val + 1, h⟩, ?_, rfl⟩
  show UScalar.add i (1#usize) = ok ⟨i.val + 1, h⟩
  unfold UScalar.add UScalar.tryMk
  simp only [UScalar.tryMkOpt, UScalar.ofNatCore, UScalar.check_bounds]
  rw [dif_pos (by simp only [decide_eq_true_eq]; exact h)]
  rfl

/-- Incrementing a 64-bit integer in the Result monad succeeds and adds one. -/
theorem succ_i64_val (x : Std.I64) (h1 : -2 ^ 63 ≤ x.val + 1) (h2 : x.val + 1 < 2 ^ 63) :
    ∃ w : Std.I64, (x + 1#i64 : Result Std.I64) = ok w ∧ w.val = x.val + 1 := by
  refine ⟨IScalar.ofIntCore (x.val + 1) ?_, ?_, ?_⟩
  · show -2 ^ ((IScalarTy.I64).numBits - 1) ≤ x.val + 1 ∧ x.val + 1 < (2 : Int) ^ ((IScalarTy.I64).numBits - 1)
    have hb : (IScalarTy.I64).numBits = 64 := by decide
    rw [hb]; exact ⟨h1, h2⟩
  · show IScalar.add x (1#i64) = ok _
    unfold IScalar.add IScalar.tryMk
    simp only [IScalar.tryMkOpt]
    have hbnd : IScalar.check_bounds IScalarTy.I64 (x.val + ((1#i64 : Std.I64).val)) = true := by
      show decide (-2 ^ ((IScalarTy.I64).numBits - 1) ≤ x.val + ((1#i64 : Std.I64).val) ∧
        x.val + ((1#i64 : Std.I64).val) < 2 ^ ((IScalarTy.I64).numBits - 1)) = true
      have hb : (IScalarTy.I64).numBits = 64 := by decide
      have hone : ((1#i64 : Std.I64)).val = 1 := rfl
      rw [hb, hone]
      simp only [decide_eq_true_eq]
      exact ⟨h1, h2⟩
    rw [dif_pos hbnd]
    rfl
  · exact IScalar.ofInt_val_eq _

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

  -- Unfolding of the outer loop to its fixpoint form.
  theorem flipgame_loop0_eq_def (fronts backs : Slice Std.I64) (n : Std.Usize) (x : Std.I64) :
      Aegis.Flipgame.flipgame_loop0 fronts backs n x =
        loop (fun x1 => Aegis.Flipgame.flipgame_loop0.body fronts backs n x1) x := by
    exact Aegis.Flipgame.flipgame_loop0.eq_def fronts backs n x

  theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
      loop body x =
        (do
          let r ← body x
          match r with
            | ControlFlow.cont y => loop body y
            | ControlFlow.done y => ok y) := by
    conv_lhs => rw [Aeneas.Std.loop]
    rfl

  -- Inner loop one-step unfolding (stated on the triple state).
  theorem flipgame_loop0_loop0_step (fronts backs : Slice Std.I64) (n : Std.Usize)
      (x : Std.I64) (appears forbidden : Bool) (i : Std.Usize) :
      Aegis.Flipgame.flipgame_loop0_loop0 fronts backs n x appears forbidden i =
        (do
          let r ←
            match (appears, forbidden, i) with
              | (appears1, forbidden1, i1) =>
                Aegis.Flipgame.flipgame_loop0_loop0.body fronts backs n x appears1 forbidden1 i1
          match r with
            | ControlFlow.cont s' =>
                loop (fun (appears1, forbidden1, i1) =>
                    Aegis.Flipgame.flipgame_loop0_loop0.body fronts backs n x appears1 forbidden1 i1) s'
            | ControlFlow.done s' => ok s') := by
    conv_lhs => rw [Aegis.Flipgame.flipgame_loop0_loop0.eq_def, Aeneas.Std.loop]
    congr 1
    funext r
    cases r <;> rfl

  -- Inner loop terminates: for `i ≤ n` there is some result pair.
  theorem flipgame_loop0_loop0_terminates (fronts backs : Slice Std.I64) (n : Std.Usize)
      (hn : n.val = fronts.val.length) (hlen : fronts.val.length = backs.val.length)
      (x : Std.I64) :
      ∀ (k : Nat) (appears forbidden : Bool) (i : Std.Usize),
        n.val - i.val ≤ k →
        ∃ v : Bool × Bool,
          Aegis.Flipgame.flipgame_loop0_loop0 fronts backs n x appears forbidden i = ok v := by
    intro k
    induction k with
    | zero =>
      intro appears forbidden i hle
      -- i.val ≥ n.val, so i < n is false; body returns done immediately.
      have hge : n.val ≤ i.val := by omega
      refine ⟨(appears, forbidden), ?_⟩
      have hin : ¬ (i < n) := by
        show ¬ (i.val < n.val); omega
      rw [flipgame_loop0_loop0_step]
      simp only [Aegis.Flipgame.flipgame_loop0_loop0.body, if_neg hin]
      simp
    | succ k ih =>
      intro appears forbidden i hle
      by_cases hin : i < n
      · -- body returns cont (appears, forbidden, i+1); recurse on i+1.
        have hin' : i.val < n.val := hin
        have hfront : i.val < fronts.val.length := by rw [← hn]; exact hin'
        have hback : i.val < backs.val.length := by rw [← hlen, ← hn]; exact hin'
        obtain ⟨v1, hv1⟩ := index_usize_ok fronts i hfront
        obtain ⟨v2, hv2⟩ := index_usize_ok backs i hback
        -- The body reduces to ok (cont (a1, f1, j)) for some booleans and some
        -- index `j` whose value is `i.val + 1`.
        have hbound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have := UScalar.hmax n
          omega
        obtain ⟨j, hjadd, hj⟩ := succ_usize_val i hbound
        have hbody : ∃ a1 f1 : Bool,
            Aegis.Flipgame.flipgame_loop0_loop0.body fronts backs n x appears
              forbidden i = ok (ControlFlow.cont (a1, f1, j)) := by
          unfold Aegis.Flipgame.flipgame_loop0_loop0.body
          rw [hv1, if_pos hin]
          simp only [bind_ok]
          by_cases hx : v1 = x
          · simp only [hx, if_true]
            rw [hv2]
            simp only [bind_ok]
            by_cases hx2 : v2 = x
            · simp only [hx2, if_true]
              exact ⟨true, true, by rw [hjadd]; simp⟩
            · simp only [hx2, if_false]
              exact ⟨true, forbidden, by rw [hjadd]; simp⟩
          · simp only [hx, if_false]
            rw [hv2]
            simp only [bind_ok]
            by_cases hx2 : v2 = x
            · simp only [hx2, if_true]
              exact ⟨true, forbidden, by rw [hjadd]; simp⟩
            · simp only [hx2, if_false]
              exact ⟨appears, forbidden, by rw [hjadd]; simp⟩
        obtain ⟨a1, f1, hb⟩ := hbody
        rw [flipgame_loop0_loop0_step]
        obtain ⟨v, hv⟩ := ih a1 f1 j (by omega)
        refine ⟨v, ?_⟩
        show (do
            let r ← Aegis.Flipgame.flipgame_loop0_loop0.body fronts backs n x appears forbidden i
            match r with
              | ControlFlow.cont s' =>
                  loop
                    (fun (appears1, forbidden1, i1) =>
                      Aegis.Flipgame.flipgame_loop0_loop0.body fronts backs n x appears1 forbidden1 i1)
                    s'
              | ControlFlow.done s' => ok s') = ok v
        rw [hb]
        simp only [bind_ok]
        exact hv
      · -- i ≥ n: same as base case.
        refine ⟨(appears, forbidden), ?_⟩
        rw [flipgame_loop0_loop0_step]
        simp only [Aegis.Flipgame.flipgame_loop0_loop0.body, if_neg hin]
        simp

  -- Range invariant: starting from `x ≥ 1`, the result is either 0 or lies in `[x, 2000]`.
  theorem flipgame_loop0_range (fronts backs : Slice Std.I64) (n : Std.Usize)
      (hn : n.val = fronts.val.length) (hlen : fronts.val.length = backs.val.length) :
      ∀ (k : Nat) (x : Std.I64), 1 ≤ x.val → 2001 - x.val ≤ k →
        ∀ r : Std.I64, Aegis.Flipgame.flipgame_loop0 fronts backs n x = ok r →
          r.val = 0 ∨ (x.val ≤ r.val ∧ r.val ≤ 2000) := by
    intro k
    induction k with
    | zero =>
      intro x hx hbound r hr
      -- x ≥ 2001, so the loop returns 0 immediately.
      have hxge : 2001 ≤ x.val := by
        have hb : (2001 : Int) - x.val ≤ ((0 : Nat) : Int) := hbound
        omega
      have hval2000 : ((2000#i64 : Std.I64)).val = 2000 := by decide
      have hx2000 : ¬ (x ≤ (2000#i64)) := by
        intro h
        have hle : x.val ≤ ((2000#i64 : Std.I64)).val := h
        rw [hval2000] at hle
        omega
      rw [flipgame_loop0_eq_def, loop_step] at hr
      simp only [Aegis.Flipgame.flipgame_loop0.body, if_neg hx2000, bind_ok,
        Result.ok.injEq] at hr
      left
      rw [← hr]; decide
    | succ k ih =>
      intro x hx hbound r hr
      rw [flipgame_loop0_eq_def, loop_step] at hr
      simp only [Aegis.Flipgame.flipgame_loop0.body] at hr
      by_cases hx2000 : x ≤ 2000#i64
      · rw [if_pos hx2000] at hr
        -- inner loop computes appears, forbidden
        obtain ⟨v, hinner⟩ :=
          AegisSpec.Flipgame.flipgame_loop0_loop0_terminates fronts backs n hn hlen x n.val
            false false 0#usize
            (by simp)
        obtain ⟨appears, forbidden⟩ := v
        -- Bound on `x.val`: since `x ≤ 2000`, we have `x.val ≤ 2000`.
        have hxv : x.val ≤ 2000 := by
          have h : x.val ≤ ((2000#i64 : Std.I64)).val := hx2000
          have h2000 : ((2000#i64 : Std.I64)).val = 2000 := by decide
          omega
        -- Rewrite the inner loop result into `hr`, then simplify the bind.
        rw [hinner] at hr
        -- case split on appears / forbidden
        rcases Bool.eq_false_or_eq_true appears with hap | hap <;>
          rcases Bool.eq_false_or_eq_true forbidden with hforb | hforb <;>
          subst hap <;> subst hforb
        · -- appears = true, forbidden = true: increment x, recurse.
          obtain ⟨w, hwadd, hwval⟩ := succ_i64_val x (by omega) (by omega)
          rw [hwadd] at hr
          simp at hr
          rcases ih w (by omega) (by omega) r hr with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨by omega, h2⟩
        · -- appears = true, forbidden = false: result is x.
          simp at hr
          have hxr : x = r := Result.ok.injEq ▸ hr
          subst hxr
          exact Or.inr ⟨le_refl _, hxv⟩
        · -- appears = false, forbidden = true: increment x, recurse.
          obtain ⟨w, hwadd, hwval⟩ := succ_i64_val x (by omega) (by omega)
          rw [hwadd] at hr
          simp at hr
          rcases ih w (by omega) (by omega) r hr with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨by omega, h2⟩
        · -- appears = false, forbidden = false: increment x, recurse.
          obtain ⟨w, hwadd, hwval⟩ := succ_i64_val x (by omega) (by omega)
          rw [hwadd] at hr
          simp at hr
          rcases ih w (by omega) (by omega) r hr with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨by omega, h2⟩
      · rw [if_neg hx2000] at hr
        -- returns done 0
        simp only [bind_ok, Result.ok.injEq] at hr
        left
        rw [← hr]; decide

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
    intro r hr0
    have hlen : (Slice.len fronts).val = fronts.val.length := rfl
    have hrange :=
      AegisSpec.Flipgame.flipgame_loop0_range fronts backs (Slice.len fronts) hlen hl
        2001 (1#i64) (by decide) (by decide) r hr0
    rcases hrange with h | ⟨h1, h2⟩
    · rw [h]
      exact ⟨by norm_num, by norm_num⟩
    · have hpos : (0 : Int) ≤ r.val := by
        have h1' : ((1#i64 : Std.I64)).val ≤ r.val := h1
        have h1v : ((1#i64 : Std.I64)).val = 1 := rfl
        omega
      exact ⟨hpos, h2⟩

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
