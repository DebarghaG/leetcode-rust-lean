import Aegis.Flipgame.Code.Funs

/-
Proof of `spec_4` (card-flipping-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Specs.FlipgameLoop

open Aegis.Flipgame
open Aeneas





/-- Value of the literal `1#i64`. -/
theorem val_one_i64 : (1#i64 : Aeneas.Std.I64).val = 1 := rfl
theorem val_2000_i64 : (2000#i64 : Aeneas.Std.I64).val = 2000 := rfl
theorem val_2001_i64 : (2001#i64 : Aeneas.Std.I64).val = 2001 := rfl

/-- One increment of a nonoverflowing `I64`, as a `Result`. -/
theorem add_one_i64_eq (x : Aeneas.Std.I64)
    (hb : -2 ^ (64 - 1) ≤ x.val + 1 ∧ x.val + 1 < 2 ^ (64 - 1)) :
    (x + 1#i64) = Aeneas.Std.Result.ok
      (Aeneas.Std.IScalar.ofIntCore (x.val + 1)
        (by simpa [val_one_i64] using hb)) := by
  show Aeneas.Std.IScalar.add x (1#i64) = _
  unfold Aeneas.Std.IScalar.add
  show Aeneas.Std.Result.ofOption (Aeneas.Std.IScalar.tryMkOpt _ (x.val + (1#i64).val)) _ = _
  have hbounds : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64
      (x.val + (1#i64).val) = true := by
    show decide (-2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) ≤ x.val + (1#i64).val ∧
      x.val + (1#i64).val < 2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1)) = true
    rw [val_one_i64]
    have : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
    rw [this]
    exact decide_eq_true_eq.mpr hb
  rw [Aeneas.Std.IScalar.tryMkOpt, dif_pos hbounds]
  rfl

-- probe: coercion value
/-- Value of adding one to a `Usize`, when the result does not overflow. -/
theorem usize_add_one_val (i : Aeneas.Std.Usize)
    (h : i.val + 1 < 2 ^ (Aeneas.Std.UScalarTy.Usize).numBits) :
    ∃ j : Aeneas.Std.Usize, (i + 1#usize) = Aeneas.Std.Result.ok j ∧ j.val = i.val + 1 := by
  refine ⟨Aeneas.Std.UScalar.ofNatCore (i.val + 1) h, ?_, rfl⟩
  show Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize (i.val + 1)
      = Aeneas.Std.Result.ok (Aeneas.Std.UScalar.ofNatCore (i.val + 1) h)
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize (i.val + 1) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    exact decide_eq_true_eq.mpr h
  rw [dif_pos hb]
  rfl

theorem listN_toList_length {α : Type*} {n : ℕ} (l : Aeneas.Data.ListN.ListN α n) :
    (Aeneas.Data.ListN.ListN.toList l).length = n := by
  induction l with
  | nil => rfl
  | cons h t ih =>
      have e : (Aeneas.Data.ListN.ListN.cons h t).toList = h :: t.toList := rfl
      rw [e, List.length_cons, ih]

/-- The length of the slice's underlying list equals its recorded length. -/
theorem slice_val_length {α : Type*} (v : Aeneas.Std.Slice α) :
    v.val.length = v.leng := by
  show (Aeneas.Data.ListN.ListN.toList v.list).length = v.leng
  exact listN_toList_length v.list

/-- `index_usize` returns the element when in bounds. -/
theorem index_usize_eq_of_lt {α : Type*} (v : Aeneas.Std.Slice α) (i : Aeneas.Std.Usize)
    (hi : i.val < v.leng) :
    v.index_usize i = Aeneas.Std.Result.ok
      (v.val[i.val]'(by rw [slice_val_length]; exact hi)) := by
  unfold Aeneas.Std.Slice.index_usize
  have hlt : i.val < v.val.length := by rw [slice_val_length]; exact hi
  have hget : v[i]? = (v.val)[i.val]? := rfl
  rw [hget]
  rw [List.getElem?_eq_getElem (l := v.val) (i := i.val) hlt]

/-- One step of the inner body when the index is in range. -/
theorem inner_body_step (fronts backs : Aeneas.Std.Slice Aeneas.Std.I64)
    (n : Aeneas.Std.Usize) (x : Aeneas.Std.I64) (appears forbidden : Bool) (i : Aeneas.Std.Usize)
    (hi : i.val < n.val) (hn : n.val ≤ 1000) (hf : i.val < fronts.val.length)
    (hb : i.val < backs.val.length) :
    ∃ j : Aeneas.Std.Usize, j.val = i.val + 1 ∧
      flipgame_loop0_loop0.body fronts backs n x appears forbidden i =
        Aeneas.Std.Result.ok
          (Aeneas.Std.ControlFlow.cont
            (appears || (decide ((fronts.val[i.val]'hf) = x) || decide ((backs.val[i.val]'hb) = x)),
             forbidden || (decide (((fronts.val[i.val]'hf) = x) ∧ ((backs.val[i.val]'hb) = x))),
             j)) := by
  have hlt : (i < n) = true := by
    have : (i < n) ↔ (i.val < n.val) := Aeneas.Std.UScalar.lt_equiv i n
    simp only [this, hi]
  have hflow : i.val + 1 < 2 ^ (Aeneas.Std.UScalarTy.Usize).numBits := by
    have hb : (Aeneas.Std.UScalarTy.Usize).numBits = System.Platform.numBits := by rfl
    rw [hb]
    have h32 : (32 : ℕ) ≤ System.Platform.numBits := System.Platform.le_numBits
    have hle : i.val + 1 ≤ 1000 := by omega
    calc i.val + 1 ≤ 1000 := hle
      _ < 2 ^ 32 := by norm_num
      _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32
  obtain ⟨j, hj, hjval⟩ := usize_add_one_val i hflow
  refine ⟨j, hjval, ?_⟩
  unfold flipgame_loop0_loop0.body
  rw [index_usize_eq_of_lt fronts i (by rw [slice_val_length] at hf; exact hf),
      index_usize_eq_of_lt backs i (by rw [slice_val_length] at hb; exact hb)]
  simp only [hlt, if_true]
  rw [hj]
  simp only [Aeneas.Std.bind_ok]
  split_ifs <;> simp_all

/-- Unfolding equation for `Aeneas.Std.loop`. -/
theorem loop_unfold' {α β : Type*}
    (body : α → Aeneas.Std.Result (Aeneas.Std.ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do
        let r ← body x
        match r with
          | Aeneas.Std.ControlFlow.cont x1 => Aeneas.Std.loop body x1
          | Aeneas.Std.ControlFlow.done x1 => Aeneas.Std.Result.ok x1) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- Characterization of the inner loop: if it terminates with accumulator pair `(a', f')`,
    then `a'` is either the initial `a` or some index in `[i, n)` has a front/back value `x`,
    and similarly for `f'`. -/
theorem inner_loop_char (fronts backs : Aeneas.Std.Slice Aeneas.Std.I64)
    (n : Aeneas.Std.Usize) (x : Aeneas.Std.I64)
    (hn : n.val ≤ 1000) (hfl : n.val ≤ fronts.val.length)
    (hbl : n.val ≤ backs.val.length) :
    ∀ (m : ℕ) (a f : Bool) (i : Aeneas.Std.Usize) (a' f' : Bool × Bool),
      n.val - i.val ≤ m →
      flipgame_loop0_loop0 fronts backs n x a f i =
        Aeneas.Std.Result.ok a' →
      (a'.1 = a ∨ ∃ k : Aeneas.Std.Usize, i.val ≤ k.val ∧ k.val < n.val ∧
          ((fronts.val[k.val]? = some x) ∨ (backs.val[k.val]? = some x))) := by
  intro m
  induction m with
  | zero =>
      intro a f i a' f' hm heq
      -- n.val - i.val ≤ 0 means i.val ≥ n.val, so the loop terminates immediately.
      have hge : n.val ≤ i.val := by omega
      have hlt : ¬ (i < n) := by
        have : (i < n) ↔ (i.val < n.val) := Aeneas.Std.UScalar.lt_equiv i n
        rw [this]; omega
      have hbody : flipgame_loop0_loop0.body fronts backs n x a f i
          = Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.done (a, f)) := by
        unfold flipgame_loop0_loop0.body
        rw [if_neg hlt]
      unfold flipgame_loop0_loop0 at heq
      rw [loop_unfold'] at heq
      -- the match on (a,f,i) reduces body, then bind_ok and the done match reduce
      simp only [hbody, Aeneas.Std.bind_ok] at heq
      have ha' : a' = (a, f) := by
        simpa [eq_comm] using heq
      left
      rw [ha']
  | succ m ih =>
      intro a f i a' f' hm heq
      by_cases hlt : i < n
      · -- in range: one step, then recurse
        have hiff : (i < n) ↔ (i.val < n.val) := Aeneas.Std.UScalar.lt_equiv i n
        have hin : i.val < n.val := hiff.mp hlt
        -- unfold one step of the loop
        unfold flipgame_loop0_loop0 at heq
        rw [loop_unfold'] at heq
        -- the body: use inner_body_step
        obtain ⟨j, hjval, hbody⟩ := inner_body_step fronts backs n x a f i hin hn
          (by omega) (by omega)
        -- the match on (a,f,i) reduces definitionally; combine with hbody.
        set ap1 : Bool := a || (decide ((fronts.val[i.val]'(by omega)) = x) ||
            decide ((backs.val[i.val]'(by omega)) = x)) with hap1
        set fb1 : Bool := f || decide (((fronts.val[i.val]'(by omega)) = x) ∧
            ((backs.val[i.val]'(by omega)) = x)) with hfb1
        simp only [hbody, Aeneas.Std.bind_ok] at heq
        -- heq : loop (...) (ap1, fb1, j) = ok a'
        -- apply IH at j
        have hmeasure : n.val - j.val ≤ m := by omega
        have hrec := ih ap1 fb1 j a' f' hmeasure heq
        rcases hrec with hcase | ⟨k, hk1, hk2, hk3⟩
        · -- a'.1 = ap1
          rw [hcase]
          by_cases ha : a = true
          · left; subst ha; simp [hap1]
          · -- a = false; ap1 = decide(front) || decide(back)
            by_cases hfront : (fronts.val[i.val]'(by omega)) = x
            · right
              refine ⟨i, le_refl _, hin, ?_⟩
              left
              rw [List.getElem?_eq_getElem (l := fronts.val) (i := i.val) (by omega)]
              simpa [hap1, ha] using hfront
            · by_cases hback : (backs.val[i.val]'(by omega)) = x
              · right
                refine ⟨i, le_refl _, hin, ?_⟩
                right
                rw [List.getElem?_eq_getElem (l := backs.val) (i := i.val) (by omega)]
                simpa [hap1, ha] using hback
              · left
                simp [hap1, ha, hfront, hback]
        · -- found index k in [j, n) ⊆ [i, n)
          right
          exact ⟨k, by omega, hk2, hk3⟩
      · -- out of range: terminates immediately
        have hge : n.val ≤ i.val := by
          have hiff : (i < n) ↔ (i.val < n.val) := Aeneas.Std.UScalar.lt_equiv i n
          rw [hiff] at hlt; omega
        have hbody : flipgame_loop0_loop0.body fronts backs n x a f i
            = Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.done (a, f)) := by
          unfold flipgame_loop0_loop0.body
          rw [if_neg hlt]
        unfold flipgame_loop0_loop0 at heq
        rw [loop_unfold'] at heq
        simp only [hbody, Aeneas.Std.bind_ok] at heq
        have ha' : a' = (a, f) := by simpa [eq_comm] using heq
        left
        rw [ha']

/-- The inner loop always terminates (returns `ok a'` for some `a'`). -/
theorem inner_loop_terminates (fronts backs : Aeneas.Std.Slice Aeneas.Std.I64)
    (n : Aeneas.Std.Usize) (x : Aeneas.Std.I64)
    (hn : n.val ≤ 1000) (hfl : n.val ≤ fronts.val.length)
    (hbl : n.val ≤ backs.val.length) :
    ∀ (m : ℕ) (a f : Bool) (i : Aeneas.Std.Usize),
      n.val - i.val ≤ m →
      ∃ a' : Bool × Bool,
        flipgame_loop0_loop0 fronts backs n x a f i = Aeneas.Std.Result.ok a' := by
  intro m
  induction m with
  | zero =>
      intro a f i hm
      have hge : n.val ≤ i.val := by omega
      have hlt : ¬ (i < n) := by
        have : (i < n) ↔ (i.val < n.val) := Aeneas.Std.UScalar.lt_equiv i n
        rw [this]; omega
      have hbody : flipgame_loop0_loop0.body fronts backs n x a f i
          = Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.done (a, f)) := by
        unfold flipgame_loop0_loop0.body
        rw [if_neg hlt]
      refine ⟨(a, f), ?_⟩
      unfold flipgame_loop0_loop0
      rw [loop_unfold']
      simp only [hbody, Aeneas.Std.bind_ok]
  | succ m ih =>
      intro a f i hm
      by_cases hlt : i < n
      · have hiff : (i < n) ↔ (i.val < n.val) := Aeneas.Std.UScalar.lt_equiv i n
        have hin : i.val < n.val := hiff.mp hlt
        unfold flipgame_loop0_loop0 at *
        rw [loop_unfold']
        obtain ⟨j, hjval, hbody⟩ := inner_body_step fronts backs n x a f i hin hn
          (by omega) (by omega)
        set ap1 : Bool := a || (decide ((fronts.val[i.val]'(by omega)) = x) ||
            decide ((backs.val[i.val]'(by omega)) = x)) with hap1
        set fb1 : Bool := f || decide (((fronts.val[i.val]'(by omega)) = x) ∧
            ((backs.val[i.val]'(by omega)) = x)) with hfb1
        simp only [hbody, Aeneas.Std.bind_ok]
        -- now goal: ∃ a', loop (...) (ap1, fb1, j) = ok a'
        have hmeasure : n.val - j.val ≤ m := by omega
        exact ih ap1 fb1 j hmeasure
      · have hge : n.val ≤ i.val := by
          have hiff : (i < n) ↔ (i.val < n.val) := Aeneas.Std.UScalar.lt_equiv i n
          rw [hiff] at hlt; omega
        have hbody : flipgame_loop0_loop0.body fronts backs n x a f i
            = Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.done (a, f)) := by
          unfold flipgame_loop0_loop0.body
          rw [if_neg hlt]
        refine ⟨(a, f), ?_⟩
        unfold flipgame_loop0_loop0
        rw [loop_unfold']
        simp only [hbody, Aeneas.Std.bind_ok]

/-- One step of the outer body when `x1 ≤ 2000`. -/
theorem outer_body_step_inrange (fronts backs : Aeneas.Std.Slice Aeneas.Std.I64)
    (n : Aeneas.Std.Usize) (x1 : Aeneas.Std.I64) (hle : x1 ≤ 2000#i64) :
    flipgame_loop0.body fronts backs n x1 =
      (do
        let (appears, forbidden) ←
          flipgame_loop0_loop0 fronts backs n x1 false false 0#usize
        if appears
        then if forbidden
             then (x1 + 1#i64) >>= fun y => Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.cont y)
             else Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.done x1)
        else (x1 + 1#i64) >>= fun y => Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.cont y)) := by
  unfold flipgame_loop0.body
  rw [if_pos hle]
  rfl

/-- One step of the outer body when `x1 ≤ 2000`, expressed via the value returned by the
    inner loop. -/
theorem outer_body_step_inrange_val (fronts backs : Aeneas.Std.Slice Aeneas.Std.I64)
    (n : Aeneas.Std.Usize) (x1 : Aeneas.Std.I64) (hle : x1 ≤ 2000#i64)
    (ap fb : Bool)
    (hinner : flipgame_loop0_loop0 fronts backs n x1 false false 0#usize
        = Aeneas.Std.Result.ok (ap, fb)) :
    flipgame_loop0.body fronts backs n x1 =
      (if ap
       then if fb
            then (x1 + 1#i64) >>= fun y => Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.cont y)
            else Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.done x1)
       else (x1 + 1#i64) >>= fun y => Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.cont y)) := by
  have h := outer_body_step_inrange fronts backs n x1 hle
  rw [hinner, Aeneas.Std.bind_ok] at h
  exact h

/-- Characterization of the outer loop: if it terminates with result `r ≠ 0`, then some index
    in `[0, n)` has front or back value equal to `r`. -/
theorem outer_char (fronts backs : Aeneas.Std.Slice Aeneas.Std.I64)
    (n : Aeneas.Std.Usize) (hn : n.val ≤ 1000) (hfl : n.val ≤ fronts.val.length)
    (hbl : n.val ≤ backs.val.length) :
    ∀ (m : ℕ) (x1 : Aeneas.Std.I64) (r : Aeneas.Std.I64),
      (0 : ℤ) ≤ x1.val →
      (2001 - x1.val).toNat ≤ m →
      flipgame_loop0 fronts backs n x1 = Aeneas.Std.Result.ok r →
      r ≠ 0#i64 →
      ∃ k : Aeneas.Std.Usize, k.val < n.val ∧
        ((fronts.val[k.val]? = some r) ∨ (backs.val[k.val]? = some r)) := by
  intro m
  induction m with
  | zero =>
      intro x1 r hpos hm heq hr
      -- measure zero means x1.val ≥ 2001; the body returns done 0, contradicting r ≠ 0.
      have hx1 : (2001 : ℤ) ≤ x1.val := by
        have hz : (2001 - x1.val).toNat = 0 := Nat.le_zero.mp hm
        omega
      -- x1 > 2000, so the body takes the else branch
      have hnotle : ¬ (x1 ≤ 2000#i64) := by
        rw [Aeneas.Std.IScalar.le_equiv, val_2000_i64]; omega
      have hbody : flipgame_loop0.body fronts backs n x1
          = Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.done (0#i64)) := by
        unfold flipgame_loop0.body
        rw [if_neg hnotle]
      unfold flipgame_loop0 at heq
      rw [loop_unfold'] at heq
      simp only [hbody, Aeneas.Std.bind_ok] at heq
      have : r = 0#i64 := by simpa [eq_comm] using heq
      exact absurd this hr
  | succ m ih =>
      intro x1 r hpos hm heq hr
      -- x1 must be ≤ 2000 (else done 0 like the zero case)
      by_cases hle : x1 ≤ 2000#i64
      · -- in range: unfold the outer body
        have hval_le : x1.val ≤ 2000 := by
          rw [Aeneas.Std.IScalar.le_equiv, val_2000_i64] at hle; exact hle
        -- unfold one step of the outer loop
        unfold flipgame_loop0 at heq
        rw [loop_unfold'] at heq
        -- compute the body: outer if is true (x1 ≤ 2000)
        -- (body rewrite moved below, after obtaining the inner-loop value)
        -- facts about the scalar value x1.val + 1
        have hbnd : -2 ^ (64 - 1) ≤ x1.val + 1 ∧ x1.val + 1 < 2 ^ (64 - 1) := by
          have h1 : (2 : ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
          constructor <;> omega
        -- the scalar y that results from incrementing x1
        set y : Aeneas.Std.I64 := Aeneas.Std.IScalar.ofIntCore (x1.val + 1)
          (by simpa [val_one_i64] using hbnd) with hy_def
        have hyval : y.val = x1.val + 1 := Aeneas.Std.IScalar.ofInt_val_eq _
        have hadd_eq : x1 + 1#i64 = Aeneas.Std.Result.ok y := by
          rw [add_one_i64_eq x1 hbnd]
        -- recursion hypothesis for the scalar y
        have hrec : ∀ (r : Aeneas.Std.I64),
            flipgame_loop0 fronts backs n y = Aeneas.Std.Result.ok r →
            r ≠ 0#i64 →
            ∃ k : Aeneas.Std.Usize, k.val < n.val ∧
              ((fronts.val[k.val]? = some r) ∨ (backs.val[k.val]? = some r)) := by
          intro r hr' hr0
          apply ih y r
          · rw [hyval]; omega
          · rw [hyval]
            omega
          · exact hr'
          · exact hr0
        -- the inner loop terminates
        obtain ⟨a', hin_eq⟩ :=
          inner_loop_terminates fronts backs n x1 hn hfl hbl
            n.val false false 0#usize (by show n.val - (0#usize).val ≤ n.val; rfl)
        obtain ⟨appears, forbidden⟩ := a'
        -- characterize the inner loop
        have hchar := inner_loop_char fronts backs n x1 hn hfl hbl
          n.val false false 0#usize (appears, forbidden) (false, false)
          (by show n.val - (0#usize).val ≤ n.val; rfl) hin_eq
        -- rewrite the body using the clean inner-loop value
        rw [outer_body_step_inrange_val fronts backs n x1 hle appears forbidden hin_eq] at heq
        rw [hadd_eq] at heq
        cases appears with
        | false =>
            rw [if_neg (by decide : ¬ (false = true))] at heq
            simp only [bind, Aeneas.Std.bind_ok] at heq
            exact hrec r heq hr
        | true =>
            rw [if_pos rfl] at heq
            cases forbidden with
            | false =>
                rw [if_neg (by decide : ¬ (false = true))] at heq
                simp only [bind, Aeneas.Std.bind_ok] at heq
                have hr1 : r = x1 := by simpa using heq.symm
                rcases hchar with hleft | ⟨k, hk1, hk2, hk3⟩
                · exact absurd hleft (by decide)
                · refine ⟨k, hk2, ?_⟩
                  rw [hr1]
                  exact hk3
            | true =>
                rw [if_pos rfl] at heq
                simp only [bind, Aeneas.Std.bind_ok] at heq
                exact hrec r heq hr
      · -- x1 > 2000: body returns done 0, contradiction
        have hbody : flipgame_loop0.body fronts backs n x1
            = Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.done (0#i64)) := by
          unfold flipgame_loop0.body
          rw [if_neg hle]
        unfold flipgame_loop0 at heq
        rw [loop_unfold'] at heq
        simp only [hbody, Aeneas.Std.bind_ok] at heq
        have : r = 0#i64 := by simpa [eq_comm] using heq
        exact absurd this hr

end -- Specs.FlipgameLoop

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
    intro r heq hr
    open Aegis.Flipgame in
    set n : Aeneas.Std.Usize := Slice.len fronts with hn_def
    -- n.val equals the underlying list length
    have hnval : n.val = fronts.val.length := rfl
    have hfl : n.val ≤ fronts.val.length := le_of_eq hnval
    have hbl : n.val ≤ backs.val.length := by
      rw [hnval, hl]
    have hn : n.val ≤ 1000 := hn2
    -- unfold flipgame
    have heq' : Aegis.Flipgame.flipgame_loop0 fronts backs n (1#i64) = ok r := heq
    have hpos : (0 : ℤ) ≤ (1#i64 : Aeneas.Std.I64).val := by norm_num
    have hm : (2001 - (1#i64 : Aeneas.Std.I64).val).toNat ≤ 2000 := by
      rw [val_one_i64]; decide
    have hr' : r ≠ 0#i64 := fun h => hr (by rw [h]; rfl)
    obtain ⟨k, hk1, hk2⟩ :=
      outer_char fronts backs n hn hfl hbl 2000 (1#i64) r hpos hm heq' hr'
    -- bridge to Appears
    refine ⟨k.val, ?_⟩
    rcases hk2 with hfront | hback
    · left
      rw [vals, List.getElem?_map, hfront]
      rfl
    · right
      rw [vals, List.getElem?_map, hback]
      rfl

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
