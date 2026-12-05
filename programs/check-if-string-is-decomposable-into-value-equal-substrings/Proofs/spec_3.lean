import Aegis.IsDecomposable.Code.Funs

/-
Proof of `spec_3` (check-if-string-is-decomposable-into-value-equal-substrings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsDecomposable.Dev.Helpers

/-!
Helper lemmas for reasoning about `Aegis.IsDecomposable.is_decomposable`.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.IsDecomposable.Dev

/-- Unfolding equation for `Aeneas.Std.loop`. -/
theorem loop_unfold {α β : Type}
    (body : α → Aeneas.Std.Result (Aeneas.Std.ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x
          match r with
            | Aeneas.Std.ControlFlow.cont y => Aeneas.Std.loop body y
            | Aeneas.Std.ControlFlow.done y => Aeneas.Std.Result.ok y) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- `index_usize` returns `ok` of the byte when the index is in range. -/
theorem index_usize_eq (s : Slice Std.U8) (i : Std.Usize) (hi : i.val < s.val.length) :
    s.index_usize i = ok (s.val[i]'hi) := by
  unfold Aeneas.Std.Slice.index_usize
  have h1 : s[i]? = s.val[i.val]? := rfl
  rw [h1, List.getElem?_eq_getElem hi]
  rfl

-- probe: val of ofNatCore and ofNat
open Aeneas in
example (x : ℕ) (h : x < 2 ^ (Std.UScalarTy.Usize).numBits) :
    (Aeneas.Std.UScalar.ofNatCore x h).val = x := by
  unfold Aeneas.Std.UScalar.ofNatCore Aeneas.Std.UScalar.val
  rfl

open Aeneas in
example (u : Std.Usize) : u.val < 2 ^ (Std.UScalarTy.Usize).numBits := by
  exact?

/-- `(1#usize).val = 1`. -/
theorem one_usize_val : (1#usize : Std.Usize).val = 1 := by
  rfl

/-- `(2#usize).val = 2`. -/
theorem two_usize_val : (2#usize : Std.Usize).val = 2 := by
  rfl



/-- The number of bits of `Usize` is at least 32. -/
theorem usize_numBits_ge : 32 ≤ (Std.UScalarTy.Usize).numBits := by
  show 32 ≤ System.Platform.numBits
  exact System.Platform.le_numBits

/-- Adding `1` to a `Usize` whose value is small succeeds in bounds. -/
theorem add_one_in_bounds (u : Std.Usize) (h : u.val ≤ 1000) :
    (u + 1#usize) =
      ok (Aeneas.Std.UScalar.ofNatCore (u.val + 1)
        (by
          have hb : u.val + 1 < 2 ^ (Std.UScalarTy.Usize).numBits := by
            calc u.val + 1 ≤ 1001 := by omega
              _ < 2 ^ 32 := by norm_num
              _ ≤ 2 ^ (Std.UScalarTy.Usize).numBits := Nat.pow_le_pow_right (by norm_num)
                  usize_numBits_ge
          exact hb)) := by
  show Aeneas.Std.UScalar.add u (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.check_bounds
  have hone : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
  have hbound : decide (((u : ℕ) + ((1#usize : Std.Usize) : ℕ)) <
      2 ^ (Std.UScalarTy.Usize).numBits) = true := by
    rw [decide_eq_true_eq]
    rw [hone]
    calc (u : ℕ) + 1 ≤ 1001 := by omega
      _ < 2 ^ 32 := by norm_num
      _ ≤ 2 ^ (Std.UScalarTy.Usize).numBits := Nat.pow_le_pow_right (by norm_num)
          usize_numBits_ge
  rw [dif_pos hbound]
  rfl

/-- One-step unfolding equation for the inner loop. -/
theorem inner_loop_step (s : Slice Std.U8) (n i j : Std.Usize) :
    is_decomposable_loop0_loop0 s n i j =
      (do let r ← is_decomposable_loop0_loop0.body s n i j
          match r with
            | Aeneas.Std.ControlFlow.cont y =>
                Aeneas.Std.loop (fun j1 => is_decomposable_loop0_loop0.body s n i j1) y
            | Aeneas.Std.ControlFlow.done y => ok y) := by
  rw [is_decomposable_loop0_loop0, loop_unfold]
  congr 1
  funext r
  cases r <;> rfl

/-- Inner loop characterization: starting from `j ≤ n`, it terminates at some
    `j1` with `j ≤ j1 ≤ n`. -/
theorem inner_loop_spec (s : Slice Std.U8) (n i j : Std.Usize)
    (hn : n.val = s.val.length) (hi : i.val < s.val.length) (hn1000 : n.val ≤ 1000)
    (hj : j.val ≤ n.val) :
    ∃ j1 : Std.Usize, j ≤ j1 ∧ j1.val ≤ n.val ∧
      is_decomposable_loop0_loop0 s n i j = ok j1 := by
  -- strong induction on n - j
  have key : ∀ d : ℕ, ∀ j : Std.Usize, j.val ≤ n.val → n.val - j.val ≤ d →
      ∃ j1 : Std.Usize, j ≤ j1 ∧ j1.val ≤ n.val ∧
        is_decomposable_loop0_loop0 s n i j = ok j1 := by
    intro d
    induction d with
    | zero =>
        intro j hj hd
        have heq : j.val = n.val := by omega
        refine ⟨j, le_refl _, heq.le, ?_⟩
        -- loop returns done j since j not < n
        rw [inner_loop_step]
        simp only [is_decomposable_loop0_loop0.body]
        have hn : ¬ j < n := by
          rw [UScalar.lt_equiv]; omega
        rw [if_neg hn]
        simp
    | succ d ih =>
        intro j hj hd
        by_cases hjn : j.val < n.val
        · -- inner loop runs one step
          have hjlt : j < n := by rw [UScalar.lt_equiv]; exact hjn
          have hjlen : j.val < s.val.length := by rw [← hn]; exact hjn
          by_cases heq : s.val[j]'hjlen = s.val[i]'hi
          · -- bytes equal: continue at the successor value `w` with w.val = j.val + 1
            have hj1000 : j.val ≤ 1000 := le_trans hj hn1000
            have hw : (j + 1#usize) = ok (Aeneas.Std.UScalar.ofNatCore (j.val + 1)
                (by
                  have hb : j.val + 1 < 2 ^ (Std.UScalarTy.Usize).numBits := by
                    calc j.val + 1 ≤ 1001 := by omega
                      _ < 2 ^ 32 := by norm_num
                      _ ≤ 2 ^ (Std.UScalarTy.Usize).numBits :=
                          Nat.pow_le_pow_right (by norm_num) usize_numBits_ge
                  exact hb)) := add_one_in_bounds j hj1000
            set w : Std.Usize := Aeneas.Std.UScalar.ofNatCore (j.val + 1)
              (by
                have hb : j.val + 1 < 2 ^ (Std.UScalarTy.Usize).numBits := by
                  calc j.val + 1 ≤ 1001 := by omega
                    _ < 2 ^ 32 := by norm_num
                    _ ≤ 2 ^ (Std.UScalarTy.Usize).numBits :=
                        Nat.pow_le_pow_right (by norm_num) usize_numBits_ge
                exact hb) with hwdef
            have hwval : w.val = j.val + 1 := rfl
            -- one-step unfolding of the inner loop at `j`: continues at `w`
            have hstep : is_decomposable_loop0_loop0 s n i j =
                is_decomposable_loop0_loop0 s n i w := by
              rw [inner_loop_step]
              conv_lhs =>
                rw [is_decomposable_loop0_loop0.body]
                simp only [if_pos hjlt, index_usize_eq s j hjlen, index_usize_eq s i hi,
                  bind_ok, if_pos heq, hw]
              rfl
            -- the successor value is in range
            have hwn : w.val ≤ n.val := by rw [hwval]; omega
            obtain ⟨j1, hj1le, hj1n, hj1eq⟩ := ih w hwn (by rw [hwval]; omega)
            have hjj1 : j ≤ w := by
              rw [UScalar.le_equiv, hwval]; omega
            refine ⟨j1, hjj1.trans hj1le, hj1n, ?_⟩
            -- is_decomposable_loop0_loop0 s n i j = ok j1
            rw [hstep, hj1eq]
          · -- bytes differ: done at j
            refine ⟨j, le_refl _, hj, ?_⟩
            rw [inner_loop_step]
            conv_lhs =>
              rw [is_decomposable_loop0_loop0.body]
              simp only [if_pos hjlt, index_usize_eq s j hjlen, index_usize_eq s i hi,
                bind_ok, if_neg heq]
        · -- j = n, terminates immediately
          have heq : j.val = n.val := by omega
          refine ⟨j, le_refl _, heq.le, ?_⟩
          rw [inner_loop_step]
          simp only [is_decomposable_loop0_loop0.body]
          have hn : ¬ j < n := by rw [UScalar.lt_equiv]; omega
          rw [if_neg hn]
          simp
  exact key (n.val - j.val) j hj le_rfl

/-- One-step unfolding equation for the outer loop. -/
theorem outer_loop_step (s : Slice Std.U8) (n : Std.Usize)
    (have_two ok1 : Bool) (i : Std.Usize) :
    is_decomposable_loop0 s n have_two ok1 i =
      Aeneas.Std.loop
        (fun st => is_decomposable_loop0.body s n st.1 st.2.1 st.2.2)
        (have_two, ok1, i) := by
  rw [is_decomposable_loop0]

/-- Subtraction of `Usize` values in `Result` form. -/
theorem usize_sub_eq (a b : Std.Usize) :
    (a - b : Result (Std.UScalar Std.UScalarTy.Usize)) =
      Aeneas.Std.UScalar.sub a b := rfl

/-- `UScalar.add` computes addition on values. -/
theorem usize_add_eq (a b : Std.Usize) :
    (a + b : Result (Std.UScalar Std.UScalarTy.Usize)) =
      Aeneas.Std.UScalar.add a b := rfl

/-- The bound `a.val % b.val < 2 ^ numBits` holds automatically. -/
theorem mod_val_lt (a b : Std.Usize) :
    a.val % b.val < 2 ^ (Std.UScalarTy.Usize).numBits := by
  have hb : b.val < 2 ^ (Std.UScalarTy.Usize).numBits := UScalar.hmax b
  rcases Nat.eq_zero_or_pos b.val with hbz | hbpos
  · rw [hbz, Nat.mod_zero]; exact UScalar.hmax a
  · calc a.val % b.val < b.val := Nat.mod_lt _ hbpos
      _ < 2 ^ (Std.UScalarTy.Usize).numBits := hb

/-- Modulo of `Usize` values in `Result` form, when the divisor is nonzero. -/
theorem usize_mod_eq (a b : Std.Usize) (hb : b.val ≠ 0) :
    (a % b : Result (Std.UScalar Std.UScalarTy.Usize)) =
      ok (Aeneas.Std.UScalar.ofNatCore (a.val % b.val) (mod_val_lt a b)) := by
  show Aeneas.Std.UScalar.rem a b = _
  unfold Aeneas.Std.UScalar.rem
  have hne : ((b.val : ℕ) != 0) = true := by simp [hb]
  rw [hne]
  simp only [if_true]
  rfl

/-- Modulo of `Usize` values in `Result` form, when the divisor is nonzero. -/
theorem usize_mod_eq_val (a b : Std.Usize) (hb : b.val ≠ 0) :
    ∃ v : Std.Usize, (a % b : Result (Std.UScalar Std.UScalarTy.Usize)) = ok v ∧ v.val = a.val % b.val := by
  rw [usize_mod_eq a b hb]
  exact ⟨_, rfl, rfl⟩

/-- Subtraction of `Usize` values in `Result` form, when in bounds. -/
theorem usize_sub_eq_val (a b : Std.Usize) (hab : ¬ a.val < b.val) :
    ∃ v : Std.Usize, (a - b : Result (Std.UScalar Std.UScalarTy.Usize)) = ok v ∧ v.val = a.val - b.val := by
  rw [usize_sub_eq]
  unfold Aeneas.Std.UScalar.sub
  rw [if_neg hab]
  refine ⟨_, rfl, ?_⟩
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat]
  have hb : a.val - b.val < 2 ^ (Std.UScalarTy.Usize).numBits := by
    have h1 : a.val < 2 ^ (Std.UScalarTy.Usize).numBits := UScalar.hmax a
    have h2 : a.val - b.val ≤ a.val := Nat.sub_le _ _
    omega
  exact Nat.mod_eq_of_lt hb

/-- The loop invariant: at outer-loop index `i`, with `have_two`/`ok1` the
    accumulated booleans, there are counts `s1` (runs of length ≡1 mod 3) and
    `s2` (runs of length ≡2 mod 3) such that the index residue, the presence of
    a length-2 run, and the `ok1` guard are as recorded. -/
def Inv (s : Slice Std.U8) (have_two ok1 : Bool) (i : Std.Usize) : Prop :=
  ∃ s1 s2 : ℕ,
    i.val % 3 = (s1 + 2 * s2) % 3 ∧
      (have_two = true ↔ 1 ≤ s2) ∧
      (ok1 = true ↔ s1 = 0 ∧ s2 ≤ 1)

/-- Helper: a single body step rewires the outer loop to a new state. -/
theorem outer_step_to (s : Slice Std.U8) (n : Std.Usize)
    (hb ok1 : Bool) (i j1 : Std.Usize) (hb' ok1' : Bool)
    (hbody : is_decomposable_loop0.body s n hb ok1 i =
      ok (Aeneas.Std.ControlFlow.cont (hb', ok1', j1))) :
    is_decomposable_loop0 s n hb ok1 i =
      is_decomposable_loop0 s n hb' ok1' j1 := by
  conv_lhs => rw [outer_loop_step, loop_unfold, hbody]
  conv_rhs => rw [outer_loop_step]
  simp only [bind_ok]

/-- The outer loop, started from a state satisfying the invariant, terminates
    in a state satisfying the invariant at index `n`. -/
theorem outer_loop_spec (s : Slice Std.U8) (n : Std.Usize)
    (hn : n.val = s.val.length) (hn1000 : n.val ≤ 1000) :
    ∀ (have_two ok1 : Bool) (i : Std.Usize), i.val ≤ n.val →
      Inv s have_two ok1 i →
      ∃ res : Bool × Bool,
        is_decomposable_loop0 s n have_two ok1 i = ok res ∧
          Inv s res.1 res.2 n := by
  intro have_two ok1 i
  -- strong induction on the remaining budget
  have key : ∀ d : ℕ, ∀ (have_two ok1 : Bool) (i : Std.Usize),
      i.val ≤ n.val → n.val - i.val ≤ d → Inv s have_two ok1 i →
      ∃ res : Bool × Bool,
        is_decomposable_loop0 s n have_two ok1 i = ok res ∧
          Inv s res.1 res.2 n := by
    intro d
    induction d with
    | zero =>
        intro have_two ok1 i hi hd hInv
        -- budget zero forces i = n
        have heq : i.val = n.val := by omega
        -- loop terminates immediately
        rw [outer_loop_step, loop_unfold]
        simp only [is_decomposable_loop0.body]
        have hlt : ¬ i < n := by rw [UScalar.lt_equiv]; omega
        rw [if_neg hlt]
        refine ⟨(have_two, ok1), ?_, ?_⟩
        · simp
        · show Inv s have_two ok1 n
          have hinj : i = n := UScalar.val_eq_imp_iff.mpr heq
          rw [hinj] at hInv
          exact hInv
    | succ d ih =>
        intro have_two ok1 i hi hd hInv
        by_cases hlt : i < n
        · -- one more iteration
          have hivn : i.val < n.val := by rw [UScalar.lt_equiv] at hlt; exact hlt
          have hivlen : i.val < s.val.length := by rw [← hn]; exact hivn
          have hjbounds : i.val ≤ 1000 := le_trans hi hn1000
          -- the successor index value `jn`
          set jn : Std.Usize := Aeneas.Std.UScalar.ofNatCore (i.val + 1)
            (by
              have hb : i.val + 1 < 2 ^ (Std.UScalarTy.Usize).numBits := by
                calc i.val + 1 ≤ 1001 := by omega
                  _ < 2 ^ 32 := by norm_num
                  _ ≤ 2 ^ (Std.UScalarTy.Usize).numBits :=
                      Nat.pow_le_pow_right (by norm_num) usize_numBits_ge
              exact hb) with hjn
          have hjnval : jn.val = i.val + 1 := rfl
          have hjn_n : jn.val ≤ n.val := by rw [hjnval]; omega
          -- inner loop runs from `jn` to some `j1`
          obtain ⟨j1, hj1le, hj1n, hj1eq⟩ :=
            inner_loop_spec s n i jn hn hivlen hn1000 hjn_n
          -- j1 ≥ jn = i+1
          have hj1val_ge : i.val + 1 ≤ j1.val := by
            have hle : jn.val ≤ j1.val := hj1le
            omega
          -- the add resolves to `jn`
          have hadd : (i + 1#usize) = ok jn := by
            rw [add_one_in_bounds i hjbounds]
          -- value of j1 relative to i
          have hj1i : ¬ j1.val < i.val := by omega
          -- run length
          obtain ⟨vsub, hsub_eq, hsub_val⟩ := usize_sub_eq_val j1 i hj1i
          -- remainder mod 3
          have h3 : (3#usize : Std.Usize).val ≠ 0 := by decide
          obtain ⟨rem, hrem_eq, hrem_val⟩ := usize_mod_eq_val vsub (3#usize) h3
          -- residue facts
          have hj1val : j1.val = i.val + vsub.val := by rw [hsub_val]; omega
          have hremcase : rem.val = vsub.val % 3 := hrem_val
          have hj1_lt_n : j1.val ≤ n.val := hj1n
          -- the body, after binding the resolved `add` and inner loop, becomes a `cont`
          have hbody_eq : is_decomposable_loop0.body s n have_two ok1 i =
              ok (Aeneas.Std.ControlFlow.cont
                (if rem = 1#usize then (have_two, false, j1)
                 else if rem = 2#usize then (if have_two then (have_two, false, j1)
                                              else (true, ok1, j1))
                 else (have_two, ok1, j1))) := by
            conv_lhs => rw [is_decomposable_loop0.body]
            rw [if_pos hlt, hadd]
            simp only [bind_ok]
            rw [hj1eq]
            simp only [bind_ok]
            rw [hsub_eq]
            simp only [bind_ok]
            rw [hrem_eq]
            simp only [bind_ok, apply_ite (fun x => ok (Aeneas.Std.ControlFlow.cont x))]
          -- helper: deciding `rem = c` from residues
          have hrem_ne : ∀ c : Std.Usize, c.val ≠ vsub.val % 3 → ¬ rem = c := by
            intro c hc hc'
            have hv := congrArg (·.val) hc'
            rw [hremcase] at hv
            exact hc hv.symm
          have hrem_eq1 : rem = (1#usize) ↔ vsub.val % 3 = 1 := by
            constructor
            · intro hc; have := congrArg (·.val) hc
              simp only [one_usize_val] at this; rw [hremcase] at this; exact this
            · intro hc
              refine UScalar.val_eq_imp_iff.mpr ?_
              rw [hremcase, hc]; rfl
          have hrem_eq2 : rem = (2#usize) ↔ vsub.val % 3 = 2 := by
            constructor
            · intro hc; have := congrArg (·.val) hc
              simp only [two_usize_val] at this; rw [hremcase] at this; exact this
            · intro hc
              refine UScalar.val_eq_imp_iff.mpr ?_
              rw [hremcase, hc]; rfl
          -- case split on the run-length residue
          have hmod3 : vsub.val % 3 = 0 ∨ vsub.val % 3 = 1 ∨ vsub.val % 3 = 2 := by omega
          obtain ⟨s1, s2, hs12, htwo, hok⟩ := hInv
          have hj1mod3 : j1.val % 3 = (s1 + 2 * s2 + vsub.val % 3) % 3 := by
            rw [hj1val]; omega
          rcases hmod3 with hm | hm | hm
          · -- rem = 0: state unchanged (have_two, ok1)
            have hb' : have_two = have_two := rfl
            have hbody' : is_decomposable_loop0.body s n have_two ok1 i =
                ok (Aeneas.Std.ControlFlow.cont (have_two, ok1, j1)) := by
              rw [hbody_eq, if_neg (fun h => by rw [hrem_eq1] at h; omega),
                if_neg (fun h => by rw [hrem_eq2] at h; omega)]
            have hInvj1 : Inv s have_two ok1 j1 := by
              refine ⟨s1, s2, ?_, htwo, hok⟩
              rw [hj1mod3, hm]; omega
            have hstep := outer_step_to s n have_two ok1 i j1 have_two ok1 hbody'
            rw [hstep]
            obtain ⟨res, hres, hInvres⟩ := ih have_two ok1 j1 hj1n (by omega) hInvj1
            exact ⟨res, hres, hInvres⟩
          · -- rem = 1: new counts (s1+1, s2), have_two unchanged, ok1 false
            have hbody' : is_decomposable_loop0.body s n have_two ok1 i =
                ok (Aeneas.Std.ControlFlow.cont (have_two, false, j1)) := by
              rw [hbody_eq, if_pos (hrem_eq1.mpr hm)]
            have hInvj1 : Inv s have_two false j1 := by
              refine ⟨s1 + 1, s2, ?_, ?_, ?_⟩
              · rw [hj1mod3, hm]; omega
              · rw [htwo]
              · simp only [Bool.false_eq_true, false_iff]
                rintro ⟨h, _⟩; omega
            have hstep := outer_step_to s n have_two ok1 i j1 have_two false hbody'
            rw [hstep]
            obtain ⟨res, hres, hInvres⟩ := ih have_two false j1 hj1n (by omega) hInvj1
            exact ⟨res, hres, hInvres⟩
          · -- rem = 2
            by_cases hbt : have_two = true
            · -- have_two true: new counts (s1, s2+1), ok1 false
              have hbody' : is_decomposable_loop0.body s n have_two ok1 i =
                  ok (Aeneas.Std.ControlFlow.cont (have_two, false, j1)) := by
                rw [hbody_eq, if_neg (fun h => by rw [hrem_eq1] at h; omega),
                  if_pos (hrem_eq2.mpr hm), hbt]
                simp
              have hs2ge : 1 ≤ s2 := htwo.mp hbt
              have hInvj1 : Inv s have_two false j1 := by
                refine ⟨s1, s2 + 1, ?_, ?_, ?_⟩
                · rw [hj1mod3, hm]
                  omega
                · rw [hbt]; simp
                · simp only [Bool.false_eq_true, false_iff]
                  rintro ⟨h, _⟩; omega
              have hstep := outer_step_to s n have_two ok1 i j1 have_two false hbody'
              rw [hstep]
              obtain ⟨res, hres, hInvres⟩ := ih have_two false j1 hj1n (by omega) hInvj1
              exact ⟨res, hres, hInvres⟩
            · -- have_two false: new state (true, ok1, j1)
              have hbt0 : have_two = false := by
                cases have_two with
                | false => rfl
                | true => exact absurd rfl hbt
              have hbody' : is_decomposable_loop0.body s n have_two ok1 i =
                  ok (Aeneas.Std.ControlFlow.cont (true, ok1, j1)) := by
                rw [hbody_eq, if_neg (fun h => by rw [hrem_eq1] at h; omega),
                  if_pos (hrem_eq2.mpr hm), if_neg hbt]
              have hs2 : s2 = 0 := by
                have h := htwo; rw [hbt0] at h; simp at h; omega
              have hInvj1 : Inv s true ok1 j1 := by
                refine ⟨s1, s2 + 1, ?_, ?_, ?_⟩
                · have key : (s1 + 2 * s2 + 2) % 3 = (s1 + 2 * (s2 + 1)) % 3 := by
                    congr 1
                  rw [hj1mod3, hm, key]
                · show (true = true) ↔ (1 ≤ s2 + 1)
                  exact iff_of_true rfl (by omega)
                · rw [hok, hs2]; simp
              have hstep := outer_step_to s n have_two ok1 i j1 true ok1 hbody'
              rw [hstep]
              obtain ⟨res, hres, hInvres⟩ := ih true ok1 j1 hj1n (by omega) hInvj1
              exact ⟨res, hres, hInvres⟩
        · -- i = n, terminates
          have hivn : n.val ≤ i.val := by
            rw [UScalar.lt_equiv] at hlt; exact not_lt.mp hlt
          have heq : i.val = n.val := by omega
          have hinj : i = n := UScalar.val_eq_imp_iff.mpr heq
          subst i
          rw [outer_loop_step, loop_unfold]
          simp only [is_decomposable_loop0.body]
          have hlt : ¬ n < n := by simp
          rw [if_neg hlt]
          refine ⟨(have_two, ok1), ?_, ?_⟩
          · simp
          · exact hInv
  intro hi hInv
  exact key (n.val - i.val) have_two ok1 i hi le_rfl hInv

end Aegis.IsDecomposable.Dev

end -- Aegis.IsDecomposable.Dev.Helpers

/-!
# Specifications of `Aegis.IsDecomposable.is_decomposable`

LeetCode problem `check-if-string-is-decomposable-into-value-equal-substrings`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.IsDecomposable

  def IsDigit (b : Std.U8) : Prop := 48 ≤ b.val ∧ b.val ≤ 57

  def runScan (cur : Option (Std.U8 × ℕ)) (acc : List ℕ) : List Std.U8 → List ℕ
    | [] =>
        match cur with
        | some (_, k) => acc ++ [k]
        | none => acc
    | b :: rest =>
        match cur with
        | some (c, k) =>
            if b = c then runScan (some (c, k + 1)) acc rest
            else runScan (some (b, 1)) (acc ++ [k]) rest
        | none => runScan (some (b, 1)) acc rest

  def RunLens (l : List Std.U8) : List ℕ := runScan none [] l

  def FlatOn (l : List Std.U8) (a b : ℕ) : Prop :=
    ∀ (hb : b ≤ l.length) (i : ℕ) (hi : a ≤ i) (hi' : i < b)
      (j : ℕ) (hj : a ≤ j) (hj' : j < b),
      l[i]'(by omega) = l[j]'(by omega)

  def IsMaximalRun (l : List Std.U8) (a b : ℕ) : Prop :=
    a < b ∧ b ≤ l.length ∧ FlatOn l a b ∧
      (∀ (ha : 0 < a) (hb : a < l.length), l[a - 1]'(by omega) ≠ l[a]'hb) ∧
      (∀ (hb : b < l.length), l[b]'hb ≠ l[b - 1]'(by omega))

  def AllEqual (l : List Std.U8) : Prop :=
    ∀ (i : ℕ) (hi : i < l.length) (j : ℕ) (hj : j < l.length), l[i]'hi = l[j]'hj

  def BlockLens (bs : List ℕ) : List ℕ := (bs.zip (bs.drop 1)).map (fun p => p.2 - p.1)

  /-- Whenever the function returns a result r, r = true if and only if the following holds. Let L_0, L_1, ..., L_{m-1} be the lengths, in order, of all maximal runs of s, where a run is a nonempty interval [l,u) of indices with s[l] = s[l+1] = ... = s[u-1], with l = 0 or s[l-1] != s[l], and with u = len(s) or s[u] != s[u-1]. Then exactly one of the numbers L_0, ..., L_{m-1} is congruent to 2 modulo 3, and every other number among them is congruent to 0 modulo 3.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_1 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
        (r = true ↔
          (RunLens s.val).countP (fun L => L % 3 == 2) = 1 ∧
            ∀ L ∈ RunLens s.val, L % 3 = 2 ∨ L % 3 = 0) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
          (r = true ↔
            (RunLens s.val).countP (fun L => L % 3 == 2) = 1 ∧
              ∀ L ∈ RunLens s.val, L % 3 = 2 ∨ L % 3 = 0)) := by
    sorry

  /-- For every s satisfying the preconditions, the function returns a result r (it does not fail).
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_2 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)) :
      ∃ r : Bool, Aegis.IsDecomposable.is_decomposable s = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)), ∃ r : Bool, Aegis.IsDecomposable.is_decomposable s = ok r) := by
    sorry

  /-- Whenever the function returns a result r and r = true, len(s) mod 3 = 2.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_3 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r → r = true →
        s.val.length % 3 = 2 := by
    intro r hdec hr
    -- Instantiate the outer-loop specification starting from `(false, true, 0)`.
    have hn : (Slice.len s).val = s.val.length := rfl
    have hInv0 : Aegis.IsDecomposable.Dev.Inv s false true (0#usize) := by
      exact ⟨0, 0, by decide, by decide, by decide⟩
    have hi : ((0#usize : Std.Usize)).val ≤ (Slice.len s).val := by
      simp [hn]
    obtain ⟨res, hres, hInvres⟩ :=
      Aegis.IsDecomposable.Dev.outer_loop_spec s (Slice.len s) hn hlen'
        false true (0#usize) hi hInv0
    -- From `is_decomposable` definition: result = if ok1 then have_two else false.
    obtain ⟨s1, s2, hmod, htwo, hok⟩ := hInvres
    -- relate the result
    have hdd : Aegis.IsDecomposable.is_decomposable s =
        (if res.2 = true then ok res.1 else ok false) := by
      unfold Aegis.IsDecomposable.is_decomposable
      simp only [hres, bind_ok]
      rfl
    rw [hdd] at hdec
    -- case on the result pair
    rcases res with ⟨b1, b2⟩
    simp only [] at hdec
    -- hdec : (if b2 = true then ok b1 else ok false) = ok r
    have hr2 : b2 = true := by
      cases h2 : b2 with
      | false =>
          rw [if_neg (by simpa using h2)] at hdec
          simp only [hr, Result.ok.injEq] at hdec
          exact absurd hdec (by decide)
      | true => rfl
    have hr1 : b1 = true := by
      rw [if_pos hr2] at hdec
      simp only [hr, Result.ok.injEq] at hdec
      exact hdec
    -- now use the invariant
    have htwo' : 1 ≤ s2 := htwo.mp hr1
    have hok' : s1 = 0 ∧ s2 ≤ 1 := hok.mp hr2
    have hs2 : s2 = 1 := by omega
    have hmod' : s.val.length % 3 = 2 := by
      have : (Slice.len s).val % 3 = 2 := by rw [hmod, hok'.1, hs2]
      exact this
    exact hmod'

  theorem spec_3_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r → r = true →
          s.val.length % 3 = 2) := by
    sorry

  /-- Whenever the function returns a result r and r = true, there exists an integer a with 0 <= a such that 3*a + 1 < len(s) and s[3*a] = s[3*a+1].
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_4 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r → r = true →
        ∃ (a : ℕ) (ha : 3 * a + 1 < s.val.length),
          s.val[3 * a]'(by omega) = s.val[3 * a + 1]'ha := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r → r = true →
          ∃ (a : ℕ) (ha : 3 * a + 1 < s.val.length),
            s.val[3 * a]'(by omega) = s.val[3 * a + 1]'ha) := by
    sorry

  /-- Whenever the function returns a result r and len(s) = 2, r = true if and only if s[0] = s[1].
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_5 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (hlen2 : s.val.length = 2) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
        (r = true ↔ s.val[0]'(by omega) = s.val[1]'(by omega)) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (hlen2 : s.val.length = 2), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
          (r = true ↔ s.val[0]'(by omega) = s.val[1]'(by omega))) := by
    sorry

  /-- Whenever the function returns a result r and len(s) = 5, r = true if and only if either (s[0] = s[1] and s[2] = s[3] and s[3] = s[4]) or (s[0] = s[1] and s[1] = s[2] and s[3] = s[4]).
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_6 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (hlen5 : s.val.length = 5) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
        (r = true ↔
          (s.val[0]'(by omega) = s.val[1]'(by omega) ∧
              s.val[2]'(by omega) = s.val[3]'(by omega) ∧
              s.val[3]'(by omega) = s.val[4]'(by omega)) ∨
            (s.val[0]'(by omega) = s.val[1]'(by omega) ∧
              s.val[1]'(by omega) = s.val[2]'(by omega) ∧
              s.val[3]'(by omega) = s.val[4]'(by omega))) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (hlen5 : s.val.length = 5), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
          (r = true ↔
            (s.val[0]'(by omega) = s.val[1]'(by omega) ∧
                s.val[2]'(by omega) = s.val[3]'(by omega) ∧
                s.val[3]'(by omega) = s.val[4]'(by omega)) ∨
              (s.val[0]'(by omega) = s.val[1]'(by omega) ∧
                s.val[1]'(by omega) = s.val[2]'(by omega) ∧
                s.val[3]'(by omega) = s.val[4]'(by omega)))) := by
    sorry

  /-- If all bytes of s are equal, then whenever the function returns a result r, r = true if and only if len(s) mod 3 = 2.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_7 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (heq : AllEqual s.val) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
        (r = true ↔ s.val.length % 3 = 2) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (heq : AllEqual s.val), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
          (r = true ↔ s.val.length % 3 = 2)) := by
    sorry

  /-- If s has a maximal interval [l,u) with 0 <= l < u <= len(s) such that s[l] = s[l+1] = ... = s[u-1], and no byte immediately before l (if any) equals s[l], and no byte immediately after u-1 (if any) equals s[u-1], and L = u - l satisfies L mod 3 = 1, then whenever the function returns a result res, res = false.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_8 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (l u : ℕ) (hrun : IsMaximalRun s.val l u) (hmod : (u - l) % 3 = 1) :
      ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = false := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (l u : ℕ) (hrun : IsMaximalRun s.val l u) (hmod : (u - l) % 3 = 1), ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = false) := by
    sorry

  /-- If s has two distinct maximal intervals [l,u) and [l',u') of the same type (all bytes inside each interval are equal and neither interval can be extended), whose lengths L = u - l and L' = u' - l' both satisfy L mod 3 = 2 and L' mod 3 = 2, then whenever the function returns a result res, res = false.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_9 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (l u l' u' : ℕ) (hrun : IsMaximalRun s.val l u) (hrun' : IsMaximalRun s.val l' u')
      (hne : (l, u) ≠ (l', u'))
      (hmod : (u - l) % 3 = 2) (hmod' : (u' - l') % 3 = 2) :
      ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = false := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (l u l' u' : ℕ) (hrun : IsMaximalRun s.val l u) (hrun' : IsMaximalRun s.val l' u')
        (hne : (l, u) ≠ (l', u'))
        (hmod : (u - l) % 3 = 2) (hmod' : (u' - l') % 3 = 2), ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = false) := by
    sorry

  /-- Whenever the function returns a result res and res = true, there exist an integer k >= 1 and indices 0 = b_0 < b_1 < ... < b_k = len(s) such that for every t with 0 <= t < k, all bytes s[b_t], s[b_t+1], ..., s[b_{t+1}-1] are equal, the length b_{t+1}-b_t is either 2 or 3, and exactly one t has b_{t+1}-b_t = 2 (all other t have b_{t+1}-b_t = 3).
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_10 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)) :
      ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = true →
        ∃ bs : List ℕ,
          2 ≤ bs.length ∧
            bs.head? = some 0 ∧
            bs.getLast? = some s.val.length ∧
            bs.Pairwise (· < ·) ∧
            (∀ p ∈ bs.zip (bs.drop 1), FlatOn s.val p.1 p.2) ∧
            (∀ L ∈ BlockLens bs, L = 2 ∨ L = 3) ∧
            (BlockLens bs).countP (fun L => L == 2) = 1 := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)), ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = true →
          ∃ bs : List ℕ,
            2 ≤ bs.length ∧
              bs.head? = some 0 ∧
              bs.getLast? = some s.val.length ∧
              bs.Pairwise (· < ·) ∧
              (∀ p ∈ bs.zip (bs.drop 1), FlatOn s.val p.1 p.2) ∧
              (∀ L ∈ BlockLens bs, L = 2 ∨ L = 3) ∧
              (BlockLens bs).countP (fun L => L == 2) = 1) := by
    sorry

  /-- If for every i with 0 <= i < len(s) - 1, s[i] = s[i+1] if and only if t[i] = t[i+1], then whenever is_decomposable(s) returns res_s and is_decomposable(t) returns res_t, res_s = res_t.
    Preconditions: 1 <= len(s) <= 1000, 1 <= len(t) <= 1000, len(s) = len(t), and every byte of s and of t is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_11 (s t : Slice Std.U8)
      (hs : 1 ≤ s.val.length) (hs' : s.val.length ≤ 1000)
      (ht : 1 ≤ t.val.length) (ht' : t.val.length ≤ 1000)
      (hlen : s.val.length = t.val.length)
      (hdigs : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (hdigt : ∀ (i : ℕ) (hi : i < t.val.length), IsDigit (t.val[i]'hi))
      (hadj : ∀ (i : ℕ) (hi : i + 1 < s.val.length),
        (s.val[i]'(by omega) = s.val[i + 1]'hi ↔
          t.val[i]'(by omega) = t.val[i + 1]'(by omega))) :
      ∀ (res_s res_t : Bool),
        Aegis.IsDecomposable.is_decomposable s = ok res_s →
          Aegis.IsDecomposable.is_decomposable t = ok res_t → res_s = res_t := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (s t : Slice Std.U8)
        (hs : 1 ≤ s.val.length) (hs' : s.val.length ≤ 1000)
        (ht : 1 ≤ t.val.length) (ht' : t.val.length ≤ 1000)
        (hlen : s.val.length = t.val.length)
        (hdigs : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (hdigt : ∀ (i : ℕ) (hi : i < t.val.length), IsDigit (t.val[i]'hi))
        (hadj : ∀ (i : ℕ) (hi : i + 1 < s.val.length),
          (s.val[i]'(by omega) = s.val[i + 1]'hi ↔
            t.val[i]'(by omega) = t.val[i + 1]'(by omega))), ∀ (res_s res_t : Bool),
          Aegis.IsDecomposable.is_decomposable s = ok res_s →
            Aegis.IsDecomposable.is_decomposable t = ok res_t → res_s = res_t) := by
    sorry

  /-- Whenever is_decomposable(s) returns res_s and is_decomposable(t) returns res_t, res_s = res_t.
    Preconditions: 1 <= len(s) <= 1000, every byte of s is an ASCII digit, and t is the byte sequence of length len(s) with t[i] = s[len(s)-1-i] for every 0 <= i < len(s). -/
  theorem spec_12 (s t : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (hlen_t : t.val.length = s.val.length)
      (htrev : ∀ (i : ℕ) (hi : i < t.val.length),
        t.val[i]'hi = s.val[s.val.length - 1 - i]'(by omega)) :
      ∀ (res_s res_t : Bool),
        Aegis.IsDecomposable.is_decomposable s = ok res_s →
          Aegis.IsDecomposable.is_decomposable t = ok res_t → res_s = res_t := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (s t : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (hlen_t : t.val.length = s.val.length)
        (htrev : ∀ (i : ℕ) (hi : i < t.val.length),
          t.val[i]'hi = s.val[s.val.length - 1 - i]'(by omega)), ∀ (res_s res_t : Bool),
          Aegis.IsDecomposable.is_decomposable s = ok res_s →
            Aegis.IsDecomposable.is_decomposable t = ok res_t → res_s = res_t) := by
    sorry

  end AegisSpec.IsDecomposable
