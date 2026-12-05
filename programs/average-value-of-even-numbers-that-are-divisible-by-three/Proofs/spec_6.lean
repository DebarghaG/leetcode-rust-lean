import Aegis.AverageValue.Code.Funs

/-
Proof of `spec_6` (average-value-of-even-numbers-that-are-divisible-by-three).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AverageValue.Correctness

/-!
# Correctness of `Aegis.AverageValue.average_value`

Helper lemmas bridging the Aeneas-compiled monadic operations on `Std.I64` to
ordinary integer arithmetic, and the loop correctness induction.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option maxRecDepth 4000

namespace Dev

/-- The value of `ofIntCore` for an in-range integer. -/
theorem val_ofIntCore (x : ℤ) (h : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) :
    (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) x h).val = x := by
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  simp only [BitVec.toInt_ofFin]
  have hnb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  rw [hnb]
  obtain ⟨h1, h2⟩ := h
  have hyeq : ((x % (2:ℤ) ^ 64).toNat : ℤ) = x % (2 ^ 64 : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg x (by norm_num))]
  rw [hyeq]
  have hr0 : 0 ≤ x % (2 ^ 64 : ℤ) := Int.emod_nonneg x (by norm_num)
  have hr1 : x % (2 ^ 64 : ℤ) < 2 ^ 64 := Int.emod_lt_of_pos x (by norm_num)
  rcases le_or_gt 0 x with hx | hx
  · have he : x % (2 ^ 64 : ℤ) = x := by
      have hxlt : x < (2:ℤ) ^ 64 := by omega
      exact Int.emod_eq_of_lt hx hxlt
    rw [he]
    apply Int.bmod_eq_of_le <;> push_cast <;> omega
  · set y : ℤ := x + 2 ^ 64 with hy
    have hy0 : 0 ≤ y := by omega
    have hy1 : y < (2:ℤ) ^ 64 := by omega
    have hey : y % (2 ^ 64 : ℤ) = y := Int.emod_eq_of_lt hy0 hy1
    have hge : y % (2 ^ 64 : ℤ) ≥ ((2:ℕ) ^ 64 + 1) / 2 := by
      rw [hey]; push_cast; omega
    have hbn := Int.bmod_neg y ((2:ℕ) ^ 64) hge
    have hgoal : (x % (2:ℤ) ^ 64).bmod ((2:ℕ) ^ 64) = x := by
      have hxm : x % (2 ^ 64 : ℤ) = y := by omega
      rw [hxm, hbn]
      norm_num
      have hyl : y % (18446744073709551616:ℤ) = y := by
        have := Int.emod_eq_of_lt hy0 (show y < (18446744073709551616:ℤ) by omega)
        exact this
      rw [hyl]
      ring
    exact hgoal

/-- Bridge: monadic addition on `Std.I64` for in-range sums. -/
theorem add_bridge (a b : Std.I64) (h : -2 ^ 63 ≤ a.val + b.val ∧ a.val + b.val < 2 ^ 63) :
    a + b = ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val + b.val) h) := by
  show Aeneas.Std.IScalar.add a b = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos]
  · congr 1
  · unfold Aeneas.Std.IScalar.check_bounds
    have hnb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
    simp only [hnb]
    rw [decide_eq_true_eq]
    exact h

/-- Bridge: monadic remainder. -/
theorem rem_bridge (x y : Std.I64) (hy : 0 < y.val) :
    ∃ z : Std.I64, x % y = ok z ∧ z.val = x.val.tmod y.val := by
  have hmod : x % y = Aeneas.Std.IScalar.rem x y := rfl
  rw [hmod]
  unfold Aeneas.Std.IScalar.rem
  rw [if_pos]
  · exact ⟨_, rfl, BitVec.toInt_srem x.bv y.bv⟩
  · show ((y.val : ℤ) != 0) = true
    have : (y.val : ℤ) ≠ 0 := by omega
    simpa using this

/-- In-range slice index returns the element. -/
theorem index_usize_inrange (nums : Slice Std.I64) (j : Std.Usize) (h : (j : Nat) < nums.val.length) :
    Slice.index_usize nums j = ok (nums.val.get ⟨(j : Nat), h⟩) := by
  unfold Aeneas.Std.Slice.index_usize
  have hge : nums.val[(j : Nat)]? = some (nums.val.get ⟨(j : Nat), h⟩) :=
    List.getElem?_eq_getElem h
  exact hge ▸ rfl

open Aegis.AverageValue

/-- Local predicate matching `AegisSpec.AverageValue.Qualifies`. -/
def Qualifies (x : Std.I64) : Prop := x.val % 2 = 0 ∧ x.val % 3 = 0

instance : Decidable (Qualifies x) := by unfold Qualifies; infer_instance

/-- Int-valued suffix sum of qualifying elements. -/
def sSum (nums : Slice Std.I64) (i : Nat) : ℤ :=
  (((nums.val.drop i).filter (fun x => decide (Qualifies x))).map (fun x => x.val)).sum

/-- Int-valued suffix count of qualifying elements. -/
def sCount (nums : Slice Std.I64) (i : Nat) : Nat :=
  ((nums.val.drop i).filter (fun x => decide (Qualifies x))).length

/-- `drop idx = x :: drop (idx+1)` when `idx < length`. -/
theorem drop_succ (nums : Slice Std.I64) (idx : Nat) (hlt : idx < nums.val.length) :
    nums.val.drop idx = nums.val.get ⟨idx, hlt⟩ :: nums.val.drop (idx + 1) := by
  exact List.drop_eq_getElem_cons hlt

/-- sSum relation at successor when `x` does NOT qualify. -/
theorem sSum_succ_not (nums : Slice Std.I64) (idx : Nat) (hlt : idx < nums.val.length)
    (hx : ¬ decide (Qualifies (nums.val.get ⟨idx, hlt⟩)) = true) :
    sSum nums idx = sSum nums (idx + 1) := by
  unfold sSum
  rw [drop_succ nums idx hlt, List.filter_cons, if_neg hx]

/-- sSum relation at successor when `x` qualifies. -/
theorem sSum_succ_yes (nums : Slice Std.I64) (idx : Nat) (hlt : idx < nums.val.length)
    (hx : decide (Qualifies (nums.val.get ⟨idx, hlt⟩)) = true) :
    sSum nums idx = (nums.val.get ⟨idx, hlt⟩).val + sSum nums (idx + 1) := by
  unfold sSum
  rw [drop_succ nums idx hlt, List.filter_cons, if_pos hx, List.map_cons, List.sum_cons]

/-- sCount relation at successor when `x` does NOT qualify. -/
theorem sCount_succ_not (nums : Slice Std.I64) (idx : Nat) (hlt : idx < nums.val.length)
    (hx : ¬ decide (Qualifies (nums.val.get ⟨idx, hlt⟩)) = true) :
    sCount nums idx = sCount nums (idx + 1) := by
  unfold sCount
  rw [drop_succ nums idx hlt, List.filter_cons, if_neg hx]

/-- sCount relation at successor when `x` qualifies. -/
theorem sCount_succ_yes (nums : Slice Std.I64) (idx : Nat) (hlt : idx < nums.val.length)
    (hx : decide (Qualifies (nums.val.get ⟨idx, hlt⟩)) = true) :
    sCount nums idx = 1 + sCount nums (idx + 1) := by
  unfold sCount
  rw [drop_succ nums idx hlt, List.filter_cons, if_pos hx, List.length_cons]
  omega

/-- The number of bits of the `Usize` type is at least 10 (hence its address space
    exceeds 1000) on the target platform. -/
theorem usize_bound (k : Nat) (hk : k ≤ 1000) : k < 2 ^ UScalarTy.Usize.numBits := by
  have hb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hb]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

/-- A Usize index below 1000 can be incremented. -/
theorem usize_succ_bound (i : Std.Usize) (hi : (i : Nat) ≤ 1000) :
    (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
  have hb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hb]
  have hge : 16 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
  calc (i : Nat) + 1 ≤ 1001 := by omega
    _ < 2 ^ 16 := by norm_num
    _ ≤ 2 ^ System.Platform.numBits := by
        apply Nat.pow_le_pow_right (by norm_num) hge

/-- In-range index successor: incrementing a Usize index by one succeeds when the
    result stays below the address space. -/
theorem usize_succ (i : Std.Usize) (hi : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ j : Std.Usize, (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok j ∧
      (j : Nat) = (i : Nat) + 1 := by
  have hgoal : Aeneas.Std.UScalar.add i (1#usize) =
      ok (Aeneas.Std.UScalar.ofNatCore ((i : Nat) + 1) hi) := by
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    rw [dif_pos]
    · show ofOption (some _) _ = _
      rfl
    · unfold Aeneas.Std.UScalar.check_bounds
      rw [decide_eq_true_eq]
      exact hi
  rw [show (i + 1#usize : Result (UScalar UScalarTy.Usize)) = Aeneas.Std.UScalar.add i (1#usize) from rfl]
  rw [hgoal]
  exact ⟨_, rfl, rfl⟩

/-- One iteration of the loop: if the body produces a `cont`, the loop continues
    with the new state. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (z : α)
    (h : body x = ok (cont z)) : Aeneas.Std.loop body x = Aeneas.Std.loop body z := by
  conv_lhs => unfold Aeneas.Std.loop
  rw [h]
  simp only [bind_ok]

/-- If the loop body terminates immediately with `done`, the loop returns that
    value. -/
theorem loop_done {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (y : β)
    (h : body x = ok (done y)) : Aeneas.Std.loop body x = ok y := by
  unfold Aeneas.Std.loop
  rw [h]
  simp

/-- Correctness of the loop by induction on the remaining length `n`, indexed by
    a Usize `idx` whose natural-number value is `< nums.val.length`. -/
theorem average_value_loop_suffix (nums : Slice Std.I64)
    (hval : ∀ y ∈ nums.val, 1 ≤ y.val ∧ y.val ≤ 1000)
    (hlen : nums.val.length ≤ 1000) :
    ∀ (n : Nat) (idx : Std.Usize) (s c : Std.I64),
      (idx : Nat) + n = nums.val.length →
      0 ≤ s.val ∧ s.val ≤ 1000 * (idx : Nat) ∧ 0 ≤ c.val ∧ c.val ≤ (idx : Nat) →
      ∃ s' c' : Std.I64,
        average_value_loop nums s c idx = ok (s', c') ∧
          s'.val = s.val + sSum nums (idx : Nat) ∧
          (c'.val : ℤ) = (c.val : ℤ) + (sCount nums (idx : Nat) : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro idx s c hi hbound
    have hidx : (idx : Nat) = nums.val.length := by omega
    have hsum0 : sSum nums (idx : Nat) = 0 := by
      unfold sSum
      rw [show (idx : Nat) = nums.val.length from hidx]
      simp
    have hcount0 : sCount nums (idx : Nat) = 0 := by
      unfold sCount
      rw [show (idx : Nat) = nums.val.length from hidx]
      simp
    refine ⟨s, c, ?_, by rw [hsum0]; ring, by rw [hcount0]; ring⟩
    have hcond : ¬ (idx < Slice.len nums) := by
      intro h
      have hlen : ((Slice.len nums : Std.Usize) : Nat) = nums.val.length := rfl
      have hh : (idx : Nat) < ((Slice.len nums : Std.Usize) : Nat) := h
      omega
    have hbody : average_value_loop.body nums s c idx = ok (done (s, c)) := by
      simp only [average_value_loop.body.eq_1, hcond, if_false]
    rw [average_value_loop.eq_1]
    exact loop_done _ (s, c, idx) (s, c) hbody
  | succ k ih =>
    intro idx s c hi hbound
    obtain ⟨hs0, hsle, hc0, hcle⟩ := hbound
    have hlt : (idx : Nat) < nums.val.length := by omega
    set x : Std.I64 := nums.val.get ⟨(idx : Nat), hlt⟩ with hxdef
    -- value bounds for x
    have hxmem : x ∈ nums.val := List.get_mem _ _
    obtain ⟨hx1, hx1000⟩ := hval x hxmem
    have hxle1000 : x.val ≤ 1000 := hx1000
    have hxge1 : 1 ≤ x.val := hx1
    -- index successor
    have hidxlt : (idx : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits :=
      usize_succ_bound idx (by omega)
    obtain ⟨nxt, hnxt_eq, hnxt_val⟩ := usize_succ idx hidxlt
    have hnxt_def : (nxt : Nat) = (idx : Nat) + 1 := hnxt_val
    have hidx_le : (idx : Nat) ≤ 1000 := by omega
    -- the condition `x % 2 = ok z2` with z2.val = x.val.tmod 2
    obtain ⟨z2, hz2_eq, hz2_val⟩ := rem_bridge x (2#i64) (by norm_num)
    obtain ⟨z3, hz3_eq, hz3_val⟩ := rem_bridge x (3#i64) (by norm_num)
    have h2val : (2#i64 : Std.I64).val = 2 := rfl
    have h3val : (3#i64 : Std.I64).val = 3 := rfl
    -- relate remainders to emod
    have hz2_emod : z2.val = x.val % 2 := by
      rw [hz2_val, h2val, Int.tmod_eq_emod_of_nonneg (by omega)]
    have hz3_emod : z3.val = x.val % 3 := by
      rw [hz3_val, h3val, Int.tmod_eq_emod_of_nonneg (by omega)]
    have hcond : idx < Slice.len nums := by
      show (idx : Nat) < nums.val.length; exact hlt
    -- body reduction, split on qualification
    by_cases hq : decide (Qualifies x) = true
    · -- x qualifies: x.val % 2 = 0 and x.val % 3 = 0
      have hx2 : x.val % 2 = 0 := by
        have := decide_eq_true_eq.mp hq; exact this.1
      have hx3 : x.val % 3 = 0 := by
        have := decide_eq_true_eq.mp hq; exact this.2
      have hz2eq : z2 = (0#i64 : Std.I64) := by
        have hval : z2.val = (0#i64 : Std.I64).val := by
          rw [hz2_emod, hx2]; rfl
        exact IScalar.val_eq_imp z2 _ hval
      have hz3eq : z3 = (0#i64 : Std.I64) := by
        have hval : z3.val = (0#i64 : Std.I64).val := by
          rw [hz3_emod, hx3]; rfl
        exact IScalar.val_eq_imp z3 _ hval
      -- bounds for s+x and c+1
      have hsx_lb : -2 ^ 63 ≤ s.val + x.val := by omega
      have hsx_ub : s.val + x.val < 2 ^ 63 := by
        nlinarith [hsle, hxle1000, hidx_le]
      have hc1_lb : -2 ^ 63 ≤ c.val + (1#i64 : Std.I64).val := by
        have h1 : (1#i64 : Std.I64).val = 1 := rfl
        omega
      have hc1_ub : c.val + (1#i64 : Std.I64).val < 2 ^ 63 := by
        have h1 : (1#i64 : Std.I64).val = 1 := rfl
        omega
      -- the numeric values that the monadic add produces
      set Sx : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        (s.val + x.val) ⟨hsx_lb, hsx_ub⟩ with hSx_def
      set C1 : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        (c.val + (1#i64 : Std.I64).val) ⟨hc1_lb, hc1_ub⟩ with hC1_def
      have hSx_val : Sx.val = s.val + x.val := val_ofIntCore _ _
      have hC1_val : C1.val = c.val + 1 := by
        rw [hC1_def, val_ofIntCore]; rfl
      have hbody : average_value_loop.body nums s c idx =
          ok (cont (Sx, C1, nxt)) := by
        conv_lhs => unfold average_value_loop.body
        simp only [if_pos hcond]
        rw [show nums.index_usize idx = ok x by
          unfold Aeneas.Std.Slice.index_usize
          have hge : nums.val[(idx:Nat)]? = some x := List.getElem?_eq_getElem hlt
          exact hge ▸ rfl]
        simp only [bind_ok]
        rw [show x % 2#i64 = ok z2 from hz2_eq]
        simp only [bind_ok]
        rw [if_pos hz2eq]
        rw [show x % 3#i64 = ok z3 from hz3_eq]
        simp only [bind_ok]
        rw [if_pos hz3eq]
        rw [show s + x = ok Sx from add_bridge s x ⟨hsx_lb, hsx_ub⟩]
        rw [show c + 1#i64 = ok C1 from add_bridge c (1#i64) ⟨hc1_lb, hc1_ub⟩]
        simp only [bind_ok, hnxt_eq]
        rfl
      -- apply IH at nxt with state (Sx, C1)
      have hIH := ih nxt Sx C1 (by rw [hnxt_def]; omega) ?_
      · obtain ⟨s', c', hloop, hs', hc'⟩ := hIH
        have hstep : average_value_loop nums s c idx = ok (s', c') := by
          rw [average_value_loop.eq_1,
            loop_step _ (s, c, idx) (Sx, C1, nxt) hbody]
          exact hloop
        refine ⟨s', c', hstep, ?_, ?_⟩
        · -- s'.val = s.val + sSum idx = s.val + (x.val + sSum (idx+1))
          rw [sSum_succ_yes nums (idx : Nat) hlt hq, hs', hSx_val, hnxt_def]
          ring
        · rw [sCount_succ_yes nums (idx : Nat) hlt hq, hc', hC1_val, hnxt_def]
          push_cast
          ring
      · -- bounds for (Sx, C1) at nxt
        constructor
        · rw [hSx_val]; omega
        · refine ⟨?_, ?_, ?_⟩
          · rw [hSx_val]
            nlinarith [hxle1000, hidx_le]
          · rw [hC1_val]; omega
          · rw [hC1_val]; omega
    · -- x does not qualify: sum1 = s, count1 = c
      by_cases hx2 : x.val % 2 = 0
      · -- x%2 = 0 but ¬qualifies ⇒ x%3 ≠ 0
        have hnz3 : x.val % 3 ≠ 0 := by
          intro h
          apply hq
          rw [decide_eq_true_eq]; exact ⟨hx2, h⟩
        have hz2eq : z2 = (0#i64 : Std.I64) := by
          have hval : z2.val = (0#i64 : Std.I64).val := by rw [hz2_emod, hx2]; rfl
          exact IScalar.val_eq_imp z2 _ hval
        have hz3ne : z3 ≠ (0#i64 : Std.I64) := by
          intro h
          apply hnz3
          have hv : z3.val = (0#i64 : Std.I64).val := by rw [h]
          rw [hz3_emod] at hv
          exact hv
        have hbody : average_value_loop.body nums s c idx =
            ok (cont (s, c, nxt)) := by
          conv_lhs => unfold average_value_loop.body
          simp only [if_pos hcond]
          rw [show nums.index_usize idx = ok x by
            unfold Aeneas.Std.Slice.index_usize
            have hge : nums.val[(idx:Nat)]? = some x := List.getElem?_eq_getElem hlt
            exact hge ▸ rfl]
          simp only [bind_ok]
          rw [show x % 2#i64 = ok z2 from hz2_eq]
          simp only [bind_ok]
          rw [if_pos hz2eq]
          rw [show x % 3#i64 = ok z3 from hz3_eq]
          simp only [bind_ok]
          rw [if_neg hz3ne]
          simp only [bind_ok, hnxt_eq]
          rfl
        have hIH := ih nxt s c (by rw [hnxt_def]; omega) ?_
        · obtain ⟨s', c', hloop, hs', hc'⟩ := hIH
          have hstep : average_value_loop nums s c idx = ok (s', c') := by
            rw [average_value_loop.eq_1,
              loop_step _ (s, c, idx) (s, c, nxt) hbody]
            exact hloop
          refine ⟨s', c', hstep, ?_, ?_⟩
          · rw [sSum_succ_not nums (idx : Nat) hlt hq, hs', hnxt_def]
          · rw [sCount_succ_not nums (idx : Nat) hlt hq, hc', hnxt_def]
        · refine ⟨hs0, ?_, hc0, ?_⟩
          · omega
          · omega
      · -- x%2 ≠ 0
        have hz2ne : z2 ≠ (0#i64 : Std.I64) := by
          intro h
          apply hx2
          have hv : z2.val = (0#i64 : Std.I64).val := by rw [h]
          rw [hz2_emod] at hv
          exact hv
        have hbody : average_value_loop.body nums s c idx =
            ok (cont (s, c, nxt)) := by
          conv_lhs => unfold average_value_loop.body
          simp only [if_pos hcond]
          rw [show nums.index_usize idx = ok x by
            unfold Aeneas.Std.Slice.index_usize
            have hge : nums.val[(idx:Nat)]? = some x := List.getElem?_eq_getElem hlt
            exact hge ▸ rfl]
          simp only [bind_ok]
          rw [show x % 2#i64 = ok z2 from hz2_eq]
          simp only [bind_ok]
          rw [if_neg hz2ne]
          simp only [bind_ok, hnxt_eq]
          rfl
        have hIH := ih nxt s c (by rw [hnxt_def]; omega) ?_
        · obtain ⟨s', c', hloop, hs', hc'⟩ := hIH
          have hstep : average_value_loop nums s c idx = ok (s', c') := by
            rw [average_value_loop.eq_1,
              loop_step _ (s, c, idx) (s, c, nxt) hbody]
            exact hloop
          refine ⟨s', c', hstep, ?_, ?_⟩
          · rw [sSum_succ_not nums (idx : Nat) hlt hq, hs', hnxt_def]
          · rw [sCount_succ_not nums (idx : Nat) hlt hq, hc', hnxt_def]
        · refine ⟨hs0, ?_, hc0, ?_⟩
          · rw [hnxt_def]; omega
          · rw [hnxt_def]; omega

/-- Value bound for any `I64`. -/
theorem val_lt (a : Std.I64) : a.val < 2 ^ 63 := by
  have := BitVec.toInt_lt (w := 64) (x := a.bv)
  simpa using this

/-- Lower value bound for any `I64`. -/
theorem neg_val_le (a : Std.I64) : -2 ^ 63 ≤ a.val := by
  have := BitVec.le_toInt (w := 64) (x := a.bv)
  simpa using this

/-- Bridge: monadic division on `Std.I64` for in-range quotients (positive divisor). -/
theorem div_bridge (a b : Std.I64) (hb : 0 < b.val) :
    a / b = ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
      (a.val.tdiv b.val)
      (by
        have hnb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
        rw [hnb]
        have ha := val_lt a
        have ha2 := neg_val_le a
        have hbd := Int.natAbs_tdiv_le_natAbs a.val b.val
        have habs : |a.val.tdiv b.val| ≤ |a.val| := by
          have := Int.abs_eq_natAbs (a.val.tdiv b.val)
          have h2 := Int.abs_eq_natAbs a.val
          rw [this, h2]; exact_mod_cast hbd
        have hle := abs_le.mp habs
        set q : ℤ := a.val.tdiv b.val with hq
        have hqlb : -|a.val| ≤ q := hle.1
        have hqub : q ≤ |a.val| := hle.2
        have habslt2 : |a.val| ≤ 2 ^ 63 := abs_le.mpr ⟨by omega, by omega⟩
        have habslt : |a.val| < 2 ^ 63 ∨ a.val = -2 ^ 63 := by
          rcases le_or_gt 0 a.val with hpos | hneg
          · left; rw [abs_of_nonneg hpos]; omega
          · rcases eq_or_lt_of_le ha2 with heq | hlt
            · right; exact heq.symm
            · left; rw [abs_of_neg hneg]; omega
        have h63 : (2:ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
        rw [h63]
        refine ⟨?_, ?_⟩
        · nlinarith [hqlb, habslt2]
        · rcases lt_or_ge 0 a.val with hpos | hnonpos
          · have : |a.val| = a.val := abs_of_pos hpos
            omega
          · rcases habslt with h | h
            · have : |a.val| ≤ 2 ^ 63 - 1 := by omega
              omega
            · have hqnonpos : q ≤ 0 := by
                rw [hq]
                have hnn : 0 ≤ (-a.val).tdiv b.val := Int.tdiv_nonneg (by omega) (by omega)
                rw [Int.neg_tdiv] at hnn
                omega
              omega)) := by
  show Aeneas.Std.IScalar.div a b = _
  unfold Aeneas.Std.IScalar.div
  have hbne : ((b.val : ℤ) != 0) = true := by
    have : (b.val : ℤ) ≠ 0 := by omega
    simpa using this
  rw [if_pos hbne]
  have hnoinflow : ¬(decide (a.val = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64) &&
      decide (b.val = -1)) = true := by
    intro htrue
    rw [Bool.and_eq_true] at htrue
    have hq : decide (b.val = -1) = true := htrue.2
    have hb1 : b.val = -1 := by simpa using hq
    omega
  rw [if_pos hnoinflow]
  -- now goal: ok (a.bv.sdiv b.bv) = ok (ofIntCore (↑a / ↑b) ...)
  congr 1
  -- a.bv.sdiv b.bv = ofIntCore (a.val / b.val) ...
  refine IScalar.val_eq_imp _ _ ?_
  have hbne1 : b.bv ≠ (-1 : BitVec 64) := by
    intro hcontra
    have hthis : b.bv.toInt = (-1 : BitVec 64).toInt := by rw [hcontra]
    have hneg1 : (-1 : BitVec 64).toInt = -1 := by decide
    rw [hneg1] at hthis
    have hbv : b.bv.toInt = b.val := rfl
    rw [hbv] at hthis
    omega
  have hsdiveq : (a.bv.sdiv b.bv).toInt = a.val.tdiv b.val := by
    rw [BitVec.toInt_sdiv_of_ne_or_ne a.bv b.bv (Or.inr hbne1)]
    rfl
  have hrng : -2 ^ 63 ≤ a.val.tdiv b.val ∧ a.val.tdiv b.val < 2 ^ 63 := by
    have hbd := Int.natAbs_tdiv_le_natAbs a.val b.val
    have habs : |a.val.tdiv b.val| ≤ |a.val| := by
      have := Int.abs_eq_natAbs (a.val.tdiv b.val)
      have h2 := Int.abs_eq_natAbs a.val
      rw [this, h2]; exact_mod_cast hbd
    have hle := abs_le.mp habs
    have ha := val_lt a
    have ha2 := neg_val_le a
    have habslt2 : |a.val| ≤ 2 ^ 63 := abs_le.mpr ⟨by omega, by omega⟩
    refine ⟨?_, ?_⟩
    · nlinarith [hle.1, habslt2]
    · rcases lt_or_ge 0 a.val with hpos | hnonpos
      · have heq : |a.val| = a.val := abs_of_pos hpos
        have : a.val.tdiv b.val ≤ a.val := by
          rcases le_or_gt 1 b.val with hb1 | hb0
          · exact Int.tdiv_le_self b.val (by omega)
          · omega
        nlinarith [this, ha]
      · have hqnonpos : a.val.tdiv b.val ≤ 0 := by
          have hnn : 0 ≤ (-a.val).tdiv b.val := Int.tdiv_nonneg (by omega) (by omega)
          rw [Int.neg_tdiv] at hnn
          omega
        omega
  have hcore : (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
      (a.val.tdiv b.val) hrng).bv.toInt = a.val.tdiv b.val :=
    val_ofIntCore (x := a.val.tdiv b.val) hrng
  show (a.bv.sdiv b.bv).toInt = (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
      (a.val.tdiv b.val) hrng).bv.toInt
  rw [hsdiveq, hcore]

end Dev

end -- Aegis.AverageValue.Correctness

/-!
# Specifications of `Aegis.AverageValue.average_value`

LeetCode problem `average-value-of-even-numbers-that-are-divisible-by-three`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.AverageValue

def Qualifies (x : Std.I64) : Prop := x.val % 2 = 0 ∧ x.val % 3 = 0

instance instDecidableQualifies (x : Std.I64) : Decidable (Qualifies x) := by
  unfold Qualifies
  infer_instance

def qualifyingList (nums : Slice Std.I64) : List Std.I64 :=
  nums.val.filter (fun x => decide (Qualifies x))

def qualifyingCount (nums : Slice Std.I64) : Nat :=
  (qualifyingList nums).length

def qualifyingSum (nums : Slice Std.I64) : Int :=
  ((qualifyingList nums).map (fun x => x.val)).sum

def totalSum (nums : Slice Std.I64) : Int :=
  (nums.val.map (fun x => x.val)).sum

/-- The function returns a result r and does not fail. Let C be the number of indices i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3, and let S be the sum of nums[i] over exactly those indices. If C = 0 then r = 0. If C > 0 then r = floor(S / C), i.e. the greatest integer not exceeding the exact average of those C values.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_1 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      (qualifyingCount nums = 0 → r.val = 0) ∧
      (0 < qualifyingCount nums →
        r.val = qualifyingSum nums / (qualifyingCount nums : Int)) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      (qualifyingCount nums = 0 → r.val = 0) ∧
      (0 < qualifyingCount nums →
        r.val = qualifyingSum nums / (qualifyingCount nums : Int))) := by
  sorry

/-- For every input satisfying the preconditions, the function returns a result r and does not fail (no panic, out-of-bounds access, or arithmetic overflow).
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_2 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000) :
    ∃ r : Std.I64, Aegis.AverageValue.average_value nums = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000), ∃ r : Std.I64, Aegis.AverageValue.average_value nums = ok r) := by
  sorry

/-- Whenever the function returns a result r, 0 <= r <= 1000.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_3 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000) :
    ∀ r : Std.I64, Aegis.AverageValue.average_value nums = ok r →
      0 ≤ r.val ∧ r.val ≤ 1000 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000), ∀ r : Std.I64, Aegis.AverageValue.average_value nums = ok r →
      0 ≤ r.val ∧ r.val ≤ 1000) := by
  sorry

/-- The function returns a result r and r = 0 if and only if there is no index i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_4 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      (r.val = 0 ↔ qualifyingCount nums = 0) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      (r.val = 0 ↔ qualifyingCount nums = 0)) := by
  sorry

/-- Whenever the function returns a result r, either r = 0 or r >= 6; equivalently, r is never an integer from 1 through 5.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_5 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000) :
    ∀ r : Std.I64, Aegis.AverageValue.average_value nums = ok r →
      r.val = 0 ∨ 6 ≤ r.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000), ∀ r : Std.I64, Aegis.AverageValue.average_value nums = ok r →
      r.val = 0 ∨ 6 ≤ r.val) := by
  sorry

/-- Let C be the number of indices i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3. If C > 0, let m be the minimum and M the maximum of the set { nums[i] | 0 <= i < len(nums), nums[i] is even and divisible by 3 }. Then the function returns a result r and m <= r <= M.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_6 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hC : 0 < qualifyingCount nums) (m M : Int)
    (hm_lb : ∀ x ∈ qualifyingList nums, m ≤ x.val)
    (hm_attained : ∃ x ∈ qualifyingList nums, x.val = m)
    (hM_ub : ∀ x ∈ qualifyingList nums, x.val ≤ M)
    (hM_attained : ∃ x ∈ qualifyingList nums, x.val = M) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧ m ≤ r.val ∧ r.val ≤ M := by
  -- value bounds for every element of the list
  have hval : ∀ y ∈ nums.val, 1 ≤ y.val ∧ y.val ≤ 1000 := by
    intro y hy
    rw [List.mem_iff_getElem] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact hrange ⟨i, hi⟩
  -- relate suffix sum/count at index 0 to the qualifying definitions
  have hsum0 : Dev.sSum nums 0 = qualifyingSum nums := by
    unfold Dev.sSum qualifyingSum qualifyingList
    rfl
  have hcount0 : Dev.sCount nums 0 = qualifyingCount nums := by
    unfold Dev.sCount qualifyingCount qualifyingList
    rfl
  -- run the loop correctness lemma from index 0
  obtain ⟨s', c', hloop, hs', hc'⟩ :=
    Dev.average_value_loop_suffix nums hval hlen_le nums.val.length
      (0#usize) (0#i64) (0#i64) (by simp) ⟨by simp, by simp, by simp, by simp⟩
  -- the count is positive, so the result branch takes the division
  have hidx0 : ((0#usize : Std.Usize) : Nat) = 0 := rfl
  have hcount_val : (c'.val : ℤ) = (qualifyingCount nums : ℤ) := by
    rw [hc', hidx0, hcount0]; simp
  have hcne : c' ≠ (0#i64 : Std.I64) := by
    intro h0
    rw [h0] at hcount_val
    have hz : (0#i64 : Std.I64).val = 0 := rfl
    rw [hz] at hcount_val
    have : (qualifyingCount nums : ℤ) = 0 := hcount_val.symm
    exact absurd (by exact_mod_cast this) (by omega)
  -- unfold average_value; the result is the monadic division s' / c'
  have havg_eq : Aegis.AverageValue.average_value nums = s' / c' := by
    unfold Aegis.AverageValue.average_value
    rw [show Aegis.AverageValue.average_value_loop nums (0#i64) (0#i64) (0#usize) =
        Aegis.AverageValue.average_value_loop nums 0#i64 0#i64 0#usize from rfl, hloop]
    simp only [bind_ok]
    exact dif_neg hcne
  -- the division yields a single I64 value via div_bridge
  have hbpos : 0 < c'.val := by
    have : (0 : ℤ) < (c'.val : ℤ) := by rw [hcount_val]; exact_mod_cast hC
    exact_mod_cast this
  set r0 : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
    (s'.val.tdiv c'.val)
    (by
      have hnb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
      rw [hnb]
      have ha := Dev.val_lt s'
      have ha2 := Dev.neg_val_le s'
      have hbd := Int.natAbs_tdiv_le_natAbs s'.val c'.val
      have habs : |s'.val.tdiv c'.val| ≤ |s'.val| := by
        have := Int.abs_eq_natAbs (s'.val.tdiv c'.val)
        have h2 := Int.abs_eq_natAbs s'.val
        rw [this, h2]; exact_mod_cast hbd
      have hle := abs_le.mp habs
      have habslt2 : |s'.val| ≤ 2 ^ 63 := abs_le.mpr ⟨by omega, by omega⟩
      have h63 : (2:ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
      rw [h63]
      refine ⟨?_, ?_⟩
      · nlinarith [hle.1, habslt2]
      · rcases lt_or_ge 0 s'.val with hpos | hnonpos
        · have heq : |s'.val| = s'.val := abs_of_pos hpos
          have hle_self : s'.val.tdiv c'.val ≤ s'.val := by
            rcases le_or_gt 1 c'.val with hb1 | hb0
            · exact Int.tdiv_le_self c'.val (by omega)
            · omega
          nlinarith [hle_self, ha]
        · have hqnonpos : s'.val.tdiv c'.val ≤ 0 := by
            have hnn : 0 ≤ (-s'.val).tdiv c'.val :=
              Int.tdiv_nonneg (by omega) (by omega)
            rw [Int.neg_tdiv] at hnn
            omega
          omega) with hr0_def
  have havg : Aegis.AverageValue.average_value nums = ok r0 := by
    rw [havg_eq, Dev.div_bridge s' c' hbpos, hr0_def]
  have hr0val : r0.val = s'.val.tdiv c'.val := by
    rw [hr0_def]; exact Dev.val_ofIntCore _ _
  -- set up the division bounds
  set C : ℤ := (qualifyingCount nums : ℤ) with hC_def
  set S : ℤ := s'.val with hS_def
  have hCpos : 0 < C := by rw [hC_def]; exact_mod_cast hC
  -- the mapped list of qualifying values
  set L : List ℤ := (qualifyingList nums).map (fun x => x.val) with hL_def
  have hLsum : L.sum = S := by
    have h1 : L.sum = qualifyingSum nums := rfl
    rw [h1, ← hsum0, hs', hidx0]
    simp
  have hLlen : L.length = qualifyingCount nums := by
    rw [hL_def, List.length_map]; rfl
  -- every element of L is bounded by m and M
  have hLbound_lb : ∀ y ∈ L, m ≤ y := by
    intro y hy
    rw [hL_def, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hm_lb x hx
  have hLbound_ub : ∀ y ∈ L, y ≤ M := by
    intro y hy
    rw [hL_def, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hM_ub x hx
  -- sum bounds
  have hupper : L.sum ≤ (L.length : ℤ) * M := by
    have := List.sum_le_card_nsmul L M hLbound_ub
    simpa [nsmul_eq_mul, mul_comm] using this
  have hlower : (L.length : ℤ) * m ≤ L.sum := by
    have hneg := List.sum_le_card_nsmul (L.map (fun y => -y)) (-m) (by
      intro z hz
      rw [List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact neg_le_neg (hLbound_lb y hy))
    have hlenmap : (L.map (fun y => -y)).length = L.length := List.length_map _
    have hsummap : (L.map (fun y => -y)).sum = -(L.sum) := by
      induction L with
      | nil => simp
      | cons a t ih => simp [ih]; ring
    simp only [hlenmap, hsummap, nsmul_eq_mul] at hneg
    nlinarith [hneg]
  -- S is nonnegative (sum of positive qualifying values)
  have hLpos : ∀ y ∈ L, 1 ≤ y := by
    intro y hy
    rw [hL_def, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hxmem : x ∈ nums.val := List.mem_of_mem_filter hx
    exact (hval x hxmem).1
  have hSnonneg : 0 ≤ S := by
    rw [← hLsum]
    exact List.sum_nonneg (fun y hy => le_trans (by norm_num) (hLpos y hy))
  -- relate r0.val to the truncated quotient
  have hcval_eq : (c'.val : ℤ) = C := hcount_val
  have hr0val_int : r0.val = S.tdiv C := by
    rw [hr0val, hS_def, hcval_eq]
  refine ⟨r0, havg, ?_, ?_⟩
  · -- m ≤ r0.val
    have hmc : m * C ≤ S := by
      rw [hC_def, ← hLlen]
      have := hlower
      nlinarith [this]
    rw [hr0val_int]
    exact Int.le_tdiv_of_mul_le hCpos hmc
  · -- r0.val ≤ M
    have hmC : S ≤ M * C := by
      rw [hC_def, ← hLlen]
      have := hupper
      nlinarith [this]
    rw [hr0val_int]
    have hbound := Int.tdiv_le_of_le_mul hCpos hmC
    simp only [if_pos hSnonneg, add_zero] at hbound
    exact hbound

theorem spec_6_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hC : 0 < qualifyingCount nums) (m M : Int)
    (hm_lb : ∀ x ∈ qualifyingList nums, m ≤ x.val)
    (hm_attained : ∃ x ∈ qualifyingList nums, x.val = m)
    (hM_ub : ∀ x ∈ qualifyingList nums, x.val ≤ M)
    (hM_attained : ∃ x ∈ qualifyingList nums, x.val = M), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧ m ≤ r.val ∧ r.val ≤ M) := by
  sorry

/-- Let C be the number of indices i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3, and let S be the sum of nums[i] over exactly those indices. If C > 0, the function returns a result r and there exists an integer t with 0 <= t < C such that S = r*C + t.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_7 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hC : 0 < qualifyingCount nums) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∃ t : Int,
        0 ≤ t ∧ t < (qualifyingCount nums : Int) ∧
          qualifyingSum nums = r.val * (qualifyingCount nums : Int) + t := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hC : 0 < qualifyingCount nums), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∃ t : Int,
        0 ≤ t ∧ t < (qualifyingCount nums : Int) ∧
          qualifyingSum nums = r.val * (qualifyingCount nums : Int) + t) := by
  sorry

/-- Let r be the result of the function on nums. For every slice nums' that is a permutation (reordering) of nums, the function returns a result r' on nums' and r' = r.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_8 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∀ (nums' : Slice Std.I64), nums'.val.Perm nums.val →
        ∃ r' : Std.I64, Aegis.AverageValue.average_value nums' = ok r' ∧ r' = r := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∀ (nums' : Slice Std.I64), nums'.val.Perm nums.val →
        ∃ r' : Std.I64, Aegis.AverageValue.average_value nums' = ok r' ∧ r' = r) := by
  sorry

/-- For every index j with 0 <= j < len(nums) such that nums[j] is not even or not divisible by 3, let nums' be the slice obtained from nums by deleting the entry at index j. Then the function returns results r on nums and r' on nums', and r' = r.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000, and len(nums) >= 2. -/
theorem spec_9 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hlen_two : 2 ≤ nums.val.length) :
    ∀ (j : Fin nums.val.length), ¬ Qualifies (nums.val.get j) →
      ∀ (nums' : Slice Std.I64), nums'.val = nums.val.eraseIdx j.1 →
        ∃ r : Std.I64, ∃ r' : Std.I64,
          Aegis.AverageValue.average_value nums = ok r ∧
          Aegis.AverageValue.average_value nums' = ok r' ∧ r'.val = r.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hlen_two : 2 ≤ nums.val.length), ∀ (j : Fin nums.val.length), ¬ Qualifies (nums.val.get j) →
      ∀ (nums' : Slice Std.I64), nums'.val = nums.val.eraseIdx j.1 →
        ∃ r : Std.I64, ∃ r' : Std.I64,
          Aegis.AverageValue.average_value nums = ok r ∧
          Aegis.AverageValue.average_value nums' = ok r' ∧ r'.val = r.val) := by
  sorry

/-- The function returns a result r and r = floor((sum of all nums[i] for 0 <= i < len(nums)) / len(nums)).
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000, and for every integer i with 0 <= i < len(nums), nums[i] is even and divisible by 3. -/
theorem spec_10 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hall : ∀ (i : Fin nums.val.length), Qualifies (nums.val.get i)) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      r.val = totalSum nums / (nums.val.length : Int) := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hall : ∀ (i : Fin nums.val.length), Qualifies (nums.val.get i)), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      r.val = totalSum nums / (nums.val.length : Int)) := by
  sorry

/-- The function returns a result r and r = nums[j], where j is that unique qualifying index.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000, and there is exactly one index j with 0 <= j < len(nums) such that nums[j] is even and divisible by 3. -/
theorem spec_11 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (huniq : ∃ (j : Fin nums.val.length),
      Qualifies (nums.val.get j) ∧
        ∀ (k : Fin nums.val.length), Qualifies (nums.val.get k) → k = j) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∀ (j : Fin nums.val.length), Qualifies (nums.val.get j) →
        r.val = (nums.val.get j).val := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (huniq : ∃ (j : Fin nums.val.length),
      Qualifies (nums.val.get j) ∧
        ∀ (k : Fin nums.val.length), Qualifies (nums.val.get k) → k = j), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∀ (j : Fin nums.val.length), Qualifies (nums.val.get j) →
        r.val = (nums.val.get j).val) := by
  sorry

/-- The function returns a result r and there exists an index i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3 and nums[i] >= r.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000, and there exists an index i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3. -/
theorem spec_12 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hex : ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i)) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i) ∧ r.val ≤ (nums.val.get i).val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hex : ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i)), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i) ∧ r.val ≤ (nums.val.get i).val) := by
  sorry

/-- The function returns a result r and there exists an index j with 0 <= j < len(nums) such that nums[j] is even and divisible by 3 and nums[j] <= r.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000, and there exists an index i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3. -/
theorem spec_13 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hex : ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i)) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∃ (j : Fin nums.val.length), Qualifies (nums.val.get j) ∧ (nums.val.get j).val ≤ r.val := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hex : ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i)), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∃ (j : Fin nums.val.length), Qualifies (nums.val.get j) ∧ (nums.val.get j).val ≤ r.val) := by
  sorry

/-- The function returns a result r and: if nums[0] is even and divisible by 3 then r = nums[0]; otherwise r = 0.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000, and len(nums) = 1. -/
theorem spec_14 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hlen_one : nums.val.length = 1) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      (Qualifies (nums.val.get ⟨0, by omega⟩) →
        r.val = (nums.val.get ⟨0, by omega⟩).val) ∧
      (¬ Qualifies (nums.val.get ⟨0, by omega⟩) → r.val = 0) := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hlen_one : nums.val.length = 1), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      (Qualifies (nums.val.get ⟨0, by omega⟩) →
        r.val = (nums.val.get ⟨0, by omega⟩).val) ∧
      (¬ Qualifies (nums.val.get ⟨0, by omega⟩) → r.val = 0)) := by
  sorry

/-- The function returns a result r and r = v.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000, there exists at least one index i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3, and there exists an integer v such that for every index i with 0 <= i < len(nums) satisfying that nums[i] is even and divisible by 3, nums[i] = v. -/
theorem spec_15 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hex : ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i))
    (hv : ∃ v : Int,
      ∀ (i : Fin nums.val.length), Qualifies (nums.val.get i) → (nums.val.get i).val = v) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∀ v : Int,
        (∀ (i : Fin nums.val.length), Qualifies (nums.val.get i) → (nums.val.get i).val = v) →
          r.val = v := by
  sorry

theorem spec_15_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hex : ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i))
    (hv : ∃ v : Int,
      ∀ (i : Fin nums.val.length), Qualifies (nums.val.get i) → (nums.val.get i).val = v), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∀ v : Int,
        (∀ (i : Fin nums.val.length), Qualifies (nums.val.get i) → (nums.val.get i).val = v) →
          r.val = v) := by
  sorry

end AegisSpec.AverageValue
