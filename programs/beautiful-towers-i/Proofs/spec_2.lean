import Aegis.MaximumSumOfHeights.Code.Funs

/-
Proof of `spec_2` (beautiful-towers-i).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaximumSumOfHeights.HeightsHelpers

/-!
# Helper lemmas for `maximum_sum_of_heights`

These establish that the loops defining `maximum_sum_of_heights` always terminate
successfully (return `ok`) when the loop indices stay within bounds.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.MaximumSumOfHeights

namespace AegisSpec.MaximumSumOfHeights

example : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by rfl
example : (1000 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
  have h : UScalarTy.Usize.numBits = (↑(System.Platform.getNumBits ()) : ℕ) := rfl
  rw [h]
  obtain ⟨v, hv⟩ := System.Platform.getNumBits ()
  rcases hv with h | h <;> subst h <;> norm_num

/-- General unfolding equation for the Aeneas `loop` combinator. -/
theorem loop_eq {α β : Type} (body : α → Result (ControlFlow α β)) (init : α) :
    loop body init = (do let r ← body init; match r with
      | cont x => loop body x
      | done x => ok x) := by
  conv_lhs => unfold loop
  rfl

/-- A general termination lemma: a `loop` whose body never errors and whose measure
strictly decreases on every `cont` step returns `ok`. -/
theorem loop_returnsOk {α β : Type} (body : α → Result (ControlFlow α β))
    (init : α) (μ : α → ℕ)
    (hcase : ∀ x, (∃ y, body x = ok (done y)) ∨
        (∃ x', body x = ok (cont x') ∧ μ x' < μ x)) :
    ∃ r, loop body init = ok r := by
  have key : ∀ n, ∀ x, μ x ≤ n → ∃ r, loop body x = ok r := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      rw [loop_eq]
      rcases hcase x with ⟨y, hy⟩ | ⟨x', hx', hlt⟩
      · rw [hy]
        exact ⟨y, bind_tc_ok (done y) (fun r => match r with
          | cont x => loop body x
          | done x => ok x)⟩
      · rw [hx']
        have hlt'n : μ x' < n := lt_of_lt_of_le hlt hx
        obtain ⟨r, hr⟩ := ih (μ x') hlt'n x' le_rfl
        refine ⟨r, ?_⟩
        have := bind_tc_ok (cont x') (fun r => match r with
          | cont x => loop body x
          | done x => ok x)
        exact this.trans hr
  exact key (μ init) init le_rfl

/-- Invariant version of `loop_returnsOk`: an invariant predicate `P` on the state,
with `P init`, and every step either terminating or continuing to a state with
smaller measure satisfying `P`. -/
theorem loop_returnsOk_inv {α β : Type} (body : α → Result (ControlFlow α β))
    (init : α) (μ : α → ℕ) (P : α → Prop) (hP : P init)
    (hcase : ∀ x, P x → (∃ y, body x = ok (done y)) ∨
        (∃ x', body x = ok (cont x') ∧ P x' ∧ μ x' < μ x)) :
    ∃ r, loop body init = ok r := by
  have key : ∀ n, ∀ x, P x → μ x ≤ n → ∃ r, loop body x = ok r := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hxP hx
      rw [loop_eq]
      rcases hcase x hxP with ⟨y, hy⟩ | ⟨x', hx', hx'P, hlt⟩
      · rw [hy]
        exact ⟨y, bind_tc_ok (done y) (fun r => match r with
          | cont x => loop body x
          | done x => ok x)⟩
      · rw [hx']
        have hlt'n : μ x' < n := lt_of_lt_of_le hlt hx
        obtain ⟨r, hr⟩ := ih (μ x') hlt'n x' hx'P le_rfl
        refine ⟨r, ?_⟩
        have := bind_tc_ok (cont x') (fun r => match r with
          | cont x => loop body x
          | done x => ok x)
        exact this.trans hr
  exact key (μ init) init hP le_rfl

/-- Invariant version of `loop_returnsOk` that also establishes a property `Q` of the
result, witnessed by the invariant `P` at the terminating state. -/
theorem loop_returnsOk_inv_res {α β : Type} (body : α → Result (ControlFlow α β))
    (init : α) (μ : α → ℕ) (P : α → Prop) (Q : β → Prop) (hP : P init)
    (hcase : ∀ x, P x → (∃ y, body x = ok (done y) ∧ Q y) ∨
        (∃ x', body x = ok (cont x') ∧ P x' ∧ μ x' < μ x)) :
    ∃ r, loop body init = ok r ∧ Q r := by
  have key : ∀ n, ∀ x, P x → μ x ≤ n → ∃ r, loop body x = ok r ∧ Q r := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hxP hx
      rw [loop_eq]
      rcases hcase x hxP with ⟨y, hy, hQ⟩ | ⟨x', hx', hx'P, hlt⟩
      · rw [hy]
        exact ⟨y, bind_tc_ok (done y) (fun r => match r with
          | cont x => loop body x
          | done x => ok x), hQ⟩
      · rw [hx']
        have hlt'n : μ x' < n := lt_of_lt_of_le hlt hx
        obtain ⟨r, hr, hQr⟩ := ih (μ x') hlt'n x' hx'P le_rfl
        refine ⟨r, ?_, hQr⟩
        have := bind_tc_ok (cont x') (fun r => match r with
          | cont x => loop body x
          | done x => ok x)
        exact this.trans hr
  exact key (μ init) init hP le_rfl

/-- Subtracting one from an in-bounds `Usize` returns `ok` with the expected value. -/
theorem sub_one_eq (i : Std.Usize) (hi : 1 ≤ (↑i : ℕ)) (hc : (↑i : ℕ) ≤ UScalar.cMax UScalarTy.Usize) :
    ∃ v : UScalar UScalarTy.Usize,
      (i - UScalar.ofNat (ty := UScalarTy.Usize) (1:ℕ) (by decide)) = ok v ∧
      ((↑v : ℕ)) = (↑i : ℕ) - 1 := by
  refine ⟨UScalar.ofNat (ty := UScalarTy.Usize) ((↑i : ℕ) - 1) (by omega), ?_, ?_⟩
  · show UScalar.sub i (UScalar.ofNat (ty := UScalarTy.Usize) (1:ℕ) (by decide)) = _
    unfold Aeneas.Std.UScalar.sub
    rw [if_neg (by show ¬ ((↑i : ℕ) < 1); omega)]
    congr 1
    apply UScalar.val_eq_imp_iff.mpr
    show (BitVec.ofNat UScalarTy.Usize.numBits ((↑i:ℕ) - ↑(UScalar.ofNat 1 _))).toNat
      = (UScalar.ofNat (ty := UScalarTy.Usize) ((↑i:ℕ) - 1) _).bv.toNat
    rw [BitVec.toNat_ofNat]
    show ((↑i:ℕ) - ↑(UScalar.ofNat 1 _) ) % (2 ^ UScalarTy.Usize.numBits) = (↑i:ℕ) - 1
    have h1 : (↑(UScalar.ofNat (ty := UScalarTy.Usize) (1:ℕ) (by decide)) : ℕ) = 1 := rfl
    rw [h1]
    have hlt : (↑i:ℕ) - 1 < 2 ^ UScalarTy.Usize.numBits := by
      have := UScalar.hmax i
      omega
    rw [Nat.mod_eq_of_lt hlt]
  · rfl

/-- Adding one to a small `Usize` returns `ok` with the expected value. -/
theorem add_one_eq (j : Std.Usize) (hb : (↑j : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ v : UScalar UScalarTy.Usize,
      (j + UScalar.ofNat (ty := UScalarTy.Usize) (1:ℕ) (by decide)) = ok v ∧
      ((↑v : ℕ)) = (↑j : ℕ) + 1 := by
  refine ⟨UScalar.ofNatCore ((↑j:ℕ) + 1) (by omega), ?_, ?_⟩
  · show UScalar.add j (UScalar.ofNat (ty := UScalarTy.Usize) (1:ℕ) (by decide)) = _
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    rw [dif_pos (by rw [UScalar.check_bounds_eq_inBounds]; exact hb)]
    rfl
  · rfl

/-- Adding two in-bounds `I64`s returns `ok` with the expected value. -/
theorem i64_add_eq (a b : Std.I64)
    (hl : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (a + b : ℤ))
    (hu : (a + b : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1)) :
    ∃ r : Std.I64, (a + b) = ok r ∧ (↑r : ℤ) = a + b := by
  refine ⟨IScalar.ofIntCore (a + b) ⟨hl, hu⟩, ?_, ?_⟩
  · show IScalar.add a b = _
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos (by rw [IScalar.check_bounds_eq_inBounds]; omega)]
    rfl
  · exact IScalar.ofInt_val_eq ⟨hl, hu⟩

/-- In-bounds indexing returns `ok`. -/
theorem index_usize_eq_ok {α : Type} (v : Slice α) (i : Usize) (h : i < v.len) :
    Slice.index_usize v i = ok (v[i]) := by
  unfold Slice.index_usize
  have hb : (i : Nat) < (↑v : List α).length := by simpa using h
  have hget : v[i]? = some v[i] := by
    show (↑v : List α)[(i:Nat)]? = some (↑v : List α)[(i:Nat)]
    exact List.getElem?_eq_getElem hb
  rw [hget]
  rfl

/-- Body equation for `loop0_loop0` when the index is positive and in bounds. -/
theorem loop0_loop0_body_pos (heights : Slice Std.I64) (total prev : Std.I64) (i : Std.Usize)
    (hi : 0 < (↑i : ℕ)) (w : Std.Usize)
    (hw : i - UScalar.ofNat (ty := UScalarTy.Usize) (1:ℕ) (by decide) = ok w)
    (hin : (↑w : ℕ) < heights.val.length) :
    maximum_sum_of_heights_loop0_loop0.body heights total prev i
      = (heights.index_usize w) >>= fun v =>
          (if v > prev then ok prev else ok v) >>= fun v1 =>
            (total + v1) >>= fun total1 => ok (cont (total1, v1, w)) := by
  unfold maximum_sum_of_heights_loop0_loop0.body
  rw [if_pos (show i > 0#usize from hi), hw]
  exact bind_tc_ok w (fun i1 => (heights.index_usize i1) >>= fun v =>
      (if v > prev then ok prev else ok v) >>= fun v1 =>
        (total + v1) >>= fun total1 => ok (cont (total1, v1, i1)))

/-- Body equation for `loop0_loop0` when the index is zero. -/
theorem loop0_loop0_body_zero (heights : Slice Std.I64) (total prev : Std.I64) (i : Std.Usize)
    (hi : ¬ (0 < (↑i : ℕ))) :
    maximum_sum_of_heights_loop0_loop0.body heights total prev i = ok (done total) := by
  unfold maximum_sum_of_heights_loop0_loop0.body
  rw [if_neg (show ¬ (i > 0#usize) from hi)]

/-- Body equation for `loop0_loop1` when `j < n`. -/
theorem loop0_loop1_body_lt (heights : Slice Std.I64) (n : Std.Usize) (total prev : Std.I64)
    (j : Std.Usize) (hj : (↑j : ℕ) < (↑n : ℕ)) :
    maximum_sum_of_heights_loop0_loop1.body heights n total prev j
      = (heights.index_usize j) >>= fun v =>
          (if v > prev then ok prev else ok v) >>= fun v1 =>
            (total + v1) >>= fun total1 =>
              (j + 1#usize) >>= fun j1 =>
                ok (cont (total1, v1, j1)) := by
  unfold maximum_sum_of_heights_loop0_loop1.body
  rw [if_pos (show j < n from hj)]
  rfl

/-- Body equation for `loop0_loop1` when `j ≥ n`. -/
theorem loop0_loop1_body_ge (heights : Slice Std.I64) (n : Std.Usize) (total prev : Std.I64)
    (j : Std.Usize) (hj : ¬ ((↑j : ℕ) < (↑n : ℕ))) :
    maximum_sum_of_heights_loop0_loop1.body heights n total prev j = ok (done total) := by
  unfold maximum_sum_of_heights_loop0_loop1.body
  rw [if_neg (show ¬ (j < n) from hj)]

/-- Body equation for `loop0` when `p < n`, reducing only the first indexing bind. -/
theorem loop0_body_lt (heights : Slice Std.I64) (n : Std.Usize) (ans : Std.I64) (p : Std.Usize)
    (hp : (↑p : ℕ) < (↑n : ℕ)) :
    maximum_sum_of_heights_loop0.body heights n ans p
      = (heights.index_usize p) >>= fun peak =>
          (maximum_sum_of_heights_loop0_loop0 heights peak peak p) >>= fun total =>
            ((p + 1#usize) >>= fun j =>
              (maximum_sum_of_heights_loop0_loop1 heights n total peak j) >>= fun total1 =>
                (if total1 > ans then ok total1 else ok ans) >>= fun ans1 =>
                  (p + 1#usize) >>= fun p1 => ok (cont (ans1, p1))) := by
  unfold maximum_sum_of_heights_loop0.body
  rw [if_pos (show p < n from hp)]
  rfl

/-- Body equation for `loop0` when `p ≥ n`. -/
theorem loop0_body_ge (heights : Slice Std.I64) (n : Std.Usize) (ans : Std.I64) (p : Std.Usize)
    (hp : ¬ ((↑p : ℕ) < (↑n : ℕ))) :
    maximum_sum_of_heights_loop0.body heights n ans p = ok (done ans) := by
  unfold maximum_sum_of_heights_loop0.body
  rw [if_neg (show ¬ (p < n) from hp)]

/-- Termination of `loop0_loop0` with invariant and value bound.  Here `p` is the fixed starting index. -/
theorem loop0_loop0_term (heights : Slice Std.I64) (p : Std.Usize)
    (h_len : heights.val.length ≤ 1000)
    (hp_len : (p : ℕ) ≤ heights.val.length)
    (h_bnd : ∀ (k : Nat), k < heights.val.length →
      (1 : ℤ) ≤ ((heights.val.getD k default : Std.I64) : ℤ) ∧
        ((heights.val.getD k default : Std.I64) : ℤ) ≤ (1000000000 : ℤ)) :
    ∀ (total prev : Std.I64) (i : Std.Usize),
      ((0 : ℤ) ≤ (total : ℤ) ∧ (total : ℤ) ≤ (((p : ℤ) + 1) - (i : ℤ)) * 1000000000 ∧
        (1 : ℤ) ≤ (prev : ℤ) ∧ (prev : ℤ) ≤ (1000000000 : ℤ) ∧ (i : ℕ) ≤ (p : ℕ) ∧
          (i : ℕ) ≤ heights.val.length) →
      ∃ r : Std.I64, maximum_sum_of_heights_loop0_loop0 heights total prev i = ok r ∧
        (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) ≤ ((p : ℤ) + 1) * 1000000000 := by
  intro total prev i hinv
  refine loop_returnsOk_inv_res
    (fun s => maximum_sum_of_heights_loop0_loop0.body heights s.1 s.2.1 s.2.2)
    (total, prev, i) (fun s => (s.2.2 : ℕ))
    (fun s => ((0 : ℤ) ≤ (s.1 : ℤ) ∧ (s.1 : ℤ) ≤ (((p : ℤ) + 1) - (s.2.2 : ℤ)) * 1000000000 ∧
      (1 : ℤ) ≤ (s.2.1 : ℤ) ∧ (s.2.1 : ℤ) ≤ (1000000000 : ℤ) ∧ (s.2.2 : ℕ) ≤ (p : ℕ) ∧
        (s.2.2 : ℕ) ≤ heights.val.length))
    (fun r => (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) ≤ ((p : ℤ) + 1) * 1000000000)
    hinv ?_
  intro s hs
  obtain ⟨ht0, htb, hp1, hpb, hip, hil⟩ := hs
  have hbits : IScalarTy.I64.numBits = 64 := rfl
  have hp1000 : ((p : ℕ) : ℤ) ≤ 1000 := by
    have h2 : (p : ℕ) ≤ 1000 := le_trans hp_len h_len
    exact_mod_cast h2
  by_cases hi : 0 < (s.2.2 : ℕ)
  · -- positive index: continue
    right
    have hbnd2 : (s.2.2 : ℕ) ≤ UScalar.cMax UScalarTy.Usize := by
      have hc : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := rfl
      rw [hc]
      omega
    obtain ⟨w, hw, hwval⟩ := sub_one_eq s.2.2 hi hbnd2
    have hwl : (w : ℕ) < heights.val.length := by
      have h1 : (w : ℕ) = (s.2.2 : ℕ) - 1 := hwval
      omega
    have hwlS : (w : ℕ) < heights.len := hwl
    -- bounds on the new value
    obtain ⟨hv1, hv2⟩ := h_bnd w hwl
    have hwvalz : ((w : ℕ) : ℤ) = ((s.2.2 : ℕ) : ℤ) - 1 := by
      have h := hwval
      have : ((w : ℕ) : ℤ) = (((s.2.2 : ℕ) - 1 : ℕ) : ℤ) := by exact_mod_cast h
      rw [this]; omega
    -- value of the new element, in [1, 1e9]
    have hveq : heights[w] = heights.val.getD w default := by
      have h1 : heights[w] = heights.val[(w : ℕ)] := rfl
      have h2 : heights.val[(w : ℕ)] = heights.val.getD (w : ℕ) default :=
        List.getElem_eq_getD default
      rw [h1, h2]
    set v : Std.I64 := heights.val.getD w default with hvdef
    have hv1' : (1 : ℤ) ≤ ((v : Std.I64) : ℤ) := hv1
    have hv2' : ((v : Std.I64) : ℤ) ≤ (1000000000 : ℤ) := hv2
    by_cases hvp : v > s.2.1
    · -- v1 = prev
      have hadd := i64_add_eq s.1 s.2.1
        (by rw [hbits]; norm_num; push_cast; omega)
        (by rw [hbits]; norm_num; push_cast; omega)
      obtain ⟨r, hr, hrval⟩ := hadd
      have hwle : (w : ℕ) ≤ (p : ℕ) := by
        have : ((w : ℕ) : ℤ) ≤ ((p : ℕ) : ℤ) := by omega
        exact_mod_cast this
      have hr0 : (0 : ℤ) ≤ (r : ℤ) := by push_cast [hrval]; omega
      have hi1 : (1 : ℤ) ≤ ((s.2.2 : ℕ) : ℤ) := by exact_mod_cast hi
      have hrb : (r : ℤ) ≤ ((p : ℤ) + 1) * 1000000000 := by
        push_cast [hrval]
        nlinarith [htb, hpb, hi1, hp1000]
      refine ⟨(r, s.2.1, w), ?_, ?_, ?_⟩
      · rw [loop0_loop0_body_pos heights s.1 s.2.1 s.2.2 hi w hw hwl,
          index_usize_eq_ok heights w hwlS, hveq]
        simp only [bind_tc_ok, if_pos hvp]
        rw [hr]
        simp only [bind_tc_ok]
      · refine ⟨hr0, ?_, hp1, hpb, hwle, le_of_lt hwl⟩
        push_cast [hrval]
        nlinarith [htb, hpb, hwvalz, hi1]
      · show (w : ℕ) < (s.2.2 : ℕ); omega
    · -- v1 = v
      have hadd := i64_add_eq s.1 v
        (by rw [hbits]; norm_num; push_cast; omega)
        (by rw [hbits]; norm_num; push_cast; omega)
      obtain ⟨r, hr, hrval⟩ := hadd
      have hwle : (w : ℕ) ≤ (p : ℕ) := by
        have : ((w : ℕ) : ℤ) ≤ ((p : ℕ) : ℤ) := by omega
        exact_mod_cast this
      have hr0 : (0 : ℤ) ≤ (r : ℤ) := by push_cast [hrval]; omega
      have hi1 : (1 : ℤ) ≤ ((s.2.2 : ℕ) : ℤ) := by exact_mod_cast hi
      have hrb : (r : ℤ) ≤ ((p : ℤ) + 1) * 1000000000 := by
        push_cast [hrval]
        nlinarith [htb, hpb, hi1, hp1000]
      refine ⟨(r, v, w), ?_, ?_, ?_⟩
      · rw [loop0_loop0_body_pos heights s.1 s.2.1 s.2.2 hi w hw hwl,
          index_usize_eq_ok heights w hwlS, hveq]
        simp only [bind_tc_ok, if_neg hvp]
        rw [hr]
        simp only [bind_tc_ok]
      · refine ⟨hr0, ?_, hv1', hv2', hwle, le_of_lt hwl⟩
        push_cast [hrval]
        nlinarith [htb, hpb, hwvalz, hi1]
      · show (w : ℕ) < (s.2.2 : ℕ); omega
  · -- zero index: terminate
    left
    rw [loop0_loop0_body_zero heights s.1 s.2.1 s.2.2 hi]
    have hi0 : ((s.2.2 : ℕ) : ℤ) = 0 := by
      have : ¬ (0 < (s.2.2 : ℕ)) := hi
      omega
    refine ⟨s.1, rfl, ht0, ?_⟩
    push_cast
    push_cast at htb
    omega

/-- Termination of `loop0_loop1` with invariant and value bound.  Here `n` is the
fixed upper bound for the index `j`. -/
theorem loop0_loop1_term (heights : Slice Std.I64) (n : Std.Usize)
    (h_len : heights.val.length ≤ 1000)
    (hn_len : (n : ℕ) ≤ heights.val.length)
    (h_bnd : ∀ (k : Nat), k < heights.val.length →
      (1 : ℤ) ≤ ((heights.val.getD k default : Std.I64) : ℤ) ∧
        ((heights.val.getD k default : Std.I64) : ℤ) ≤ (1000000000 : ℤ)) :
    ∀ (total prev : Std.I64) (j : Std.Usize),
      ((0 : ℤ) ≤ (total : ℤ) ∧ (total : ℤ) ≤ (((j : ℕ) : ℤ)) * 1000000000 ∧
        (1 : ℤ) ≤ (prev : ℤ) ∧ (prev : ℤ) ≤ (1000000000 : ℤ) ∧ (j : ℕ) ≤ heights.val.length) →
      ∃ r : Std.I64, maximum_sum_of_heights_loop0_loop1 heights n total prev j = ok r ∧
        (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) ≤ ((heights.val.length : ℤ)) * 1000000000 := by
  intro total prev j hinv
  refine loop_returnsOk_inv_res
    (fun s => maximum_sum_of_heights_loop0_loop1.body heights n s.1 s.2.1 s.2.2)
    (total, prev, j) (fun s => (n : ℕ) - (s.2.2 : ℕ))
    (fun s => ((0 : ℤ) ≤ (s.1 : ℤ) ∧ (s.1 : ℤ) ≤ (((s.2.2 : ℕ) : ℤ)) * 1000000000 ∧
      (1 : ℤ) ≤ (s.2.1 : ℤ) ∧ (s.2.1 : ℤ) ≤ (1000000000 : ℤ) ∧ (s.2.2 : ℕ) ≤ heights.val.length))
    (fun r => (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) ≤ ((heights.val.length : ℤ)) * 1000000000)
    hinv ?_
  intro s hs
  obtain ⟨ht0, htb, hp1, hpb, hjl⟩ := hs
  have hbits : IScalarTy.I64.numBits = 64 := rfl
  have hl1000 : (heights.val.length : ℤ) ≤ 1000 := by exact_mod_cast h_len
  have hbnd2 : (↑s.2.2 : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have hbitsU : (1001 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
      have h : UScalarTy.Usize.numBits = (↑(System.Platform.getNumBits ()) : ℕ) := rfl
      rw [h]
      obtain ⟨v, hv⟩ := System.Platform.getNumBits ()
      rcases hv with h | h <;> subst h <;> norm_num
    have h2 : (s.2.2 : ℕ) ≤ heights.val.length := hjl
    have h3 : heights.val.length ≤ 1000 := h_len
    have hsle : (s.2.2 : ℕ) + 1 ≤ 1001 := by omega
    exact lt_of_le_of_lt hsle hbitsU
  by_cases hj : (s.2.2 : ℕ) < (n : ℕ)
  · -- j < n: continue
    right
    have hjlen : (s.2.2 : ℕ) < heights.val.length := lt_of_lt_of_le hj hn_len
    -- bounds on the new value
    obtain ⟨hv1, hv2⟩ := h_bnd (s.2.2) hjlen
    have hveq : heights[s.2.2] = heights.val.getD (s.2.2) default := by
      have h1 : heights[s.2.2] = heights.val[(s.2.2 : ℕ)] := rfl
      have h2 : heights.val[(s.2.2 : ℕ)] = heights.val.getD (s.2.2 : ℕ) default :=
        List.getElem_eq_getD default
      rw [h1, h2]
    have hv1' : (1 : ℤ) ≤ ((heights.val.getD (s.2.2) default : Std.I64) : ℤ) := hv1
    have hv2' : ((heights.val.getD (s.2.2) default : Std.I64) : ℤ) ≤ (1000000000 : ℤ) := hv2
    set v : Std.I64 := heights.val.getD (s.2.2) default with hvdef
    -- the successor index value
    obtain ⟨ws, hws_eq, hws_val⟩ := add_one_eq s.2.2 hbnd2
    have hws_nat : ((ws : Std.Usize) : ℕ) = (s.2.2 : ℕ) + 1 := hws_val
    by_cases hvp : v > s.2.1
    · -- v1 = prev
      have hadd := i64_add_eq s.1 s.2.1
        (by rw [hbits]; norm_num; push_cast; omega)
        (by rw [hbits]; norm_num; push_cast; omega)
      obtain ⟨r, hr, hrval⟩ := hadd
      have hr0 : (0 : ℤ) ≤ (r : ℤ) := by push_cast [hrval]; omega
      refine ⟨(r, s.2.1, ws), ?_, ?_, ?_⟩
      · rw [loop0_loop1_body_lt heights n s.1 s.2.1 s.2.2 hj,
          index_usize_eq_ok heights s.2.2 hjlen, hveq, hws_eq]
        simp only [bind_tc_ok, if_pos hvp]
        rw [hr]
        simp only [bind_tc_ok]
      · refine ⟨hr0, ?_, hp1, hpb, ?_⟩
        · push_cast [hrval]
          nlinarith [htb, hpb, hv1', hv2', hl1000]
        · rw [hws_nat]; omega
      · show (n : ℕ) - ((ws : Std.Usize) : ℕ) < (n : ℕ) - (s.2.2 : ℕ)
        rw [hws_nat]; omega
    · -- v1 = v
      have hadd := i64_add_eq s.1 v
        (by rw [hbits]; norm_num; push_cast; omega)
        (by rw [hbits]; norm_num; push_cast; omega)
      obtain ⟨r, hr, hrval⟩ := hadd
      have hr0 : (0 : ℤ) ≤ (r : ℤ) := by push_cast [hrval]; omega
      refine ⟨(r, v, ws), ?_, ?_, ?_⟩
      · rw [loop0_loop1_body_lt heights n s.1 s.2.1 s.2.2 hj,
          index_usize_eq_ok heights s.2.2 hjlen, hveq, hws_eq]
        simp only [bind_tc_ok, if_neg hvp]
        rw [hr]
        simp only [bind_tc_ok]
      · refine ⟨hr0, ?_, hv1', hv2', ?_⟩
        · push_cast [hrval]
          nlinarith [htb, hpb, hv1', hv2', hl1000]
        · rw [hws_nat]; omega
      · show (n : ℕ) - ((ws : Std.Usize) : ℕ) < (n : ℕ) - (s.2.2 : ℕ)
        rw [hws_nat]; omega
  · -- j ≥ n: terminate
    left
    rw [loop0_loop1_body_ge heights n s.1 s.2.1 s.2.2 hj]
    refine ⟨s.1, rfl, ht0, ?_⟩
    -- invariant gives total ≤ j.toNat * 1e9 and j ≤ length
    have hjle : (s.2.2 : ℤ) ≤ (heights.val.length : ℤ) := by exact_mod_cast hjl
    push_cast at htb ⊢
    nlinarith [htb, hjle]

/-- Termination of `loop0` with invariant and value bound. -/
theorem loop0_term (heights : Slice Std.I64) (n : Std.Usize)
    (h_len : heights.val.length ≤ 1000)
    (hn_len : (n : ℕ) ≤ heights.val.length)
    (h_bnd : ∀ (k : Nat), k < heights.val.length →
      (1 : ℤ) ≤ ((heights.val.getD k default : Std.I64) : ℤ) ∧
        ((heights.val.getD k default : Std.I64) : ℤ) ≤ (1000000000 : ℤ)) :
    ∀ (ans : Std.I64) (p : Std.Usize),
      ((0 : ℤ) ≤ (ans : ℤ) ∧ (ans : ℤ) ≤ ((heights.val.length : ℤ)) * 1000000000 ∧
        (p : ℕ) ≤ heights.val.length) →
      ∃ r : Std.I64, maximum_sum_of_heights_loop0 heights n ans p = ok r ∧
        (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) ≤ ((heights.val.length : ℤ)) * 1000000000 := by
  intro ans p hinv
  refine loop_returnsOk_inv_res
    (fun s => maximum_sum_of_heights_loop0.body heights n s.1 s.2)
    (ans, p) (fun s => (n : ℕ) - (s.2 : ℕ))
    (fun s => ((0 : ℤ) ≤ (s.1 : ℤ) ∧ (s.1 : ℤ) ≤ ((heights.val.length : ℤ)) * 1000000000 ∧
      (s.2 : ℕ) ≤ heights.val.length))
    (fun r => (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) ≤ ((heights.val.length : ℤ)) * 1000000000)
    hinv ?_
  intro s hs
  obtain ⟨ha0, hab, hplen⟩ := hs
  have hbits : IScalarTy.I64.numBits = 64 := rfl
  have hl1000 : (heights.val.length : ℤ) ≤ 1000 := by exact_mod_cast h_len
  by_cases hp : (s.2 : ℕ) < (n : ℕ)
  · -- p < n: continue
    right
    have hplen' : (s.2 : ℕ) < heights.val.length := lt_of_lt_of_le hp hn_len
    have hidx_p : (s.2 : ℕ) < heights.len := hplen'
    -- bounds on the peak element
    obtain ⟨hv1, hv2⟩ := h_bnd (s.2) hplen'
    have hveq : heights[s.2] = heights.val.getD (s.2) default := by
      have h1 : heights[s.2] = heights.val[(s.2 : ℕ)] := rfl
      have h2 : heights.val[(s.2 : ℕ)] = heights.val.getD (s.2 : ℕ) default :=
        List.getElem_eq_getD default
      rw [h1, h2]
    set peak : Std.I64 := heights.val.getD (s.2) default with hvdef
    have hv1' : (1 : ℤ) ≤ ((peak : Std.I64) : ℤ) := hv1
    have hv2' : ((peak : Std.I64) : ℤ) ≤ (1000000000 : ℤ) := hv2
    -- run loop0_loop0 from index p with total = peak, prev = peak
    have hp_len : (s.2 : ℕ) ≤ heights.val.length := le_of_lt hplen'
    have hloop00 := loop0_loop0_term heights s.2 h_len hp_len h_bnd
      peak peak s.2
      ⟨by linarith [hv1'], by push_cast; nlinarith [hv1', hv2'], hv1', hv2', le_rfl, hp_len⟩
    obtain ⟨total, htotal_eq, htotal0, htotalb⟩ := hloop00
    -- run loop0_loop1 from j = p+1
    -- successor index
    have hbnd2 : (↑s.2 : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have hbitsU : (1001 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
        have h : UScalarTy.Usize.numBits = (↑(System.Platform.getNumBits ()) : ℕ) := rfl
        rw [h]
        obtain ⟨v, hv⟩ := System.Platform.getNumBits ()
        rcases hv with h | h <;> subst h <;> norm_num
      have hsle : (s.2 : ℕ) + 1 ≤ 1001 := by omega
      exact lt_of_le_of_lt hsle hbitsU
    obtain ⟨ws, hws_eq, hws_nat⟩ := add_one_eq s.2 hbnd2
    have hws_len : (ws : ℕ) ≤ heights.val.length := by
      have : (ws : ℕ) = (s.2 : ℕ) + 1 := hws_nat
      omega
    have hloop01 := loop0_loop1_term heights n h_len hn_len h_bnd
      total peak ws
      ⟨htotal0, by
        rw [hws_nat]; push_cast; nlinarith [htotalb, hn_len, hl1000],
        hv1', hv2', hws_len⟩
    obtain ⟨total1, htotal1_eq, htotal1_0, htotal1_b⟩ := hloop01
    -- compare total1 > s.1
    have hbody : maximum_sum_of_heights_loop0.body heights n s.1 s.2
        = ok (cont (if total1 > s.1 then total1 else s.1, ws)) := by
      rw [loop0_body_lt heights n s.1 s.2 hp,
        index_usize_eq_ok heights s.2 hidx_p, hveq]
      simp only [bind_tc_ok]
      rw [htotal_eq]
      simp only [bind_tc_ok]
      rw [hws_eq]
      simp only [bind_tc_ok]
      rw [htotal1_eq]
      simp only [bind_tc_ok]
      split <;> simp only [bind_tc_ok]
    by_cases hcmp : total1 > s.1
    · refine ⟨(if total1 > s.1 then total1 else s.1, ws), ?_, ?_, ?_⟩
      · rw [hbody, if_pos hcmp]
      · refine ⟨?_, ?_, ?_⟩
        · rw [if_pos hcmp]; exact htotal1_0
        · rw [if_pos hcmp]; exact htotal1_b
        · rw [hws_nat]; omega
      · show (n : ℕ) - (ws : ℕ) < (n : ℕ) - (s.2 : ℕ)
        rw [hws_nat]; omega
    · refine ⟨(if total1 > s.1 then total1 else s.1, ws), ?_, ?_, ?_⟩
      · rw [hbody, if_neg hcmp]
      · refine ⟨?_, ?_, ?_⟩
        · rw [if_neg hcmp]; exact ha0
        · rw [if_neg hcmp]; exact hab
        · rw [hws_nat]; omega
      · show (n : ℕ) - (ws : ℕ) < (n : ℕ) - (s.2 : ℕ)
        rw [hws_nat]; omega
  · -- p ≥ n: terminate
    left
    rw [loop0_body_ge heights n s.1 s.2 hp]
    exact ⟨s.1, rfl, ha0, hab⟩

end AegisSpec.MaximumSumOfHeights

end -- Aegis.MaximumSumOfHeights.HeightsHelpers

/-!
# Specifications of `Aegis.MaximumSumOfHeights.maximum_sum_of_heights`

LeetCode problem `beautiful-towers-i`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.MaximumSumOfHeights

def heightAt (heights : Slice Std.I64) (i : Nat) : ℤ := (heights.val.getD i default).val

def seqAt (b : List ℤ) (i : Nat) : ℤ := b.getD i 0

def IsMountain (b : List ℤ) : Prop :=
  ∃ p : Nat, p < b.length ∧
    (∀ i : Nat, i < p → seqAt b i ≤ seqAt b (i + 1)) ∧
    (∀ i : Nat, p ≤ i → i + 1 < b.length → seqAt b (i + 1) ≤ seqAt b i)

def IsBounded (heights : Slice Std.I64) (lo : ℤ) (b : List ℤ) : Prop :=
  b.length = heights.val.length ∧
    ∀ i : Nat, i < b.length → lo ≤ seqAt b i ∧ seqAt b i ≤ heightAt heights i

def heightsSum (heights : Slice Std.I64) : ℤ := (heights.val.map (fun x => x.val)).sum

def heightsMax (heights : Slice Std.I64) : ℤ :=
  ((heights.val.map (fun x => x.val)).max?).getD 0

def sliceOfList (l : List Std.I64) (h : l.length ≤ Usize.max) : Slice Std.I64 :=
  ⟨l.length, Aeneas.Data.ListN.ListN.fromList l, h⟩

def sliceRev (heights : Slice Std.I64) : Slice Std.I64 :=
  sliceOfList heights.val.reverse (by
    show heights.val.reverse.length ≤ Usize.max
    rw [List.length_reverse]
    simp only [Slice.val, Aeneas.Data.ListN.ListN_length]
    exact heights.bound)

theorem heightAt_eq (heights : Slice Std.I64) (i : Nat) (hi : i < heights.val.length) :
    heightAt heights i = (heights.val[i]'hi).val := by
  simp [heightAt, hi]

theorem seqAt_eq (b : List ℤ) (i : Nat) (hi : i < b.length) : seqAt b i = b[i]'hi := by
  simp [seqAt, hi]

theorem sliceRev_val (heights : Slice Std.I64) :
    (sliceRev heights).val = heights.val.reverse := by
  simp [sliceRev, sliceOfList, Slice.val, Aeneas.Data.ListN.ListN.from_to_inverse]

/-- The function returns a result r, and r is the maximum of the set of all sums Σ_{i=0}^{len(heights)-1} b[i], where b ranges over all integer sequences of length len(heights) satisfying: (a) 0 <= b[i] <= heights[i] for every i with 0 <= i < len(heights); and (b) b is mountain-shaped, meaning there exists an index p with 0 <= p < len(heights) such that b[0] <= b[1] <= ... <= b[p] and b[p] >= b[p+1] >= ... >= b[len(heights)-1].
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_1
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      (∀ b : List ℤ, IsBounded heights 0 b → IsMountain b → b.sum ≤ r.val) ∧
      (∃ b : List ℤ, IsBounded heights 0 b ∧ IsMountain b ∧ b.sum = r.val) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      (∀ b : List ℤ, IsBounded heights 0 b → IsMountain b → b.sum ≤ r.val) ∧
      (∃ b : List ℤ, IsBounded heights 0 b ∧ IsMountain b ∧ b.sum = r.val)) := by
  sorry

/-- The function returns a result r (it does not fail) for every input satisfying the preconditions.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_2
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64, Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r := by
  -- Convert the hypothesis about `heightAt` into the `getD` form expected by the helper.
  have h_bnd' : ∀ (k : Nat), k < heights.val.length →
      (1 : ℤ) ≤ ((heights.val.getD k default : Std.I64) : ℤ) ∧
        ((heights.val.getD k default : Std.I64) : ℤ) ≤ (1000000000 : ℤ) := by
    intro k hk
    have := h_bnd k hk
    simp only [heightAt] at this
    exact this
  -- `n = Slice.len heights` is defeq to `heights.val.length`.
  have hn_len : ((Slice.len heights : Nat) : ℕ) ≤ heights.val.length := le_of_eq rfl
  obtain ⟨r, hr, _, _⟩ :=
    AegisSpec.MaximumSumOfHeights.loop0_term heights (Slice.len heights) h_len hn_len h_bnd'
      0#i64 0#usize ⟨le_rfl, by simp, by simp⟩
  exact ⟨r, hr⟩

theorem spec_2_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64, Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r) := by
  sorry

/-- The function returns a result r and r <= Σ_{i=0}^{len(heights)-1} heights[i].
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_3
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      r.val ≤ heightsSum heights := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      r.val ≤ heightsSum heights) := by
  sorry

/-- The function returns a result r and r >= max{ heights[i] | 0 <= i < len(heights) }.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_4
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      heightsMax heights ≤ r.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      heightsMax heights ≤ r.val) := by
  sorry

/-- The function returns a result r and r >= len(heights).
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_5
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      (heights.val.length : ℤ) ≤ r.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      (heights.val.length : ℤ) ≤ r.val) := by
  sorry

/-- For every input heights satisfying the preconditions, let r be the result returned on heights and let r_rev be the result returned on the reversed slice rev(heights), where rev(heights)[i] = heights[len(heights)-1-i] for 0 <= i < len(heights). Then both results exist and r = r_rev.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_6
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r r_rev : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights (sliceRev heights) = ok r_rev ∧
      r = r_rev := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r r_rev : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights (sliceRev heights) = ok r_rev ∧
      r = r_rev) := by
  sorry

/-- Let r be the result returned on heights and let r' be the result returned on heights'. Then both results exist and r <= r'.
  Preconditions: heights and heights' are non-empty slices of 64-bit integers with the same length n, n <= 1000, 1 <= heights[i] <= 1000000000 and 1 <= heights'[i] <= 1000000000 for every i with 0 <= i < n, and heights[i] <= heights'[i] for every i with 0 <= i < n. -/
theorem spec_7
    (heights heights' : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_len' : heights'.val.length ≤ 1000)
    (h_same : heights.val.length = heights'.val.length)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000)
    (h_bnd' : ∀ (i : Nat), i < heights'.val.length →
      1 ≤ heightAt heights' i ∧ heightAt heights' i ≤ 1000000000)
    (h_le : ∀ (i : Nat), i < heights.val.length →
      heightAt heights i ≤ heightAt heights' i) :
    ∃ r r' : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights' = ok r' ∧
      r.val ≤ r'.val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (heights heights' : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_len' : heights'.val.length ≤ 1000)
    (h_same : heights.val.length = heights'.val.length)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000)
    (h_bnd' : ∀ (i : Nat), i < heights'.val.length →
      1 ≤ heightAt heights' i ∧ heightAt heights' i ≤ 1000000000)
    (h_le : ∀ (i : Nat), i < heights.val.length →
      heightAt heights i ≤ heightAt heights' i), ∃ r r' : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights' = ok r' ∧
      r.val ≤ r'.val) := by
  sorry

/-- The function returns a result r, and there exists an integer sequence b of length len(heights) such that (a) 0 <= b[i] <= heights[i] for every i with 0 <= i < len(heights), (b) b is mountain-shaped, meaning there exists an index p with 0 <= p < len(heights) such that b[0] <= b[1] <= ... <= b[p] and b[p] >= b[p+1] >= ... >= b[len(heights)-1], and (c) Σ_{i=0}^{len(heights)-1} b[i] = r.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_8
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∃ b : List ℤ, IsBounded heights 0 b ∧ IsMountain b ∧ b.sum = r.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∃ b : List ℤ, IsBounded heights 0 b ∧ IsMountain b ∧ b.sum = r.val) := by
  sorry

/-- The function returns a result r, and for every integer sequence b of length len(heights) satisfying 0 <= b[i] <= heights[i] for every i and being mountain-shaped (there exists p with b[0] <= ... <= b[p] and b[p] >= ... >= b[len(heights)-1]), we have Σ_{i=0}^{len(heights)-1} b[i] <= r.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_9
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∀ b : List ℤ, IsBounded heights 0 b → IsMountain b → b.sum ≤ r.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∀ b : List ℤ, IsBounded heights 0 b → IsMountain b → b.sum ≤ r.val) := by
  sorry

/-- The function returns a result r, and there exist an index p with 0 <= p < len(heights) and an integer sequence b of length len(heights) such that b is mountain-shaped, b[i] <= b[p] for every i with 0 <= i < len(heights), 0 <= b[i] <= heights[i] for every i, b[p] = heights[p], and Σ_{i=0}^{len(heights)-1} b[i] = r.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_10
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∃ (p : Nat) (b : List ℤ),
        p < heights.val.length ∧
        IsMountain b ∧
        (∀ i : Nat, i < heights.val.length → seqAt b i ≤ seqAt b p) ∧
        IsBounded heights 0 b ∧
        seqAt b p = heightAt heights p ∧
        b.sum = r.val := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∃ (p : Nat) (b : List ℤ),
        p < heights.val.length ∧
        IsMountain b ∧
        (∀ i : Nat, i < heights.val.length → seqAt b i ≤ seqAt b p) ∧
        IsBounded heights 0 b ∧
        seqAt b p = heightAt heights p ∧
        b.sum = r.val) := by
  sorry

/-- The function returns a result r, and there exists an integer sequence b of length len(heights) such that (a) 1 <= b[i] <= heights[i] for every i with 0 <= i < len(heights), (b) b is mountain-shaped, and (c) Σ_{i=0}^{len(heights)-1} b[i] = r.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_11
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∃ b : List ℤ, IsBounded heights 1 b ∧ IsMountain b ∧ b.sum = r.val := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∃ b : List ℤ, IsBounded heights 1 b ∧ IsMountain b ∧ b.sum = r.val) := by
  sorry

/-- The function returns a result r and r >= max{ heights[i] | 0 <= i < len(heights) } + len(heights) - 1.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_12
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      heightsMax heights + (heights.val.length : ℤ) - 1 ≤ r.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      heightsMax heights + (heights.val.length : ℤ) - 1 ≤ r.val) := by
  sorry

end AegisSpec.MaximumSumOfHeights
