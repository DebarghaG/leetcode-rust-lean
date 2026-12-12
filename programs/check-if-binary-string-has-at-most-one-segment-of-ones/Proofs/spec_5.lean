import Aegis.CheckOnesSegment.Code.Funs

/-
Proof of `spec_5` (check-if-binary-string-has-at-most-one-segment-of-ones).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Specs.CheckOnes

/-!
Correctness helpers for `check_ones_segment`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace AegisSpec.CheckOnesSegment


/-- Monadic bind of `ok` reduces, usable as a rewrite rule. -/
theorem bind_ok_general {α β : Type} (x : α) (f : α → Result β) :
    (do let y ← ok x; f y) = f x := bind_tc_ok x f

/-- One unfolding step of the `loop` combinator. -/
theorem loop_step {α β : Type} (f : α → Result (ControlFlow α β)) (x : α) :
    loop f x = (f x) >>= (fun r => match r with
        | ControlFlow.cont y => loop f y
        | ControlFlow.done y => Result.ok y) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-- In-bounds index access via `index_usize` succeeds. -/
theorem index_usize_eq (s : Slice U8) (i : Usize) (h : (i : Nat) < s.val.length) :
    Slice.index_usize s i = ok (s.val[(i : Nat)]!) := by
  unfold Slice.index_usize
  have hh : s[i]? = some (s.val[(i : Nat)]!) := by simp [getElem?_pos, h]
  rw [hh]

/-- Predicate: index `m` is the start of a new ones-segment. -/
def startPred (s : Slice U8) (m : Nat) : Prop :=
  s.val[m]! = (49#u8) ∧ (m = 0 ∨ s.val[m - 1]! ≠ (49#u8))

instance (s : Slice U8) (m : Nat) : Decidable (startPred s m) := by
  unfold startPred; infer_instance

/-- Number of ones-segment starts in `s` at indices `i, i+1, ..., i+ns-1`. -/
def countVisited (s : Slice U8) (i ns : Nat) : Nat :=
  (List.range ns).countP (fun k => decide (startPred s (i + k)))

theorem countVisited_zero (s : Slice U8) (i : Nat) :
    countVisited s i 0 = 0 := rfl

theorem countVisited_succ (s : Slice U8) (i ns : Nat) :
    countVisited s i (ns + 1) =
      (if startPred s i then 1 else 0) + countVisited s (i + 1) ns := by
  unfold countVisited
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
  have h2 : ((fun k => decide (startPred s (i + k))) ∘ Nat.succ) =
      (fun k => decide (startPred s ((i + 1) + k))) := by
    funext k
    simp only [Function.comp]
    congr 2
    omega
  rw [h2]
  simp only [Nat.add_zero, decide_eq_true_eq, Nat.add_comm]

/-- Bounds for `I64`. -/
theorem I64_bounds (m : ℤ) (hm : -9223372036854775808 ≤ m ∧ m ≤ 9223372036854775807) :
    -2 ^ (IScalarTy.I64.numBits - 1) ≤ m ∧ m < 2 ^ (IScalarTy.I64.numBits - 1) := by
  have h1 : IScalar.cMin IScalarTy.I64 = -9223372036854775808 := IScalar.cMin_I64_eq
  have h2 : IScalar.cMax IScalarTy.I64 = 9223372036854775807 := IScalar.cMax_I64_eq
  have := IScalar.bound_suffices IScalarTy.I64 m ⟨by rw [h1]; exact hm.1, by rw [h2]; exact hm.2⟩
  exact this

/-- Reduction of `tryMk` when the value is in range. -/
theorem tryMk_eq_ok (m : ℤ)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ m ∧ m < 2 ^ (IScalarTy.I64.numBits - 1)) :
    Aeneas.Std.IScalar.tryMk IScalarTy.I64 m =
      ok (Aeneas.Std.IScalar.ofIntCore m h) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : IScalar.check_bounds IScalarTy.I64 m = true := by
    simp only [IScalar.check_bounds, decide_eq_true_eq]; exact h
  rw [dif_pos hb]
  rfl

/-- The increment operation `seg + 1#i64` reduces to a `tryMk`. -/
theorem add_one_eq (seg : I64) :
    seg + 1#i64 = Aeneas.Std.IScalar.tryMk IScalarTy.I64 (seg.val + 1) := rfl

/-- The increment operation `seg + 0#i64` reduces to `ok seg`. -/
theorem add_zero_eq (seg : I64)
    (hb : -2 ^ (IScalarTy.I64.numBits - 1) ≤ seg.val ∧ seg.val < 2 ^ (IScalarTy.I64.numBits - 1)) :
    seg + 0#i64 = ok seg := by
  have hz : seg + 0#i64 = Aeneas.Std.IScalar.tryMk IScalarTy.I64 (seg.val + 0) := rfl
  rw [hz]
  have hb0 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ seg.val + 0 ∧ seg.val + 0 < 2 ^ (IScalarTy.I64.numBits - 1) := by
    constructor <;> [linarith [hb.1]; linarith [hb.2]]
  rw [tryMk_eq_ok _ hb0]
  congr 1
  apply IScalar.val_eq_imp
  rw [IScalar.ofInt_val_eq]; ring

/-- Bounds for the `Usize` tryMk: value below `2 ^ numBits`. -/
theorem Usize_bounds (m : ℕ) (hm : m ≤ 101) :
    m < 2 ^ UScalarTy.Usize.numBits := by
  have hbits : 8 ≤ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; exact System.Platform.eight_le_numBits
  calc m ≤ 101 := hm
    _ < 2 ^ 7 := by norm_num
    _ ≤ 2 ^ UScalarTy.Usize.numBits := by
        apply pow_le_pow_right₀ (by norm_num); omega

/-- Reduction of `UScalar.tryMk` when the value is in range. -/
theorem UScalar_tryMk_eq_ok (m : ℕ) (h : m < 2 ^ UScalarTy.Usize.numBits) :
    Aeneas.Std.UScalar.tryMk UScalarTy.Usize m = ok (⟨m, h⟩ : Usize) := by
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hb : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize m = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    simp only [decide_eq_true_eq]
    exact h
  rw [dif_pos hb]
  rfl

/-- The `Usize` increment reduces to `ok` of a value whose `Nat` is `i + 1`. -/
theorem add_usize_one_ok (i : Usize) (hi : (i : Nat) + 1 ≤ 101) :
    ∃ j : Usize, (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok j ∧
      (j : Nat) = (i : Nat) + 1 := by
  have heq : (i + 1#usize : Result (UScalar UScalarTy.Usize)) =
      Aeneas.Std.UScalar.tryMk UScalarTy.Usize ((i : ℕ) + 1) := rfl
  have hb := Usize_bounds ((i : ℕ) + 1) hi
  refine ⟨⟨(i : ℕ) + 1, hb⟩, ?_, ?_⟩
  · rw [heq, UScalar_tryMk_eq_ok _ hb]
  · rfl

/-- Reduction of the `Usize` decrement when the value is at least `1`. -/
theorem usub_one_ok (i : Usize) (hi : 1 ≤ (i : Nat)) (hle : (i : Nat) ≤ 101) :
    ∃ k : Usize, (i - 1#usize : Result (UScalar UScalarTy.Usize)) = ok k ∧
      (k : Nat) = (i : Nat) - 1 := by
  have hval1 : ((1#usize : UScalar UScalarTy.Usize) : Nat) = 1 := rfl
  have hlt : ¬ ((i : Nat) < ((1#usize : UScalar UScalarTy.Usize) : Nat)) := by
    rw [hval1]; omega
  have hb := Usize_bounds ((i : Nat) - 1) (by omega)
  refine ⟨⟨(i : Nat) - 1, hb⟩, ?_, rfl⟩
  · have key : (i - 1#usize : Result (UScalar UScalarTy.Usize)) =
        Aeneas.Std.Result.ok (@Aeneas.Std.UScalar.mk UScalarTy.Usize
          (BitVec.ofNat UScalarTy.Usize.numBits ((i : Nat) - 1))) := by
      conv_lhs => rw [show (i - 1#usize : Result (UScalar UScalarTy.Usize)) =
        (if ((i : Nat) < ((1#usize : UScalar UScalarTy.Usize) : Nat)) then
            Aeneas.Std.Result.fail Aeneas.Std.Error.integerOverflow
          else Aeneas.Std.Result.ok (@Aeneas.Std.UScalar.mk UScalarTy.Usize
              (BitVec.ofNat UScalarTy.Usize.numBits
                ((i : Nat) - ((1#usize : UScalar UScalarTy.Usize) : Nat))))) from rfl]
      rw [if_neg hlt, hval1]
    rw [key]
    congr 1
    apply Aeneas.Std.UScalar.val_eq_imp
    show (@Aeneas.Std.UScalar.val UScalarTy.Usize
        (@Aeneas.Std.UScalar.mk UScalarTy.Usize (BitVec.ofNat UScalarTy.Usize.numBits ((i : Nat) - 1))))
        = (i : Nat) - 1
    rw [show (@Aeneas.Std.UScalar.val UScalarTy.Usize
        (@Aeneas.Std.UScalar.mk UScalarTy.Usize (BitVec.ofNat UScalarTy.Usize.numBits ((i : Nat) - 1))))
        = (BitVec.ofNat UScalarTy.Usize.numBits ((i : Nat) - 1)).toNat from rfl,
        BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hb

/-- One loop iteration, computed to its value form. -/
theorem body_step (s : Slice U8) (n : Usize) (seg : I64) (i : Usize)
    (hi : (i : Nat) < (n : Nat)) (hlen : (i : Nat) < s.val.length)
    (hlen_le : s.val.length ≤ 100)
    (hseg : -9223372036854775808 ≤ seg.val ∧ seg.val ≤ 9223372036854775806) :
    ∃ w : I64, ∃ j : Usize, Aegis.CheckOnesSegment.check_ones_segment_loop.body s n seg i =
        ok (ControlFlow.cont (w, j)) ∧
        w.val = seg.val + (if startPred s (i : Nat) then 1 else 0) ∧
        (j : Nat) = (i : Nat) + 1 := by
  have hin : i < n := by exact_mod_cast hi
  unfold Aegis.CheckOnesSegment.check_ones_segment_loop.body
  rw [if_pos hin]
  rw [index_usize_eq s i hlen]
  rw [bind_ok_general]
  obtain ⟨j, hj_eq, hj_nat⟩ := add_usize_one_ok i (by omega)
  rw [hj_eq]
  by_cases hp : startPred s (i : Nat)
  · -- s[i] = 49
    have hi1 : (s.val[(i : Nat)]!) = 49#u8 := hp.1
    rw [if_pos hi1]
    by_cases hi0 : (i : Nat) = 0
    · -- i = 0: seg + 1
      have hi00 : i = (0#usize : Usize) := by
        apply UScalar.val_eq_imp_iff.mpr
        show (i : Nat) = ((0#usize : Usize) : Nat)
        exact hi0
      rw [if_pos hi00]
      rw [add_one_eq]
      have hb := I64_bounds (seg.val + 1) ⟨by omega, by omega⟩
      refine ⟨Aeneas.Std.IScalar.ofIntCore (seg.val + 1) hb, j, ?_, ?_, hj_nat⟩
      · rw [tryMk_eq_ok _ hb, bind_ok_general, bind_ok_general]
      · rw [IScalar.ofInt_val_eq hb, if_pos hp]
    · -- i ≠ 0: check prev; still seg + 1
      have hi0u : i ≠ (0#usize : Usize) := by
        intro h; apply hi0; rw [h]; rfl
      have hpos : 0 < (i : Nat) := Nat.pos_of_ne_zero hi0
      have hile : (i : Nat) ≤ 101 := by omega
      obtain ⟨k, hk_eq, hk_nat⟩ := usub_one_ok i hpos hile
      have hkne : (s.val[(k : Nat)]!) ≠ 49#u8 := by
        have h2 := hp.2
        rcases h2 with h | h
        · exact absurd h hi0
        · rw [hk_nat]; exact h
      have hkn : (k : Nat) < s.val.length := by rw [hk_nat]; omega
      rw [if_neg hi0u]
      rw [hk_eq]
      rw [bind_ok_general]
      rw [index_usize_eq s k hkn]
      rw [bind_ok_general]
      have hcond : ((s.val[(k : Nat)]!) != 49#u8) = true := by
        simpa using hkne
      rw [if_pos hcond]
      rw [add_one_eq]
      have hb := I64_bounds (seg.val + 1) ⟨by omega, by omega⟩
      refine ⟨Aeneas.Std.IScalar.ofIntCore (seg.val + 1) hb, j, ?_, ?_, hj_nat⟩
      · rw [tryMk_eq_ok _ hb, bind_ok_general, bind_ok_general]
      · rw [IScalar.ofInt_val_eq hb, if_pos hp]
  · -- ¬ startPred
    by_cases hi1 : (s.val[(i : Nat)]!) = 49#u8
    · -- s[i]=49 but i≠0 and prev=49: no increment, seg + 0
      rw [if_pos hi1]
      have hi0 : (i : Nat) ≠ 0 := by
        intro h0; exact hp ⟨hi1, Or.inl h0⟩
      have hpos : 0 < (i : Nat) := Nat.pos_of_ne_zero hi0
      have hile : (i : Nat) ≤ 101 := by omega
      obtain ⟨k, hk_eq, hk_nat⟩ := usub_one_ok i hpos hile
      have heq : (s.val[(k : Nat)]!) = 49#u8 := by
        by_contra hne
        apply hp
        refine ⟨hi1, Or.inr ?_⟩
        rw [← hk_nat]; exact hne
      have hi0u : i ≠ (0#usize : Usize) := by
        intro h; apply hi0; rw [h]; rfl
      have hkn : (k : Nat) < s.val.length := by rw [hk_nat]; omega
      rw [if_neg hi0u]
      rw [hk_eq]
      rw [bind_ok_general]
      rw [index_usize_eq s k hkn]
      rw [bind_ok_general]
      rw [if_neg (by simp [heq])]
      refine ⟨seg, j, ?_, ?_, hj_nat⟩
      · rw [bind_ok_general, bind_ok_general]
      · simp only [hp, decide_false, if_false]; rw [add_zero]
    · -- s[i] ≠ 49: no increment
      rw [if_neg hi1]
      refine ⟨seg, j, ?_, ?_, hj_nat⟩
      · rw [bind_ok_general, bind_ok_general]
      · simp only [hp, decide_false, if_false]; rw [add_zero]

/-- One step equation for the loop. -/
theorem loop_one_step (s : Slice U8) (n : Usize) (seg : I64) (i : Usize) :
    Aegis.CheckOnesSegment.check_ones_segment_loop s n seg i =
      (Aegis.CheckOnesSegment.check_ones_segment_loop.body s n seg i) >>=
        (fun r => match r with
          | ControlFlow.cont y =>
              Aegis.CheckOnesSegment.check_ones_segment_loop s n y.1 y.2
          | ControlFlow.done y => Result.ok y) := by
  conv_lhs => unfold Aegis.CheckOnesSegment.check_ones_segment_loop
  rw [loop_step (fun (p : I64 × Usize) =>
        Aegis.CheckOnesSegment.check_ones_segment_loop.body s n p.1 p.2) (seg, i)]
  congr 1
  funext y
  match y with
  | ControlFlow.cont a => rfl
  | ControlFlow.done a => rfl

/-- Correctness of the loop: after `nn` iterations the accumulator holds
    `seg` plus the number of ones-segment starts encountered. -/
theorem loop_correct (s : Slice U8) (n : Usize)
    (hlen_le : s.val.length ≤ 100) (hn : (n : Nat) = s.val.length) :
    ∀ (nn : Nat) (seg : I64) (i : Usize), (i : Nat) + nn = (n : Nat) →
      (-9223372036854775808 ≤ seg.val ∧ seg.val + nn ≤ 9223372036854775806) →
      ∃ v : I64, Aegis.CheckOnesSegment.check_ones_segment_loop s n seg i = ok v ∧
        v.val = seg.val + countVisited s (i : Nat) nn := by
  intro nn
  induction nn with
  | zero =>
      intro seg i hbound hseg'
      refine ⟨seg, ?_, ?_⟩
      · rw [loop_one_step]
        have hlt : ¬ (i < n) := by
          intro hc
          have : (i : Nat) < (n : Nat) := hc
          have := hbound
          omega
        rw [show Aegis.CheckOnesSegment.check_ones_segment_loop.body s n seg i
            = ok (ControlFlow.done seg) from by
              unfold Aegis.CheckOnesSegment.check_ones_segment_loop.body
              rw [if_neg hlt]]
        exact bind_ok_general (ControlFlow.done seg) _
      · show seg.val = seg.val + countVisited s (i : Nat) 0
        rw [countVisited_zero]; simp
  | succ nn ih =>
      intro seg i hbound hseg'
      have hi : (i : Nat) < (n : Nat) := by omega
      have hlen : (i : Nat) < s.val.length := by omega
      have hseg2 : seg.val + (nn + 1) ≤ 9223372036854775806 := hseg'.2
      have hsegb : -9223372036854775808 ≤ seg.val ∧ seg.val ≤ 9223372036854775806 := by
        refine ⟨hseg'.1, ?_⟩
        omega
      obtain ⟨w, j, hbody, hwval, hjnat⟩ := body_step s n seg i hi hlen hlen_le hsegb
      -- recurse on (w, j)
      have hsegw : -9223372036854775808 ≤ w.val ∧ w.val + nn ≤ 9223372036854775806 := by
        rw [hwval]
        by_cases hp : startPred s (i : Nat)
        · rw [if_pos hp]; refine ⟨by omega, by omega⟩
        · rw [if_neg hp]; refine ⟨by omega, by omega⟩
      have hbound2 : (j : Nat) + nn = (n : Nat) := by omega
      obtain ⟨v, hv_eq, hvval⟩ := ih w j hbound2 hsegw
      refine ⟨v, ?_, ?_⟩
      · -- combine: loop body step then recurse
        have step : Aegis.CheckOnesSegment.check_ones_segment_loop s n seg i
            = Aegis.CheckOnesSegment.check_ones_segment_loop s n w j := by
          rw [loop_one_step, hbody]
          exact bind_ok_general (ControlFlow.cont (w, j)) _
        rw [step, hv_eq]
      · rw [hvval, countVisited_succ, hwval, hjnat]
        push_cast
        ring

/-- If `startPred` holds at two distinct indices below `len`, then at least two
    ones-segment starts are counted. -/
theorem two_le_countVisited (s : Slice U8) (len : Nat)
    (m1 m2 : Nat) (h1 : m1 < len) (h2 : m2 < len) (hne : m1 ≠ m2)
    (hp1 : startPred s m1) (hp2 : startPred s m2) :
    2 ≤ countVisited s 0 len := by
  unfold countVisited
  rw [List.countP_eq_length_filter]
  set l := (List.range len).filter (fun k => decide (startPred s (0 + k))) with hl
  have hmem1 : m1 ∈ l := by
    rw [hl, List.mem_filter, List.mem_range]
    exact ⟨h1, by simp [hp1]⟩
  have hmem2 : m2 ∈ l := by
    rw [hl, List.mem_filter, List.mem_range]
    exact ⟨h2, by simp [hp2]⟩
  -- the toFinset of l contains two distinct elements, so its card ≥ 2
  have hm1f : m1 ∈ l.toFinset := by rw [List.mem_toFinset]; exact hmem1
  have hm2f : m2 ∈ l.toFinset := by rw [List.mem_toFinset]; exact hmem2
  have hcard : 2 ≤ l.toFinset.card := by
    apply Finset.one_lt_card.mpr
    exact ⟨m1, hm1f, m2, hm2f, by simpa using hne⟩
  calc 2 ≤ l.toFinset.card := hcard
    _ = l.dedup.length := List.card_toFinset l
    _ ≤ l.length := List.Sublist.length_le (List.dedup_sublist l)

/-- For `I64`, `a ≤ b` is equivalent to `a.val ≤ b.val`. -/
theorem I64_le_iff (a b : I64) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

/-- `(1#i64).val = 1`. -/
theorem I64_val_one : (1#i64 : I64).val = 1 := rfl

/-- Conversion: `isOne s i` (byteAt = some 49) gives `s.val[i]! = 49`. -/
theorem byte_eq_49_of_isOne (s : Slice U8) (i : Nat) (hlt : i < s.val.length)
    (h : (s.val[i]?.map (fun b => b.val)) = some 49) : s.val[i]! = (49#u8) := by
  have hh : s.val[i]? = some (s.val[i]!) := by simp [getElem?_pos, hlt]
  rw [hh] at h
  simp only [Option.map_some, Option.some.injEq] at h
  have hv : (s.val[i]!).val = ((49#u8 : U8)).val := h
  apply Aeneas.Std.UScalar.val_eq_imp
  exact hv

/-- Conversion: `isZero s j` gives `s.val[j]! = 48`. -/
theorem byte_eq_48_of_isZero (s : Slice U8) (j : Nat) (hlt : j < s.val.length)
    (h : (s.val[j]?.map (fun b => b.val)) = some 48) : s.val[j]! = (48#u8) := by
  have hh : s.val[j]? = some (s.val[j]!) := by simp [getElem?_pos, hlt]
  rw [hh] at h
  simp only [Option.map_some, Option.some.injEq] at h
  have hv : (s.val[j]!).val = ((48#u8 : U8)).val := h
  apply Aeneas.Std.UScalar.val_eq_imp
  exact hv

end AegisSpec.CheckOnesSegment

end -- Specs.CheckOnes

/-!
# Specifications of `Aegis.CheckOnesSegment.check_ones_segment`

LeetCode problem `check-if-binary-string-has-at-most-one-segment-of-ones`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.CheckOnesSegment

  def byteAt (s : Slice U8) (i : Nat) : Option Nat := (s.val[i]?).map (fun b => b.val)

  def isOne (s : Slice U8) (i : Nat) : Prop := byteAt s i = some 49

  def isZero (s : Slice U8) (i : Nat) : Prop := byteAt s i = some 48

  def isBit (s : Slice U8) (i : Nat) : Prop := byteAt s i = some 48 ∨ byteAt s i = some 49

  instance instDecidableIsOne (s : Slice U8) (i : Nat) : Decidable (isOne s i) := by
    unfold isOne; infer_instance

  instance instDecidableIsZero (s : Slice U8) (i : Nat) : Decidable (isZero s i) := by
    unfold isZero; infer_instance

  instance instDecidableIsBit (s : Slice U8) (i : Nat) : Decidable (isBit s i) := by
    unfold isBit; infer_instance

  def IsMaximalOnesSegment (s : Slice U8) (l r : Nat) : Prop :=
    l ≤ r ∧ r < s.val.length ∧
      (∀ i, l ≤ i → i ≤ r → isOne s i) ∧
      (l = 0 ∨ isZero s (l - 1)) ∧
      (r = s.val.length - 1 ∨ isZero s (r + 1))

  def numOnesSegments (s : Slice U8) : Nat :=
    (List.range s.val.length).countP
      (fun i => decide (isOne s i ∧ (i = 0 ∨ isZero s (i - 1))))

  def numZeroOne (s : Slice U8) : Nat :=
    (List.range (s.val.length - 1)).countP
      (fun i => decide (isZero s i ∧ isOne s (i + 1)))

  def IsInsertZeros (s s' : Slice U8) : Prop :=
    ∃ φ : Nat → Nat,
      s.val.length < s'.val.length ∧
        φ 0 = 0 ∧
        (∀ i, i < s.val.length → φ i < s'.val.length ∧ byteAt s' (φ i) = byteAt s i) ∧
        (∀ i j, i < j → j < s.val.length → φ i < φ j) ∧
        (∀ i, i < s'.val.length → (∃ j, j < s.val.length ∧ φ j = i) ∨ isZero s' i)

  /-- Whenever check_ones_segment returns a result r, r = true if and only if s contains at most one maximal contiguous segment of ones. A maximal contiguous segment of ones is a pair (l, r) with 0 <= l <= r < len(s) such that s[i] = '1' for every i with l <= i <= r, l = 0 or s[l-1] = '0', and r = len(s)-1 or s[r+1] = '0'. Equivalently, r = false exactly when there are two distinct such maximal segments.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; for every i with 0 <= i < len(s), s[i] is the ASCII byte 48 ('0') or 49 ('1'); and s[0] = 49 ('1'). -/
  theorem spec_1 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
        (r = true ↔ numOnesSegments s ≤ 1) ∧
          (r = false ↔
            ∃ l₁ r₁ l₂ r₂,
              IsMaximalOnesSegment s l₁ r₁ ∧ IsMaximalOnesSegment s l₂ r₂ ∧
                (l₁, r₁) ≠ (l₂, r₂)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
          (r = true ↔ numOnesSegments s ≤ 1) ∧
            (r = false ↔
              ∃ l₁ r₁ l₂ r₂,
                IsMaximalOnesSegment s l₁ r₁ ∧ IsMaximalOnesSegment s l₂ r₂ ∧
                  (l₁, r₁) ≠ (l₂, r₂))) := by
    sorry

  /-- The function check_ones_segment returns a result r (it does not fail, overflow, or panic) for every s satisfying the preconditions.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. -/
  theorem spec_2 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0) :
      ∃ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0), ∃ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r) := by
    sorry

  /-- Whenever check_ones_segment returns true, there exists an integer m with 1 <= m <= len(s) such that s[i] = '1' for every i with 0 <= i < m, and s[i] = '0' for every i with m <= i < len(s).
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. -/
  theorem spec_3 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r → r = true →
        ∃ m, 1 ≤ m ∧ m ≤ s.val.length ∧
          (∀ i, i < m → isOne s i) ∧
          (∀ i, m ≤ i → i < s.val.length → isZero s i) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r → r = true →
          ∃ m, 1 ≤ m ∧ m ≤ s.val.length ∧
            (∀ i, i < m → isOne s i) ∧
            (∀ i, m ≤ i → i < s.val.length → isZero s i)) := by
    sorry

  /-- Whenever check_ones_segment returns false, there exist indices j and k with 0 < j < k < len(s) such that s[j] = '0' and s[k] = '1'.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. -/
  theorem spec_4 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r → r = false →
        ∃ j k, 0 < j ∧ j < k ∧ k < s.val.length ∧ isZero s j ∧ isOne s k := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r → r = false →
          ∃ j k, 0 < j ∧ j < k ∧ k < s.val.length ∧ isZero s j ∧ isOne s k) := by
    sorry

  /-- If there exist indices j and k with 0 < j < k < len(s) such that s[j] = '0' and s[k] = '1', then whenever check_ones_segment returns a result r, r = false.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. -/
  theorem spec_5 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0)
      (hwit : ∃ j k, 0 < j ∧ j < k ∧ k < s.val.length ∧ isZero s j ∧ isOne s k) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r → r = false := by
    intro r hr
    obtain ⟨j, k, hj0, hjk, hklen, hzj, hok⟩ := hwit
    -- The loop runs `Slice.len s` iterations starting from segment accumulator 0.
    have hlen_eq : ((Slice.len s : Nat)) = s.val.length := rfl
    -- Run the loop correctness lemma.
    obtain ⟨v, hv_eq, hvval⟩ :=
      AegisSpec.CheckOnesSegment.loop_correct s (Slice.len s) hlen_le hlen_eq
        (s.val.length) (0#i64) (0#usize) (by simp) (by simp; omega)
    -- Reduce `check_ones_segment` to `ok (decide (v ≤ 1#i64))`.
    have hreq : r = decide (v ≤ (1#i64)) := by
      have hcs : Aegis.CheckOnesSegment.check_ones_segment s
          = ok (decide (v ≤ (1#i64))) := by
        unfold Aegis.CheckOnesSegment.check_ones_segment
        simp only []
        rw [hv_eq]
        exact bind_ok_general v _
      rw [hcs] at hr
      exact Result.ok_injective hr.symm
    -- It suffices to show `r = false`, i.e. `¬ (v ≤ 1)`, i.e. `2 ≤ v.val`.
    show r = false
    rw [hreq]
    -- Show v.val = countVisited s 0 len ≥ 2.
    have hvcount : v.val = AegisSpec.CheckOnesSegment.countVisited s 0 s.val.length := by
      rw [hvval]; simp
    have htwo : 2 ≤ v.val := by
      rw [hvcount]
      -- first start: index 0
      have hp0 : startPred s 0 := by
        refine ⟨?_, Or.inl rfl⟩
        exact byte_eq_49_of_isOne s 0 hlen_pos hfirst
      -- predicate for the least one-segment start after j
      have hex : ∃ m, j < m ∧ m < s.val.length ∧ s.val[m]! = (49#u8) := by
        refine ⟨k, hjk, hklen, ?_⟩
        exact byte_eq_49_of_isOne s k hklen hok
      classical
      set lo := Nat.find hex with hlo_def
      have hlo_spec := Nat.find_spec hex
      obtain ⟨hjlo, hlolen, hlo49⟩ := hlo_spec
      have hlo_pos : 0 < lo := by omega
      -- startPred at lo
      have hplo : startPred s lo := by
        refine ⟨hlo49, Or.inr ?_⟩
        -- lo - 1 ≥ j, so s[lo-1] ≠ 49
        have hge : j ≤ lo - 1 := by omega
        by_cases heq : lo - 1 = j
        · -- lo - 1 = j, s[j] = 48 ≠ 49
          have hjlen : j < s.val.length := by omega
          have h48 : s.val[j]! = (48#u8) := byte_eq_48_of_isZero s j hjlen hzj
          rw [heq, h48]
          decide
        · -- lo - 1 > j, minimality: ¬ P (lo-1)
          have hlt : j < lo - 1 := by omega
          have hprev_len : (lo - 1) < s.val.length := by omega
          by_contra hcontra
          -- hcontra : s[lo-1] = 49, so lo-1 satisfies P
          have hPprev : j < (lo - 1) ∧ (lo - 1) < s.val.length ∧ s.val[(lo - 1)]! = (49#u8) :=
            ⟨hlt, hprev_len, hcontra⟩
          have := Nat.find_min hex (m := lo - 1) (by omega)
          exact this hPprev
      have hcv := two_le_countVisited s s.val.length 0 lo hlen_pos hlolen (by omega) hp0 hplo
      have : ((2 : Nat) : ℤ) ≤ ((countVisited s 0 s.val.length : Nat) : ℤ) := by exact_mod_cast hcv
      simpa using this
    -- Conclude the Bool is false.
    show (decide (v ≤ (1#i64))) = false
    rw [decide_eq_false_iff_not]
    show ¬ (v ≤ (1#i64))
    intro hle
    have hval : v.val ≤ (1#i64).val := AegisSpec.CheckOnesSegment.I64_le_iff v (1#i64) |>.mp hle
    rw [AegisSpec.CheckOnesSegment.I64_val_one] at hval
    omega
    

  theorem spec_5_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0)
        (hwit : ∃ j k, 0 < j ∧ j < k ∧ k < s.val.length ∧ isZero s j ∧ isOne s k), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r → r = false) := by
    sorry

  /-- Whenever check_ones_segment returns a result r: if no byte of s equals '0', then r = true; otherwise, letting z be the least index with s[z] = '0', r = true if and only if s[i] = '0' for every i with z <= i < len(s).
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. -/
  theorem spec_6 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
        ((∀ i, i < s.val.length → ¬ isZero s i) → r = true) ∧
          (∀ z, isZero s z → (∀ i, i < z → ¬ isZero s i) →
            (r = true ↔ ∀ i, z ≤ i → i < s.val.length → isZero s i)) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
          ((∀ i, i < s.val.length → ¬ isZero s i) → r = true) ∧
            (∀ z, isZero s z → (∀ i, i < z → ¬ isZero s i) →
              (r = true ↔ ∀ i, z ≤ i → i < s.val.length → isZero s i))) := by
    sorry

  /-- Let s' be the string obtained by appending n bytes equal to '0' to s. If check_ones_segment returns r on s and r' on s', then r = r'.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. Let n >= 0 be such that len(s)+n <= 100. -/
  theorem spec_7 (s s' : Slice U8) (n : Nat)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0)
      (hn : s.val.length + n ≤ 100)
      (hs' : s'.val = s.val ++ List.replicate n 48#u8) :
      ∀ r r', Aegis.CheckOnesSegment.check_ones_segment s = ok r →
        Aegis.CheckOnesSegment.check_ones_segment s' = ok r' → r = r' := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (s s' : Slice U8) (n : Nat)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0)
        (hn : s.val.length + n ≤ 100)
        (hs' : s'.val = s.val ++ List.replicate n 48#u8), ∀ r r', Aegis.CheckOnesSegment.check_ones_segment s = ok r →
          Aegis.CheckOnesSegment.check_ones_segment s' = ok r' → r = r') := by
    sorry

  /-- Let s' be the string obtained by prepending one byte equal to '1' to s, so s'[0]='1' and s'[i+1]=s[i] for 0 <= i < len(s). If check_ones_segment returns r on s and r' on s', then r = r'.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. Also len(s) <= 99. -/
  theorem spec_8 (s s' : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0)
      (hlen99 : s.val.length ≤ 99)
      (hs' : s'.val = 49#u8 :: s.val) :
      ∀ r r', Aegis.CheckOnesSegment.check_ones_segment s = ok r →
        Aegis.CheckOnesSegment.check_ones_segment s' = ok r' → r = r' := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (s s' : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0)
        (hlen99 : s.val.length ≤ 99)
        (hs' : s'.val = 49#u8 :: s.val), ∀ r r', Aegis.CheckOnesSegment.check_ones_segment s = ok r →
          Aegis.CheckOnesSegment.check_ones_segment s' = ok r' → r = r') := by
    sorry

  /-- For the concatenation s ++ t, whenever check_ones_segment returns a result r, r = false.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; s[0] = '1'; and check_ones_segment returns false on s. Let t be any byte sequence of length m with every byte '0' or '1' and len(s)+m <= 100. -/
  theorem spec_9 (s s' : Slice U8) (t : List U8) (m : Nat)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0)
      (hfalse : Aegis.CheckOnesSegment.check_ones_segment s = ok false)
      (ht_len : t.length = m)
      (ht_bits : ∀ b, b ∈ t → b.val = 48 ∨ b.val = 49)
      (hlen : s.val.length + m ≤ 100)
      (hs' : s'.val = s.val ++ t) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s' = ok r → r = false := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (s s' : Slice U8) (t : List U8) (m : Nat)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0)
        (hfalse : Aegis.CheckOnesSegment.check_ones_segment s = ok false)
        (ht_len : t.length = m)
        (ht_bits : ∀ b, b ∈ t → b.val = 48 ∨ b.val = 49)
        (hlen : s.val.length + m ≤ 100)
        (hs' : s'.val = s.val ++ t), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s' = ok r → r = false) := by
    sorry

  /-- Whenever check_ones_segment returns a result r on s', r = false.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; s[0] = '1'; and check_ones_segment returns false on s. Let s' be any string obtained from s by inserting one or more bytes equal to '0' at positions strictly greater than 0, with len(s') <= 100. -/
  theorem spec_10 (s s' : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0)
      (hfalse : Aegis.CheckOnesSegment.check_ones_segment s = ok false)
      (hlen' : s'.val.length ≤ 100)
      (hins : IsInsertZeros s s') :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s' = ok r → r = false := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (s s' : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0)
        (hfalse : Aegis.CheckOnesSegment.check_ones_segment s = ok false)
        (hlen' : s'.val.length ≤ 100)
        (hins : IsInsertZeros s s'), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s' = ok r → r = false) := by
    sorry

  /-- Let s0 be the string obtained from s by deleting every byte equal to '0'. Then s0 is nonempty, every byte of s0 is '1', and whenever check_ones_segment returns a result r on s0, r = true.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; s[0] = '1'; and check_ones_segment returns true on s. -/
  theorem spec_11 (s s0 : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0)
      (htrue : Aegis.CheckOnesSegment.check_ones_segment s = ok true)
      (hs0 : s0.val = s.val.filter (fun b => b.val != 48)) :
      1 ≤ s0.val.length ∧
        (∀ i, i < s0.val.length → isOne s0 i) ∧
        (∀ r, Aegis.CheckOnesSegment.check_ones_segment s0 = ok r → r = true) := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (s s0 : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0)
        (htrue : Aegis.CheckOnesSegment.check_ones_segment s = ok true)
        (hs0 : s0.val = s.val.filter (fun b => b.val != 48)), 1 ≤ s0.val.length ∧
          (∀ i, i < s0.val.length → isOne s0 i) ∧
          (∀ r, Aegis.CheckOnesSegment.check_ones_segment s0 = ok r → r = true)) := by
    sorry

  /-- The function check_ones_segment returns true on s.
    Preconditions: m and n are integers with 1 <= m, 0 <= n, and m+n <= 100. s is the binary string of length m+n with s[i] = '1' for 0 <= i < m and s[i] = '0' for m <= i < m+n. -/
  theorem spec_12 (s : Slice U8) (m n : Nat)
      (hm : 1 ≤ m) (hn : 0 ≤ n) (hsum : m + n ≤ 100)
      (hlen : s.val.length = m + n)
      (hones : ∀ i, i < m → isOne s i)
      (hzeros : ∀ i, m ≤ i → i < m + n → isZero s i) :
      Aegis.CheckOnesSegment.check_ones_segment s = ok true := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (s : Slice U8) (m n : Nat)
        (hm : 1 ≤ m) (hn : 0 ≤ n) (hsum : m + n ≤ 100)
        (hlen : s.val.length = m + n)
        (hones : ∀ i, i < m → isOne s i)
        (hzeros : ∀ i, m ≤ i → i < m + n → isZero s i), Aegis.CheckOnesSegment.check_ones_segment s = ok true) := by
    sorry

  /-- The function check_ones_segment returns false on s.
    Preconditions: a, b, c are integers with 1 <= a, 1 <= b, 1 <= c, and a+b+c <= 100. s is the binary string of length a+b+c with s[i] = '1' for 0 <= i < a, s[i] = '0' for a <= i < a+b, and s[i] = '1' for a+b <= i < a+b+c. -/
  theorem spec_13 (s : Slice U8) (a b c : Nat)
      (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hsum : a + b + c ≤ 100)
      (hlen : s.val.length = a + b + c)
      (h₁ : ∀ i, i < a → isOne s i)
      (h₂ : ∀ i, a ≤ i → i < a + b → isZero s i)
      (h₃ : ∀ i, a + b ≤ i → i < a + b + c → isOne s i) :
      Aegis.CheckOnesSegment.check_ones_segment s = ok false := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (s : Slice U8) (a b c : Nat)
        (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hsum : a + b + c ≤ 100)
        (hlen : s.val.length = a + b + c)
        (h₁ : ∀ i, i < a → isOne s i)
        (h₂ : ∀ i, a ≤ i → i < a + b → isZero s i)
        (h₃ : ∀ i, a + b ≤ i → i < a + b + c → isOne s i), Aegis.CheckOnesSegment.check_ones_segment s = ok false) := by
    sorry

  /-- Whenever check_ones_segment returns a result r, the number of maximal contiguous segments of ones in s is exactly 1 if r = true, and is at least 2 if r = false.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. -/
  theorem spec_14 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
        (r = true → numOnesSegments s = 1) ∧ (r = false → 2 ≤ numOnesSegments s) := by
    sorry

  theorem spec_14_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
          (r = true → numOnesSegments s = 1) ∧ (r = false → 2 ≤ numOnesSegments s)) := by
    sorry

  /-- Whenever check_ones_segment returns a result r, the number of maximal contiguous segments of ones in s is 1 + the number of indices i with 0 <= i < len(s)-1, s[i] = '0', and s[i+1] = '1'. In particular, r = true exactly when this number is 1, and r = false exactly when it is at least 2.
    Preconditions: s is a valid input: 1 <= len(s) <= 100; every s[i] is '0' or '1'; and s[0] = '1'. -/
  theorem spec_15 (s : Slice U8)
      (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
      (hbits : ∀ i, i < s.val.length → isBit s i)
      (hfirst : isOne s 0) :
      ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
        numOnesSegments s = 1 + numZeroOne s ∧
          (r = true ↔ numOnesSegments s = 1) ∧
          (r = false ↔ 2 ≤ numOnesSegments s) := by
    sorry

  theorem spec_15_neg :
      ¬ (∀ (s : Slice U8)
        (hlen_pos : 1 ≤ s.val.length) (hlen_le : s.val.length ≤ 100)
        (hbits : ∀ i, i < s.val.length → isBit s i)
        (hfirst : isOne s 0), ∀ r, Aegis.CheckOnesSegment.check_ones_segment s = ok r →
          numOnesSegments s = 1 + numZeroOne s ∧
            (r = true ↔ numOnesSegments s = 1) ∧
            (r = false ↔ 2 ≤ numOnesSegments s)) := by
    sorry

  end AegisSpec.CheckOnesSegment
