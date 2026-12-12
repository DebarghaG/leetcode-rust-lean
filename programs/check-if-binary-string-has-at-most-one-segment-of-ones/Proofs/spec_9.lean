import Aegis.CheckOnesSegment.Code.Funs
import Aeneas

/-
Proof of `spec_9` (check-if-binary-string-has-at-most-one-segment-of-ones).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckOnesSegment.Code.Spec9Aux

/-!
# Characterization of `check_ones_segment_loop`

This module develops a clean characterization of the segment-start counting
loop used in `Aegis.CheckOnesSegment.check_ones_segment`.  Because scalar
arithmetic on `I64` is monadic, we state the result existentially: the loop
returns `ok w` where `w.val = seg.val + cnt b n start`, i.e. the number of
"segment starts" in positions `[start, n)` of the byte list.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.Spec9

/-- Unfolding one iteration of `Aeneas.Std.loop`. -/
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (st : α) :
    Aeneas.Std.loop body st = Std.bind (body st) (fun r => match r with
      | ControlFlow.cont x => Aeneas.Std.loop body x
      | ControlFlow.done x => ok x) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- One step of `check_ones_segment_loop`: it binds the folded body. -/
theorem loop_step (s : Slice U8) (n : Usize) (seg : I64) (start : Usize) :
    Aegis.CheckOnesSegment.check_ones_segment_loop s n seg start =
      Aeneas.Std.loop (fun (segments1, i1) =>
        Aegis.CheckOnesSegment.check_ones_segment_loop.body s n segments1 i1) (seg, start) := by
  rfl

/-- Binding `ok` into a continuation that matches on `ControlFlow`. -/
theorem bind_cont_reduction {α β : Type} (f : α → Result β) (x : α) :
    (Std.bind (ok (ControlFlow.cont x)) (fun r => match r with
      | ControlFlow.cont y => f y
      | ControlFlow.done y => ok y)) = f x := by
  simp only [bind_ok]

/-- Termination of `check_ones_segment_loop`: if the body returns `ok (done seg)`,
    then the loop equals `ok seg`. -/
theorem loop_done (s : Slice U8) (n : Usize) (seg : I64) (start : Usize)
    (h : Aegis.CheckOnesSegment.check_ones_segment_loop.body s n seg start =
      ok (ControlFlow.done seg)) :
    Aegis.CheckOnesSegment.check_ones_segment_loop s n seg start = ok seg := by
  rw [loop_step, loop_unfold]
  show Aeneas.Std.bind (Aegis.CheckOnesSegment.check_ones_segment_loop.body s n seg start) _ = _
  rw [h]
  simp only [bind_ok]

/-- One iteration of `check_ones_segment_loop`: if the body returns `ok (cont next)`,
    then the loop equals the loop started at `next`. -/
theorem loop_iter (s : Slice U8) (n : Usize) (seg : I64) (start : Usize)
    (next : I64 × Usize)
    (h : Aegis.CheckOnesSegment.check_ones_segment_loop.body s n seg start =
      ok (ControlFlow.cont next)) :
    Aegis.CheckOnesSegment.check_ones_segment_loop s n seg start =
      Aegis.CheckOnesSegment.check_ones_segment_loop s n next.1 next.2 := by
  rw [loop_step, loop_unfold]
  show Aeneas.Std.bind (Aegis.CheckOnesSegment.check_ones_segment_loop.body s n seg start) _ = _
  rw [h]
  simp only [bind_ok]
  rfl

/-- Number of segment starts in positions `[start, n)` of the byte list `b`. -/
def cnt (b : List U8) (n start : Nat) : Nat :=
  if start < n then
    (if (b.getD start (0#u8) = 49#u8) ∧ (start = 0 ∨ b.getD (start - 1) (0#u8) ≠ 49#u8)
      then 1 else 0)
      + cnt b n (start + 1)
  else 0

/-- `check_bounds` returns `true` whenever the value is in range. -/
theorem check_bounds_true {ty : IScalarTy} {x : ℤ} (h : IScalar.inBounds ty x) :
    IScalar.check_bounds ty x = true := by
  simp only [IScalar.check_bounds, IScalar.inBounds] at *
  exact decide_eq_true h

/-- Reading a slice at an in-bounds index succeeds. -/
theorem idx_lt (s : Slice U8) (start : Usize) (h : start.val < s.val.length) :
    Slice.index_usize s start = ok s.val[start.val] := by
  unfold Aeneas.Std.Slice.index_usize
  have key : s.val[start.val]? = some s.val[start.val] :=
    ((some_getElem_eq_getElem?_iff (c := s.val) (i := start.val) h).mpr trivial).symm
  rw [show s[start]? = s.val[start.val]? from rfl, key]

/-- Scalar addition on `I64` succeeds when the result stays in range. -/
theorem scalar_add_ok (x y : I64)
    (h : IScalar.inBounds IScalarTy.I64 ((x : ℤ) + (y : ℤ))) :
    x + y =
      ok (IScalar.ofIntCore ((x : ℤ) + (y : ℤ)) ⟨by
        have := h.1; have := h.2; omega, by
        have := h.1; have := h.2; omega⟩) := by
  show Aeneas.Std.IScalar.add x y = _
  unfold Aeneas.Std.IScalar.add
  rw [IScalar.tryMk, IScalar.tryMkOpt, dif_pos]
  · rfl
  · exact check_bounds_true h

/-- Bounds for small naturals in `I64`. -/
theorem small_inBounds (k : Nat) (hk : k ≤ 2 ^ 62) :
    IScalar.cMin IScalarTy.I64 ≤ (k : ℤ) ∧ (k : ℤ) ≤ IScalar.cMax IScalarTy.I64 := by
  have hmin : IScalar.cMin IScalarTy.I64 = (-2 ^ 63 : ℤ) := rfl
  have hmax : IScalar.cMax IScalarTy.I64 = (2 ^ 63 - 1 : ℤ) := rfl
  rw [hmin, hmax]
  constructor
  · omega
  · push_cast; omega

/-- Adding one to `seg` stays in `I64` range when `seg ≤ 2^62`. -/
theorem seg_add_one_inBounds (seg : I64) (h : seg.val ≤ 2 ^ 62) :
    IScalar.inBounds IScalarTy.I64 (seg.val + (1 : ℤ)) := by
  have hs0 : (-2 ^ 63 : ℤ) ≤ seg.val := by
    have h := BitVec.le_toInt (w := 64) seg.bv
    have he : (64 : Nat) - 1 = 63 := rfl
    rw [he] at h
    exact h
  refine ⟨?_, ?_⟩
  · have hnum : IScalarTy.I64.numBits = 64 := rfl
    show (-2 ^ (IScalarTy.I64.numBits - 1) : ℤ) ≤ seg.val + 1
    rw [hnum]; omega
  · have hnum : IScalarTy.I64.numBits = 64 := rfl
    show seg.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1)
    rw [hnum]; omega

/-- Convert a natural number to `I64`. For `k ≤ 2^62` this is the obvious value. -/
def natCast (k : Nat) : I64 :=
  if h : k ≤ 2 ^ 62 then IScalar.ofInt (k : ℤ) (small_inBounds k h) else 0#i64

theorem natCast_eq (k : Nat) (h : k ≤ 2 ^ 62) :
    (natCast k : ℤ) = (k : ℤ) := by
  unfold natCast
  rw [dif_pos h]
  unfold IScalar.ofInt IScalar.ofIntCore IScalar.val
  norm_num
  have hk0 : (0:ℤ) ≤ (k:ℤ) := by positivity
  have hklt : (k:ℤ) < 18446744073709551616 := by
    have : (k:ℤ) ≤ 2 ^ 62 := by exact_mod_cast h
    omega
  rw [Int.emod_eq_of_lt hk0 hklt, max_eq_left (by omega)]
  apply Int.bmod_eq_of_le <;> omega

/-- `cnt` is bounded by `n - start`. -/
theorem cnt_le (b : List U8) (n start : Nat) : cnt b n start ≤ n - start := by
  induction gap : (n - start) using Nat.strong_induction_on generalizing start with
  | _ gap ih =>
      subst gap
      unfold cnt
      split
      · split <;>
          · have := ih (n - (start + 1)) (by omega) (start + 1) rfl
            omega
      · exact Nat.zero_le _

/-- Add-one on `Usize` succeeds when the result stays in bounds. -/
theorem uscalar_add_one_ok (u : Usize) (hub : u.val + 1 < 2 ^ System.Platform.numBits) :
    ∃ w : Usize, (u + 1#usize : Result Usize) = ok w ∧ w.val = u.val + 1 := by
  have hone : ((1#usize : Usize)).val = 1 := by rfl
  have hcond : UScalar.check_bounds UScalarTy.Usize (u.val + ((1#usize : Usize)).val) = true := by
    unfold UScalar.check_bounds
    rw [hone]
    simpa using hub
  have key : (u + 1#usize : Result Usize) = UScalar.add u (1#usize) := rfl
  rw [key]
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  rw [dite_eq_left hcond]
  refine ⟨UScalar.ofNatCore (u.val + ((1#usize : Usize)).val) _, rfl, ?_⟩
  unfold UScalar.val UScalar.ofNatCore
  show u.bv.toNat + (1#usize).bv.toNat = u.bv.toNat + 1
  have h1 : (1#usize : Usize).bv.toNat = 1 := by rfl
  rw [h1]

/-- Sub-one on `Usize` succeeds when the value is positive and stays in bounds. -/
theorem uscalar_sub_one_ok (u : Usize) (hub : 1 ≤ u.val) (hbr : u.val < 2 ^ System.Platform.numBits) :
    ∃ w : Usize, (u - 1#usize : Result Usize) = ok w ∧ w.val = u.val - 1 := by
  have hone : ((1#usize : Usize)).val = 1 := by rfl
  have key : (u - 1#usize : Result Usize) = UScalar.sub u (1#usize) := rfl
  rw [key]
  unfold UScalar.sub
  rw [if_neg (by rw [hone]; omega : ¬ (u.val < ((1#usize : Usize)).val))]
  refine ⟨BitVec.ofNat UScalarTy.Usize.numBits (u.val - ((1#usize : Usize)).val) #uscalar, rfl, ?_⟩
  show (BitVec.ofNat UScalarTy.Usize.numBits (u.val - ((1#usize : Usize)).val) #uscalar).bv.toNat = _
  have hval : (BitVec.ofNat UScalarTy.Usize.numBits (u.val - ((1#usize : Usize)).val) #uscalar).bv.toNat
      = (u.val - ((1#usize : Usize)).val) % 2 ^ UScalarTy.Usize.numBits := rfl
  rw [hval, hone]
  apply Nat.mod_eq_of_lt
  calc u.val - 1 < u.val := by omega
    _ < 2 ^ System.Platform.numBits := hbr

/-- The loop computes the segment-start count, by strong induction on `n - start`. -/
theorem loop_eq_cnt (s : Slice U8) (n : Usize) (hn : n.val ≤ 2 ^ 62)
    (hn32 : n.val < 2 ^ 32)
    (hlen : n.val = s.val.length) :
    ∀ (gap : Nat) (seg : I64) (start : Usize),
      n.val - start.val ≤ gap → (seg.val : ℤ) ≤ start.val →
      ∃ w : I64, Aegis.CheckOnesSegment.check_ones_segment_loop s n seg start = ok w ∧
        w.val = seg.val + cnt s.val n.val start.val := by
  intro gap
  induction gap with
  | zero =>
      intro seg start hgap hseg
      have hsn : ¬ (start < n) := by
        show ¬ (start.val < n.val); omega
      unfold Aegis.CheckOnesSegment.check_ones_segment_loop
      rw [loop_unfold]
      unfold Aegis.CheckOnesSegment.check_ones_segment_loop.body
      simp only []
      rw [if_neg hsn]
      have hsnNat : ¬ (start.val < n.val) := by
        show ¬ (start.val < n.val); omega
      refine ⟨seg, ?_, ?_⟩
      · simp
      · have hc : cnt s.val n.val start.val = 0 := by
          unfold cnt; rw [if_neg hsnNat]
        rw [hc]; simp
  | succ k ih =>
      intro seg start hgap hseg
      by_cases hlt : start.val < n.val
      · -- iteration case
        have hsn : (start < n) := by show start.val < n.val; exact hlt
        have hlt' : start.val < s.val.length := by rw [← hlen]; exact hlt
        have hidx : Slice.index_usize s start = ok s.val[start.val] :=
          idx_lt s start hlt'
        -- indicator of a start, matching `cnt`
        have hind : cnt s.val n.val start.val =
            (if (s.val.getD start.val (0#u8) = 49#u8) ∧
                (start.val = 0 ∨ s.val.getD (start.val - 1) (0#u8) ≠ 49#u8) then 1 else 0)
              + cnt s.val n.val (start.val + 1) := by
          rw [cnt]; rw [if_pos hlt]
        -- bounds facts
        have hub32 : start.val + 1 < 2 ^ System.Platform.numBits := by
          have h32 : (32 : Nat) ≤ System.Platform.numBits := by
            rcases System.Platform.numBits_eq with h | h <;> omega
          calc start.val + 1 ≤ n.val := by omega
            _ < 2 ^ 32 := hn32
            _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32
        -- the index successor's value
        have hsucc : ∃ w : Usize, (start + 1#usize : Result Usize) = ok w ∧ w.val = start.val + 1 :=
          uscalar_add_one_ok start hub32
        obtain ⟨i2w, hi2eq, hi2val⟩ := hsucc
        -- bounds for seg arithmetic
        have hseg_le : seg.val ≤ (2 ^ 62 : ℤ) := by
          have h1 : seg.val ≤ (n.val : ℤ) := by
            have : (start.val : ℤ) < (n.val : ℤ) := by exact_mod_cast hlt
            omega
          have h2 : (n.val : ℤ) ≤ (2 ^ 62 : ℤ) := by exact_mod_cast hn
          omega
        -- gap bound for the recursive call at i2w
        have hgapk : n.val - i2w.val ≤ k := by rw [hi2val]; omega
        have hseg_i2w : (seg.val : ℤ) ≤ i2w.val := by rw [hi2val]; omega
        have hseg1_i2w : seg.val + 1 ≤ i2w.val := by rw [hi2val]; omega
        -- reduce the body one iteration to `ok (cont (X, i2w))` for the right `X`.
        -- the byte value as `getD`
        have hbD : s.val.getD start.val (0#u8) = 49#u8 ↔ s.val[start.val] = 49#u8 := by
          rw [List.getD_eq_getElem _ _ hlt']
        by_cases hb : s.val[start.val] = 49#u8
        · -- byte = 49: a potential start
          by_cases hpos : start = 0#usize
          · -- start = 0: X = seg + 1, indicator = 1
            have hbnd := seg_add_one_inBounds seg hseg_le
            have hadd := scalar_add_ok seg (1#i64) hbnd
            have h1 : ((1#i64 : I64).val : ℤ) = 1 := rfl
            set X : I64 := IScalar.ofIntCore (seg.val + ((1#i64 : I64).val : ℤ))
              ⟨by have := hbnd.1; have := hbnd.2; rw [h1]; omega,
                by have := hbnd.1; have := hbnd.2; rw [h1]; omega⟩ with hXdef
            have hXval : X.val = seg.val + ((1#i64 : I64).val : ℤ) :=
              IScalar.ofInt_val_eq _
            -- body reduces with X
            have hbody : Aegis.CheckOnesSegment.check_ones_segment_loop.body s n seg start =
                ok (ControlFlow.cont (X, i2w)) := by
              unfold Aegis.CheckOnesSegment.check_ones_segment_loop.body
              rw [if_pos hsn, hidx]
              simp only [Std.pure_bind]
              rw [if_pos hb, if_pos hpos, hadd, hi2eq]
              simp only [Std.pure_bind]
            -- so the loop continues at X
            rw [loop_iter s n seg start (X, i2w) hbody]
            obtain ⟨w, hw_eq, hw_val⟩ := ih X i2w hgapk (by rw [hXval]; exact hseg1_i2w)
            refine ⟨w, hw_eq, ?_⟩
            rw [hw_val, hind, if_pos (by
              refine ⟨by rw [hbD]; exact hb, ?_⟩
              · left; rw [hpos]; rfl)]
            rw [hXval, hi2val]; push_cast; omega
          · -- start ≠ 0: read previous byte
            have hstart1 : 1 ≤ start.val := by
              by_contra h
              push_neg at h
              apply hpos
              have hz : start.val = 0 := by omega
              exact UScalar.val_eq_imp_iff.mpr hz
            have hbr : start.val < 2 ^ System.Platform.numBits := by
              calc start.val < n.val := hlt
                _ < 2 ^ 32 := hn32
                _ ≤ 2 ^ System.Platform.numBits := by
                    have h32 : (32 : Nat) ≤ System.Platform.numBits := by
                      rcases System.Platform.numBits_eq with h | h <;> omega
                    exact Nat.pow_le_pow_right (by norm_num) h32
            obtain ⟨i1w, hi1eq, hi1val⟩ := uscalar_sub_one_ok start hstart1 hbr
            have hprev_lt : i1w.val < s.val.length := by
              rw [hi1val]; omega
            have hprev_idx : Slice.index_usize s i1w = ok s.val[i1w.val] :=
              idx_lt s i1w hprev_lt
            have hpvD : s.val.getD i1w.val (0#u8) = 49#u8 ↔ s.val[i1w.val] = 49#u8 := by
              rw [List.getD_eq_getElem _ _ hprev_lt]
            by_cases hpv : s.val[i1w.val] = 49#u8
            · -- previous = 49: no new start, X = seg, indicator = 0
              have hbody : Aegis.CheckOnesSegment.check_ones_segment_loop.body s n seg start =
                  ok (ControlFlow.cont (seg, i2w)) := by
                unfold Aegis.CheckOnesSegment.check_ones_segment_loop.body
                rw [if_pos hsn, hidx]
                simp only [Std.pure_bind]
                rw [if_pos hb, if_neg hpos, hi1eq]
                simp only [Std.pure_bind]
                rw [hprev_idx]
                simp only [Std.pure_bind]
                rw [if_neg (by simp [hpv]), hi2eq]
                simp only [Std.pure_bind]
              rw [loop_iter s n seg start (seg, i2w) hbody]
              obtain ⟨w, hw_eq, hw_val⟩ := ih seg i2w hgapk hseg_i2w
              refine ⟨w, hw_eq, ?_⟩
              rw [hw_val, hind, if_neg (by
                rintro ⟨_, hor⟩
                rcases hor with hs0 | hpnv
                · exact hpos (UScalar.val_eq_imp_iff.mpr hs0)
                · apply hpnv
                  have hge : s.val.getD (start.val - 1) (0#u8) = s.val[i1w.val] := by
                    have hidx_eq : start.val - 1 = i1w.val := hi1val.symm
                    have hget : s.val.getD i1w.val (0#u8) = s.val[i1w.val] :=
                      List.getD_eq_getElem _ _ hprev_lt
                    calc s.val.getD (start.val - 1) (0#u8)
                        = s.val.getD i1w.val (0#u8) := by rw [hidx_eq]
                      _ = s.val[i1w.val] := hget
                  rw [hge]; exact hpv)]
              rw [hi2val]; simp
            · -- previous ≠ 49: X = seg + 1, indicator = 1
              have hbnd := seg_add_one_inBounds seg hseg_le
              have hadd := scalar_add_ok seg (1#i64) hbnd
              have h1 : ((1#i64 : I64).val : ℤ) = 1 := rfl
              set X : I64 := IScalar.ofIntCore (seg.val + ((1#i64 : I64).val : ℤ))
                ⟨by have := hbnd.1; have := hbnd.2; rw [h1]; omega,
                  by have := hbnd.1; have := hbnd.2; rw [h1]; omega⟩ with hXdef
              have hXval : X.val = seg.val + ((1#i64 : I64).val : ℤ) :=
                IScalar.ofInt_val_eq _
              have hbody : Aegis.CheckOnesSegment.check_ones_segment_loop.body s n seg start =
                  ok (ControlFlow.cont (X, i2w)) := by
                unfold Aegis.CheckOnesSegment.check_ones_segment_loop.body
                rw [if_pos hsn, hidx]
                simp only [Std.pure_bind]
                rw [if_pos hb, if_neg hpos]
                rw [hi1eq]
                simp only [Std.pure_bind]
                rw [hprev_idx]
                simp only [Std.pure_bind]
                rw [if_pos (by simpa using hpv), hadd, hi2eq]
                simp only [Std.pure_bind]
              rw [loop_iter s n seg start (X, i2w) hbody]
              obtain ⟨w, hw_eq, hw_val⟩ := ih X i2w hgapk (by rw [hXval]; exact hseg1_i2w)
              refine ⟨w, hw_eq, ?_⟩
              rw [hw_val, hind, if_pos (by
                refine ⟨by rw [hbD]; exact hb, ?_⟩
                · right
                  have key : s.val.getD (start.val - 1) (0#u8) = s.val[i1w.val] := by
                    have h1 : start.val - 1 = i1w.val := hi1val.symm
                    have hget : s.val.getD i1w.val (0#u8) = s.val[i1w.val] :=
                      List.getD_eq_getElem _ _ hprev_lt
                    rw [show s.val.getD (start.val - 1) (0#u8) = s.val.getD i1w.val (0#u8) from by
                      rw [h1]]
                    exact hget
                  rw [key]; exact hpv)]
              rw [hXval, hi2val]; push_cast; omega
        · -- byte ≠ 49: no start, X = seg, indicator = 0
          have hbody : Aegis.CheckOnesSegment.check_ones_segment_loop.body s n seg start =
              ok (ControlFlow.cont (seg, i2w)) := by
            unfold Aegis.CheckOnesSegment.check_ones_segment_loop.body
            rw [if_pos hsn, hidx]
            simp only [Std.pure_bind]
            rw [if_neg hb, hi2eq]
            simp only [Std.pure_bind]
          rw [loop_iter s n seg start (seg, i2w) hbody]
          obtain ⟨w, hw_eq, hw_val⟩ := ih seg i2w hgapk hseg_i2w
          refine ⟨w, hw_eq, ?_⟩
          rw [hw_val, hind, if_neg (by
            rintro ⟨h1, _⟩
            exact hb (hbD.mp h1)), hi2val]
          simp
      · -- termination case (start.val ≥ n.val)
        have hsn : ¬ (start < n) := by show ¬ (start.val < n.val); omega
        have hbody : Aegis.CheckOnesSegment.check_ones_segment_loop.body s n seg start =
            ok (ControlFlow.done seg) := by
          unfold Aegis.CheckOnesSegment.check_ones_segment_loop.body
          rw [if_neg hsn]
        rw [loop_done s n seg start hbody]
        refine ⟨seg, ?_, ?_⟩
        · simp
        · have hc : cnt s.val n.val start.val = 0 := by
            unfold cnt; rw [if_neg hlt]
          rw [hc]; simp

/-- `cnt` is monotone in the length bound `n`: a longer range collects at least as
    many segment starts. -/
theorem cnt_mono_n (b : List U8) (n₁ n₂ start : Nat) (h : n₁ ≤ n₂) :
    cnt b n₁ start ≤ cnt b n₂ start := by
  -- strong induction on the remaining range `n₂ - start`, with `n₁, n₂` fixed
  suffices H : ∀ (m : Nat), ∀ (start : Nat), n₁ ≤ n₂ → n₂ - start ≤ m →
      cnt b n₁ start ≤ cnt b n₂ start by
    exact H (n₂ - start) start h le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro start hmn hm
      rcases Nat.lt_or_ge start n₁ with hs | hs
      · -- start < n₁ ≤ n₂, both unfold with the same indicator
        have hsn2 : start < n₂ := by omega
        unfold cnt
        rw [if_pos hs, if_pos hsn2]
        have := ih (n₂ - (start + 1)) (by omega) (start + 1) hmn (by omega)
        omega
      · rcases Nat.lt_or_ge start n₂ with hs2 | hs2
        · -- n₁ ≤ start < n₂: left is 0, right is ≥ 0
          unfold cnt
          rw [if_neg (by omega), if_pos (by omega)]
          omega
        · -- start ≥ n₂: both 0
          unfold cnt
          rw [if_neg (by omega), if_neg (by omega)]

/-- `cnt` depends only on the prefix of the list of length `n`: if `b₁` and `b₂`
    agree on positions `< n`, their counts coincide for any `start ≤ n`. -/
theorem cnt_eq_prefix (b₁ b₂ : List U8) (n start : Nat)
    (hagree : ∀ i, i < n → b₁.getD i (0#u8) = b₂.getD i (0#u8))
    (hstart : start ≤ n) :
    cnt b₁ n start = cnt b₂ n start := by
  suffices H : ∀ (m : Nat), ∀ (start : Nat), n - start ≤ m →
      cnt b₁ n start = cnt b₂ n start by
    exact H (n - start) start le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro start hnm
      rcases Nat.lt_or_ge start n with hs | hs
      · -- start < n: both unfold, same indicator (agreement at `start` and `start-1`)
        unfold cnt
        rw [if_pos hs, if_pos hs]
        have hcur : b₁.getD start (0#u8) = b₂.getD start (0#u8) := hagree start hs
        have hprev : b₁.getD (start - 1) (0#u8) = b₂.getD (start - 1) (0#u8) :=
          hagree (start - 1) (by omega)
        have key : (if b₁.getD start (0#u8) = 49#u8 ∧
              (start = 0 ∨ b₁.getD (start - 1) (0#u8) ≠ 49#u8) then (1:Nat) else 0) =
            (if b₂.getD start (0#u8) = 49#u8 ∧
              (start = 0 ∨ b₂.getD (start - 1) (0#u8) ≠ 49#u8) then (1:Nat) else 0) := by
          have hor : (start = 0 ∨ b₁.getD (start - 1) (0#u8) ≠ 49#u8) ↔
              (start = 0 ∨ b₂.getD (start - 1) (0#u8) ≠ 49#u8) := by
            constructor
            · rintro (h0 | hne)
              · exact Or.inl h0
              · exact Or.inr (fun hcon => hne (by rw [hprev, hcon]))
            · rintro (h0 | hne)
              · exact Or.inl h0
              · exact Or.inr (fun hcon => hne (by rw [← hprev, hcon]))
          have hcur' : b₁.getD start (0#u8) = 49#u8 ↔ b₂.getD start (0#u8) = 49#u8 := by
            rw [hcur]
          have hcond : (b₁.getD start (0#u8) = 49#u8 ∧
                (start = 0 ∨ b₁.getD (start - 1) (0#u8) ≠ 49#u8)) =
              (b₂.getD start (0#u8) = 49#u8 ∧
                (start = 0 ∨ b₂.getD (start - 1) (0#u8) ≠ 49#u8)) :=
            propext (and_congr hcur' hor)
          simp only [hcond]
        rw [key]
        rw [ih (n - (start + 1)) (by omega) (start + 1) (by omega)]
      · -- start ≥ n: both 0
        unfold cnt
        rw [if_neg (by omega), if_neg (by omega)]

end Aegis.Spec9

end -- Aegis.CheckOnesSegment.Code.Spec9Aux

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
    sorry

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
    -- lengths
    have hlen_s : (Slice.len s).val = s.val.length := rfl
    have hlen_s' : (Slice.len s').val = s'.val.length := rfl
    have hlen_s'_val : s'.val.length = s.val.length + m := by
      rw [hs', List.length_append]; rw [ht_len]
    -- bounds on the lengths (len ≤ 100)
    have hle100 : s.val.length ≤ 100 := hlen_le
    have hlen_s'_le : s'.val.length ≤ 100 := by rw [hlen_s'_val]; omega
    -- byte lists agree on the prefix of length `s.val.length`
    have hagree : ∀ i, i < s.val.length →
        s'.val.getD i (0#u8) = s.val.getD i (0#u8) := by
      intro i hi
      rw [hs']
      have hbound : i < (s.val ++ t).length := by
        rw [List.length_append]; omega
      rw [List.getD_eq_getElem _ _ hbound, List.getD_eq_getElem _ _ hi,
        List.getElem_append_left hi]
    -- From `hfalse`: the loop on `s` returns a value `w` with `w.val = cnt s.val (len s) 0`
    -- and `false = decide (w ≤ 1)`, hence `cnt s.val (len s) 0 ≥ 2`.
    obtain ⟨ws, hws_eq, hws_val⟩ :=
      Aegis.Spec9.loop_eq_cnt s (Slice.len s) (by rw [hlen_s]; omega) (by rw [hlen_s]; omega)
        hlen_s (s.val.length) 0#i64 0#usize (by simp) (by simp)
    -- `check_ones_segment s` unfolds to the loop followed by `decide (· ≤ 1)`.
    have hdef_s : Aegis.CheckOnesSegment.check_ones_segment s =
        (Aegis.CheckOnesSegment.check_ones_segment_loop s (Slice.len s) 0#i64 0#usize) >>=
          (fun seg => (ok (decide (seg ≤ 1#i64)) : Result Bool)) := rfl
    rw [hws_eq] at hdef_s
    -- now `hdef_s : (ok ws) >>= (fun seg => ok (seg ≤ 1)) = ok false`
    have hval_s : ((ok ws : Result I64) >>= (fun seg => (ok (decide (seg ≤ 1#i64)) : Result Bool))) =
        ok (decide (ws ≤ 1#i64)) := by simp
    rw [hval_s] at hdef_s
    have hws2 : (2 : ℤ) ≤ ws.val := by
      have hbf : decide (ws ≤ 1#i64) = false :=
        Result.ok.injEq.mp (hdef_s.symm.trans hfalse)
      have hnot : ¬ ((ws.val : ℤ) ≤ 1) := by
        rw [decide_eq_false_iff_not] at hbf; exact hbf
      omega
    -- so cnt s.val (len s) 0 ≥ 2
    have hcnt_s_ge : 2 ≤ Aegis.Spec9.cnt s.val (Slice.len s).val 0 := by
      have heq : (ws.val : ℤ) = (0 : ℤ) + (Aegis.Spec9.cnt s.val (Slice.len s).val 0 : ℤ) := by
        rw [hws_val]
        norm_num
      omega
    -- For `s'`: the loop returns `w'` with `w'.val = cnt s'.val (len s') 0`.
    obtain ⟨ws', hws'_eq, hws'_val⟩ :=
      Aegis.Spec9.loop_eq_cnt s' (Slice.len s') (by rw [hlen_s']; omega) (by rw [hlen_s']; omega)
        hlen_s' (s'.val.length) 0#i64 0#usize (by simp) (by simp)
    intro r hr
    -- unfold check_ones_segment s'
    have hdef_s' : Aegis.CheckOnesSegment.check_ones_segment s' =
        (Aegis.CheckOnesSegment.check_ones_segment_loop s' (Slice.len s') 0#i64 0#usize) >>=
          (fun seg => (ok (decide (seg ≤ 1#i64)) : Result Bool)) := rfl
    rw [hws'_eq] at hdef_s'
    have hval_s' : ((ok ws' : Result I64) >>=
        (fun seg => (ok (decide (seg ≤ 1#i64)) : Result Bool))) =
        ok (decide (ws' ≤ 1#i64)) := by simp
    rw [hval_s'] at hdef_s'
    -- now hdef_s' : check_ones_segment s' = ok (decide (ws' ≤ 1))
    have heq : (ok (decide (ws' ≤ 1#i64)) : Result Bool) = ok r := by
      rw [← hdef_s', hr]
    have hreq : r = decide (ws' ≤ 1#i64) :=
      (Result.ok.injEq.mp heq).symm
    -- show ¬ (ws' ≤ 1), so r = false
    have hcnt_s'_ge : 2 ≤ Aegis.Spec9.cnt s'.val (Slice.len s').val 0 := by
      have hmono : Aegis.Spec9.cnt s'.val (Slice.len s).val 0 ≤
          Aegis.Spec9.cnt s'.val (Slice.len s').val 0 :=
        Aegis.Spec9.cnt_mono_n s'.val (Slice.len s).val (Slice.len s').val 0 (by omega)
      have hprefix : Aegis.Spec9.cnt s'.val (Slice.len s).val 0 =
          Aegis.Spec9.cnt s.val (Slice.len s).val 0 :=
        Aegis.Spec9.cnt_eq_prefix s'.val s.val (Slice.len s).val 0 hagree (by simp)
      omega
    have hws'_2 : (2 : ℤ) ≤ ws'.val := by
      have heq : (ws'.val : ℤ) = (0 : ℤ) + (Aegis.Spec9.cnt s'.val (Slice.len s').val 0 : ℤ) := by
        rw [hws'_val]
        norm_num
      omega
    have hnot : ¬ ((ws'.val : ℤ) ≤ 1) := by omega
    rw [hreq]
    simp only [decide_eq_false_iff_not]
    intro hc
    exact hnot (by exact_mod_cast hc)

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
