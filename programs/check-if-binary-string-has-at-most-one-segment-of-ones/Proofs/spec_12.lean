import Aegis.CheckOnesSegment.Code.Funs

/-
Proof of `spec_12` (check-if-binary-string-has-at-most-one-segment-of-ones).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckOnesSegment.Dev.CheckOnes

/-!
Helper lemmas for computing `check_ones_segment_loop` on a fixed input string.
-/

open Aegis.CheckOnesSegment
open Aeneas Std

namespace Aegis.CheckOnesSegment.Dev

/-- Every Usize value is below `2 ^ numBits`. -/
theorem uscalar_val_lt_two_pow (x : Std.Usize) :
    x.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax x

/-- One-step unfolding of the loop. -/
theorem loop_unfold_aux (s : Aeneas.Std.Slice Std.U8) (n : Std.Usize) (a : Std.I64) (b : Std.Usize) :
    check_ones_segment_loop s n a b =
      Aeneas.Std.loop (fun p => (check_ones_segment_loop.body s n p.1 p.2)) (a, b) := by
  rfl

theorem loop_unfold (s : Aeneas.Std.Slice Std.U8) (n : Std.Usize) (seg : Std.I64) (i : Std.Usize) :
    check_ones_segment_loop s n seg i =
      (check_ones_segment_loop.body s n seg i) >>= (fun r => match r with
        | Std.ControlFlow.cont x => check_ones_segment_loop s n x.1 x.2
        | Std.ControlFlow.done x => Std.Result.ok x) := by
  conv_lhs => rw [check_ones_segment_loop, Aeneas.Std.loop]
  dsimp only
  congr 1
  funext r
  match r with
  | Std.ControlFlow.cont x => dsimp only; rw [loop_unfold_aux]
  | Std.ControlFlow.done x => dsimp only

/-- The Usize index of a slice relates to the underlying list indexing. -/
theorem slice_index_usize_eq (v : Aeneas.Std.Slice Std.U8) (i : Std.Usize) (h : i.val < v.val.length) :
    Aeneas.Std.Slice.index_usize v i = Std.Result.ok (v.val[i.val]) := by
  unfold Aeneas.Std.Slice.index_usize
  rw [show v[i]? = some (v.val[i.val]) from List.getElem?_eq_getElem h]

/-- Monadic Usize `+ 1` computes normally when the result is in range. -/
theorem uscalar_add_one (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize) = Std.Result.ok (⟨i.val + 1, h⟩ : Std.Usize) := by
  show UScalar.add i (1#usize) = _
  show UScalar.tryMk UScalarTy.Usize (↑i + ↑(1#usize)) = _
  have hb : UScalar.check_bounds UScalarTy.Usize (↑i + ↑(1#usize)) = true := by
    unfold UScalar.check_bounds
    simp only [decide_eq_true_eq]
    have : (↑(1#usize) : Nat) = 1 := by decide
    omega
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dif_pos hb]
  rfl

/-- The loop body one-step equation (byte ≠ '1'): the loop continues at the
next index `⟨i.val+1, _⟩` with the same segment counter. -/
theorem body_step (s : Aeneas.Std.Slice Std.U8) (n : Std.Usize) (seg : Std.I64) (i : Std.Usize)
    (hlt : i < n) (b : Std.U8) (hb : Aeneas.Std.Slice.index_usize s i = Std.Result.ok b)
    (hbne : b ≠ 49#u8) (hbound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    check_ones_segment_loop.body s n seg i =
      Std.Result.ok (Std.ControlFlow.cont (seg, (⟨i.val + 1, hbound⟩ : Std.Usize))) := by
  unfold check_ones_segment_loop.body
  rw [hb]
  simp only [if_pos hlt, bind_ok, if_neg hbne]
  rw [uscalar_add_one i hbound]
  simp

/-- If the body returns a continuation, the loop continues at the next index. -/
theorem loop_step (s : Aeneas.Std.Slice Std.U8) (n : Std.Usize) (seg : Std.I64) (i : Std.Usize)
    (i' : Std.Usize) (hbody : check_ones_segment_loop.body s n seg i = Std.Result.ok (Std.ControlFlow.cont (seg, i'))) :
    check_ones_segment_loop s n seg i = check_ones_segment_loop s n seg i' := by
  rw [loop_unfold, hbody]
  rw [bind_tc_ok]

/-- If the body returns a continuation with a new segment value, the loop
continues at the next index with the new segment counter. -/
theorem loop_step_seg (s : Aeneas.Std.Slice Std.U8) (n : Std.Usize) (seg : Std.I64) (i : Std.Usize)
    (seg' : Std.I64) (i' : Std.Usize)
    (hbody : check_ones_segment_loop.body s n seg i = Std.Result.ok (Std.ControlFlow.cont (seg', i'))) :
    check_ones_segment_loop s n seg i = check_ones_segment_loop s n seg' i' := by
  rw [loop_unfold, hbody]
  rw [bind_tc_ok]

/-- The segment counter is preserved when stepping through indices whose byte
is not '1', until we reach an index outside the loop range. -/
theorem loop_zeros (s : Aeneas.Std.Slice Std.U8) (n : Std.Usize) (seg : Std.I64) (i : Std.Usize)
    (hnlen : n.val ≤ s.val.length)
    (hbound : ∀ k : Std.Usize, i.val ≤ k.val → k.val < n.val → k.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hbyte : ∀ k : Std.Usize, i.val ≤ k.val → k.val < n.val → ∀ b : Std.U8, Aeneas.Std.Slice.index_usize s k = Std.Result.ok b → b ≠ 49#u8) :
    check_ones_segment_loop s n seg i = Std.Result.ok seg := by
  -- strong induction on n.val - j.val, for any start index j with i ≤ j.
  have key : ∀ d : Nat, ∀ j : Std.Usize, i.val ≤ j.val → n.val - j.val = d →
      check_ones_segment_loop s n seg j = Std.Result.ok seg := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro j hji hdi
      by_cases hlt : j < n
      · -- j < n: byte at j ≠ 49, continue
        have hilt : j.val < n.val := (UScalar.lt_equiv j n).mp hlt
        have hbne : ∀ b : Std.U8, Aeneas.Std.Slice.index_usize s j = Std.Result.ok b → b ≠ 49#u8 :=
          hbyte j hji hilt
        have hlen : j.val < s.val.length := _root_.lt_of_lt_of_le hilt hnlen
        have hbi : Aeneas.Std.Slice.index_usize s j = Std.Result.ok (s.val[j.val]) :=
          slice_index_usize_eq s j hlen
        have hbval : s.val[j.val] ≠ 49#u8 := hbne _ hbi
        have hbound_j : j.val + 1 < 2 ^ UScalarTy.Usize.numBits :=
          hbound j hji hilt
        have hbody := body_step s n seg j hlt (s.val[j.val]) hbi hbval hbound_j
        set j' : Std.Usize := (⟨j.val + 1, hbound_j⟩ : Std.Usize) with hj'
        rw [loop_step s n seg j j' hbody]
        -- apply IH at j'
        have hlt_d : n.val - j'.val < d := by
          rw [← hdi]
          have hj'v : j'.val = j.val + 1 := rfl
          omega
        have hij : i.val ≤ j'.val := by
          have hj'v : j'.val = j.val + 1 := rfl
          omega
        exact ih (n.val - j'.val) hlt_d j' hij rfl
      · -- j ≥ n: body returns done seg
        have hge : n.val ≤ j.val := by
          by_contra hc
          exact hlt (by rw [UScalar.lt_equiv]; omega)
        rw [loop_unfold]
        unfold check_ones_segment_loop.body
        have hlt' : ¬ j < n := hlt
        rw [if_neg (by rw [UScalar.lt_equiv] at hlt'; exact hlt')]
        rw [bind_tc_ok]
  exact key (n.val - i.val) i (_root_.le_refl i.val) rfl

set_option pp.numericTypes true in
theorem ofNat_sub_eq (k : Std.Usize) (h : k.val - 1 < 2 ^ UScalarTy.Usize.numBits) :
    (BitVec.ofNat UScalarTy.Usize.numBits (k.val - 1)) = ({ toFin := ⟨k.val - 1, h⟩ } : BitVec UScalarTy.Usize.numBits) := by
  apply BitVec.toFin_inj.mp
  apply Fin.ext
  show (BitVec.ofNat UScalarTy.Usize.numBits (k.val - 1)).toNat = k.val - 1
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- The value carried by `seg + 1#i64` when `seg` is small enough not to overflow. -/
def segInc (seg : Std.I64) (h : seg.bv.toInt + 1 < 2^63) : Std.I64 :=
  IScalar.ofIntCore (↑seg + (↑(1#i64) : ℤ))
    ⟨by
      have h := BitVec.le_toInt (w := 64) seg.bv
      show (-2:ℤ) ^ (IScalarTy.I64.numBits - 1) ≤ seg.bv.toInt + ↑(1#i64)
      have he : IScalarTy.I64.numBits - 1 = 63 := by decide
      rw [he]
      have h1 : (↑(1#i64) : ℤ) = 1 := by decide
      rw [h1]
      have hlow : -(2:ℤ)^(63:ℕ) ≤ seg.bv.toInt := by simpa using h
      have hhigh : seg.bv.toInt < 2^(63:ℕ) := by
        have := BitVec.toInt_lt (w := 64) (x := seg.bv)
        simpa using this
      have : (-2:ℤ)^(63:ℕ) = -(2^(63:ℕ)) := by ring
      rw [this]
      omega, by
      have h := BitVec.toInt_lt (w := 64) (x := seg.bv)
      show (seg.bv.toInt + ↑(1#i64) : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1)
      have he : IScalarTy.I64.numBits - 1 = 63 := by decide
      rw [he]
      have h1 : (↑(1#i64) : ℤ) = 1 := by decide
      rw [h1]
      have hhigh : seg.bv.toInt < 2^(63:ℕ) := by simpa using h
      omega⟩

theorem segInc_zero (h : (0#i64 : Std.I64).bv.toInt + 1 < 2^63) :
    segInc (0#i64) h = (1#i64 : Std.I64) := by
  unfold segInc
  congr 1

theorem i64_add_one_range (seg : Std.I64) (h : seg.bv.toInt + 1 < 2^63) :
    (seg + 1#i64 : Result (IScalar IScalarTy.I64)) = Std.Result.ok (segInc seg h) := by
  show IScalar.add seg (1#i64) = _
  show IScalar.tryMk IScalarTy.I64 (↑seg + ↑(1#i64)) = _
  have hb : IScalar.check_bounds IScalarTy.I64 (↑seg + ↑(1#i64)) = true := by
    unfold IScalar.check_bounds
    simp only [decide_eq_true_eq]
    have hb64 : IScalarTy.I64.numBits = 64 := by decide
    rw [hb64]
    have hlow : -(2:ℤ)^(63:ℕ) ≤ seg.bv.toInt := by simpa using BitVec.le_toInt (w := 64) seg.bv
    have hhigh : seg.bv.toInt < 2^(63:ℕ) := by
      have := BitVec.toInt_lt (w := 64) (x := seg.bv); simpa using this
    have h1 : (↑(1#i64) : ℤ) = 1 := by decide
    show (-2:ℤ)^(64-1) ≤ seg.bv.toInt + ↑(1#i64) ∧ seg.bv.toInt + ↑(1#i64) < 2^(64-1)
    have hsgn : (-2:ℤ)^(64-1) = -(2^(63:ℕ)) := by norm_num
    rw [hsgn, h1, show (64:ℕ)-1 = 63 from rfl]
    exact ⟨by omega, by omega⟩
  unfold IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos hb]
  rfl

theorem usize_add_one_zero :
    ((0#usize : Std.Usize) + 1#usize : Result Std.Usize) = Std.Result.ok (1#usize) := by
  show UScalar.add (0#usize) (1#usize) = _
  show UScalar.tryMk UScalarTy.Usize (↑(0#usize) + ↑(1#usize)) = _
  have hb : UScalar.check_bounds UScalarTy.Usize (↑(0#usize) + ↑(1#usize)) = true := by
    unfold UScalar.check_bounds
    simp only [decide_eq_true_eq]
    have h1 : (↑(0#usize) : Nat) = 0 := by decide
    have h2 : (↑(1#usize) : Nat) = 1 := by decide
    rw [h1, h2]
    have hpos : 0 < UScalarTy.Usize.numBits := by
      show 0 < System.Platform.numBits
      exact System.Platform.numBits_pos
    have : (1 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
      calc (1:Nat) < 2^1 := by norm_num
        _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hpos
    omega
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dif_pos hb]
  rfl

/-- Step lemma for index 0 in the ones region: increments the segment counter. -/
theorem body_step_ones_zero (s : Aeneas.Std.Slice Std.U8) (n : Std.Usize) (seg : Std.I64)
    (h0 : (0#usize : Std.Usize) < n) (b : Std.U8)
    (hb : Aeneas.Std.Slice.index_usize s (0#usize) = Std.Result.ok b) (hb49 : b = 49#u8)
    (hseg : seg.bv.toInt + 1 < 2^63) :
    check_ones_segment_loop.body s n seg (0#usize) =
      Std.Result.ok (Std.ControlFlow.cont (segInc seg hseg, (1#usize : Std.Usize))) := by
  unfold check_ones_segment_loop.body
  rw [hb]
  simp only [bind_ok, if_pos h0, if_pos hb49, if_true]
  rw [i64_add_one_range seg hseg, usize_add_one_zero]
  simp only [bind_ok]

/-- Monadic Usize `- 1` computes normally when the index is at least `1`. -/
theorem usize_sub_one (k : Std.Usize) (hk : (1#usize : Std.Usize) ≤ k)
    (h : k.val - 1 < 2 ^ UScalarTy.Usize.numBits) :
    (k - 1#usize : Result Std.Usize) = Std.Result.ok (⟨k.val - 1, h⟩ : Std.Usize) := by
  show UScalar.sub k (1#usize) = _
  have hlt : ¬ ((↑k : Nat) < ↑(1#usize)) := by
    have : (↑(1#usize) : Nat) = 1 := by decide
    have hkval : (1#usize : Std.Usize).val ≤ k.val := hk
    omega
  show UScalar.sub k (1#usize) = _
  unfold UScalar.sub
  rw [if_neg hlt]
  have h1 : (↑(1#usize) : Nat) = 1 := by decide
  rw [h1]
  congr 1
  exact congrArg UScalar.mk (ofNat_sub_eq k h)

/-- Step lemma preserving the segment counter at an index `k ≥ 1` inside the ones region. -/
theorem body_step_ones_preserve (s : Aeneas.Std.Slice Std.U8) (n : Std.Usize) (seg : Std.I64)
    (k : Std.Usize) (hk1 : (1#usize : Std.Usize) ≤ k) (hkn : k < n)
    (b : Std.U8) (hb : Aeneas.Std.Slice.index_usize s k = Std.Result.ok b) (hb49 : b = 49#u8)
    (v : Std.Usize) (hsub : k - 1#usize = Std.Result.ok v)
    (bv : Std.U8) (hbv : Aeneas.Std.Slice.index_usize s v = Std.Result.ok bv) (hbv49 : bv = 49#u8)
    (knext : Std.Usize) (hknext : k + 1#usize = Std.Result.ok knext) :
    check_ones_segment_loop.body s n seg k =
      Std.Result.ok (Std.ControlFlow.cont (seg, knext)) := by
  unfold check_ones_segment_loop.body
  rw [hb]
  have hk0 : k ≠ 0#usize := by
    intro hc; rw [hc] at hk1; exact absurd hk1 (by decide)
  simp only [bind_ok, if_pos hkn, if_pos hb49, if_neg hk0]
  rw [hsub]
  simp only [bind_ok]
  rw [hbv, hbv49]
  simp only [bind_ok]
  rw [if_neg (show ¬ ((49#u8 != 49#u8) = true) by decide)]
  rw [hknext]
  simp only [bind_ok]

/-- Walking the ones region: from index `1` with segment counter `c`, the loop
reaches index `m` with the same counter, provided all indices below `m` hold byte `49`. -/
theorem loop_ones (s : Aeneas.Std.Slice Std.U8) (n : Std.Usize) (c : Std.I64)
    (m : Nat) (hm : m ≤ n.val)
    (hmbit : m < 2 ^ UScalarTy.Usize.numBits)
    (hnlen : n.val ≤ s.val.length)
    (hbound : ∀ k : Std.Usize, k.val < m → k.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hones : ∀ j : Std.Usize, j.val < m → ∀ b : Std.U8,
      Aeneas.Std.Slice.index_usize s j = Std.Result.ok b → b = 49#u8) :
    ∀ k : Std.Usize, 1 ≤ k.val → k.val ≤ m →
      check_ones_segment_loop s n c k =
        check_ones_segment_loop s n c (⟨m, hmbit⟩ : Std.Usize) := by
  have key : ∀ d : Nat, ∀ j : Std.Usize, 1 ≤ j.val → j.val ≤ m → m - j.val = d →
      check_ones_segment_loop s n c j =
        check_ones_segment_loop s n c (⟨m, hmbit⟩ : Std.Usize) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro j hnj hjm hd
      by_cases hlast : j.val = m
      · have : j = (⟨m, hmbit⟩ : Std.Usize) :=
          UScalar.val_eq_imp_iff.mpr hlast
        rw [this]
      · have hjlt : j.val < m := by omega
        have hjn : j < n := by
          rw [UScalar.lt_equiv]; omega
        have hbj : ∀ b : Std.U8, Aeneas.Std.Slice.index_usize s j = Std.Result.ok b → b = 49#u8 :=
          hones j hjlt
        have hlen : j.val < s.val.length :=
          _root_.lt_of_lt_of_le hjlt (_root_.le_trans hm hnlen)
        have hbi : Aeneas.Std.Slice.index_usize s j = Std.Result.ok (s.val[j.val]) :=
          slice_index_usize_eq s j hlen
        have hbj49 : s.val[j.val] = 49#u8 := hbj _ hbi
        have hk1 : (1#usize : Std.Usize) ≤ j :=
          (Bvify.Usize.le_bv _ _).mpr (by show (1:Nat) ≤ j.val; omega)
        have hvbound : j.val - 1 < 2 ^ UScalarTy.Usize.numBits := by
          have := hbound j hjlt; omega
        have hsub : j - 1#usize = Std.Result.ok (⟨j.val - 1, hvbound⟩ : Std.Usize) :=
          usize_sub_one j hk1 hvbound
        set v : Std.Usize := (⟨j.val - 1, hvbound⟩ : Std.Usize) with hv
        have hvj : v.val = j.val - 1 := rfl
        have hpvm : v.val < m := by rw [hvj]; omega
        have hbv : ∀ b : Std.U8, Aeneas.Std.Slice.index_usize s v = Std.Result.ok b → b = 49#u8 :=
          hones v hpvm
        have hvl : v.val < s.val.length :=
          _root_.lt_of_lt_of_le hpvm (_root_.le_trans hm hnlen)
        have hbiv : Aeneas.Std.Slice.index_usize s v = Std.Result.ok (s.val[v.val]) :=
          slice_index_usize_eq s v hvl
        have hbv49 : s.val[v.val] = 49#u8 := hbv _ hbiv
        have hknext : j + 1#usize = Std.Result.ok (⟨j.val + 1, hbound j hjlt⟩ : Std.Usize) :=
          uscalar_add_one j (hbound j hjlt)
        set knext : Std.Usize := (⟨j.val + 1, hbound j hjlt⟩ : Std.Usize) with hkn
        have hbj_eq : Aeneas.Std.Slice.index_usize s j = Std.Result.ok (49#u8) := by
          rw [hbi, hbj49]
        have hbody := body_step_ones_preserve s n c j hk1 hjn (49#u8) hbj_eq rfl v hsub
          (s.val[v.val]) hbiv hbv49 knext hknext
        have hstep := loop_step s n c j knext hbody
        rw [hstep]
        have hd' : m - knext.val < d := by
          have hknextv : knext.val = j.val + 1 := rfl
          rw [← hd]
          rw [hknextv]
          omega
        have hnj' : 1 ≤ knext.val := by show 1 ≤ j.val + 1; omega
        have hjm' : knext.val ≤ m := by show j.val + 1 ≤ m; omega
        exact ih (m - knext.val) hd' knext hnj' hjm' rfl
  intro k hk1 hkm
  exact key (m - k.val) k hk1 hkm rfl

/-- Walking the ones region from index `0` with segment `0` reaches index `m`
with segment `segInc 0`. -/
theorem loop_ones_start (s : Aeneas.Std.Slice Std.U8) (n : Std.Usize)
    (m : Nat) (hm : 1 ≤ m) (hmn : m ≤ n.val) (hnlen : n.val ≤ s.val.length)
    (hmbit : m < 2 ^ UScalarTy.Usize.numBits)
    (hbound : ∀ k : Std.Usize, k.val < m → k.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hones : ∀ j : Std.Usize, j.val < m → ∀ b : Std.U8,
      Aeneas.Std.Slice.index_usize s j = Std.Result.ok b → b = 49#u8) :
    check_ones_segment_loop s n (0#i64) (0#usize) =
      check_ones_segment_loop s n (segInc (0#i64) (by decide)) (⟨m, hmbit⟩ : Std.Usize) := by
  have h0lt : (0#usize : Std.Usize) < n := by
    rw [UScalar.lt_equiv]; show 0 < n.val; omega
  have hseg : (0#i64 : Std.I64).bv.toInt + 1 < 2^63 := by decide
  have hlen0 : (0#usize : Std.Usize).val < s.val.length := by
    show (0:Nat) < s.val.length; omega
  have hbi := slice_index_usize_eq s (0#usize) hlen0
  have hb0 : Aeneas.Std.Slice.index_usize s (0#usize) = Std.Result.ok (49#u8) := by
    have hval := hones (0#usize) (by show (0:Nat) < m; omega) (s.val[(0#usize : Std.Usize).val]) hbi
    rw [hbi, hval]
  have hbody := body_step_ones_zero s n (0#i64) h0lt (49#u8) hb0 rfl hseg
  have hstep := loop_step_seg s n (0#i64) (0#usize) (segInc (0#i64) hseg) (1#usize) hbody
  rw [hstep]
  -- now apply loop_ones from index 1
  have h1val : (1#usize : Std.Usize).val = 1 := by decide
  exact loop_ones s n (segInc (0#i64) hseg) m hmn hmbit hnlen hbound hones (1#usize)
    (by rw [h1val]) (by rw [h1val]; omega)

/-- Walking the zeros region from index `m` to the end preserves the segment. -/
theorem loop_zeros_start (s : Aeneas.Std.Slice Std.U8) (n : Std.Usize) (seg : Std.I64)
    (m : Nat) (hmn : m ≤ n.val) (hnlen : n.val ≤ s.val.length)
    (hmbit : m < 2 ^ UScalarTy.Usize.numBits)
    (hbound : ∀ k : Std.Usize, k.val < n.val → k.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hzeros : ∀ j : Std.Usize, m ≤ j.val → j.val < n.val → ∀ b : Std.U8,
      Aeneas.Std.Slice.index_usize s j = Std.Result.ok b → b = 48#u8) :
    check_ones_segment_loop s n seg (⟨m, hmbit⟩ : Std.Usize) =
      Std.Result.ok seg := by
  -- indices reached are in [m, n.val); all have byte 48 ≠ 49.
  apply loop_zeros s n seg (⟨m, hmbit⟩ : Std.Usize) hnlen
  · intro k hik hkn
    exact hbound k hkn
  · intro k hik hkn b hb
    have hkge : m ≤ k.val := hik
    have hbv := hzeros k hkge hkn b hb
    rw [hbv]; decide

end Aegis.CheckOnesSegment.Dev

end -- Aegis.CheckOnesSegment.Dev.CheckOnes

/-!
# Specifications of `Aegis.CheckOnesSegment.check_ones_segment`

LeetCode problem `check-if-binary-string-has-at-most-one-segment-of-ones`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result Aegis.CheckOnesSegment Aegis.CheckOnesSegment.Dev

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
    set N : Std.Usize := Slice.len s with hN
    -- N.val = s.val.length = m + n
    have hNval : N.val = m + n := by rw [hN, Slice.len_val]; exact hlen
    -- the universal numBits bound
    have hNbit : N.val < 2 ^ UScalarTy.Usize.numBits := Dev.uscalar_val_lt_two_pow N
    -- m < 2^numBits
    have hmbit : m < 2 ^ UScalarTy.Usize.numBits := by omega
    -- n.val ≤ length
    have hnlen : N.val ≤ s.val.length := by rw [hNval]; exact le_of_eq hlen.symm
    -- bound for any index below N.val
    have hbound : ∀ k : Std.Usize, k.val < N.val → k.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      intro k hk
      omega
    -- convert hones to index_usize form
    have hones' : ∀ j : Std.Usize, j.val < m → ∀ b : Std.U8,
        Aeneas.Std.Slice.index_usize s j = Std.Result.ok b → b = 49#u8 := by
      intro j hj b hb
      have hjlen : j.val < s.val.length := by
        have : j.val < m + n := by omega
        omega
      have hbi := Dev.slice_index_usize_eq s j hjlen
      rw [hbi] at hb
      -- hb : ok (s.val[j.val]) = ok b
      have hval : s.val[j.val] = 49#u8 := by
        have ho : byteAt s j.val = some 49 := hones j.val hj
        unfold byteAt at ho
        rw [List.getElem?_eq_getElem hjlen] at ho
        -- ho : (some (s.val[j.val])).map (·.val) = some 49
        simp only [Option.map_some] at ho
        -- ho : some (s.val[j.val]).val = some 49
        apply UScalar.val_eq_imp_iff.mpr
        exact_mod_cast (Option.some.injEq _ _ ▸ ho)
      simp only [Result.ok.injEq] at hb
      exact hb.symm.trans hval
    -- convert hzeros to index_usize form
    have hzeros' : ∀ j : Std.Usize, m ≤ j.val → j.val < N.val → ∀ b : Std.U8,
        Aeneas.Std.Slice.index_usize s j = Std.Result.ok b → b = 48#u8 := by
      intro j hmj hjN b hb
      have hjlen : j.val < s.val.length := by rw [hNval] at hjN; omega
      have hbi := Dev.slice_index_usize_eq s j hjlen
      rw [hbi] at hb
      have hval : s.val[j.val] = 48#u8 := by
        have ho : byteAt s j.val = some 48 := hzeros j.val hmj (by omega)
        unfold byteAt at ho
        rw [List.getElem?_eq_getElem hjlen] at ho
        simp only [Option.map_some] at ho
        -- ho : some (s.val[j.val]).val = some 48
        apply UScalar.val_eq_imp_iff.mpr
        exact_mod_cast (Option.some.injEq _ _ ▸ ho)
      simp only [Result.ok.injEq] at hb
      exact hb.symm.trans hval
    -- compute the loop
    have hloop : check_ones_segment_loop s N (0#i64) (0#usize) = Std.Result.ok (1#i64) := by
      have h1 := Dev.loop_ones_start s N m hm (by rw [hNval]; omega) hnlen hmbit
        (fun k hk => hbound k (by omega)) hones'
      have h2 := Dev.loop_zeros_start s N (segInc (0#i64) (by decide)) m
        (by rw [hNval]; omega) hnlen hmbit hbound hzeros'
      rw [h1, h2, Dev.segInc_zero]
    -- finish
    unfold Aegis.CheckOnesSegment.check_ones_segment
    dsimp only
    rw [show check_ones_segment_loop s (Slice.len s) (0#i64) (0#usize)
        = Std.Result.ok (1#i64) from hloop]
    simp only [bind_ok]
    norm_num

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
