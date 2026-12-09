import Aegis.CheckOnesSegment.Code.Funs

/-
Proof of `spec_1` (check-if-binary-string-has-at-most-one-segment-of-ones).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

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

/-!
Helper lemmas for `check_ones_segment`.
-/

/-- Value of `UScalar.ofNatCore` is the given natural number. -/
theorem ofNatCore_val {ty : UScalarTy} (x : ℕ) (h : x < 2 ^ ty.numBits) :
    (UScalar.ofNatCore (ty := ty) x h).val = x := rfl

/-- Addition of two `Usize` scalars succeeds when there is no overflow. -/
theorem uscalar_add_ok (a b : UScalar UScalarTy.Usize)
    (h : a.val + b.val < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.add a b = ok (UScalar.ofNatCore (ty := UScalarTy.Usize) (a.val + b.val) h) := by
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  have hb : decide (a.val + b.val < 2 ^ UScalarTy.Usize.numBits) = true := by
    rw [decide_eq_true_eq]; exact h
  simp only [hb]
  rfl

/-- Subtraction of two `Usize` scalars succeeds when `b ≤ a`, with the obvious value. -/
theorem uscalar_sub_ok (a b : UScalar UScalarTy.Usize)
    (h : ¬ (a.val < b.val)) :
    ∃ c : UScalar UScalarTy.Usize, UScalar.sub a b = ok c ∧ c.val = a.val - b.val := by
  unfold UScalar.sub
  simp only [h, if_false]
  refine ⟨_, rfl, ?_⟩
  show (BitVec.ofNat UScalarTy.Usize.numBits (a.val - b.val)).toNat = a.val - b.val
  rw [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (UScalar.hmax a))]

/-- The word size of `Usize` is at least `7` (it is `32` or `64`). -/
theorem usize_numBits_seven_le : 7 ≤ UScalarTy.Usize.numBits := by
  rw [UScalarTy.numBits]
  have h := System.Platform.numBits_eq
  rcases h with h | h <;> omega

/-- Adding one to a `Usize` succeeds when the value is small. -/
theorem uscalar_add_one_ok (i : UScalar UScalarTy.Usize)
    (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ c : UScalar UScalarTy.Usize, i + 1#usize = ok c ∧ c.val = i.val + 1 := by
  have hval : (1#usize : UScalar UScalarTy.Usize).val = 1 := rfl
  have h' : i.val + (1#usize : UScalar UScalarTy.Usize).val < 2 ^ UScalarTy.Usize.numBits := by
    rw [hval]; exact h
  have heq : i + 1#usize = ok (UScalar.ofNatCore (ty := UScalarTy.Usize) (i.val + (1#usize : UScalar UScalarTy.Usize).val) h') :=
    uscalar_add_ok i (1#usize) h'
  refine ⟨_, heq, ?_⟩
  show (UScalar.ofNatCore (ty := UScalarTy.Usize) (i.val + (1#usize : UScalar UScalarTy.Usize).val) _).val = i.val + 1
  rw [ofNatCore_val, hval]

/-- Value of `IScalar.ofIntCore` for a nonnegative integer in range. -/
theorem ofIntCore_val_of_nonneg (x : ℤ)
    (hpos : 0 ≤ x)
    (hlt : x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (IScalar.ofIntCore (ty := IScalarTy.I64) x
      ⟨by omega, hlt⟩).val = x := by
  unfold IScalar.ofIntCore IScalar.val
  simp only
  set N := IScalarTy.I64.numBits with hNdef
  have hN : N = 64 := rfl
  have hpos64 : (0:ℤ) < 2 ^ N := by positivity
  have hle : (2:ℤ) ^ (N - 1) ≤ 2 ^ N := by
    apply pow_le_pow_right₀ (by norm_num); omega
  have hxltN : x < 2 ^ N := lt_of_lt_of_le hlt hle
  have hxmod : x % 2 ^ N = x := Int.emod_eq_of_lt hpos hxltN
  set k : ℕ := (x % 2 ^ N).toNat with hk
  have hkx : (k : ℤ) = x := by rw [hk, hxmod]; omega
  have hk63 : (k : ℤ) < 2 ^ (N - 1) := by rw [hkx]; exact hlt
  have hkb : k < 2 ^ N := by
    have hlt' : (x % 2 ^ N) < (2 ^ N : ℤ) := by rw [hxmod]; exact hxltN
    have h0 : (0:ℤ) ≤ x % 2 ^ N := by rw [hxmod]; exact hpos
    rw [hk]
    exact (Int.toNat_lt' (by exact_mod_cast hpos64)).mpr (by exact_mod_cast hlt')
  have hlt2 : 2 * (⟨k, hkb⟩ : BitVec N).toNat < 2 ^ N := by
    show 2 * k < 2 ^ N
    have h2 : (2 * k : ℤ) < 2 ^ N := by
      have heq : (2:ℤ) ^ ((N - 1) + 1) = 2 * 2 ^ (N - 1) := by rw [pow_succ]; ring
      have hNe : (2:ℤ) ^ N = 2 ^ ((N - 1) + 1) := rfl
      rw [hNe, heq]; nlinarith [hk63]
    exact_mod_cast h2
  rw [BitVec.toInt_eq_toNat_of_lt hlt2]
  show (k : ℤ) = x
  exact hkx

/-- Addition of two `I64` scalars succeeds when the result is in range. -/
theorem i64_add_ok (a b : Std.I64)
    (h1 : 0 ≤ a.val) (h2 : 0 ≤ b.val)
    (h3 : a.val + b.val ≤ IScalar.cMax IScalarTy.I64) :
    ∃ v : Std.I64, IScalar.add a b = ok v ∧ v.val = a.val + b.val := by
  have hpos : (0:ℤ) ≤ a.val + b.val := by omega
  have hlt : a.val + b.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    have : IScalar.cMax IScalarTy.I64 = 2 ^ (IScalarTy.I64.numBits - 1) - 1 := rfl
    omega
  have hb : IScalar.check_bounds IScalarTy.I64 ((a : ℤ) + (b : ℤ)) = true := by
    unfold IScalar.check_bounds
    rw [decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · show IScalar.cMin IScalarTy.I64 ≤ (a:ℤ) + (b:ℤ)
      have : IScalar.cMin IScalarTy.I64 = -2 ^ (IScalarTy.I64.numBits - 1) := rfl
      omega
    · show (a:ℤ) + (b:ℤ) < 2 ^ (IScalarTy.I64.numBits - 1)
      exact hlt
  refine ⟨IScalar.ofIntCore ((a:ℤ) + (b:ℤ)) ⟨by omega, hlt⟩, ?_, ?_⟩
  · unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt
    simp only [hb]
    rfl
  · exact ofIntCore_val_of_nonneg ((a:ℤ) + (b:ℤ)) hpos hlt

/-- The raw byte value read from a slice at index `k`, or `none`. -/
def rawByte (s : Slice Std.U8) (k : ℕ) : Option Nat := (s.val[k]?).map (fun b => b.val)

/-- The increment predicate carried by the loop body at a natural index `k`. -/
def bodyIncr (s : Slice Std.U8) (k : ℕ) : Bool :=
  decide ((rawByte s k = some 49) ∧ (k = 0 ∨ rawByte s (k - 1) ≠ some 49))

/-- Reading a slice at an in-bounds `Usize` index succeeds. -/
theorem index_usize_eq_ok (s : Slice Std.U8) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]) := by
  unfold Aeneas.Std.Slice.index_usize
  have hkey : (s[(i : Nat)]? : Option Std.U8) = some (s.val[i.val]) :=
    List.getElem?_eq_getElem h
  rw [show (s[i]? : Option Std.U8) = (s[(i : Nat)]? : Option Std.U8) from rfl, hkey]

/-- The raw byte at an in-bounds natural index is `some (s.val[k])`. -/
theorem rawByte_eq (s : Slice Std.U8) (k : ℕ) (h : k < s.val.length) :
    rawByte s k = some (s.val[k]) := by
  unfold rawByte
  rw [List.getElem?_eq_getElem h]
  rfl

/-- The inner subtract-and-check computation simplifies: reading the previous
    byte and deciding whether to increment. -/
theorem inner_eq (s : Slice Std.U8) (i : UScalar UScalarTy.Usize) (seg : Std.I64)
    (c : UScalar UScalarTy.Usize) (hc_eq : i - 1#usize = ok c)
    (hc_lt : c.val < s.val.length) :
    (do let i2 ← i - 1#usize; let i3 ← Slice.index_usize s i2;
        if (i3 != 49#u8) = true then seg + 1#i64 else ok seg : Result Std.I64) =
      (if s.val[c.val] != 49#u8 then seg + 1#i64 else ok seg) := by
  rw [hc_eq, bind_ok, index_usize_eq_ok s c hc_lt, bind_ok]

/-- One unfolding step of the body: when `i < n`, the body computes the increment
    and advances the index by one. -/
theorem check_ones_segment_loop_body_step
    (s : Slice Std.U8) (n : Std.Usize) (seg : Std.I64) (i : Std.Usize) (hlt : i < n)
    (hn : n.val = s.val.length)
    (hi : i.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hseg0 : 0 ≤ seg.val) (hseg1 : seg.val + 1 ≤ IScalar.cMax IScalarTy.I64) :
    ∃ seg1 i1,
      Aegis.CheckOnesSegment.check_ones_segment_loop.body s n seg i = ok (ControlFlow.cont (seg1, i1)) ∧
        seg1.val = seg.val + (if bodyIncr s i.val then 1 else 0) ∧ i1.val = i.val + 1 := by
  have hilt : i.val < s.val.length := by rw [← hn]; exact hlt
  -- the index read succeeds
  have hidx : Slice.index_usize s i = ok (s.val[i.val]) := index_usize_eq_ok s i hilt
  -- i + 1 succeeds
  obtain ⟨ic, hic_eq, hic_val⟩ := uscalar_add_one_ok i hi
  -- the subtraction i - 1 succeeds when i ≥ 1
  have hsubone : ∀ j : UScalar UScalarTy.Usize, ¬ (j.val < (1#usize : UScalar UScalarTy.Usize).val) →
      ∃ c : UScalar UScalarTy.Usize, j - 1#usize = ok c ∧ c.val = j.val - 1 := by
    intro j hj
    exact uscalar_sub_ok j (1#usize) hj
  -- unfold the body and reduce the first `if`
  unfold Aegis.CheckOnesSegment.check_ones_segment_loop.body
  rw [if_pos hlt, hidx, hic_eq, bind_ok]
  -- Now goal: ∃ seg1 i1, (inner computation) = ok (cont (seg1,i1)) ∧ ...
  have hrawcur : rawByte s i.val = some (s.val[i.val]) := rawByte_eq s i.val hilt
  -- helper: the tail computation `let i2 ← ok ic; ok (cont (segments1, i2))`
  -- reduces to `ok (cont (segments1, ic))`.
  have htail : ∀ x : Std.I64,
      ((do let i2 ← ok ic; ok (ControlFlow.cont (x, i2))) :
        Result (ControlFlow (Std.I64 × UScalar UScalarTy.Usize) Std.I64)) =
        ok (ControlFlow.cont (x, ic)) := by
    intro x; rw [bind_ok]
  by_cases hb1 : s.val[i.val] = 49#u8
  · -- current byte is '1'
    by_cases hi0 : i = 0#usize
    · -- i = 0: always increment
      subst hi0
      have hiv0 : (0#usize : UScalar UScalarTy.Usize).val = 0 := rfl
      have hbody : bodyIncr s (0#usize).val = true := by
        have hrb : rawByte s (0#usize).val = some 49 := by
          have h := rawByte_eq s (0#usize).val (by rw [hiv0]; omega)
          rw [h, hb1]; rfl
        rw [bodyIncr, decide_eq_true_eq]
        exact ⟨hrb, Or.inl hiv0⟩
      obtain ⟨v, hv_eq, hv_val⟩ := i64_add_ok seg (1#i64) hseg0 (by norm_num) hseg1
      have hv_eq' : seg + 1#i64 = ok v := by
        show IScalar.add seg 1#i64 = ok v; exact hv_eq
      refine ⟨v, ic, ?_, ?_, ?_⟩
      · simp only [hb1, if_true]
        rw [hv_eq', bind_ok]
        exact htail v
      · rw [hbody]; exact hv_val
      · exact hic_val
    · -- i ≠ 0: check previous byte
      have hiv : i.val ≠ 0 := by
        intro h; apply hi0
        exact UScalar.val_eq_imp_iff.mpr (by simpa using h)
      obtain ⟨c, hc_eq, hc_val⟩ := hsubone i (by
        simp only [show (1#usize : UScalar UScalarTy.Usize).val = 1 from rfl]; omega)
      have hprev_lt : i.val - 1 < s.val.length := by omega
      have hc_lt : c.val < s.val.length := by rw [hc_val]; exact hprev_lt
      have hc_eq_val : s.val[c.val] = s.val[i.val - 1] := by
        simp only [hc_val]
      -- the inner segments computation (subtract-then-check)
      have hinner := inner_eq s i seg c hc_eq hc_lt
      rw [hc_eq_val] at hinner
      by_cases hb2 : s.val[i.val - 1] = 49#u8
      · -- previous is '1': no increment
        have hbody : bodyIncr s i.val = false := by
          have hcur : rawByte s i.val = some 49 := by
            rw [rawByte_eq s i.val hilt, hb1]; rfl
          have hprev : rawByte s (i.val - 1) = some 49 := by
            rw [rawByte_eq s (i.val - 1) hprev_lt, hb2]; rfl
          rw [bodyIncr, decide_eq_false_iff_not]
          rintro ⟨_, h⟩
          rcases h with h | h
          · exact hiv h
          · exact h hprev
        refine ⟨seg, ic, ?_, ?_, ?_⟩
        · rw [if_pos hb1, if_neg hi0]
          rw [hinner, if_neg (show ¬((s.val[i.val - 1] != 49#u8) = true) from by simp [hb2]), bind_ok]
          exact htail seg
        · rw [hbody]; simp
        · exact hic_val
      · -- previous is not '1': increment
        have hbody : bodyIncr s i.val = true := by
          have hcur : rawByte s i.val = some 49 := by
            rw [rawByte_eq s i.val hilt, hb1]; rfl
          have hprev : rawByte s (i.val - 1) = some (s.val[i.val - 1]) :=
            rawByte_eq s (i.val - 1) hprev_lt
          have hne : rawByte s (i.val - 1) ≠ some 49 := by
            intro hcontra
            have hval : (s.val[i.val - 1]).val = 49 := by
              have h := hcontra
              rw [hprev] at h
              simpa using h
            apply hb2
            exact UScalar.val_eq_imp_iff.mpr (by rw [hval]; rfl)
          rw [bodyIncr, decide_eq_true_eq]
          exact ⟨hcur, Or.inr hne⟩
        obtain ⟨v, hv_eq, hv_val⟩ := i64_add_ok seg (1#i64) hseg0 (by norm_num) hseg1
        have hv_eq' : seg + 1#i64 = ok v := by
          show IScalar.add seg 1#i64 = ok v; exact hv_eq
        refine ⟨v, ic, ?_, ?_, ?_⟩
        · rw [if_pos hb1, if_neg hi0]
          rw [hinner, if_pos (show ((s.val[i.val - 1] != 49#u8) = true) from by simp [hb2]),
            hv_eq', bind_ok]
          exact htail v
        · rw [hbody]; exact hv_val
        · exact hic_val
  · -- current byte is not '1': no increment, bodyIncr is false
    have hbody : bodyIncr s i.val = false := by
      have hcur : rawByte s i.val ≠ some 49 := by
        intro hcontra
        have hval : (s.val[i.val]).val = 49 := by
          have h := hcontra
          rw [rawByte_eq s i.val hilt] at h
          simpa using h
        exact hb1 (UScalar.val_eq_imp_iff.mpr (by rw [hval]; rfl))
      rw [bodyIncr, decide_eq_false_iff_not]
      rintro ⟨h, _⟩
      exact hcur h
    refine ⟨seg, ic, ?_, ?_, ?_⟩
    · rw [if_neg hb1, bind_ok]
      exact htail seg
    · rw [hbody]; simp
    · exact hic_val

/-- One unfolding step of a `loop`. -/
theorem loop_unfold {α : Type} {β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x
          match r with
            | ControlFlow.cont x => loop body x
            | ControlFlow.done x => ok x) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-- One unfolding step of the segment-counting loop. -/
theorem check_ones_segment_loop_step
    (s : Slice Std.U8) (n : Std.Usize) (seg : Std.I64) (i : Std.Usize) :
    Aegis.CheckOnesSegment.check_ones_segment_loop s n seg i =
      (Aegis.CheckOnesSegment.check_ones_segment_loop.body s n seg i) >>=
        (fun r => match r with
          | ControlFlow.cont z =>
              Aeneas.Std.loop
                (fun x => match x with
                  | (segments1, i1) =>
                    Aegis.CheckOnesSegment.check_ones_segment_loop.body s n segments1 i1)
                z
          | ControlFlow.done z => ok z) := by
  conv_lhs => rw [show Aegis.CheckOnesSegment.check_ones_segment_loop s n seg i
      = Aeneas.Std.loop
          (fun x => match x with
            | (segments1, i1) => Aegis.CheckOnesSegment.check_ones_segment_loop.body s n segments1 i1)
          (seg, i) from rfl]
  rw [loop_unfold]
  congr 1
  funext r
  cases r with
  | cont z => rfl
  | done z => rfl

/-- `rawByte` agrees with `byteAt`. -/
theorem rawByte_eq_byteAt (s : Slice Std.U8) (k : ℕ) : rawByte s k = byteAt s k := rfl

/-- `rawByte s k = some 49` iff `isOne s k`. -/
theorem rawByte_eq_some_iff (s : Slice Std.U8) (k : ℕ) :
    rawByte s k = some 49 ↔ isOne s k := Iff.rfl

/-- For an in-bounds index with a bit hypothesis, `rawByte s (k-1) ≠ some 49`
    iff `isZero s (k-1)`. -/
theorem rawByte_sub_ne_iff (s : Slice Std.U8) (k : ℕ) (hk : k < s.val.length)
    (hb : isBit s (k - 1)) : rawByte s (k - 1) ≠ some 49 ↔ isZero s (k - 1) := by
  rw [rawByte_eq_byteAt]
  rcases hb with h48 | h49
  · constructor
    · intro _; exact h48
    · intro _; rw [h48]; decide
  · constructor
    · intro h; exact absurd h49 h
    · intro h; exact absurd h49 (by rw [h]; decide)

/-- The increment predicate equals the bit-based predicate for in-bounds indices. -/
theorem bodyIncr_eq_pred (s : Slice Std.U8) (k : ℕ) (hk : k < s.val.length)
    (hb : isBit s k) (hbprev : isBit s (k - 1)) :
    bodyIncr s k = decide (isOne s k ∧ (k = 0 ∨ isZero s (k - 1))) := by
  unfold bodyIncr
  have hiff : (rawByte s k = some 49 ∧ (k = 0 ∨ rawByte s (k - 1) ≠ some 49)) ↔
      (isOne s k ∧ (k = 0 ∨ isZero s (k - 1))) := by
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨h1, Or.inr ((rawByte_sub_ne_iff s k hk hbprev).mp h2)⟩
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨h1, Or.inr ((rawByte_sub_ne_iff s k hk hbprev).mpr h2)⟩
  rw [decide_eq_decide.mpr hiff]

/-- The increment predicate as a Nat (0 or 1). -/
def incrPred (s : Slice Std.U8) (k : ℕ) : ℕ :=
  if isOne s k ∧ (k = 0 ∨ isZero s (k - 1)) then 1 else 0

/-- Count of increments from index `a` up to (but not including) `b`. -/
def countUp (s : Slice Std.U8) (a b : ℕ) : ℕ :=
  if a ≥ b then 0
  else incrPred s a + countUp s (a + 1) b

theorem countUp_eq_zero (s : Slice Std.U8) (a b : ℕ) (h : b ≤ a) :
    countUp s a b = 0 := by
  unfold countUp; rw [if_pos h]

theorem countUp_step (s : Slice Std.U8) (a b : ℕ) (h : a < b) :
    countUp s a b = incrPred s a + countUp s (a + 1) b := by
  conv_lhs => unfold countUp
  rw [if_neg (by omega)]

/-- The segment-counting loop, started at index `i` with accumulator `seg`,
    returns `seg` plus the number of increments in `[i, n)`. -/
theorem loop_char (s : Slice Std.U8) (n : Std.Usize) (hn_len : n.val = s.val.length)
    (hn_le : n.val ≤ 100)
    (hbits : ∀ i, i < s.val.length → isBit s i) :
    ∀ (m : ℕ) (seg : Std.I64) (i : Std.Usize),
      i.val ≤ n.val → n.val - i.val = m → 0 ≤ seg.val →
      seg.val + (m : ℤ) ≤ IScalar.cMax IScalarTy.I64 →
      ∃ v : Std.I64,
        Aegis.CheckOnesSegment.check_ones_segment_loop s n seg i = ok v ∧
          v.val = seg.val + countUp s i.val n.val := by
  intro m
  induction m with
  | zero =>
    intro seg i hi _ hseg0 _
    -- i.val = n.val, loop returns seg
    have hin : i.val = n.val := by omega
    refine ⟨seg, ?_, ?_⟩
    · rw [check_ones_segment_loop_step]
      unfold Aegis.CheckOnesSegment.check_ones_segment_loop.body
      have hlt : ¬ (i < n) := by
        intro h
        have h' : i.val < n.val := by simpa using h
        omega
      rw [if_neg hlt]
      simp
    · have hzero : countUp s i.val n.val = 0 := countUp_eq_zero s i.val n.val (by omega)
      rw [hzero]; omega
  | succ m ih =>
    intro seg i hi hdiff hseg0 hseg1
    have hilt : i.val < n.val := by omega
    have hilen : i.val < s.val.length := by rw [← hn_len]; exact hilt
    -- bits at i.val and i.val - 1
    have hbi : isBit s i.val := hbits i.val hilen
    have hbiprev : isBit s (i.val - 1) := hbits (i.val - 1) (by omega)
    -- i + 1 succeeds
    have hi_bound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have h7 := usize_numBits_seven_le
      have hle : i.val < 100 := by omega
      have h128 : (128 : ℕ) ≤ 2 ^ UScalarTy.Usize.numBits := by
        calc (128 : ℕ) = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h7
      omega
    -- body step
    have hseg1' : (seg.val : ℤ) + 1 ≤ IScalar.cMax IScalarTy.I64 := by
      have h : (seg.val : ℤ) + ((m : ℤ) + 1) ≤ IScalar.cMax IScalarTy.I64 := by
        have := hseg1; push_cast at this; linarith
      linarith
    obtain ⟨seg1, i1, hbody_eq, hseg1_val, hi1_val⟩ :=
      check_ones_segment_loop_body_step s n seg i
        (by simpa using hilt) hn_len hi_bound hseg0 hseg1'
    -- recurse on seg1 at i1
    have hseg1_le : seg1.val + (m : ℤ) ≤ IScalar.cMax IScalarTy.I64 := by
      have hv1 : (seg1.val : ℤ) ≤ (seg.val : ℤ) + 1 := by
        rw [hseg1_val]
        push_cast
        split <;> omega
      have h := hseg1
      push_cast at h
      omega
    have hseg1_nonneg : (0 : ℤ) ≤ (seg1 : ℤ) := by
      have h : (seg1 : ℤ) = seg.val + (if bodyIncr s i.val then (1:ℤ) else 0) := hseg1_val
      rw [h]; split <;> omega
    have hrec := ih seg1 i1 (by omega) (by omega)
      hseg1_nonneg hseg1_le
    obtain ⟨v, hv_eq, hv_val⟩ := hrec
    refine ⟨v, ?_, ?_⟩
    · rw [check_ones_segment_loop_step, hbody_eq, bind_tc_ok]
      exact hv_eq
    · -- v.val = seg.val + countUp s i.val n.val
      rw [hv_val]
      have hstep : countUp s i.val n.val = incrPred s i.val + countUp s (i.val + 1) n.val :=
        countUp_step s i.val n.val hilt
      have hpred : (if bodyIncr s i.val then (1:ℕ) else 0) = incrPred s i.val := by
        unfold incrPred
        rw [bodyIncr_eq_pred s i.val hilen hbi hbiprev]
        simp
      have hv1 : seg1.val = seg.val + incrPred s i.val := by
        have hz : (seg1.val : ℤ) = (seg.val : ℤ) + (incrPred s i.val : ℤ) := by
          rw [hseg1_val]
          have hc : ((incrPred s i.val : ℕ) : ℤ) = (if bodyIncr s i.val then (1:ℤ) else 0) := by
            rw [← hpred]; push_cast; rfl
          rw [hc]
        exact_mod_cast hz
      -- goal: seg1.val + countUp s i1.val n.val = seg.val + countUp s i.val n.val
      rw [hv1, hi1_val, hstep]
      push_cast
      ring

/-- The increment predicate as a boolean predicate. -/
private def segPred (s : Slice Std.U8) (k : ℕ) : Bool :=
  decide (isOne s k ∧ (k = 0 ∨ isZero s (k - 1)))

/-- `incrPred` as a Nat equals the boolean `segPred` lifted to `0` or `1`. -/
theorem incrPred_eq_segPred (s : Slice Std.U8) (k : ℕ) :
    incrPred s k = if segPred s k then 1 else 0 := by
  unfold incrPred segPred
  by_cases h : isOne s k ∧ (k = 0 ∨ isZero s (k - 1))
  · simp [h]
  · simp [h]

/-- `countUp s a c` counts the segment starts in `[a, a+c)`. -/
theorem countUp_eq_countP_gen (s : Slice Std.U8) (c a : ℕ) :
    countUp s a (a + c) =
      List.countP (fun k : ℕ => segPred s k) (List.range' a c) := by
  induction c generalizing a with
  | zero =>
    simp only [Nat.add_zero]
    rw [countUp_eq_zero s a a (le_refl a)]
    simp [List.range']
  | succ c ih =>
    have hlt : a < a + (c + 1) := by omega
    have hstep : countUp s a (a + (c + 1)) =
        incrPred s a + countUp s (a + 1) (a + (c + 1)) :=
      countUp_step s a (a + (c + 1)) hlt
    have hih : countUp s (a + 1) ((a + 1) + c) =
        List.countP (fun k : ℕ => segPred s k) (List.range' (a + 1) c) :=
      ih (a + 1)
    have heq : a + (c + 1) = (a + 1) + c := by omega
    rw [hstep, heq, hih, incrPred_eq_segPred]
    rw [List.range'_succ]
    rw [List.countP_cons]
    omega

/-- `countUp s 0 len` counts the segment starts in `[0, len)`, i.e. `numOnesSegments s`. -/
theorem countUp_eq_numOnesSegments (s : Slice Std.U8) :
    countUp s 0 s.val.length = numOnesSegments s := by
  have h := countUp_eq_countP_gen s s.val.length 0
  rw [Nat.zero_add] at h
  rw [h]
  unfold numOnesSegments
  rw [List.range_eq_range']
  rfl

/-- If `isOne s k` holds then `k` is in bounds. -/
private theorem length_of_isOne (s : Slice Std.U8) (k : ℕ) (h : isOne s k) :
    k < s.val.length := by
  by_contra hcon
  unfold isOne byteAt at h
  have hnone : s.val[k]? = none := by
    rw [List.getElem?_eq_none]; omega
  rw [hnone] at h
  simp at h

/-- The farthest end of the ones-run starting at `k` (inclusive), bounded by `len`. -/
private def runEnd (s : Slice Std.U8) (k : ℕ) : ℕ :=
  Nat.findGreatest (fun r => ∀ i, k ≤ i → i ≤ r → isOne s i) s.val.length

/-- For a ones-run starting at `k`, all indices in `[k, runEnd]` are ones. -/
private theorem runEnd_ones (s : Slice Std.U8) (k : ℕ)
    (hstart : isOne s k ∧ (k = 0 ∨ isZero s (k - 1))) :
    ∀ i, k ≤ i → i ≤ runEnd s k → isOne s i := by
  have hP0 : (fun r => ∀ i, k ≤ i → i ≤ r → isOne s i) 0 := by
    intro i hk hi0
    have hk0 : k = 0 := by omega
    have hi : i = 0 := by omega
    subst hk0; subst hi
    exact hstart.1
  have hspec := Nat.findGreatest_spec (P := fun r => ∀ i, k ≤ i → i ≤ r → isOne s i)
    (m := 0) (n := s.val.length) (by omega) hP0
  exact hspec

/-- `runEnd` lies in `[k, len]` for a valid start `k`. -/
private theorem runEnd_bounds (s : Slice Std.U8) (k : ℕ)
    (hstart : isOne s k ∧ (k = 0 ∨ isZero s (k - 1))) :
    k ≤ runEnd s k ∧ runEnd s k ≤ s.val.length := by
  have hkle : k ≤ s.val.length := le_of_lt (length_of_isOne s k hstart.1)
  have hPk : (fun r => ∀ i, k ≤ i → i ≤ r → isOne s i) k := by
    intro i hk hi; have hik : i = k := by omega
    subst hik; exact hstart.1
  refine ⟨Nat.le_findGreatest hkle hPk, Nat.findGreatest_le s.val.length⟩

/-- The maximal segment anchored at a start `k`. -/
private theorem exists_maximal_of_start (s : Slice Std.U8) (k : ℕ)
    (hbits : ∀ i, i < s.val.length → isBit s i)
    (hstart : isOne s k ∧ (k = 0 ∨ isZero s (k - 1))) :
    ∃ r, IsMaximalOnesSegment s k r := by
  obtain ⟨hk_le, hr_le⟩ := runEnd_bounds s k hstart
  have hones := runEnd_ones s k hstart
  have hrun_one : isOne s (runEnd s k) := hones (runEnd s k) hk_le (le_refl _)
  have hrun_lt : runEnd s k < s.val.length := length_of_isOne s _ hrun_one
  refine ⟨runEnd s k, hk_le, hrun_lt, hones, hstart.2, ?_⟩
  by_cases hfull : runEnd s k = s.val.length - 1
  · exact Or.inl hfull
  · right
    have hne : runEnd s k + 1 ≤ s.val.length := by omega
    have hnotP : ¬ (∀ i, k ≤ i → i ≤ runEnd s k + 1 → isOne s i) := by
      have hgt : runEnd s k < runEnd s k + 1 := by omega
      exact Nat.findGreatest_is_greatest (P := fun r => ∀ i, k ≤ i → i ≤ r → isOne s i)
        (n := s.val.length) hgt hne
    push_neg at hnotP
    obtain ⟨i, hki, hi, hnotone⟩ := hnotP
    have hi_eq : i = runEnd s k + 1 := by
      by_contra hcon
      have hle : i ≤ runEnd s k := by omega
      exact hnotone (hones i hki hle)
    subst hi_eq
    have hbit := hbits (runEnd s k + 1) (by omega)
    rcases hbit with h48 | h49
    · exact h48
    · exact absurd h49 hnotone

/-- Every maximal segment with start `l` ends at `runEnd s l`. -/
private theorem maximal_eq_runEnd (s : Slice Std.U8) (hbits : ∀ i, i < s.val.length → isBit s i)
    (l r : ℕ) (h : IsMaximalOnesSegment s l r) :
    r = runEnd s l := by
  obtain ⟨hlr, hr_lt, hones, hstart, hbound⟩ := h
  have hl_one : isOne s l := hones l (le_refl l) hlr
  have hl_start : isOne s l ∧ (l = 0 ∨ isZero s (l - 1)) := ⟨hl_one, hstart⟩
  -- r ≤ runEnd: P(r) holds (ones in [l,r]) and r ≤ len
  have hr_le_run : r ≤ runEnd s l := by
    have hPr : (fun w => ∀ i, l ≤ i → i ≤ w → isOne s i) r := hones
    exact Nat.le_findGreatest (by omega) hPr
  -- runEnd ≤ r: show the ones-run cannot extend past r
  have hrun_le : runEnd s l ≤ r := by
    by_contra hcon
    push_neg at hcon  -- r < runEnd
    have hr_le_len : runEnd s l ≤ s.val.length := (runEnd_bounds s l hl_start).2
    -- so r + 1 ≤ runEnd ≤ len, and isOne s (r+1) (in [l, runEnd])
    have hr1_in : r + 1 ≤ runEnd s l := by omega
    have hone_r1 : isOne s (r + 1) := runEnd_ones s l hl_start (r + 1) (by omega) hr1_in
    -- boundary of maximal segment contradicts
    rcases hbound with hfull | hzero
    · -- r = len - 1, so runEnd ≥ len, forcing runEnd = len, giving isOne s len (false)
      have hrun_eq : runEnd s l = s.val.length := by omega
      have hlen_in : l ≤ s.val.length := le_of_lt (length_of_isOne s l hl_one)
      have hone_len : isOne s (s.val.length) :=
        runEnd_ones s l hl_start (s.val.length) hlen_in (by rw [hrun_eq])
      exact absurd hone_len (by have := length_of_isOne s (s.val.length) hone_len; omega)
    · -- s[r+1] = 0, but isOne s (r+1)
      exact absurd hone_r1 (by unfold isOne; rw [hzero]; decide)
  omega

/-- Two distinct maximal segments have distinct start indices. -/
private theorem start_unique_of_maximal (s : Slice Std.U8)
    (hbits : ∀ i, i < s.val.length → isBit s i)
    (l r₁ r₂ : ℕ)
    (h1 : IsMaximalOnesSegment s l r₁)
    (h2 : IsMaximalOnesSegment s l r₂) :
    r₁ = r₂ := by
  rw [maximal_eq_runEnd s hbits l r₁ h1, maximal_eq_runEnd s hbits l r₂ h2]

/-- A list with two distinct members has length exceeding one. -/
private theorem one_lt_length_of_ne {α : Type} [DecidableEq α] {l : List α}
    (a b : α) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    1 < l.length := by
  have h1 : 1 ≤ l.count a := List.count_pos_iff.mpr ha
  have h2 : l.count a < l.length :=
    (List.count_lt_length_iff).mpr ⟨b, hb, hab.symm⟩
  omega

/-- For a nodup list, length exceeding one is equivalent to having two distinct members. -/
private theorem one_lt_length_iff_exists_ne {α : Type} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) : 1 < l.length ↔ ∃ a ∈ l, ∃ b ∈ l, a ≠ b := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.length_cons]
    constructor
    · intro h
      -- t is nonempty since length (x::t) ≥ 2 means t.length ≥ 1
      have htne : t ≠ [] := by
        intro hnil; subst hnil; simp at h
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ htne
      have hxa : x ≠ a := fun heq => hnd.1 (heq ▸ ha)
      exact ⟨x, List.mem_cons_self .., a, List.mem_cons_of_mem _ ha, hxa⟩
    · rintro ⟨a, ha, b, hb, hab⟩
      exact one_lt_length_of_ne a b ha hb hab

/-- The count of segment starts equals the number of indices `k < len` that begin a ones-run. -/
private theorem numOnesSegments_eq_count (s : Slice Std.U8) :
    numOnesSegments s =
      ((List.range s.val.length).filter
        (fun k => decide (isOne s k ∧ (k = 0 ∨ isZero s (k - 1))))).length := by
  unfold numOnesSegments
  rw [List.countP_eq_length_filter]

/-- The number of ones-segments is at least two iff there are two distinct maximal segments. -/
private theorem two_le_numOnesSegments_iff (s : Slice Std.U8)
    (hbits : ∀ i, i < s.val.length → isBit s i) :
    2 ≤ numOnesSegments s ↔
      ∃ l₁ r₁ l₂ r₂,
        IsMaximalOnesSegment s l₁ r₁ ∧ IsMaximalOnesSegment s l₂ r₂ ∧
          (l₁, r₁) ≠ (l₂, r₂) := by
  set pred : ℕ → Bool := fun k => decide (isOne s k ∧ (k = 0 ∨ isZero s (k - 1))) with hpred
  set F : List ℕ := (List.range s.val.length).filter pred with hF
  have hnd : F.Nodup := by
    rw [hF]; exact List.Nodup.filter _ (List.nodup_range)
  have hcount : numOnesSegments s = F.length := by
    rw [numOnesSegments_eq_count]
  -- membership characterization
  have hmem : ∀ k, k ∈ F ↔ k < s.val.length ∧ isOne s k ∧ (k = 0 ∨ isZero s (k - 1)) := by
    intro k
    rw [hF, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hk, hp⟩
      rw [hpred, decide_eq_true_eq] at hp
      exact ⟨hk, hp⟩
    · rintro ⟨hk, h1, h2⟩
      exact ⟨hk, by rw [hpred, decide_eq_true_eq]; exact ⟨h1, h2⟩⟩
  rw [hcount]
  constructor
  · -- forward: length ≥ 2 → two distinct segments
    intro h2
    have h1lt : 1 < F.length := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := (one_lt_length_iff_exists_ne hnd).mp h1lt
    obtain ⟨ha_len, ha1, ha2⟩ := (hmem a).mp ha
    obtain ⟨hb_len, hb1, hb2⟩ := (hmem b).mp hb
    obtain ⟨ra, hra⟩ := exists_maximal_of_start s a hbits ⟨ha1, ha2⟩
    obtain ⟨rb, hrb⟩ := exists_maximal_of_start s b hbits ⟨hb1, hb2⟩
    refine ⟨a, ra, b, rb, hra, hrb, ?_⟩
    intro hcon
    apply hab
    have : a = b := by
      have := (Prod.mk.injEq a ra b rb).mp hcon
      exact this.1
    exact this
  · -- backward: two distinct segments → length ≥ 2
    rintro ⟨l₁, r₁, l₂, r₂, hm1, hm2, hne⟩
    have hl1r := hm1.1
    have hl1_lt := hm1.2.1
    have hones1 := hm1.2.2.1
    have hl1_start := hm1.2.2.2.1
    have hl2r := hm2.1
    have hl2_lt := hm2.2.1
    have hones2 := hm2.2.2.1
    have hl2_start := hm2.2.2.2.1
    have hl1_one : isOne s l₁ := hones1 l₁ (le_refl l₁) hl1r
    have hl2_one : isOne s l₂ := hones2 l₂ (le_refl l₂) hl2r
    -- distinct starts
    have hl12 : l₁ ≠ l₂ := by
      intro heq
      subst heq
      apply hne
      have hr : r₁ = r₂ := maximal_eq_runEnd s hbits l₁ r₁ hm1 |>.trans
        (maximal_eq_runEnd s hbits l₁ r₂ hm2).symm
      exact Prod.ext rfl hr
    have hl1_lt' : l₁ < s.val.length := lt_of_le_of_lt hl1r hl1_lt
    have hl2_lt' : l₂ < s.val.length := lt_of_le_of_lt hl2r hl2_lt
    have hl1F : l₁ ∈ F := (hmem l₁).mpr ⟨hl1_lt', hl1_one, hl1_start⟩
    have hl2F : l₂ ∈ F := (hmem l₂).mpr ⟨hl2_lt', hl2_one, hl2_start⟩
    have h1lt : 1 < F.length := one_lt_length_of_ne l₁ l₂ hl1F hl2F hl12
    omega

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
    intro r hr
    -- run the loop characterisation lemma
    have hn_le : (Slice.len s).val ≤ 100 := by rw [Slice.len_val s]; exact hlen_le
    have hcmax : (0:ℤ) + ((Slice.len s).val : ℤ) ≤ IScalar.cMax IScalarTy.I64 := by
      have hv : (Slice.len s).val = s.val.length := Slice.len_val s
      have hc : IScalar.cMax IScalarTy.I64 = 2 ^ (IScalarTy.I64.numBits - 1) - 1 := rfl
      have h64 : (IScalarTy.I64.numBits) = 64 := rfl
      have : ((Slice.len s).val : ℤ) ≤ 100 := by rw [hv]; exact_mod_cast hlen_le
      have hbig : (9223372036854775807 : ℤ) ≤ IScalar.cMax IScalarTy.I64 := by
        rw [hc, h64]; norm_num
      omega
    obtain ⟨v, hloop_eq, hval⟩ :=
      loop_char s (Slice.len s) (Slice.len_val s) hn_le hbits
        (Slice.len s).val (0#i64) (0#usize)
        (by simp) (by simp) (by simp) hcmax
    -- reduction: check_ones_segment s = ok (decide (v.val ≤ 1))
    have hred : Aegis.CheckOnesSegment.check_ones_segment s = ok (decide (v.val ≤ 1)) := by
      unfold Aegis.CheckOnesSegment.check_ones_segment
      simp only [hloop_eq, bind_ok]
      rfl
    rw [hred] at hr
    -- r = decide (v.val ≤ 1)
    have hr_eq : r = decide (v.val ≤ 1) := by
      simpa using hr.symm
    -- v.val = numOnesSegments s
    have hv_num : v.val = numOnesSegments s := by
      have h0u : (0#usize : Std.Usize).val = 0 := rfl
      have h0i : (0#i64 : Std.I64).val = 0 := rfl
      have hlen : (Slice.len s).val = s.val.length := Slice.len_val s
      rw [hval, h0u, h0i, hlen, countUp_eq_numOnesSegments]
      omega
    -- the first iff
    have hiff1 : (r = true ↔ numOnesSegments s ≤ 1) := by
      rw [hr_eq, hv_num]
      simp
    -- the second iff
    have hiff2 : (r = false ↔
        ∃ l₁ r₁ l₂ r₂,
          IsMaximalOnesSegment s l₁ r₁ ∧ IsMaximalOnesSegment s l₂ r₂ ∧
            (l₁, r₁) ≠ (l₂, r₂)) := by
      rw [hr_eq]
      have hnot : (decide ((v.val : ℤ) ≤ 1) = false) ↔ ¬ ((v.val : ℤ) ≤ 1) := by
        simp
      rw [hnot, hv_num]
      have h2 : ¬ ((numOnesSegments s : ℤ) ≤ 1) ↔ 2 ≤ numOnesSegments s := by omega
      rw [h2, two_le_numOnesSegments_iff s hbits]
    exact ⟨hiff1, hiff2⟩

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
