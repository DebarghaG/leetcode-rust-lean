import Aegis.CheckOnesSegment.Code.Funs

/-
Proof of `spec_11` (check-if-binary-string-has-at-most-one-segment-of-ones).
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

  open Aeneas Aeneas.Std Result ControlFlow Error Aegis.CheckOnesSegment

  namespace CheckOnesLoopHelpers

  variable (s : Slice U8)

 /-- One unfolding step of the segment-counting loop. -/
  theorem loop_step (n : Usize) (seg : I64) (i : Usize) :
      check_ones_segment_loop s n seg i =
        (do
          let r ← check_ones_segment_loop.body s n seg i
          match r with
            | cont y => check_ones_segment_loop s n y.1 y.2
            | done v => ok v) := by
    conv_lhs => rw [check_ones_segment_loop.eq_def, Aeneas.Std.loop.eq_def]
    simp only [check_ones_segment_loop]
    congr 1
    funext y
    cases y with
    | cont x => rfl
    | done v => rfl

 /-- Reduction of scalar subtraction `i - 1` on the Result monad, when `1 ≤ i`. -/
  theorem sub_one_eq (i : Usize) (hi : 1 ≤ (i : Nat)) :
      ∃ j : Usize, (i - 1#usize : Result Usize) = ok j ∧ (j : Nat) = (i : Nat) - 1 := by
    have hlt : ¬ (((i : Usize) : Nat) < ((1#usize : Usize) : Nat)) := by
      have h1 : ((1#usize : Usize) : Nat) = 1 := rfl
      have h2 := i.hmax
      omega
    refine ⟨?w, ?_, ?_⟩
    show UScalar.sub i (1#usize) = ok ?w
    rw [UScalar.sub, if_neg hlt]
    show (((BitVec.ofNat UScalarTy.Usize.numBits ((i:Nat) - ((1#usize:Usize):Nat)) #uscalar : Usize)) : Nat)
      = (i : Nat) - 1
    have hmax := i.hmax
    rw [show (((BitVec.ofNat UScalarTy.Usize.numBits ((i:Nat) - ((1#usize:Usize):Nat)) #uscalar : Usize)) : Nat)
      = ((i:Nat) - ((1#usize:Usize):Nat)) % 2 ^ UScalarTy.Usize.numBits from rfl]
    apply Nat.mod_eq_of_lt
    omega

 /-- Reduction of scalar addition `i + 1` on the Result monad, when the result stays in range. -/
  theorem add_one_eq (i : Usize) (hb : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
      ∃ j : Usize, (i + 1#usize : Result Usize) = ok j ∧ (j : Nat) = (i : Nat) + 1 := by
    refine ⟨UScalar.ofNatCore ((i : Nat) + 1) hb, ?_, rfl⟩
    · have hcb : UScalar.check_bounds (UScalarTy.Usize) ((i : Nat) + 1) = true := by
        unfold UScalar.check_bounds
        simp only [decide_eq_true_eq]
        exact hb
      have hcb' : UScalar.check_bounds (UScalarTy.Usize) ((i : Nat) + ((1#usize : Usize) : Nat)) = true := by
        unfold UScalar.check_bounds
        simp only [decide_eq_true_eq]
        exact hb
      show UScalar.add i (1#usize) = _
      rw [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt]
      simp only [hcb', _root_.dite_true]
      rfl

 /-- Reduction of `Slice.index_usize` on an in-bounds index. -/
  theorem index_usize_eq (j : Usize) (hj : (j : Nat) < s.val.length) :
      Slice.index_usize s j = ok (s.val[j]) := by
    unfold Slice.index_usize
    have h : s[j]? = some (s.val[(j : Nat)]) := getElem?_pos s.val (j : Nat) hj
    rw [h]
    rfl

 /-- Hypothesis: every byte of `s` at index `< n` is `'1'` (49). -/
  def AllOnes (s : Slice U8) (n : Usize) : Prop :=
    ∀ j : Usize, (j : Nat) < (n : Nat) → Slice.index_usize s j = ok (49#u8)

 /-- Starting from index `i ≥ 1` (and `i ≤ n`), the loop returns the segment count unchanged,
      on an all-ones string. -/
  theorem loop_done_ones (k : Nat) :
      ∀ (n : Usize) (seg : I64) (i : Usize),
        (i : Nat) + k = (n : Nat) → 1 ≤ (i : Nat) → AllOnes s n →
        check_ones_segment_loop s n seg i = ok seg := by
    induction k with
    | zero =>
      intro n seg i hik hi hone
      have hin : (i : Nat) = (n : Nat) := by omega
      have hlt : ¬ (i < n) := by
        rw [UScalar.lt_equiv]; omega
      rw [loop_step, check_ones_segment_loop.body.eq_def]
      simp only [hlt, if_false]
      show ((ok (done seg) : Result (ControlFlow (I64 × Usize) I64)) >>= fun r =>
        match r with
          | cont y => check_ones_segment_loop s n y.1 y.2
          | done v => ok v) = ok seg
      exact bind_ok (done seg) _
    | succ k ih =>
      intro n seg i hik hi hone
      have hilt : (i : Nat) < (n : Nat) := by omega
      have hlt : i < n := by rw [UScalar.lt_equiv]; exact hilt
      have hi1 : Slice.index_usize s i = ok (49#u8) := hone i hilt
      rw [loop_step, check_ones_segment_loop.body.eq_def]
      rw [if_pos hlt]
      obtain ⟨jm, hjm_eq, hjm_val⟩ := sub_one_eq i hi
      have hjm_lt : (jm : Nat) < (n : Nat) := by omega
      have hi1eq : ¬ (i = (0#usize : Usize)) := by
        intro h; have : (i:Nat) = 0 := by rw [h]; rfl
        omega
      have hbound : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have hn := n.hmax
        omega
      obtain ⟨jp, jp_eq, jp_val⟩ := add_one_eq i hbound
      have hinner :
          (do
              let i1 ← s.index_usize i
              let segments1 ←
                if i1 = 49#u8 then
                    if i = 0#usize then seg + 1#i64
                    else do
                      let i2 ← i - 1#usize
                      let i3 ← s.index_usize i2
                      if (i3 != 49#u8) = true then seg + 1#i64 else ok seg
                  else ok seg
              let i2 ← i + 1#usize
              ok (cont (segments1, i2) : ControlFlow (I64 × Usize) I64)) =
          (ok (cont (seg, jp) : ControlFlow (I64 × Usize) I64) :
            Result (ControlFlow (I64 × Usize) I64)) := by
        simp only [hi1eq, hjm_eq, jp_eq]
        simp only [bind_ok, hi1, hone jm hjm_lt]
        norm_num
      rw [hinner]
      simp only [bind_ok]
      exact ih n seg jp (by omega) (by omega) hone

 /-- Starting from `(seg=0, i=0)` on an all-ones string of length `≥ 1`, the loop
      returns the segment count `1`. -/
  theorem loop_start_ones (n : Usize) (hn : 1 ≤ (n : Nat)) (hone : AllOnes s n) :
      check_ones_segment_loop s n (0#i64) (0#usize) = ok (1#i64) := by
    have h0 : ((0#usize : Usize) : Nat) = 0 := rfl
    have hlt : (0#usize : Usize) < n := by rw [UScalar.lt_equiv]; omega
    have hi1 : Slice.index_usize s (0#usize : Usize) = ok (49#u8) :=
      hone (0#usize : Usize) (by omega)
    rw [loop_step, check_ones_segment_loop.body.eq_def]
    rw [if_pos hlt]
    simp only [hi1, if_true]
    simp only [bind_ok]
    have hbound : ((0#usize : Usize) : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have hn' := n.hmax; omega
    obtain ⟨jp, jp_eq, jp_val⟩ := add_one_eq (0#usize : Usize) hbound
    simp only [jp_eq]
    simp only [if_true]
    simp only [bind_ok]
    have hval : (0#i64 + 1#i64 : Result (IScalar IScalarTy.I64)) = ok (1#i64) := by
      rfl
    rw [hval]
    simp only [bind_ok]
    exact loop_done_ones s ((n : Nat) - 1) n (1#i64) jp (by omega) (by omega) hone

 /-- On an all-ones string of length `≥ 1`, the segment check returns `ok true`. -/
  theorem check_ones_ones (hn : 1 ≤ (Slice.len s : Nat)) (hone : AllOnes s (Slice.len s)) :
      check_ones_segment s = ok true := by
    show (do
        let segments ← check_ones_segment_loop s (Slice.len s) 0#i64 0#usize
        ok (segments <= 1#i64)) = ok true
    rw [loop_start_ones s (Slice.len s) hn hone]
    simp only [bind_ok]
    rfl

  end CheckOnesLoopHelpers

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
    have hvalbit : ∀ k (hk : k < s.val.length), s.val[k].val = 48 ∨ s.val[k].val = 49 := by
      intro k hk
      have hbit := hbits k hk
      have hge : s.val[k]? = some (s.val[k]) := getElem?_pos s.val k hk
      simp only [isBit, isZero, isOne, byteAt, hge, Option.map_some, Option.some.injEq] at hbit
      rcases hbit with h | h
      · exact Or.inl h
      · exact Or.inr h
    -- Every byte of `s0` equals `49`.
    have hbyte : ∀ b, b ∈ s0.val → b = 49#u8 := by
      intro b hb
      rw [hs0] at hb
      have hbmem : b ∈ s.val := List.mem_of_mem_filter hb
      have hbne : b.val ≠ 48 := by
        have := (List.mem_filter.mp hb).2; simpa using this
      obtain ⟨k, hk_lt, hkb⟩ := List.mem_iff_getElem.mp hbmem
      have hval := hvalbit k hk_lt
      have hb49 : b.val = 49 := by rw [hkb] at hval; omega
      exact UScalar.val_eq_imp_iff.mpr hb49
    -- `s0.val[0]` is `49`, hence `s0` is nonempty.
    have hfirst49 : s.val[0] = 49#u8 := by
      have h0 : s.val[0]? = some (s.val[0]) := getElem?_pos s.val 0 hlen_pos
      have hval : byteAt s 0 = some 49 := hfirst
      unfold byteAt at hval
      rw [h0, Option.map_some] at hval
      have h49 : (s.val[0]).val = 49 := Option.some.injEq _ _ |>.mp hval
      exact UScalar.val_eq_imp_iff.mpr h49
    have hs0len : 1 ≤ s0.val.length := by
      rw [hs0]
      have : (49#u8) ∈ s.val.filter (fun b => b.val != 48) := by
        apply List.mem_filter.mpr
        exact ⟨by simpa using hfirst49 ▸ (List.getElem_mem hlen_pos), by decide⟩
      exact List.length_pos_of_mem this
    -- Every byte of `s0` at an in-bounds index is `49`.
    have hs0bit : ∀ j (hj : j < s0.val.length), s0.val[j]'hj = 49#u8 := by
      intro j hj
      have hmem : s0.val[j]'hj ∈ s0.val := List.getElem_mem hj
      exact hbyte (s0.val[j]'hj) hmem
    refine ⟨hs0len, ?_, ?_⟩
    · -- every byte of `s0` is `'1'`
      intro i hi
      show byteAt s0 i = some 49
      unfold byteAt
      have hge : s0.val[i]? = some (s0.val[i]) := getElem?_pos s0.val i hi
      rw [hge, hs0bit i hi]
      rfl
    · -- the segment check on `s0` returns `true`
      intro r hr
      have hAll : CheckOnesLoopHelpers.AllOnes s0 (Slice.len s0) := by
        intro j hj
        rw [CheckOnesLoopHelpers.index_usize_eq s0 j hj]
        exact congrArg ok (hs0bit (j : Nat) hj)
      have hlen1 : 1 ≤ (Slice.len s0 : Nat) := hs0len
      have := CheckOnesLoopHelpers.check_ones_ones (s := s0) hlen1 hAll
      rw [this] at hr
      simp only [Result.ok.injEq] at hr
      exact hr.symm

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
