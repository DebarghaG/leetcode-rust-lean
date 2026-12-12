import Aegis.CanBeEqual.Code.Funs

/-
Proof of `spec_1` (check-if-strings-can-be-made-equal-with-operations-i).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.CanBeEqual.can_be_equal`

LeetCode problem `check-if-strings-can-be-made-equal-with-operations-i`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

set_option linter.deprecated false

namespace AegisSpec.CanBeEqual

/-- Helper: build a length-4 slice from four bytes. -/
def mkSlice (a b c d : Std.U8) : Slice Std.U8 :=
  { leng := 4
    list := Data.ListN.ListN.cons a (Data.ListN.ListN.cons b (Data.ListN.ListN.cons c (Data.ListN.ListN.cons d Data.ListN.ListN.nil)))
    bound := by native_decide }

/-- Counterexample input 1: `s1 = [97, 97, 97, 98]`. -/
def s1c : Slice Std.U8 := mkSlice (UScalar.mk 97) (UScalar.mk 97) (UScalar.mk 97) (UScalar.mk 98)

/-- Counterexample input 2: `s2 = [98, 97, 98, 98]`. -/
def s2c : Slice Std.U8 := mkSlice (UScalar.mk 98) (UScalar.mk 97) (UScalar.mk 98) (UScalar.mk 98)

/-- In-bounds indexing of a slice via `index_usize` returns the element. -/
theorem index_usize_eq_ok (v : Slice Std.U8) (k : Std.Usize) (h : (k : Nat) < (↑v : List Std.U8).length) :
    Aeneas.Std.Slice.index_usize v k = ok ((↑v : List Std.U8).getD (k : Nat) default) := by
  unfold Aeneas.Std.Slice.index_usize
  rw [Slice.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

def byteAt (s : Slice Std.U8) (i : Nat) : Nat :=
  match s.val[i]? with
  | some b => b.val
  | none => 0

def Lower4 (s : Slice Std.U8) : Prop :=
  s.val.length = 4 ∧ ∀ i, i < 4 → 97 ≤ byteAt s i ∧ byteAt s i ≤ 122

def SamePair (a b c d : Nat) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def evenClass (s1 s2 : Slice Std.U8) : Prop :=
  SamePair (byteAt s1 0) (byteAt s1 2) (byteAt s2 0) (byteAt s2 2)

def oddClass (s1 s2 : Slice Std.U8) : Prop :=
  SamePair (byteAt s1 1) (byteAt s1 3) (byteAt s2 1) (byteAt s2 3)

/-- `byteAt` on an in-bounds index is the value of the slice element. -/
theorem byteAt_eq_val (s : Slice Std.U8) (i : Nat) (h : i < (↑s : List Std.U8).length) :
    byteAt s i = ((↑s : List Std.U8)[i]).val := by
  unfold byteAt
  rw [List.getElem?_eq_getElem h]

/-- Equality of `Std.U8` bytes is equality of their underlying naturals. -/
theorem u8_eq_iff (a b : Std.U8) : (a = b) ↔ (a.val = b.val) := by
  constructor
  · intro h; exact congrArg UScalar.val h
  · intro h; exact UScalar.val_eq_imp_iff.mpr h

/-- Comparing two in-bounds `getD` bytes is the same as comparing the `byteAt` values. -/
theorem getD_eq_iff_byteAt (s t : Slice Std.U8) (i j : Nat)
    (hi : i < (↑s : List Std.U8).length) (hj : j < (↑t : List Std.U8).length) :
    ((↑s : List Std.U8).getD i default = (↑t : List Std.U8).getD j default) ↔
      (byteAt s i = byteAt t j) := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, u8_eq_iff,
    byteAt_eq_val s i hi, byteAt_eq_val t j hj]

set_option maxHeartbeats 1000000 in
/-- The function returns a result r, and r = true if and only if both: (a) the two bytes s1[0] and s1[2] form the same multiset as s2[0] and s2[2], i.e. (s1[0] = s2[0] and s1[2] = s2[2]) or (s1[0] = s2[2] and s1[2] = s2[0]); and (b) the two bytes s1[1] and s1[3] form the same multiset as s2[1] and s2[3], i.e. (s1[1] = s2[1] and s1[3] = s2[3]) or (s1[1] = s2[3] and s1[3] = s2[1]).
  Preconditions: len(s1) = 4 and len(s2) = 4, and for every i with 0 <= i < 4, 97 <= s1[i] <= 122 and 97 <= s2[i] <= 122 (both are length-4 lowercase ASCII strings). -/
theorem spec_1 (s1 s2 : Slice Std.U8) (h1 : Lower4 s1) (h2 : Lower4 s2) :
    ∃ r, Aegis.CanBeEqual.can_be_equal s1 s2 = ok r ∧
      (r = true ↔ (evenClass s1 s2 ∧ oddClass s1 s2)) := by
  have hlen1 : (↑s1 : List Std.U8).length = 4 := h1.1
  have hlen2 : (↑s2 : List Std.U8).length = 4 := h2.1
  -- index bounds
  have hb1 : ∀ k : Std.Usize, (k : Nat) < 4 → (k : Nat) < (↑s1 : List Std.U8).length := by
    intro k hk; simp only [hlen1]; exact hk
  have hb2 : ∀ k : Std.Usize, (k : Nat) < 4 → (k : Nat) < (↑s2 : List Std.U8).length := by
    intro k hk; simp only [hlen2]; exact hk
  -- compute the eight index values
  have e1 : Aeneas.Std.Slice.index_usize s1 (0#usize) = ok ((↑s1 : List Std.U8).getD ((0#usize : Std.Usize):Nat) default) :=
    index_usize_eq_ok s1 _ (hb1 (0#usize) (by decide))
  have e2 : Aeneas.Std.Slice.index_usize s2 (0#usize) = ok ((↑s2 : List Std.U8).getD ((0#usize : Std.Usize):Nat) default) :=
    index_usize_eq_ok s2 _ (hb2 (0#usize) (by decide))
  have e3 : Aeneas.Std.Slice.index_usize s1 (2#usize) = ok ((↑s1 : List Std.U8).getD ((2#usize : Std.Usize):Nat) default) :=
    index_usize_eq_ok s1 _ (hb1 (2#usize) (by decide))
  have e4 : Aeneas.Std.Slice.index_usize s2 (2#usize) = ok ((↑s2 : List Std.U8).getD ((2#usize : Std.Usize):Nat) default) :=
    index_usize_eq_ok s2 _ (hb2 (2#usize) (by decide))
  have e5 : Aeneas.Std.Slice.index_usize s1 (1#usize) = ok ((↑s1 : List Std.U8).getD ((1#usize : Std.Usize):Nat) default) :=
    index_usize_eq_ok s1 _ (hb1 (1#usize) (by decide))
  have e6 : Aeneas.Std.Slice.index_usize s2 (1#usize) = ok ((↑s2 : List Std.U8).getD ((1#usize : Std.Usize):Nat) default) :=
    index_usize_eq_ok s2 _ (hb2 (1#usize) (by decide))
  have e7 : Aeneas.Std.Slice.index_usize s1 (3#usize) = ok ((↑s1 : List Std.U8).getD ((3#usize : Std.Usize):Nat) default) :=
    index_usize_eq_ok s1 _ (hb1 (3#usize) (by decide))
  have e8 : Aeneas.Std.Slice.index_usize s2 (3#usize) = ok ((↑s2 : List Std.U8).getD ((3#usize : Std.Usize):Nat) default) :=
    index_usize_eq_ok s2 _ (hb2 (3#usize) (by decide))
  unfold Aegis.CanBeEqual.can_be_equal
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, bind_ok]
  -- abbreviations for the eight byte values
  set a1 := (↑s1 : List Std.U8).getD ((0#usize : Std.Usize):Nat) default with ha1
  set a2 := (↑s1 : List Std.U8).getD ((1#usize : Std.Usize):Nat) default with ha2
  set a3 := (↑s1 : List Std.U8).getD ((2#usize : Std.Usize):Nat) default with ha3
  set a4 := (↑s1 : List Std.U8).getD ((3#usize : Std.Usize):Nat) default with ha4
  set b1 := (↑s2 : List Std.U8).getD ((0#usize : Std.Usize):Nat) default with hb1'
  set b2 := (↑s2 : List Std.U8).getD ((1#usize : Std.Usize):Nat) default with hb2'
  set b3 := (↑s2 : List Std.U8).getD ((2#usize : Std.Usize):Nat) default with hb3'
  set b4 := (↑s2 : List Std.U8).getD ((3#usize : Std.Usize):Nat) default with hb4'
  -- rewrite the UScalar equalities as Nat equalities on `byteAt`
  have q00 := getD_eq_iff_byteAt s1 s2 ((0#usize : Std.Usize):Nat) ((0#usize : Std.Usize):Nat) (by simp only [hlen1]; norm_num) (by simp only [hlen2]; norm_num)
  have q22 := getD_eq_iff_byteAt s1 s2 ((2#usize : Std.Usize):Nat) ((2#usize : Std.Usize):Nat) (by simp only [hlen1]; norm_num) (by simp only [hlen2]; norm_num)
  have q02 := getD_eq_iff_byteAt s1 s2 ((0#usize : Std.Usize):Nat) ((2#usize : Std.Usize):Nat) (by simp only [hlen1]; norm_num) (by simp only [hlen2]; norm_num)
  have q20 := getD_eq_iff_byteAt s1 s2 ((2#usize : Std.Usize):Nat) ((0#usize : Std.Usize):Nat) (by simp only [hlen1]; norm_num) (by simp only [hlen2]; norm_num)
  have q11 := getD_eq_iff_byteAt s1 s2 ((1#usize : Std.Usize):Nat) ((1#usize : Std.Usize):Nat) (by simp only [hlen1]; norm_num) (by simp only [hlen2]; norm_num)
  have q33 := getD_eq_iff_byteAt s1 s2 ((3#usize : Std.Usize):Nat) ((3#usize : Std.Usize):Nat) (by simp only [hlen1]; norm_num) (by simp only [hlen2]; norm_num)
  have q13 := getD_eq_iff_byteAt s1 s2 ((1#usize : Std.Usize):Nat) ((3#usize : Std.Usize):Nat) (by simp only [hlen1]; norm_num) (by simp only [hlen2]; norm_num)
  have q31 := getD_eq_iff_byteAt s1 s2 ((3#usize : Std.Usize):Nat) ((1#usize : Std.Usize):Nat) (by simp only [hlen1]; norm_num) (by simp only [hlen2]; norm_num)
  simp only [← ha1, ← ha2, ← ha3, ← ha4, ← hb1', ← hb2', ← hb3', ← hb4'] at q00 q22 q02 q20 q11 q33 q13 q31
  simp only [q00, q22, q02, q20, q11, q33, q13, q31]
  -- now the goal is pure Nat boolean logic
  refine ⟨if (if (byteAt s1 ↑0#usize = byteAt s2 ↑0#usize) then
      (if (byteAt s1 ↑2#usize = byteAt s2 ↑2#usize) then true
       else if (byteAt s1 ↑0#usize = byteAt s2 ↑2#usize) then decide (byteAt s1 ↑2#usize = byteAt s2 ↑0#usize) else false)
      else if (byteAt s1 ↑0#usize = byteAt s2 ↑2#usize) then decide (byteAt s1 ↑2#usize = byteAt s2 ↑0#usize) else false)
      then (if (byteAt s1 ↑1#usize = byteAt s2 ↑1#usize) then
          (if (byteAt s1 ↑3#usize = byteAt s2 ↑3#usize) then true
           else if (byteAt s1 ↑1#usize = byteAt s2 ↑3#usize) then decide (byteAt s1 ↑3#usize = byteAt s2 ↑1#usize) else false)
          else if (byteAt s1 ↑1#usize = byteAt s2 ↑3#usize) then decide (byteAt s1 ↑3#usize = byteAt s2 ↑1#usize) else false)
      else false, ?_, ?_⟩
  · split_ifs <;>
      simp only [bind_ok, ite_true, ite_false, ↓reduceIte,
        decide_eq_true_eq, decide_eq_false_iff_not] at * <;>
      first
        | rfl
        | (exact absurd trivial (by assumption))
        | (rename_i h; rw [if_pos h])
        | (rename_i h; rw [if_neg h])
        | (exact absurd (by assumption : _) (by assumption))
  · unfold evenClass oddClass SamePair
    split_ifs <;>
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_false_iff] at * <;>
      (clear e1 e2 e3 e4 e5 e6 e7 e8 ha1 ha2 ha3 ha4 hb1' hb2' hb3' hb4'
        q00 q22 q02 q20 q11 q33 q13 q31 a1 a2 a3 a4 b1 b2 b3 b4; tauto)

theorem spec_1_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (h1 : Lower4 s1) (h2 : Lower4 s2), ∃ r, Aegis.CanBeEqual.can_be_equal s1 s2 = ok r ∧
      (r = true ↔ (evenClass s1 s2 ∧ oddClass s1 s2))) := by
  sorry

/-- The function returns a result r (it does not fail) for these inputs.
  Preconditions: len(s1) = 4 and len(s2) = 4, and for every i with 0 <= i < 4, 97 <= s1[i] <= 122 and 97 <= s2[i] <= 122 (both are length-4 lowercase ASCII strings). -/
theorem spec_2 (s1 s2 : Slice Std.U8) (h1 : Lower4 s1) (h2 : Lower4 s2) :
    ∃ r, Aegis.CanBeEqual.can_be_equal s1 s2 = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (h1 : Lower4 s1) (h2 : Lower4 s2), ∃ r, Aegis.CanBeEqual.can_be_equal s1 s2 = ok r) := by
  sorry

/-- Let r be the result of can_be_equal(s1, s2) and let r' be the result of can_be_equal(s2, s1). Then both calls return results and r = r'.
  Preconditions: len(s1) = 4 and len(s2) = 4, and for every i with 0 <= i < 4, 97 <= s1[i] <= 122 and 97 <= s2[i] <= 122 (both are length-4 lowercase ASCII strings). -/
theorem spec_3 (s1 s2 : Slice Std.U8) (h1 : Lower4 s1) (h2 : Lower4 s2) :
    ∃ r r', Aegis.CanBeEqual.can_be_equal s1 s2 = ok r ∧
      Aegis.CanBeEqual.can_be_equal s2 s1 = ok r' ∧ r = r' := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (h1 : Lower4 s1) (h2 : Lower4 s2), ∃ r r', Aegis.CanBeEqual.can_be_equal s1 s2 = ok r ∧
      Aegis.CanBeEqual.can_be_equal s2 s1 = ok r' ∧ r = r') := by
  sorry

/-- Let s1' be any length-4 lowercase byte string such that the multiset {s1'[0], s1'[2]} equals {s1[0], s1[2]} and the multiset {s1'[1], s1'[3]} equals {s1[1], s1[3]}; let s2' be any length-4 lowercase byte string with the analogous property relative to s2. Then can_be_equal(s1, s2) and can_be_equal(s1', s2') both return results and are equal.
  Preconditions: len(s1) = 4 and len(s2) = 4, and for every i with 0 <= i < 4, 97 <= s1[i] <= 122 and 97 <= s2[i] <= 122 (both are length-4 lowercase ASCII strings). -/
theorem spec_4 (s1 s2 s1' s2' : Slice Std.U8)
    (h1 : Lower4 s1) (h2 : Lower4 s2) (h1' : Lower4 s1') (h2' : Lower4 s2')
    (hev1 : SamePair (byteAt s1' 0) (byteAt s1' 2) (byteAt s1 0) (byteAt s1 2))
    (hod1 : SamePair (byteAt s1' 1) (byteAt s1' 3) (byteAt s1 1) (byteAt s1 3))
    (hev2 : SamePair (byteAt s2' 0) (byteAt s2' 2) (byteAt s2 0) (byteAt s2 2))
    (hod2 : SamePair (byteAt s2' 1) (byteAt s2' 3) (byteAt s2 1) (byteAt s2 3)) :
    ∃ r r', Aegis.CanBeEqual.can_be_equal s1 s2 = ok r ∧
      Aegis.CanBeEqual.can_be_equal s1' s2' = ok r' ∧ r = r' := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (s1 s2 s1' s2' : Slice Std.U8)
    (h1 : Lower4 s1) (h2 : Lower4 s2) (h1' : Lower4 s1') (h2' : Lower4 s2')
    (hev1 : SamePair (byteAt s1' 0) (byteAt s1' 2) (byteAt s1 0) (byteAt s1 2))
    (hod1 : SamePair (byteAt s1' 1) (byteAt s1' 3) (byteAt s1 1) (byteAt s1 3))
    (hev2 : SamePair (byteAt s2' 0) (byteAt s2' 2) (byteAt s2 0) (byteAt s2 2))
    (hod2 : SamePair (byteAt s2' 1) (byteAt s2' 3) (byteAt s2 1) (byteAt s2 3)), ∃ r r', Aegis.CanBeEqual.can_be_equal s1 s2 = ok r ∧
      Aegis.CanBeEqual.can_be_equal s1' s2' = ok r' ∧ r = r') := by
  sorry

/-- The function returns false.
  Preconditions: len(s1) = 4 and len(s2) = 4, all bytes are lowercase ASCII, and the multisets {s1[0], s1[2]} and {s2[0], s2[2]} are not equal (equivalently, neither (s1[0] = s2[0] and s1[2] = s2[2]) nor (s1[0] = s2[2] and s1[2] = s2[0]) holds). -/
theorem spec_5 (s1 s2 : Slice Std.U8) (h1 : Lower4 s1) (h2 : Lower4 s2)
    (hne : ¬ SamePair (byteAt s1 0) (byteAt s1 2) (byteAt s2 0) (byteAt s2 2)) :
    ∃ r, Aegis.CanBeEqual.can_be_equal s1 s2 = ok r ∧ r = false := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (h1 : Lower4 s1) (h2 : Lower4 s2)
    (hne : ¬ SamePair (byteAt s1 0) (byteAt s1 2) (byteAt s2 0) (byteAt s2 2)), ∃ r, Aegis.CanBeEqual.can_be_equal s1 s2 = ok r ∧ r = false) := by
  sorry

/-- The function returns true.
  Preconditions: len(s1) = 4 and len(s2) = 4, all bytes are lowercase ASCII, and both parity-class conditions hold: the multisets {s1[0], s1[2]} and {s2[0], s2[2]} are equal, and the multisets {s1[1], s1[3]} and {s2[1], s2[3]} are equal. -/
theorem spec_6 (s1 s2 : Slice Std.U8) (h1 : Lower4 s1) (h2 : Lower4 s2)
    (hev : evenClass s1 s2) (hod : oddClass s1 s2) :
    ∃ r, Aegis.CanBeEqual.can_be_equal s1 s2 = ok r ∧ r = true := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (h1 : Lower4 s1) (h2 : Lower4 s2)
    (hev : evenClass s1 s2) (hod : oddClass s1 s2), ∃ r, Aegis.CanBeEqual.can_be_equal s1 s2 = ok r ∧ r = true) := by
  sorry

/-- Whenever the function returns true, there exists a length-4 lowercase byte string t such that the multiset {t[0], t[2]} equals both {s1[0], s1[2]} and {s2[0], s2[2]}, and the multiset {t[1], t[3]} equals both {s1[1], s1[3]} and {s2[1], s2[3]}.
  Preconditions: len(s1) = 4 and len(s2) = 4, and for every i with 0 <= i < 4, 97 <= s1[i] <= 122 and 97 <= s2[i] <= 122 (both are length-4 lowercase ASCII strings). -/
theorem spec_7 (s1 s2 : Slice Std.U8) (h1 : Lower4 s1) (h2 : Lower4 s2) :
    Aegis.CanBeEqual.can_be_equal s1 s2 = ok true →
      ∃ t : Slice Std.U8, Lower4 t ∧
        SamePair (byteAt t 0) (byteAt t 2) (byteAt s1 0) (byteAt s1 2) ∧
        SamePair (byteAt t 0) (byteAt t 2) (byteAt s2 0) (byteAt s2 2) ∧
        SamePair (byteAt t 1) (byteAt t 3) (byteAt s1 1) (byteAt s1 3) ∧
        SamePair (byteAt t 1) (byteAt t 3) (byteAt s2 1) (byteAt s2 3) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (h1 : Lower4 s1) (h2 : Lower4 s2), Aegis.CanBeEqual.can_be_equal s1 s2 = ok true →
      ∃ t : Slice Std.U8, Lower4 t ∧
        SamePair (byteAt t 0) (byteAt t 2) (byteAt s1 0) (byteAt s1 2) ∧
        SamePair (byteAt t 0) (byteAt t 2) (byteAt s2 0) (byteAt s2 2) ∧
        SamePair (byteAt t 1) (byteAt t 3) (byteAt s1 1) (byteAt s1 3) ∧
        SamePair (byteAt t 1) (byteAt t 3) (byteAt s2 1) (byteAt s2 3)) := by
  sorry

end AegisSpec.CanBeEqual
