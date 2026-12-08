import Aegis.CanBeEqual.Code.Funs

/-
Proof of `spec_5` (check-if-strings-can-be-made-equal-with-operations-i).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CanBeEqual.Helpers

/-!
Helper lemmas for computing `Aegis.CanBeEqual.can_be_equal` on concrete slices.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.CanBeEqual

/-- When the index is in bounds, `index_usize` succeeds with the byte value. -/
theorem index_usize_eq_ok {α : Type} [Inhabited α] (s : Slice α) (i : Usize)
    (h : (i : Nat) < (↑s : List α).length) :
    Slice.index_usize s i = ok (s[i]!) := by
  have h2 : (i : Nat) < (↑s.val : List α).length := h
  have hgs : s[i]? = some ((↑s.val : List α)[(i : Nat)]) := by
    unfold Aeneas.Std.instGetElem?SliceUsizeLtNatValLengthVal
    exact List.getElem?_eq_getElem h2
  have hval : s[i]! = (↑s.val : List α)[(i : Nat)] := by
    have : s[i]! = (s[i]?).getD default := rfl
    rw [this, hgs]
    rfl
  unfold Aeneas.Std.Slice.index_usize
  rw [hgs, hval]

end Aegis.CanBeEqual

end -- Aegis.CanBeEqual.Helpers

/-!
# Specifications of `Aegis.CanBeEqual.can_be_equal`

LeetCode problem `check-if-strings-can-be-made-equal-with-operations-i`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.CanBeEqual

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

/-- The function returns a result r, and r = true if and only if both: (a) the two bytes s1[0] and s1[2] form the same multiset as s2[0] and s2[2], i.e. (s1[0] = s2[0] and s1[2] = s2[2]) or (s1[0] = s2[2] and s1[2] = s2[0]); and (b) the two bytes s1[1] and s1[3] form the same multiset as s2[1] and s2[3], i.e. (s1[1] = s2[1] and s1[3] = s2[3]) or (s1[1] = s2[3] and s1[3] = s2[1]).
  Preconditions: len(s1) = 4 and len(s2) = 4, and for every i with 0 <= i < 4, 97 <= s1[i] <= 122 and 97 <= s2[i] <= 122 (both are length-4 lowercase ASCII strings). -/
theorem spec_1 (s1 s2 : Slice Std.U8) (h1 : Lower4 s1) (h2 : Lower4 s2) :
    ∃ r, Aegis.CanBeEqual.can_be_equal s1 s2 = ok r ∧
      (r = true ↔ (evenClass s1 s2 ∧ oddClass s1 s2)) := by
  sorry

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
  refine ⟨false, ?_, rfl⟩
  have h10 : (0:Nat) < (↑s1 : List Std.U8).length := by have := h1.1; omega
  have h11 : (0:Nat) < (↑s2 : List Std.U8).length := by have := h2.1; omega
  have h12 : (2:Nat) < (↑s1 : List Std.U8).length := by have := h1.1; omega
  have h13 : (2:Nat) < (↑s2 : List Std.U8).length := by have := h2.1; omega
  have h21 : (1:Nat) < (↑s1 : List Std.U8).length := by have := h1.1; omega
  have h23 : (1:Nat) < (↑s2 : List Std.U8).length := by have := h2.1; omega
  have h30 : (3:Nat) < (↑s1 : List Std.U8).length := by have := h1.1; omega
  have h31 : (3:Nat) < (↑s2 : List Std.U8).length := by have := h2.1; omega
  -- reduce can_be_equal
  unfold Aegis.CanBeEqual.can_be_equal
  rw [Aegis.CanBeEqual.index_usize_eq_ok s1 0#usize (by simpa using h10),
      Aegis.CanBeEqual.index_usize_eq_ok s2 0#usize (by simpa using h11),
      Aegis.CanBeEqual.index_usize_eq_ok s1 2#usize (by simpa using h12),
      Aegis.CanBeEqual.index_usize_eq_ok s2 2#usize (by simpa using h13),
      Aegis.CanBeEqual.index_usize_eq_ok s1 1#usize (by simpa using h21),
      Aegis.CanBeEqual.index_usize_eq_ok s2 1#usize (by simpa using h23),
      Aegis.CanBeEqual.index_usize_eq_ok s1 3#usize (by simpa using h30),
      Aegis.CanBeEqual.index_usize_eq_ok s2 3#usize (by simpa using h31)]
  simp only [bind_ok]
  -- byteAt relations (s1)
  have b10 : byteAt s1 0 = (s1[(0#usize)]!).val := by
    show (match s1.val[(0:Nat)]? with | some b => b.val | none => 0) = _
    rw [show s1.val[(0:Nat)]? = (↑s1.val : List Std.U8)[(0:Nat)]? from rfl,
        List.getElem?_eq_getElem h10,
        show s1[(0#usize)]! = (↑s1.val : List Std.U8)[(0:Nat)] from by
          rw [show s1[(0#usize)]! = (s1[(0#usize)]?).getD default from rfl,
              show s1[(0#usize)]? = (↑s1.val : List Std.U8)[(0:Nat)]? from rfl,
              List.getElem?_eq_getElem h10, Option.getD_some]]
  have b11 : byteAt s1 1 = (s1[(1#usize)]!).val := by
    show (match s1.val[(1:Nat)]? with | some b => b.val | none => 0) = _
    rw [show s1.val[(1:Nat)]? = (↑s1.val : List Std.U8)[(1:Nat)]? from rfl,
        List.getElem?_eq_getElem h21,
        show s1[(1#usize)]! = (↑s1.val : List Std.U8)[(1:Nat)] from by
          rw [show s1[(1#usize)]! = (s1[(1#usize)]?).getD default from rfl,
              show s1[(1#usize)]? = (↑s1.val : List Std.U8)[(1:Nat)]? from rfl,
              List.getElem?_eq_getElem h21, Option.getD_some]]
  have b12 : byteAt s1 2 = (s1[(2#usize)]!).val := by
    show (match s1.val[(2:Nat)]? with | some b => b.val | none => 0) = _
    rw [show s1.val[(2:Nat)]? = (↑s1.val : List Std.U8)[(2:Nat)]? from rfl,
        List.getElem?_eq_getElem h12,
        show s1[(2#usize)]! = (↑s1.val : List Std.U8)[(2:Nat)] from by
          rw [show s1[(2#usize)]! = (s1[(2#usize)]?).getD default from rfl,
              show s1[(2#usize)]? = (↑s1.val : List Std.U8)[(2:Nat)]? from rfl,
              List.getElem?_eq_getElem h12, Option.getD_some]]
  have b13 : byteAt s1 3 = (s1[(3#usize)]!).val := by
    show (match s1.val[(3:Nat)]? with | some b => b.val | none => 0) = _
    rw [show s1.val[(3:Nat)]? = (↑s1.val : List Std.U8)[(3:Nat)]? from rfl,
        List.getElem?_eq_getElem h30,
        show s1[(3#usize)]! = (↑s1.val : List Std.U8)[(3:Nat)] from by
          rw [show s1[(3#usize)]! = (s1[(3#usize)]?).getD default from rfl,
              show s1[(3#usize)]? = (↑s1.val : List Std.U8)[(3:Nat)]? from rfl,
              List.getElem?_eq_getElem h30, Option.getD_some]]
  -- byteAt relations (s2)
  have b20 : byteAt s2 0 = (s2[(0#usize)]!).val := by
    show (match s2.val[(0:Nat)]? with | some b => b.val | none => 0) = _
    rw [show s2.val[(0:Nat)]? = (↑s2.val : List Std.U8)[(0:Nat)]? from rfl,
        List.getElem?_eq_getElem h11,
        show s2[(0#usize)]! = (↑s2.val : List Std.U8)[(0:Nat)] from by
          rw [show s2[(0#usize)]! = (s2[(0#usize)]?).getD default from rfl,
              show s2[(0#usize)]? = (↑s2.val : List Std.U8)[(0:Nat)]? from rfl,
              List.getElem?_eq_getElem h11, Option.getD_some]]
  have b21 : byteAt s2 1 = (s2[(1#usize)]!).val := by
    show (match s2.val[(1:Nat)]? with | some b => b.val | none => 0) = _
    rw [show s2.val[(1:Nat)]? = (↑s2.val : List Std.U8)[(1:Nat)]? from rfl,
        List.getElem?_eq_getElem h23,
        show s2[(1#usize)]! = (↑s2.val : List Std.U8)[(1:Nat)] from by
          rw [show s2[(1#usize)]! = (s2[(1#usize)]?).getD default from rfl,
              show s2[(1#usize)]? = (↑s2.val : List Std.U8)[(1:Nat)]? from rfl,
              List.getElem?_eq_getElem h23, Option.getD_some]]
  have b22 : byteAt s2 2 = (s2[(2#usize)]!).val := by
    show (match s2.val[(2:Nat)]? with | some b => b.val | none => 0) = _
    rw [show s2.val[(2:Nat)]? = (↑s2.val : List Std.U8)[(2:Nat)]? from rfl,
        List.getElem?_eq_getElem h13,
        show s2[(2#usize)]! = (↑s2.val : List Std.U8)[(2:Nat)] from by
          rw [show s2[(2#usize)]! = (s2[(2#usize)]?).getD default from rfl,
              show s2[(2#usize)]? = (↑s2.val : List Std.U8)[(2:Nat)]? from rfl,
              List.getElem?_eq_getElem h13, Option.getD_some]]
  have b23 : byteAt s2 3 = (s2[(3#usize)]!).val := by
    show (match s2.val[(3:Nat)]? with | some b => b.val | none => 0) = _
    rw [show s2.val[(3:Nat)]? = (↑s2.val : List Std.U8)[(3:Nat)]? from rfl,
        List.getElem?_eq_getElem h31,
        show s2[(3#usize)]! = (↑s2.val : List Std.U8)[(3:Nat)] from by
          rw [show s2[(3#usize)]! = (s2[(3#usize)]?).getD default from rfl,
              show s2[(3#usize)]? = (↑s2.val : List Std.U8)[(3:Nat)]? from rfl,
              List.getElem?_eq_getElem h31, Option.getD_some]]
  -- conversions from U8-equality to Nat-equality (byteAt)
  have cv00 : (s1[(0#usize)]! = s2[(0#usize)]!) ↔ (byteAt s1 0 = byteAt s2 0) := by
    rw [b10, b20]; exact ⟨fun h => congrArg _ h, fun h => UScalar.val_eq_imp_iff.mpr h⟩
  have cv22 : (s1[(2#usize)]! = s2[(2#usize)]!) ↔ (byteAt s1 2 = byteAt s2 2) := by
    rw [b12, b22]; exact ⟨fun h => congrArg _ h, fun h => UScalar.val_eq_imp_iff.mpr h⟩
  have cv02 : (s1[(0#usize)]! = s2[(2#usize)]!) ↔ (byteAt s1 0 = byteAt s2 2) := by
    rw [b10, b22]; exact ⟨fun h => congrArg _ h, fun h => UScalar.val_eq_imp_iff.mpr h⟩
  have cv20 : (s1[(2#usize)]! = s2[(0#usize)]!) ↔ (byteAt s1 2 = byteAt s2 0) := by
    rw [b12, b20]; exact ⟨fun h => congrArg _ h, fun h => UScalar.val_eq_imp_iff.mpr h⟩
  have cv11 : (s1[(1#usize)]! = s2[(1#usize)]!) ↔ (byteAt s1 1 = byteAt s2 1) := by
    rw [b11, b21]; exact ⟨fun h => congrArg _ h, fun h => UScalar.val_eq_imp_iff.mpr h⟩
  have cv33 : (s1[(3#usize)]! = s2[(3#usize)]!) ↔ (byteAt s1 3 = byteAt s2 3) := by
    rw [b13, b23]; exact ⟨fun h => congrArg _ h, fun h => UScalar.val_eq_imp_iff.mpr h⟩
  have cv13 : (s1[(1#usize)]! = s2[(3#usize)]!) ↔ (byteAt s1 1 = byteAt s2 3) := by
    rw [b11, b23]; exact ⟨fun h => congrArg _ h, fun h => UScalar.val_eq_imp_iff.mpr h⟩
  have cv31 : (s1[(3#usize)]! = s2[(1#usize)]!) ↔ (byteAt s1 3 = byteAt s2 1) := by
    rw [b13, b21]; exact ⟨fun h => congrArg _ h, fun h => UScalar.val_eq_imp_iff.mpr h⟩
  simp only [SamePair] at hne
  simp only [cv00, cv22, cv02, cv20, cv11, cv33, cv13, cv31]
  -- name the byte values
  set a0 := byteAt s1 0
  set b0 := byteAt s1 2
  set c0 := byteAt s2 0
  set d0 := byteAt s2 2
  set a1 := byteAt s1 1
  set b1 := byteAt s1 3
  set c1 := byteAt s2 1
  set d1 := byteAt s2 3
  -- the even block is false since ¬SamePair
  have hev : (if a0 = c0 then
      if b0 = d0 then ok true
      else if a0 = d0 then ok (decide (b0 = c0)) else ok false
    else if a0 = d0 then ok (decide (b0 = c0)) else ok false : Result Bool) = ok false := by
    by_cases hc0 : a0 = c0
    · by_cases hd0 : b0 = d0
      · exact absurd (Or.inl ⟨hc0, hd0⟩) hne
      · by_cases had0 : a0 = d0
        · by_cases hbc0 : b0 = c0
          · exact absurd (Or.inr ⟨had0, hbc0⟩) hne
          · rw [if_pos hc0, if_neg hd0, if_pos had0, decide_eq_false_iff_not.mpr hbc0]
        · rw [if_pos hc0, if_neg hd0, if_neg had0]
    · by_cases had0 : a0 = d0
      · by_cases hbc0 : b0 = c0
        · exact absurd (Or.inr ⟨had0, hbc0⟩) hne
        · rw [if_neg hc0, if_pos had0, decide_eq_false_iff_not.mpr hbc0]
      · rw [if_neg hc0, if_neg had0]
  -- the odd block succeeds with some boolean value
  have hodd : (if a1 = c1 then
      if b1 = d1 then ok true
      else if a1 = d1 then ok (decide (b1 = c1)) else ok false
    else if a1 = d1 then ok (decide (b1 = c1)) else ok false : Result Bool) =
      ok (if a1 = c1 then
        if b1 = d1 then true
        else if a1 = d1 then decide (b1 = c1) else false
      else if a1 = d1 then decide (b1 = c1) else false) := by
    split_ifs <;> rfl
  rw [hev, hodd]
  simp only [bind_ok, Bool.false_eq_true, if_false]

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
