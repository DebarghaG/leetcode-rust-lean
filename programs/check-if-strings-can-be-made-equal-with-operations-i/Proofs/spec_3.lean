import Aegis.CanBeEqual.Code.Funs

/-
Proof of `spec_3` (check-if-strings-can-be-made-equal-with-operations-i).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.CanBeEqual.can_be_equal`

LeetCode problem `check-if-strings-can-be-made-equal-with-operations-i`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.CanBeEqual

/-- `index_usize s k#usize` returns the byte `s.val[k]!` when `k < length s`. -/
theorem index_usize_eq_ok_aux (s : Slice Std.U8) (k : Nat) (hk : k ≤ UScalar.cMax UScalarTy.Usize)
    (h : k < s.val.length) :
    Slice.index_usize s (k#usize) = ok (s.val[k]!) := by
  unfold Slice.index_usize
  have heq : s[(k#usize)]? = (s.val)[((k#usize) : Usize).val]? := rfl
  rw [heq]
  have hv : ((k#usize) : Usize).val = k :=
    UScalar.ofNatCore_val_eq (UScalar.bound_suffices UScalarTy.Usize k hk)
  rw [hv]
  rw [show (s.val)[k]? = some (s.val)[k]! by
    rw [List.getElem?_eq_getElem h]
    congr 1
    exact (getElem!_pos (s.val) k h).symm]

theorem index_usize_eq_ok0 (s : Slice Std.U8) (h : (0:Nat) < s.val.length) :
    Slice.index_usize s 0#usize = ok (s.val[0]!) :=
  index_usize_eq_ok_aux s 0 (by decide) h
theorem index_usize_eq_ok1 (s : Slice Std.U8) (h : (1:Nat) < s.val.length) :
    Slice.index_usize s 1#usize = ok (s.val[1]!) :=
  index_usize_eq_ok_aux s 1 (by decide) h
theorem index_usize_eq_ok2 (s : Slice Std.U8) (h : (2:Nat) < s.val.length) :
    Slice.index_usize s 2#usize = ok (s.val[2]!) :=
  index_usize_eq_ok_aux s 2 (by decide) h
theorem index_usize_eq_ok3 (s : Slice Std.U8) (h : (3:Nat) < s.val.length) :
    Slice.index_usize s 3#usize = ok (s.val[3]!) :=
  index_usize_eq_ok_aux s 3 (by decide) h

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

open Aegis.CanBeEqual in
/-- Explicit computation of `can_be_equal` on length-4 slices. -/
theorem can_be_equal_eval (s1 s2 : Slice Std.U8)
    (h1l : s1.val.length = 4) (h2l : s2.val.length = 4) :
    can_be_equal s1 s2 =
      ok (decide (((s1.val[0]! = s2.val[0]! ∧ s1.val[2]! = s2.val[2]!) ∨
          (s1.val[0]! = s2.val[2]! ∧ s1.val[2]! = s2.val[0]!)) ∧
        ((s1.val[1]! = s2.val[1]! ∧ s1.val[3]! = s2.val[3]!) ∨
          (s1.val[1]! = s2.val[3]! ∧ s1.val[3]! = s2.val[1]!)))) := by
  unfold can_be_equal
  rw [index_usize_eq_ok0 s1 (by rw [h1l]; norm_num), index_usize_eq_ok0 s2 (by rw [h2l]; norm_num),
      index_usize_eq_ok1 s1 (by rw [h1l]; norm_num), index_usize_eq_ok1 s2 (by rw [h2l]; norm_num),
      index_usize_eq_ok2 s1 (by rw [h1l]; norm_num), index_usize_eq_ok2 s2 (by rw [h2l]; norm_num),
      index_usize_eq_ok3 s1 (by rw [h1l]; norm_num), index_usize_eq_ok3 s2 (by rw [h2l]; norm_num)]
  simp only [Std.pure_bind]
  generalize (s1.val[0]!) = a0
  generalize (s1.val[2]!) = a2
  generalize (s1.val[1]!) = a1
  generalize (s1.val[3]!) = a3
  generalize (s2.val[0]!) = b0
  generalize (s2.val[2]!) = b2
  generalize (s2.val[1]!) = b1
  generalize (s2.val[3]!) = b3
  by_cases e0 : a0 = b0 <;> by_cases e2 : a2 = b2 <;>
    by_cases e02 : a0 = b2 <;> by_cases e1 : a1 = b1 <;>
    by_cases e3 : a3 = b3 <;> by_cases e13 : a1 = b3 <;>
    simp_all (config := { decide := true }) <;>
    first
      | rfl
      | (congr 1; simp_all; tauto)
      | (split_ifs <;> first | rfl | (congr 1; simp_all) | simp_all | tauto)
      | tauto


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
  obtain ⟨hl1, _⟩ := h1
  obtain ⟨hl2, _⟩ := h2
  refine ⟨decide (((s1.val[0]! = s2.val[0]! ∧ s1.val[2]! = s2.val[2]!) ∨
        (s1.val[0]! = s2.val[2]! ∧ s1.val[2]! = s2.val[0]!)) ∧
      ((s1.val[1]! = s2.val[1]! ∧ s1.val[3]! = s2.val[3]!) ∨
        (s1.val[1]! = s2.val[3]! ∧ s1.val[3]! = s2.val[1]!))),
      decide (((s2.val[0]! = s1.val[0]! ∧ s2.val[2]! = s1.val[2]!) ∨
        (s2.val[0]! = s1.val[2]! ∧ s2.val[2]! = s1.val[0]!)) ∧
      ((s2.val[1]! = s1.val[1]! ∧ s2.val[3]! = s1.val[3]!) ∨
        (s2.val[1]! = s1.val[3]! ∧ s2.val[3]! = s1.val[1]!))), ?_, ?_, ?_⟩
  · exact can_be_equal_eval s1 s2 hl1 hl2
  · exact can_be_equal_eval s2 s1 hl2 hl1
  · congr 1
    apply propext
    have key : ∀ a b c d : Std.U8,
        ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
        ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) := by
      intro a b c d h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
    constructor
    · intro h
      exact ⟨key (s1.val[0]!) (s1.val[2]!) (s2.val[0]!) (s2.val[2]!) h.1,
             key (s1.val[1]!) (s1.val[3]!) (s2.val[1]!) (s2.val[3]!) h.2⟩
    · intro h
      exact ⟨key (s2.val[0]!) (s2.val[2]!) (s1.val[0]!) (s1.val[2]!) h.1,
             key (s2.val[1]!) (s2.val[3]!) (s1.val[1]!) (s1.val[3]!) h.2⟩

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
