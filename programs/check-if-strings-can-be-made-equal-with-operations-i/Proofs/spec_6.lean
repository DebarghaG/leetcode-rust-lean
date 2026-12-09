import Aegis.CanBeEqual.Code.Funs

/-
Proof of `spec_6` (check-if-strings-can-be-made-equal-with-operations-i).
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



/-- Bound lemma: any small length fits in a slice. -/
private lemma four_le_max : (4 : ℕ) ≤ Usize.max := by
  have h : Usize.numBits = System.Platform.numBits := Usize.numBits_eq
  have hb : (32 : ℕ) ≤ Usize.numBits := h ▸ System.Platform.le_numBits
  have : (4 : ℕ) ≤ 2 ^ Usize.numBits - 1 := by
    have : (2:ℕ)^32 ≤ 2 ^ Usize.numBits := Nat.pow_le_pow_right (by norm_num) hb
    omega
  simpa only [Usize.max] using this

/-- Construct a length-4 slice from four bytes. -/
private def mkSliceN (a b c d : Std.U8) : Slice Std.U8 :=
  Slice.mk 4 (Data.ListN.ListN.cons a
    (Data.ListN.ListN.cons b (Data.ListN.ListN.cons c
      (Data.ListN.ListN.cons d Data.ListN.ListN.nil)))) four_le_max

example (a b c d : Std.U8) :
    (mkSliceN a b c d).val[(0#usize)]? = some a := by
  rfl

example (a b c d : Std.U8) :
    byteAt (mkSliceN a b c d) 0 = a.val := by
  rfl

example (s : Slice Std.U8) :
    s.val[(0#usize)]? = s.val[(0:Nat)]? := by
  rfl

/-- For index in bounds, `index_usize` returns the byte whose value is `byteAt s j`. -/
private lemma index_eq0 (s : Slice Std.U8) (h : (0:Nat) < s.val.length) :
    ∃ b : Std.U8, Slice.index_usize s (0#usize) = ok b ∧ b.val = byteAt s 0 := by
  have hv : s.val[0]? = some s.val[0] := List.getElem?_eq_getElem h
  exact ⟨s.val[0], by simp [Slice.index_usize, hv], by simp [byteAt, hv]⟩

/-- For index in bounds, `index_usize` returns the byte whose value is `byteAt s j`. -/
private lemma index_eq1 (s : Slice Std.U8) (h : (1:Nat) < s.val.length) :
    ∃ b : Std.U8, Slice.index_usize s (1#usize) = ok b ∧ b.val = byteAt s 1 := by
  have hv : s.val[1]? = some s.val[1] := List.getElem?_eq_getElem h
  exact ⟨s.val[1], by simp [Slice.index_usize, hv], by simp [byteAt, hv]⟩

/-- For index in bounds, `index_usize` returns the byte whose value is `byteAt s j`. -/
private lemma index_eq2 (s : Slice Std.U8) (h : (2:Nat) < s.val.length) :
    ∃ b : Std.U8, Slice.index_usize s (2#usize) = ok b ∧ b.val = byteAt s 2 := by
  have hv : s.val[2]? = some s.val[2] := List.getElem?_eq_getElem h
  exact ⟨s.val[2], by simp [Slice.index_usize, hv], by simp [byteAt, hv]⟩

/-- For index in bounds, `index_usize` returns the byte whose value is `byteAt s j`. -/
private lemma index_eq3 (s : Slice Std.U8) (h : (3:Nat) < s.val.length) :
    ∃ b : Std.U8, Slice.index_usize s (3#usize) = ok b ∧ b.val = byteAt s 3 := by
  have hv : s.val[3]? = some s.val[3] := List.getElem?_eq_getElem h
  exact ⟨s.val[3], by simp [Slice.index_usize, hv], by simp [byteAt, hv]⟩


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
  refine ⟨true, ?_, rfl⟩
  have hl1 : s1.val.length = 4 := h1.1
  have hl2 : s2.val.length = 4 := h2.1
  obtain ⟨a0, ha0, hav0⟩ := index_eq0 s1 (by omega)
  obtain ⟨c0, hc0, hcv0⟩ := index_eq0 s2 (by omega)
  obtain ⟨a2, ha2, hav2⟩ := index_eq2 s1 (by omega)
  obtain ⟨c2, hc2, hcv2⟩ := index_eq2 s2 (by omega)
  obtain ⟨b1, hb1, hbv1⟩ := index_eq1 s1 (by omega)
  obtain ⟨c1, hc1, hcv1⟩ := index_eq1 s2 (by omega)
  obtain ⟨f1, hf1, hfv1⟩ := index_eq3 s1 (by omega)
  obtain ⟨f2, hf2, hfv2⟩ := index_eq3 s2 (by omega)
  unfold Aegis.CanBeEqual.can_be_equal
  simp only [ha0, hc0, ha2, hc2, hb1, hc1, hf1, hf2]
  rcases hev with ⟨he0, he2⟩ | ⟨he0, he2⟩ <;> rcases hod with ⟨ho1, ho3⟩ | ⟨ho1, ho3⟩
  · -- even left (0=0 ∧ 2=2), odd left (1=1 ∧ 3=3)
    have h0 : a0 = c0 := UScalar.val_eq_imp_iff.mpr (hav0.trans (he0.trans hcv0.symm))
    have h2 : a2 = c2 := UScalar.val_eq_imp_iff.mpr (hav2.trans (he2.trans hcv2.symm))
    have hb : b1 = c1 := UScalar.val_eq_imp_iff.mpr (hbv1.trans (ho1.trans hcv1.symm))
    have hf : f1 = f2 := UScalar.val_eq_imp_iff.mpr (hfv1.trans (ho3.trans hfv2.symm))
    simp only [h0, h2, hb, hf]; simp
  · -- even left (0=0 ∧ 2=2), odd right (1=3 ∧ 3=1)
    have h0 : a0 = c0 := UScalar.val_eq_imp_iff.mpr (hav0.trans (he0.trans hcv0.symm))
    have h2 : a2 = c2 := UScalar.val_eq_imp_iff.mpr (hav2.trans (he2.trans hcv2.symm))
    have hb : b1 = f2 := UScalar.val_eq_imp_iff.mpr (hbv1.trans (ho1.trans hfv2.symm))
    have hf : f1 = c1 := UScalar.val_eq_imp_iff.mpr (hfv1.trans (ho3.trans hcv1.symm))
    simp only [h0, h2, hb, hf]
    by_cases hc : b1 = c1 <;> by_cases hf2eq : f1 = f2 <;> simp [hc, hf2eq]
  · -- even right (0=2 ∧ 2=0), odd left (1=1 ∧ 3=3)
    have h0 : a0 = c2 := UScalar.val_eq_imp_iff.mpr (hav0.trans (he0.trans hcv2.symm))
    have h2 : a2 = c0 := UScalar.val_eq_imp_iff.mpr (hav2.trans (he2.trans hcv0.symm))
    have hb : b1 = c1 := UScalar.val_eq_imp_iff.mpr (hbv1.trans (ho1.trans hcv1.symm))
    have hf : f1 = f2 := UScalar.val_eq_imp_iff.mpr (hfv1.trans (ho3.trans hfv2.symm))
    simp only [hb, hf]
    by_cases hc : a0 = c0
    · have ha2 : a2 = c2 := h2.trans (hc.symm.trans h0)
      simp only [hc, ha2, h0, h2]; simp
    · simp only [h0, h2]; simp
  · -- even right (0=2 ∧ 2=0), odd right (1=3 ∧ 3=1)
    have h0 : a0 = c2 := UScalar.val_eq_imp_iff.mpr (hav0.trans (he0.trans hcv2.symm))
    have h2 : a2 = c0 := UScalar.val_eq_imp_iff.mpr (hav2.trans (he2.trans hcv0.symm))
    have hb : b1 = f2 := UScalar.val_eq_imp_iff.mpr (hbv1.trans (ho1.trans hfv2.symm))
    have hf : f1 = c1 := UScalar.val_eq_imp_iff.mpr (hfv1.trans (ho3.trans hcv1.symm))
    simp only [h0, h2, hb, hf]
    simp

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
