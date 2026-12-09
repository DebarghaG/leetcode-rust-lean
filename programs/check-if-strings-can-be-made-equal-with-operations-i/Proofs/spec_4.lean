import Aegis.CanBeEqual.Code.Funs

/-
Proof of `spec_4` (check-if-strings-can-be-made-equal-with-operations-i).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.CanBeEqual.can_be_equal`

LeetCode problem `check-if-strings-can-be-made-equal-with-operations-i`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

section Helpers

open Aeneas.Std

/-- For a slice whose underlying list has at least `n+1` elements,
`index_usize s n` succeeds with the `n`-th byte. -/
lemma index_usize_eq_ok0 {s : Slice Std.U8} (h : 0 < s.val.length) :
    Slice.index_usize s (0#usize) = ok (s.val[0]) := by
  have hlt : (0:ℕ) < List.length (s.val : List Std.U8) := h
  have key : (s[(0#usize)]? : Option Std.U8) = some (s.val[0]) := by
    have h0 : ((↑s : List Std.U8)[0]? : Option Std.U8) = some ((↑s : List Std.U8)[0]'hlt) :=
      List.getElem?_eq_getElem hlt
    rw [show (s[(0#usize)]? : Option Std.U8) = ((↑s : List Std.U8)[0]? : Option Std.U8) from rfl]
    convert h0 using 2
  unfold Aeneas.Std.Slice.index_usize
  rw [key]

lemma index_usize_eq_ok1 {s : Slice Std.U8} (h : 1 < s.val.length) :
    Slice.index_usize s (1#usize) = ok (s.val[1]) := by
  have hlt : (1:ℕ) < List.length (s.val : List Std.U8) := h
  have key : (s[(1#usize)]? : Option Std.U8) = some (s.val[1]) := by
    have h0 : ((↑s : List Std.U8)[1]? : Option Std.U8) = some ((↑s : List Std.U8)[1]'hlt) :=
      List.getElem?_eq_getElem hlt
    rw [show (s[(1#usize)]? : Option Std.U8) = ((↑s : List Std.U8)[1]? : Option Std.U8) from rfl]
    convert h0 using 2
  unfold Aeneas.Std.Slice.index_usize
  rw [key]

lemma index_usize_eq_ok2 {s : Slice Std.U8} (h : 2 < s.val.length) :
    Slice.index_usize s (2#usize) = ok (s.val[2]) := by
  have hlt : (2:ℕ) < List.length (s.val : List Std.U8) := h
  have key : (s[(2#usize)]? : Option Std.U8) = some (s.val[2]) := by
    have h0 : ((↑s : List Std.U8)[2]? : Option Std.U8) = some ((↑s : List Std.U8)[2]'hlt) :=
      List.getElem?_eq_getElem hlt
    rw [show (s[(2#usize)]? : Option Std.U8) = ((↑s : List Std.U8)[2]? : Option Std.U8) from rfl]
    convert h0 using 2
  unfold Aeneas.Std.Slice.index_usize
  rw [key]

lemma index_usize_eq_ok3 {s : Slice Std.U8} (h : 3 < s.val.length) :
    Slice.index_usize s (3#usize) = ok (s.val[3]) := by
  have hlt : (3:ℕ) < List.length (s.val : List Std.U8) := h
  have key : (s[(3#usize)]? : Option Std.U8) = some (s.val[3]) := by
    have h0 : ((↑s : List Std.U8)[3]? : Option Std.U8) = some ((↑s : List Std.U8)[3]'hlt) :=
      List.getElem?_eq_getElem hlt
    rw [show (s[(3#usize)]? : Option Std.U8) = ((↑s : List Std.U8)[3]? : Option Std.U8) from rfl]
    convert h0 using 2
  unfold Aeneas.Std.Slice.index_usize
  rw [key]

end Helpers

namespace AegisSpec.CanBeEqual

def byteAt (s : Slice Std.U8) (i : Nat) : Nat :=
  match s.val[i]? with
  | some b => b.val
  | none => 0

/-- For an in-range index, `byteAt` is the underlying value of the byte. -/
lemma byteAt_eq_val (s : Slice Std.U8) (i : Nat) (h : i < s.val.length) :
    byteAt s i = (s.val[i]).val := by
  have key : (s.val[i]? : Option Std.U8) = some (s.val[i]) := by
    have := List.getElem?_eq_getElem (l := s.val) h
    simpa using this
  unfold byteAt
  rw [key]

/-- For an in-range index, equality of `byteAt` values gives equality of bytes. -/
lemma byteAt_eq_iff (s t : Slice Std.U8) (i j : Nat)
    (hi : i < s.val.length) (hj : j < t.val.length) :
    byteAt s i = byteAt t j ↔ s.val[i] = t.val[j] := by
  rw [byteAt_eq_val s i hi, byteAt_eq_val t j hj]
  exact Iff.symm UScalar.val_eq_imp_iff

def Lower4 (s : Slice Std.U8) : Prop :=
  s.val.length = 4 ∧ ∀ i, i < 4 → 97 ≤ byteAt s i ∧ byteAt s i ≤ 122

def SamePair (a b c d : Nat) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def evenClass (s1 s2 : Slice Std.U8) : Prop :=
  SamePair (byteAt s1 0) (byteAt s1 2) (byteAt s2 0) (byteAt s2 2)

def oddClass (s1 s2 : Slice Std.U8) : Prop :=
  SamePair (byteAt s1 1) (byteAt s1 3) (byteAt s2 1) (byteAt s2 3)

/-- Pure boolean computation underlying `can_be_equal`. -/
def cbeBool (a1 a2 a3 a4 b1 b2 b3 b4 : Std.U8) : Bool :=
  let even_ok :=
    if a1 = b1 then (if a3 = b3 then true else if a1 = b3 then a3 = b1 else false)
    else (if a1 = b3 then a3 = b1 else false)
  let odd_ok :=
    if a2 = b2 then (if a4 = b4 then true else if a2 = b4 then a4 = b2 else false)
    else (if a2 = b4 then a4 = b2 else false)
  if even_ok then odd_ok else false

/-- Reduction of `can_be_equal` to `cbeBool` on the eight bytes, for length-4 slices. -/
lemma can_be_equal_eq (s1 s2 : Slice Std.U8) (h1 : s1.val.length = 4) (h2 : s2.val.length = 4) :
    Aegis.CanBeEqual.can_be_equal s1 s2 =
      ok (cbeBool s1.val[0] s1.val[1] s1.val[2] s1.val[3] s2.val[0] s2.val[1] s2.val[2] s2.val[3]) := by
  have b0 : (0:ℕ) < s1.val.length := by omega
  have b1 : (1:ℕ) < s1.val.length := by omega
  have b2 : (2:ℕ) < s1.val.length := by omega
  have b3 : (3:ℕ) < s1.val.length := by omega
  have c0 : (0:ℕ) < s2.val.length := by omega
  have c1 : (1:ℕ) < s2.val.length := by omega
  have c2 : (2:ℕ) < s2.val.length := by omega
  have c3 : (3:ℕ) < s2.val.length := by omega
  unfold Aegis.CanBeEqual.can_be_equal
  rw [index_usize_eq_ok0 b0, index_usize_eq_ok1 b1, index_usize_eq_ok2 b2, index_usize_eq_ok3 b3,
      index_usize_eq_ok0 c0, index_usize_eq_ok1 c1, index_usize_eq_ok2 c2, index_usize_eq_ok3 c3]
  show (_ : Result Bool) = _
  unfold cbeBool
  simp only [bind_ok]
  split_ifs <;> first | rfl | simp_all | (exfalso; omega) | tauto

/-- `cbeBool` is invariant under swapping the two even bytes of each side. -/
lemma cbeBool_swap_even (a1 a2 a3 a4 b1 b2 b3 b4 : Std.U8) :
    cbeBool a1 a2 a3 a4 b1 b2 b3 b4 = cbeBool a3 a2 a1 a4 b3 b2 b1 b4 := by
  unfold cbeBool
  split_ifs <;> first | rfl | simp_all

/-- `cbeBool` is invariant under swapping the two odd bytes of each side. -/
lemma cbeBool_swap_odd (a1 a2 a3 a4 b1 b2 b3 b4 : Std.U8) :
    cbeBool a1 a2 a3 a4 b1 b2 b3 b4 = cbeBool a1 a4 a3 a2 b1 b4 b3 b2 := by
  unfold cbeBool
  split_ifs <;> first | rfl | simp_all

/-- Explicit Boolean characterisation of `cbeBool`: it is true exactly when the
  unordered even byte-pairs agree and the unordered odd byte-pairs agree. -/
lemma cbeBool_eq (a1 a2 a3 a4 b1 b2 b3 b4 : Std.U8) :
    cbeBool a1 a2 a3 a4 b1 b2 b3 b4 =
      (((a1 = b1 && a3 = b3) || (a1 = b3 && a3 = b1)) &&
       ((a2 = b2 && a4 = b4) || (a2 = b4 && a4 = b2))) := by
  unfold cbeBool
  split_ifs <;> simp_all

/-- `cbeBool` only depends on the two unordered byte-pairs of each side. -/
lemma cbeBool_congr (a1 a2 a3 a4 b1 b2 b3 b4 : Std.U8)
    (he : (a1 = a1' ∧ a3 = a3') ∨ (a1 = a3' ∧ a3 = a1'))
    (ho : (a2 = a2' ∧ a4 = a4') ∨ (a2 = a4' ∧ a4 = a2'))
    (he' : (b1 = b1' ∧ b3 = b3') ∨ (b1 = b3' ∧ b3 = b1'))
    (ho' : (b2 = b2' ∧ b4 = b4') ∨ (b2 = b4' ∧ b4 = b2')) :
    cbeBool a1' a2' a3' a4' b1' b2' b3' b4' = cbeBool a1 a2 a3 a4 b1 b2 b3 b4 := by
  rcases he with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;>
    rcases ho with ⟨h2, h4⟩ | ⟨h2, h4⟩ <;>
    rcases he' with ⟨h1'', h3''⟩ | ⟨h1'', h3''⟩ <;>
    rcases ho' with ⟨h2'', h4''⟩ | ⟨h2'', h4''⟩ <;>
    subst h1 <;> subst h3 <;> subst h2 <;> subst h4 <;>
    subst h1'' <;> subst h3'' <;> subst h2'' <;> subst h4'' <;>
    simp only [cbeBool_eq] <;> ac_rfl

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
  have l1 : s1.val.length = 4 := h1.1
  have l2 : s2.val.length = 4 := h2.1
  have l1' : s1'.val.length = 4 := h1'.1
  have l2' : s2'.val.length = 4 := h2'.1
  have i0 : (0:ℕ) < s1.val.length := by omega
  have i1 : (1:ℕ) < s1.val.length := by omega
  have i2 : (2:ℕ) < s1.val.length := by omega
  have i3 : (3:ℕ) < s1.val.length := by omega
  have j0 : (0:ℕ) < s2.val.length := by omega
  have j1 : (1:ℕ) < s2.val.length := by omega
  have j2 : (2:ℕ) < s2.val.length := by omega
  have j3 : (3:ℕ) < s2.val.length := by omega
  have i0' : (0:ℕ) < s1'.val.length := by omega
  have i1' : (1:ℕ) < s1'.val.length := by omega
  have i2' : (2:ℕ) < s1'.val.length := by omega
  have i3' : (3:ℕ) < s1'.val.length := by omega
  have j0' : (0:ℕ) < s2'.val.length := by omega
  have j1' : (1:ℕ) < s2'.val.length := by omega
  have j2' : (2:ℕ) < s2'.val.length := by omega
  have j3' : (3:ℕ) < s2'.val.length := by omega
  refine ⟨cbeBool s1.val[0] s1.val[1] s1.val[2] s1.val[3] s2.val[0] s2.val[1] s2.val[2] s2.val[3],
    cbeBool s1'.val[0] s1'.val[1] s1'.val[2] s1'.val[3] s2'.val[0] s2'.val[1] s2'.val[2] s2'.val[3],
    can_be_equal_eq s1 s2 h1.1 h2.1, can_be_equal_eq s1' s2' h1'.1 h2'.1, ?_⟩
  -- the four SamePair relations as U8-byte equalities
  have he1 : (s1'.val[0] = s1.val[0] ∧ s1'.val[2] = s1.val[2]) ∨
            (s1'.val[0] = s1.val[2] ∧ s1'.val[2] = s1.val[0]) := by
    rcases hev1 with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨(byteAt_eq_iff s1' s1 0 0 (by omega) (by omega)).1 h,
                     (byteAt_eq_iff s1' s1 2 2 (by omega) (by omega)).1 h'⟩
    · exact Or.inr ⟨(byteAt_eq_iff s1' s1 0 2 (by omega) (by omega)).1 h,
                     (byteAt_eq_iff s1' s1 2 0 (by omega) (by omega)).1 h'⟩
  have ho1 : (s1'.val[1] = s1.val[1] ∧ s1'.val[3] = s1.val[3]) ∨
            (s1'.val[1] = s1.val[3] ∧ s1'.val[3] = s1.val[1]) := by
    rcases hod1 with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨(byteAt_eq_iff s1' s1 1 1 (by omega) (by omega)).1 h,
                     (byteAt_eq_iff s1' s1 3 3 (by omega) (by omega)).1 h'⟩
    · exact Or.inr ⟨(byteAt_eq_iff s1' s1 1 3 (by omega) (by omega)).1 h,
                     (byteAt_eq_iff s1' s1 3 1 (by omega) (by omega)).1 h'⟩
  have he2 : (s2'.val[0] = s2.val[0] ∧ s2'.val[2] = s2.val[2]) ∨
            (s2'.val[0] = s2.val[2] ∧ s2'.val[2] = s2.val[0]) := by
    rcases hev2 with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨(byteAt_eq_iff s2' s2 0 0 (by omega) (by omega)).1 h,
                     (byteAt_eq_iff s2' s2 2 2 (by omega) (by omega)).1 h'⟩
    · exact Or.inr ⟨(byteAt_eq_iff s2' s2 0 2 (by omega) (by omega)).1 h,
                     (byteAt_eq_iff s2' s2 2 0 (by omega) (by omega)).1 h'⟩
  have ho2 : (s2'.val[1] = s2.val[1] ∧ s2'.val[3] = s2.val[3]) ∨
            (s2'.val[1] = s2.val[3] ∧ s2'.val[3] = s2.val[1]) := by
    rcases hod2 with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨(byteAt_eq_iff s2' s2 1 1 (by omega) (by omega)).1 h,
                     (byteAt_eq_iff s2' s2 3 3 (by omega) (by omega)).1 h'⟩
    · exact Or.inr ⟨(byteAt_eq_iff s2' s2 1 3 (by omega) (by omega)).1 h,
                     (byteAt_eq_iff s2' s2 3 1 (by omega) (by omega)).1 h'⟩
  exact cbeBool_congr s1'.val[0] s1'.val[1] s1'.val[2] s1'.val[3] s2'.val[0] s2'.val[1] s2'.val[2] s2'.val[3]
    he1 ho1 he2 ho2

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
