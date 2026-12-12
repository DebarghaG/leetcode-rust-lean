import Aegis.IsAcronym.Code.Funs

/-
Proof of `spec_7` (check-if-a-string-is-an-acronym-of-words).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsAcronym.Dev.IsAcronym

open Aeneas Aeneas.Std Result ControlFlow

namespace Dev.IsAcronym




-- One-step unfolding of the loop, at a point.
theorem is_acronym_loop_step (words : Slice (alloc.vec.Vec Std.U8))
    (s : Slice Std.U8) (i : Usize) :
    Aegis.IsAcronym.is_acronym_loop words s i =
      (fun (g : Usize → Result Bool) (x : Usize) =>
        (do
          let r ← Aegis.IsAcronym.is_acronym_loop.body words s x
          match r with
            | ControlFlow.cont y => g y
            | ControlFlow.done y => Result.ok y))
        (Aegis.IsAcronym.is_acronym_loop words s) i := by
  rw [Aegis.IsAcronym.is_acronym_loop.eq_def, Aeneas.Std.loop.eq_def]
  simp only [Aegis.IsAcronym.is_acronym_loop.eq_def]
  congr 1
  funext r
  cases r <;> rfl

-- Slice index_usize reduction
theorem index_usize_eq {α : Type} (s : Slice α) (i : Usize)
    (h : (i:Nat) < (s.val).length) :
    Slice.index_usize s i = ok (s.val[(i:Nat)]) := by
  have hge : s[i]? = some (↑s)[(i:Nat)] := by
    show (↑s)[(i:Nat)]? = some (↑s)[(i:Nat)]
    exact List.getElem?_eq_getElem h
  unfold Slice.index_usize
  rw [hge]
  rfl

theorem words_len_eq (words : Slice (alloc.vec.Vec Std.U8)) :
    words.len = words.val.length := rfl

-- Reduction of the first-byte index of a word.
theorem vec_index_zero_eq (word : alloc.vec.Vec Std.U8) (h : 0 < word.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) word (0#usize)
      = ok (word.val[0]) := by
  show (word.slice).index_usize (0#usize) = _
  apply index_usize_eq

-- Cross-list body equality: if the first-byte information agrees, the bodies
-- at a given index agree.  The hypothesis `hagree` is phrased on the raw
-- `firstByteAt?`-style expression (without needing `Specs.lean`).
theorem body_eq (words words' : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Usize) (hi : (i:Nat) < words.val.length)
    (hi' : (i:Nat) < words'.val.length)
    (hagree :
      (words.val[(i:Nat)]? ).bind (fun w => w.val.head?.map (fun b => b.val)) =
      (words'.val[(i:Nat)]?).bind (fun w => w.val.head?.map (fun b => b.val))) :
    Aegis.IsAcronym.is_acronym_loop.body words s i =
      Aegis.IsAcronym.is_acronym_loop.body words' s i := by
  have hilt : i < words.len := by
    have h : (words.len : Nat) = words.val.length := rfl
    have : ((i : Nat)) < (words.len : Nat) := by rw [h]; exact hi
    exact_mod_cast this
  have hilt' : i < words'.len := by
    have h : (words'.len : Nat) = words'.val.length := rfl
    have : ((i : Nat)) < (words'.len : Nat) := by rw [h]; exact hi'
    exact_mod_cast this
  unfold Aegis.IsAcronym.is_acronym_loop.body
  simp only [show (i < words.len) = True by simp [hilt],
    show (i < words'.len) = True by simp [hilt']]
  simp only [if_true]
  rw [index_usize_eq words i hi, index_usize_eq words' i hi']
  simp only [bind_ok]
  -- abbreviations for the two words
  set w := words.val[(i:Nat)]'hi with hwdef
  set w' := words'.val[(i:Nat)]'hi' with hwdef'
  -- simplify `hagree` to a statement about the two words' heads
  have hge0 : words.val[(i:Nat)]? = some w := by
    show words.val[(i:Nat)]? = some w; exact List.getElem?_eq_getElem hi
  have hge0' : words'.val[(i:Nat)]? = some w' := by
    show words'.val[(i:Nat)]? = some w'; exact List.getElem?_eq_getElem hi'
  rw [hge0, hge0'] at hagree
  simp only [Option.bind_some] at hagree
  -- `u.len = 0#usize` is the same as `u.val.length = 0`
  have hcond : ∀ (u : alloc.vec.Vec Std.U8),
      (u.len = 0#usize) ↔ (u.val.length = 0) := fun u => by
    rw [UScalar.val_eq_imp_iff]
    constructor
    · intro h; exact h
    · intro h; exact h
  by_cases hw0 : w.val.length = 0
  · -- words[i] empty ⇒ words'[i] empty too
    have hw_head : w.val.head? = none := by
      rw [List.head?_eq_none_iff]; exact List.length_eq_zero_iff.mp hw0
    have hw'0 : w'.val.length = 0 := by
      have hnone : Option.map (fun b : Std.U8 => (b : Nat)) w.val.head? = none := by
        rw [hw_head]; rfl
      rw [hnone] at hagree
      have hw'_head : w'.val.head? = none := by
        have hagree' := hagree.symm
        rw [Option.map_eq_none_iff] at hagree'; exact hagree'
      exact List.length_eq_zero_iff.mpr (List.head?_eq_none_iff.mp hw'_head)
    rw [if_pos (hcond w |>.mpr hw0), if_pos (hcond w' |>.mpr hw'0)]
  · -- words[i] nonempty
    have hw'0 : w'.val.length ≠ 0 := by
      by_contra hne
      have hw'_head : w'.val.head? = none := by
        rw [List.head?_eq_none_iff]; exact List.length_eq_zero_iff.mp hne
      have hnone : Option.map (fun b : Std.U8 => (b : Nat)) w'.val.head? = none := by
        rw [hw'_head]; rfl
      rw [hnone] at hagree
      have hw_head : w.val.head? = none := by
        rw [Option.map_eq_none_iff] at hagree; exact hagree
      exact hw0 (List.length_eq_zero_iff.mpr (List.head?_eq_none_iff.mp hw_head))
    -- first bytes agree
    have hbyte : w.val[0] = w'.val[0] := by
      have hw_head : w.val.head? = some w.val[0] := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (Nat.pos_of_ne_zero hw0)]
      have hw'_head : w'.val.head? = some w'.val[0] := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (Nat.pos_of_ne_zero hw'0)]
      have h2 : Option.map (fun b : Std.U8 => (b : Nat)) w.val.head?
          = Option.map (fun b : Std.U8 => (b : Nat)) w'.val.head? := hagree
      rw [hw_head, hw'_head] at h2
      simp only [Option.map_some] at h2
      have h3 : ((w.val[0] : Nat)) = ((w'.val[0] : Nat)) := Option.some.inj h2
      exact UScalar.val_eq_imp_iff.mpr h3
    rw [if_neg (fun h => hw0 ((hcond w).mp h)), if_neg (fun h => hw'0 ((hcond w').mp h))]
    -- reduce the two vec_index reads and use hbyte
    have hi3 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w 0#usize
        = ok (w.val[0]) := vec_index_zero_eq w (Nat.pos_of_ne_zero hw0)
    have hi3' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w' 0#usize
        = ok (w'.val[0]) := vec_index_zero_eq w' (Nat.pos_of_ne_zero hw'0)
    rw [hi3, hi3']
    simp only [bind_ok]
    rw [hbyte]

-- The monadic addition in the body reduces to a concrete Usize value.
/-- The monadic addition `i + 1` either succeeds with value `i+1` or overflows
when `i` is already at the maximum representable size. -/
theorem usize_add_one_eq (i : Usize) :
    (∃ v : UScalar UScalarTy.Usize,
      (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok v ∧ (v:Nat) = (i:Nat) + 1) ∨
    (i + 1#usize : Result (UScalar UScalarTy.Usize)) = fail Error.integerOverflow := by
  have hval : ((1#usize : UScalar UScalarTy.Usize) : Nat) = 1 := rfl
  have hadd : (i + 1#usize : Result (UScalar UScalarTy.Usize))
      = UScalar.tryMk UScalarTy.Usize ((i:Nat) + 1) := by
    show UScalar.add i (1#usize) = _
    show UScalar.tryMk UScalarTy.Usize ((i:Nat) + ((1#usize : UScalar UScalarTy.Usize):Nat)) = _
    rw [hval]
  rw [hadd]
  unfold UScalar.tryMk UScalar.tryMkOpt
  by_cases hbound : UScalar.check_bounds UScalarTy.Usize ((i:Nat) + 1) = true
  · -- no overflow: value is `ok ⟨i+1, _⟩`
    left
    have hlt : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
      simpa [UScalar.check_bounds] using hbound
    rw [dif_pos hbound]
    refine ⟨⟨(i:Nat) + 1, hlt⟩, ?_, rfl⟩
    rfl
  · -- overflow: value is `fail integerOverflow`
    right
    rw [dif_neg hbound]
    rfl

-- Concrete reduction of the body at a well-defined index: it lands on `ok cf`
-- for a concrete control value `cf`, or on an integer-overflow error when the
-- index is already at the maximum representable size.
theorem body_reduces (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Usize) (hi : (i:Nat) < words.val.length)
    (hs : (i:Nat) < s.val.length) :
    (∃ cf : ControlFlow Std.Usize Bool,
      Aegis.IsAcronym.is_acronym_loop.body words s i = ok cf ∧
      (cf = done true ∨ cf = done false ∨
        ∃ j : Usize, cf = cont j ∧ (j:Nat) = (i:Nat) + 1)) ∨
    Aegis.IsAcronym.is_acronym_loop.body words s i = fail Error.integerOverflow := by
  have hilt : i < words.len := by
    have h : (words.len : Nat) = words.val.length := rfl
    have : ((i : Nat)) < (words.len : Nat) := by rw [h]; exact hi
    exact_mod_cast this
  unfold Aegis.IsAcronym.is_acronym_loop.body
  simp only [show (i < words.len) = True by simp [hilt]]
  simp only [if_true]
  rw [index_usize_eq words i hi, index_usize_eq s i hs]
  simp only [bind_ok]
  set w := words.val[(i:Nat)]'hi with hwdef
  -- convert the `w.len = 0#usize` guard to a Nat-length statement
  have hlen_iff : (w.len = 0#usize) ↔ (w.val.length = 0) := by
    rw [UScalar.val_eq_imp_iff]
    simp
  by_cases hw0 : w.val.length = 0
  · rw [if_pos (hlen_iff.mpr hw0)]
    exact Or.inl ⟨done false, rfl, Or.inr (Or.inl rfl)⟩
  · rw [if_neg (fun h => hw0 (hlen_iff.mp h))]
    by_cases hbyte : w.val[0] = s.val[(i:Nat)]
    · have hi3 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w 0#usize
      = ok (w.val[0]) := vec_index_zero_eq w (Nat.pos_of_ne_zero hw0)
      rw [hi3]
      simp only [bind_ok]
      rw [if_neg (by simp [hbyte])]
      -- the monadic `i + 1` either succeeds (cont) or overflows (fail)
      rcases usize_add_one_eq i with ⟨v, hv, hvval⟩ | hover
      · left
        refine ⟨cont v, ?_, Or.inr (Or.inr ⟨v, rfl, hvval⟩)⟩
        show (do let i5 ← i + 1#usize; ok (cont i5)) = ok (cont v)
        rw [hv]
        simp only [bind_ok]
      · right
        show (do let i5 ← i + 1#usize; ok (cont i5)) = fail Error.integerOverflow
        rw [hover]
        simp
    · have hi3 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w 0#usize
      = ok (w.val[0]) := vec_index_zero_eq w (Nat.pos_of_ne_zero hw0)
      rw [hi3]
      simp only [bind_ok]
      rw [if_pos (by simp [hbyte])]
      exact Or.inl ⟨done false, rfl, Or.inr (Or.inl rfl)⟩

-- When the index is past the end, the body immediately returns `done true`.
theorem body_guard_false (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Usize) (hi : ¬ (i < words.len)) :
    Aegis.IsAcronym.is_acronym_loop.body words s i = ok (done true) := by
  unfold Aegis.IsAcronym.is_acronym_loop.body
  simp only [show (i < words.len) = False by simpa using hi]
  simp only [if_false]

-- The loop at any index computes the same result for `words` and `words'`,
-- provided the two word lists have the same length and agree on first bytes.
theorem is_acronym_loop_eq (words words' : Slice (alloc.vec.Vec Std.U8))
    (s : Slice Std.U8) (hlen : words.val.length = words'.val.length)
    (hs_len : words.val.length = s.val.length)
    (hagree : ∀ j, (j:Nat) < words.val.length →
      (words.val[(j:Nat)]? ).bind (fun w => w.val.head?.map (fun b => b.val)) =
      (words'.val[(j:Nat)]?).bind (fun w => w.val.head?.map (fun b => b.val))) :
    ∀ (n : Nat) (i : Usize), (i:Nat) ≤ words.val.length →
      words.val.length - (i:Nat) = n →
      Aegis.IsAcronym.is_acronym_loop words s i =
        Aegis.IsAcronym.is_acronym_loop words' s i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro i hi hn
    rcases lt_or_eq_of_le hi with hi' | hi'
    · -- i < length : run one body step
      have hiw : (i:Nat) < words.val.length := hi'
      have hiw' : (i:Nat) < words'.val.length := by rw [← hlen]; exact hi'
      have hs : (i:Nat) < s.val.length := by rw [← hs_len]; exact hi'
      -- unfold one step on both sides
      rw [is_acronym_loop_step words s i, is_acronym_loop_step words' s i]
      -- bodies agree at index i
      have hb := body_eq words words' s i hiw hiw' (hagree i hiw)
      simp only
      rw [hb]
      -- case on the concrete reduction of the (shared) body
      rcases body_reduces words' s i hiw' hs with ⟨cf, hcf, hcase⟩ | herr
      · rw [hcf]
        rcases hcase with hdone | hdone | ⟨j, hjcont, hjval⟩
        · subst hdone
          simp only [bind_ok]
        · subst hdone
          simp only [bind_ok]
        · subst hjcont
          -- recursive call: use IH with smaller measure
          have hjle : (j:Nat) ≤ words.val.length := by
            have : (j:Nat) = (i:Nat) + 1 := hjval
            omega
          have hjmeasure : words.val.length - (j:Nat) < n := by
            have : (j:Nat) = (i:Nat) + 1 := hjval
            omega
          have := IH (words.val.length - (j:Nat)) hjmeasure j hjle rfl
          simpa using this
      · rw [herr]
        simp
    · -- i = length : both loops immediately return `ok true`
      have hbw : ¬ (i < words.len) := by
        intro hlt
        have h1 : (i:Nat) < (words.len : Nat) := hlt
        have h2 : (i:Nat) = words.val.length := hi'
        have h3 : (words.len : Nat) = words.val.length := words_len_eq words
        omega
      have hbw' : ¬ (i < words'.len) := by
        intro hlt
        have h1 : (i:Nat) < (words'.len : Nat) := hlt
        have h2 : (i:Nat) = words.val.length := hi'
        have h3 : (words'.len : Nat) = words'.val.length := words_len_eq words'
        have h4 : words.val.length = words'.val.length := hlen
        omega
      have hstep := is_acronym_loop_step words s i
      have hstep' := is_acronym_loop_step words' s i
      simp only [hstep, hstep']
      rw [body_guard_false words s i hbw, body_guard_false words' s i hbw']
      simp only [bind_ok]

-- Unfolding of `is_acronym`: it compares lengths then runs the loop at index 0.
theorem is_acronym_eq (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) :
    Aegis.IsAcronym.is_acronym words s =
      (do
        let i := Slice.len words
        let i1 := Slice.len s
        if i != i1 then ok false else
          Aegis.IsAcronym.is_acronym_loop words s 0#usize) := by
  rfl

-- The monadic addition `i + 1` does not overflow when `i.val + 1 < 2 ^ 64`.
theorem usize_add_one_ok (i : Usize)
    (hbound : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ v : UScalar UScalarTy.Usize,
      (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok v ∧ (v:Nat) = (i:Nat) + 1 := by
  have hval : ((1#usize : UScalar UScalarTy.Usize) : Nat) = 1 := rfl
  have hadd : (i + 1#usize : Result (UScalar UScalarTy.Usize))
      = UScalar.tryMk UScalarTy.Usize ((i:Nat) + 1) := by
    show UScalar.add i (1#usize) = _
    show UScalar.tryMk UScalarTy.Usize
        ((i:Nat) + ((1#usize : UScalar UScalarTy.Usize):Nat)) = _
    rw [hval]
  rw [hadd]
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dif_pos (by simpa [UScalar.check_bounds] using hbound)]
  refine ⟨⟨(i:Nat) + 1, hbound⟩, ?_, rfl⟩
  rfl

-- When the index is within the word list and the byte-string is well read,
-- the body reduces to `ok cf` for a concrete control value (no overflow can
-- occur because `i.val + 1 ≤ Usize.max < 2^64`).
theorem body_reduces_ok (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Usize) (hi : (i:Nat) < words.val.length) (hs : (i:Nat) < s.val.length) :
    ∃ cf : ControlFlow Std.Usize Bool,
      Aegis.IsAcronym.is_acronym_loop.body words s i = ok cf ∧
      (cf = done true ∨ cf = done false ∨
        ∃ j : Usize, cf = cont j ∧ (j:Nat) = (i:Nat) + 1) := by
  have hilt : i < words.len := by
    have h : (words.len : Nat) = words.val.length := rfl
    have : ((i : Nat)) < (words.len : Nat) := by rw [h]; exact hi
    exact_mod_cast this
  -- the overflow bound: i.val + 1 ≤ Usize.max < 2^64
  have hlen_le : words.val.length ≤ Usize.max := by
    have := words.bound
    simpa [Aeneas.Data.ListN.ListN_length] using this
  have hbound : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have hbnd : (i:Nat) ≤ UScalar.max UScalarTy.Usize := ScalarTac.UScalar.bounds i
    have hmaxdef : UScalar.max UScalarTy.Usize = 2 ^ UScalarTy.Usize.numBits - 1 :=
      UScalar.max_def UScalarTy.Usize
    have hbridge : UScalar.max UScalarTy.Usize = Usize.max := UScalar.max_USize_eq
    have hi_lt : (i:Nat) < words.val.length := hi
    have h1 : 1 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.one_le_two_pow
    omega
  unfold Aegis.IsAcronym.is_acronym_loop.body
  simp only [show (i < words.len) = True by simp [hilt]]
  simp only [if_true]
  rw [index_usize_eq words i hi, index_usize_eq s i hs]
  simp only [bind_ok]
  set w := words.val[(i:Nat)]'hi with hwdef
  have hlen_iff : (w.len = 0#usize) ↔ (w.val.length = 0) := by
    rw [UScalar.val_eq_imp_iff]; simp
  by_cases hw0 : w.val.length = 0
  · rw [if_pos (hlen_iff.mpr hw0)]
    exact ⟨done false, rfl, Or.inr (Or.inl rfl)⟩
  · rw [if_neg (fun h => hw0 (hlen_iff.mp h))]
    by_cases hbyte : w.val[0] = s.val[(i:Nat)]
    · have hi3 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w 0#usize
        = ok (w.val[0]) := vec_index_zero_eq w (Nat.pos_of_ne_zero hw0)
      rw [hi3]
      simp only [bind_ok]
      rw [if_neg (by simp [hbyte])]
      obtain ⟨v, hv, hvval⟩ := usize_add_one_ok i hbound
      refine ⟨cont v, ?_, Or.inr (Or.inr ⟨v, rfl, hvval⟩)⟩
      show (do let i5 ← i + 1#usize; ok (cont i5)) = ok (cont v)
      rw [hv]; simp only [bind_ok]
    · have hi3 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w 0#usize
        = ok (w.val[0]) := vec_index_zero_eq w (Nat.pos_of_ne_zero hw0)
      rw [hi3]
      simp only [bind_ok]
      rw [if_pos (by simp [hbyte])]
      exact ⟨done false, rfl, Or.inr (Or.inl rfl)⟩

-- The loop terminates at any well-founded index and produces some result `r`.
theorem is_acronym_loop_ok (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (hlenS : words.val.length = s.val.length) :
    ∀ (n : Nat) (i : Usize), (i:Nat) ≤ words.val.length →
      words.val.length - (i:Nat) = n →
      ∃ r, Aegis.IsAcronym.is_acronym_loop words s i = ok r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro i hi hn
    rcases lt_or_eq_of_le hi with hi' | hi'
    · have hiw : (i:Nat) < words.val.length := hi'
      have hs : (i:Nat) < s.val.length := by rw [← hlenS]; exact hiw
      have hstep := is_acronym_loop_step words s i
      simp only [hstep]
      rcases body_reduces_ok words s i hiw hs with ⟨cf, hcf, hcase⟩
      · rcases hcase with hdone | hdone | ⟨j, hjcont, hjval⟩
        · subst hdone; rw [hcf]; simp only [bind_ok]; exact ⟨true, rfl⟩
        · subst hdone; rw [hcf]; simp only [bind_ok]; exact ⟨false, rfl⟩
        · subst hjcont
          have hjle : (j:Nat) ≤ words.val.length := by
            have : (j:Nat) = (i:Nat) + 1 := hjval; omega
          have hjmeasure : words.val.length - (j:Nat) < n := by
            have : (j:Nat) = (i:Nat) + 1 := hjval; omega
          obtain ⟨r, hr⟩ := IH (words.val.length - (j:Nat)) hjmeasure j hjle rfl
          rw [hcf]; simp only [bind_ok]; rw [hr]; exact ⟨r, rfl⟩
    · -- i = length : body_guard_false returns ok true
      have hbw : ¬ (i < words.len) := by
        intro hlt
        have h1 : (i:Nat) < (words.len : Nat) := hlt
        have h2 : (i:Nat) = words.val.length := hi'
        have h3 : (words.len : Nat) = words.val.length := words_len_eq words
        omega
      have hstep := is_acronym_loop_step words s i
      simp only [hstep]
      rw [body_guard_false words s i hbw]
      simp only [bind_ok]
      exact ⟨true, rfl⟩

end Dev.IsAcronym

end -- Aegis.IsAcronym.Dev.IsAcronym

/-!
# Specifications of `Aegis.IsAcronym.is_acronym`

LeetCode problem `check-if-a-string-is-an-acronym-of-words`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.IsAcronym

def byteAt? (s : Slice Std.U8) (i : Nat) : Option Nat :=
  (s.val[i]?).map (fun b => b.val)

def firstByte? (w : alloc.vec.Vec Std.U8) : Option Nat :=
  (w.val.head?).map (fun b => b.val)

def firstByteAt? (words : Slice (alloc.vec.Vec Std.U8)) (i : Nat) : Option Nat :=
  (words.val[i]?).bind firstByte?

def headByte (w : alloc.vec.Vec Std.U8) (h : 0 < w.val.length) : Std.U8 :=
  w.val.get ⟨0, h⟩

def initialsMatch (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) : Prop :=
  ∀ i, i < words.val.length → byteAt? s i = firstByteAt? words i

def allLower (s : Slice Std.U8) : Prop :=
  ∀ b, b ∈ s.val → 97 ≤ b.val ∧ b.val ≤ 122

def WordsIn (words : Slice (alloc.vec.Vec Std.U8)) : Prop :=
  1 ≤ words.val.length ∧ words.val.length ≤ 100 ∧
    (∀ w, w ∈ words.val → 1 ≤ w.val.length ∧ w.val.length ≤ 10) ∧
    (∀ w, w ∈ words.val → allLower w.slice)

def BytesIn (s : Slice Std.U8) : Prop :=
  1 ≤ s.val.length ∧ s.val.length ≤ 100 ∧ allLower s

def Pre (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) : Prop :=
  WordsIn words ∧ BytesIn s

def firstn (s : Slice α) (j : Nat) : Slice α :=
  Slice.from (s.val.take j) (by
    have h1 : s.val.length = s.leng := Aeneas.Data.ListN.ListN_length s.list
    have h2 : (s.val.take j).length ≤ s.val.length := by
      rw [List.length_take]
      omega
    have h3 : s.leng ≤ Usize.max := s.bound
    omega)

def snoc (s : Slice α) (x : α) (h : (s.val ++ [x]).length ≤ Usize.max) : Slice α :=
  Slice.from (s.val ++ [x]) h

/-- The function returns a result r, and r = true if and only if len(s) = len(words) and, for every i with 0 <= i < len(words), s[i] = words[i][0] (the first byte of words[i]).
  Preconditions: 1 <= len(words) <= 100; 1 <= len(s) <= 100; for every i with 0 <= i < len(words), 1 <= len(words[i]) <= 10; every byte of every words[i] and of s lies in the inclusive range 97..122 (ASCII lowercase letters). -/
theorem spec_1 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true ↔ s.val.length = words.val.length ∧ initialsMatch words s) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true ↔ s.val.length = words.val.length ∧ initialsMatch words s)) := by
  sorry

/-- For every input satisfying the preconditions, the function returns a result r; it does not fail, panic, overflow, or access memory out of bounds.
  Preconditions: Same as spec_1. -/
theorem spec_2 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r) := by
  sorry

/-- The function returns a result r, and if r = true then len(s) = len(words).
  Preconditions: Same as spec_1. -/
theorem spec_3 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true → s.val.length = words.val.length) := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true → s.val.length = words.val.length)) := by
  sorry

/-- The function returns a result r, and if r = true then, for every i with 0 <= i < len(words), s[i] = words[i][0].
  Preconditions: Same as spec_1. -/
theorem spec_4 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true → initialsMatch words s) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true → initialsMatch words s)) := by
  sorry

/-- The function returns a result r, and if len(s) = len(words) and, for every i with 0 <= i < len(words), s[i] = words[i][0], then r = true.
  Preconditions: Same as spec_1. -/
theorem spec_5 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (s.val.length = words.val.length → initialsMatch words s → r = true) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (s.val.length = words.val.length → initialsMatch words s → r = true)) := by
  sorry

/-- The function returns a result r, and if len(s) != len(words) then r = false.
  Preconditions: Same as spec_1. -/
theorem spec_6 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (s.val.length ≠ words.val.length → r = false) := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (s.val.length ≠ words.val.length → r = false)) := by
  sorry

/-- For every byte string s satisfying the preconditions, if for every i with 0 <= i < len(words), words[i] and words'[i] are nonempty and words[i][0] = words'[i][0], then is_acronym(words, s) and is_acronym(words', s) return the same Boolean value.
  Preconditions: Same as spec_1, and additionally words' is a slice of Vec U8 also satisfying the preconditions with len(words') = len(words). -/
theorem spec_7 (words words' : Slice (alloc.vec.Vec Std.U8))
    (hw : WordsIn words) (hw' : WordsIn words')
    (hlen : words.val.length = words'.val.length)
    (hagree : ∀ i, i < words.val.length → firstByteAt? words i = firstByteAt? words' i) :
    ∀ s, BytesIn s →
      ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
        Aegis.IsAcronym.is_acronym words' s = ok r := by
  intro s hs
  by_cases hlenS : Slice.len words = Slice.len s
  · -- lengths of words and s agree: both calls run the loop at index 0
    -- the two loops agree by `is_acronym_loop_eq`
    have hs_len : words.val.length = s.val.length := by
      have h1 := Dev.IsAcronym.words_len_eq words
      have h2 : ((Slice.len s : Usize) : Nat) = s.val.length := Slice.len_val s
      have h3 := congrArg (fun x : Usize => (x : Nat)) hlenS
      rw [h1, h2] at h3
      exact h3
    have hloop :
        Aegis.IsAcronym.is_acronym_loop words s 0#usize =
          Aegis.IsAcronym.is_acronym_loop words' s 0#usize :=
      Dev.IsAcronym.is_acronym_loop_eq words words' s hlen hs_len
        (fun j hj => hagree j hj) (words.val.length) 0#usize
        (by simp) (by simp)
    -- both loops terminate and produce a common result `r`
    obtain ⟨r, hr⟩ := Dev.IsAcronym.is_acronym_loop_ok words s hs_len
      (words.val.length) 0#usize (by simp) (by simp)
    have hlen_eq : Slice.len words' = Slice.len words := by
      apply UScalar.val_eq_imp_iff.mpr
      show ((Slice.len words' : Usize) : Nat) = ((Slice.len words : Usize) : Nat)
      rw [Dev.IsAcronym.words_len_eq words', Dev.IsAcronym.words_len_eq words]
      exact hlen.symm
    have hlenS' : Slice.len words' = Slice.len s := hlen_eq.trans hlenS
    refine ⟨r, ?_, ?_⟩
    · rw [Dev.IsAcronym.is_acronym_eq]
      rw [if_neg (by simp [hlenS])]
      rw [hr]
    · rw [Dev.IsAcronym.is_acronym_eq]
      rw [if_neg (by simp [hlenS'])]
      rw [← hloop, hr]
  · -- lengths differ: both calls immediately return `false`
    have hlen_eq : Slice.len words' = Slice.len words := by
      apply UScalar.val_eq_imp_iff.mpr
      show ((Slice.len words' : Usize) : Nat) = ((Slice.len words : Usize) : Nat)
      rw [Dev.IsAcronym.words_len_eq words', Dev.IsAcronym.words_len_eq words]
      exact hlen.symm
    have hw : Aegis.IsAcronym.is_acronym words s = ok false := by
      rw [Dev.IsAcronym.is_acronym_eq]
      rw [if_pos (by simp [hlenS])]
    have hw' : Aegis.IsAcronym.is_acronym words' s = ok false := by
      have hlenS' : ¬ (Slice.len words' = Slice.len s) := fun h =>
        hlenS (hlen_eq ▸ h)
      rw [Dev.IsAcronym.is_acronym_eq]
      rw [if_pos (by simp [hlenS'])]
    exact ⟨false, hw, hw'⟩

theorem spec_7_neg :
    ¬ (∀ (words words' : Slice (alloc.vec.Vec Std.U8))
    (hw : WordsIn words) (hw' : WordsIn words')
    (hlen : words.val.length = words'.val.length)
    (hagree : ∀ i, i < words.val.length → firstByteAt? words i = firstByteAt? words' i), ∀ s, BytesIn s →
      ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
        Aegis.IsAcronym.is_acronym words' s = ok r) := by
  sorry

/-- The function returns a result r, and if r = true, then the call is_acronym(words ++ [w], s ++ [w[0]]) returns true, where w[0] is the first byte of w and words ++ [w] extends the word list by one word.
  Preconditions: Same as spec_1, and additionally w is a Vec U8 with 1 <= len(w) <= 10 whose bytes all lie in 97..122, and len(words) + 1 <= 100 and len(s) + 1 <= 100. -/
theorem spec_8 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s)
    (w : alloc.vec.Vec Std.U8)
    (hw1 : 1 ≤ w.val.length) (hw2 : w.val.length ≤ 10)
    (hwb : ∀ b, b ∈ w.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwl : words.val.length + 1 ≤ 100) (hsl : s.val.length + 1 ≤ 100)
    (hwu : (words.val ++ [w]).length ≤ Usize.max)
    (hsu : (s.val ++ [headByte w (by omega)]).length ≤ Usize.max) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true →
        Aegis.IsAcronym.is_acronym (snoc words w hwu)
          (snoc s (headByte w (by omega)) hsu) = ok true) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s)
    (w : alloc.vec.Vec Std.U8)
    (hw1 : 1 ≤ w.val.length) (hw2 : w.val.length ≤ 10)
    (hwb : ∀ b, b ∈ w.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwl : words.val.length + 1 ≤ 100) (hsl : s.val.length + 1 ≤ 100)
    (hwu : (words.val ++ [w]).length ≤ Usize.max)
    (hsu : (s.val ++ [headByte w (by omega)]).length ≤ Usize.max), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true →
        Aegis.IsAcronym.is_acronym (snoc words w hwu)
          (snoc s (headByte w (by omega)) hsu) = ok true)) := by
  sorry

/-- The function returns a result r, and if r = true, then the call is_acronym(words, s ++ [c]) returns false, where s ++ [c] is the byte string obtained by appending c to s.
  Preconditions: Same as spec_1, and additionally c is a byte with 97 <= c <= 122 and len(s) + 1 <= 100. -/
theorem spec_9 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s)
    (c : Std.U8) (hc1 : 97 ≤ c.val) (hc2 : c.val ≤ 122)
    (hsl : s.val.length + 1 ≤ 100)
    (hsu : (s.val ++ [c]).length ≤ Usize.max) :
    ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true → Aegis.IsAcronym.is_acronym words (snoc s c hsu) = ok false) := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s)
    (c : Std.U8) (hc1 : 97 ≤ c.val) (hc2 : c.val ≤ 122)
    (hsl : s.val.length + 1 ≤ 100)
    (hsu : (s.val ++ [c]).length ≤ Usize.max), ∃ r, Aegis.IsAcronym.is_acronym words s = ok r ∧
      (r = true → Aegis.IsAcronym.is_acronym words (snoc s c hsu) = ok false)) := by
  sorry

/-- If the call is_acronym(words ++ [w], t) returns true, then the call is_acronym(words, t[0:len(words)]) returns true, where t[0:len(words)] denotes the slice consisting of the first len(words) bytes of t (this slice is well-defined because a true result forces len(t) = len(words) + 1).
  Preconditions: words and t satisfy the preconditions, w is a Vec U8 with 1 <= len(w) <= 10 whose bytes all lie in 97..122, and len(words) + 1 <= 100. -/
theorem spec_10 (words : Slice (alloc.vec.Vec Std.U8)) (t : Slice Std.U8)
    (h : Pre words t)
    (w : alloc.vec.Vec Std.U8)
    (hw1 : 1 ≤ w.val.length) (hw2 : w.val.length ≤ 10)
    (hwb : ∀ b, b ∈ w.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwl : words.val.length + 1 ≤ 100)
    (hwu : (words.val ++ [w]).length ≤ Usize.max) :
    Aegis.IsAcronym.is_acronym (snoc words w hwu) t = ok true →
      Aegis.IsAcronym.is_acronym words (firstn t words.val.length) = ok true := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (t : Slice Std.U8)
    (h : Pre words t)
    (w : alloc.vec.Vec Std.U8)
    (hw1 : 1 ≤ w.val.length) (hw2 : w.val.length ≤ 10)
    (hwb : ∀ b, b ∈ w.val → 97 ≤ b.val ∧ b.val ≤ 122)
    (hwl : words.val.length + 1 ≤ 100)
    (hwu : (words.val ++ [w]).length ≤ Usize.max), Aegis.IsAcronym.is_acronym (snoc words w hwu) t = ok true →
      Aegis.IsAcronym.is_acronym words (firstn t words.val.length) = ok true) := by
  sorry

/-- If the call is_acronym(words, s) returns true, then for every j with 1 <= j <= len(words), the call is_acronym(words[0:j], s[0:j]) returns true, where words[0:j] is the slice of the first j words and s[0:j] is the slice of the first j bytes of s.
  Preconditions: Same as spec_1. -/
theorem spec_11 (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s) :
    Aegis.IsAcronym.is_acronym words s = ok true →
      ∀ j, 1 ≤ j → j ≤ words.val.length →
        Aegis.IsAcronym.is_acronym (firstn words j) (firstn s j) = ok true := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (h : Pre words s), Aegis.IsAcronym.is_acronym words s = ok true →
      ∀ j, 1 ≤ j → j ≤ words.val.length →
        Aegis.IsAcronym.is_acronym (firstn words j) (firstn s j) = ok true) := by
  sorry

end AegisSpec.IsAcronym
