import Aegis.IsAcronym.Code.Funs

/-
Proof of `spec_1` (check-if-a-string-is-an-acronym-of-words).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsAcronym.Characterization

/-!
# Characterization of `Aegis.IsAcronym.is_acronym`

Helper lemmas used to prove the specifications.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.IsAcronym

namespace Dev

/-- The value coercion of `Std.U8` is injective. -/
theorem u8_val_inj (a b : Std.U8) (h : a.val = b.val) : a = b := by
  cases a <;> cases b
  congr 1
  exact BitVec.toNat_eq.mpr h

/-- The value coercion of `Std.Usize` is injective. -/
theorem usize_val_inj (a b : Std.Usize) (h : a.val = b.val) : a = b := by
  cases a <;> cases b
  congr 1
  exact BitVec.toNat_eq.mpr h

def byteAt? (s : Slice Std.U8) (i : Nat) : Option Nat :=
  (s.val[i]?).map (fun b => b.val)

def firstByte? (w : alloc.vec.Vec Std.U8) : Option Nat :=
  (w.val.head?).map (fun b => b.val)

def firstByteAt? (words : Slice (alloc.vec.Vec Std.U8)) (i : Nat) : Option Nat :=
  (words.val[i]?).bind firstByte?

def loopCheck (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (i : Nat) : Prop :=
  ∀ j, i ≤ j → j < words.val.length → byteAt? s j = firstByteAt? words j

/-- `Slice.index_usize` returns the element when the index is in bounds. -/
theorem index_usize_eq_ok {α} (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val.get ⟨i.val, h⟩) := by
  unfold Slice.index_usize
  have hge : s[i]? = some (s.val.get ⟨i.val, h⟩) := by
    show s.val[i.val]? = some (s.val.get ⟨i.val, h⟩)
    rw [List.getElem?_eq_getElem h]
    rfl
  rw [hge]

/-- First byte of a vector via `alloc.vec.Vec.index` at index 0. -/
theorem vec_index_zero (w : alloc.vec.Vec Std.U8) (h : 0 < w.val.length) :
    (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w 0#usize) =
      ok (w.val.get ⟨0, h⟩) := by
  show (core.slice.index.SliceIndexUsizeSlice Std.U8).index 0#usize w.slice = _
  unfold core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
  show w.slice.index_usize 0#usize = _
  unfold Slice.index_usize
  have hsl : w.slice[0#usize]? = some (w.val.get ⟨0, h⟩) := by
    show w.slice.val[0]? = some (w.val.get ⟨0, h⟩)
    have hv : w.slice.val = w.val := by rfl
    rw [hv, List.getElem?_eq_getElem h]
    rfl
  rw [hsl]

/-- Adding one to a 32/64-bit Usize value, when the result stays below the modulus. -/
theorem add_one_val (x : Std.Usize) (h : x.val + 1 < 4294967296) :
    ∃ v : Std.Usize, (x + 1#usize : Result Std.Usize) = ok v ∧ v.val = x.val + 1 := by
  have hbits : Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  have h32 : (32 : ℕ) ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h' | h' <;> omega
  have hbound : x.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
    rw [hbits]
    calc x.val + 1 < 4294967296 := h
      _ ≤ 2 ^ 32 := by norm_num
      _ ≤ 2 ^ System.Platform.numBits := by
          exact Nat.pow_le_pow_right (by norm_num) h32
  have hb : decide (x.val + (1#usize).val < 2 ^ Std.UScalarTy.Usize.numBits) = true := by
    have h1 : (1#usize : Std.Usize).val = 1 := by decide
    rw [h1]; simpa using hbound
  refine ⟨⟨x.val + 1, hbound⟩, ?_, rfl⟩
  unfold HAdd.hAdd instHAddUScalarResult UScalar.add UScalar.tryMk UScalar.tryMkOpt
  simp only [UScalar.check_bounds]
  rw [dif_pos hb]
  rfl

/-- The body returns `cont u` (with `u.val = i.val + 1`) when the index is in bounds,
    the word is nonempty, and the first bytes agree. -/
theorem is_acronym_loop_body_cont (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Std.Usize) (hi : i.val < words.val.length)
    (hs : i.val < s.val.length)
    (hpos : 0 < (words.val.get ⟨i.val, hi⟩).val.length)
    (hiub : i.val + 1 < 4294967296)
    (hagree : (words.val.get ⟨i.val, hi⟩).val.get ⟨0, hpos⟩ = s.val.get ⟨i.val, hs⟩) :
    ∃ u : Std.Usize,
      Aegis.IsAcronym.is_acronym_loop.body words s i = ok (ControlFlow.cont u) ∧
        u.val = i.val + 1 := by
  unfold Aegis.IsAcronym.is_acronym_loop.body
  -- condition: i < words.len
  have hlt : i < Slice.len words := by
    show i.val < (Slice.len words).val
    simpa [Slice.len_val] using hi
  rw [if_pos hlt]
  -- word ← index_usize words i
  rw [index_usize_eq_ok words i hi]
  simp only [bind_ok]
  -- condition i2 = 0 : false
  have hi2 : ¬ ((words.val.get ⟨i.val, hi⟩).len = (0#usize : Std.Usize)) := by
    intro hc
    have hv : (words.val.get ⟨i.val, hi⟩).len.val = (0#usize : Std.Usize).val :=
      congrArg (fun z : Std.Usize => z.val) hc
    have hl : (words.val.get ⟨i.val, hi⟩).len.val = (words.val.get ⟨i.val, hi⟩).val.length := rfl
    have h0 : (0#usize : Std.Usize).val = 0 := by decide
    rw [hl, h0] at hv
    omega
  rw [if_neg hi2]
  -- i3 ← vec_index_zero
  rw [vec_index_zero _ hpos]
  -- i4 ← index_usize s i
  rw [index_usize_eq_ok s i hs]
  simp only [bind_ok]
  -- condition i3 != i4 : false since agree
  have hne : ¬ (((words.val.get ⟨i.val, hi⟩).val.get ⟨0, hpos⟩ != s.val.get ⟨i.val, hs⟩) = true) := by
    intro hc
    exact absurd hagree (by simpa using hc)
  rw [if_neg hne]
  -- i5 ← i + 1#
  obtain ⟨u, hu_val, hu_eq⟩ := add_one_val i hiub
  rw [show (i + 1#usize : Result Std.Usize) = ok u from hu_val]
  simp only [bind_ok]
  exact ⟨u, rfl, hu_eq⟩

/-- The body returns `done false` when the index is in bounds, the word is
    nonempty, but the first bytes disagree. -/
theorem is_acronym_loop_body_done (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Std.Usize) (hi : i.val < words.val.length)
    (hs : i.val < s.val.length)
    (hpos : 0 < (words.val.get ⟨i.val, hi⟩).val.length)
    (hdisagree : ¬ ((words.val.get ⟨i.val, hi⟩).val.get ⟨0, hpos⟩) = s.val.get ⟨i.val, hs⟩) :
    Aegis.IsAcronym.is_acronym_loop.body words s i = ok (ControlFlow.done false) := by
  unfold Aegis.IsAcronym.is_acronym_loop.body
  have hlt : i < Slice.len words := by
    show i.val < (Slice.len words).val
    simpa [Slice.len_val] using hi
  rw [if_pos hlt]
  rw [index_usize_eq_ok words i hi]
  simp only [bind_ok]
  have hi2 : ¬ ((words.val.get ⟨i.val, hi⟩).len = (0#usize : Std.Usize)) := by
    intro hc
    have hv : (words.val.get ⟨i.val, hi⟩).len.val = (0#usize : Std.Usize).val :=
      congrArg (fun z : Std.Usize => z.val) hc
    have hl : (words.val.get ⟨i.val, hi⟩).len.val = (words.val.get ⟨i.val, hi⟩).val.length := rfl
    have h0 : (0#usize : Std.Usize).val = 0 := by decide
    rw [hl, h0] at hv
    omega
  rw [if_neg hi2]
  rw [vec_index_zero _ hpos, index_usize_eq_ok s i hs]
  simp only [bind_ok]
  have hne : (((words.val.get ⟨i.val, hi⟩).val.get ⟨0, hpos⟩ != s.val.get ⟨i.val, hs⟩) = true) := by
    simpa using hdisagree
  rw [if_pos hne]

/-- The body returns `done true` when the index is out of bounds. -/
theorem is_acronym_loop_body_done_true (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (i : Std.Usize) (hi : ¬ i.val < words.val.length) :
    Aegis.IsAcronym.is_acronym_loop.body words s i = ok (ControlFlow.done true) := by
  unfold Aegis.IsAcronym.is_acronym_loop.body
  have hlt : ¬ (i < Slice.len words) := by
    show ¬ i.val < (Slice.len words).val
    simpa [Slice.len_val] using hi
  rw [if_neg hlt]

/-- Value of `byteAt?` when the index is in bounds. -/
theorem byteAt?_eq (s : Slice Std.U8) (i : Nat) (h : i < s.val.length) :
    byteAt? s i = some (s.val.get ⟨i, h⟩) := by
  unfold byteAt?
  have : s.val[i]? = some (s.val.get ⟨i, h⟩) := by
    rw [List.getElem?_eq_getElem h]; rfl
  rw [this]; rfl

/-- Value of `firstByteAt?` when the word index is in bounds and the word is
    nonempty. -/
theorem firstByteAt?_eq_nonempty (words : Slice (alloc.vec.Vec Std.U8)) (i : Nat)
    (hi : i < words.val.length) (hpos : 0 < (words.val.get ⟨i, hi⟩).val.length) :
    firstByteAt? words i = some ((words.val.get ⟨i, hi⟩).val.get ⟨0, hpos⟩) := by
  unfold firstByteAt? firstByte?
  have hw : words.val[i]? = some (words.val.get ⟨i, hi⟩) := by
    rw [List.getElem?_eq_getElem hi]; rfl
  rw [hw]
  -- head? of nonempty vec
  have hne : (words.val.get ⟨i, hi⟩).val ≠ [] := by
    intro hc; rw [hc] at hpos; simp at hpos
  have hh : (words.val.get ⟨i, hi⟩).val.head? = some ((words.val.get ⟨i, hi⟩).val.get ⟨0, hpos⟩) := by
    have h1 := List.head?_eq_some_head (l := (words.val.get ⟨i, hi⟩).val) hne
    rw [h1]
    congr 1
    rw [List.head_eq_getElem hne]
    rfl
  rw [Option.bind_some, hh]
  rfl

/-- Value of `firstByteAt?` when the word index is in bounds but the word is
    empty. -/
theorem firstByteAt?_eq_empty (words : Slice (alloc.vec.Vec Std.U8)) (i : Nat)
    (hi : i < words.val.length) (hempty : (words.val.get ⟨i, hi⟩).val.length = 0) :
    firstByteAt? words i = none := by
  unfold firstByteAt? firstByte?
  have hw : words.val[i]? = some (words.val.get ⟨i, hi⟩) := by
    rw [List.getElem?_eq_getElem hi]; rfl
  rw [hw]
  have hh : (words.val.get ⟨i, hi⟩).val.head? = none := by
    have hl : (words.val.get ⟨i, hi⟩).val = [] := List.length_eq_zero_iff.mp hempty
    rw [hl]; rfl
  rw [Option.bind_some, hh]
  rfl

/-- `loopCheck` at `i` (with `i < words.val.length`) splits off the first index. -/
theorem loopCheck_succ (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (i : Nat)
    (hi : i < words.val.length) :
    loopCheck words s i ↔ (byteAt? s i = firstByteAt? words i ∧ loopCheck words s (i + 1)) := by
  unfold loopCheck
  constructor
  · intro h
    refine ⟨h i (le_refl i) hi, ?_⟩
    intro j hij hjn
    exact h j (by omega) hjn
  · intro ⟨h0, h⟩
    intro j hij hjn
    rcases Nat.lt_or_ge i j with hlt | hge
    · exact h j (by omega) hjn
    · have : j = i := by omega
      rw [this]; exact h0

/-- One unfolding step of the acronym loop. -/
theorem loop_step (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8) (i : Std.Usize) :
    Aegis.IsAcronym.is_acronym_loop words s i =
      (Aegis.IsAcronym.is_acronym_loop.body words s i) >>= fun r =>
        match r with
        | ControlFlow.cont u => Aeneas.Std.loop (fun i1 => Aegis.IsAcronym.is_acronym_loop.body words s i1) u
        | ControlFlow.done b => ok b := by
  conv_lhs => rw [show Aegis.IsAcronym.is_acronym_loop words s i
      = Aeneas.Std.loop (fun i1 => Aegis.IsAcronym.is_acronym_loop.body words s i1) i from rfl]
  rw [Aeneas.Std.loop.eq_1]
  congr 1
  funext r
  cases r <;> rfl

/-- Characterization of the loop result by strong induction on `n - i.val`,
    where `n = words.val.length`.  When `i.val < n`, the loop terminates with
    `ok true` iff all indices `j` with `i.val ≤ j < n` satisfy the initial
    condition, i.e. `loopCheck words s i.val`. -/
theorem loop_spec (words : Slice (alloc.vec.Vec Std.U8)) (s : Slice Std.U8)
    (hlen : words.val.length ≤ 100) (n : Nat) (hn : n = words.val.length)
    (hs : s.val.length = words.val.length) :
    ∀ (m : Nat) (i : Std.Usize), n - i.val ≤ m → i.val ≤ n →
      (∃ b : Bool, Aegis.IsAcronym.is_acronym_loop words s i = ok b ∧
        (b = true ↔ loopCheck words s i.val)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro i hin hmn
    rcases eq_or_lt_of_le hmn with heq | hlt
    · -- index equals length: loop terminates with `done true`.
      have hiword : ¬ i.val < words.val.length := by omega
      have hbody : Aegis.IsAcronym.is_acronym_loop.body words s i
          = ok (ControlFlow.done true) :=
        is_acronym_loop_body_done_true words s i hiword
      refine ⟨true, ?_, ?_⟩
      · rw [loop_step, hbody]; exact bind_ok _ _
      · constructor
        · intro _; exact fun j _ hjn => absurd (by omega : j < words.val.length) (by omega)
        · intro _; rfl
    · -- index strictly below length: unfold one step.
      have hilt : i.val < words.val.length := by omega
      have hsilt : i.val < s.val.length := by rw [hs]; exact hilt
      have hiword : i < Slice.len words := by
        show i.val < (Slice.len words).val; simpa [Slice.len_val] using hilt
      have hiub : i.val + 1 < 4294967296 := by
        have hlt100 : i.val < 100 := lt_of_lt_of_le hilt hlen
        omega
      -- measure for the recursive call
      have hm' : n - (i.val + 1) < m := by
        have h1 : n - (i.val + 1) < n - i.val := by omega
        omega
      -- the next index
      have hub : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have hbits : Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl
        have h32 : (32 : ℕ) ≤ System.Platform.numBits := by
          rcases System.Platform.numBits_eq with h' | h' <;> omega
        have hlt100 : i.val < 100 := lt_of_lt_of_le hilt hlen
        calc i.val + 1 < 4294967296 := by omega
          _ ≤ 2 ^ 32 := by norm_num
          _ ≤ 2 ^ Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32
      set i' : Std.Usize := ⟨i.val + 1, hub⟩ with hi'
      have hi'val : i'.val = i.val + 1 := rfl
      have hi'le : i'.val ≤ n := by rw [hi'val]; omega
      have hrec := IH (n - (i.val + 1)) hm' i' (le_refl _) hi'le
      obtain ⟨b, hloop, hbiff⟩ := hrec
      by_cases hpos : 0 < (words.val.get ⟨i.val, hiword⟩).val.length
      · -- word nonempty
        by_cases hagree :
            (words.val.get ⟨i.val, hiword⟩).val.get ⟨0, hpos⟩ = s.val.get ⟨i.val, hsilt⟩
        · -- bytes agree: recurse
          obtain ⟨u, hu_eq, hu_val⟩ :=
            is_acronym_loop_body_cont words s i hiword hsilt hpos hiub hagree
          have huiu : u = i' := by
            have hv : u.val = i'.val := by rw [hu_val, hi'val]
            obtain ⟨zv, hzv⟩ := u
            obtain ⟨zi, hzi⟩ := i'
            subst hv; rfl
          have hstep : Aegis.IsAcronym.is_acronym_loop words s i
              = Aeneas.Std.loop (fun i1 => Aegis.IsAcronym.is_acronym_loop.body words s i1) u := by
            rw [loop_step, hu_eq]; exact bind_ok _ _
          rw [huiu] at hstep
          have hloop_eq : Aegis.IsAcronym.is_acronym_loop words s i = ok b := by
            rw [hstep]; exact hloop
          refine ⟨b, hloop_eq, ?_⟩
          have hsucc := loopCheck_succ words s i.val hiword
          have hfirst : byteAt? s i.val = firstByteAt? words i.val := by
            rw [byteAt?_eq s i.val hsilt, firstByteAt?_eq_nonempty words i.val hiword hpos]
            exact congrArg (fun (b : Std.U8) => (some b.val : Option Nat)) hagree.symm
          -- loopCheck i ↔ loopCheck (i+1) since first byte matches
          have hmid : loopCheck words s i.val ↔ loopCheck words s (i.val + 1) := by
            rw [hsucc]; exact ⟨fun h => h.2, fun h => ⟨hfirst, h⟩⟩
          -- b = true ↔ loopCheck (i+1)
          have hb1 : b = true ↔ loopCheck words s (i.val + 1) := by
            rw [← hi'val]; exact hbiff
          exact hb1.trans hmid.symm
        · -- bytes disagree: terminates with `done false`
          have hbody := is_acronym_loop_body_done words s i hiword hsilt hpos hagree
          have heqloop : Aegis.IsAcronym.is_acronym_loop words s i = ok false := by
            rw [loop_step, hbody]; exact bind_ok _ _
          rw [heqloop]
          refine ⟨false, rfl, ?_⟩
          have hsucc := loopCheck_succ words s i.val hiword
          have hfirst : byteAt? s i.val ≠ firstByteAt? words i.val := by
            rw [byteAt?_eq s i.val hsilt, firstByteAt?_eq_nonempty words i.val hiword hpos]
            intro hc
            have hval := Option.some.inj hc
            apply hagree
            exact u8_val_inj _ _ hval.symm
          rw [hsucc]
          constructor
          · intro hc; exact absurd hc (by simp)
          · intro hc; exact absurd hc.1 hfirst
      · -- word empty: terminates with `done false`
        have hempty : (words.val.get ⟨i.val, hiword⟩).val.length = 0 := by omega
        have hbody : Aegis.IsAcronym.is_acronym_loop.body words s i
            = ok (ControlFlow.done false) := by
          unfold Aegis.IsAcronym.is_acronym_loop.body
          rw [if_pos hiword]
          rw [index_usize_eq_ok words i hiword]
          simp only [bind_ok]
          have hi2 : ((words.val.get ⟨i.val, hiword⟩).len = (0#usize : Std.Usize)) := by
            apply usize_val_inj
            have hv : (words.val.get ⟨i.val, hiword⟩).len.val
                = (words.val.get ⟨i.val, hiword⟩).val.length := rfl
            have h0 : (0#usize : Std.Usize).val = 0 := by decide
            rw [hv, h0, hempty]
          rw [if_pos hi2]
        have heqloop : Aegis.IsAcronym.is_acronym_loop words s i = ok false := by
          rw [loop_step, hbody]; exact bind_ok _ _
        rw [heqloop]
        refine ⟨false, rfl, ?_⟩
        have hsucc := loopCheck_succ words s i.val hiword
        have hfirst : byteAt? s i.val ≠ firstByteAt? words i.val := by
          rw [byteAt?_eq s i.val hsilt, firstByteAt?_eq_empty words i.val hiword hempty]
          intro hc
          exact absurd hc (by simp)
        rw [hsucc]
        constructor
        · intro hc; exact absurd hc (by simp)
        · intro hc; exact absurd hc.1 hfirst

end Dev

end AegisSpec.IsAcronym

end -- Aegis.IsAcronym.Characterization

/-!
# Specifications of `Aegis.IsAcronym.is_acronym`

LeetCode problem `check-if-a-string-is-an-acronym-of-words`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.IsAcronym

-- probe: list getElem for Usize
example (l : List U8) (i : Std.Usize) :
    l[i]? = l[i.val]? := by
  rfl

#check @Aeneas.Std.alloc.vec.Vec.len
example (w : alloc.vec.Vec Std.U8) : alloc.vec.Vec.len w = w.val.length := by
  rfl

-- probe: vec index at 0
example (w : alloc.vec.Vec Std.U8) (h : 0 < w.val.length) :
    (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w 0#usize) =
      ok (w.val.get ⟨0, h⟩) := by
  sorry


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
  obtain ⟨_, hwub, _, _⟩ := h.1
  by_cases hlen : words.val.length = s.val.length
  · -- lengths equal: run the loop from index 0
    have hlenEq : Slice.len words = Slice.len s := by
      apply Dev.usize_val_inj
      show words.val.length = s.val.length
      exact hlen
    have hcond : ¬ ((Slice.len words != Slice.len s) = true) := by
      rw [hlenEq]; simp
    have hloop : Aegis.IsAcronym.is_acronym words s
        = Aegis.IsAcronym.is_acronym_loop words s 0#usize := by
      unfold Aegis.IsAcronym.is_acronym
      rw [if_neg hcond]
    -- loopCheck at 0 ↔ initialsMatch
    have hcheck : Dev.loopCheck words s 0 ↔ initialsMatch words s := by
      unfold Dev.loopCheck initialsMatch
      constructor
      · intro hlt i hi; exact hlt i (by omega) hi
      · intro hlt j hj hjn; exact hlt j hjn
    -- apply the characterization with n = words.val.length, m = words.val.length
    have hspec := Dev.loop_spec words s hwub words.val.length rfl hlen.symm
      words.val.length 0#usize (by simp) (by simp)
    obtain ⟨b, hb_eq, hb_iff⟩ := hspec
    have hzero : (0#usize : Std.Usize).val = 0 := by decide
    refine ⟨b, ?_, ?_⟩
    · rw [hloop]; exact hb_eq
    · rw [hb_iff, hzero, hcheck]
      constructor
      · intro h; exact ⟨hlen.symm, h⟩
      · intro h; exact h.2
  · -- lengths differ: result is `false`
    have hne' : Slice.len words ≠ Slice.len s := by
      intro hc
      apply hlen
      exact congrArg (fun z : Std.Usize => z.val) hc
    have hcondt : ((Slice.len words != Slice.len s) = true) := by
      simp [hne']
    have hfalse : Aegis.IsAcronym.is_acronym words s = ok false := by
      unfold Aegis.IsAcronym.is_acronym
      rw [if_pos hcondt]
    refine ⟨false, hfalse, ?_⟩
    constructor
    · intro hc; exact absurd hc (by simp)
    · intro hc; exact absurd hc.1.symm hlen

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
  sorry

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
