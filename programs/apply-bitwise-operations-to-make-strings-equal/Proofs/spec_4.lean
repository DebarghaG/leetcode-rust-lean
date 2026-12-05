import Aegis.MakeStringsEqual.Code.Funs

/-
Proof of `spec_4` (apply-bitwise-operations-to-make-strings-equal).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MakeStringsEqual.Loop

/-!
Helper lemmas about `make_strings_equal_loop0` and `make_strings_equal_loop1`:
one unfolding step, the value of the increment operation, and a
characterization of the loop value as a decidable "has a one" predicate.
-/

open Aeneas.Std Aegis.MakeStringsEqual

namespace Aegis.MakeStringsEqual

/-- One unfolding step of loop 0. -/
theorem make_strings_equal_loop0.step
    (s : Slice U8) (b : Bool) (i : Usize) :
    make_strings_equal_loop0 s b i =
      (do let r ← make_strings_equal_loop0.body s b i
          match r with
            | ControlFlow.cont x => make_strings_equal_loop0 s x.1 x.2
            | ControlFlow.done x => Result.ok x) := by
  rw [make_strings_equal_loop0.eq_def]
  unfold Aeneas.Std.loop
  congr 1
  funext r
  cases r with
  | cont x => dsimp only; rw [← make_strings_equal_loop0.eq_def]
  | done x => rfl

/-- In-bounds slice indexing returns the list element. -/
theorem slice_index_usize_eq_of_lt
    (s : Slice U8) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = Result.ok (s.val[i.val]) := by
  unfold Aeneas.Std.Slice.index_usize
  have hsl : s[i]? = s.val[i.val]? := rfl
  rw [hsl, List.getElem?_eq_getElem h]

/-- Value of the monadic increment `i + 1`. -/
theorem usize_add_one_eq
    (i : Usize)
    (h : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Usize) = Result.ok ⟨i.val + 1, by omega⟩ := by
  show Aeneas.Std.UScalar.tryMk _ (i.val + 1) = _
  unfold Aeneas.Std.UScalar.tryMk
  show Result.ofOption (Aeneas.Std.UScalar.tryMkOpt _ (i.val + 1)) _ = _
  unfold Aeneas.Std.UScalar.tryMkOpt
  rw [dif_pos]
  · show Result.ofOption (some _) _ = _
    rfl
  · unfold Aeneas.Std.UScalar.check_bounds
    simpa using h

/-- Value of the loop body when the index is in bounds. -/
theorem make_strings_equal_loop0.body_eq
    (s : Slice U8) (b : Bool) (i : Usize)
    (h : i.val < s.val.length)
    (hb : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    make_strings_equal_loop0.body s b i =
      Result.ok (ControlFlow.cont
        (if (s.val[i.val] = 49#u8) then true else b,
         (⟨i.val + 1, by omega⟩ : Usize))) := by
  unfold make_strings_equal_loop0.body
  simp only []
  have hlt : i < s.len := by
    show i.val < s.len.val
    rw [Slice.len_val]; exact h
  rw [if_pos hlt]
  rw [slice_index_usize_eq_of_lt s i h]
  rw [usize_add_one_eq i hb]
  show (Result.ok (s.val[i.val]) : Aeneas.Std.Result U8) >>= (fun i2 =>
    (if i2 = 49#u8 then Result.ok true else Result.ok b) >>= (fun s_has_one1 =>
      (Result.ok (⟨i.val + 1, hb⟩ : Usize)) >>= (fun i3 =>
        Result.ok (ControlFlow.cont (s_has_one1, i3))))) = _
  rw [bind_tc_ok]
  split
  · rw [bind_tc_ok, bind_tc_ok, if_pos ‹_›]
  · rw [bind_tc_ok, bind_tc_ok, if_neg ‹_›]

/-- "There is a `49` in `s.val` at some index `j` with `i ≤ j < len`."
We use `getElem?` so that no explicit bounds proof is needed inside the
existential, and the predicate is decidable because it is bounded by `len`. -/
def hasOneRange (s : Slice U8) (i : Nat) : Prop :=
  ∃ j < s.val.length, i ≤ j ∧ s.val[j]? = some 49#u8

instance (s : Slice U8) (i : Nat) : Decidable (hasOneRange s i) := by
  unfold hasOneRange
  infer_instance

/-- Value of the loop body when the index is out of bounds. -/
theorem make_strings_equal_loop0.body_eq_nat
    (s : Slice U8) (b : Bool) (i : Usize)
    (h : ¬ i.val < s.val.length) :
    make_strings_equal_loop0.body s b i = Result.ok (ControlFlow.done b) := by
  unfold make_strings_equal_loop0.body
  simp only []
  have hlt : ¬ i < s.len := by
    intro hc
    apply h
    show i.val < s.len.val
    rw [Slice.len_val]; exact hc
  rw [if_neg hlt]

/-- Characterization of loop 0 as a decidable "has a one in range `[i, len)`" predicate. -/
theorem make_strings_equal_loop0.char
    (s : Slice U8)
    (hlenb : s.val.length + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    ∀ (k : Nat) (i : Usize) (b : Bool),
      s.val.length - i.val = k →
      i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits →
      make_strings_equal_loop0 s b i =
        Result.ok (b || decide (hasOneRange s i.val)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro i b hlen hb
    rcases Nat.lt_or_ge i.val s.val.length with hin | hout
    · -- in range: unfold one step
      have hbnd : i.val + 1 < s.val.length + 1 := by omega
      rw [make_strings_equal_loop0.step, make_strings_equal_loop0.body_eq s b i hin hb]
      -- the match on cont reduces
      show (Result.ok (ControlFlow.cont _) : Aeneas.Std.Result _) >>= _ = _
      rw [bind_tc_ok]
      dsimp only
      -- recurse on index i+1
      have hstep : s.val.length - (i.val + 1) < k := by omega
      have hbnd2 : (i.val + 1) + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by omega
      have hrec := IH (s.val.length - (i.val + 1)) hstep (⟨i.val + 1, by omega⟩ : Usize)
        (if s.val[i.val] = 49#u8 then true else b) rfl hbnd2
      rw [hrec]
      -- simplify the index increment Usize value
      have hval : (⟨i.val + 1, by omega⟩ : Usize).val = i.val + 1 := rfl
      simp only [hval]
      -- equivalence splitting the range predicate at index `i`
      have hsplit : hasOneRange s i.val ↔
          (s.val[i.val]? = some 49#u8 ∨ hasOneRange s (i.val + 1)) := by
        constructor
        · rintro ⟨j, hjlen, hji, hjval⟩
          rcases Nat.lt_or_ge i.val j with hlt | hge
          · right
            exact ⟨j, hjlen, by omega, hjval⟩
          · left
            have : j = i.val := by omega
            subst this
            exact hjval
        · rintro (hval | ⟨j, hjlen, hji, hjval⟩)
          · exact ⟨i.val, hin, le_refl _, hval⟩
          · exact ⟨j, hjlen, by omega, hjval⟩
      -- relate the byte-equality condition with the `getElem?` condition
      have hiff : (s.val[i.val] = 49#u8) ↔ (s.val[i.val]? = some 49#u8) := by
        rw [List.getElem?_eq_getElem hin]; simp
      -- finish by bool algebra
      congr 1
      by_cases hc : s.val[i.val] = 49#u8
      · -- a one is present at index i
        have hA : s.val[i.val]? = some 49#u8 := by
          rw [List.getElem?_eq_getElem hin, hc]
        have hpres : hasOneRange s i.val := hsplit.mpr (Or.inl hA)
        rw [if_pos hc, decide_eq_true_iff.mpr hpres]
        simp
      · -- no one at index i; both sides reduce to `b || decide B`
        have hA : ¬ (s.val[i.val]? = some 49#u8) := by
          rw [List.getElem?_eq_getElem hin]
          intro hcontra
          exact hc (by simpa using congrArg id hcontra)
        -- rewrite the right-hand decide using the split equivalence, then simplify
        have hprop : hasOneRange s i.val = hasOneRange s (i.val + 1) := by
          apply propext
          rw [hsplit]
          constructor
          · intro h; rcases h with h | h
            · exact absurd h hA
            · exact h
          · intro h; exact Or.inr h
        have hrw : decide (hasOneRange s i.val) = decide (hasOneRange s (i.val + 1)) := by
          congr 1
        rw [if_neg hc, hrw]
    · -- out of range: loop terminates immediately
      rw [make_strings_equal_loop0.step, make_strings_equal_loop0.body_eq_nat s b i (not_lt.mpr hout)]
      have hfalse : ¬ hasOneRange s i.val := by
        rintro ⟨j, hjlen, hji, _⟩
        omega
      rw [decide_eq_false_iff_not.mpr hfalse]
      show (Result.ok (ControlFlow.done b) : Aeneas.Std.Result _) >>= _ = _
      rw [bind_tc_ok]
      dsimp only
      rw [Bool.or_false]

/-! ### Loop 1 copies -/

/-- One unfolding step of loop 1. -/
theorem make_strings_equal_loop1.step
    (s : Slice U8) (b : Bool) (i : Usize) :
    make_strings_equal_loop1 s b i =
      (do let r ← make_strings_equal_loop1.body s b i
          match r with
            | ControlFlow.cont x => make_strings_equal_loop1 s x.1 x.2
            | ControlFlow.done x => Result.ok x) := by
  rw [make_strings_equal_loop1.eq_def]
  unfold Aeneas.Std.loop
  congr 1
  funext r
  cases r with
  | cont x => dsimp only; rw [← make_strings_equal_loop1.eq_def]
  | done x => rfl

/-- Value of the loop body when the index is in bounds. -/
theorem make_strings_equal_loop1.body_eq
    (s : Slice U8) (b : Bool) (i : Usize)
    (h : i.val < s.val.length)
    (hb : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    make_strings_equal_loop1.body s b i =
      Result.ok (ControlFlow.cont
        (if (s.val[i.val] = 49#u8) then true else b,
         (⟨i.val + 1, by omega⟩ : Usize))) := by
  unfold make_strings_equal_loop1.body
  simp only []
  have hlt : i < s.len := by
    show i.val < s.len.val
    rw [Slice.len_val]; exact h
  rw [if_pos hlt]
  rw [slice_index_usize_eq_of_lt s i h]
  rw [usize_add_one_eq i hb]
  show (Result.ok (s.val[i.val]) : Aeneas.Std.Result U8) >>= (fun i2 =>
    (if i2 = 49#u8 then Result.ok true else Result.ok b) >>= (fun s_has_one1 =>
      (Result.ok (⟨i.val + 1, hb⟩ : Usize)) >>= (fun i3 =>
        Result.ok (ControlFlow.cont (s_has_one1, i3))))) = _
  rw [bind_tc_ok]
  split
  · rw [bind_tc_ok, bind_tc_ok, if_pos ‹_›]
  · rw [bind_tc_ok, bind_tc_ok, if_neg ‹_›]

/-- Value of the loop body when the index is out of bounds. -/
theorem make_strings_equal_loop1.body_eq_nat
    (s : Slice U8) (b : Bool) (i : Usize)
    (h : ¬ i.val < s.val.length) :
    make_strings_equal_loop1.body s b i = Result.ok (ControlFlow.done b) := by
  unfold make_strings_equal_loop1.body
  simp only []
  have hlt : ¬ i < s.len := by
    intro hc
    apply h
    show i.val < s.len.val
    rw [Slice.len_val]; exact hc
  rw [if_neg hlt]

/-- Characterization of loop 1 as a decidable "has a one in range `[i, len)`" predicate. -/
theorem make_strings_equal_loop1.char
    (s : Slice U8)
    (hlenb : s.val.length + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    ∀ (k : Nat) (i : Usize) (b : Bool),
      s.val.length - i.val = k →
      i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits →
      make_strings_equal_loop1 s b i =
        Result.ok (b || decide (hasOneRange s i.val)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro i b hlen hb
    rcases Nat.lt_or_ge i.val s.val.length with hin | hout
    · have hbnd : i.val + 1 < s.val.length + 1 := by omega
      rw [make_strings_equal_loop1.step, make_strings_equal_loop1.body_eq s b i hin hb]
      show (Result.ok (ControlFlow.cont _) : Aeneas.Std.Result _) >>= _ = _
      rw [bind_tc_ok]
      dsimp only
      have hstep : s.val.length - (i.val + 1) < k := by omega
      have hbnd2 : (i.val + 1) + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by omega
      have hrec := IH (s.val.length - (i.val + 1)) hstep (⟨i.val + 1, by omega⟩ : Usize)
        (if s.val[i.val] = 49#u8 then true else b) rfl hbnd2
      rw [hrec]
      have hval : (⟨i.val + 1, by omega⟩ : Usize).val = i.val + 1 := rfl
      simp only [hval]
      have hsplit : hasOneRange s i.val ↔
          (s.val[i.val]? = some 49#u8 ∨ hasOneRange s (i.val + 1)) := by
        constructor
        · rintro ⟨j, hjlen, hji, hjval⟩
          rcases Nat.lt_or_ge i.val j with hlt | hge
          · right
            exact ⟨j, hjlen, by omega, hjval⟩
          · left
            have : j = i.val := by omega
            subst this
            exact hjval
        · rintro (hval | ⟨j, hjlen, hji, hjval⟩)
          · exact ⟨i.val, hin, le_refl _, hval⟩
          · exact ⟨j, hjlen, by omega, hjval⟩
      have hiff : (s.val[i.val] = 49#u8) ↔ (s.val[i.val]? = some 49#u8) := by
        rw [List.getElem?_eq_getElem hin]; simp
      congr 1
      by_cases hc : s.val[i.val] = 49#u8
      · have hA : s.val[i.val]? = some 49#u8 := by
          rw [List.getElem?_eq_getElem hin, hc]
        have hpres : hasOneRange s i.val := hsplit.mpr (Or.inl hA)
        rw [if_pos hc, decide_eq_true_iff.mpr hpres]
        simp
      · have hA : ¬ (s.val[i.val]? = some 49#u8) := by
          rw [List.getElem?_eq_getElem hin]
          intro hcontra
          exact hc (by simpa using congrArg id hcontra)
        have hprop : hasOneRange s i.val = hasOneRange s (i.val + 1) := by
          apply propext
          rw [hsplit]
          constructor
          · intro h; rcases h with h | h
            · exact absurd h hA
            · exact h
          · intro h; exact Or.inr h
        have hrw : decide (hasOneRange s i.val) = decide (hasOneRange s (i.val + 1)) := by
          congr 1
        rw [if_neg hc, hrw]
    · rw [make_strings_equal_loop1.step, make_strings_equal_loop1.body_eq_nat s b i (not_lt.mpr hout)]
      have hfalse : ¬ hasOneRange s i.val := by
        rintro ⟨j, hjlen, hji, _⟩
        omega
      rw [decide_eq_false_iff_not.mpr hfalse]
      show (Result.ok (ControlFlow.done b) : Aeneas.Std.Result _) >>= _ = _
      rw [bind_tc_ok]
      dsimp only
      rw [Bool.or_false]

/-- `2 ≤ 2 ^ numBits`, hence `1 < 2 ^ numBits`. -/
theorem two_le_pow_numBits :
    2 ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
  have h : (1 : ℕ) ≤ Aeneas.Std.UScalarTy.Usize.numBits := by
    have h32 : (32 : ℕ) ≤ Aeneas.Std.UScalarTy.Usize.numBits := by
      show (32 : ℕ) ≤ System.Platform.numBits
      exact System.Platform.le_numBits
    omega
  calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h

/-- `make_strings_equal_loop0` started at `0` returns the decision of `hasOneRange s 0`. -/
theorem make_strings_equal_loop0.char_start
    (s : Slice U8)
    (hlenb : s.val.length + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    make_strings_equal_loop0 s false 0#usize =
      Result.ok (decide (hasOneRange s 0)) := by
  have hb : (0#usize : Usize).val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have h0 : (0#usize : Usize).val = 0 := rfl
    have := two_le_pow_numBits
    omega
  have := make_strings_equal_loop0.char s hlenb s.val.length (0#usize) false
    (by show s.val.length - (0#usize : Usize).val = s.val.length; rfl) hb
  simpa using this

/-- `make_strings_equal_loop1` started at `0` returns the decision of `hasOneRange s 0`. -/
theorem make_strings_equal_loop1.char_start
    (s : Slice U8)
    (hlenb : s.val.length + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    make_strings_equal_loop1 s false 0#usize =
      Result.ok (decide (hasOneRange s 0)) := by
  have hb : (0#usize : Usize).val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have h0 : (0#usize : Usize).val = 0 := rfl
    have := two_le_pow_numBits
    omega
  have := make_strings_equal_loop1.char s hlenb s.val.length (0#usize) false
    (by show s.val.length - (0#usize : Usize).val = s.val.length; rfl) hb
  simpa using this

/-- `make_strings_equal` returns the decision of whether both strings have a one. -/
theorem make_strings_equal_eq
    (s target : Slice U8)
    (hsl : s.val.length + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits)
    (htl : target.val.length + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    ∃ r : Bool, make_strings_equal s target = Result.ok r ∧
      (r = true ↔ (hasOneRange s 0 ↔ hasOneRange target 0)) := by
  unfold make_strings_equal
  rw [make_strings_equal_loop0.char_start s hsl,
      make_strings_equal_loop1.char_start target htl]
  refine ⟨decide (hasOneRange s 0) = decide (hasOneRange target 0), ?_, ?_⟩
  · show (Result.ok (decide (hasOneRange s 0)) : Aeneas.Std.Result Bool) >>= _ = _
    rw [bind_tc_ok]
    show (Result.ok (decide (hasOneRange target 0)) : Aeneas.Std.Result Bool) >>= _ = _
    rw [bind_tc_ok]
  · by_cases ha : hasOneRange s 0 <;> by_cases hb : hasOneRange target 0 <;>
      simp [ha, hb]

end Aegis.MakeStringsEqual

end -- Aegis.MakeStringsEqual.Loop

/-!
# Specifications of `Aegis.MakeStringsEqual.make_strings_equal`

LeetCode problem `apply-bitwise-operations-to-make-strings-equal`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.MakeStringsEqual

namespace AegisSpec.MakeStringsEqual

def byteValAt (l : List Std.U8) (i : Nat) : Option Nat := (l[i]?).map (fun b => b.val)

def atOne (l : List Std.U8) (i : Nat) : Prop := byteValAt l i = some 49

def atZero (l : List Std.U8) (i : Nat) : Prop := byteValAt l i = some 48

def hasOneList (l : List Std.U8) : Prop := ∃ i : Nat, i < l.length ∧ atOne l i

instance (l : List Std.U8) : Decidable (hasOneList l) := by
  unfold hasOneList atOne byteValAt
  infer_instance

def isBinaryList (l : List Std.U8) : Prop := ∀ b ∈ l, b.val = 48 ∨ b.val = 49

def isAllZeroList (l : List Std.U8) : Prop := ∀ b ∈ l, b.val = 48

/-- `2 ≤ 2 ^ numBits`, hence `1 < 2 ^ numBits`. -/
theorem two_le_pow_numBits' :
    2 ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
  have h : (1 : ℕ) ≤ Aeneas.Std.UScalarTy.Usize.numBits := by
    have h32 : (32 : ℕ) ≤ Aeneas.Std.UScalarTy.Usize.numBits := by
      show (32 : ℕ) ≤ System.Platform.numBits
      exact System.Platform.le_numBits
    omega
  calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h

/-- The range-based "has a one" predicate at index `0` matches the list-based one. -/
theorem hasOneRange_iff_hasOneList (s : Slice Std.U8) :
    Aegis.MakeStringsEqual.hasOneRange s 0 ↔ hasOneList s.val := by
  unfold Aegis.MakeStringsEqual.hasOneRange hasOneList atOne byteValAt
  constructor
  · rintro ⟨j, hjlen, _, hjval⟩
    refine ⟨j, hjlen, ?_⟩
    show (s.val[j]?).map (fun b => b.val) = some 49
    rw [hjval]
    rfl
  · rintro ⟨i, hilen, hval⟩
    refine ⟨i, hilen, Nat.zero_le _, ?_⟩
    -- `hval : (s.val[i]?).map (·.val) = some 49`
    show s.val[i]? = some 49#u8
    cases hv : s.val[i]? with
    | none => rw [hv] at hval; simp at hval
    | some b =>
      rw [hv] at hval
      simp only [Option.map_some] at hval
      have hb : b.val = (49#u8 : U8).val := Option.some.inj hval
      exact congrArg some (UScalar.val_eq_imp_iff.mpr hb)

/-- Any length bounded by `100000` satisfies the in-bounds requirement for the loops. -/
theorem length_bounds_numBits (len : ℕ) (hlen : len ≤ 100000) :
    len + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
  have h : (32 : ℕ) ≤ Aeneas.Std.UScalarTy.Usize.numBits := by
    show (32 : ℕ) ≤ System.Platform.numBits
    exact System.Platform.le_numBits
  calc len + 1 ≤ 100001 := by omega
    _ < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h

def stepChain (u v : List Std.U8) : Prop :=
  ∃ i j : Nat, i < u.length ∧ j < u.length ∧ i ≠ j ∧ v.length = u.length ∧
    (atOne v i ↔ (atOne u i ∨ atOne u j)) ∧
    (atOne v j ↔ Xor (atOne u i) (atOne u j)) ∧
    (∀ m : Nat, m < u.length → m ≠ i → m ≠ j → byteValAt v m = byteValAt u m)

def reachable (s target : Slice Std.U8) : Prop :=
  ∃ (k : Nat) (u : Nat → List Std.U8),
    u 0 = s.val ∧ u k = target.val ∧
    (∀ t : Nat, t ≤ k → (u t).length = s.val.length ∧ isBinaryList (u t)) ∧
    (∀ t : Nat, t < k → stepChain (u t) (u (t + 1)))

/-- make_strings_equal returns a result r and does not fail. The Boolean r is true if and only if the following two propositions have the same truth value: (A) there exists an index i with 0 <= i < n such that s[i] = 49; (B) there exists an index j with 0 <= j < n such that target[j] = 49. Equivalently, r is true exactly when either both s and target contain at least one '1', or both consist entirely of '0's.
  Preconditions: Let n = len(s). The inputs satisfy n = len(target), 2 <= n <= 100000, and for every i with 0 <= i < n, s[i] is either 48 (ASCII '0') or 49 (ASCII '1'), and target[i] is either 48 or 49. -/
theorem spec_1
    {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val) :
    ∃ r : Bool, make_strings_equal s target = ok r ∧
      (r = true ↔ (hasOneList s.val ↔ hasOneList target.val)) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val), ∃ r : Bool, make_strings_equal s target = ok r ∧
      (r = true ↔ (hasOneList s.val ↔ hasOneList target.val))) := by
  sorry

/-- For every pair of inputs satisfying the preconditions, make_strings_equal returns some Boolean value r; it does not fail, panic, overflow, or access an index outside 0 <= i < n.
  Preconditions: Let n = len(s). The inputs satisfy n = len(target), 2 <= n <= 100000, and all entries of s and target are either 48 or 49. -/
theorem spec_2
    {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val) :
    ∃ r : Bool, make_strings_equal s target = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val), ∃ r : Bool, make_strings_equal s target = ok r) := by
  sorry

/-- Let r1 be the Boolean returned for inputs (s, target), and let r2 be the Boolean returned for inputs (target, s), where the two arguments are swapped. Then r1 = r2.
  Preconditions: Let n = len(s). The inputs satisfy n = len(target), 2 <= n <= 100000, and all entries of s and target are either 48 or 49. -/
theorem spec_3
    {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val) :
    ∃ r1 r2 : Bool,
      make_strings_equal s target = ok r1 ∧ make_strings_equal target s = ok r2 ∧ r1 = r2 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val), ∃ r1 r2 : Bool,
      make_strings_equal s target = ok r1 ∧ make_strings_equal target s = ok r2 ∧ r1 = r2) := by
  sorry

/-- For every m with 2 <= m <= 100000 and every binary slices s2 and target2 of length m, if the statement 'there exists i with 0 <= i < m and s2[i] = 49' has the same truth value as 'there exists i with 0 <= i < n and s[i] = 49', and likewise 'there exists j with 0 <= j < m and target2[j] = 49' has the same truth value as 'there exists j with 0 <= j < n and target[j] = 49', then make_strings_equal s2 target2 returns the same Boolean value as make_strings_equal s target.
  Preconditions: Let n = len(s). The inputs satisfy n = len(target), 2 <= n <= 100000, and all entries of s and target are either 48 or 49. -/
theorem spec_4
    {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val)
    (m : Nat) (s2 target2 : Slice Std.U8)
    (hms : m = s2.val.length) (hmt : m = target2.val.length)
    (hmlo : 2 ≤ m) (hmhi : m ≤ 100000)
    (hs2 : isBinaryList s2.val) (ht2 : isBinaryList target2.val)
    (hone_s : hasOneList s2.val ↔ hasOneList s.val)
    (hone_t : hasOneList target2.val ↔ hasOneList target.val) :
    ∃ r : Bool, make_strings_equal s2 target2 = ok r ∧ make_strings_equal s target = ok r := by
  -- bounds for both lengths
  have hsl : s.val.length + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
    length_bounds_numBits s.val.length (by omega)
  have htl : target.val.length + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
    length_bounds_numBits target.val.length (by omega)
  have hsl2 : s2.val.length + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
    length_bounds_numBits s2.val.length (by omega)
  have htl2 : target2.val.length + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
    length_bounds_numBits target2.val.length (by omega)
  -- the common boolean: both strings have a one, equally decided
  set R : Bool := decide (hasOneList s.val) == decide (hasOneList target.val) with hR
  refine ⟨R, ?_, ?_⟩
  · -- for s2, target2
    obtain ⟨r, hr, hiff⟩ :=
      make_strings_equal_eq s2 target2 hsl2 htl2
    rw [hasOneRange_iff_hasOneList s2, hasOneRange_iff_hasOneList target2] at hiff
    have hrR : r = R := by
      by_cases ha : hasOneList s2.val <;> by_cases hb : hasOneList target2.val <;>
        simp_all [hR]
    rw [hr, hrR]
  · -- for s, target
    obtain ⟨r, hr, hiff⟩ :=
      make_strings_equal_eq s target hsl htl
    rw [hasOneRange_iff_hasOneList s, hasOneRange_iff_hasOneList target] at hiff
    have hrR : r = R := by
      by_cases ha : hasOneList s.val <;> by_cases hb : hasOneList target.val <;>
        simp_all [hR]
    rw [hr, hrR]

theorem spec_4_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val)
    (m : Nat) (s2 target2 : Slice Std.U8)
    (hms : m = s2.val.length) (hmt : m = target2.val.length)
    (hmlo : 2 ≤ m) (hmhi : m ≤ 100000)
    (hs2 : isBinaryList s2.val) (ht2 : isBinaryList target2.val)
    (hone_s : hasOneList s2.val ↔ hasOneList s.val)
    (hone_t : hasOneList target2.val ↔ hasOneList target.val), ∃ r : Bool, make_strings_equal s2 target2 = ok r ∧ make_strings_equal s target = ok r) := by
  sorry

/-- Whenever make_strings_equal returns true for s and target, there exist k >= 0 and byte arrays u_0, u_1, ..., u_k of length n, each entry being 48 or 49, such that u_0 = s, u_k = target, and for every t with 0 <= t < k there are distinct indices i and j with 0 <= i,j < n for which: (a) u_{t+1}[i] = 49 if and only if u_t[i] = 49 or u_t[j] = 49; (b) u_{t+1}[j] = 49 if and only if exactly one of u_t[i] and u_t[j] equals 49; and (c) u_{t+1}[m] = u_t[m] for every m with 0 <= m < n and m not in {i,j}.
  Preconditions: Let n = len(s). The inputs satisfy n = len(target), 2 <= n <= 100000, and all entries of s and target are either 48 or 49. -/
theorem spec_5
    {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val) :
    make_strings_equal s target = ok true → reachable s target := by
  sorry

theorem spec_5_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val), make_strings_equal s target = ok true → reachable s target) := by
  sorry

/-- Whenever make_strings_equal returns false for s and target, there do not exist k >= 0 and byte arrays u_0, u_1, ..., u_k of length n, each entry being 48 or 49, such that u_0 = s, u_k = target, and for every t with 0 <= t < k there are distinct indices i and j with 0 <= i,j < n for which: (a) u_{t+1}[i] = 49 if and only if u_t[i] = 49 or u_t[j] = 49; (b) u_{t+1}[j] = 49 if and only if exactly one of u_t[i] and u_t[j] equals 49; and (c) u_{t+1}[m] = u_t[m] for every m with 0 <= m < n and m not in {i,j}.
  Preconditions: Let n = len(s). The inputs satisfy n = len(target), 2 <= n <= 100000, and all entries of s and target are either 48 or 49. -/
theorem spec_6
    {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val) :
    make_strings_equal s target = ok false → ¬ reachable s target := by
  sorry

theorem spec_6_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val), make_strings_equal s target = ok false → ¬ reachable s target) := by
  sorry

/-- If make_strings_equal returns false, then exactly one of the following two cases holds: (1) every entry of s is 48 and there exists j with 0 <= j < n such that target[j] = 49; or (2) every entry of target is 48 and there exists i with 0 <= i < n such that s[i] = 49.
  Preconditions: Let n = len(s). The inputs satisfy n = len(target), 2 <= n <= 100000, and all entries of s and target are either 48 or 49. -/
theorem spec_7
    {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val) :
    make_strings_equal s target = ok false →
      Xor (isAllZeroList s.val ∧ hasOneList target.val)
        (isAllZeroList target.val ∧ hasOneList s.val) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val), make_strings_equal s target = ok false →
      Xor (isAllZeroList s.val ∧ hasOneList target.val)
        (isAllZeroList target.val ∧ hasOneList s.val)) := by
  sorry

end AegisSpec.MakeStringsEqual
