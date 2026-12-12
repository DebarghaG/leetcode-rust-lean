import Aegis.CheckString.Code.Funs

/-
Proof of `spec_8` (check-if-all-as-appears-before-all-bs).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckString.SpecHelpers

/-!
# Helper lemmas for `check_string` specifications

These lemmas establish the semantics of `check_string_loop`/`check_string` so
that the various equivalence specifications can be proven.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.CheckString

/-- One unfolding step of the loop. -/
theorem check_string_loop_step (s : Slice Std.U8) (i : Std.Usize) (sb : Bool) :
    check_string_loop s i sb =
      ((match (i, sb) with | (i1, seen_b1) => check_string_loop.body s i1 seen_b1) >>= fun r =>
        match r with
        | cont x => loop (fun x => match x with
            | (i1, seen_b1) => check_string_loop.body s i1 seen_b1) x
        | done x => ok x) := by
  conv_lhs => unfold check_string_loop loop
  congr 1
  funext r
  cases r <;> rfl

/-- When the index is in range, `index_usize` returns the byte. -/
theorem slice_index_usize_of_lt {α : Type} [Inhabited α] (s : Slice α) (i : Std.Usize)
    (h : i < s.len) : s.index_usize i = ok (s.val[(i : ℕ)]) := by
  unfold Slice.index_usize
  have hb : (i : ℕ) < s.val.length := by
    have hlen : (i : ℕ) < (s.len : ℕ) := by exact_mod_cast h
    have he : (s.len : ℕ) = s.val.length := Slice.len_val s
    omega
  have hpos : s[i]? = some (s[i]) := by
    show s.val[(i:ℕ)]? = some (s[i])
    rw [getElem?_pos (c := s.val) (i := (i:ℕ)) hb]
    rfl
  rw [hpos]
  rfl

/-- The increment operation in the body, when it does not overflow, returns `ok` of the
Usize with value `(i : ℕ) + 1`. -/
theorem incr_eq_ok (i : Std.Usize) (h : (↑i + 1 : ℕ) < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize) = ok (⟨↑i + 1, h⟩ : Std.Usize) := by
  show UScalar.add i (1#usize) = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  rw [dif_pos (by simpa using h)]
  rfl

/-- The byte `98#u8` has value `98`. -/
theorem byte_98_val : (98#u8 : Std.U8).val = 98 := rfl

/-- Body computation, byte = 98 case. -/
theorem body_byte_98 (s : Slice Std.U8) (i : Std.Usize) (sb : Bool)
    (hlt : i < s.len)
    (hb : (s.val[(i : ℕ)] : Std.U8).val = 98)
    (hbound : (↑i + 1 : ℕ) < 2 ^ UScalarTy.Usize.numBits) :
    check_string_loop.body s i sb =
      ok (cont ((⟨↑i + 1, hbound⟩ : Std.Usize), true)) := by
  unfold check_string_loop.body
  rw [if_pos hlt, slice_index_usize_of_lt s i hlt]
  show ((ok (s.val[(i:ℕ)] : Std.U8) : Result Std.U8) >>= fun i2 =>
      if i2 = 98#u8 then do let i3 ← i + 1#usize; ok (cont (i3, true))
      else if i2 = 97#u8 then if sb = true then ok (done false)
          else do let i3 ← i + 1#usize; ok (cont (i3, sb))
        else do let i3 ← i + 1#usize; ok (cont (i3, sb))) = _
  generalize (s.val[(i:ℕ)] : Std.U8) = b at hb ⊢
  rw [bind_tc_ok]
  have hcond : b = 98#u8 := UScalar.val_eq_imp_iff.mpr hb
  rw [if_pos hcond]
  conv_lhs => rw [incr_eq_ok i hbound]
  exact bind_tc_ok _ _

/-- Body computation, byte = 97, seen_b = true case: returns `done false`. -/
theorem body_byte_97_seen (s : Slice Std.U8) (i : Std.Usize) (sb : Bool)
    (hlt : i < s.len)
    (hb : (s.val[(i : ℕ)] : Std.U8).val = 97)
    (hsb : sb = true) :
    check_string_loop.body s i sb = ok (done false) := by
  unfold check_string_loop.body
  rw [if_pos hlt, slice_index_usize_of_lt s i hlt]
  show ((ok (s.val[(i:ℕ)] : Std.U8) : Result Std.U8) >>= fun i2 =>
      if i2 = 98#u8 then do let i3 ← i + 1#usize; ok (cont (i3, true))
      else if i2 = 97#u8 then if sb = true then ok (done false)
          else do let i3 ← i + 1#usize; ok (cont (i3, sb))
        else do let i3 ← i + 1#usize; ok (cont (i3, sb))) = _
  generalize (s.val[(i:ℕ)] : Std.U8) = b at hb ⊢
  rw [bind_tc_ok]
  have hne : b ≠ 98#u8 := fun h => by
    have : (b : Std.U8).val = (98#u8 : Std.U8).val := by rw [h]
    rw [byte_98_val] at this; omega
  have hcond : b = 97#u8 := UScalar.val_eq_imp_iff.mpr hb
  rw [if_neg hne, if_pos hcond, if_pos hsb]

/-- Body computation, byte = 97, seen_b = false case. -/
theorem body_byte_97_noseen (s : Slice Std.U8) (i : Std.Usize) (sb : Bool)
    (hlt : i < s.len)
    (hb : (s.val[(i : ℕ)] : Std.U8).val = 97)
    (hsb : sb = false)
    (hbound : (↑i + 1 : ℕ) < 2 ^ UScalarTy.Usize.numBits) :
    check_string_loop.body s i sb =
      ok (cont ((⟨↑i + 1, hbound⟩ : Std.Usize), sb)) := by
  unfold check_string_loop.body
  rw [if_pos hlt, slice_index_usize_of_lt s i hlt]
  show ((ok (s.val[(i:ℕ)] : Std.U8) : Result Std.U8) >>= fun i2 =>
      if i2 = 98#u8 then do let i3 ← i + 1#usize; ok (cont (i3, true))
      else if i2 = 97#u8 then if sb = true then ok (done false)
          else do let i3 ← i + 1#usize; ok (cont (i3, sb))
        else do let i3 ← i + 1#usize; ok (cont (i3, sb))) = _
  generalize (s.val[(i:ℕ)] : Std.U8) = b at hb ⊢
  rw [bind_tc_ok]
  have hne : b ≠ 98#u8 := fun h => by
    have : (b : Std.U8).val = (98#u8 : Std.U8).val := by rw [h]
    rw [byte_98_val] at this; omega
  have hcond : b = 97#u8 := UScalar.val_eq_imp_iff.mpr hb
  rw [if_neg hne, if_pos hcond, hsb, if_neg (by decide)]
  conv_lhs => rw [incr_eq_ok i hbound]
  exact bind_tc_ok _ _

/-- Body computation, index out of range: returns `done true`. -/
theorem body_out_of_range (s : Slice Std.U8) (i : Std.Usize) (sb : Bool)
    (hlt : ¬ (i < s.len)) :
    check_string_loop.body s i sb = ok (done true) := by
  unfold check_string_loop.body
  rw [if_neg hlt]

/-- If the body at `(i, sb)` continues to `(next, sb')`, then the loop at `(i, sb)`
equals the loop at `(next, sb')`. -/
theorem check_string_loop_cont (s : Slice Std.U8) (i next : Std.Usize) (sb sb' : Bool)
    (hb : check_string_loop.body s i sb = ok (cont (next, sb'))) :
    check_string_loop s i sb = check_string_loop s next sb' := by
  rw [check_string_loop_step]
  dsimp only
  rw [hb, bind_tc_ok]
  rfl

/-- `ok` is injective on `Aeneas.Std.Result`. -/
theorem result_ok_inj {α : Type} (a b : α) (h : (ok a : Result α) = ok b) : a = b := by
  unfold Result at h
  exact Data.Coinductive.ret_inj.mp h

/-- If the body at `(i, sb)` terminates with `done x`, then the loop returns `ok x`. -/
theorem check_string_loop_done (s : Slice Std.U8) (i : Std.Usize) (sb : Bool) (x : Bool)
    (hb : check_string_loop.body s i sb = ok (done x)) :
    check_string_loop s i sb = ok x := by
  rw [check_string_loop_step]
  dsimp only
  rw [hb, bind_tc_ok]

/-- The byte at position `n`, or `default` if out of bounds. -/
def bAt (s : Slice Std.U8) (n : ℕ) : Std.U8 :=
  if h : n < s.val.length then s.val[n] else default

theorem bAt_eq (s : Slice Std.U8) (n : ℕ) (h : n < s.val.length) :
    bAt s n = s.val[n] := dif_pos h

/-- The predicate determining the loop result from state `(i, sb)`:
if `sb` then every byte from `i` onward must be `98`; otherwise there must be no
`98` followed later (still after `i`) by a `97`. -/
def Pred (s : Slice Std.U8) (i : ℕ) (sb : Bool) : Prop :=
  if sb then
    (∀ (j : ℕ), i ≤ j → j < s.val.length → (bAt s j).val = 98)
  else
    (∀ (p j : ℕ), i ≤ p → p < j → j < s.val.length →
      (bAt s p).val = 98 → (bAt s j).val = 97 → False)

/-- Characterization of the loop by strong induction on the remaining length. -/
theorem check_string_loop_char (s : Slice Std.U8) (hlen : s.val.length ≤ 2 ^ 30)
    (hab : ∀ (n : ℕ) (hn : n < s.val.length),
      (s.val[n] : Std.U8).val = 97 ∨ (s.val[n] : Std.U8).val = 98) :
    ∀ (k : ℕ) (i : Std.Usize) (sb : Bool) (r : Bool),
      s.val.length - (i : ℕ) = k →
      check_string_loop s i sb = ok r →
      (r = true ↔ Pred s (i : ℕ) sb) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i sb r hik hloop
    have hi : (i : ℕ) < s.val.length ∨ ¬ (i : ℕ) < s.val.length := em _
    by_cases hlt : i < s.len
    · -- in range: compute one body step
      have hi_len : (i : ℕ) < s.val.length := by
        have : (i : ℕ) < (s.len : ℕ) := by exact_mod_cast hlt
        have he : (s.len : ℕ) = s.val.length := Slice.len_val s
        omega
      have hbound : (↑i + 1 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
        have hbit : 32 ≤ UScalarTy.Usize.numBits := by
          show 32 ≤ System.Platform.numBits
          exact System.Platform.le_numBits
        have hle : (i : ℕ) + 1 ≤ s.val.length := by omega
        calc (i : ℕ) + 1 ≤ s.val.length := hle
          _ ≤ 2 ^ 30 := hlen
          _ < 2 ^ 32 := by norm_num
          _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hbit
      set next : Std.Usize := ⟨↑i + 1, hbound⟩ with hnext
      have hnext_nat : (next : ℕ) = (i : ℕ) + 1 := rfl
      rcases hab (i : ℕ) hi_len with h97 | h98
      · -- byte = 97
        by_cases hs : sb = true
        · -- body = done false → result false; Pred i true is false
          have hb := body_byte_97_seen s i sb hlt h97 hs
          have hres : check_string_loop s i sb = ok false := check_string_loop_done s i sb false hb
          rw [hres] at hloop
          have hr : r = false := result_ok_inj _ _ hloop.symm
          subst hr
          constructor
          · intro h; exact absurd h (by simp)
          · intro hcontra
            -- Pred s i true holds, contradiction: s[i]=97 violates it
            simp only [Pred, hs, if_true] at hcontra
            have hbi : (bAt s i).val = 97 := by rw [bAt_eq s i hi_len]; exact h97
            exact absurd (hcontra i (le_refl _) hi_len) (by rw [hbi]; norm_num)
        · -- byte = 97, sb = false: recurse to next with same sb
          have hsb2 : sb = false := by simpa using hs
          have hb := body_byte_97_noseen s i sb hlt h97 hsb2 hbound
          have hrec := check_string_loop_cont s i next sb sb hb
          rw [hrec] at hloop
          have hk : s.val.length - (next : ℕ) < k := by
            rw [hnext_nat, ← hik]; omega
          have hih := ih _ hk next sb r rfl hloop
          rw [hih]
          -- Pred s i false ↔ Pred s next false, byte at i = 97
          simp only [Pred, hs, if_false]
          constructor
          · intro h p j hip hpj hjlen hp98 hj97
            rcases Nat.lt_or_ge i p with hip' | hip'
            · exact h p j (by omega) hpj hjlen hp98 hj97
            · -- p = i : s[p] = 97 ≠ 98
              have hpi : p = i := by omega
              subst hpi
              have hbi : (bAt s i).val = 97 := by rw [bAt_eq s i hi_len]; exact h97
              rw [hbi] at hp98; exact absurd hp98 (by norm_num)
          · intro h p j hip hpj hjlen hp98 hj97
            rcases Nat.lt_or_ge i p with hip' | hip'
            · exact h p j (by omega) hpj hjlen hp98 hj97
            · -- p = i : s[p] = 97 ≠ 98
              have hpi : p = i := by omega
              subst hpi
              have hbi : (bAt s i).val = 97 := by rw [bAt_eq s i hi_len]; exact h97
              rw [hbi] at hp98; exact absurd hp98 (by norm_num)
      · -- byte = 98: recurse to next with sb = true
        have hb := body_byte_98 s i sb hlt h98 hbound
        have hrec := check_string_loop_cont s i next sb true hb
        rw [hrec] at hloop
        have hk : s.val.length - (next : ℕ) < k := by
          rw [hnext_nat, ← hik]; omega
        have hih := ih _ hk next true r rfl hloop
        rw [hih]
        -- Pred s i sb ↔ Pred s next true (= AllB from i+1), byte at i = 98
        by_cases hs : sb = true
        · -- both sides reduce to AllB; iff is (AllB next) ↔ (AllB i)
          simp only [Pred, hs, if_true]
          constructor
          · -- mp: h : AllB from next ; goal AllB from i
            intro h j hj hjlen
            rcases Nat.lt_or_ge i j with hj' | hj'
            · exact h j (by rw [hnext_nat]; omega) hjlen
            · have hji : j = i := by omega
              subst hji; rw [bAt_eq s i hi_len]; exact h98
          · -- mpr: h : AllB from i ; goal AllB from next
            intro h j hj hjlen
            exact h j (by omega) hjlen
        · simp only [Pred, hs, if_false]
          -- sb = false: LHS = AllB from next (true), RHS = NoBFA from i
          have hsb2 : sb = false := by simpa using hs
          constructor
          · -- mp: h : AllB from next ; goal NoBFA from i
            intro h p j hip hpj hjlen hp98 hj97
            -- bAt s j = 97 but j > p ≥ i, so j ≥ next, so h says bAt s j = 98
            exact absurd (h j (by omega) hjlen) (by rw [hj97]; norm_num)
          · -- mpr: h : NoBFA from i ; goal AllB from next
            intro h j hj hjlen
            have hbi : (bAt s i).val = 98 := by rw [bAt_eq s i hi_len]; exact h98
            by_contra hne
            -- suppose bAt s j ≠ 98, then it is 97; contradiction with NoBFA at p=i, j
            have hj97 : (bAt s j).val = 97 := by
              have hh := hab j hjlen
              rw [bAt_eq s j hjlen]
              rcases hh with h97 | h98
              · exact h97
              · exact absurd (bAt_eq s j hjlen ▸ h98) hne
            exact h i j (le_refl _) (by omega) hjlen hbi hj97
    · -- out of range: loop returns done true
      have hor : check_string_loop s i sb = ok true :=
        check_string_loop_done s i sb true (body_out_of_range s i sb hlt)
      rw [hor] at hloop
      have hr : r = true := result_ok_inj _ _ hloop.symm
      subst hr
      -- Pred s i sb is vacuously true since i ≥ len
      have hi_ge : ¬ (i : ℕ) < s.val.length := by
        intro hc
        exact hlt (by exact_mod_cast hc)
      have hP : Pred s (i : ℕ) sb := by
        by_cases hs : sb = true
        · simp only [Pred, hs, if_true]
          intro j hj hjlen
          exact absurd (show (i:ℕ) < s.val.length by omega) hi_ge
        · simp only [Pred, hs, if_false]
          intro p j hip hpj hjlen
          exact absurd (show (i:ℕ) < s.val.length by omega) hi_ge
      exact ⟨fun _ => hP, fun _ => rfl⟩

end Aegis.CheckString

end -- Aegis.CheckString.SpecHelpers

/-!
# Specifications of `Aegis.CheckString.check_string`

LeetCode problem `check-if-all-as-appears-before-all-bs`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.CheckString

  def lastA (s : Slice Std.U8) : Int :=
    match s.val.reverse.findIdx? (fun x => decide (x.val = 97)) with
    | some k => (s.val.length : Int) - 1 - (k : Int)
    | none => -1

  def firstB (s : Slice Std.U8) : Int :=
    match s.val.findIdx? (fun x => decide (x.val = 98)) with
    | some k => (k : Int)
    | none => (s.val.length : Int)

  /-- Whenever check_string(s) returns a result r, r = true if and only if for every i and every j with 0 <= i < len(s) and 0 <= j < len(s), if s[i] = 97 ('a') and s[j] = 98 ('b'), then i < j. Equivalently, r = false if and only if there exist i and j with 0 <= i < j < len(s), s[i] = 98 ('b'), and s[j] = 97 ('a').
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_1 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
        (r = true ↔ ∀ (i j : ℕ) (hi : i < s.val.length) (hj : j < s.val.length),
          s.val[i].val = 97 → s.val[j].val = 98 → i < j) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
          (r = true ↔ ∀ (i j : ℕ) (hi : i < s.val.length) (hj : j < s.val.length),
            s.val[i].val = 97 → s.val[j].val = 98 → i < j)) := by
    sorry

  /-- For every s satisfying the preconditions, check_string(s) returns a result r; it does not fail, panic, or overflow. The returned r is always a Boolean value.
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_2 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∃ (r : Bool), Aegis.CheckString.check_string s = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∃ (r : Bool), Aegis.CheckString.check_string s = ok r) := by
    sorry

  /-- Whenever check_string(s) returns a result r, r = true if and only if for every i and j with 0 <= i < j < len(s), s[i] <= s[j] as numeric byte values. Since the only allowed bytes are 97 ('a') and 98 ('b'), this says s is nondecreasing.
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_3 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
        (r = true ↔ ∀ (i j : ℕ) (hij : i < j) (hj : j < s.val.length),
          s.val[i].val ≤ s.val[j].val) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
          (r = true ↔ ∀ (i j : ℕ) (hij : i < j) (hj : j < s.val.length),
            s.val[i].val ≤ s.val[j].val)) := by
    sorry

  /-- Whenever check_string(s) returns a result r, r = true if and only if for every i with 0 <= i < len(s) - 1, it is not the case that s[i] = 98 ('b') and s[i+1] = 97 ('a').
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_4 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
        (r = true ↔ ∀ (i : ℕ) (hi : i < s.val.length - 1),
          ¬ (s.val[i].val = 98 ∧ s.val[i + 1].val = 97)) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
          (r = true ↔ ∀ (i : ℕ) (hi : i < s.val.length - 1),
            ¬ (s.val[i].val = 98 ∧ s.val[i + 1].val = 97))) := by
    sorry

  /-- Whenever check_string(s) returns a result r, r = true if and only if there exists an integer k with 0 <= k <= len(s) such that (for every i with 0 <= i < k, s[i] = 97 ('a')) and (for every i with k <= i < len(s), s[i] = 98 ('b')).
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_5 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
        (r = true ↔ ∃ (k : ℕ), k ≤ s.val.length ∧
          (∀ (i : ℕ) (hi : i < k) (hlen : i < s.val.length), s.val[i].val = 97) ∧
          (∀ (i : ℕ) (h1 : k ≤ i) (h2 : i < s.val.length), s.val[i].val = 98)) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
          (r = true ↔ ∃ (k : ℕ), k ≤ s.val.length ∧
            (∀ (i : ℕ) (hi : i < k) (hlen : i < s.val.length), s.val[i].val = 97) ∧
            (∀ (i : ℕ) (h1 : k ≤ i) (h2 : i < s.val.length), s.val[i].val = 98))) := by
    sorry

  /-- Whenever check_string(s) returns a result r, r = true if and only if lastA < firstB, where lastA is the largest index i with 0 <= i < len(s) and s[i] = 97 ('a'), or lastA = -1 if there is no such index; and firstB is the smallest index i with 0 <= i < len(s) and s[i] = 98 ('b'), or firstB = len(s) if there is no such index.
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_6 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
        (r = true ↔ lastA s < firstB s) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
          (r = true ↔ lastA s < firstB s)) := by
    sorry

  /-- Whenever check_string(s) returns a result r, r = true if and only if for every i with 0 <= i < len(s) and s[i] = 97 ('a'), every j with 0 <= j < i satisfies s[j] = 97 ('a').
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_7 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
        (r = true ↔ ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 →
          ∀ (j : ℕ) (hj : j < i), s.val[j].val = 97) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
          (r = true ↔ ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 →
            ∀ (j : ℕ) (hj : j < i), s.val[j].val = 97)) := by
    sorry

  /-- Whenever check_string(s) returns a result r, r = true if and only if for every i with 0 <= i < len(s) and s[i] = 98 ('b'), every j with i < j < len(s) satisfies s[j] = 98 ('b').
    Preconditions: len(s) >= 1, len(s) <= 100, and for every i with 0 <= i < len(s), s[i] = 97 ('a') or s[i] = 98 ('b'). -/
  theorem spec_8 (s : Slice Std.U8)
      (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
      (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98) :
      ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
        (r = true ↔ ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 98 →
          ∀ (j : ℕ) (hij : i < j) (hj : j < s.val.length), s.val[j].val = 98) := by
    intro r hr
    have hlen : s.val.length ≤ 2 ^ 30 := by omega
    have hchar := Aegis.CheckString.check_string_loop_char s hlen hab
      s.val.length 0#usize false r rfl hr
    -- Pred s 0 false ↔ target RHS
    have hzero : ((0#usize : Std.Usize) : ℕ) = 0 := rfl
    rw [hzero] at hchar
    rw [hchar]
    -- Pred s 0 false is NoBFA(0)
    simp only [Aegis.CheckString.Pred, Bool.false_eq_true, if_false]
    constructor
    · -- NoBFA → RHS
      intro h i hi hi98 j hij hj
      -- suppose s[j] = 97; contradiction with NoBFA at p=i, j
      have hh := hab j hj
      rcases hh with h97 | h98
      · -- s[j] = 97, s[i] = 98, i < j → contradiction
        have hbi : (Aegis.CheckString.bAt s i).val = 98 := by
          rw [Aegis.CheckString.bAt_eq s i hi]; exact hi98
        have hbj : (Aegis.CheckString.bAt s j).val = 97 := by
          rw [Aegis.CheckString.bAt_eq s j hj]; exact h97
        exact absurd (h i j (Nat.zero_le _) hij hj hbi hbj) (by simp)
      · exact h98
    · -- RHS → NoBFA
      intro h p j hp hpj hj hp98 hj97
      have hp98' : s.val[p].val = 98 := by
        rw [← Aegis.CheckString.bAt_eq s p (by omega)]; exact hp98
      have hj97 : s.val[j].val = 97 := by rw [← Aegis.CheckString.bAt_eq s j hj]; exact hj97
      have hgoal := h p (by omega) hp98' j (by omega) hj
      -- hgoal : s.val[j].val = 98, contradiction with hj97
      rw [hj97] at hgoal; exact absurd hgoal (by norm_num)

  theorem spec_8_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen1 : 1 ≤ s.val.length) (hlen2 : s.val.length ≤ 100)
        (hab : ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 97 ∨ s.val[i].val = 98), ∀ (r : Bool), Aegis.CheckString.check_string s = ok r →
          (r = true ↔ ∀ (i : ℕ) (hi : i < s.val.length), s.val[i].val = 98 →
            ∀ (j : ℕ) (hij : i < j) (hj : j < s.val.length), s.val[j].val = 98)) := by
    sorry

  end AegisSpec.CheckString
