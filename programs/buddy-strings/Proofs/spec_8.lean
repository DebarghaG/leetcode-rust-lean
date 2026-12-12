import Aegis.BuddyStrings.Code.Funs

/-
Proof of `spec_8` (buddy-strings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.BuddyStrings.buddy_strings`

LeetCode problem `buddy-strings`. Each `spec_<n>` theorem states one property of the function.
-/

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result ControlFlow

  namespace AegisSpec.BuddyStrings

  open Aeneas.Std

  open Aegis.BuddyStrings

  def byte (s : Slice U8) (i : ℕ) : ℕ :=
    (s.val.map (fun b : U8 => b.val)).getD i 0

  def IsAsciiLower (s : Slice U8) : Prop :=
    ∀ i, i < s.val.length → 97 ≤ byte s i ∧ byte s i ≤ 122

  def DiffOnlyAt (s goal : Slice U8) (i j : ℕ) : Prop :=
    i < s.val.length ∧ j < s.val.length ∧ i < j ∧
      ∀ k, k < s.val.length → (byte s k ≠ byte goal k ↔ k = i ∨ k = j)

  def diffCount (s goal : Slice U8) : ℕ :=
    ((List.range s.val.length).filter (fun k => byte s k ≠ byte goal k)).length

  def countByte (s : Slice U8) (c : ℕ) : ℕ :=
    ((s.val.map (fun b : U8 => b.val)).filter (fun x => x = c)).length

  /-- Whenever the function returns a result r, r = true if and only if len(s) = len(goal) and there exist indices i and j such that 0 <= i < len(s), 0 <= j < len(s), i != j, and for every k with 0 <= k < len(s), (if k = i then s[j] else if k = j then s[i] else s[k]) = goal[k]. In other words, r = true exactly when some swap of two distinct positions in s produces goal.
    Preconditions: len(s) >= 1, len(goal) >= 1, len(s) <= 20000, len(goal) <= 20000, and every byte of s and goal is in the inclusive range 97..122 (ASCII lowercase). -/
  theorem spec_1 (s goal : Slice U8)
      (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
      (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
      (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal) :
      ∀ r : Bool, buddy_strings s goal = ok r →
        (r = true ↔
          s.val.length = goal.val.length ∧
            ∃ i j, i < s.val.length ∧ j < s.val.length ∧ i ≠ j ∧
              ∀ k, k < s.val.length →
                (if k = i then byte s j else if k = j then byte s i else byte s k)
                  = byte goal k) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (s goal : Slice U8)
        (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
        (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
        (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal), ∀ r : Bool, buddy_strings s goal = ok r →
          (r = true ↔
            s.val.length = goal.val.length ∧
              ∃ i j, i < s.val.length ∧ j < s.val.length ∧ i ≠ j ∧
                ∀ k, k < s.val.length →
                  (if k = i then byte s j else if k = j then byte s i else byte s k)
                    = byte goal k)) := by
    sorry

  /-- For every s and goal satisfying the preconditions, the function returns a result r; it does not fail due to overflow, out-of-bounds access, or panic.
    Preconditions: len(s) >= 1, len(goal) >= 1, len(s) <= 20000, len(goal) <= 20000, and every byte of s and goal is in the inclusive range 97..122 (ASCII lowercase). -/
  theorem spec_2 (s goal : Slice U8)
      (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
      (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
      (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal) :
      ∃ r : Bool, buddy_strings s goal = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (s goal : Slice U8)
        (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
        (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
        (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal), ∃ r : Bool, buddy_strings s goal = ok r) := by
    sorry

  /-- Whenever the function returns a result r, if len(s) != len(goal), then r = false.
    Preconditions: len(s) >= 1, len(goal) >= 1, len(s) <= 20000, len(goal) <= 20000, and every byte of s and goal is in the inclusive range 97..122 (ASCII lowercase). -/
  theorem spec_3 (s goal : Slice U8)
      (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
      (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
      (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal) :
      ∀ r : Bool, buddy_strings s goal = ok r →
        s.val.length ≠ goal.val.length → r = false := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (s goal : Slice U8)
        (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
        (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
        (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal), ∀ r : Bool, buddy_strings s goal = ok r →
          s.val.length ≠ goal.val.length → r = false) := by
    sorry

  /-- Whenever the function returns a result r, if s = goal, then r = true if and only if there exist indices i and j such that 0 <= i < len(s), 0 <= j < len(s), i != j, and s[i] = s[j].
    Preconditions: len(s) >= 1, len(goal) >= 1, len(s) <= 20000, len(goal) <= 20000, and every byte of s and goal is in the inclusive range 97..122 (ASCII lowercase). -/
  theorem spec_4 (s goal : Slice U8)
      (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
      (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
      (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal) :
      ∀ r : Bool, buddy_strings s goal = ok r → s.val = goal.val →
        (r = true ↔
          ∃ i j, i < s.val.length ∧ j < s.val.length ∧ i ≠ j ∧ byte s i = byte s j) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (s goal : Slice U8)
        (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
        (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
        (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal), ∀ r : Bool, buddy_strings s goal = ok r → s.val = goal.val →
          (r = true ↔
            ∃ i j, i < s.val.length ∧ j < s.val.length ∧ i ≠ j ∧ byte s i = byte s j)) := by
    sorry

  /-- Whenever the function returns a result r, r = false.
    Preconditions: len(s) = 1, len(goal) >= 1, len(goal) <= 20000, and every byte of s and goal is in the inclusive range 97..122 (ASCII lowercase). -/
  theorem spec_5 (s goal : Slice U8)
      (hs_len : s.val.length = 1) (hg_len : 1 ≤ goal.val.length)
      (hg_max : goal.val.length ≤ 20000)
      (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal) :
      ∀ r : Bool, buddy_strings s goal = ok r → r = false := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (s goal : Slice U8)
        (hs_len : s.val.length = 1) (hg_len : 1 ≤ goal.val.length)
        (hg_max : goal.val.length ≤ 20000)
        (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal), ∀ r : Bool, buddy_strings s goal = ok r → r = false) := by
    sorry

  /-- Whenever the function returns a result r, if r = true and s != goal, then len(s) = len(goal) and the set D = { k | 0 <= k < len(s) and s[k] != goal[k] } has exactly two elements.
    Preconditions: len(s) >= 1, len(goal) >= 1, len(s) <= 20000, len(goal) <= 20000, and every byte of s and goal is in the inclusive range 97..122 (ASCII lowercase). -/
  theorem spec_6 (s goal : Slice U8)
      (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
      (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
      (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal) :
      ∀ r : Bool, buddy_strings s goal = ok r → r = true → s.val ≠ goal.val →
        s.val.length = goal.val.length ∧ ∃ i j, DiffOnlyAt s goal i j := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (s goal : Slice U8)
        (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
        (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
        (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal), ∀ r : Bool, buddy_strings s goal = ok r → r = true → s.val ≠ goal.val →
          s.val.length = goal.val.length ∧ ∃ i j, DiffOnlyAt s goal i j) := by
    sorry

  /-- Whenever the function returns a result r, if r = true, len(s) = len(goal), and the set D = { k | 0 <= k < len(s) and s[k] != goal[k] } has exactly two elements i and j with i < j, then s[i] = goal[j] and s[j] = goal[i].
    Preconditions: len(s) >= 1, len(goal) >= 1, len(s) <= 20000, len(goal) <= 20000, and every byte of s and goal is in the inclusive range 97..122 (ASCII lowercase). -/
  theorem spec_7 (s goal : Slice U8)
      (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
      (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
      (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal) :
      ∀ (r : Bool) (i j : ℕ), buddy_strings s goal = ok r → r = true →
        s.val.length = goal.val.length → DiffOnlyAt s goal i j →
        byte s i = byte goal j ∧ byte s j = byte goal i := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (s goal : Slice U8)
        (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
        (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
        (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal), ∀ (r : Bool) (i j : ℕ), buddy_strings s goal = ok r → r = true →
          s.val.length = goal.val.length → DiffOnlyAt s goal i j →
          byte s i = byte goal j ∧ byte s j = byte goal i) := by
    sorry

  /-- Whenever the function returns a result r, if len(s) = len(goal), the set D = { k | 0 <= k < len(s) and s[k] != goal[k] } has exactly two elements i and j with i < j, and s[i] = goal[j] and s[j] = goal[i], then r = true.
    Preconditions: len(s) >= 1, len(goal) >= 1, len(s) <= 20000, len(goal) <= 20000, and every byte of s and goal is in the inclusive range 97..122 (ASCII lowercase). -/
  -- ===== Helper lemmas for buddy_strings =====

  theorem bool_ne_bridge (a b : U8) : ((a != b) = true) ↔ (a ≠ b) := by
    simp [ne_eq]

  theorem bool_ne_bridge_Usize (a b : Aeneas.Std.Usize) :
      ((a != b) = true) ↔ (a ≠ b) := by
    simp [ne_eq]

  theorem loop_step {α β : Type*} (body : α → Result (ControlFlow α β)) (x : α) :
      (loop body x : Result β)
        = (do let r ← body x; match r with
              | ControlFlow.cont y => loop body y
              | ControlFlow.done v => ok v) := by
    conv_lhs => rw [loop]
    rfl
  theorem loop_cont {α β : Type*} (body : α → Result (ControlFlow α β)) (x : α) (y : α)
      (h : body x = ok (ControlFlow.cont y)) :
      (loop body x : Result β) = (loop body y : Result β) := by
    rw [loop_step, h]; simp only [bind_ok]
  theorem loop_done {α β : Type*} (body : α → Result (ControlFlow α β)) (x : α) (v : β)
      (h : body x = ok (ControlFlow.done v)) :
      (loop body x : Result β) = ok v := by
    rw [loop_step, h]; simp only [bind_ok]

  theorem index_usize_eq (v : Slice U8) (i : Aeneas.Std.Usize) (h : i.val < v.val.length) :
      Slice.index_usize v i = ok (v.val[i.val]!) := by
    unfold Slice.index_usize
    rw [show (v[i]? : Option U8) = v.val[i.val]? from rfl, List.getElem?_eq_getElem h,
      List.Inhabited_getElem_eq_getElem! _ _ h]

  theorem byte_eq (s : Slice U8) (k : ℕ) (h : k < s.val.length) :
      (s.val.map (fun b : U8 => b.val)).getD k 0 = (s.val[k]!).val := by
    rw [List.getD_eq_getElem?_getD, show (s.val.map (fun b : U8 => b.val))[k]?
        = some ((s.val[k]!).val) from by
          rw [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some,
            List.Inhabited_getElem_eq_getElem! _ _ h],
      Option.getD_some]

  theorem add_one_eq (i : Aeneas.Std.Usize) (hi : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
      (i + 1#usize : Result Aeneas.Std.Usize) = ok (⟨i.val + 1, hi⟩ : Aeneas.Std.Usize) := by
    simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, Aeneas.Std.Result.ofOption]
    have hb : UScalar.check_bounds UScalarTy.Usize (Add.add i.val (1#usize : Aeneas.Std.Usize).val) = true := by
      show decide (i.val + (1#usize : Aeneas.Std.Usize).val < 2 ^ UScalarTy.Usize.numBits) = true
      rw [decide_eq_true_eq]
      simp only [show (1#usize : Aeneas.Std.Usize).val = 1 from by rfl]; exact hi
    rw [dif_pos hb]
    rfl

  open Classical in
  noncomputable def leastDiffIdx (P : ℕ → Prop) (n : ℕ) (k : ℕ) : ℕ :=
    if h : k < n ∧ P k then k
    else if ha : k < n then leastDiffIdx P n (k+1) else n
  termination_by n - k
  decreasing_by omega

  open Classical in
  theorem leastDiffIdx_eq (P : ℕ → Prop) (n k : ℕ) :
      leastDiffIdx P n k = if h : k < n ∧ P k then k
           else if ha : k < n then leastDiffIdx P n (k+1) else n := by
    rw [leastDiffIdx]

  theorem leastDiffIdx_skip (P : ℕ → Prop) (n k : ℕ) (hk : k < n) (hP : ¬ P k) :
      leastDiffIdx P n k = leastDiffIdx P n (k + 1) := by
    rw [leastDiffIdx_eq]
    have h1 : ¬ (k < n ∧ P k) := by rintro ⟨_, hp⟩; exact hP hp
    rw [dif_neg h1, dif_pos hk]

  -- loop0 characterization
  theorem loop0_char (s goal : Slice U8) (n : Aeneas.Std.Usize) (hn : n.val < 2 ^ UScalarTy.Usize.numBits)
      (hsn : n.val = s.val.length) (hgn : n.val = goal.val.length)
      (P : ℕ → Prop) [DecidablePred P]
      (hPiff : ∀ k, k < s.val.length → (P k ↔ (s.val[k]! ≠ goal.val[k]!))) :
      ∀ (first1 i : Aeneas.Std.Usize), i.val ≤ n.val → first1.val ≤ n.val →
      ∃ res : Aeneas.Std.Usize, buddy_strings_loop0 s goal n first1 i = ok res ∧
        res.val = (if first1.val ≠ n.val then first1.val
              else leastDiffIdx P n.val i.val) := by
    have key : ∀ M : ℕ, ∀ (first1 i : Aeneas.Std.Usize), i.val ≤ n.val → first1.val ≤ n.val →
        n.val - i.val = M →
        ∃ res : Aeneas.Std.Usize, buddy_strings_loop0 s goal n first1 i = ok res ∧
          res.val = (if first1.val ≠ n.val then first1.val
                else leastDiffIdx P n.val i.val) := by
      intro M
      induction M using Nat.strong_induction_on with
      | _ M ih =>
        intro first1 i hi hf hM
        by_cases hin : i.val < n.val
        · have hisl : i.val < s.val.length := by rw [← hsn]; exact hin
          have hgol : i.val < goal.val.length := by rw [← hgn]; exact hin
          have hi1 : Slice.index_usize s i = ok (s.val[i.val]!) := index_usize_eq s i hisl
          have hi2 : Slice.index_usize goal i = ok (goal.val[i.val]!) := index_usize_eq goal i hgol
          have hilt : (i < n) := by simp only [LT.lt]; exact hin
          set i1val := s.val[i.val]! with hi1def
          set i2val := goal.val[i.val]! with hi2def
          have hbound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
          set iNEXT : Aeneas.Std.Usize := ⟨i.val + 1, hbound⟩ with hiNEXTdef
          have hib : iNEXT.val = i.val + 1 := rfl
          have hilex : iNEXT.val ≤ n.val := by rw [hib]; omega
          have hiadd : i + 1#usize = ok iNEXT := by
            have := add_one_eq i (by omega)
            convert this using 2
          have hbody : buddy_strings_loop0.body s goal n first1 i
              = ok (ControlFlow.cont
                  (if i1val != i2val then (if first1 = n then i else first1) else first1,
                   iNEXT)) := by
            unfold buddy_strings_loop0.body
            rw [if_pos hilt, hi1, hi2, hiadd]
            simp only [bind_ok]
            split_ifs <;> simp only [bind_ok]
          have hdiff : (i1val != i2val) ↔ P i.val := by
            rw [hPiff i.val hisl, hi1def, hi2def]
            simp
          set F := first1 with hFdef
          obtain ⟨res, hres_eq, hres_val⟩ :=
            ih (n.val - (i.val + 1)) (by omega)
              (if i1val != i2val then (if F = n then i else F) else F)
              iNEXT hilex
              (by
                split
                · rename_i hd; split
                  · exact le_of_lt hin
                  · exact hf
                · exact hf)
              (by rw [hib])
          refine ⟨res, ?_, ?_⟩
          · rw [show buddy_strings_loop0 s goal n first1 i
                = loop (fun (first1, i1) => buddy_strings_loop0.body s goal n first1 i1) (first1, i)
                from rfl]
            rw [loop_cont _ _ _ hbody]
            exact hres_eq
          · rw [hres_val, hib]
            have hi_ne : (i).val ≠ n.val := by omega
            have hvinj : ∀ (a b : Aeneas.Std.Usize), a.val = b.val → a = b := by
              intro a b h
              exact UScalar.val_eq_imp_iff.mpr h
            by_cases hP : P i.val
            · have hc : i1val != i2val := hdiff.mpr hP
              rw [if_pos hc]
              by_cases hFn : F = n
              · rw [if_pos hFn]
                have hFnv : F.val = n.val := congrArg (fun x : Aeneas.Std.Usize => x.val) hFn
                have hld : leastDiffIdx P n.val i.val = i.val := by
                  rw [leastDiffIdx_eq, dif_pos ⟨hin, hP⟩]
                rw [if_pos hi_ne]
                rw [if_neg (show ¬ (F.val ≠ n.val) by rw [hFnv]; simp), hld]
              · have hFnv : F.val ≠ n.val := fun h => hFn (hvinj _ _ h)
                rw [if_neg hFn, if_pos hFnv, if_pos hFnv]
            · have hc : ¬ (i1val != i2val) := by rw [hdiff]; exact hP
              rw [if_neg hc]
              by_cases hFn : F = n
              · have hFnv : F.val = n.val := congrArg (fun x : Aeneas.Std.Usize => x.val) hFn
                rw [if_neg (show ¬ (F.val ≠ n.val) by rw [hFnv]; simp),
                    if_neg (show ¬ (F.val ≠ n.val) by rw [hFnv]; simp),
                    leastDiffIdx_skip P n.val i.val hin hP]
              · have hFnv : F.val ≠ n.val := fun h => hFn (hvinj _ _ h)
                rw [if_pos hFnv, if_pos hFnv]
        · refine ⟨first1, ?_, ?_⟩
          · apply loop_done
            show buddy_strings_loop0.body s goal n first1 i = ok (ControlFlow.done first1)
            unfold buddy_strings_loop0.body
            have : ¬ (i < n) := by
              simp only [LT.lt] at hin ⊢; omega
            rw [if_neg this]
          · have hnle : n.val ≤ i.val := not_lt.mp hin
            have hld : leastDiffIdx P n.val i.val = n.val := by
              rw [leastDiffIdx_eq]
              have h1 : ¬ (i.val < n ∧ P i.val) := by rintro ⟨h, _⟩; omega
              have h2 : ¬ (i.val < n) := by omega
              rw [dif_neg h1, dif_neg h2]
            by_cases hfn : first1.val = n.val
            · simp only [hfn, if_neg (by omega : ¬ (n.val ≠ n.val)), hld]
            · simp only [hfn, if_pos hfn]
    intro first1 i hi hf
    exact key _ first1 i hi hf rfl

  -- least index in [k, n) satisfying P, or n if none
  open Classical in
  noncomputable def leastIdxFrom (P : ℕ → Prop) (n k : ℕ) : ℕ :=
    if h : k < n ∧ P k then k
    else if ha : k < n then leastIdxFrom P n (k+1) else n
  termination_by n - k
  decreasing_by omega

  open Classical in
  theorem leastIdxFrom_eq (P : ℕ → Prop) (n k : ℕ) :
      leastIdxFrom P n k = if h : k < n ∧ P k then k
           else if ha : k < n then leastIdxFrom P n (k+1) else n := by
    rw [leastIdxFrom]

  theorem leastIdxFrom_skip (P : ℕ → Prop) (n k : ℕ) (hk : k < n) (hP : ¬ P k) :
      leastIdxFrom P n k = leastIdxFrom P n (k + 1) := by
    rw [leastIdxFrom_eq]
    have h1 : ¬ (k < n ∧ P k) := by rintro ⟨_, hp⟩; exact hP hp
    rw [dif_neg h1, dif_pos hk]

  theorem leastIdxFrom_spec (P : ℕ → Prop) (n k : ℕ) (hk : k < n) (hP : P k) :
      leastIdxFrom P n k = k := by
    rw [leastIdxFrom_eq, dif_pos ⟨hk, hP⟩]

  -- loop1 characterization
  theorem loop1_char (s goal : Slice U8) (n : Aeneas.Std.Usize)
      (hn : n.val < 2 ^ UScalarTy.Usize.numBits)
      (hsn : n.val = s.val.length) (hgn : n.val = goal.val.length)
      (first : Aeneas.Std.Usize)
      (Q : ℕ → Prop) [DecidablePred Q]
      (hQiff : ∀ k, k < s.val.length → (Q k ↔ (s.val[k]! ≠ goal.val[k]! ∧ k ≠ first.val))) :
      ∀ (second i2 : Aeneas.Std.Usize), i2.val ≤ n.val → second.val ≤ n.val →
      ∃ res : Aeneas.Std.Usize, buddy_strings_loop1 s goal n first second i2 = ok res ∧
        res.val = (if second.val ≠ n.val then second.val
              else leastIdxFrom Q n.val i2.val) := by
    have key : ∀ M : ℕ, ∀ (second i2 : Aeneas.Std.Usize), i2.val ≤ n.val → second.val ≤ n.val →
        n.val - i2.val = M →
        ∃ res : Aeneas.Std.Usize, buddy_strings_loop1 s goal n first second i2 = ok res ∧
          res.val = (if second.val ≠ n.val then second.val
                else leastIdxFrom Q n.val i2.val) := by
      intro M
      induction M using Nat.strong_induction_on with
      | _ M ih =>
        intro second i2 hi2 hf hM
        by_cases hin : i2.val < n.val
        · have hisl : i2.val < s.val.length := by rw [← hsn]; exact hin
          have hgol : i2.val < goal.val.length := by rw [← hgn]; exact hin
          have hi1 : Slice.index_usize s i2 = ok (s.val[i2.val]!) := index_usize_eq s i2 hisl
          have hi2 : Slice.index_usize goal i2 = ok (goal.val[i2.val]!) := index_usize_eq goal i2 hgol
          have hilt : (i2 < n) := by simp only [LT.lt]; exact hin
          set i1val := s.val[i2.val]! with hi1def
          set i2val := goal.val[i2.val]! with hi2def
          have hbound : i2.val + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
          set iNEXT : Aeneas.Std.Usize := ⟨i2.val + 1, hbound⟩ with hiNEXTdef
          have hib : iNEXT.val = i2.val + 1 := rfl
          have hilex : iNEXT.val ≤ n.val := by rw [hib]; omega
          have hiadd : i2 + 1#usize = ok iNEXT := by
            have := add_one_eq i2 (by omega)
            convert this using 2
          have hbody : buddy_strings_loop1.body s goal n first second i2
              = ok (ControlFlow.cont
                  (if i1val != i2val then (if i2 != first then (if second = n then i2 else second) else second)
                     else second, iNEXT)) := by
            unfold buddy_strings_loop1.body
            rw [if_pos hilt, hi1, hi2, hiadd]
            simp only [bind_ok]
            split_ifs <;> simp only [bind_ok]
          obtain ⟨res, hres_eq, hres_val⟩ :=
            ih (n.val - (i2.val + 1)) (by omega)
              (if i1val != i2val then (if i2 != first then (if second = n then i2 else second) else second) else second)
              iNEXT hilex
              (by
                split
                · rename_i hd; split
                  · rename_i hd2; split
                    · exact le_of_lt hin
                    · exact hf
                  · exact hf
                · exact hf)
              (by rw [hib])
          refine ⟨res, ?_, ?_⟩
          · rw [show buddy_strings_loop1 s goal n first second i2
                = loop (fun (second1, i21) => buddy_strings_loop1.body s goal n first second1 i21)
                    (second, i2) from rfl]
            rw [loop_cont _ _ _ hbody]
            exact hres_eq
          · rw [hres_val, hib]
            have hi_ne : (i2).val ≠ n.val := by omega
            have hidx : (i2.val ≠ first.val) ↔ ((i2 != first) = true) := by
              rw [bool_ne_bridge_Usize]
              constructor
              · intro h hcontra; exact h (congrArg (fun x : Aeneas.Std.Usize => x.val) hcontra)
              · intro h hcontra; exact h (UScalar.val_eq_imp_iff.mpr hcontra)
            have hQiff2 : Q i2.val ↔ ((i1val != i2val) = true ∧ (i2 != first) = true) := by
              rw [hQiff i2.val hisl, hi1def, hi2def, bool_ne_bridge, ← hidx]
            by_cases hc : (i1val != i2val) = true
            · by_cases hne : (i2 != first) = true
              · have hQ : Q i2.val := hQiff2.mpr ⟨hc, hne⟩
                rw [if_pos hc, if_pos hne]
                by_cases hS : second = n
                · rw [if_pos hS]
                  have hSv : second.val = n.val := congrArg (fun x : Aeneas.Std.Usize => x.val) hS
                  have hld : leastIdxFrom Q n.val i2.val = i2.val :=
                    leastIdxFrom_spec Q n.val i2.val hin hQ
                  rw [if_pos hi_ne, if_neg (not_not.mpr hSv), hld]
                · have hSv : second.val ≠ n.val := fun h => hS (UScalar.val_eq_imp_iff.mpr h)
                  rw [if_neg hS, if_pos hSv, if_pos hSv]
              · have hQ : ¬ Q i2.val := fun h => hne ((hQiff2.mp h).2)
                rw [if_pos hc, if_neg hne]
                by_cases hS : second = n
                · have hSv : second.val = n.val := congrArg (fun x : Aeneas.Std.Usize => x.val) hS
                  rw [if_neg (show ¬ (second.val ≠ n.val) by rw [hSv]; simp),
                      if_neg (show ¬ (second.val ≠ n.val) by rw [hSv]; simp)]
                  by_cases hln : i2.val < n.val
                  · rw [leastIdxFrom_skip Q n.val i2.val hln hQ]
                  · omega
                · have hSv : second.val ≠ n.val := fun h => hS (UScalar.val_eq_imp_iff.mpr h)
                  rw [if_pos hSv, if_pos hSv]
            · have hQ : ¬ Q i2.val := fun h => hc ((hQiff2.mp h).1)
              rw [if_neg hc]
              by_cases hS : second = n
              · have hSv : second.val = n.val := congrArg (fun x : Aeneas.Std.Usize => x.val) hS
                rw [if_neg (show ¬ (second.val ≠ n.val) by rw [hSv]; simp),
                    if_neg (show ¬ (second.val ≠ n.val) by rw [hSv]; simp)]
                by_cases hln : i2.val < n.val
                · rw [leastIdxFrom_skip Q n.val i2.val hln hQ]
                · omega
              · have hSv : second.val ≠ n.val := fun h => hS (UScalar.val_eq_imp_iff.mpr h)
                rw [if_pos hSv, if_pos hSv]
        · refine ⟨second, ?_, ?_⟩
          · apply loop_done
            show buddy_strings_loop1.body s goal n first second i2 = ok (ControlFlow.done second)
            unfold buddy_strings_loop1.body
            have : ¬ (i2 < n) := by simp only [LT.lt] at hin ⊢; omega
            rw [if_neg this]
          · have hnle : n.val ≤ i2.val := not_lt.mp hin
            have hld : leastIdxFrom Q n.val i2.val = n.val := by
              rw [leastIdxFrom_eq]
              have h1 : ¬ (i2.val < n ∧ Q i2.val) := by rintro ⟨h, _⟩; omega
              have h2 : ¬ (i2.val < n) := by omega
              rw [dif_neg h1, dif_neg h2]
            by_cases hsn2 : second.val = n.val
            · rw [if_neg (show ¬ (second.val ≠ n.val) by simp [hsn2]), hld, hsn2]
            · rw [if_pos hsn2]
    intro second i2 hi2 hf
    exact key _ second i2 hi2 hf rfl

  -- loop2 characterization: with no "third" diff, result is false
  theorem loop2_char (s goal : Slice U8) (n : Aeneas.Std.Usize)
      (hn : n.val < 2 ^ UScalarTy.Usize.numBits)
      (hsn : n.val = s.val.length) (hgn : n.val = goal.val.length)
      (first second : Aeneas.Std.Usize)
      (hdiff2 : ∀ k, k < s.val.length →
        (s.val[k]! ≠ goal.val[k]! ↔ k = first.val ∨ k = second.val)) :
      buddy_strings_loop2 s goal n first second false 0#usize = ok false := by
    have key : ∀ M : ℕ, ∀ (i3 : Aeneas.Std.Usize), i3.val ≤ n.val → n.val - i3.val = M →
        buddy_strings_loop2 s goal n first second false i3 = ok false := by
      intro M
      induction M using Nat.strong_induction_on with
      | _ M ih =>
        intro i3 hi3 hM
        by_cases hin : i3.val < n.val
        · have hisl : i3.val < s.val.length := by rw [← hsn]; exact hin
          have hgol : i3.val < goal.val.length := by rw [← hgn]; exact hin
          have hi1 : Slice.index_usize s i3 = ok (s.val[i3.val]!) := index_usize_eq s i3 hisl
          have hi2 : Slice.index_usize goal i3 = ok (goal.val[i3.val]!) := index_usize_eq goal i3 hgol
          have hilt : (i3 < n) := by simp only [LT.lt]; exact hin
          have hbound : i3.val + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
          set iNEXT : Aeneas.Std.Usize := ⟨i3.val + 1, hbound⟩ with hiNEXTdef
          have hib : iNEXT.val = i3.val + 1 := rfl
          have hilex : iNEXT.val ≤ n.val := by rw [hib]; omega
          have hiadd : i3 + 1#usize = ok iNEXT := by
            have := add_one_eq i3 (by omega)
            convert this using 2
          have hbody : buddy_strings_loop2.body s goal n first second false i3
              = ok (ControlFlow.cont
                  (if (s.val[i3.val]! != goal.val[i3.val]!) = true
                    then (if (i3 != first) = true
                      then (if (i3 != second) = true then true else false) else false)
                    else false, iNEXT)) := by
            unfold buddy_strings_loop2.body
            rw [if_pos hilt, hi1, hi2, hiadd]
            simp only [bind_ok]
            split_ifs <;> simp only [bind_ok]
          have hres : buddy_strings_loop2 s goal n first second false iNEXT = ok false :=
            ih (n.val - (i3.val + 1)) (by omega)
              iNEXT hilex (by rw [hib])
          have hbool : (if (s.val[i3.val]! != goal.val[i3.val]!) = true
                    then (if (i3 != first) = true
                      then (if (i3 != second) = true then true else false) else false)
                    else false) = false := by
            by_cases hc : (s.val[i3.val]! != goal.val[i3.val]!) = true
            · have hmem : i3.val = first.val ∨ i3.val = second.val :=
                (hdiff2 i3.val hisl).mp (by simpa using hc)
              rcases hmem with h | h
              · have hfe : (i3 = first) := UScalar.val_eq_imp_iff.mpr h
                rw [if_pos hc]
                split_ifs with a b <;> simp_all
              · have hse : (i3 = second) := UScalar.val_eq_imp_iff.mpr h
                rw [if_pos hc]
                split_ifs with a b <;> simp_all
            · rw [if_neg hc]
          rw [show buddy_strings_loop2 s goal n first second false i3
              = loop (fun (has_third1, i31) => buddy_strings_loop2.body s goal n first second
                  has_third1 i31) (false, i3) from rfl]
          rw [loop_cont _ _ _ hbody, hbool]
          exact hres
        · refine ?_
          · apply loop_done
            show buddy_strings_loop2.body s goal n first second false i3
              = ok (ControlFlow.done false)
            unfold buddy_strings_loop2.body
            have : ¬ (i3 < n) := by simp only [LT.lt] at hin ⊢; omega
            rw [if_neg this]
    have hz : (0#usize : Aeneas.Std.Usize).val ≤ n.val := Nat.zero_le _
    exact key (n.val - 0) (0#usize : Aeneas.Std.Usize) hz rfl

  theorem spec_8 (s goal : Slice U8)
      (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
      (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
      (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal) :
      ∀ (r : Bool) (i j : ℕ), buddy_strings s goal = ok r →
        s.val.length = goal.val.length → DiffOnlyAt s goal i j →
        byte s i = byte goal j → byte s j = byte goal i → r = true := by
    intro r i j hmain hlen hdiff hsi hsj
    obtain ⟨hi_lt, hj_lt, hij_lt, hdiff_all⟩ := hdiff
    -- length facts
    set N := s.val.length with hNdef
    have hN16 : N < 2 ^ UScalarTy.Usize.numBits := by
      have hb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
      rw [hb]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num <;> omega
    have hgN : (Aeneas.Std.Slice.len s).val = goal.val.length := by
      show s.val.length = goal.val.length; exact hlen
    -- the length Usize `n` used inside buddy_strings equals ⟨N, _⟩
    have hlen_eq : (Aeneas.Std.Slice.len s) = (Aeneas.Std.Slice.len goal) := by
      apply UScalar.val_eq_imp_iff.mpr
      show s.val.length = goal.val.length
      exact hlen
    -- bridge: diff predicate in terms of raw bytes
    have hbridge : ∀ k, k < N →
        (byte s k ≠ byte goal k ↔ s.val[k]! ≠ goal.val[k]!) := by
      intro k hk
      show (s.val.map (fun b : U8 => b.val)).getD k 0 ≠ (goal.val.map (fun b : U8 => b.val)).getD k 0
          ↔ (s.val[k]! ≠ goal.val[k]!)
      rw [byte_eq s k hk, byte_eq goal k (hlen ▸ hk)]
      constructor
      · intro h hc; exact h (congrArg (fun x : U8 => x.val) hc)
      · intro h hc; exact h (UScalar.val_eq_imp_iff.mpr hc)
    -- predicate P for loop0 and its characterization
    classical
    set P : ℕ → Prop := fun k => s.val[k]! ≠ goal.val[k]! with hPdef
    have hPiff : ∀ k, k < N → (P k ↔ s.val[k]! ≠ goal.val[k]!) := by
      intro k hk; rfl
    -- P holds at i, and nowhere below i
    have hPi : P i := by
      show s.val[i]! ≠ goal.val[i]!
      have hd : byte s i ≠ byte goal i := (hdiff_all i hi_lt).mpr (Or.inl rfl)
      exact (hbridge i hi_lt).mp hd
    have hnotP_below : ∀ k, k < i → ¬ P k := by
      intro k hk
      show ¬ (s.val[k]! ≠ goal.val[k]!)
      by_contra hc
      have hd : byte s k ≠ byte goal k := (hbridge k (lt_trans hk hi_lt)).mpr hc
      rcases (hdiff_all k (lt_trans hk hi_lt)).mp hd with h | h
      · omega
      · omega
    -- leastDiffIdx P N 0 = i
    have hld0 : leastDiffIdx P N 0 = i := by
      -- step: for d, leastDiffIdx P N (i - d) = i, by strong recursion on d
      have step : ∀ d, leastDiffIdx P N (i - d) = i := by
        intro d
        induction d with
        | zero =>
          simp only [Nat.sub_zero]
          rw [leastDiffIdx_eq, dif_pos ⟨hi_lt, hPi⟩]
        | succ p ih =>
          -- index i - (p+1)
          rcases Nat.lt_or_ge (p + 1) i with hpi | hpi
          · -- p+1 < i: index = i-(p+1) < i, ¬P, skip; result = leastDiffIdx P N (i-(p+1)+1)
            have hidx : i - (p + 1) < i := by omega
            have hPp : ¬ P (i - (p + 1)) := hnotP_below _ hidx
            have hne : i - (p + 1) < N := lt_trans hidx hi_lt
            rw [leastDiffIdx_skip P N (i - (p + 1)) hne hPp]
            -- goal: leastDiffIdx P N (i - (p+1) + 1) = i
            have heq : i - (p + 1) + 1 = i - p := by omega
            rw [heq]; exact ih
          · -- p+1 ≥ i: then i - (p+1) = 0; and i - p is 0 or 1
            rcases Nat.lt_or_ge p i with hp | hp
            · -- p < i ≤ p+1 ⟹ p+1 = i ⟹ i-(p+1)=0, i-p=1
              have hpe : p + 1 = i := by omega
              -- index i - (p+1) = 0
              have h0 : i - (p + 1) = 0 := by omega
              have h1 : i - p = 1 := by omega
              rw [h0]
              -- leastDiffIdx P N 0: 0 < N, ¬P 0 (0 < i), skip → leastDiffIdx P N 1
              have hP0 : ¬ P 0 := hnotP_below 0 (by omega)
              rw [leastDiffIdx_skip P N 0 (by omega) hP0]
              -- goal leastDiffIdx P N (0+1) = i; use ih: leastDiffIdx P N (i-p)=i, i-p=1
              have hi1 : (0 : ℕ) + 1 = i - p := by omega
              rw [hi1]; exact ih
            · -- p ≥ i ⟹ i - p = 0, i - (p+1) = 0
              have h0 : i - p = 0 := by omega
              have h00 : i - (p + 1) = 0 := by omega
              rw [h00]
              -- leastDiffIdx P N 0 = i; ih gives leastDiffIdx P N (i-p) = leastDiffIdx P N 0 = i
              have := ih
              rw [h0] at this
              exact this
      have h := step i
      simpa using h
    -- first = loop0 result, value = leastDiffIdx P N 0
    obtain ⟨first, hfirst_eq, hfirst_val⟩ :=
      loop0_char s goal (Aeneas.Std.Slice.len s) hN16 rfl hgN P hPiff
        (Aeneas.Std.Slice.len s) 0#usize
        (by simp) (by simp)
    -- first.val = i
    have hfirst_i : first.val = i := by
      rw [hfirst_val]
      rw [if_neg (show ¬ ((Aeneas.Std.Slice.len s).val ≠ (Aeneas.Std.Slice.len s).val) from by simp)]
      show leastDiffIdx P N 0 = i
      exact hld0
    -- second via loop1 with predicate Q k = (diff at k ∧ k ≠ first.val)
    set Q : ℕ → Prop := fun k => s.val[k]! ≠ goal.val[k]! ∧ k ≠ first.val with hQdef
    have hQiff : ∀ k, k < N → (Q k ↔ (s.val[k]! ≠ goal.val[k]! ∧ k ≠ first.val)) := by
      intro k hk; rfl
    -- Q holds at j, nowhere below j
    have hQj : Q j := by
      show s.val[j]! ≠ goal.val[j]! ∧ j ≠ first.val
      have hd : byte s j ≠ byte goal j := (hdiff_all j hj_lt).mpr (Or.inr rfl)
      have hd' : s.val[j]! ≠ goal.val[j]! := (hbridge j hj_lt).mp hd
      refine ⟨hd', ?_⟩
      rw [hfirst_i]; omega
    have hnotQ_below : ∀ k, k < j → ¬ Q k := by
      intro k hk
      show ¬ (s.val[k]! ≠ goal.val[k]! ∧ k ≠ first.val)
      by_contra ⟨hc, hkne⟩
      -- k < j; if no diff then contradiction; if diff it's at i or j
      have hd : byte s k ≠ byte goal k := (hbridge k (lt_trans hk hj_lt)).mpr hc
      rcases (hdiff_all k (lt_trans hk hj_lt)).mp hd with h | h
      · -- k = i = first.val, contradicts hkne
        rw [hfirst_i] at hkne; exact hkne h
      · -- k = j, but k < j
        omega
    -- ¬Q at every index below j (reuse for skip)
    have hnotQ_below' : ∀ k, k < j → ¬ Q k := hnotQ_below
    -- leastIdxFrom Q N 0 = j
    have hlqj : leastIdxFrom Q N 0 = j := by
      have step : ∀ d, leastIdxFrom Q N (j - d) = j := by
        intro d
        induction d with
        | zero =>
          simp only [Nat.sub_zero]
          rw [leastIdxFrom_eq, dif_pos ⟨hj_lt, hQj⟩]
        | succ p ih =>
          rcases Nat.lt_or_ge (p + 1) j with hpi | hpi
          · -- p+1 < j: index j-(p+1) < j, ¬Q there, skip
            have hidx : j - (p + 1) < j := by omega
            have hPp : ¬ Q (j - (p + 1)) := hnotQ_below _ hidx
            have hne : j - (p + 1) < N := lt_trans hidx hj_lt
            rw [leastIdxFrom_skip Q N (j - (p + 1)) hne hPp]
            have heq : j - (p + 1) + 1 = j - p := by omega
            rw [heq]; exact ih
          · -- p+1 ≥ j
            rcases Nat.lt_or_ge p j with hp | hp
            · have hpe : p + 1 = j := by omega
              have h0 : j - (p + 1) = 0 := by omega
              have h1 : j - p = 1 := by omega
              rw [h0]
              have hQ0 : ¬ Q 0 := hnotQ_below 0 (by omega)
              rw [leastIdxFrom_skip Q N 0 (by omega) hQ0]
              have hi1 : (0 : ℕ) + 1 = j - p := by omega
              rw [hi1]; exact ih
            · have h0 : j - p = 0 := by omega
              have h00 : j - (p + 1) = 0 := by omega
              rw [h00]
              have := ih
              rw [h0] at this
              exact this
      have h := step j
      simpa using h
    -- second = loop1 result, value = leastIdxFrom Q N 0 = j
    obtain ⟨second, hsecond_eq, hsecond_val⟩ :=
      loop1_char s goal (Aeneas.Std.Slice.len s) hN16 rfl hgN first Q hQiff
        (Aeneas.Std.Slice.len s) 0#usize
        (by simp) (by simp)
    have hsecond_j : second.val = j := by
      rw [hsecond_val]
      rw [if_neg (show ¬ ((Aeneas.Std.Slice.len s).val ≠ (Aeneas.Std.Slice.len s).val) from by simp)]
      show leastIdxFrom Q N 0 = j
      exact hlqj
    -- diff characterization for loop2
    have hdiff2 : ∀ k, k < s.val.length →
        (s.val[k]! ≠ goal.val[k]! ↔ k = first.val ∨ k = second.val) := by
      intro k hk
      have hkN : k < N := hk
      rw [hfirst_i, hsecond_j]
      constructor
      · intro hc
        have hd : byte s k ≠ byte goal k := (hbridge k hkN).mpr hc
        rcases (hdiff_all k hkN).mp hd with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · have hd : byte s k ≠ byte goal k :=
            (hdiff_all k hkN).mpr (Or.inl h)
          exact (hbridge k hkN).mp hd
        · have hd : byte s k ≠ byte goal k :=
            (hdiff_all k hkN).mpr (Or.inr h)
          exact (hbridge k hkN).mp hd
    -- loop2 returns false (no third diff)
    have hhas_third : buddy_strings_loop2 s goal (Aeneas.Std.Slice.len s) first second false 0#usize
        = ok false :=
      loop2_char s goal (Aeneas.Std.Slice.len s) hN16 rfl hgN first second hdiff2
    -- now reduce buddy_strings
    -- index equalities
    have hi1eq : Slice.index_usize s first = ok (s.val[i]!) := by
      have := index_usize_eq s first (by show first.val < s.val.length; rw [hfirst_i]; exact hi_lt)
      rw [this, hfirst_i]
    have hi2eq : Slice.index_usize goal second = ok (goal.val[j]!) := by
      have := index_usize_eq goal second (by show second.val < goal.val.length; rw [hsecond_j]; exact hlen ▸ hj_lt)
      rw [this, hsecond_j]
    have hi3eq : Slice.index_usize s second = ok (s.val[j]!) := by
      have := index_usize_eq s second (by show second.val < s.val.length; rw [hsecond_j]; exact hj_lt)
      rw [this, hsecond_j]
    have hi4eq : Slice.index_usize goal first = ok (goal.val[i]!) := by
      have := index_usize_eq goal first (by show first.val < goal.val.length; rw [hfirst_i]; exact hlen ▸ hi_lt)
      rw [this, hfirst_i]
    -- i1 = i2 : s.val[i]! = goal.val[j]!
    have heq12 : s.val[i]! = goal.val[j]! := by
      have hd : byte s i = byte goal j := hsi
      unfold byte at hd
      rw [byte_eq s i hi_lt, byte_eq goal j (hlen ▸ hj_lt)] at hd
      exact UScalar.val_eq_imp_iff.mpr hd
    have heq34 : s.val[j]! = goal.val[i]! := by
      have hd : byte s j = byte goal i := hsj
      unfold byte at hd
      rw [byte_eq s j hj_lt, byte_eq goal i (hlen ▸ hi_lt)] at hd
      exact UScalar.val_eq_imp_iff.mpr hd
    -- reduce buddy_strings to ok true
    have htrue : buddy_strings s goal = ok true := by
      unfold buddy_strings
      rw [if_neg (by simp [hlen_eq])]
      -- loop0
      rw [show buddy_strings_loop0 s goal (Aeneas.Std.Slice.len s) (Aeneas.Std.Slice.len s) 0#usize
          = ok first from hfirst_eq]
      simp only [bind_ok]
      rw [show buddy_strings_loop1 s goal (Aeneas.Std.Slice.len s) first (Aeneas.Std.Slice.len s) 0#usize
          = ok second from hsecond_eq]
      simp only [bind_ok, hhas_third]
      rw [if_neg (by decide : ¬ (false = true))]
      -- second != n : second.val = j, n.val = N, j < N
      have hsecond_ne : ((second != (Aeneas.Std.Slice.len s)) = true) := by
        rw [bool_ne_bridge_Usize]
        intro hc
        have : second.val = (Aeneas.Std.Slice.len s).val := congrArg (fun x => x.val) hc
        rw [hsecond_j] at this
        simp only [show (Aeneas.Std.Slice.len s).val = s.val.length from rfl] at this
        omega
      rw [if_pos hsecond_ne]
      -- index_usize reductions
      rw [show (Slice.index_usize s first : Result U8) = ok (s.val[i]!) from hi1eq]
      rw [show (Slice.index_usize goal second : Result U8) = ok (goal.val[j]!) from hi2eq]
      simp only [bind_ok]
      rw [if_pos heq12]
      rw [show (Slice.index_usize s second : Result U8) = ok (s.val[j]!) from hi3eq]
      rw [show (Slice.index_usize goal first : Result U8) = ok (goal.val[i]!) from hi4eq]
      simp only [bind_ok]
      rw [if_pos heq34]
    -- conclude r = true
    have heq : (ok true : Result Bool) = ok r := by rw [← htrue]; exact hmain
    simp only [Result.ok.injEq] at heq
    exact heq.symm

  theorem spec_8_neg :
      ¬ (∀ (s goal : Slice U8)
        (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
        (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
        (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal), ∀ (r : Bool) (i j : ℕ), buddy_strings s goal = ok r →
          s.val.length = goal.val.length → DiffOnlyAt s goal i j →
          byte s i = byte goal j → byte s j = byte goal i → r = true) := by
    sorry

  /-- Whenever the function returns a result r, if len(s) = len(goal) and the number of indices k with 0 <= k < len(s) and s[k] != goal[k] is greater than 2, then r = false.
    Preconditions: len(s) >= 1, len(goal) >= 1, len(s) <= 20000, len(goal) <= 20000, and every byte of s and goal is in the inclusive range 97..122 (ASCII lowercase). -/
  theorem spec_9 (s goal : Slice U8)
      (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
      (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
      (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal) :
      ∀ r : Bool, buddy_strings s goal = ok r →
        s.val.length = goal.val.length → 2 < diffCount s goal → r = false := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (s goal : Slice U8)
        (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
        (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
        (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal), ∀ r : Bool, buddy_strings s goal = ok r →
          s.val.length = goal.val.length → 2 < diffCount s goal → r = false) := by
    sorry

  /-- Whenever the function returns a result r, if len(s) = len(goal) and the number of indices k with 0 <= k < len(s) and s[k] != goal[k] is exactly 1, then r = false.
    Preconditions: len(s) >= 1, len(goal) >= 1, len(s) <= 20000, len(goal) <= 20000, and every byte of s and goal is in the inclusive range 97..122 (ASCII lowercase). -/
  theorem spec_10 (s goal : Slice U8)
      (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
      (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
      (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal) :
      ∀ r : Bool, buddy_strings s goal = ok r →
        s.val.length = goal.val.length → diffCount s goal = 1 → r = false := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (s goal : Slice U8)
        (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
        (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
        (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal), ∀ r : Bool, buddy_strings s goal = ok r →
          s.val.length = goal.val.length → diffCount s goal = 1 → r = false) := by
    sorry

  /-- Whenever the function returns a result r, if r = true, then for every byte value c with 0 <= c <= 255, the number of indices k with 0 <= k < len(s) and s[k] = c equals the number of indices k with 0 <= k < len(goal) and goal[k] = c.
    Preconditions: len(s) >= 1, len(goal) >= 1, len(s) <= 20000, len(goal) <= 20000, and every byte of s and goal is in the inclusive range 97..122 (ASCII lowercase). -/
  theorem spec_11 (s goal : Slice U8)
      (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
      (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
      (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal) :
      ∀ r : Bool, buddy_strings s goal = ok r → r = true →
        ∀ c : ℕ, c ≤ 255 → countByte s c = countByte goal c := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (s goal : Slice U8)
        (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
        (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
        (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal), ∀ r : Bool, buddy_strings s goal = ok r → r = true →
          ∀ c : ℕ, c ≤ 255 → countByte s c = countByte goal c) := by
    sorry

  /-- Whenever the function returns a result r, if s = goal and for every i and j with 0 <= i < j < len(s) we have s[i] != s[j], then r = false.
    Preconditions: len(s) >= 1, len(goal) >= 1, len(s) <= 20000, len(goal) <= 20000, and every byte of s and goal is in the inclusive range 97..122 (ASCII lowercase). -/
  theorem spec_12 (s goal : Slice U8)
      (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
      (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
      (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal) :
      ∀ r : Bool, buddy_strings s goal = ok r → s.val = goal.val →
        (∀ i j, i < j → j < s.val.length → byte s i ≠ byte s j) → r = false := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (s goal : Slice U8)
        (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
        (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
        (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal), ∀ r : Bool, buddy_strings s goal = ok r → s.val = goal.val →
          (∀ i j, i < j → j < s.val.length → byte s i ≠ byte s j) → r = false) := by
    sorry

  /-- Whenever the function returns a result r, r = true if and only if ((s[0] = s[1]) and (goal[0] = s[0]) and (goal[1] = s[1])) or ((s[0] != s[1]) and (goal[0] = s[1]) and (goal[1] = s[0])).
    Preconditions: len(s) = 2, len(goal) = 2, and every byte of s and goal is in the inclusive range 97..122 (ASCII lowercase). -/
  theorem spec_13 (s goal : Slice U8)
      (hs_len : s.val.length = 2) (hg_len : goal.val.length = 2)
      (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal) :
      ∀ r : Bool, buddy_strings s goal = ok r →
        (r = true ↔
          (byte s 0 = byte s 1 ∧ byte goal 0 = byte s 0 ∧ byte goal 1 = byte s 1) ∨
            (byte s 0 ≠ byte s 1 ∧ byte goal 0 = byte s 1 ∧
              byte goal 1 = byte s 0)) := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (s goal : Slice U8)
        (hs_len : s.val.length = 2) (hg_len : goal.val.length = 2)
        (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal), ∀ r : Bool, buddy_strings s goal = ok r →
          (r = true ↔
            (byte s 0 = byte s 1 ∧ byte goal 0 = byte s 0 ∧ byte goal 1 = byte s 1) ∨
              (byte s 0 ≠ byte s 1 ∧ byte goal 0 = byte s 1 ∧
                byte goal 1 = byte s 0))) := by
    sorry

  end AegisSpec.BuddyStrings
