import Aegis.BuddyStrings.Code.Funs

/-
Proof of `spec_10` (buddy-strings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BuddyStrings.Dev.BuddyLoops

/-!
# Helper lemmas for `buddy_strings` loops
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.BuddyStrings

namespace Aegis.BuddyStrings.Dev

/-- Unfolding equation for `buddy_strings_loop0`. -/
theorem loop0_unfold (s goal : Slice Std.U8) (n first i : Std.Usize) :
    buddy_strings_loop0 s goal n first i =
      (do
        let r ← (match (first, i) with
          | (first1, i1) => buddy_strings_loop0.body s goal n first1 i1)
        match r with
          | cont x => buddy_strings_loop0 s goal n x.1 x.2
          | done x => ok x) := by
  conv_lhs => unfold buddy_strings_loop0 Aeneas.Std.loop Lean.Order.fix
  congr 1
  funext r
  cases r <;> rfl

/-- In-range index value. -/
theorem index_usize_inrange (s : Slice Std.U8) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]) := by
  unfold Slice.index_usize
  have : s[i]? = some (s.val[i.val]) := by
    show s.val[i.val]? = some (s.val[i.val])
    rw [List.getElem?_eq_getElem h]
  rw [this]

/-- `byte` equals the list element value for in-range indices. -/
theorem byte_eq_val (s : Slice Std.U8) (k : ℕ) (h : k < s.val.length) :
    ((s.val.map (fun b : Std.U8 => b.val)).getD k 0) = s.val[k].val := by
  rw [List.getD_eq_getElem]
  · rw [List.getElem_map]
  · simpa using h

/-- The `UScalar` successor value lemma. -/
theorem uscalar_succ_eq (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize) = ok (⟨i.val + 1, h⟩ : Std.Usize) := by
  show UScalar.add i (1#usize) = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  have hcond : decide ((i : ℕ) + ((1#usize : Std.Usize) : ℕ) < 2 ^ UScalarTy.Usize.numBits) = true := by
    have h1 : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
    simp only [h1]
    exact decide_eq_true_eq.mpr h
  rw [dif_pos hcond]
  rfl

/-- When `first` is already set (`first.val < n.val`), loop0 just returns it. -/
theorem loop0_set (s goal : Slice Std.U8) (n first i : Std.Usize)
    (hn : n.val = s.val.length) (hn2 : n.val = goal.val.length)
    (hn_max : n.val ≤ 20000) (hfirst : first.val < n.val) :
    buddy_strings_loop0 s goal n first i = ok first := by
  obtain ⟨f, hf⟩ : ∃ f, n.val - i.val ≤ f := ⟨n.val - i.val, le_refl _⟩
  induction f generalizing i with
  | zero =>
    have hin : n.val ≤ i.val := Nat.le_of_sub_eq_zero (by omega)
    rw [loop0_unfold]
    unfold buddy_strings_loop0.body
    dsimp only
    have hilt : ¬ (i < n) := by
      intro h
      have hi : i.val < n.val := by exact_mod_cast h
      omega
    rw [if_neg hilt]
    simp
  | succ f ih =>
    rw [loop0_unfold]
    unfold buddy_strings_loop0.body
    dsimp only
    by_cases hilt : i < n
    · rw [if_pos hilt]
      have hilt' : i.val < n.val := by exact_mod_cast hilt
      have his : i.val < s.val.length := by omega
      have hig : i.val < goal.val.length := by omega
      have hsidx : s.index_usize i = ok (s.val[i.val]) := index_usize_inrange s i his
      have hgidx : goal.index_usize i = ok (goal.val[i.val]) := index_usize_inrange goal i hig
      have hb : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have h16 := System.Platform.sixteen_le_numBits
        have : (20000 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
          calc (20000 : ℕ) < 2 ^ 16 := by norm_num
          _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h16
        omega
      have hsucc : (i + 1#usize : Result Std.Usize) = ok (⟨i.val + 1, hb⟩ : Std.Usize) :=
        uscalar_succ_eq i hb
      have hfirst_ne : first ≠ n := by
        intro h; rw [h] at hfirst; exact absurd hfirst (lt_irrefl _)
      rw [hsidx, hgidx, hsucc]
      simp only [bind_ok, hfirst_ne, if_false, ite_self]
      show buddy_strings_loop0 s goal n first _ = ok first
      apply ih
      have hval : (⟨i.val + 1, hb⟩ : Std.Usize).val = i.val + 1 := rfl
      omega
    · rw [if_neg hilt]
      simp

/-- When `first = n`, loop0 scans from `i` and returns the least index `m ≥ i`
    with `s[m] ≠ goal[m]` (if one exists in `[i, n)`), otherwise `ok n`. -/
theorem loop0_search (s goal : Slice Std.U8) (n first i : Std.Usize)
    (hn : n.val = s.val.length) (hn2 : n.val = goal.val.length)
    (hn_max : n.val ≤ 20000) (hfirst : first = n) (h_in : i.val ≤ n.val) :
    ∃ m : Std.Usize, i.val ≤ m.val ∧ m.val ≤ n.val ∧
      buddy_strings_loop0 s goal n first i = ok m ∧
      (∀ (h : m.val < n.val) (hms : m.val < s.val.length) (hmg : m.val < goal.val.length),
          s.val[m.val]'hms ≠ goal.val[m.val]'hmg) ∧
      (∀ k : ℕ, i.val ≤ k → k < m.val → k < n.val →
          ∀ (hks : k < s.val.length) (hkg : k < goal.val.length),
            s.val[k]'hks = goal.val[k]'hkg) := by
  subst first
  obtain ⟨f, hf⟩ : ∃ f, n.val - i.val ≤ f := ⟨n.val - i.val, le_refl _⟩
  induction f generalizing i with
  | zero =>
    have hin : n.val ≤ i.val := by omega
    refine ⟨n, by omega, le_refl _, ?_, ?_, ?_⟩
    · rw [loop0_unfold]; unfold buddy_strings_loop0.body; dsimp only
      have hilt : ¬ (i < n) := by
        intro h
        have hi : i.val < n.val := by exact_mod_cast h
        omega
      rw [if_neg hilt]; simp
    · intro h; omega
    · intro k hik hkm hkn hks hkg; omega
  | succ f ih =>
    by_cases hilt : i < n
    · have hilt' : i.val < n.val := by exact_mod_cast hilt
      have his : i.val < s.val.length := by omega
      have hig : i.val < goal.val.length := by omega
      have hsidx : s.index_usize i = ok (s.val[i.val]) := index_usize_inrange s i his
      have hgidx : goal.index_usize i = ok (goal.val[i.val]) := index_usize_inrange goal i hig
      have hb : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have h16 := System.Platform.sixteen_le_numBits
        have hlt : (20000 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
          calc (20000 : ℕ) < 2 ^ 16 := by norm_num
          _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h16
        omega
      have hsucc : (i + 1#usize : Result Std.Usize) = ok (⟨i.val + 1, hb⟩ : Std.Usize) :=
        uscalar_succ_eq i hb
      by_cases hdiff : s.val[i.val] ≠ goal.val[i.val]
      · -- diff found at current head i: first1 = i, recurse with set first
        refine ⟨i, le_refl _, by omega, ?_, ?_, ?_⟩
        · -- equation conjunct
          have hcond : ((s.val[i.val] != goal.val[i.val]) = true) := by
            simpa using hdiff
          rw [loop0_unfold]; unfold buddy_strings_loop0.body; dsimp only
          rw [if_pos hilt, hsidx, hgidx, hsucc]
          simp only [bind_ok, hcond, ite_true]
          exact loop0_set s goal n i (⟨i.val + 1, hb⟩ : Std.Usize)
            hn hn2 hn_max (show i.val < n.val from hilt')
        · intro h hms hmg; exact hdiff
        · intro k hik hkm hkn hks hkg; omega
      · -- no diff: first1 = n, recurse
        have hval : (⟨i.val + 1, hb⟩ : Std.Usize).val = i.val + 1 := rfl
        obtain ⟨m, hm1, hm2, hmeq, hm3, hm4⟩ :=
          ih (⟨i.val + 1, hb⟩ : Std.Usize) (by rw [hval]; omega) (by rw [hval]; omega)
        refine ⟨m, by rw [hval] at hm1; omega, hm2, ?_, ?_, ?_⟩
        · -- equation conjunct
          have hcond : ((s.val[i.val] != goal.val[i.val]) = true) = False := by
            simp [hdiff]
          rw [loop0_unfold]; unfold buddy_strings_loop0.body; dsimp only
          rw [if_pos hilt, hsidx, hgidx, hsucc]
          simp only [bind_ok, hcond, if_false]
          exact hmeq
        · intro h hms hmg; exact hm3 h hms hmg
        · intro k hik hkm hkn hks hkg
          rcases Nat.lt_or_ge k (i.val + 1) with hk2 | hk2
          · -- k = i.val
            have hkeq : k = i.val := by omega
            subst hkeq
            exact not_not.mp hdiff
          · exact hm4 k (by omega) hkm hkn (by omega) (by omega)
    · -- i ≥ n: loop terminates, returns ok n
      refine ⟨n, by omega, le_refl _, ?_, ?_, ?_⟩
      · rw [loop0_unfold]; unfold buddy_strings_loop0.body; dsimp only
        have hilt2 : ¬ (i < n) := hilt
        rw [if_neg hilt2]; simp
      · intro h; omega
      · have hni : n.val ≤ i.val := by
          by_contra hc
          exact hilt (by exact_mod_cast (Nat.lt_of_not_ge hc))
        intro k hik hkm hkn hks hkg; omega

/-- Unfolding equation for `buddy_strings_loop1`. -/
theorem loop1_unfold (s goal : Slice Std.U8) (n first second i2 : Std.Usize) :
    buddy_strings_loop1 s goal n first second i2 =
      (do
        let r ← (match (second, i2) with
          | (second1, i21) => buddy_strings_loop1.body s goal n first second1 i21)
        match r with
          | cont x => buddy_strings_loop1 s goal n first x.1 x.2
          | done x => ok x) := by
  conv_lhs => unfold buddy_strings_loop1 Aeneas.Std.loop Lean.Order.fix
  congr 1
  funext r
  cases r <;> rfl

/-- Unfolding equation for `buddy_strings_loop2`. -/
theorem loop2_unfold (s goal : Slice Std.U8) (n first second : Std.Usize) (has_third : Bool) (i3 : Std.Usize) :
    buddy_strings_loop2 s goal n first second has_third i3 =
      (do
        let r ← (match (has_third, i3) with
          | (has_third1, i31) =>
            buddy_strings_loop2.body s goal n first second has_third1 i31)
        match r with
          | cont x => buddy_strings_loop2 s goal n first second x.1 x.2
          | done x => ok x) := by
  conv_lhs => unfold buddy_strings_loop2 Aeneas.Std.loop Lean.Order.fix
  congr 1
  funext r
  cases r <;> rfl

/-- When `second` is already set (`second.val < n.val`), loop1 just returns it. -/
theorem loop1_set (s goal : Slice Std.U8) (n first second i2 : Std.Usize)
    (hn : n.val = s.val.length) (hn2 : n.val = goal.val.length)
    (hn_max : n.val ≤ 20000) (hsecond : second.val < n.val) :
    buddy_strings_loop1 s goal n first second i2 = ok second := by
  obtain ⟨f, hf⟩ : ∃ f, n.val - i2.val ≤ f := ⟨n.val - i2.val, le_refl _⟩
  induction f generalizing i2 with
  | zero =>
    have hin : n.val ≤ i2.val := by omega
    rw [loop1_unfold]; unfold buddy_strings_loop1.body; dsimp only
    have hilt : ¬ (i2 < n) := by
      intro h
      have hi : i2.val < n.val := by exact_mod_cast h
      omega
    rw [if_neg hilt]; simp
  | succ f ih =>
    rw [loop1_unfold]; unfold buddy_strings_loop1.body; dsimp only
    by_cases hilt : i2 < n
    · rw [if_pos hilt]
      have hilt' : i2.val < n.val := by exact_mod_cast hilt
      have his : i2.val < s.val.length := by omega
      have hig : i2.val < goal.val.length := by omega
      have hsidx : s.index_usize i2 = ok (s.val[i2.val]) := index_usize_inrange s i2 his
      have hgidx : goal.index_usize i2 = ok (goal.val[i2.val]) := index_usize_inrange goal i2 hig
      have hb : i2.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have h16 := System.Platform.sixteen_le_numBits
        have hlt : (20000 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
          calc (20000 : ℕ) < 2 ^ 16 := by norm_num
          _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h16
        omega
      have hsucc : (i2 + 1#usize : Result Std.Usize) = ok (⟨i2.val + 1, hb⟩ : Std.Usize) :=
        uscalar_succ_eq i2 hb
      have hsnd : second ≠ n := by
        intro h; rw [h] at hsecond; exact absurd hsecond (lt_irrefl _)
      rw [hsidx, hgidx, hsucc]
      simp only [bind_ok, hsnd, if_false, ite_self]
      show buddy_strings_loop1 s goal n first second _ = ok second
      apply ih
      have hval : (⟨i2.val + 1, hb⟩ : Std.Usize).val = i2.val + 1 := rfl
      omega
    · rw [if_neg hilt]; simp

/-- When `second = n` and no diff occurs outside `first`, loop1 returns `n`. -/
theorem loop1_search (s goal : Slice Std.U8) (n first second i2 : Std.Usize)
    (hn : n.val = s.val.length) (hn2 : n.val = goal.val.length)
    (hn_max : n.val ≤ 20000) (hsecond : second = n)
    (h_in : i2.val ≤ n.val)
    (hscan : ∀ k : ℕ, i2.val ≤ k → k < n.val → k ≠ first.val →
      ∀ (hks : k < s.val.length) (hkg : k < goal.val.length),
        s.val[k]'hks = goal.val[k]'hkg) :
    buddy_strings_loop1 s goal n first second i2 = ok second := by
  obtain ⟨f, hf⟩ : ∃ f, n.val - i2.val ≤ f := ⟨n.val - i2.val, le_refl _⟩
  induction f generalizing i2 with
  | zero =>
    have hin : n.val ≤ i2.val := by omega
    rw [loop1_unfold]; unfold buddy_strings_loop1.body; dsimp only
    have hilt : ¬ (i2 < n) := by
      intro h
      have hi : i2.val < n.val := by exact_mod_cast h
      omega
    rw [if_neg hilt]; simp
  | succ f ih =>
    rw [loop1_unfold]; unfold buddy_strings_loop1.body; dsimp only
    by_cases hilt : i2 < n
    · rw [if_pos hilt]
      have hilt' : i2.val < n.val := by exact_mod_cast hilt
      have his : i2.val < s.val.length := by omega
      have hig : i2.val < goal.val.length := by omega
      have hsidx : s.index_usize i2 = ok (s.val[i2.val]) := index_usize_inrange s i2 his
      have hgidx : goal.index_usize i2 = ok (goal.val[i2.val]) := index_usize_inrange goal i2 hig
      have hb : i2.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have h16 := System.Platform.sixteen_le_numBits
        have hlt : (20000 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
          calc (20000 : ℕ) < 2 ^ 16 := by norm_num
          _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h16
        omega
      have hsucc : (i2 + 1#usize : Result Std.Usize) = ok (⟨i2.val + 1, hb⟩ : Std.Usize) :=
        uscalar_succ_eq i2 hb
      have hval : (⟨i2.val + 1, hb⟩ : Std.Usize).val = i2.val + 1 := rfl
      -- second is preserved in all cases
      have hsecond1 : (if (s.val[i2.val] != goal.val[i2.val]) = true
            then if ((i2 != first) = true) then if second = n then ok i2 else ok second
                  else ok second
            else ok second) = ok second := by
        by_cases hfirst_eq : i2.val = first.val
        · have hne : ¬ ((i2 != first) = true) := by
            simp [hfirst_eq]
          rw [if_neg hne]
          split <;> rfl
        · have hno_diff : ¬ ((s.val[i2.val] != goal.val[i2.val]) = true) := by
            intro hc
            have hdiff : s.val[i2.val] ≠ goal.val[i2.val] := by simpa using hc
            have hks : i2.val < s.val.length := his
            have hkg : i2.val < goal.val.length := hig
            have hne' : i2.val ≠ first.val := hfirst_eq
            have := hscan i2.val (by omega) (by omega) hne' hks hkg
            exact hdiff this
          rw [if_neg hno_diff]
      rw [hsidx, hgidx, hsucc]
      simp only [bind_ok, hsecond1]
      apply ih
      · rw [hval]; omega
      · intro k hk1 hk2 hk3 hks hkg
        rw [hval] at hk1
        exact hscan k (by omega) hk2 hk3 hks hkg
      · rw [hval]; omega
    · rw [if_neg hilt]; simp

/-- When `second = n` and no diff occurs outside `first`, loop2 returns `false`. -/
theorem loop2_search (s goal : Slice Std.U8) (n first second : Std.Usize) (has_third : Bool) (i3 : Std.Usize)
    (hn : n.val = s.val.length) (hn2 : n.val = goal.val.length)
    (hn_max : n.val ≤ 20000) (hsecond : second = n) (h_has_third : has_third = false)
    (h_in : i3.val ≤ n.val)
    (hscan : ∀ k : ℕ, i3.val ≤ k → k < n.val → k ≠ first.val → k ≠ second.val →
      ∀ (hks : k < s.val.length) (hkg : k < goal.val.length),
        s.val[k]'hks = goal.val[k]'hkg) :
    buddy_strings_loop2 s goal n first second has_third i3 = ok has_third := by
  obtain ⟨f, hf⟩ : ∃ f, n.val - i3.val ≤ f := ⟨n.val - i3.val, le_refl _⟩
  induction f generalizing i3 with
  | zero =>
    have hin : n.val ≤ i3.val := by omega
    rw [loop2_unfold]; unfold buddy_strings_loop2.body; dsimp only
    have hilt : ¬ (i3 < n) := by
      intro h
      have hi : i3.val < n.val := by exact_mod_cast h
      omega
    rw [if_neg hilt]; simp
  | succ f ih =>
    rw [loop2_unfold]; unfold buddy_strings_loop2.body; dsimp only
    by_cases hilt : i3 < n
    · rw [if_pos hilt]
      have hilt' : i3.val < n.val := by exact_mod_cast hilt
      have his : i3.val < s.val.length := by omega
      have hig : i3.val < goal.val.length := by omega
      have hsidx : s.index_usize i3 = ok (s.val[i3.val]) := index_usize_inrange s i3 his
      have hgidx : goal.index_usize i3 = ok (goal.val[i3.val]) := index_usize_inrange goal i3 hig
      have hb : i3.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have h16 := System.Platform.sixteen_le_numBits
        have hlt : (20000 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
          calc (20000 : ℕ) < 2 ^ 16 := by norm_num
          _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h16
        omega
      have hsucc : (i3 + 1#usize : Result Std.Usize) = ok (⟨i3.val + 1, hb⟩ : Std.Usize) :=
        uscalar_succ_eq i3 hb
      have hval : (⟨i3.val + 1, hb⟩ : Std.Usize).val = i3.val + 1 := rfl
      -- has_third (false) is preserved in all cases
      have hhas_third1 : (if (s.val[i3.val] != goal.val[i3.val]) = true
            then if ((i3 != first) = true) then if ((i3 != second) = true) then ok true
                  else ok has_third
              else ok has_third
            else ok has_third) = ok has_third := by
        by_cases hdiff : s.val[i3.val] ≠ goal.val[i3.val]
        · -- diff at i3: must have i3 = first or i3 = second to preserve false
          by_cases hfirst_eq : i3.val = first.val
          · -- i3 = first, inner if (i3 != first) is false
            have hne : ¬ (((i3 != first) = true)) := by simp [hfirst_eq]
            rw [if_pos (by simpa using hdiff), if_neg hne]
          · by_cases hsecond_eq : i3.val = second.val
            · -- i3 = second, inner if (i3 != second) is false
              have hne : ¬ (((i3 != second) = true)) := by simp [hsecond_eq]
              rw [if_pos (by simpa using hdiff), if_pos (by simpa using hfirst_eq), if_neg hne]
            · -- i3 ≠ first, ≠ second: but hscan says no diff here, contradiction
              exfalso
              have hks : i3.val < s.val.length := his
              have hkg : i3.val < goal.val.length := hig
              have heq := hscan i3.val (by omega) (by omega) hfirst_eq hsecond_eq hks hkg
              exact hdiff heq
        · rw [if_neg (by simpa using hdiff)]
      rw [hsidx, hgidx, hsucc]
      simp only [bind_ok, hhas_third1]
      apply ih
      · rw [hval]; omega
      · intro k hk1 hk2 hk3 hk4 hks hkg
        rw [hval] at hk1
        exact hscan k (by omega) hk2 hk3 hk4 hks hkg
      · rw [hval]; omega
    · rw [if_neg hilt]; simp
end Aegis.BuddyStrings.Dev

end -- Aegis.BuddyStrings.Dev.BuddyLoops

/-!
# Specifications of `Aegis.BuddyStrings.buddy_strings`

LeetCode problem `buddy-strings`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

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
  theorem spec_8 (s goal : Slice U8)
      (hs_len : 1 ≤ s.val.length) (hg_len : 1 ≤ goal.val.length)
      (hs_max : s.val.length ≤ 20000) (hg_max : goal.val.length ≤ 20000)
      (hs_low : IsAsciiLower s) (hg_low : IsAsciiLower goal) :
      ∀ (r : Bool) (i j : ℕ), buddy_strings s goal = ok r →
        s.val.length = goal.val.length → DiffOnlyAt s goal i j →
        byte s i = byte goal j → byte s j = byte goal i → r = true := by
    sorry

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
    intro r hmain hlen hcount
    -- Abbreviations
    have hbnd : s.val.length < 2 ^ UScalarTy.Usize.numBits := by
      have h16 := System.Platform.sixteen_le_numBits
      calc s.val.length ≤ 20000 := hs_max
      _ < 2 ^ 16 := by norm_num
      _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h16
    set n : Std.Usize := ⟨s.val.length, hbnd⟩ with hn_def
    have hn : n.val = s.val.length := rfl
    have hn2 : n.val = goal.val.length := by rw [hn]; exact hlen
    have hn_max : n.val ≤ 20000 := hs_max
    -- Extract the unique diff index from diffCount = 1
    set L : List ℕ := (List.range s.val.length).filter (fun k => byte s k ≠ byte goal k) with hL_def
    have hL : L.length = 1 := hcount
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hL
    -- a is the unique diff index
    have ha_mem : a ∈ L := by rw [ha]; exact List.mem_singleton_self a
    have ha_lt : a < s.val.length := by
      have := ha_mem
      rw [hL_def, List.mem_filter, List.mem_range] at this
      exact this.1
    have ha_bnd : a < 2 ^ UScalarTy.Usize.numBits := lt_trans ha_lt hbnd
    have ha_diff : byte s a ≠ byte goal a := by
      have := ha_mem
      rw [hL_def, List.mem_filter] at this
      exact decide_eq_true_eq.mp this.2
    -- For every in-range k with a diff, k = a
    have ha_unique : ∀ k, k < s.val.length → byte s k ≠ byte goal k → k = a := by
      intro k hk hdiff
      have hmem : k ∈ L := by
        rw [hL_def, List.mem_filter, List.mem_range]; exact ⟨hk, decide_eq_true_eq.mpr hdiff⟩
      rw [ha, List.mem_singleton] at hmem
      exact hmem
    -- For every in-range k ≠ a, s[k] = goal[k] (as bytes)
    have hscan_byte : ∀ k, k < s.val.length → k ≠ a → byte s k = byte goal k := by
      intro k hk hkne
      by_contra hc
      exact hkne (ha_unique k hk hc)
    -- Convert to element equality of U8 for in-range indices
    have hscan_val : ∀ k (hks : k < s.val.length) (hkg : k < goal.val.length),
        k ≠ a → s.val[k]'hks = goal.val[k]'hkg := by
      intro k hks hkg hkne
      have hbe : byte s k = byte goal k := hscan_byte k hks hkne
      have hkv : byte s k = s.val[k].val := Aegis.BuddyStrings.Dev.byte_eq_val s k hks
      have hkgv : byte goal k = goal.val[k].val := Aegis.BuddyStrings.Dev.byte_eq_val goal k hkg
      rw [hkv, hkgv] at hbe
      exact UScalar.val_eq_imp_iff.mpr hbe
    -- Define k₀ as Usize
    set k0 : Std.Usize := ⟨a, ha_bnd⟩ with hk0_def
    have hk0_val : k0.val = a := rfl
    have ha_lt_g : a < goal.val.length := by rw [← hlen]; exact ha_lt
    -- s[k0] ≠ goal[k0]
    have hdiff0 : s.val[a]'ha_lt ≠ goal.val[a]'ha_lt_g := by
      intro he
      apply ha_diff
      have hbe : byte s a = byte goal a := by
        show (s.val.map (fun b => b.val)).getD a 0
            = (goal.val.map (fun b => b.val)).getD a 0
        rw [Aegis.BuddyStrings.Dev.byte_eq_val s a ha_lt,
          Aegis.BuddyStrings.Dev.byte_eq_val goal a ha_lt_g]
        exact congrArg (fun x => x.val) he
      exact hbe
    -- no diff outside a in [0, n): for loop0Search we need scans from index 0
    have hscan0 : ∀ k, 0 ≤ k → k < n.val → k ≠ k0.val →
        ∀ (hks : k < s.val.length) (hkg : k < goal.val.length),
          s.val[k]'hks = goal.val[k]'hkg := by
      intro k _ hkn hkne hks hkg
      apply hscan_val k hks
      intro hka
      exact hkne (by rw [hk0_val]; exact hka)
    -- Run loop0 from index 0 with first = n
    obtain ⟨m, hm1, hm2, hmeq, hm3, hm4⟩ :=
      Aegis.BuddyStrings.Dev.loop0_search s goal n n (0#usize)
        hn hn2 hn_max rfl (by simp)
    -- m.val = a: the unique diff index
    have hma : m.val = a := by
      -- a is a diff index with a < n.val
      have ha_n : a < n.val := by rw [hn]; exact ha_lt
      -- m.val < n.val (else no diff at a contradicts hm4)
      have hmlt : m.val < n.val := by
        by_contra hc
        have hge : n.val ≤ m.val := by omega
        -- then a < m.val and a < n.val, so hm4 forces s[a]=goal[a], contradiction
        have ha_lt_m : a < m.val := lt_of_lt_of_le ha_n hge
        have ha_lt_n' : a < n.val := ha_n
        have hae := hm4 a (Nat.zero_le a) ha_lt_m ha_lt_n'
          (by rw [← hn]; exact ha_lt) ha_lt_g
        apply ha_diff
        show (s.val.map (fun b => b.val)).getD a 0
            = (goal.val.map (fun b => b.val)).getD a 0
        rw [Aegis.BuddyStrings.Dev.byte_eq_val s a ha_lt,
          Aegis.BuddyStrings.Dev.byte_eq_val goal a ha_lt_g]
        exact congrArg (fun x => x.val) hae
      have hmsn : m.val < s.val.length := by rw [← hn]; omega
      have hmgn : m.val < goal.val.length := by rw [← hn2]; omega
      -- m.val is a diff index, so = a
      have hm_diff : s.val[m.val]'hmsn ≠ goal.val[m.val]'hmgn := hm3 hmlt hmsn hmgn
      -- uniqueness: m.val = a
      by_contra hne
      have hmd : byte s m.val ≠ byte goal m.val := by
        intro hc
        apply hm_diff
        have hkv : byte s m.val = s.val[m.val].val :=
          Aegis.BuddyStrings.Dev.byte_eq_val s m.val hmsn
        have hkgv : byte goal m.val = goal.val[m.val].val :=
          Aegis.BuddyStrings.Dev.byte_eq_val goal m.val hmgn
        rw [hkv, hkgv] at hc
        exact UScalar.val_eq_imp_iff.mpr hc
      have := ha_unique m.val hmsn hmd
      exact hne this
    -- Now apply loop1 with first = k0 = a, second = n
    have hloop1 : buddy_strings_loop1 s goal n k0 n (0#usize) = ok n := by
      have := Aegis.BuddyStrings.Dev.loop1_search s goal n k0 n (0#usize)
        hn hn2 hn_max rfl (by simp)
        (by
          intro k hk1 hk2 hk3 hks hkg
          have hk_ne_a : k ≠ a := by
            intro hka; apply hk3; rw [hk0_val]; exact hka
          exact hscan_val k hks hkg hk_ne_a)
      exact this
    -- Now apply loop2 with first = k0, second = n, has_third = false
    have hloop2 : buddy_strings_loop2 s goal n k0 n false (0#usize) = ok false := by
      have := Aegis.BuddyStrings.Dev.loop2_search s goal n k0 n false (0#usize)
        hn hn2 hn_max rfl rfl (by simp)
        (by
          intro k hk1 hk2 hk3 hk4 hks hkg
          have hk_ne_a : k ≠ a := by
            intro hka; apply hk3; rw [hk0_val]; exact hka
          exact hscan_val k hks hkg hk_ne_a)
      exact this
    -- Trace the main function.  We compute `buddy_strings s goal = ok false`.
    -- First: loop0 returns k0.
    have hmk0 : m = k0 := by
      apply UScalar.val_eq_imp_iff.mpr; rw [hma, hk0_val]
    have h0 : buddy_strings_loop0 s goal n n (0#usize) = ok k0 := by
      rw [hmeq, hmk0]
    -- n = Slice.len goal, so the length-equality branch is taken.
    have hni : n = (Slice.len goal : Std.Usize) := by
      apply UScalar.val_eq_imp_iff.mpr
      show n.val = (Slice.len goal).val
      have : (Slice.len goal).val = goal.val.length := rfl
      rw [this, hn, hlen]
    -- Compute the full do-block.
    have hk0n : k0 ≠ n := by
      intro he
      have : k0.val = n.val := by rw [he]
      rw [hk0_val, hn] at this
      omega
    have hslen : Slice.len s = n := by
      apply UScalar.val_eq_imp_iff.mpr
      show (Slice.len s).val = n.val
      have h1 : (Slice.len s).val = s.val.length := rfl
      rw [h1, hn]
    have hglendef : (Slice.len goal).val = goal.val.length := rfl
    have hlen_eq : Slice.len s = Slice.len goal := by
      apply UScalar.val_eq_imp_iff.mpr
      rw [hglendef]
      show s.val.length = goal.val.length
      exact hlen
    have hbad : buddy_strings s goal = ok false := by
      conv_lhs => unfold buddy_strings
      rw [if_neg (by
        rw [hlen_eq]; simp)]
      rw [hslen, h0]
      simp only [bind_ok]
      rw [hloop1]
      simp only [bind_ok]
      rw [hloop2]
      have hkn : (k0 != n) = true := by simp [hk0n]
      simp only [bind_ok]
      rw [if_neg (show ¬ ((false : Bool) = true) by simp),
        if_neg (show ¬ ((n != n : Bool) = true) by simp),
        if_pos hkn]
    rw [hbad] at hmain
    simp only [Result.ok.injEq] at hmain
    exact hmain.symm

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
