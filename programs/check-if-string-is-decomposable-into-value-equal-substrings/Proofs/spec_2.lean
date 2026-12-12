import Aegis.IsDecomposable.Code.Funs

/-
Proof of `spec_2` (check-if-string-is-decomposable-into-value-equal-substrings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsDecomposable.Total

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.IsDecomposable

/-- One unfolding step of an Aeneas `loop`. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x =
      body x >>= fun r => match r with
        | cont x' => loop body x'
        | done x => ok x := by
  unfold loop
  conv_lhs => unfold loop
  rfl

/-- The inner loop body, after a `continue`, restarts the loop at the given value. -/
theorem inner_loop_cont (s : Slice Std.U8) (n i j : Std.Usize) (a : Std.Usize)
    (ha : j + 1#usize = ok a) :
    ((do let j1 ← j + 1#usize; ok (cont j1)) :
        Result (ControlFlow Std.Usize Std.Usize)) >>= (fun r => match r with
          | cont x' => loop (fun j1 => is_decomposable_loop0_loop0.body s n i j1) x'
          | done x => ok x) =
      loop (fun j1 => is_decomposable_loop0_loop0.body s n i j1) a := by
  rw [ha]
  rw [show (do let j1 ← ok a; ok (cont j1) :
        Result (ControlFlow Std.Usize Std.Usize)) = ok (cont a) from bind_tc_ok a (fun j1 => ok (cont j1))]
  exact bind_tc_ok (cont a) (fun r => match r with
          | cont x' => loop (fun j1 => is_decomposable_loop0_loop0.body s n i j1) x'
          | done x => ok x)

/-- In-bounds indexing returns the element. -/
theorem index_usize_eq_ok {α : Type} (s : Slice α) (j : Usize) (h : j.val < s.len) :
    s.index_usize j = ok (s[j]) := by
  unfold Aeneas.Std.Slice.index_usize
  have h2 : (j : ℕ) < (Slice.val s).length := h
  simp only [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (l := Slice.val s) (i := (j : ℕ)) h2]
  rfl

/-- Adding one to a Usize stays in bounds and returns `ok`. -/
theorem usize_add_one_eq_ok (j : Std.Usize)
    (h : j.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    j + 1#usize = ok (⟨j.val + 1, h⟩) := by
  rw [show j + 1#usize = UScalar.add j (1#usize) from rfl]
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk
  simp only [Aeneas.Std.UScalar.tryMkOpt, Aeneas.Std.UScalar.check_bounds]
  have hb : decide ((↑j + ↑1#usize : ℕ) < 2 ^ UScalarTy.Usize.numBits) = true := by
    simp only [show (↑1#usize : ℕ) = 1 from rfl, decide_eq_true_eq]
    exact h
  rw [dif_pos hb]
  rfl

/-- Subtraction of two sizes, when `b ≤ a`, returns `ok` with the expected value. -/
theorem usize_sub_eq_ok (a b : Std.Usize) (h : b.val ≤ a.val) :
    (a - b : Result Std.Usize) =
      ok (⟨a.val - b.val, by have := UScalar.hmax a; omega⟩ : Std.Usize) := by
  show a.sub b = _
  unfold Aeneas.Std.UScalar.sub
  rw [if_neg (by simp only [not_lt]; exact h)]
  congr 1
  have hmax := UScalar.hmax a
  have hlt : a.val - b.val < 2 ^ UScalarTy.Usize.numBits := by omega
  have := BitVec.ofNat_finVal (w := UScalarTy.Usize.numBits)
    (⟨a.val - b.val, hlt⟩ : Fin (2 ^ UScalarTy.Usize.numBits))
  rw [← this]

/-- Modulo by a nonzero size returns `ok` with the expected value. -/
theorem usize_mod_eq_ok (a b : Std.Usize) (hb : b.val ≠ 0) :
    (a % b : Result Std.Usize) =
      ok (⟨a.val % b.val, by
        have ha := UScalar.hmax a
        exact lt_of_le_of_lt (Nat.mod_le a.val b.val) ha⟩ : Std.Usize) := by
  show a.rem b = _
  unfold Aeneas.Std.UScalar.rem
  rw [if_pos (by simpa using hb)]
  congr 1

/-- The inner loop always returns `ok`, fuel-indexed. -/
theorem inner_ok_fuel (s : Slice Std.U8) (n : Std.Usize) (hn : n.val ≤ s.len)
    (i : Std.Usize) (hi : i.val < n.val) :
    ∀ (k : ℕ) (j : Std.Usize), j.val ≤ n.val → n.val - j.val ≤ k →
      ∃ v, is_decomposable_loop0_loop0 s n i j = ok v ∧ v.val ≤ n.val ∧
        j.val ≤ v.val := by
  intro k
  induction k with
  | zero =>
    intro j hj hk
    -- n.val - j.val ≤ 0 and j.val ≤ n.val forces j.val = n.val, so ¬ j < n
    have hjn : ¬ (j < n) := by
      rw [UScalar.lt_equiv] at *
      omega
    rw [is_decomposable_loop0_loop0.eq_def, loop_step,
      is_decomposable_loop0_loop0.body.eq_def, if_neg hjn]
    exact ⟨j, by simp, hj, le_rfl⟩
  | succ k ih =>
    intro j hj hk
    rw [is_decomposable_loop0_loop0.eq_def, loop_step,
      is_decomposable_loop0_loop0.body.eq_def]
    by_cases hjn : j < n
    · -- j < n: index both s[j] and s[i]
      rw [if_pos hjn]
      have hjn' : j.val < s.len.val := lt_of_lt_of_le (by rw [UScalar.lt_equiv] at hjn; exact hjn) hn
      have hin : i.val < s.len.val := lt_of_lt_of_le hi hn
      rw [index_usize_eq_ok s j hjn', index_usize_eq_ok s i hin]
      simp only [bind_ok]
      by_cases heq : s[j] = s[i]
      · -- continue with j+1
        rw [if_pos heq]
        -- goal: ∃ v, (do j1 ← j+1#usize; ok(cont j1)) >>= match = ok v
        have hjv : j.val < n.val := by rw [UScalar.lt_equiv] at hjn; exact hjn
        have hjlt : j.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have := UScalar.hmax n; omega
        have ha : j + 1#usize = ok (⟨j.val + 1, hjlt⟩) := usize_add_one_eq_ok j hjlt
        have hj1le : (⟨j.val + 1, hjlt⟩ : Std.Usize).val ≤ n.val := by
          show j.val + 1 ≤ n.val; omega
        have hfuel : n.val - (⟨j.val + 1, hjlt⟩ : Std.Usize).val ≤ k := by
          show n.val - (j.val + 1) ≤ k; omega
        obtain ⟨v, hv, hvle, hvge⟩ := ih (⟨j.val + 1, hjlt⟩) hj1le hfuel
        refine ⟨v, ?_, hvle, ?_⟩
        · rw [ha]; simp only [bind_ok]; rw [bind_tc_ok]; exact hv
        · have hh : (⟨j.val + 1, hjlt⟩ : Std.Usize).val = j.val + 1 := rfl
          omega
      · -- done
        rw [if_neg heq]
        exact ⟨j, by simp, hj, le_rfl⟩
    · -- j ≥ n: terminate immediately
      rw [if_neg hjn]
      exact ⟨j, by simp, hj, le_rfl⟩

/-- The inner loop always returns `ok`. -/
theorem inner_ok (s : Slice Std.U8) (n : Std.Usize) (hn : n.val ≤ s.len)
    (i j : Std.Usize) (hi : i.val < n.val) (hj : j.val ≤ n.val) :
    ∃ v, is_decomposable_loop0_loop0 s n i j = ok v ∧ v.val ≤ n.val ∧ j.val ≤ v.val :=
  inner_ok_fuel s n hn i hi (n.val - j.val) j hj le_rfl

/-- The outer loop always returns `ok`, fuel-indexed. -/
theorem outer_ok_fuel (s : Slice Std.U8) (n : Std.Usize) (hn : n.val ≤ s.len) :
    ∀ (k : ℕ) (state : Bool × Bool × Std.Usize),
      state.2.2.val ≤ n.val → n.val - state.2.2.val ≤ k →
        ∃ v, is_decomposable_loop0 s n state.1 state.2.1 state.2.2 = ok v := by
  intro k
  induction k with
  | zero =>
    intro state hle hk
    -- n.val - i1.val ≤ 0 and i1.val ≤ n.val force i1.val = n.val, so ¬ i1 < n
    have hlt : ¬ (state.2.2 < n) := by
      rw [UScalar.lt_equiv] at *; omega
    rw [is_decomposable_loop0.eq_def, loop_step]
    dsimp only
    rw [is_decomposable_loop0.body.eq_def, if_neg hlt]
    exact ⟨(state.1, state.2.1), by simp⟩
  | succ k ih =>
    intro state hle hk
    rw [is_decomposable_loop0.eq_def, loop_step]
    dsimp only
    rw [is_decomposable_loop0.body.eq_def]
    by_cases hlt : state.2.2 < n
    · -- i1 < n: run the inner loop
      rw [if_pos hlt]
      -- let j ← i1 + 1#usize
      have hi1lt : state.2.2.val < n.val := by rw [UScalar.lt_equiv] at hlt; exact hlt
      have hjlt : state.2.2.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have := UScalar.hmax n; omega
      have ha : state.2.2 + 1#usize = ok (⟨state.2.2.val + 1, hjlt⟩) :=
        usize_add_one_eq_ok state.2.2 hjlt
      rw [ha]
      -- let j1 ← inner loop s n i1 j
      have hj_le : (⟨state.2.2.val + 1, hjlt⟩ : Std.Usize).val ≤ n.val := by
        show state.2.2.val + 1 ≤ n.val; omega
      obtain ⟨j1, hj1eq, hj1le, hj1ge⟩ := inner_ok s n hn state.2.2
        (⟨state.2.2.val + 1, hjlt⟩ : Std.Usize) hi1lt hj_le
      -- j1 ≥ i1+1, so fuel decreases
      have hj1ge' : state.2.2.val + 1 ≤ j1.val := hj1ge
      have hfuel : n.val - j1.val ≤ k := by omega
      -- reduce the inner loop bind
      simp only [bind_ok]
      rw [hj1eq]
      simp only [bind_ok]
      -- reduce the subtraction bind
      have hsub := usize_sub_eq_ok j1 state.2.2 (by omega)
      rw [hsub]
      simp only [bind_ok]
      -- reduce the modulo bind
      have hmod := usize_mod_eq_ok (⟨j1.val - state.2.2.val, by
        have := UScalar.hmax j1; omega⟩ : Std.Usize) (3#usize) (by decide)
      rw [hmod]
      simp only [bind_ok]
      -- the outer match on `ok (cont w)` reduces to the loop body at w
      -- abbreviations for the two boolean components of the state
      set b2 := state.1 with hb2
      set ok2 := state.2.1 with hok2
      split_ifs with hr1 hr2 hb hb
      · -- rem = 1
        obtain ⟨v, hv⟩ := ih (b2, false, j1) hj1le hfuel
        exact ⟨v, by rw [bind_tc_ok]; exact hv⟩
      · -- rem = 2, have_two = true
        obtain ⟨v, hv⟩ := ih (b2, false, j1) hj1le hfuel
        exact ⟨v, by rw [bind_tc_ok]; exact hv⟩
      · -- rem = 2, have_two = false
        obtain ⟨v, hv⟩ := ih (true, ok2, j1) hj1le hfuel
        exact ⟨v, by rw [bind_tc_ok]; exact hv⟩
      · -- else
        obtain ⟨v, hv⟩ := ih (b2, ok2, j1) hj1le hfuel
        exact ⟨v, by rw [bind_tc_ok]; exact hv⟩
    · -- i1 ≥ n: terminate
      rw [if_neg hlt]
      exact ⟨(state.1, state.2.1), by simp⟩

/-- The outer loop always returns `ok`. -/
theorem outer_ok (s : Slice Std.U8) :
    ∃ v, is_decomposable_loop0 s (Slice.len s) false true 0#usize = ok v := by
  refine outer_ok_fuel s (Slice.len s) le_rfl (Slice.len s).val (false, true, 0#usize) ?_ ?_
  · simp
  · simp

/-- `is_decomposable` always returns `ok` (totality). -/
theorem is_decomposable_eq_ok (s : Slice Std.U8) :
    ∃ r : Bool, is_decomposable s = ok r := by
  obtain ⟨v, hv⟩ := outer_ok s
  refine ⟨(fun p => if p.2 then p.1 else false) v, ?_⟩
  conv_lhs => rw [is_decomposable]
  rw [hv]
  cases v with
  | mk have_two ok1 =>
    simp only [bind_ok]
    by_cases h : ok1
    · simp [if_pos h]
    · simp [if_neg h]

end Aegis.IsDecomposable

end -- Aegis.IsDecomposable.Total

/-!
# Specifications of `Aegis.IsDecomposable.is_decomposable`

LeetCode problem `check-if-string-is-decomposable-into-value-equal-substrings`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.IsDecomposable

  def IsDigit (b : Std.U8) : Prop := 48 ≤ b.val ∧ b.val ≤ 57

  def runScan (cur : Option (Std.U8 × ℕ)) (acc : List ℕ) : List Std.U8 → List ℕ
    | [] =>
        match cur with
        | some (_, k) => acc ++ [k]
        | none => acc
    | b :: rest =>
        match cur with
        | some (c, k) =>
            if b = c then runScan (some (c, k + 1)) acc rest
            else runScan (some (b, 1)) (acc ++ [k]) rest
        | none => runScan (some (b, 1)) acc rest

  def RunLens (l : List Std.U8) : List ℕ := runScan none [] l

  def FlatOn (l : List Std.U8) (a b : ℕ) : Prop :=
    ∀ (hb : b ≤ l.length) (i : ℕ) (hi : a ≤ i) (hi' : i < b)
      (j : ℕ) (hj : a ≤ j) (hj' : j < b),
      l[i]'(by omega) = l[j]'(by omega)

  def IsMaximalRun (l : List Std.U8) (a b : ℕ) : Prop :=
    a < b ∧ b ≤ l.length ∧ FlatOn l a b ∧
      (∀ (ha : 0 < a) (hb : a < l.length), l[a - 1]'(by omega) ≠ l[a]'hb) ∧
      (∀ (hb : b < l.length), l[b]'hb ≠ l[b - 1]'(by omega))

  def AllEqual (l : List Std.U8) : Prop :=
    ∀ (i : ℕ) (hi : i < l.length) (j : ℕ) (hj : j < l.length), l[i]'hi = l[j]'hj

  def BlockLens (bs : List ℕ) : List ℕ := (bs.zip (bs.drop 1)).map (fun p => p.2 - p.1)

  /-- Whenever the function returns a result r, r = true if and only if the following holds. Let L_0, L_1, ..., L_{m-1} be the lengths, in order, of all maximal runs of s, where a run is a nonempty interval [l,u) of indices with s[l] = s[l+1] = ... = s[u-1], with l = 0 or s[l-1] != s[l], and with u = len(s) or s[u] != s[u-1]. Then exactly one of the numbers L_0, ..., L_{m-1} is congruent to 2 modulo 3, and every other number among them is congruent to 0 modulo 3.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_1 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
        (r = true ↔
          (RunLens s.val).countP (fun L => L % 3 == 2) = 1 ∧
            ∀ L ∈ RunLens s.val, L % 3 = 2 ∨ L % 3 = 0) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
          (r = true ↔
            (RunLens s.val).countP (fun L => L % 3 == 2) = 1 ∧
              ∀ L ∈ RunLens s.val, L % 3 = 2 ∨ L % 3 = 0)) := by
    sorry

  /-- For every s satisfying the preconditions, the function returns a result r (it does not fail).
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_2 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)) :
      ∃ r : Bool, Aegis.IsDecomposable.is_decomposable s = ok r :=
  Aegis.IsDecomposable.is_decomposable_eq_ok s

  theorem spec_2_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)), ∃ r : Bool, Aegis.IsDecomposable.is_decomposable s = ok r) := by
    sorry

  /-- Whenever the function returns a result r and r = true, len(s) mod 3 = 2.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_3 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r → r = true →
        s.val.length % 3 = 2 := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r → r = true →
          s.val.length % 3 = 2) := by
    sorry

  /-- Whenever the function returns a result r and r = true, there exists an integer a with 0 <= a such that 3*a + 1 < len(s) and s[3*a] = s[3*a+1].
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_4 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r → r = true →
        ∃ (a : ℕ) (ha : 3 * a + 1 < s.val.length),
          s.val[3 * a]'(by omega) = s.val[3 * a + 1]'ha := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r → r = true →
          ∃ (a : ℕ) (ha : 3 * a + 1 < s.val.length),
            s.val[3 * a]'(by omega) = s.val[3 * a + 1]'ha) := by
    sorry

  /-- Whenever the function returns a result r and len(s) = 2, r = true if and only if s[0] = s[1].
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_5 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (hlen2 : s.val.length = 2) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
        (r = true ↔ s.val[0]'(by omega) = s.val[1]'(by omega)) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (hlen2 : s.val.length = 2), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
          (r = true ↔ s.val[0]'(by omega) = s.val[1]'(by omega))) := by
    sorry

  /-- Whenever the function returns a result r and len(s) = 5, r = true if and only if either (s[0] = s[1] and s[2] = s[3] and s[3] = s[4]) or (s[0] = s[1] and s[1] = s[2] and s[3] = s[4]).
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_6 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (hlen5 : s.val.length = 5) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
        (r = true ↔
          (s.val[0]'(by omega) = s.val[1]'(by omega) ∧
              s.val[2]'(by omega) = s.val[3]'(by omega) ∧
              s.val[3]'(by omega) = s.val[4]'(by omega)) ∨
            (s.val[0]'(by omega) = s.val[1]'(by omega) ∧
              s.val[1]'(by omega) = s.val[2]'(by omega) ∧
              s.val[3]'(by omega) = s.val[4]'(by omega))) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (hlen5 : s.val.length = 5), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
          (r = true ↔
            (s.val[0]'(by omega) = s.val[1]'(by omega) ∧
                s.val[2]'(by omega) = s.val[3]'(by omega) ∧
                s.val[3]'(by omega) = s.val[4]'(by omega)) ∨
              (s.val[0]'(by omega) = s.val[1]'(by omega) ∧
                s.val[1]'(by omega) = s.val[2]'(by omega) ∧
                s.val[3]'(by omega) = s.val[4]'(by omega)))) := by
    sorry

  /-- If all bytes of s are equal, then whenever the function returns a result r, r = true if and only if len(s) mod 3 = 2.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_7 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (heq : AllEqual s.val) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
        (r = true ↔ s.val.length % 3 = 2) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (heq : AllEqual s.val), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
          (r = true ↔ s.val.length % 3 = 2)) := by
    sorry

  /-- If s has a maximal interval [l,u) with 0 <= l < u <= len(s) such that s[l] = s[l+1] = ... = s[u-1], and no byte immediately before l (if any) equals s[l], and no byte immediately after u-1 (if any) equals s[u-1], and L = u - l satisfies L mod 3 = 1, then whenever the function returns a result res, res = false.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_8 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (l u : ℕ) (hrun : IsMaximalRun s.val l u) (hmod : (u - l) % 3 = 1) :
      ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = false := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (l u : ℕ) (hrun : IsMaximalRun s.val l u) (hmod : (u - l) % 3 = 1), ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = false) := by
    sorry

  /-- If s has two distinct maximal intervals [l,u) and [l',u') of the same type (all bytes inside each interval are equal and neither interval can be extended), whose lengths L = u - l and L' = u' - l' both satisfy L mod 3 = 2 and L' mod 3 = 2, then whenever the function returns a result res, res = false.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_9 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (l u l' u' : ℕ) (hrun : IsMaximalRun s.val l u) (hrun' : IsMaximalRun s.val l' u')
      (hne : (l, u) ≠ (l', u'))
      (hmod : (u - l) % 3 = 2) (hmod' : (u' - l') % 3 = 2) :
      ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = false := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (l u l' u' : ℕ) (hrun : IsMaximalRun s.val l u) (hrun' : IsMaximalRun s.val l' u')
        (hne : (l, u) ≠ (l', u'))
        (hmod : (u - l) % 3 = 2) (hmod' : (u' - l') % 3 = 2), ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = false) := by
    sorry

  /-- Whenever the function returns a result res and res = true, there exist an integer k >= 1 and indices 0 = b_0 < b_1 < ... < b_k = len(s) such that for every t with 0 <= t < k, all bytes s[b_t], s[b_t+1], ..., s[b_{t+1}-1] are equal, the length b_{t+1}-b_t is either 2 or 3, and exactly one t has b_{t+1}-b_t = 2 (all other t have b_{t+1}-b_t = 3).
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_10 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)) :
      ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = true →
        ∃ bs : List ℕ,
          2 ≤ bs.length ∧
            bs.head? = some 0 ∧
            bs.getLast? = some s.val.length ∧
            bs.Pairwise (· < ·) ∧
            (∀ p ∈ bs.zip (bs.drop 1), FlatOn s.val p.1 p.2) ∧
            (∀ L ∈ BlockLens bs, L = 2 ∨ L = 3) ∧
            (BlockLens bs).countP (fun L => L == 2) = 1 := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)), ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = true →
          ∃ bs : List ℕ,
            2 ≤ bs.length ∧
              bs.head? = some 0 ∧
              bs.getLast? = some s.val.length ∧
              bs.Pairwise (· < ·) ∧
              (∀ p ∈ bs.zip (bs.drop 1), FlatOn s.val p.1 p.2) ∧
              (∀ L ∈ BlockLens bs, L = 2 ∨ L = 3) ∧
              (BlockLens bs).countP (fun L => L == 2) = 1) := by
    sorry

  /-- If for every i with 0 <= i < len(s) - 1, s[i] = s[i+1] if and only if t[i] = t[i+1], then whenever is_decomposable(s) returns res_s and is_decomposable(t) returns res_t, res_s = res_t.
    Preconditions: 1 <= len(s) <= 1000, 1 <= len(t) <= 1000, len(s) = len(t), and every byte of s and of t is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_11 (s t : Slice Std.U8)
      (hs : 1 ≤ s.val.length) (hs' : s.val.length ≤ 1000)
      (ht : 1 ≤ t.val.length) (ht' : t.val.length ≤ 1000)
      (hlen : s.val.length = t.val.length)
      (hdigs : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (hdigt : ∀ (i : ℕ) (hi : i < t.val.length), IsDigit (t.val[i]'hi))
      (hadj : ∀ (i : ℕ) (hi : i + 1 < s.val.length),
        (s.val[i]'(by omega) = s.val[i + 1]'hi ↔
          t.val[i]'(by omega) = t.val[i + 1]'(by omega))) :
      ∀ (res_s res_t : Bool),
        Aegis.IsDecomposable.is_decomposable s = ok res_s →
          Aegis.IsDecomposable.is_decomposable t = ok res_t → res_s = res_t := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (s t : Slice Std.U8)
        (hs : 1 ≤ s.val.length) (hs' : s.val.length ≤ 1000)
        (ht : 1 ≤ t.val.length) (ht' : t.val.length ≤ 1000)
        (hlen : s.val.length = t.val.length)
        (hdigs : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (hdigt : ∀ (i : ℕ) (hi : i < t.val.length), IsDigit (t.val[i]'hi))
        (hadj : ∀ (i : ℕ) (hi : i + 1 < s.val.length),
          (s.val[i]'(by omega) = s.val[i + 1]'hi ↔
            t.val[i]'(by omega) = t.val[i + 1]'(by omega))), ∀ (res_s res_t : Bool),
          Aegis.IsDecomposable.is_decomposable s = ok res_s →
            Aegis.IsDecomposable.is_decomposable t = ok res_t → res_s = res_t) := by
    sorry

  /-- Whenever is_decomposable(s) returns res_s and is_decomposable(t) returns res_t, res_s = res_t.
    Preconditions: 1 <= len(s) <= 1000, every byte of s is an ASCII digit, and t is the byte sequence of length len(s) with t[i] = s[len(s)-1-i] for every 0 <= i < len(s). -/
  theorem spec_12 (s t : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (hlen_t : t.val.length = s.val.length)
      (htrev : ∀ (i : ℕ) (hi : i < t.val.length),
        t.val[i]'hi = s.val[s.val.length - 1 - i]'(by omega)) :
      ∀ (res_s res_t : Bool),
        Aegis.IsDecomposable.is_decomposable s = ok res_s →
          Aegis.IsDecomposable.is_decomposable t = ok res_t → res_s = res_t := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (s t : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (hlen_t : t.val.length = s.val.length)
        (htrev : ∀ (i : ℕ) (hi : i < t.val.length),
          t.val[i]'hi = s.val[s.val.length - 1 - i]'(by omega)), ∀ (res_s res_t : Bool),
          Aegis.IsDecomposable.is_decomposable s = ok res_s →
            Aegis.IsDecomposable.is_decomposable t = ok res_t → res_s = res_t) := by
    sorry

  end AegisSpec.IsDecomposable
