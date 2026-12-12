import Aegis.CanSplitArray.Code.Funs

/-
Proof of `spec_2` (check-if-it-is-possible-to-split-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.CanSplitArray.can_split_array`

LeetCode problem `check-if-it-is-possible-to-split-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.CanSplitArray

namespace AegisSpec.CanSplitArray

def InRange (l : List I64) (lo hi : ℤ) : Prop :=
  ∀ (i : ℕ) (h : i < l.length), lo ≤ (l[i]'h).val ∧ (l[i]'h).val ≤ hi

def AdjacentSumAtLeast (l : List I64) (m : I64) : Prop :=
  ∃ (i : ℕ) (h : i < l.length - 1),
    m.val ≤ (l[i]'(by omega)).val + (l[i+1]'(by omega)).val

def AdjacentSumsBelow (l : List I64) (m : I64) : Prop :=
  ∀ (i : ℕ) (h : i < l.length - 1),
    (l[i]'(by omega)).val + (l[i+1]'(by omega)).val < m.val

/-- Whenever can_split_array nums m returns a result r, r = true if and only if either n <= 2, or there exists an integer i with 0 <= i < n - 1 such that nums[i] + nums[i + 1] >= m.
  Preconditions: Let n = len(nums). 1 <= n <= 100; for every i with 0 <= i < n, 1 <= nums[i] <= 100; and 1 <= m <= 200. -/
theorem spec_1 (nums : Slice I64) (m : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200) :
    ∀ r, can_split_array nums m = ok r →
      (r = true ↔ nums.val.length ≤ 2 ∨ AdjacentSumAtLeast nums.val m) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice I64) (m : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200), ∀ r, can_split_array nums m = ok r →
      (r = true ↔ nums.val.length ≤ 2 ∨ AdjacentSumAtLeast nums.val m)) := by
  sorry

open Aeneas.Std in
theorem index_usize_eq_ok {α : Type} (v : Slice α) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok (v.val[i.val]) := by
  unfold Slice.index_usize
  show (match v.val[i.val]? with | none => fail _ | some x => ok x) = _
  have : v.val[i.val]? = some (v.val[i.val]) :=
    (List.getElem?_eq_some_getElem_iff h).mpr trivial
  rw [this]

open Aeneas.Std in
/-- `tryMk` on a value below the bound yields `ok (ofNatCore ..)`. -/
theorem UScalar_tryMk_eq_ok {ty : UScalarTy} (a : ℕ) (h : a < 2 ^ ty.numBits) :
    UScalar.tryMk ty a = ok (UScalar.ofNatCore a h) := by
  unfold UScalar.tryMk UScalar.tryMkOpt
  simp only [UScalar.check_bounds, decide_eq_true_eq]
  rw [dif_pos h]
  rfl

open Aeneas.Std in


theorem one_usize_val : (1#usize : UScalar UScalarTy.Usize).val = 1 := by
  rfl

open Aeneas.Std in
/-- `tryMk` of a value within range yields `ok` of a scalar with the same value. -/
theorem IScalar_tryMk_eq_ok {ty : IScalarTy} (hpos : 1 ≤ ty.numBits) (x : ℤ)
    (h0 : 0 ≤ x) (h : x < 2 ^ (ty.numBits - 1)) :
    ∃ y : IScalar ty, IScalar.tryMk ty x = ok y ∧ y.val = x := by
  have hbound : -2 ^ (ty.numBits - 1) ≤ x ∧ x < 2 ^ (ty.numBits - 1) := by
    refine ⟨?_, h⟩
    have : (0:ℤ) ≤ 2 ^ (ty.numBits - 1) := by positivity
    linarith
  unfold IScalar.tryMk IScalar.tryMkOpt
  simp only [IScalar.check_bounds, decide_eq_true_eq]
  rw [dif_pos (by simpa using hbound)]
  refine ⟨IScalar.ofIntCore x (by simpa using hbound), rfl, ?_⟩
  have hlt : x < 2 ^ ty.numBits := by
    have : 2 ^ (ty.numBits - 1) ≤ 2 ^ ty.numBits := by
      apply pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [h]
  show (IScalar.ofIntCore x hbound).bv.toInt = x
  have hval : ((IScalar.ofIntCore x hbound).bv).toNat = x.toNat := by
    show (x % 2 ^ ty.numBits).toNat = x.toNat
    rw [Int.emod_eq_of_lt h0 (by exact hlt)]
  have hxlt : x.toNat < 2 ^ (ty.numBits - 1) := by
    have h2 : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h0
    have : (x.toNat : ℤ) < 2 ^ (ty.numBits - 1) := by rw [h2]; exact h
    exact_mod_cast this
  have hsplit : 2 ^ ty.numBits = 2 * 2 ^ (ty.numBits - 1) := by
    conv_lhs => rw [show ty.numBits = (ty.numBits - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hlt2 : 2 * ((IScalar.ofIntCore x hbound).bv).toNat < 2 ^ ty.numBits := by
    rw [hval, hsplit]
    have hxlt' : x.toNat < 2 ^ (ty.numBits - 1) := hxlt
    omega
  rw [BitVec.toInt_eq_toNat_of_lt hlt2, hval, Int.toNat_of_nonneg h0]

open Aeneas.Std in
/-- Addition of two `IScalar I64` whose values lie in range succeeds. -/
theorem IScalar_add_eq_ok (a b : IScalar IScalarTy.I64)
    (ha : a.val < 2 ^ 62) (hb : b.val < 2 ^ 62)
    (ha2 : (0:ℤ) ≤ a.val) (hb2 : (0:ℤ) ≤ b.val) :
    ∃ y : IScalar IScalarTy.I64, IScalar.add a b = ok y ∧ y.val = a.val + b.val := by
  have hbound : a.val + b.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    have h64 : IScalarTy.I64.numBits = 64 := rfl
    rw [h64]
    norm_num
    linarith
  have h0 : (0:ℤ) ≤ a.val + b.val := by linarith
  have hpos : 1 ≤ IScalarTy.I64.numBits := by norm_num
  obtain ⟨y, hy, hyv⟩ := IScalar_tryMk_eq_ok hpos (a.val + b.val) h0 hbound
  exact ⟨y, hy, hyv⟩

open Aeneas.Std in
/-- Addition of two `UScalar Usize` below the bound succeeds. -/
theorem UScalar_add_eq_ok (x y : UScalar UScalarTy.Usize)
    (h : x.val + y.val < 2 ^ (UScalarTy.Usize).numBits) :
    x + y = ok (UScalar.ofNatCore (x.val + y.val) h) := by
  show UScalar.add x y = _
  unfold UScalar.add
  exact UScalar_tryMk_eq_ok _ h

open Aeneas.Std in
/-- One iteration of the loop body, when the starting index is in range, returns `ok v`
    for some control-flow value `v`; if `v = cont j` then `j = i + 1` and that index is
    still in range. -/
theorem body_spec (nums : Slice I64) (m : I64) (n : Usize) (i : Usize)
    (hi : i.val < n.val) (hn : n.val ≤ 100) (hn_len : n.val ≤ nums.val.length)
    (h_bounds : ∀ (k : ℕ) (h : k < nums.val.length),
      (nums.val[k]'h).val < 2 ^ 62 ∧ (0:ℤ) ≤ (nums.val[k]'h).val) :
    ∃ v : ControlFlow Usize Bool,
      can_split_array_loop.body nums m n i = ok v ∧
      (∀ j, v = ControlFlow.cont j → (j : Usize).val = i.val + 1 ∧ (j : Usize).val < n.val) := by
  have hnumbits : 32 ≤ (UScalarTy.Usize).numBits := by
    show 32 ≤ System.Platform.numBits; exact System.Platform.le_numBits
  have hbound : i.val + 1 < 2 ^ (UScalarTy.Usize).numBits := by
    have : (100 : ℕ) < 2 ^ 32 := by norm_num
    calc i.val + 1 ≤ n.val := by omega
      _ ≤ 100 := hn
      _ < 2 ^ 32 := this
      _ ≤ 2 ^ (UScalarTy.Usize).numBits := Nat.pow_le_pow_right (by norm_num) hnumbits
  -- the first add operation succeeds
  set w : UScalar UScalarTy.Usize := UScalar.ofNatCore (i.val + 1) hbound with hw
  have hadd : i + (1#usize) = ok w := by
    have hb : i.val + (1#usize : UScalar UScalarTy.Usize).val < 2 ^ (UScalarTy.Usize).numBits := by
      rw [one_usize_val]; exact hbound
    have key := UScalar_add_eq_ok i (1#usize) hb
    show i + (1#usize) = ok (UScalar.ofNatCore (i.val + 1) hbound)
    exact key
  have hi_len : i.val < nums.val.length := lt_of_lt_of_le hi hn_len
  have hwval : w.val = i.val + 1 := by rw [hw]; exact UScalar.ofNatCore_val_eq hbound
  unfold can_split_array_loop.body
  rw [hadd, bind_ok]
  by_cases hlast : w.val < n.val
  · -- in range: both indexes valid
    have hwn : w < n := hlast
    rw [if_pos hwn]
    have hw_len : w.val < nums.val.length := lt_of_lt_of_le hlast hn_len
    simp only [index_usize_eq_ok nums i hi_len, index_usize_eq_ok nums w hw_len, bind_ok]
    -- now the goal involves the addition of the two scalars
    obtain ⟨ha, ha0⟩ := h_bounds i.val hi_len
    obtain ⟨hb, hb0⟩ := h_bounds w.val hw_len
    obtain ⟨y, hyeq, hyv⟩ := IScalar_add_eq_ok (nums.val[i.val]'hi_len) (nums.val[w.val]'hw_len) ha hb ha0 hb0
    have hadd2 : (nums.val[i.val]'hi_len) + (nums.val[w.val]'hw_len) = ok y := hyeq
    rw [hadd2, bind_ok]
    by_cases hcmp : m.val ≤ y.val
    · refine ⟨ControlFlow.done true, ?_, ?_⟩
      · have hge : y ≥ m := hcmp
        rw [if_pos hge]
      · intro j hj; exact absurd hj (by simp)
    · refine ⟨ControlFlow.cont w, ?_, ?_⟩
      · have hge : ¬ y ≥ m := by
          intro hc; exact hcmp hc
        rw [if_neg hge]
      · intro j hj
        rw [ControlFlow.cont.injEq] at hj
        subst hj
        exact ⟨hwval, hlast⟩
  · -- out of range: terminates with done false
    have hwn : ¬ w < n := hlast
    rw [if_neg hwn]
    refine ⟨ControlFlow.done false, rfl, ?_⟩
    intro j hj
    exact absurd hj (by simp)





/-- Unfolding equation for one loop iteration. -/
theorem loop_step (nums : Slice I64) (m : I64) (n : Usize) (i : Usize) :
    can_split_array_loop nums m n i =
      (do let r ← can_split_array_loop.body nums m n i
          match r with
            | ControlFlow.cont x => can_split_array_loop nums m n x
            | ControlFlow.done x => ok x) := by
  rw [can_split_array_loop.eq_def]
  rw [Aeneas.Std.loop]
  simp only [can_split_array_loop.eq_def]
  congr 1
  funext r
  cases r <;> rfl

/-- The loop always terminates returning `ok b` as long as the start index is in range. -/
theorem loop_spec (nums : Slice I64) (m : I64) (n : Usize) (hn : n.val ≤ 100)
    (hn_len : n.val ≤ nums.val.length)
    (h_bounds : ∀ (k : ℕ) (h : k < nums.val.length),
      (nums.val[k]'h).val < 2 ^ 62 ∧ (0:ℤ) ≤ (nums.val[k]'h).val) :
    ∀ (i : Usize), i.val < n.val →
      ∃ b, can_split_array_loop nums m n i = ok b := by
  -- strong induction on the distance to n.val
  have key : ∀ (d : ℕ) (i : Usize), n.val - i.val ≤ d → i.val < n.val →
      ∃ b, can_split_array_loop nums m n i = ok b := by
    intro d
    induction d with
    | zero => intro i hle hlt; omega
    | succ k ih =>
      intro i hle hlt
      obtain ⟨v, hv, hchar⟩ := body_spec nums m n i hlt hn hn_len h_bounds
      rw [loop_step, hv]
      rcases v with j | b
      · simp only [bind_ok]
        obtain ⟨hjval, hjlt⟩ := hchar j rfl
        have hdist : n.val - j.val ≤ k := by omega
        exact ih j hdist hjlt
      · simp only [bind_ok]
        exact ⟨b, rfl⟩
  intro i hlt
  exact key (n.val - i.val) i le_rfl hlt

/-- The call can_split_array nums m returns a result r; it does not fail by panic, out-of-bounds indexing, or arithmetic overflow.
  Preconditions: Let n = len(nums). 1 <= n <= 100; for every i with 0 <= i < n, 1 <= nums[i] <= 100; and 1 <= m <= 200. -/
theorem spec_2 (nums : Slice I64) (m : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200) :
    ∃ r, can_split_array nums m = ok r := by
  unfold can_split_array
  dsimp only
  split
  · exact ⟨true, rfl⟩
  · rename_i hn
    have hn100 : nums.len.val ≤ 100 := h_len_hi
    have hnlen : nums.len.val ≤ nums.val.length := le_of_eq (rfl)
    have hbnd : ∀ (k : ℕ) (h : k < nums.val.length),
        (nums.val[k]'h).val < 2 ^ 62 ∧ (0:ℤ) ≤ (nums.val[k]'h).val := by
      intro k h
      have := h_nums k h
      constructor <;> omega
    have h0 : (0#usize : Usize).val < nums.len.val := by
      show 0 < nums.val.length; omega
    obtain ⟨b, hb⟩ := loop_spec nums m nums.len hn100 hnlen hbnd 0#usize h0
    exact ⟨b, hb⟩

theorem spec_2_neg :
    ¬ (∀ (nums : Slice I64) (m : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200), ∃ r, can_split_array nums m = ok r) := by
  sorry

/-- Whenever can_split_array nums m returns a result r, r = true.
  Preconditions: Let n = len(nums). n = 1; 1 <= nums[0] <= 100; and 1 <= m <= 200. -/
theorem spec_3 (nums : Slice I64) (m : I64)
    (h_len : nums.val.length = 1)
    (h_nums0_lo : 1 ≤ (nums.val[0]'(by omega)).val)
    (h_nums0_hi : (nums.val[0]'(by omega)).val ≤ 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200) :
    ∀ r, can_split_array nums m = ok r → r = true := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice I64) (m : I64)
    (h_len : nums.val.length = 1)
    (h_nums0_lo : 1 ≤ (nums.val[0]'(by omega)).val)
    (h_nums0_hi : (nums.val[0]'(by omega)).val ≤ 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200), ∀ r, can_split_array nums m = ok r → r = true) := by
  sorry

/-- Whenever can_split_array nums m returns a result r, r = false.
  Preconditions: Let n = len(nums). n >= 3; for every i with 0 <= i < n, 1 <= nums[i] <= 100; and 1 <= m <= 200. For every integer i with 0 <= i < n - 1, nums[i] + nums[i + 1] < m. -/
theorem spec_4 (nums : Slice I64) (m : I64)
    (h_len : 3 ≤ nums.val.length)
    (h_nums : InRange nums.val 1 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200)
    (h_adj : AdjacentSumsBelow nums.val m) :
    ∀ r, can_split_array nums m = ok r → r = false := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice I64) (m : I64)
    (h_len : 3 ≤ nums.val.length)
    (h_nums : InRange nums.val 1 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200)
    (h_adj : AdjacentSumsBelow nums.val m), ∀ r, can_split_array nums m = ok r → r = false) := by
  sorry

/-- Whenever can_split_array nums m1 returns r1 and can_split_array nums m2 returns r2, if r1 = true then r2 = true.
  Preconditions: Let n = len(nums). 1 <= n <= 100; for every i with 0 <= i < n, 1 <= nums[i] <= 100. Let m1 and m2 be integers with 1 <= m2 <= m1 <= 200. -/
theorem spec_5 (nums : Slice I64) (m1 m2 : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_m2_lo : 1 ≤ m2.val) (h_m2_le_m1 : m2.val ≤ m1.val) (h_m1_hi : m1.val ≤ 200) :
    ∀ r1 r2, can_split_array nums m1 = ok r1 → can_split_array nums m2 = ok r2 →
      (r1 = true → r2 = true) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice I64) (m1 m2 : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_m2_lo : 1 ≤ m2.val) (h_m2_le_m1 : m2.val ≤ m1.val) (h_m1_hi : m1.val ≤ 200), ∀ r1 r2, can_split_array nums m1 = ok r1 → can_split_array nums m2 = ok r2 →
      (r1 = true → r2 = true)) := by
  sorry

/-- Whenever can_split_array nums m returns r and can_split_array nums' m returns r', if r = true then r' = true.
  Preconditions: Let n = len(nums). 1 <= n <= 100; for every i with 0 <= i < n, 1 <= nums[i] <= 100. Let nums' be another slice of length n such that 1 <= nums'[i] <= 100 and nums[i] <= nums'[i] for every i with 0 <= i < n. Let 1 <= m <= 200. -/
theorem spec_6 (nums nums' : Slice I64) (m : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_len' : nums'.val.length = nums.val.length)
    (h_nums' : InRange nums'.val 1 100)
    (h_le : ∀ (i : ℕ) (h : i < nums.val.length),
      (nums.val[i]'h).val ≤ (nums'.val[i]'(by omega)).val)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200) :
    ∀ r r', can_split_array nums m = ok r → can_split_array nums' m = ok r' →
      (r = true → r' = true) := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums nums' : Slice I64) (m : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_len' : nums'.val.length = nums.val.length)
    (h_nums' : InRange nums'.val 1 100)
    (h_le : ∀ (i : ℕ) (h : i < nums.val.length),
      (nums.val[i]'h).val ≤ (nums'.val[i]'(by omega)).val)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200), ∀ r r', can_split_array nums m = ok r → can_split_array nums' m = ok r' →
      (r = true → r' = true)) := by
  sorry

end AegisSpec.CanSplitArray
