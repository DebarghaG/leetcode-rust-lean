import Aegis.CanSplitArray.Code.Funs

/-
Proof of `spec_4` (check-if-it-is-possible-to-split-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CanSplitArray.Dev

open Aeneas Aeneas.Std Result ControlFlow Error
open scoped Aeneas
open Aegis.CanSplitArray
open Lean.Order

namespace Dev.CanSplitArray

theorem I64_numBits : IScalarTy.I64.numBits = 64 := rfl

theorem I64_half : IScalarTy.I64.numBits - 1 = 63 := rfl

/-- The underlying BitVec value of `ofIntCore x` (for in-range `x`). -/
theorem ofIntCore_bv_eq (x : ℤ)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) x h).bv =
      BitVec.ofFin ⟨(x % 2 ^ IScalarTy.I64.numBits).toNat, by
        have hpos : (0 : ℤ) < 2 ^ IScalarTy.I64.numBits := by positivity
        have h1 : (x % 2 ^ IScalarTy.I64.numBits) < 2 ^ IScalarTy.I64.numBits :=
          Int.emod_lt_of_pos _ hpos
        have h0 : (0 : ℤ) ≤ x % 2 ^ IScalarTy.I64.numBits := Int.emod_nonneg _ (by positivity)
        have hcast : ((x % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) = x % 2 ^ IScalarTy.I64.numBits :=
          Int.toNat_of_nonneg h0
        have : (x % 2 ^ IScalarTy.I64.numBits).toNat < 2 ^ IScalarTy.I64.numBits := by
          have h2 : ((2 ^ IScalarTy.I64.numBits : ℕ) : ℤ) = 2 ^ IScalarTy.I64.numBits := by
            push_cast; ring
          omega
        exact this⟩ := rfl

/-- The value of `ofIntCore x` (for nonnegative, in-range `x`) is `x` itself. -/
theorem ofIntCore_val_eq (x : ℤ) (h0 : (0 : ℤ) ≤ x)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    ((Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) x h).val : ℤ) = x := by
  unfold Aeneas.Std.IScalar.val
  unfold Aeneas.Std.IScalar.ofIntCore
  show BitVec.toInt (BitVec.ofFin ⟨(x % 2 ^ IScalarTy.I64.numBits).toNat, _⟩) = x
  rw [BitVec.toInt_ofFin]
  have hmb : ((2 ^ IScalarTy.I64.numBits : ℕ) : ℤ) = 2 ^ 64 := by
    rw [show IScalarTy.I64.numBits = 64 from rfl]; norm_num
  have hlo : -2 ^ 63 ≤ x := by
    have := h.1; rw [show IScalarTy.I64.numBits - 1 = 63 from rfl] at this; exact this
  have hlt : x < 2 ^ 63 := by
    have := h.2; rw [show IScalarTy.I64.numBits - 1 = 63 from rfl] at this; exact this
  have hval : (((x % 2 ^ IScalarTy.I64.numBits).toNat : ℕ) : ℤ) = x := by
    have hmod : (x % 2 ^ IScalarTy.I64.numBits) = x := by
      rw [show ((2:ℤ) ^ IScalarTy.I64.numBits) = 2 ^ 64 from by norm_num]
      exact Int.emod_eq_of_lt h0 (by nlinarith [hlt])
    rw [hmod, Int.toNat_of_nonneg h0]
  rw [hval]
  refine Int.bmod_eq_of_le ?_ ?_
  · rw [hmb, show (2:ℤ) ^ 64 / 2 = 2 ^ 63 from by norm_num]; linarith
  · rw [hmb, show (2:ℤ) ^ 64 + 1 = 2 * 2 ^ 63 + 1 from by norm_num]
    norm_num; linarith

/-- Reduction of scalar addition on `I64` when the result is in range. -/
theorem IScalar_add_eq_ok (a b : IScalar IScalarTy.I64) :
    (@HAdd.hAdd (IScalar IScalarTy.I64) (IScalar IScalarTy.I64) (Result (IScalar IScalarTy.I64))
      (@Aeneas.Std.instHAddIScalarResult IScalarTy.I64) a b) =
      Aeneas.Std.IScalar.add a b := rfl

/-- When the sum of two `I64` scalars is in range, `IScalar.add` returns `ok` whose
    value is the sum of the values. -/
theorem IScalar_add_val_eq (a b : IScalar IScalarTy.I64)
    (hlo : -2 ^ (64 - 1) ≤ a.val + b.val) (hhi : a.val + b.val < 2 ^ (64 - 1)) :
    (Aeneas.Std.IScalar.add a b) =
      (@Aeneas.Std.Result.ok (IScalar IScalarTy.I64)
        (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (a.val + b.val)
          ⟨hlo, hhi⟩)) := by
  show Aeneas.Std.IScalar.add a b = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.IScalar.check_bounds
  simp only [decide_eq_true_eq]
  rw [dif_pos ⟨hlo, hhi⟩]
  rfl

/-- The addition of two Usizes, when it overflows, produces `fail`. -/
theorem UScalar_add_eq_fail (a b : Usize)
    (h : ¬ (a.val + b.val < 2 ^ UScalarTy.Usize.numBits)) :
    a + b = fail integerOverflow := by
  show UScalar.add a b = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  simp only [decide_eq_true_eq]
  rw [dif_neg h]
  rfl

/-! ## Basic facts about the Aeneas `Usize` scalar arithmetic -/

/-- Every `Usize` value is strictly below `2 ^ (numBits)`. -/
theorem UScalar_val_lt_two_pow (i : Usize) :
    i.val < 2 ^ UScalarTy.Usize.numBits := by
  exact BitVec.isLt i.bv

/-- The `Usize` value of `1#usize` is `1`. -/
theorem UScalar_one_val : ((1#usize : Usize)).val = 1 := rfl

/-- The addition of two Usizes, when it does not overflow, produces a result whose
    value is the sum of the values. -/
theorem UScalar_add_eq_ok (a b : Usize)
    (h : a.val + b.val < 2 ^ UScalarTy.Usize.numBits) :
    a + b = ok (⟨a.val + b.val, h⟩ : Usize) := by
  show UScalar.add a b = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  simp only [decide_eq_true_eq]
  rw [dif_pos h]
  rfl

/-- In-bounds indexing through `Slice.index_usize` returns the array element. -/
theorem index_usize_eq (v : Slice I64) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok (v.val[i.val]) := by
  have key : v[i]? = some v[i] := by
    show v.val[i.val]? = some v.val[i.val]
    rw [List.getElem?_eq_getElem h]
  unfold Slice.index_usize
  conv_lhs => rw [show (v[i]?) = some v[i] from key]
  rfl

/-! ## Loop-step unfolding -/

/-- The monotonicity of the loop body function, needed for the fixpoint equation. -/
theorem loop_body_monotone (nums : Slice I64) (m : I64) (n : Usize) :
    monotone (fun (f : Usize → Result Bool) =>
      fun (x : Usize) => do
        let r ← can_split_array_loop.body nums m n x
        match r with
          | cont x => f x
          | done x => ok x) := by
  intro f g hfg
  rw [Lean.Order.le_pi_eq_forall]
  intro x
  apply Lean.Order.MonoBind.bind_mono_right
  intro r
  cases r with
  | cont x => exact hfg x
  | done x => rfl

theorem can_split_array_loop_step (nums : Slice I64) (m : I64) (n : Usize) (i : Usize) :
    can_split_array_loop nums m n i =
      (do
        let r ← can_split_array_loop.body nums m n i
        match r with
          | cont x => can_split_array_loop nums m n x
          | done x => ok x) := by
  conv_lhs => unfold can_split_array_loop loop
  simp only [can_split_array_loop]
  congr 1
  funext r
  cases r <;> rfl

/-! ## The loop never returns `done true` under the adjacency hypothesis -/

/-- If every adjacent pair sums to strictly below `m`, the loop (from any starting
    index below `n`) returns either `ok false` or `fail`, but never `ok true`. -/
theorem can_split_array_loop_ne_true (nums : Slice I64) (m : I64) (n : Usize)
    (hn : n.val = nums.val.length)
    (h_adj : ∀ (i : ℕ) (h1 : i < nums.val.length) (h2 : i + 1 < nums.val.length),
      (nums.val[i]'h1).val + (nums.val[i+1]'h2).val < m.val)
    (h_range : ∀ (i : ℕ) (h : i < nums.val.length),
      1 ≤ (nums.val[i]'h).val ∧ (nums.val[i]'h).val ≤ 100) :
    ∀ (k : ℕ) (i : Usize), i.val + k = n.val → i.val < n.val →
      can_split_array_loop nums m n i ≠ ok true := by
  intro k
  induction k with
  | zero =>
    intro i hik hi
    -- i.val = n.val, so i+1 ≥ n; the body returns done false (or fails on overflow),
    -- never ok true.
    have hnlt : ¬ (i.val + 1 < n.val) := by omega
    rw [can_split_array_loop_step]
    -- reduce body
    unfold can_split_array_loop.body
    by_cases hov : i.val + 1 < 2 ^ UScalarTy.Usize.numBits
    · -- no overflow: `i + 1#usize = ok w`, condition false, returns done false
      have hadd : i + 1#usize = ok (⟨i.val + 1, hov⟩ : Usize) := by
        have := UScalar_add_eq_ok i (1#usize) (by simpa using hov)
        simpa using this
      rw [hadd]
      simp only [bind_ok]
      -- now: if ↑⟨i.val+1,_⟩ < ↑n then ... else ok(done false)
      have hcond : ¬ ((⟨i.val + 1, hov⟩ : Usize) < n) := by
        intro hc
        exact hnlt (show i.val + 1 < n.val from hc)
      rw [if_neg hcond]
      simp only [bind_ok, ne_eq]
      intro h
      simp at h
    · -- overflow: `i + 1#usize = fail`, whole thing fails
      have hadd : i + 1#usize = fail integerOverflow :=
        UScalar_add_eq_fail i (1#usize) (by simpa using hov)
      rw [hadd]
      simp only [bind_fail, ne_eq]
      exact fail_not_ok
  | succ k ih =>
    intro i hik hi
    have hlt : i.val + 1 < n.val ∨ i.val + 1 = n.val := by omega
    rw [can_split_array_loop_step]
    unfold can_split_array_loop.body
    by_cases hov : i.val + 1 < 2 ^ UScalarTy.Usize.numBits
    · -- no overflow
      have hadd : i + 1#usize = ok (⟨i.val + 1, hov⟩ : Usize) := by
        have := UScalar_add_eq_ok i (1#usize) (by simpa using hov)
        simpa using this
      rw [hadd]
      simp only [bind_ok]
      rcases hlt with hlt | hlt
      · -- i.val + 1 < n.val: condition true, read elements
        have hcond : ((⟨i.val + 1, hov⟩ : Usize) < n) := by
          show i.val + 1 < n.val; exact hlt
        rw [if_pos hcond]
        -- name the second index
        set w : Usize := ({ toFin := ⟨↑i + 1, hov⟩ }#uscalar) with hw
        -- indices i (val i.val) and w (val i.val+1)
        have hi_len : i.val < nums.val.length := by omega
        have hi1_len : i.val + 1 < nums.val.length := by omega
        have hw_len : w.val < nums.val.length := by
          show i.val + 1 < nums.val.length; exact hi1_len
        rw [index_usize_eq nums i hi_len, index_usize_eq nums w hw_len]
        simp only [bind_ok]
        -- i4 = i2 + i3, condition i4 ≥ m
        -- the two read values
        set a : IScalar IScalarTy.I64 := nums.val[i.val] with ha
        set b : IScalar IScalarTy.I64 := nums.val[w.val] with hb
        -- bounds on the values
        have ha_range := h_range i.val hi_len
        have hb_range := h_range w.val hw_len
        rw [← ha] at ha_range
        rw [← hb] at hb_range
        -- the sum is in range, so the add reduces to ok of the sum value
        have hsum_lo : -2 ^ (64 - 1) ≤ a.val + b.val := by
          have : (1 : ℤ) ≤ a.val := by exact_mod_cast ha_range.1
          have : (1 : ℤ) ≤ b.val := by exact_mod_cast hb_range.1
          omega
        have hsum_hi : a.val + b.val < 2 ^ (64 - 1) := by
          have : (a.val : ℤ) ≤ 100 := by exact_mod_cast ha_range.2
          have : (b.val : ℤ) ≤ 100 := by exact_mod_cast hb_range.2
          omega
        have haddval : (Aeneas.Std.IScalar.add a b) =
            (@Aeneas.Std.Result.ok (IScalar IScalarTy.I64)
              (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (a.val + b.val) ⟨hsum_lo, hsum_hi⟩)) :=
          IScalar_add_val_eq a b hsum_lo hsum_hi
        -- value of the ofIntCore: equals the sum (as ℕ)
        have hval : (((Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64)
            (a.val + b.val) ⟨hsum_lo, hsum_hi⟩) : IScalar IScalarTy.I64).val : ℤ) = a.val + b.val :=
          ofIntCore_val_eq (a.val + b.val) (by omega) ⟨hsum_lo, hsum_hi⟩
        -- reduce `a + b` to ok (ofIntCore ...)
        have hab : (a + b) = Aeneas.Std.IScalar.add a b :=
          IScalar_add_eq_ok a b
        rw [hab, haddval]
        simp only [bind_ok]
        -- condition: ofIntCore... ≥ m, i.e. m.val ≤ (sum).val = a.val+b.val < m, false
        have hlt_sum : a.val + b.val < m.val := by
          have h := h_adj i.val hi_len hi1_len
          have hbw : b.val = (nums.val[i.val + 1]'hi1_len).val := by
            rw [hb]; congr 1
          rw [ha, hbw]
          exact h
        have hcondfalse : ¬ (((Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64)
            (a.val + b.val) ⟨hsum_lo, hsum_hi⟩) : IScalar IScalarTy.I64) ≥ m) := by
          intro hc
          -- ≥ means m ≤ ofIntCore; compare values
          have hle : (m.val : ℤ) ≤ (((Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64)
              (a.val + b.val) ⟨hsum_lo, hsum_hi⟩) : IScalar IScalarTy.I64).val : ℤ) := by
            exact_mod_cast hc
          rw [hval] at hle
          have : (a.val + b.val : ℤ) < m.val := by exact_mod_cast hlt_sum
          linarith
        rw [if_neg hcondfalse]
        simp only [bind_ok]
        -- now goal: can_split_array_loop nums m n w ≠ ok true
        apply ih w
        · show w.val + k = n.val; show i.val + 1 + k = n.val; omega
        · show w.val < n.val; show i.val + 1 < n.val; exact hlt
      · -- i.val + 1 = n.val: condition false, done false
        have hcond : ¬ ((⟨i.val + 1, hov⟩ : Usize) < n) := by
          intro hc
          exact absurd (show i.val + 1 < n.val from hc) (by omega)
        rw [if_neg hcond]
        simp only [bind_ok, ne_eq]
        intro h
        simp at h
    · -- overflow: fail
      have hadd : i + 1#usize = fail integerOverflow :=
        UScalar_add_eq_fail i (1#usize) (by simpa using hov)
      rw [hadd]
      simp only [bind_fail, ne_eq]
      exact fail_not_ok

end Dev.CanSplitArray

end -- Aegis.CanSplitArray.Dev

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

/-- The call can_split_array nums m returns a result r; it does not fail by panic, out-of-bounds indexing, or arithmetic overflow.
  Preconditions: Let n = len(nums). 1 <= n <= 100; for every i with 0 <= i < n, 1 <= nums[i] <= 100; and 1 <= m <= 200. -/
theorem spec_2 (nums : Slice I64) (m : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200) :
    ∃ r, can_split_array nums m = ok r := by
  sorry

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
  -- Convert hypotheses to the form expected by the Dev helper.
  have h_adj' : ∀ (i : ℕ) (h1 : i < nums.val.length) (h2 : i + 1 < nums.val.length),
      (nums.val[i]'h1).val + (nums.val[i+1]'h2).val < m.val := by
    intro i h1 h2
    exact h_adj i (by omega)
  have h_range : ∀ (i : ℕ) (h : i < nums.val.length),
      1 ≤ (nums.val[i]'h).val ∧ (nums.val[i]'h).val ≤ 100 := h_nums
  -- `Slice.len nums = nums.val.length`.
  have hlen : (Slice.len nums).val = nums.val.length := rfl
  -- The length bound forces the `else` (loop) branch.
  have hgt : ¬ ((Slice.len nums) ≤ 2#usize) := by
    show ¬ ((Slice.len nums).val ≤ (2#usize).val)
    simp only [show ((2#usize : Usize)).val = 2 from rfl, hlen]
    omega
  -- Reduce `can_split_array` to the loop.
  have key := Dev.CanSplitArray.can_split_array_loop_ne_true nums m (Slice.len nums) hlen
    h_adj' h_range (Slice.len nums).val (0#usize) (by simp) (by
      show (0#usize).val < (Slice.len nums).val
      simp only [show ((0#usize : Usize)).val = 0 from rfl, hlen]
      omega)
  intro r hr
  -- `can_split_array nums m` reduces to the loop (the `if` takes the `else` branch).
  have heq : can_split_array nums m =
      can_split_array_loop nums m (Slice.len nums) (0#usize) := by
    show (if (Slice.len nums) ≤ 2#usize then ok true
      else can_split_array_loop nums m (Slice.len nums) (0#usize)) = _
    rw [if_neg hgt]
  rw [heq] at hr
  -- Now `key` says the loop ≠ ok true, so r ≠ true.
  cases r with
  | true => exact absurd hr key
  | false => rfl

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
