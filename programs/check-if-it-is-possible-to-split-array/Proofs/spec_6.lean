import Aegis.CanSplitArray.Code.Funs

/-
Proof of `spec_6` (check-if-it-is-possible-to-split-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CanSplitArray.Dev

/-!
# Development helpers for `Aegis.CanSplitArray.can_split_array`

This module develops a characterization of `can_split_array_loop` and derives
soundness/completeness lemmas used to prove the specification.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.CanSplitArray

namespace Aegis.CanSplitArray.Dev

/-- `32 ≤ numBits Usize`. -/
theorem numBits_ge : 32 ≤ UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with h | h <;>
    · rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl, h] <;> norm_num

/-- `1 ≤ cMax Usize`. -/
theorem one_le_cMax : (1 : ℕ) ≤ UScalar.cMax UScalarTy.Usize := by
  decide

/-- `(i + 1) ≤ cMax Usize` for small i. -/
theorem succ_le_cMax {k : ℕ} (h : k + 1 ≤ 4294967295) :
    k + 1 ≤ UScalar.cMax UScalarTy.Usize := by
  have : UScalar.cMax UScalarTy.Usize = 4294967295 := by decide
  omega

/-- UScalar addition in the Result monad, when the sum is in range. -/
theorem uscalar_add_ok {a b : Usize}
    (h : a.val + b.val ≤ UScalar.cMax UScalarTy.Usize) :
    (a + b : Result Usize) = ok (UScalar.ofNat (a.val + b.val) h) := by
  show UScalar.add a b = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  have hb : UScalar.check_bounds UScalarTy.Usize (a.val + b.val) = true := by
    rw [show UScalar.check_bounds UScalarTy.Usize (a.val + b.val)
          = decide (a.val + b.val < 2 ^ UScalarTy.Usize.numBits) from rfl,
        decide_eq_true_eq]
    have hbits := numBits_ge
    have hmax : UScalar.cMax UScalarTy.Usize = 4294967295 := by decide
    have : (1 : ℕ) ≤ 2 ^ UScalarTy.Usize.numBits := Nat.one_le_two_pow
    have h32 : (2:ℕ)^32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hbits
    have hmax32 : (4294967296:ℕ) = 2^32 := by norm_num
    omega
  simp only [hb]
  rfl

/-- Indexing a slice with a valid index succeeds. -/
theorem index_usize_valid {α : Type} (s : Slice α) (i : Usize) (h : (i : ℕ) < s.val.length) :
    Slice.index_usize s i = ok (s.val[(i : ℕ)]'h) := by
  unfold Slice.index_usize
  have key : s[(i : Usize)]? = some (s.val[(i : ℕ)]'h) := by
    show (s.val[(i : ℕ)]?) = some (s.val[(i : ℕ)]'h)
    rw [List.getElem?_eq_getElem]
  rw [key]

/-- IScalar (I64) addition in the Result monad, when the sum is in range. -/
theorem iscalar_add_ok {a b : I64}
    (hlo : -(2^63 : ℤ) ≤ a.val + b.val)
    (hhi : a.val + b.val ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64) :
    (a + b : Result I64) = ok (IScalar.ofInt (a.val + b.val) ⟨by
        have : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2^63) := rfl
        omega, by
        have : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2^63 - 1 := rfl
        omega⟩) := by
  show Aeneas.Std.IScalar.add a b = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hbits : Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 := rfl
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val + b.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [hbits, decide_eq_true_eq]
    have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2^63 - 1 := rfl
    have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2^63) := rfl
    rw [hmax] at hhi
    refine ⟨hlo, ?_⟩
    have : (2:ℤ)^(64-1) = 2^63 := by norm_num
    rw [this]; omega
  simp only [hb]
  rfl

/-- The loop body computes, given valid indices. -/
theorem body_eq (nums : Slice I64) (m : I64) (n i : Usize)
    (hlen : n.val = nums.val.length)
    (hi : (i : ℕ) < nums.val.length) (hi1 : (i : ℕ) + 1 < nums.val.length)
    (hbound : (i : ℕ) + 1 ≤ 4294967295)
    (hv1lo : (1 : ℤ) ≤ (nums.val[(i : ℕ)]'hi).val) (hv1hi : (nums.val[(i : ℕ)]'hi).val ≤ 100)
    (hv2lo : (1 : ℤ) ≤ (nums.val[(i : ℕ) + 1]'hi1).val) (hv2hi : (nums.val[(i : ℕ) + 1]'hi1).val ≤ 100) :
    can_split_array_loop.body nums m n i =
      (if (nums.val[(i : ℕ)]'hi).val + (nums.val[(i : ℕ) + 1]'hi1).val ≥ m
        then ok (done true) else
          ok (cont (UScalar.ofNat ((i : ℕ) + 1) (succ_le_cMax (by omega))))) := by
  have hadd1 : (i + UScalar.ofNat 1 (one_le_cMax) : Result Usize)
      = ok (UScalar.ofNat ((i : ℕ) + 1) (succ_le_cMax hbound)) := by
    have := uscalar_add_ok (a := i) (b := UScalar.ofNat 1 one_le_cMax) (by
      have hmax : UScalar.cMax UScalarTy.Usize = 4294967295 := by decide
      have : (UScalar.ofNat 1 one_le_cMax : Usize).val = 1 := rfl
      omega)
    simpa using this
  unfold can_split_array_loop.body
  rw [show (i + UScalar.ofNat 1 (by decide) : Result Usize)
        = ok (UScalar.ofNat ((i : ℕ) + 1) (succ_le_cMax hbound)) from by
          have := uscalar_add_ok (a := i) (b := UScalar.ofNat 1 one_le_cMax) (by
            have hmax : UScalar.cMax UScalarTy.Usize = 4294967295 := by decide
            have : (UScalar.ofNat 1 one_le_cMax : Usize).val = 1 := rfl
            omega)
          simpa using this]
  simp only [bind_ok]
  have hlt : (UScalar.ofNat ((i : ℕ) + 1) (succ_le_cMax hbound) : Usize) < n := by
    have hbv := (Bvify.Usize.lt_bv (UScalar.ofNat ((i : ℕ) + 1) (succ_le_cMax hbound)) n)
    apply hbv.mp
    show ((UScalar.ofNat ((i : ℕ) + 1) (succ_le_cMax hbound) : Usize)).val < n.val
    rw [show ((UScalar.ofNat ((i : ℕ) + 1) (succ_le_cMax hbound) : Usize)).val = (i : ℕ) + 1 from rfl]
    omega
  rw [if_pos hlt]
  rw [index_usize_valid nums i hi, bind_ok]
  rw [index_usize_valid nums (UScalar.ofNat ((i : ℕ) + 1) (succ_le_cMax hbound)) (by
    rw [show ((UScalar.ofNat ((i : ℕ) + 1) (succ_le_cMax hbound) : Usize)).val = (i : ℕ) + 1 from rfl]
    exact hi1)]
  rw [bind_ok]
  have hidx : (nums.val[(((UScalar.ofNat ((i : ℕ) + 1) (succ_le_cMax hbound) : Usize) : ℕ))]'
        (by rw [show ((UScalar.ofNat ((i : ℕ) + 1) (succ_le_cMax hbound) : Usize)).val
                = (i : ℕ) + 1 from rfl]; exact hi1))
      = nums.val[(i : ℕ) + 1]'hi1 := rfl
  rw [hidx]
  have hsum := iscalar_add_ok
    (a := nums.val[(i : ℕ)]'hi) (b := nums.val[(i : ℕ) + 1]'hi1)
    (by
      have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2^63 - 1 := rfl
      have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2^63) := rfl
      omega)
    (by
      have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2^63 - 1 := rfl
      omega)
  rw [hsum]
  simp only [bind_ok]
  refine if_congr ?_ rfl rfl
  rw [ge_iff_le, ge_iff_le, IScalar.le_equiv, IScalar.ofInt_val_eq]

/-- One reduction step of the loop when the body returns `cont`. -/
theorem loop_step_cont (nums : Slice I64) (m : I64) (n i i1 : Usize)
    (hbody : can_split_array_loop.body nums m n i = ok (ControlFlow.cont i1)) :
    can_split_array_loop nums m n i = can_split_array_loop nums m n i1 := by
  conv_lhs => rw [can_split_array_loop.eq_def]
  unfold Aeneas.Std.loop
  rw [hbody]
  simp only [bind_ok]
  rfl

/-- One reduction step of the loop when the body returns `done`. -/
theorem loop_step_done (nums : Slice I64) (m : I64) (n i : Usize)
    (x : Bool) (hbody : can_split_array_loop.body nums m n i = ok (ControlFlow.done x)) :
    can_split_array_loop nums m n i = ok x := by
  conv_lhs => rw [can_split_array_loop.eq_def]
  unfold Aeneas.Std.loop
  rw [hbody]
  simp only [bind_ok]

/-- The predicate used in the loop characterization (over Nat indices).
`hlen` records that `n.val` equals the slice length so index bounds check out. -/
def HasPair (nums : Slice I64) (m : I64) (i : ℕ) : Prop :=
  ∃ j, i ≤ j ∧ ∃ (_ : j < nums.val.length - 1),
    m.val ≤ (nums.val[j]'(show j < nums.val.length by omega)).val +
      (nums.val[j + 1]'(show j + 1 < nums.val.length by omega)).val

/-- Characterization of the loop under valid-index and value-range assumptions. -/
theorem loop_char (nums : Slice I64) (m : I64) (n : Usize)
    (hlen : n.val = nums.val.length) (hsmall : n.val ≤ UScalar.cMax UScalarTy.Usize) :
    ∀ d i, n.val ≤ d + i → i < n.val →
      ∀ (hv : ∀ (k : ℕ) (hk : k < nums.val.length), i ≤ k →
        1 ≤ (nums.val[k]'hk).val ∧ (nums.val[k]'hk).val ≤ 100),
      ∀ (_hbound : i ≤ UScalar.cMax UScalarTy.Usize),
      (can_split_array_loop nums m n (UScalar.ofNat i _hbound) = ok true) ↔
        HasPair nums m i := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
    intro i hd hi hv _hbound
    have hmax : UScalar.cMax UScalarTy.Usize = 4294967295 := by decide
    -- abbreviation for the loop index
    set ii : Usize := UScalar.ofNat i _hbound with hii_def
    have hii_val : (ii : ℕ) = i := rfl
    -- value range facts for index i
    have hvi := hv i (by omega) (le_refl i)
    -- small-index bound
    have hi_cmax : (i : ℕ) + 1 ≤ 4294967295 := by omega
    -- The body, as a Result (ControlFlow Usize Bool).
    by_cases hlast : (i : ℕ) + 1 = n.val
    · -- last index: body returns done false, loop returns ok false; no pair possible
      -- body reduction: i1 = i+1, check i1 < n is false
      have hbody_false : can_split_array_loop.body nums m n ii = ok (ControlFlow.done false) := by
        unfold can_split_array_loop.body
        -- i + 1 step
        have hadd1 : (ii + UScalar.ofNat 1 (one_le_cMax) : Result Usize)
            = ok (UScalar.ofNat ((ii : ℕ) + 1) (succ_le_cMax hi_cmax)) := by
          have := uscalar_add_ok (a := ii) (b := UScalar.ofNat 1 one_le_cMax) (by
            have hmax : UScalar.cMax UScalarTy.Usize = 4294967295 := by decide
            have : (UScalar.ofNat 1 one_le_cMax : Usize).val = 1 := rfl
            omega)
          simpa using this
        rw [show (ii + UScalar.ofNat 1 (by decide) : Result Usize)
              = ok (UScalar.ofNat ((ii : ℕ) + 1) (succ_le_cMax hi_cmax)) from by
                  have := uscalar_add_ok (a := ii) (b := UScalar.ofNat 1 one_le_cMax) (by
                    have hmax : UScalar.cMax UScalarTy.Usize = 4294967295 := by decide
                    have : (UScalar.ofNat 1 one_le_cMax : Usize).val = 1 := rfl
                    omega)
                  simpa using this]
        simp only [bind_ok]
        -- the dite: ofNat (i+1) < n is false
        have hge : ¬ (UScalar.ofNat ((ii : ℕ) + 1) (succ_le_cMax hi_cmax) : Usize) < n := by
          intro hlt
          have hbv := (Bvify.Usize.lt_bv (UScalar.ofNat ((ii : ℕ) + 1) (succ_le_cMax hi_cmax)) n)
          apply absurd (hbv.mp hlt)
          show ¬ ((UScalar.ofNat ((ii : ℕ) + 1) (succ_le_cMax (by omega)) : Usize)).val < n.val
          rw [show ((UScalar.ofNat ((ii : ℕ) + 1) (succ_le_cMax (by omega)) : Usize)).val
                = (ii : ℕ) + 1 from rfl]
          omega
        rw [if_neg hge]
      rw [loop_step_done nums m n ii false hbody_false]
      -- now goal: (ok false = ok true) ↔ HasPair ...
      constructor
      · intro h; exact absurd h (by simp)
      · intro hpair
        obtain ⟨j, hij, hjn, _⟩ := hpair
        -- j ≥ i and j < length-1 and i+1 = n.val, length = n.val ⇒ contradiction
        omega
    · -- not the last index: i+1 < n.val
      have hi1lt : (i : ℕ) + 1 < n.val := by omega
      have hi1len : (i : ℕ) + 1 < nums.val.length := by omega
      have hiv1 := hv (i + 1) (by omega) (by omega)
      -- body value via body_eq
      have hbody_val : can_split_array_loop.body nums m n ii =
          (if (nums.val[(ii : ℕ)]'(by rw [hii_val]; omega)).val
              + (nums.val[(ii : ℕ) + 1]'hi1len).val ≥ m
            then ok (ControlFlow.done true) else
              ok (ControlFlow.cont (UScalar.ofNat ((ii : ℕ) + 1) (succ_le_cMax hi_cmax)))) :=
        body_eq nums m n ii hlen (by rw [hii_val]; omega) hi1len hi_cmax hvi.1 hvi.2 hiv1.1 hiv1.2
      -- the if condition: sum ≥ m
      by_cases hsum : (nums.val[(ii : ℕ)]'(by rw [hii_val]; omega)).val
          + (nums.val[(ii : ℕ) + 1]'hi1len).val ≥ m
      · -- sum ≥ m: done true, loop returns ok true; pair at j = i
        rw [if_pos hsum] at hbody_val
        rw [loop_step_done nums m n ii true hbody_val]
        constructor
        · intro _; exact ⟨i, le_refl i, by omega, by
            show m.val ≤ _
            simpa [hii_val] using hsum⟩
        · intro _; rfl
      · -- sum < m: cont (i+1), recurse via IH
        rw [if_neg hsum] at hbody_val
        have hcont : can_split_array_loop.body nums m n ii
            = ok (ControlFlow.cont (UScalar.ofNat ((ii : ℕ) + 1) (succ_le_cMax hi_cmax))) :=
          hbody_val
        rw [loop_step_cont nums m n ii (UScalar.ofNat ((ii : ℕ) + 1) (succ_le_cMax hi_cmax)) hcont]
        -- IH at index i+1, with smaller distance
        have IHapp := IH (n.val - (i + 1)) (by omega) (i + 1) (by omega) hi1lt (by
          intro k hk1 hk2
          exact hv k hk1 (by omega)) (by omega)
        -- rewrite goal's index to ofNat (i+1)
        have hidx_eq : (UScalar.ofNat ((ii : ℕ) + 1) (succ_le_cMax hi_cmax) : Usize)
            = UScalar.ofNat (i + 1) (by omega) := by
          apply UScalar.val_eq_imp_iff.mpr
          show (ii : ℕ) + 1 = i + 1
          rw [hii_val]
        rw [← hidx_eq] at IHapp
        rw [IHapp]
        -- HasPair at i+1 ↔ HasPair at i
        constructor
        · intro hpair
          obtain ⟨j, hij, hjn, hsumj⟩ := hpair
          -- j ≥ i+1 ≥ i, same pair works at index i
          exact ⟨j, by omega, hjn, hsumj⟩
        · intro hpair
          obtain ⟨j, hij, hjn, hsumj⟩ := hpair
          -- hij : i ≤ j; if j = i then sum at i ≥ m contradicts hsum
          rcases eq_or_lt_of_le hij with hji | hji
          · exfalso
            apply hsum
            -- hji : i = j; hsumj : m ≤ sum at j; goal : sum at ii ≥ m
            subst hji
            exact hsumj
          · exact ⟨j, hji, hjn, hsumj⟩

/-- The predicate `HasPair nums m 0` matches the "adjacent sum at least m" condition. -/
theorem hasPair_zero_iff (nums : Slice I64) (m : I64) :
    HasPair nums m 0 ↔
      ∃ (i : ℕ) (h : i < nums.val.length - 1),
        m.val ≤ (nums.val[i]'(by omega)).val + (nums.val[i + 1]'(by omega)).val := by
  constructor
  · rintro ⟨j, _, hjn, hsumj⟩
    exact ⟨j, hjn, hsumj⟩
  · rintro ⟨i, hi, hsum⟩
    exact ⟨i, Nat.zero_le i, hi, hsum⟩

/-- High-level characterization of `can_split_array`: when the value range bounds hold
and the length is at most 100, the call returns `true` iff the length is ≤ 2 or there
is an adjacent pair whose sum is at least `m`. -/
theorem can_split_true_iff (nums : Slice I64) (m : I64)
    (hlen_lo : 1 ≤ nums.val.length) (hlen_hi : nums.val.length ≤ 100)
    (hv : ∀ (k : ℕ) (hk : k < nums.val.length),
      1 ≤ (nums.val[k]'hk).val ∧ (nums.val[k]'hk).val ≤ 100) :
    ∀ r, can_split_array nums m = ok r →
      (r = true ↔ nums.val.length ≤ 2 ∨
        ∃ (i : ℕ) (h : i < nums.val.length - 1),
          m.val ≤ (nums.val[i]'(by omega)).val + (nums.val[i + 1]'(by omega)).val) := by
  intro r hr
  -- unfold can_split_array
  unfold can_split_array at hr
  -- n = len nums
  have hlen : (Slice.len nums).val = nums.val.length := Slice.len_val nums
  have hsmall : (Slice.len nums).val ≤ UScalar.cMax UScalarTy.Usize := by
    have hmax : UScalar.cMax UScalarTy.Usize = 4294967295 := by decide
    rw [hlen]; omega
  by_cases hcase : Slice.len nums ≤ 2#usize
  · -- returns ok true regardless
    rw [if_pos hcase] at hr
    have hrtrue : r = true := by
      simp_all
    rw [hrtrue]
    have hle2 : nums.val.length ≤ 2 := by
      have := (Bvify.Usize.le_bv (Slice.len nums) (2#usize)).mp hcase
      show nums.val.length ≤ 2
      exact this
    simp only [eq_self_iff_true, true_iff]
    left
    exact hle2
  · -- loop at index 0
    rw [if_neg hcase] at hr
    -- length > 2
    have hlen3 : ¬ nums.val.length ≤ 2 := by
      intro hle
      apply hcase
      -- Slice.len nums ≤ 2#usize ↔ length ≤ 2
      apply (Bvify.Usize.le_bv (Slice.len nums) (2#usize)).mpr
      show (Slice.len nums).val ≤ (2#usize : Usize).val
      rw [hlen]; show nums.val.length ≤ 2; exact hle
    have hloop_char := loop_char nums m (Slice.len nums) hlen hsmall
      (Slice.len nums).val 0
      (by omega) (by omega)
      (fun k hk _ => hv k hk)
      (by omega)
    -- 0#usize = ofNat 0
    have h0 : (0#usize : Usize) = UScalar.ofNat 0 (by omega) := rfl
    rw [h0] at hr
    -- relate loop result with HasPair
    rw [hasPair_zero_iff] at hloop_char
    -- hr : loop ... = ok r ; hloop_char : (loop ... = ok true) ↔ (adjacent sum)
    have key : (can_split_array_loop nums m (Slice.len nums)
          (UScalar.ofNat 0 (by omega)) = ok true) ↔
        (∃ (i : ℕ) (h : i < nums.val.length - 1),
          m.val ≤ (nums.val[i]'(by omega)).val + (nums.val[i + 1]'(by omega)).val) :=
      hloop_char
    -- from hr, loop ... = ok r, so (loop = ok true) ↔ (r = true)
    have hrt : (can_split_array_loop nums m (Slice.len nums)
          (UScalar.ofNat 0 (by omega)) = ok true) ↔ r = true := by
      constructor
      · intro h; rw [hr] at h; simp_all
      · intro h; subst h; exact hr
    rw [hrt] at key
    rw [key]
    constructor
    · intro h; right; exact h
    · intro h; rcases h with h | h
      · exact absurd h hlen3
      · exact h

end Aegis.CanSplitArray.Dev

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
  intro r r' hr hr' hrtrue
  -- value range facts for both slices
  have hvnums : ∀ (k : ℕ) (hk : k < nums.val.length),
      1 ≤ (nums.val[k]'hk).val ∧ (nums.val[k]'hk).val ≤ 100 := fun k hk => h_nums k hk
  have hvnums' : ∀ (k : ℕ) (hk : k < nums'.val.length),
      1 ≤ (nums'.val[k]'hk).val ∧ (nums'.val[k]'hk).val ≤ 100 := fun k hk => h_nums' k hk
  -- characterization for nums
  have hiff_nums := Dev.can_split_true_iff nums m h_len_lo h_len_hi hvnums r hr
  rw [hrtrue] at hiff_nums
  have hcase : nums.val.length ≤ 2 ∨ AdjacentSumAtLeast nums.val m := hiff_nums.mp rfl
  have h_len'_lo : 1 ≤ nums'.val.length := by rw [h_len']; exact h_len_lo
  have h_len'_hi : nums'.val.length ≤ 100 := by rw [h_len']; exact h_len_hi
  -- characterization for nums'
  have hiff_nums' := Dev.can_split_true_iff nums' m h_len'_lo h_len'_hi hvnums' r' hr'
  -- lift the case from nums to nums'
  rcases hcase with hle2 | hadj
  · -- length ≤ 2 for both
    exact hiff_nums'.mpr (Or.inl (by rw [h_len']; exact hle2))
  · -- adjacent sum ≥ m holds for nums; lift to nums'
    obtain ⟨i, hi, hsum⟩ := hadj
    -- bounds
    have hilen : i < nums.val.length := by omega
    have hi1len : i + 1 < nums.val.length := by omega
    have hi1len' : i + 1 < nums'.val.length := by rw [h_len']; omega
    refine hiff_nums'.mpr (Or.inr ⟨i, by rw [h_len']; omega, ?_⟩)
    -- nums[i] ≤ nums'[i], nums[i+1] ≤ nums'[i+1]
    have h1 : (nums.val[i]'hilen).val ≤ (nums'.val[i]'(by rw [h_len']; omega)).val :=
      h_le i hilen
    have h2 : (nums.val[i + 1]'hi1len).val ≤ (nums'.val[i + 1]'hi1len').val :=
      h_le (i + 1) hi1len
    show m.val ≤ _
    omega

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
