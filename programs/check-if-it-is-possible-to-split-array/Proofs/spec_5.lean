import Aegis.CanSplitArray.Code.Funs

/-
Proof of `spec_5` (check-if-it-is-possible-to-split-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Specs.CanSplitCharacterization

/-!
Characterization of `can_split_array_loop`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.CanSplitArray

namespace Aegis.CanSplitArray.Dev

/-- Monotonicity of the loop step function (needed for the fixpoint equation). -/
theorem loop_mono (nums : Slice I64) (m : I64) (n : Usize) :
    Lean.Order.monotone (f := (fun (g : Usize → Result Bool) =>
      fun (x : Usize) =>
        (can_split_array_loop.body nums m n x) >>= (fun r =>
          match r with
            | cont x => g x
            | done x => ok x))) := by
  intro g₁ g₂ hle
  rw [Lean.Order.le_pi_eq_forall] at hle ⊢
  simp only
  intro x
  exact Lean.Order.MonoBind.bind_mono_right (fun y => by
    cases y with
    | cont v => exact hle v
    | done v => exact Lean.Order.PartialOrder.rel_refl)

/-- One-step unfolding of the loop. -/
theorem loop_unfold (nums : Slice I64) (m : I64) (n i : Usize) :
    can_split_array_loop nums m n i =
      (can_split_array_loop.body nums m n i) >>= (fun r =>
        match r with
          | cont x => can_split_array_loop nums m n x
          | done x => ok x) := by
  rw [can_split_array_loop.eq_1, loop.eq_1]
  simp only [← can_split_array_loop.eq_1]
  congr 1
  funext r
  cases r <;> rfl

/-- The body, rewritten as an explicit bind chain. -/
theorem body_eq (nums : Slice I64) (m : I64) (n i : Usize) :
    can_split_array_loop.body nums m n i =
      (i + 1#usize : Result Usize) >>= (fun i1 =>
        if i1 < n then
          (nums.index_usize i) >>= (fun i2 =>
            (nums.index_usize i1) >>= (fun i3 =>
              (i2 + i3 : Result I64) >>= (fun i4 =>
                if i4 ≥ m then ok (done true) else ok (cont i1))))
        else ok (done false)) := by
  unfold can_split_array_loop.body
  rfl

/-- In-bounds indexing. -/
theorem index_usize_eq_ok (nums : Slice I64) (j : Usize) (hj : j.val < nums.val.length) :
    nums.index_usize j = ok (nums.val[j.val]) := by
  unfold Aeneas.Std.Slice.index_usize
  simp only [Slice.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem hj]

/-- Value of the Usize successor, when in range. -/
theorem succ_eq_ok (i : Usize) (h : i.val + 1 < 2^UScalarTy.Usize.numBits) :
    ∃ v : Usize, (i + 1#usize : Result Usize) = ok v ∧ v.val = i.val + 1 := by
  refine ⟨UScalar.ofNatCore (i.val + 1) (by simpa using h), ?_, ?_⟩
  · show Aeneas.Std.UScalar.add i (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) 1) = _
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
      Aeneas.Std.UScalar.check_bounds
    simp only [UScalar.ofNat, decide_eq_true_eq]
    rw [dif_pos (by simpa using h)]
    rfl
  · rfl

/-- Value recovered from `ofIntCore` when the integer is in range. -/
theorem ofIntCore_val (x : ℤ)
    (h : -(2:ℤ)^(IScalarTy.I64.numBits - 1) ≤ x ∧ x < (2:ℤ)^(IScalarTy.I64.numBits - 1)) :
    (IScalar.ofIntCore x h).val = x := by
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  have hlo : -(2:ℤ)^63 ≤ x := by have := h.1; rw [hnum] at this; exact this
  have hhi : x < (2:ℤ)^63 := by have := h.2; rw [hnum] at this; exact this
  unfold IScalar.val IScalar.bv
  rw [BitVec.toInt_eq_toNat_cond]
  have hval : (IScalar.ofIntCore x h).1.toNat = (x % (2:ℤ)^64).toNat := rfl
  rw [hval]
  simp only [hnum]
  have hpos : (0:ℤ) < 2^64 := by norm_num
  have hnn : (0:ℤ) ≤ x % (2:ℤ)^64 := Int.emod_nonneg _ (by positivity)
  have hlt : x % (2:ℤ)^64 < (2:ℤ)^64 := Int.emod_lt_of_pos _ hpos
  have hmcast : ((x % (2:ℤ)^64).toNat : ℤ) = x % (2:ℤ)^64 := Int.toNat_of_nonneg hnn
  by_cases hx : 0 ≤ x
  · have hmod : x % (2:ℤ)^64 = x := by omega
    rw [hmod] at hmcast ⊢
    split
    · rename_i h; omega
    · rename_i h; push_cast; omega
  · have hmod : x % (2:ℤ)^64 = x + 2^64 := by omega
    rw [show (x % (2:ℤ)^64).toNat = (x + 2^64).toNat from by rw [hmod]]
    split
    · rename_i h; push_cast; omega
    · rename_i h; push_cast; omega

/-- Value of the I64 adder, when the sum is in range. -/
theorem i64_add_eq_ok (a b : I64) (h1 : -(2:ℤ)^(63) ≤ a.val + b.val) (h2 : a.val + b.val < (2:ℤ)^63) :
    ∃ v : I64, (a + b : Result I64) = ok v ∧ v.val = a.val + b.val := by
  show ∃ v : I64, Aeneas.Std.IScalar.add a b = ok v ∧ v.val = a.val + b.val
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true := by
    unfold IScalar.check_bounds
    simp only [decide_eq_true_eq]
    have hn : IScalarTy.I64.numBits = 64 := rfl
    rw [hn]; norm_num; constructor <;> omega
  rw [dif_pos hb]
  have hbounds : -(2:ℤ)^(IScalarTy.I64.numBits - 1) ≤ a.val + b.val ∧
      a.val + b.val < (2:ℤ)^(IScalarTy.I64.numBits - 1) := by
    have hn : IScalarTy.I64.numBits = 64 := rfl
    rw [hn]; norm_num; exact ⟨h1, h2⟩
  exact ⟨IScalar.ofIntCore (a.val + b.val) hbounds, rfl, ofIntCore_val _ hbounds⟩

/-- Characterization of the loop: starting from index `i`, the loop returns `true`
  iff there is an adjacent pair (at index `j ≥ i`, ending before `n`) whose sum is
  at least `m`. -/
theorem loop_char (nums : Slice I64) (m : I64) (n : Usize) (hn : n.val ≤ nums.val.length)
    (hbr : ∀ k : ℕ, k < n.val → 1 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val ≤ 100) :
    ∀ (i : Usize) (d : ℕ), (n.val - i.val ≤ d) →
      ∀ (r : Bool), can_split_array_loop nums m n i = ok r →
        (r = true ↔ ∃ j : ℕ, i.val ≤ j ∧ j + 1 < n.val ∧
          m.val ≤ (nums.val[j]!).val + (nums.val[j + 1]!).val) := by
  intro i d hd
  induction d using Nat.strong_induction_on generalizing i with
  | _ d IH =>
    intro r hloop
    rw [loop_unfold, body_eq] at hloop
    -- the successor bind is in range, otherwise the body would fail
    have hnumbits : i.val + 1 < 2^UScalarTy.Usize.numBits := by
      by_contra hcon
      -- i.val + 1 = 2^bits ⇒ succ fails ⇒ hloop is a fail, contradiction
      have hi_lt : i.val < 2^UScalarTy.Usize.numBits := UScalar.hmax i
      have heq : i.val + 1 = 2^UScalarTy.Usize.numBits := by omega
      -- compute the succ: out of range ⇒ fail
      have hfail : (i + 1#usize : Result Usize) = fail integerOverflow := by
        show Aeneas.Std.UScalar.add i (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) 1) = _
        unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
          Aeneas.Std.UScalar.check_bounds
        have h1 : ((UScalar.ofNat (ty := UScalarTy.Usize) 1 : Usize)).val = 1 := rfl
        have hcond : ¬ (i.val + 1 < 2^UScalarTy.Usize.numBits) := by
          rw [show i.val + 1 = i.val + (UScalar.ofNat (ty := UScalarTy.Usize) 1).val from by rw [h1]]
          omega
        simp only [UScalar.ofNat, decide_eq_true_eq]
        rw [dif_neg (by simpa using hcond)]
        rfl
      rw [hfail] at hloop
      simp at hloop
    obtain ⟨sv, hsv, hsvval⟩ := succ_eq_ok i hnumbits
    rw [show (i + 1#usize : Result Usize) = ok sv from hsv, bind_tc_ok] at hloop
    by_cases hin : sv < n
    · -- i+1 < n
      have hinval : sv.val < n.val := (UScalar.lt_equiv sv n).mp hin
      have hi_bnd : i.val < nums.val.length := by omega
      have hsv_bnd : sv.val < nums.val.length := by omega
      -- now the if and the two index binds
      rw [if_pos hin] at hloop
      rw [index_usize_eq_ok nums i hi_bnd,
          index_usize_eq_ok nums sv hsv_bnd] at hloop
      have hi1_bnd : i.val + 1 < nums.val.length := by omega
      have hb_i : 1 ≤ (nums.val[i.val]).val ∧ (nums.val[i.val]).val ≤ 100 := by
        have := hbr i.val (by omega); rwa [getElem!_pos nums.val i.val hi_bnd] at this
      have hb_sv : 1 ≤ (nums.val[sv.val]).val ∧ (nums.val[sv.val]).val ≤ 100 := by
        have := hbr sv.val (by omega); rwa [getElem!_pos nums.val sv.val hsv_bnd] at this
      -- reduce the Result adder bind via i64_add_eq_ok
      obtain ⟨v, hv, hvval⟩ := i64_add_eq_ok (nums.val[i.val]) (nums.val[sv.val])
        (by have := hb_i; have := hb_sv; omega) (by have := hb_i; have := hb_sv; omega)
      simp only [bind_tc_ok] at hloop
      rw [hv] at hloop
      simp only [bind_tc_ok] at hloop
      -- hloop : (if m ≤ v then ok (done true) else ok (cont sv)) = ok r
      by_cases hsum : m.val ≤ v.val
      · -- returns done true ⇒ r = true
        rw [if_pos (by exact_mod_cast hsum)] at hloop
        rw [bind_tc_ok] at hloop
        constructor
        · intro _
          refine ⟨i.val, le_refl _, ?_, ?_⟩
          · omega
          · have hg1 : (nums.val[i.val]!).val = (nums.val[i.val]).val :=
              congrArg IScalar.val (getElem!_pos nums.val i.val hi_bnd)
            have hg2 : (nums.val[i.val + 1]!).val = (nums.val[sv.val]).val := by
              rw [show i.val + 1 = sv.val from hsvval.symm]
              exact congrArg IScalar.val (getElem!_pos nums.val sv.val hsv_bnd)
            rw [hg1, hg2]
            have : v.val = (nums.val[i.val]).val + (nums.val[sv.val]).val := hvval
            omega
        · intro _
          exact ((Result.ok.injEq).mp hloop).symm
      · -- returns cont sv ⇒ recurse
        rw [if_neg (by exact_mod_cast hsum)] at hloop
        rw [bind_tc_ok] at hloop
        -- hloop : match (cont sv) = ok r, reduces to loop sv = ok r
        have hrec : can_split_array_loop nums m n sv = ok r := hloop
        -- measure at sv
        have hlt : n.val - sv.val < d := by omega
        have := IH (n.val - sv.val) hlt sv (le_refl _) r hrec
        rw [hsvval] at this
        rw [this]
        constructor
        · rintro ⟨j, hj1, hj2, hj3⟩
          exact ⟨j, by omega, hj2, hj3⟩
        · rintro ⟨j, hj1, hj2, hj3⟩
          rcases Nat.lt_or_ge i.val j with hlt' | hge
          · exact ⟨j, by omega, hj2, hj3⟩
          · -- j = i.val, but sum condition fails there
            have hjeq : j = i.val := by omega
            subst hjeq
            exfalso
            apply hsum
            have hg1 : (nums.val[i.val]!).val = (nums.val[i.val]).val :=
              congrArg IScalar.val (getElem!_pos nums.val i.val hi_bnd)
            have hg2 : (nums.val[i.val + 1]!).val = (nums.val[sv.val]).val := by
              rw [show i.val + 1 = sv.val from hsvval.symm]
              exact congrArg IScalar.val (getElem!_pos nums.val sv.val hsv_bnd)
            rw [hg1, hg2] at hj3
            omega
    · -- i+1 ≥ n ⇒ body returns done false ⇒ r = false
      have hinval : ¬ sv.val < n.val := fun hc => hin ((UScalar.lt_equiv sv n).mpr hc)
      rw [if_neg hin] at hloop
      rw [bind_tc_ok] at hloop
      -- hloop : (match done false ...) = ok r, reduces to ok false = ok r
      have hrf : r = false := by
        have heq : (match (done false : ControlFlow Usize Bool) with
              | cont x => can_split_array_loop nums m n x
              | done x => ok x) = (ok false : Result Bool) := rfl
        rw [heq] at hloop
        exact ((Result.ok.injEq).mp hloop).symm
      constructor
      · intro hr; exact absurd hr (by simp [hrf])
      · rintro ⟨j, hj1, hj2, hj3⟩
        -- j ≥ i, j+1 < n ⇒ i+1 ≤ j < n ... but i+1 = sv ≥ n, contradiction
        exfalso
        omega

end Aegis.CanSplitArray.Dev

end -- Specs.CanSplitCharacterization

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
  intro r1 r2 hm1 hm2 hr1
  -- element bounds in `!` form for indices below `n.val`
  have hbr : ∀ k : ℕ, k < (Slice.len nums).val →
      1 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val ≤ 100 := by
    intro k hk
    have hk' : k < nums.val.length := hk
    have := h_nums k hk'
    have he : (nums.val[k]!).val = (nums.val[k]'hk').val :=
      congrArg IScalar.val (getElem!_pos nums.val k hk')
    rw [he]; exact this
  -- unfold the top-level function
  unfold can_split_array at hm1 hm2
  dsimp only at hm1 hm2
  by_cases hle : (Slice.len nums).val ≤ 2
  · -- both branches return `ok true`
    have hr1true : r1 = true := by
      have h1 : (if (Slice.len nums) ≤ 2#usize then (ok true : Result Bool)
          else can_split_array_loop nums m1 (Slice.len nums) 0#usize) = ok r1 := hm1
      rw [if_pos (by exact_mod_cast hle)] at h1
      exact ((Result.ok.injEq).mp h1).symm
    have hr2true : r2 = true := by
      have h2 : (if (Slice.len nums) ≤ 2#usize then (ok true : Result Bool)
          else can_split_array_loop nums m2 (Slice.len nums) 0#usize) = ok r2 := hm2
      rw [if_pos (by exact_mod_cast hle)] at h2
      exact ((Result.ok.injEq).mp h2).symm
    rw [hr1true] at hr1
    exact hr2true
  · -- both go into the loop; use the characterization
    have hnle : (Slice.len nums).val ≤ nums.val.length := le_of_eq rfl
    rw [if_neg (by exact_mod_cast hle)] at hm1 hm2
    have hm1' : can_split_array_loop nums m1 (Slice.len nums) 0#usize = ok r1 := hm1
    have hm2' : can_split_array_loop nums m2 (Slice.len nums) 0#usize = ok r2 := hm2
    -- m1 loop
    have hc1 := Aegis.CanSplitArray.Dev.loop_char nums m1 (Slice.len nums) hnle hbr
      0#usize (Slice.len nums).val (le_refl _) r1 hm1'
    have hc2 := Aegis.CanSplitArray.Dev.loop_char nums m2 (Slice.len nums) hnle hbr
      0#usize (Slice.len nums).val (le_refl _) r2 hm2'
    rw [hr1] at hc1
    obtain ⟨j, hj1, hj2, hj3⟩ := hc1.mp rfl
    -- same pair works for m2 since m2 ≤ m1
    have : m2.val ≤ (nums.val[j]!).val + (nums.val[j + 1]!).val := by omega
    have hr2 : r2 = true := hc2.mpr ⟨j, hj1, hj2, this⟩
    exact hr2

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
