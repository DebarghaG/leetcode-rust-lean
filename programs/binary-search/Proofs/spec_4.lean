import Aegis.Search.Code.Funs

/-
Proof of `spec_4` (binary-search).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.Search.search`

LeetCode problem `binary-search`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

theorem result_ok_inj {α : Type*} {a b : α} (h : ok a = ok b) : a = b := by
  unfold Aeneas.Std.Result ok at h
  have hret : Data.Coinductive.ITreeF.ret a = Data.Coinductive.ITreeF.ret b :=
    Data.Coinductive.ITree.fold_injective h
  injection hret with ha

namespace AegisSpec.Search

def entry (nums : Slice Std.I64) (i : ℕ) (h : i < nums.val.length) : ℤ :=
  (nums.val.get ⟨i, h⟩).val

def SortedStrict (nums : Slice Std.I64) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < nums.val.length),
    entry nums i (Nat.lt_trans (Nat.lt_succ_self i) h) < entry nums (i + 1) h

def Occurs (nums : Slice Std.I64) (target : Std.I64) : Prop :=
  ∃ (i : ℕ) (h : i < nums.val.length), entry nums i h = target.val

def Pre (nums : Slice Std.I64) (target : Std.I64) : Prop :=
  1 ≤ nums.val.length ∧
  nums.val.length ≤ 10000 ∧
  SortedStrict nums ∧
  (∀ (i : ℕ) (h : i < nums.val.length),
      -10000 ≤ entry nums i h ∧ entry nums i h ≤ 10000) ∧
  -10000 ≤ target.val ∧
  target.val ≤ 10000

/-- The function returns a result r and the following holds. If there exists an index i with 0 <= i < len(nums) and nums[i] = target, then 0 <= r < len(nums) and nums[r] = target. If no such index exists, then r = -1.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_1 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∃ r, Aegis.Search.search nums target = ok r ∧
      (Occurs nums target →
        0 ≤ r.val ∧ r.val < (nums.val.length : ℤ) ∧
          (∀ (h : r.val.toNat < nums.val.length),
            entry nums r.val.toNat h = target.val)) ∧
      (¬ Occurs nums target → r.val = -1) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∃ r, Aegis.Search.search nums target = ok r ∧
      (Occurs nums target →
        0 ≤ r.val ∧ r.val < (nums.val.length : ℤ) ∧
          (∀ (h : r.val.toNat < nums.val.length),
            entry nums r.val.toNat h = target.val)) ∧
      (¬ Occurs nums target → r.val = -1)) := by
  sorry

/-- The function returns a result r; it does not fail with overflow, out-of-bounds access, or panic.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_2 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∃ r, Aegis.Search.search nums target = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∃ r, Aegis.Search.search nums target = ok r) := by
  sorry

/-- Whenever the function returns a result r, either r = -1 or 0 <= r < len(nums).
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_3 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r →
      r.val = -1 ∨ (0 ≤ r.val ∧ r.val < (nums.val.length : ℤ)) := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r →
      r.val = -1 ∨ (0 ≤ r.val ∧ r.val < (nums.val.length : ℤ))) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r → r.val ≠ -1 →
      0 ≤ r.val ∧ r.val < (nums.val.length : ℤ) ∧
        (∀ (h : r.val.toNat < nums.val.length),
          entry nums r.val.toNat h = target.val)) := by
  sorry

/-- Whenever the function returns a result r and target does not occur in nums, i.e. for every i with 0 <= i < len(nums), nums[i] != target, then r = -1.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_5 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r →
      (∀ (i : ℕ) (h : i < nums.val.length), entry nums i h ≠ target.val) →
      r.val = -1 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r →
      (∀ (i : ℕ) (h : i < nums.val.length), entry nums i h ≠ target.val) →
      r.val = -1) := by
  sorry

/-- Whenever the function returns a result r and r = -1, then target does not occur in nums, i.e. for every i with 0 <= i < len(nums), nums[i] != target.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_6 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r → r.val = -1 →
      ∀ (i : ℕ) (h : i < nums.val.length), entry nums i h ≠ target.val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r → r.val = -1 →
      ∀ (i : ℕ) (h : i < nums.val.length), entry nums i h ≠ target.val) := by
  sorry

/-- Whenever the function returns a result r, target occurs in nums (there exists i with 0 <= i < len(nums) and nums[i] = target) if and only if r != -1.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_7 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r → (Occurs nums target ↔ r.val ≠ -1) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r → (Occurs nums target ↔ r.val ≠ -1)) := by
  sorry

/-- Whenever the function returns a result r and target occurs in nums, then for every i with 0 <= i < len(nums), if nums[i] = target then r = i.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_8 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r → Occurs nums target →
      ∀ (i : ℕ) (h : i < nums.val.length), entry nums i h = target.val → r.val = (i : ℤ) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r → Occurs nums target →
      ∀ (i : ℕ) (h : i < nums.val.length), entry nums i h = target.val → r.val = (i : ℤ)) := by
  sorry

/-- Whenever the function returns a result r with 0 <= r < len(nums), then for every i with 0 <= i < r, nums[i] < target, and for every i with r < i < len(nums), target < nums[i].
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_9 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r →
      0 ≤ r.val → r.val < (nums.val.length : ℤ) →
      (∀ (i : ℕ) (hir : i < r.val.toNat) (h : i < nums.val.length),
        entry nums i h < target.val) ∧
      (∀ (i : ℕ) (hri : r.val.toNat < i) (h : i < nums.val.length),
        target.val < entry nums i h) := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r →
      0 ≤ r.val → r.val < (nums.val.length : ℤ) →
      (∀ (i : ℕ) (hir : i < r.val.toNat) (h : i < nums.val.length),
        entry nums i h < target.val) ∧
      (∀ (i : ℕ) (hri : r.val.toNat < i) (h : i < nums.val.length),
        target.val < entry nums i h)) := by
  sorry

open Aeneas.Std in
/-- In-bounds evaluation of `index_usize`: it succeeds and yields the array entry. -/
theorem index_usize_eq_ok (s : Slice Std.I64) (i : Std.Usize) (h : i.val < s.val.length) :
    s.index_usize i = ok (s[i]) := by
  have hq : s[i]? = some s[i] := by simp
  rw [Slice.index_usize.eq_def, hq]

open Aeneas.Std in
/-- The Aeneas `Slice` getElem agrees with the Mathlib `List` get on the coerced list. -/
theorem slice_getElem_eq (s : Slice Std.I64) (i : ℕ) (h : i < s.val.length) :
    ((s[i]'(by exact h)).val) = (s.val.get ⟨i, h⟩).val := rfl

open Aeneas.Std in
/-- Two unsigned scalars with the same value are equal. -/
theorem uscalar_ext_val {ty : UScalarTy} {a b : UScalar ty} (h : a.val = b.val) : a = b := by
  cases a; cases b
  exact congrArg UScalar.mk (BitVec.eq_of_toNat_eq h)

open Aeneas.Std in
/-- Value of a successful `UScalar` subtraction. -/
theorem usub_val (x y : Std.Usize) (h : y.val ≤ x.val) :
    (x - y : Result Std.Usize) = ok ⟨x.val - y.val, lt_of_le_of_lt (Nat.sub_le _ _) (UScalar.hmax x)⟩ := by
  rw [show (x - y : Result Std.Usize) = Aeneas.Std.UScalar.sub x y from rfl,
    Aeneas.Std.UScalar.sub, if_neg (by simpa using Nat.le_of_not_lt (fun hc => absurd h (not_le.mpr hc)))]
  congr 1
  apply uscalar_ext_val
  show (BitVec.ofNat UScalarTy.Usize.numBits (Sub.sub x.val y.val)).toNat = x.val - y.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (UScalar.hmax x))

open Aeneas.Std in
/-- Value of a successful `UScalar` division by 2. -/
theorem udiv_val (x : Std.Usize) :
    (x / 2#usize : Result Std.Usize) = ok ⟨x.val / 2, lt_of_le_of_lt (Nat.div_le_self _ _) (UScalar.hmax x)⟩ := by
  have hd2 : ((2#usize : Std.Usize)).val = 2 := rfl
  have hne : (((2#usize : Std.Usize)).bv != 0) = true := by
    have hv : ((2#usize : Std.Usize)).val = 0 → False := by
      intro hc; rw [hd2] at hc; omega
    by_contra hc
    apply hv
    have : ((2#usize : Std.Usize)).bv = 0 := by
      cases hb : ((2#usize : Std.Usize)).bv != 0 <;> simp_all
    rw [UScalar.val, this]; rfl
  rw [show (x / 2#usize : Result Std.Usize) = Aeneas.Std.UScalar.div x (2#usize) from rfl,
    Aeneas.Std.UScalar.div, if_pos hne]
  apply congrArg ok
  apply uscalar_ext_val
  rw [UScalar.val, UScalar.val]
  show (x.bv.udiv ((2#usize : Std.Usize)).bv).toNat = x.val / 2
  rw [BitVec.udiv_eq, BitVec.toNat_udiv]
  rfl

open Aeneas.Std in
/-- Value of a successful `UScalar` addition (no overflow). -/
theorem uadd_val (x y : Std.Usize) (hov : x.val + y.val < 2 ^ UScalarTy.Usize.numBits) :
    (x + y : Result Std.Usize) = ok ⟨x.val + y.val, hov⟩ := by
  have hcb : UScalar.check_bounds UScalarTy.Usize (x.val + y.val) = true := by
    rw [UScalar.check_bounds, decide_eq_true_eq]; exact hov
  rw [show (x + y : Result Std.Usize) = Aeneas.Std.UScalar.add x y from rfl,
    Aeneas.Std.UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, dif_pos hcb]
  rfl

open Aeneas.Std in
/-- Characterization of `search_loop` on a sorted array: the result is either `-1`
  (target not in range `[lo, hi)`), or an index `r` with `lo ≤ r < hi` where the
  entry equals the target. -/
theorem search_loop_char (nums : Slice Std.I64) (target : Std.I64)
    (hlen10000 : nums.val.length ≤ 2 ^ 63) :
    ∀ (n : ℕ) (lo hi : Std.Usize), lo.val ≤ hi.val → hi.val ≤ nums.val.length →
      hi.val - lo.val = n →
      ∃ r : Std.I64, Aegis.Search.search_loop nums target lo hi = ok r ∧
        (r.val = -1 ∨ (lo.val ≤ r.val ∧ r.val < hi.val ∧
          ∀ (h : r.val.toNat < nums.val.length),
            entry nums r.val.toNat h = target.val)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi hlohi hlen hn
    set negone : Std.I64 := ⟨-1⟩ with hn1
    rw [Aegis.Search.search_loop.eq_def, Aeneas.Std.loop.eq_def]
    dsimp only
    by_cases hlt : lo.val < hi.val
    · -- searching case
      have hbody : lo < hi := hlt
      have hbdef := Aegis.Search.search_loop.body.eq_def nums target lo hi
      -- reduce the arithmetic binds
      rw [hbdef, if_pos hbody]
      rw [show (hi - lo : Result Std.Usize)
            = ok (⟨hi.val - lo.val, lt_of_le_of_lt (Nat.sub_le _ _) (UScalar.hmax hi)⟩ : Std.Usize)
          from usub_val hi lo hlohi]
      rw [Std.pure_bind]
      -- name the intermediate index value  i := hi - lo
      set i : Std.Usize := ⟨hi.val - lo.val, lt_of_le_of_lt (Nat.sub_le _ _) (UScalar.hmax hi)⟩
        with hi_def
      rw [udiv_val i]
      rw [Std.pure_bind]
      -- name the midpoint  m := i / 2
      set m : Std.Usize := ⟨i.val / 2, lt_of_le_of_lt (Nat.div_le_self _ _) (UScalar.hmax i)⟩
        with hm_def
      have hmval : m.val = (hi.val - lo.val) / 2 := rfl
      have hmidlt : m.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax m
      have hov : lo.val + m.val < 2 ^ UScalarTy.Usize.numBits := by
        have hle : lo.val + m.val ≤ hi.val := by rw [hmval]; omega
        exact lt_of_le_of_lt hle (UScalar.hmax hi)
      rw [uadd_val lo m hov]
      rw [Std.pure_bind]
      -- bounds on the midpoint
      have hmidx : lo.val + m.val < hi.val := by
        rw [hmval]; omega
      have hmid_len : (⟨lo.val + m.val, hov⟩ : Std.Usize).val < nums.val.length := by
        show lo.val + m.val < nums.val.length
        omega
      -- reduce index_usize
      rw [index_usize_eq_ok nums (⟨lo.val + m.val, hov⟩ : Std.Usize) hmid_len]
      rw [Std.pure_bind]
      -- name the midpoint UScalar
      set midU : Std.Usize := ⟨lo.val + m.val, hov⟩ with hmidU_def
      have hmidU_val : midU.val = lo.val + m.val := rfl
      have hlo_mid : lo.val ≤ midU.val := by rw [hmidU_val]; omega
      have hmid_hi : midU.val < hi.val := hmidx
      -- the entry at mid equals target iff the array value equals target
      by_cases hfeq : nums[midU] = target
      · -- found case
        rw [if_pos hfeq]
        have hmid_lt : midU.val < 2 ^ 63 := by
          have h1 : midU.val < nums.val.length := hmid_len
          have h2 : nums.val.length ≤ 2 ^ 63 := hlen10000
          omega
        have hcast_val_n : (UScalar.hcast IScalarTy.I64 midU).val = (midU.val : ℤ) := by
          show (BitVec.zeroExtend IScalarTy.I64.numBits midU.bv).toInt = (midU.bv.toNat : ℤ)
          rw [BitVec.zeroExtend_eq_setWidth, BitVec.toInt_setWidth]
          have hbits : IScalarTy.I64.numBits = 64 := rfl
          rw [hbits]
          apply Int.bmod_eq_of_le
          · have : (0 : ℤ) ≤ (midU.bv.toNat : ℤ) := Int.natCast_nonneg _
            omega
          · have hb : (midU.bv.toNat : ℤ) < 2 ^ 63 := by exact_mod_cast hmid_lt
            have h63 : ((2 ^ (64 : ℕ) : ℤ) + 1) / 2 = 2 ^ 63 := by norm_num
            push_cast
            omega
        refine ⟨UScalar.hcast IScalarTy.I64 midU, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
        · rw [Aeneas.Std.lift, Std.pure_bind, Aeneas.Std.bind_ok]
        · rw [hcast_val_n]; exact_mod_cast hlo_mid
        · rw [hcast_val_n]; exact_mod_cast hmid_hi
        · -- entry equals target
          intro h
          have htoNat : ((UScalar.hcast IScalarTy.I64 midU).val).toNat = midU.val := by
            rw [hcast_val_n]; rfl
          have key : ∀ (j : ℕ) (hj : j < nums.val.length),
              j = midU.val → entry nums j hj = target.val := by
            intro j hj hjmid
            subst hjmid
            show (nums.val.get ⟨midU.val, hj⟩).val = target.val
            have hge := slice_getElem_eq nums midU.val hj
            have hval : (nums[midU]).val = target.val := by rw [hfeq]
            rw [← hge]; exact hval
          exact key _ h htoNat
      · rw [if_neg hfeq]
        by_cases hflt : nums[midU] < target
        · -- target is in upper half: recurse on (mid+1, hi)
          rw [if_pos hflt]
          have hone : ((1#usize : Std.Usize)).val = 1 := rfl
          have hov1 : midU.val + (1#usize : Std.Usize).val < 2 ^ UScalarTy.Usize.numBits := by
            have hhmax : hi.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax hi
            rw [hone]; omega
          rw [show (midU + 1#usize : Result Std.Usize)
                = ok (⟨midU.val + (1#usize : Std.Usize).val, hov1⟩ : Std.Usize)
              from uadd_val midU (1#usize) hov1]
          rw [Std.pure_bind]
          -- name the new lower bound
          set lo1 : Std.Usize := ⟨midU.val + (1#usize : Std.Usize).val, hov1⟩ with hlo1_def
          have hlo1_val : lo1.val = midU.val + 1 := by
            show midU.val + (1#usize : Std.Usize).val = midU.val + 1; rfl
          -- the loop on the new range is search_loop
          have hloop_eq : (loop (fun x => Aegis.Search.search_loop.body nums target x.1 x.2)
                (lo1, hi) : Result Std.I64)
              = Aegis.Search.search_loop nums target lo1 hi := by
            rw [Aegis.Search.search_loop.eq_def, Aeneas.Std.loop.eq_def]
          rw [Aeneas.Std.bind_ok]
          show (∃ r : Std.I64,
                (loop (fun x => Aegis.Search.search_loop.body nums target x.1 x.2)
                  (lo1, hi) : Result Std.I64) = ok r ∧
                (r.val = -1 ∨ (lo.val ≤ r.val ∧ r.val < hi.val ∧
                  ∀ (h : r.val.toNat < nums.val.length),
                    entry nums r.val.toNat h = target.val)))
          rw [hloop_eq]
          -- apply induction hypothesis
          have hle1 : lo1.val ≤ hi.val := by rw [hlo1_val]; omega
          have hmeas : hi.val - lo1.val < n := by
            rw [hlo1_val]; omega
          obtain ⟨r, hr, hdisj⟩ := ih (hi.val - lo1.val) hmeas lo1 hi hle1 hlen rfl
          refine ⟨r, hr, ?_⟩
          rcases hdisj with hneg | ⟨hlo, hhi, hent⟩
          · exact Or.inl hneg
          · refine Or.inr ⟨?_, hhi, hent⟩
            have hle : lo.val ≤ lo1.val := by rw [hlo1_val]; omega
            have hval : (lo.val : ℤ) ≤ (lo1.val : ℤ) := by exact_mod_cast hle
            exact le_trans hval hlo
        · -- target is in lower half: recurse on (lo, mid)
          rw [if_neg hflt]
          have hov2 : lo.val + m.val < 2 ^ UScalarTy.Usize.numBits := hov
          -- the loop on the new range is search_loop
          have hloop_eq : (loop (fun x => Aegis.Search.search_loop.body nums target x.1 x.2)
                (lo, midU) : Result Std.I64)
              = Aegis.Search.search_loop nums target lo midU := by
            rw [Aegis.Search.search_loop.eq_def, Aeneas.Std.loop.eq_def]
          rw [Aeneas.Std.bind_ok]
          show (∃ r : Std.I64,
                (loop (fun x => Aegis.Search.search_loop.body nums target x.1 x.2)
                  (lo, midU) : Result Std.I64) = ok r ∧
                (r.val = -1 ∨ (lo.val ≤ r.val ∧ r.val < hi.val ∧
                  ∀ (h : r.val.toNat < nums.val.length),
                    entry nums r.val.toNat h = target.val)))
          rw [hloop_eq]
          -- apply induction hypothesis
          have hlo_midU : lo.val ≤ midU.val := hlo_mid
          have hmidU_len : midU.val ≤ nums.val.length := le_of_lt hmid_len
          have hmeas : midU.val - lo.val < n := by omega
          obtain ⟨r, hr, hdisj⟩ := ih (midU.val - lo.val) hmeas lo midU hlo_midU hmidU_len rfl
          refine ⟨r, hr, ?_⟩
          rcases hdisj with hneg | ⟨hlo, hhi, hent⟩
          · exact Or.inl hneg
          · refine Or.inr ⟨hlo, ?_, hent⟩
            have hlt : r.val < (midU.val : ℤ) := hhi
            have hmid : (midU.val : ℤ) < (hi.val : ℤ) := by exact_mod_cast hmid_hi
            exact lt_trans hlt hmid
    · -- empty range: return -1
      have hbody : ¬ (lo < hi) := hlt
      have hb : Aegis.Search.search_loop.body nums target lo hi
          = ok (ControlFlow.done negone) := by
        rw [Aegis.Search.search_loop.body.eq_def, if_neg hbody]; rfl
      refine ⟨negone, ?_, Or.inl rfl⟩
      rw [hb]
      simp only [Std.pure_bind]

/-- Whenever the function returns a result r and r != -1, then 0 <= r < len(nums) and nums[r] = target.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_4 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r → r.val ≠ -1 →
      0 ≤ r.val ∧ r.val < (nums.val.length : ℤ) ∧
        (∀ (h : r.val.toNat < nums.val.length),
          entry nums r.val.toNat h = target.val) := by
  intro r hr hne
  have hlen10000 : nums.val.length ≤ 2 ^ 63 := by
    have h2 : nums.val.length ≤ 10000 := hpre.2.1
    omega
  have hsearch : Aegis.Search.search nums target
      = Aegis.Search.search_loop nums target 0#usize (Slice.len nums) := rfl
  rw [hsearch] at hr
  obtain ⟨r', hr', hdisj⟩ :=
    AegisSpec.Search.search_loop_char nums target hlen10000
      (nums.val.length) 0#usize (Slice.len nums)
      (by simp) (by simp) (by simp)
  have hrr : r' = r := by
    have heq : (ok r' : Result Std.I64) = ok r := by rw [← hr', hr]
    exact result_ok_inj heq
  subst hrr
  have hlen_eq : (Slice.len nums).val = nums.val.length := rfl
  rcases hdisj with hneg | ⟨hlo, hhi, hent⟩
  · exact absurd hneg hne
  · refine ⟨?_, ?_, hent⟩
    · have h0 : (0 : ℤ) ≤ ((0#usize : Std.Usize).val : ℤ) := by positivity
      exact le_trans h0 hlo
    · rw [hlen_eq] at hhi
      exact_mod_cast hhi

end AegisSpec.Search
