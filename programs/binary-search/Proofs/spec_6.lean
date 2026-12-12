import Aegis.Search.Code.Funs

/-
Proof of `spec_6` (binary-search).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.Search.Code.Correctness

/-!
# Correctness of `Aegis.Search.search`

Helper lemmas toward the specification `spec_6`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.Search

namespace SearchCorrectness

variable (nums : Aeneas.Std.Slice Aeneas.Std.I64)

/-- Value-extraction function from a `Result`: recovers the value carried by `ok`. -/
noncomputable def resultVal {α : Type} (t : Aeneas.Std.Result α) : Option α := by
  cases t with
  | ret x => exact some x
  | div => exact none
  | vis eff k => exact none

theorem resultVal_ok {α : Type} (a : α) :
    resultVal (Aeneas.Std.Result.ok a) = some a := by
  unfold resultVal
  rfl

/-- Injectivity of the `ok` constructor. -/
theorem ok_inj {α : Type} (a b : α)
    (h : (Aeneas.Std.Result.ok a : Aeneas.Std.Result α)
        = Aeneas.Std.Result.ok b) : a = b := by
  have := congrArg resultVal h
  rw [resultVal_ok, resultVal_ok] at this
  exact Option.some.inj this

/-- The integer value stored at index `k` of a slice. -/
def valAt (k : ℕ) (h : k < nums.val.length) : ℤ :=
  (nums.val.get ⟨k, h⟩).val

/-- Length of the underlying list equals the slice length. -/
theorem list_length {n : ℕ} (l : Aeneas.Data.ListN.ListN Aeneas.Std.I64 n) :
    (l.toList).length = n := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [show (Aeneas.Data.ListN.ListN.cons x xs).toList = x :: xs.toList from rfl]
    simp [ih]

theorem slice_length (nums : Aeneas.Std.Slice Aeneas.Std.I64) :
    (nums.val).length = nums.leng := by
  unfold Aeneas.Std.Slice.val
  exact list_length nums.list

/-- Unfolding equation for one iteration of the loop. -/
theorem search_loop_unfold (nums : Aeneas.Std.Slice Aeneas.Std.I64)
    (target : Aeneas.Std.I64) (lo hi : Aeneas.Std.Usize) :
    search_loop nums target lo hi =
      (do
        let r ← search_loop.body nums target lo hi
        match r with
          | Aeneas.Std.ControlFlow.cont x => search_loop nums target x.1 x.2
          | Aeneas.Std.ControlFlow.done x => Aeneas.Std.Result.ok x) := by
  conv_lhs => rw [search_loop.eq_def]
  unfold Aeneas.Std.loop
  congr 1
  funext r
  cases r with
  | cont x =>
    show Aeneas.Std.loop _ x = search_loop nums target x.1 x.2
    rw [search_loop.eq_def]
  | done x => rfl

/-- Monotonicity: if the array is strictly sorted adjacently, then `valAt` is
monotone in the index. -/
theorem valAt_mono
    (hsorted : ∀ (i : ℕ) (h : i + 1 < nums.val.length),
      valAt nums i (by omega) < valAt nums (i + 1) h)
    {a b : ℕ} (hab : a ≤ b) (hb : b < nums.val.length) :
    valAt nums a (by omega) ≤ valAt nums b hb := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact le_refl _
  | succ n ih =>
    rcases Nat.lt_or_ge a (n + 1) with h | h
    · -- a ≤ n
      have han : a ≤ n := by omega
      have hn : n < nums.val.length := by omega
      have h1 : valAt nums a (by omega) ≤ valAt nums n hn := ih han hn
      have h2 : valAt nums n hn < valAt nums (n + 1) hb := hsorted n (by omega)
      omega
    · -- a = n + 1
      have heq : a = n + 1 := by omega
      subst heq
      exact le_refl _

/-- Value retrieved by `Slice.index_usize` for an in-bounds index. -/
theorem index_usize_eq {k : ℕ} (hk : k < nums.leng) :
    ∀ (i : Aeneas.Std.Usize), i.val = k →
      Aeneas.Std.Slice.index_usize nums i
        = Aeneas.Std.Result.ok (nums.val.get ⟨k, by rw [slice_length]; exact hk⟩) := by
  intro i hi
  have hlen : (nums.val).length = nums.leng := slice_length nums
  have hkb : k < nums.val.length := by rw [hlen]; exact hk
  unfold Aeneas.Std.Slice.index_usize
  have hilt : i.val < nums.leng := by rw [hi]; exact hk
  have key : nums[i]? = some (nums.val.get ⟨i.val, by rw [slice_length]; exact hilt⟩) := by
    show (↑nums : List Aeneas.Std.I64)[i.val]? = some (nums.val.get ⟨i.val, _⟩)
    exact List.getElem?_eq_getElem (by rw [slice_length nums]; exact hilt)
  rw [key]
  subst hi
  rfl

/-- Value of `x - y` when `y.val ≤ x.val`. -/
theorem usub_eq (x y : Aeneas.Std.Usize) (h : y.val ≤ x.val)
    (hb : x.val < 2^Aeneas.Std.UScalarTy.Usize.numBits) :
    ∃ w : Aeneas.Std.Usize, (x - y : Aeneas.Std.Result Aeneas.Std.Usize) = Aeneas.Std.Result.ok w ∧ w.val = x.val - y.val := by
  have hlt : ¬ ((x : Aeneas.Std.Usize) < y) := not_lt.mpr h
  refine ⟨⟨BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (x.val - y.val)⟩, ?_, ?_⟩
  · show (if (x:Aeneas.Std.Usize) < y then Aeneas.Std.Result.fail _
          else Aeneas.Std.Result.ok (BitVec.ofNat _ (x.val - y.val)#uscalar)) = _
    rw [if_neg hlt]
  · show ((BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (x.val - y.val)).toNat) = x.val - y.val
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

/-- Value of `x / y` when `y.val ≠ 0`. -/
theorem udiv_eq (x y : Aeneas.Std.Usize) (h : y.val ≠ 0) :
    ∃ w : Aeneas.Std.Usize, (x / y : Aeneas.Std.Result Aeneas.Std.Usize) = Aeneas.Std.Result.ok w ∧ w.val = x.val / y.val := by
  have hbv : y.bv ≠ 0 := by
    intro hc
    apply h
    show y.bv.toNat = 0
    rw [hc]; rfl
  refine ⟨⟨BitVec.udiv x.bv y.bv⟩, ?_, ?_⟩
  · show Aeneas.Std.UScalar.div x y = Aeneas.Std.Result.ok _
    unfold Aeneas.Std.UScalar.div
    rw [if_pos (by simpa using hbv)]
  · show (BitVec.udiv x.bv y.bv).toNat = x.val / y.val
    show (x.bv / y.bv).toNat = x.val / y.val
    rw [BitVec.toNat_udiv]
    rfl

/-- Value of `x + y` when the sum is in range. -/
theorem uadd_eq (x y : Aeneas.Std.Usize)
    (hb : x.val + y.val < 2^Aeneas.Std.UScalarTy.Usize.numBits) :
    ∃ w : Aeneas.Std.Usize, (x + y : Aeneas.Std.Result Aeneas.Std.Usize) = Aeneas.Std.Result.ok w ∧ w.val = x.val + y.val := by
  refine ⟨Aeneas.Std.UScalar.ofNatCore (x.val + y.val) hb, ?_, rfl⟩
  show Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize (x.val + y.val) = _
  unfold Aeneas.Std.UScalar.tryMk
  have hopt : Aeneas.Std.UScalar.tryMkOpt Aeneas.Std.UScalarTy.Usize (x.val + y.val)
      = some (Aeneas.Std.UScalar.ofNatCore (x.val + y.val) hb) := by
    unfold Aeneas.Std.UScalar.tryMkOpt
    simp only [Aeneas.Std.UScalar.check_bounds, decide_eq_true_eq]
    rw [dif_pos (by simpa using hb)]
  rw [hopt]
  rfl

/-- The value of a `hcast` into I64 of a small Usize is nonnegative. -/
theorem hcast_I64_val_nonneg (mid : Aeneas.Std.Usize) (hsmall : mid.val < 2 ^ 14) :
    (0 : ℤ) ≤ (UScalar.hcast .I64 mid).val := by
  have h : (UScalar.hcast .I64 mid).val = (mid.val : ℤ) := by
    unfold UScalar.hcast BitVec.zeroExtend
    show (BitVec.setWidth IScalarTy.I64.numBits mid.bv).toInt = (mid.bv.toNat : ℤ)
    rw [BitVec.toInt_setWidth]
    have hval : mid.bv.toNat = mid.val := rfl
    rw [hval]
    have hnum : IScalarTy.I64.numBits = 64 := rfl
    have hle : (-( (2:ℤ) ^ IScalarTy.I64.numBits / 2)) ≤ (mid.val : ℤ) := by
      have h2 : (0:ℤ) ≤ (2:ℤ) ^ IScalarTy.I64.numBits / 2 := by positivity
      omega
    have hlt : (mid.val : ℤ) < ((2:ℤ) ^ IScalarTy.I64.numBits + 1) / 2 := by
      have h64 : (2:ℤ) ^ IScalarTy.I64.numBits = 2^64 := by rw [hnum]
      rw [h64]
      have : (mid.val : ℤ) < 2^14 := by exact_mod_cast hsmall
      norm_num
      omega
    exact Int.bmod_eq_of_le hle hlt
  rw [h]; positivity

/-- The main correctness invariant: if the loop starting at `[lo, hi)` terminates
with result `-1`, then no index in `[lo, hi)` holds `target`. -/
theorem search_loop_neg_invariant
    (hsorted : ∀ (i : ℕ) (h : i + 1 < nums.val.length),
      valAt nums i (by omega) < valAt nums (i + 1) h)
    (target : Aeneas.Std.I64) :
    ∀ (n : ℕ) (lo hi : Aeneas.Std.Usize),
      hi.val - lo.val = n → lo.val ≤ hi.val → hi.val ≤ nums.leng → nums.leng ≤ 10000 →
      ∀ (r : Aeneas.Std.I64), search_loop nums target lo hi = Aeneas.Std.Result.ok r →
        r.val = -1 →
      ∀ (k : ℕ) (hk : k < nums.val.length), lo.val ≤ k → k < hi.val →
        valAt nums k hk ≠ target.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi hn hlo hhi hlen10000 r hloop hr k hk hlk hkhi
    -- bounds on hi.val
    have hlen : nums.val.length = nums.leng := slice_length nums
    have hbig : (10000 : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      show (10000 : ℕ) < 2 ^ System.Platform.numBits
      have hb : 14 ≤ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> omega
      calc (10000 : ℕ) < 2 ^ 14 := by norm_num
        _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hb
    have hhilt : hi.val < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      have h2 : hi.val ≤ 10000 := by omega
      omega
    have hlole : lo.val ≤ hi.val := hlo
    rw [search_loop_unfold] at hloop
    by_cases hlt : lo < hi
    · -- main case
      -- the body
      have hbody : search_loop.body nums target lo hi =
          (do let i ← hi - lo
              let i1 ← i / 2#usize
              let mid ← lo + i1
              let i2 ← Slice.index_usize nums mid
              if i2 = target then
                let i3 ← lift (UScalar.hcast .I64 mid)
                ok (done i3)
              else if i2 < target then
                let lo1 ← mid + 1#usize
                ok (cont (lo1, hi))
              else
                ok (cont (lo, mid))) := by
        conv_lhs => rw [search_loop.body.eq_def]
        rw [if_pos hlt]
      -- compute the sub-results
      obtain ⟨i, hi_sub, i_val⟩ := usub_eq hi lo hlole hhilt
      obtain ⟨i1, hi_div, i1_val⟩ := udiv_eq i (2#usize) (by decide)
      -- mid bound: lo + i1 < 2^numBits
      have hi_lt : i.val = hi.val - lo.val := i_val
      have hi_pos : 1 ≤ i.val := by
        have : lo.val < hi.val := hlt
        omega
      have htwo : (2#usize : Aeneas.Std.Usize).val = 2 := by decide
      have hmid_lt_hi : lo.val + i1.val < hi.val := by
        -- i1.val = i.val / 2 = (hi.val - lo.val)/2
        have : i1.val = (hi.val - lo.val) / 2 := by rw [i1_val, i_val, htwo]
        omega
      have hmid_bound : lo.val + i1.val < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
        have : lo.val + i1.val < hi.val := hmid_lt_hi
        omega
      obtain ⟨mid, hi_add, mid_val⟩ := uadd_eq lo i1 hmid_bound
      -- mid value bounds
      have hmid_lo : lo.val ≤ mid.val := by omega
      have hmid_hi : mid.val < hi.val := by omega
      have hmid_lt_leng : mid.val < nums.leng := by
        have : mid.val < hi.val := hmid_hi
        have : hi.val ≤ nums.leng := hhi
        omega
      -- the index lookup
      have hmidleng : mid.val < nums.leng := hmid_lt_leng
      have hi_lookup : Slice.index_usize nums mid
          = Aeneas.Std.Result.ok (nums.val.get ⟨mid.val, by rw [slice_length]; exact hmid_lt_leng⟩) :=
        index_usize_eq nums hmid_lt_leng mid rfl
      set i2 := nums.val.get ⟨mid.val, by rw [slice_length]; exact hmid_lt_leng⟩ with hi2_def
      -- small bound on mid.val for hcast nonnegativity
      have hmid_small : mid.val < 2 ^ 14 := by
        have h1 : mid.val < hi.val := hmid_hi
        have h2 : (10000 : ℕ) ≤ 2 ^ 14 := by norm_num
        omega
      -- substitute body and reduce binds
      rw [hbody] at hloop
      simp only [hi_sub, hi_div, hi_add, hi_lookup, bind_ok] at hloop
      -- relate i2.val to valAt at mid
      have hi2_mid : i2.val = valAt nums mid.val (by rw [hlen]; exact hmid_lt_leng) := by
        rw [hi2_def]; rfl
      -- case split on the comparisons
      rcases lt_trichotomy i2 target with hcase | hcase | hcase
      · -- i2 < target: search_loop (mid+1) hi = ok r, apply IH
        -- reduce the ifs
        have hne : i2 ≠ target := ne_of_lt hcase
        rw [if_neg hne, if_pos hcase] at hloop
        -- obtain the Usize value lo1 = mid + 1
        obtain ⟨lo1, hlo1_add, lo1_val⟩ := uadd_eq mid (1#usize) (by
          show mid.val + (1#usize).val < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits
          have h1 : mid.val < hi.val := hmid_hi
          have h2 : (1#usize : Aeneas.Std.Usize).val = 1 := by decide
          omega)
        -- reduce hloop to search_loop nums target lo1 hi = ok r
        rw [hlo1_add, bind_ok, bind_ok] at hloop
        -- hloop : search_loop nums target lo1 hi = ok r
        have hlo1_val1 : lo1.val = mid.val + 1 := by
          rw [lo1_val]; rfl
        have hmeasure : hi.val - lo1.val < n := by
          rw [hlo1_val1]; omega
        -- apply IH
        have hIH := ih (hi.val - lo1.val) hmeasure lo1 hi rfl
          (by rw [hlo1_val1]; omega) hhi hlen10000 r hloop hr k hk
        -- need: lo1.val ≤ k
        rcases Nat.lt_or_ge k (mid.val + 1) with hksplit | hksplit
        · -- k ≤ mid: use monotonicity, valAt k ≤ valAt mid = i2.val < target
          intro hcontra
          have hkle_mid : k ≤ mid.val := by omega
          have hmono : valAt nums k hk ≤ valAt nums mid.val (by rw [hlen]; exact hmid_lt_leng) :=
            valAt_mono nums hsorted hkle_mid (by rw [hlen]; exact hmid_lt_leng)
          have heq : valAt nums mid.val (by rw [hlen]; exact hmid_lt_leng) = i2.val := by
            rw [hi2_mid]
          rw [heq] at hmono
          have hlt : i2.val < target.val := (IScalar.lt_equiv i2 target).mp hcase
          have : valAt nums k hk < target.val := lt_of_le_of_lt hmono hlt
          rw [hcontra] at this
          exact lt_irrefl _ this
        · -- k ≥ mid+1: IH applies directly
          have hlo_le : lo1.val ≤ k := by rw [hlo1_val1]; omega
          exact hIH hlo_le hkhi
      · -- i2 = target: result is i3, contradiction with nonneg
        exfalso
        -- reduce hloop in this branch
        rw [if_pos hcase] at hloop
        -- reduce the inner lift/bind and the outer match to get r = hcast mid
        have hr_eq : r = UScalar.hcast IScalarTy.I64 mid := by
          have hlift : (lift (UScalar.hcast IScalarTy.I64 mid)
              : Aeneas.Std.Result Aeneas.Std.I64) = Aeneas.Std.Result.ok (UScalar.hcast IScalarTy.I64 mid) :=
            rfl
          rw [hlift, bind_ok, bind_ok] at hloop
          -- now hloop : ok (hcast mid) = ok r
          exact (ok_inj _ _ hloop).symm
        -- contradiction: r.val = -1 but hcast mid.val ≥ 0
        have hnonneg : (0 : ℤ) ≤ (UScalar.hcast IScalarTy.I64 mid).val :=
          hcast_I64_val_nonneg mid hmid_small
        rw [hr_eq] at hr
        omega
      · -- i2 > target: search_loop lo mid = ok r, apply IH
        have hne_ne : i2 ≠ target := by
          have : target < i2 := hcase
          exact ne_of_gt this
        have hne_lt : ¬ (i2 < target) := by
          have : target < i2 := hcase
          exact not_lt.mpr (le_of_lt this)
        rw [if_neg hne_ne, if_neg hne_lt, bind_ok] at hloop
        -- reduce hloop to search_loop nums target lo mid = ok r (match reduces defeq)
        have hloop' : search_loop nums target lo mid = Aeneas.Std.Result.ok r := hloop
        -- hloop : search_loop nums target lo mid = ok r
        have hmeasure : mid.val - lo.val < n := by omega
        have hIH := ih (mid.val - lo.val) hmeasure lo mid rfl hmid_lo (le_of_lt hmidleng) hlen10000 r hloop' hr k hk
        rcases Nat.lt_or_ge k mid.val with hksplit | hksplit
        · -- k < mid: IH applies directly
          exact hIH hlk hksplit
        · -- k ≥ mid: monotonicity, valAt k ≥ valAt mid = i2.val > target
          intro hcontra
          have hmid_le_k : mid.val ≤ k := by omega
          have hmono : valAt nums mid.val (by rw [hlen]; exact hmid_lt_leng)
              ≤ valAt nums k hk :=
            valAt_mono nums hsorted hmid_le_k hk
          have heq : valAt nums mid.val (by rw [hlen]; exact hmid_lt_leng) = i2.val := by
            rw [hi2_mid]
          rw [heq] at hmono
          have hgt : target.val < i2.val := (IScalar.lt_equiv target i2).mp hcase
          have : target.val < valAt nums k hk := lt_of_lt_of_le hgt hmono
          rw [hcontra] at this
          exact lt_irrefl _ this
    · -- empty range
      have hge : hi.val ≤ lo.val := by
        rw [not_lt] at hlt; exact hlt
      have : lo.val = hi.val := by omega
      omega

end SearchCorrectness

end Aegis.Search

end -- Aegis.Search.Code.Correctness

/-!
# Specifications of `Aegis.Search.search`

LeetCode problem `binary-search`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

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

/-- Whenever the function returns a result r and r != -1, then 0 <= r < len(nums) and nums[r] = target.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_4 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r → r.val ≠ -1 →
      0 ≤ r.val ∧ r.val < (nums.val.length : ℤ) ∧
        (∀ (h : r.val.toNat < nums.val.length),
          entry nums r.val.toNat h = target.val) := by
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
  obtain ⟨hlen, hbig, hsorted, _, _, _⟩ := hpre
  intro r hsearch hr i h
  have hsearch_loop : Aegis.Search.search nums target
      = Aegis.Search.search_loop nums target 0#usize (Slice.len nums) := rfl
  rw [hsearch_loop] at hsearch
  -- unfold properties of hsorted
  have hsorted' : ∀ (i : ℕ) (h : i + 1 < nums.val.length),
      Aegis.Search.SearchCorrectness.valAt nums i (by omega)
        < Aegis.Search.SearchCorrectness.valAt nums (i + 1) h := by
    intro i hi
    exact hsorted i hi
  have hsl : (Slice.len nums).val = nums.val.length := Slice.len_val nums
  have hleng : nums.val.length = nums.leng := Aegis.Search.SearchCorrectness.slice_length nums
  have hhi_le : (Slice.len nums).val ≤ nums.leng := by rw [hsl, hleng]
  have hlen10000 : nums.leng ≤ 10000 := by rw [← hleng]; exact hbig
  have key := Aegis.Search.SearchCorrectness.search_loop_neg_invariant nums hsorted' target
    (Slice.len nums).val 0#usize (Slice.len nums)
    (by simp) (by simp) hhi_le hlen10000 r hsearch hr i h
    (by simp) (by rw [hsl]; exact h)
  exact key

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

end AegisSpec.Search
