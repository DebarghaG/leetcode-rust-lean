import Aegis.Search.Code.Funs

/-
Proof of `spec_2` (binary-search).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.Search.search`

LeetCode problem `binary-search`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.Usize

variable {a b : Std.Usize}

/-- Comparison on `Usize` is comparison of the underlying `toNat` values. -/
theorem val_lt_iff (a b : Std.Usize) : a < b ↔ a.val < b.val := by
  show a.bv < b.bv ↔ _
  exact BitVec.lt_def

theorem val_le_iff (a b : Std.Usize) : a ≤ b ↔ a.val ≤ b.val := by
  show a.bv ≤ b.bv ↔ _
  exact BitVec.le_def

/-- `val` is the `toNat` of the bit-vector. -/
theorem val_eq (a : Std.Usize) : a.val = a.bv.toNat := rfl

/-- `val` of `ofNatCore` recovers the natural number. -/
theorem val_ofNatCore {x : ℕ} (h : x < 2 ^ (UScalarTy.Usize).numBits) :
    (UScalar.ofNatCore (ty := UScalarTy.Usize) x h).val = x := rfl

/-- The address bus width is at least 14 (hence `2^14 ≤ 2^numBits`). -/
theorem numBits_ge : 14 ≤ (UScalarTy.Usize).numBits := by
  show 14 ≤ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> omega

/-- Every `Usize` value is below the word size. -/
theorem val_lt_word (a : Std.Usize) : a.val < 2 ^ (UScalarTy.Usize).numBits := UScalar.hmax a

theorem val_inj {x y : Std.Usize} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg UScalar.mk (BitVec.toNat_inj.mp h)

example (v : Slice Std.I64) (i : Std.Usize) : v[i]? = (v.val : List Std.I64)[i.val]? := rfl

/-- Addition succeeds (no overflow) when the sum is below the word size, with known value. -/
theorem add_spec (a b : Std.Usize) (h : a.val + b.val < 2 ^ (UScalarTy.Usize).numBits) :
    ∃ w : Std.Usize, UScalar.add a b = ok w ∧ w.val = a.val + b.val := by
  refine ⟨UScalar.ofNatCore (a.val + b.val) h, ?_, val_ofNatCore _⟩
  show UScalar.tryMk UScalarTy.Usize (a.val + b.val) = _
  unfold UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  simp only [decide_eq_true_eq]
  rw [dif_pos (by exact h)]; rfl

/-- Subtraction succeeds when there is no underflow, with known value. -/
theorem sub_spec (a b : Std.Usize) (h : b.val < a.val) :
    ∃ w : Std.Usize, UScalar.sub a b = ok w ∧ w.val = a.val - b.val := by
  refine ⟨UScalar.ofNatCore (a.val - b.val) (by have := numBits_ge; have := val_lt_word a; omega), ?_, val_ofNatCore _⟩
  unfold UScalar.sub
  rw [if_neg (by omega)]
  congr 1
  apply val_inj
  rw [val_ofNatCore]
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have ha := val_lt_word a
  have hb := val_lt_word b
  have hge := numBits_ge
  show (a.val - b.val) % 2 ^ (UScalarTy.Usize).numBits = a.val - b.val
  exact Nat.mod_eq_of_lt (by omega)

/-- Division by a nonzero divisor succeeds, with known value. -/
theorem div_spec (a b : Std.Usize) (h : b.bv ≠ 0) :
    ∃ w : Std.Usize, UScalar.div a b = ok w ∧ w.val = a.val / b.val := by
  refine ⟨UScalar.ofNatCore (a.val / b.val)
    (by have := numBits_ge; have := val_lt_word a; have := Nat.div_le_self a.val b.val; omega), ?_, val_ofNatCore _⟩
  unfold UScalar.div
  rw [if_pos (by simpa using h)]
  congr 1

/-- Indexing with an in-bounds address succeeds and reads the right element. -/
theorem index_ok (v : Slice Std.I64) (i : Std.Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok (v.val[i.val]!) := by
  unfold Slice.index_usize
  have hget : v[i]? = some (v.val[i.val]) := by
    show (v.val : List Std.I64)[i.val]? = some (v.val[i.val])
    exact List.getElem?_eq_getElem h
  have hbang : v.val[i.val]! = v.val[i.val] := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  rw [hbang, hget]

/-- Casting a `Usize` address to `I64` via `lift` always succeeds (returning some value). -/
theorem lift_hcast (x : Std.Usize) :
    ∃ v : Std.I64, (lift (UScalar.hcast .I64 x) : Result Std.I64) = ok v := ⟨_, rfl⟩

#print Slice.index_usize

end AegisSpec.Usize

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

open Aeneas Aeneas.Std in
theorem search_loop_eq (nums : Slice Std.I64) (target : Std.I64) (lo hi : Std.Usize) :
    Aegis.Search.search_loop nums target lo hi
      = (do
          let r ← (match (lo, hi) with
            | (lo1, hi1) => Aegis.Search.search_loop.body nums target lo1 hi1)
          match r with
            | ControlFlow.cont x =>
              Aeneas.Std.loop
                (fun x =>
                  match x with
                  | (lo1, hi1) => Aegis.Search.search_loop.body nums target lo1 hi1)
                x
            | ControlFlow.done x => ok x) := by
  rw [Aegis.Search.search_loop, Aeneas.Std.loop]
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

open Aeneas Aeneas.Std in
/-- Evaluating one iteration of the loop body at given `lo, hi`. -/
theorem search_loop_body_eq (nums : Slice Std.I64) (target : Std.I64) (lo hi : Std.Usize) :
    Aegis.Search.search_loop.body nums target lo hi
      = (do
          if lo < hi
          then
            let i ← hi - lo
            let i1 ← i / 2#usize
            let mid ← lo + i1
            let i2 ← Slice.index_usize nums mid
            if i2 = target
            then let i3 ← lift (UScalar.hcast .I64 mid)
                 ok (ControlFlow.done i3)
            else
              if i2 < target
              then let lo1 ← mid + 1#usize
                   ok (ControlFlow.cont (lo1, hi))
              else ok (ControlFlow.cont (lo, mid))
          else ok (ControlFlow.done (-1)#i64)) := by
  rfl

open Aeneas Aeneas.Std in
/-- Termination (no failure) of the loop for any `lo ≤ hi` within bounds, by
  strong induction on the span `hi - lo`. -/
theorem search_loop_ok (nums : Slice Std.I64) (target : Std.I64)
    (hlenb : nums.val.length < 2 ^ (UScalarTy.Usize).numBits) :
    ∀ (m : ℕ) (lo hi : Std.Usize),
      hi.val - lo.val ≤ m → lo.val ≤ hi.val → hi.val ≤ nums.val.length →
      ∃ r, Aegis.Search.search_loop nums target lo hi = ok r := by
  intro m
  induction m with
  | zero =>
    intro lo hi hspan hle hlen
    -- hi - lo ≤ 0 and lo ≤ hi forces lo = hi, so ¬ lo < hi.
    have hlt : ¬ lo < hi := by
      rw [AegisSpec.Usize.val_lt_iff]; omega
    rw [search_loop_eq]
    simp only [search_loop_body_eq, if_neg hlt, bind_ok]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro lo hi hspan hle hlen
    rw [search_loop_eq]
    simp only [search_loop_body_eq]
    by_cases hlt : lo < hi
    · -- main binary-search step
      rw [if_pos hlt]
      -- evaluate the operations
      obtain ⟨i, hi_sub, hi_val⟩ := AegisSpec.Usize.sub_spec hi lo
        (by rw [AegisSpec.Usize.val_lt_iff] at hlt; omega)
      have h2 : (2#usize : Std.Usize).bv ≠ 0 := by decide
      obtain ⟨i1, hi1_div, hi1_val⟩ := AegisSpec.Usize.div_spec i (2#usize) h2
      -- bound: mid.val < hi.val
      have hltval : lo.val < hi.val := by rw [AegisSpec.Usize.val_lt_iff] at hlt; omega
      have hi_lt : i.val = hi.val - lo.val := hi_val
      have h2val : (2#usize : Std.Usize).val = 2 := rfl
      have hi1_lt : i1.val = i.val / 2 := by rw [hi1_val, h2val]
      -- (hi-lo)/2 < hi-lo since hi-lo ≥ 1
      have hhalf : i.val / 2 < i.val := by omega
      have hmid_lt : lo.val + i1.val < hi.val := by
        rw [hi1_lt]; omega
      have hmid_lt_top : lo.val + i1.val < 2 ^ (UScalarTy.Usize).numBits := by
        have := AegisSpec.Usize.val_lt_word hi; omega
      obtain ⟨mid, hmid_add, hmid_val⟩ := AegisSpec.Usize.add_spec lo i1 hmid_lt_top
      -- mid.val < length, since mid.val < hi.val ≤ length
      have hmid_len : mid.val < nums.val.length := by rw [hmid_val]; omega
      have hi2_idx : Slice.index_usize nums mid = ok (nums.val[mid.val]!) :=
        AegisSpec.Usize.index_ok nums mid hmid_len
      have e1 : hi - lo = ok i := hi_sub
      have e2 : i / 2#usize = ok i1 := hi1_div
      have e3 : lo + i1 = ok mid := hmid_add
      simp only [e1, e2, e3, hi2_idx, bind_ok]
      have h1val : (1#usize : Std.Usize).val = 1 := rfl
      -- key arithmetic relations as plain Nat facts
      have hR1 : i.val = hi.val - lo.val := hi_val
      have hR2 : i1.val = i.val / 2 := hi1_lt
      have hR3 : mid.val = lo.val + i1.val := hmid_val
      have hR4 : 1 ≤ i.val := by omega
      have hR5 : i.val ≤ k + 1 := by omega
      -- name the index value
      set i2 : Std.I64 := nums.val[mid.val]! with hi2def
      by_cases hc1 : i2 = target
      · -- found: recurse via lift
        rw [if_pos hc1]
        obtain ⟨i3, hi3⟩ := AegisSpec.Usize.lift_hcast mid
        rw [hi3]
        simp only [bind_ok]
        exact ⟨i3, rfl⟩
      · rw [if_neg hc1]
        by_cases hc2 : i2 < target
        · rw [if_pos hc2]
          -- recurse on (mid+1, hi)
          have hmid1_top : mid.val + 1 < 2 ^ (UScalarTy.Usize).numBits := by
            have hml : mid.val + 1 ≤ nums.val.length := hmid_len
            omega
          obtain ⟨lo1, hlo1_add, hlo1_val⟩ :=
            AegisSpec.Usize.add_spec mid (1#usize) hmid1_top
          have e4 : mid + 1#usize = ok lo1 := hlo1_add
          simp only [e4, bind_ok]
          -- goal: loop at (lo1, hi) ... = ok r ; apply ih
          have hspan1 : hi.val - lo1.val ≤ k := by
            rw [hlo1_val, h1val]; omega
          have hle1 : lo1.val ≤ hi.val := by
            rw [hlo1_val, h1val]; omega
          have hlen1 : hi.val ≤ nums.val.length := hlen
          exact ih lo1 hi hspan1 hle1 hlen1
        · rw [if_neg hc2]
          -- recurse on (lo, mid)
          simp only [bind_ok]
          have hspan2 : mid.val - lo.val ≤ k := by omega
          have hle2 : lo.val ≤ mid.val := by omega
          have hlen2 : mid.val ≤ nums.val.length := le_of_lt hmid_len
          exact ih lo mid hspan2 hle2 hlen2
    · -- not lo < hi : same as zero case
      rw [if_neg hlt]
      simp only [bind_ok]
      exact ⟨_, rfl⟩

/-- The function returns a result r; it does not fail with overflow, out-of-bounds access, or panic.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_2 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∃ r, Aegis.Search.search nums target = ok r := by
  obtain ⟨hlen1, hlen2, _, _, _, _⟩ := hpre
  -- the length fits into the address bus width
  have hlenb : nums.val.length < 2 ^ (UScalarTy.Usize).numBits := by
    have hge := AegisSpec.Usize.numBits_ge
    have hpow : (2:ℕ) ^ 14 ≤ 2 ^ (UScalarTy.Usize).numBits :=
      Nat.pow_le_pow_right (by norm_num) hge
    omega
  -- search reduces to search_loop from index 0 to len
  have hsearch : Aegis.Search.search nums target
      = Aegis.Search.search_loop nums target 0#usize (Slice.len nums) := rfl
  obtain ⟨r, hr⟩ :=
    AegisSpec.Search.search_loop_ok nums target hlenb (Slice.len nums)
      0#usize (Slice.len nums) (by simp) (by simp) (by simp)
  exact ⟨r, by rw [hsearch]; exact hr⟩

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

end AegisSpec.Search
