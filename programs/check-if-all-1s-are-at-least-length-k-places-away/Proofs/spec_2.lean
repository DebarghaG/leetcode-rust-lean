import Aegis.KLengthApart.Code.Funs

/-
Proof of `spec_2` (check-if-all-1s-are-at-least-length-k-places-away).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.KLengthApart.k_length_apart`

LeetCode problem `check-if-all-1s-are-at-least-length-k-places-away`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
  open Aegis.KLengthApart

  namespace AegisSpec.KLengthApart

  example : 100000 ≤ UScalar.cMax UScalarTy.Usize := by decide

  example : (1#usize : Std.Usize).val = 1 := by decide



  theorem numBits_cases : System.Platform.numBits = 32 ∨ System.Platform.numBits = 64 := by
    have h := (System.Platform.getNumBits ()).2
    unfold System.Platform.numBits
    rcases h with h | h
    · left; exact h
    · right; exact h

  theorem cMax_lt_two_pow :
      UScalar.cMax UScalarTy.Usize < 2 ^ UScalarTy.Usize.numBits := by
    have hc : UScalar.cMax UScalarTy.Usize = 4294967295 := by
      unfold UScalar.cMax UScalar.rMax
      decide
    have hnum : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    rw [hc, hnum]
    rcases numBits_cases with h | h <;> rw [h] <;> decide

  /-- The successor of a `UScalar` index stays in range and has the expected value. -/
  theorem uscalar_add_reduces (a : Std.Usize) (b : Std.Usize)
      (h : a.val + b.val ≤ UScalar.cMax UScalarTy.Usize) :
      ∃ V : Std.Usize, a + b = ok V ∧ V.val = a.val + b.val := by
    rw [show a + b = UScalar.add a b from rfl]
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
    have hlt : a.val + b.val < 2 ^ UScalarTy.Usize.numBits :=
      lt_of_le_of_lt h cMax_lt_two_pow
    have hdec : decide (a.val + b.val < 2 ^ UScalarTy.Usize.numBits) = true := by
      simpa using hlt
    rw [dif_pos hdec]
    refine ⟨_, rfl, ?_⟩
    rfl

  /-- Reduction lemma: one iteration of `loop` that terminates. -/
  theorem loop_done {α β : Type} (f : α → Result (ControlFlow α β)) (a : α) (r : β)
      (h : f a = ok (ControlFlow.done r)) : loop f a = ok r := by
    unfold loop
    rw [h]
    simp

  /-- Reduction lemma: one iteration of `loop` that continues. -/
  theorem loop_cont {α β : Type} (f : α → Result (ControlFlow α β)) (a s : α)
      (h : f a = ok (ControlFlow.cont s)) : loop f a = loop f s := by
    conv_lhs => unfold loop
    rw [h]
    simp only [bind_ok]

  def len (nums : Slice Std.I64) : ℕ := nums.val.length

  /-- In-bounds array read returns some value. -/
  theorem index_usize_eq_ok (nums : Slice Std.I64) (i : Std.Usize)
      (h : (i:ℕ) < nums.val.length) :
      ∃ v : Std.I64, Slice.index_usize nums i = ok v := by
    unfold Slice.index_usize
    have hlt : (i:ℕ) < nums.val.length := h
    have hsome : (nums.val)[(i:ℕ)]? = some (nums.val[(i:ℕ)]) :=
      List.getElem?_eq_getElem hlt
    rcases ho : (nums.val)[(i:ℕ)]? with _ | x
    · exact absurd (hsome.symm.trans ho) (Option.some_ne_none _)
    · exact ⟨x, rfl⟩

  /-- Reduction lemma: adding two `IScalar I64` values stays in range and has the
      expected value, provided the signed sum fits in 64 bits. -/
  theorem iscalar_add_reduces (a b : Std.I64)
      (h : -2 ^ (64 - 1) ≤ ((a : ℤ) + (b : ℤ)) ∧ ((a : ℤ) + (b : ℤ)) < 2 ^ (64 - 1)) :
      ∃ W : Std.I64, a + b = ok W ∧ (W : ℤ) = (a : ℤ) + (b : ℤ) := by
    rw [show a + b = IScalar.add a b from rfl]
    unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt IScalar.check_bounds
    have hnum : IScalarTy.I64.numBits = 64 := rfl
    have hdec : decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ (a : ℤ) + (b : ℤ) ∧
        (a : ℤ) + (b : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1)) = true := by
      rw [hnum]; simpa using h
    rw [dif_pos hdec]
    refine ⟨_, rfl, ?_⟩
    exact IScalar.ofInt_val_eq _

  /-- Body reduction: one iteration produces a `cont`. -/
  theorem body_eq_cont (nums : Slice Std.I64) (k : Std.I64) (n : Std.Usize)
      (i : Std.Usize) (gap : Std.I64) (ok1 : Bool)
      (h : i < n) (hlen : (n : ℕ) = nums.val.length)
      (hib : (i : ℕ) < UScalar.cMax UScalarTy.Usize)
      (hgb : -2 ^ (64 - 1) ≤ (gap : ℤ) + 1 ∧ (gap : ℤ) + 1 < 2 ^ (64 - 1))
      (hg : (0#i64 : Std.I64) ≤ gap) :
      ∃ s : Std.Usize × Std.I64 × Bool,
        k_length_apart_loop.body nums k n i gap ok1 = ok (ControlFlow.cont s) ∧
        s.1.val = i.val + 1 ∧ (0#i64 : Std.I64) ≤ s.2.1 ∧ s.2.1.val ≤ gap.val + 1 := by
    unfold k_length_apart_loop.body
    rw [if_pos h]
    have hlen' : (i : ℕ) < nums.val.length := by
      have : (i : ℕ) < (n : ℕ) := h
      omega
    obtain ⟨i1, hi1⟩ := index_usize_eq_ok nums i hlen'
    -- reduce i + 1#usize
    obtain ⟨V, hV, hVval⟩ := uscalar_add_reduces i (1#usize) (by
      have : (1#usize : Std.Usize).val = 1 := by decide
      rw [this]; omega)
    rw [hi1]
    simp only [bind_ok]
    split
    · -- i1 = 1#i64 branch: gap1 = 0#i64, no I64 add
      refine ⟨(V, (0#i64 : Std.I64), if gap < k then false else ok1), ?_, ?_, ?_, ?_⟩
      · split_ifs <;> simp only [bind_ok, hV] <;> rfl
      · exact hVval
      · exact le_refl _
      · have hge : (0#i64 : Std.I64).val ≤ gap.val := (IScalar.le_equiv _ _).mp hg
        have h0 : (0#i64 : Std.I64).val = 0 := by decide
        have hgval : (0 : ℤ) ≤ (gap : ℤ) := by
          have hc : (gap : ℤ) = (gap.val : ℤ) := rfl
          have hge0 : (0 : ℤ) ≤ (gap.val : ℤ) := by exact_mod_cast hge
          rw [hc]; exact hge0
        show ((0#i64 : Std.I64).val : ℤ) ≤ (gap : ℤ) + 1
        rw [h0]
        linarith
    · -- gap2 = gap + 1#i64
      obtain ⟨W, hW, hWval⟩ := iscalar_add_reduces gap (1#i64) (by
        have h1 : ((1#i64 : Std.I64) : ℤ) = 1 := by decide
        rw [h1]; exact hgb)
      have hWval_int : (W : ℤ) = (gap : ℤ) + 1 := by
        rw [hWval]; norm_num
      -- coercion I64 → ℤ is definitionally the val cast
      have hWval_z : (W.val : ℤ) = (gap.val : ℤ) + 1 := hWval_int
      have hgval_z : (0 : ℤ) ≤ (gap.val : ℤ) := by
        have hcast : (gap : ℤ) = (gap.val : ℤ) := rfl
        have hge : (0#i64 : Std.I64).val ≤ gap.val := (IScalar.le_equiv _ _).mp hg
        have h0 : (0#i64 : Std.I64).val = 0 := by decide
        rw [← hcast, ← h0]; exact hge
      have hWval_nat : W.val = gap.val + 1 := by
        omega
      have hW_nonneg : (0#i64 : Std.I64) ≤ W := by
        have h0 : (0#i64 : Std.I64).val = 0 := by decide
        rw [IScalar.le_equiv, h0]; omega
      refine ⟨(V, W, ok1), ?_, ?_, hW_nonneg, ?_⟩
      · simp only [hW, bind_ok, hV]; rfl
      · exact hVval
      · rw [hWval_nat]

  /-- Comparison of a `UScalar` with the length of a slice. -/
  theorem ucast_lt_iff (i : Std.Usize) (nums : Slice Std.I64) :
      i < Slice.len nums ↔ i.val < nums.val.length := by
    rw [UScalar.lt_equiv]
    rfl

  def vals (nums : Slice Std.I64) : List ℤ := nums.val.map (fun x => x.val)

  def entry (nums : Slice Std.I64) (i : ℕ) : ℤ := (vals nums).getD i 0

  def isOne (nums : Slice Std.I64) (i : ℕ) : Prop := entry nums i = 1

  def binary (nums : Slice Std.I64) : Prop :=
    ∀ i : ℕ, i < len nums → entry nums i = 0 ∨ entry nums i = 1

  def KAPart (nums : Slice Std.I64) (k : ℤ) : Prop :=
    ∀ (i j : ℕ), i < j → j < len nums → isOne nums i → isOne nums j →
      (j : ℤ) - (i : ℤ) > k

  def KClose (nums : Slice Std.I64) (k : ℤ) : Prop :=
    ∃ (i j : ℕ), i < j ∧ j < len nums ∧ isOne nums i ∧ isOne nums j ∧
      (j : ℤ) - (i : ℤ) ≤ k

  def AtMostOne (nums : Slice Std.I64) : Prop :=
    ∀ (i j : ℕ), i < len nums → j < len nums → isOne nums i → isOne nums j → i = j

  def ZeroTail (nums : Slice Std.I64) (k : ℤ) : Prop :=
    ∀ i : ℕ, i < len nums → isOne nums i →
      ∀ d : ℕ, 1 ≤ d → (d : ℤ) ≤ k → i + d < len nums → entry nums (i + d) = 0

  def Consecutive (nums : Slice Std.I64) (i j : ℕ) : Prop :=
    i < j ∧ j < len nums ∧ isOne nums i ∧ isOne nums j ∧
      ∀ h : ℕ, i < h → h < j → ¬ isOne nums h

  def Padded (nums nums' : Slice Std.I64) (a b : ℕ) : Prop :=
    len nums' = a + len nums + b ∧
      (∀ i : ℕ, i < len nums → entry nums' (a + i) = entry nums i) ∧
      (∀ j : ℕ, j < a → entry nums' j = 0) ∧
      (∀ j : ℕ, a + len nums ≤ j → j < a + len nums + b → entry nums' j = 0)

  def IsRev (nums numsR : Slice Std.I64) : Prop :=
    len numsR = len nums ∧
      ∀ i : ℕ, i < len nums → entry numsR i = entry nums (len nums - 1 - i)

  def IsSub (nums sub : Slice Std.I64) (l r : ℕ) : Prop :=
    len sub = r - l + 1 ∧
      ∀ i : ℕ, i < r - l + 1 → entry sub i = entry nums (l + i)

  def OnesSubset (nums nums' : Slice Std.I64) : Prop :=
    len nums' = len nums ∧
      (∀ i : ℕ, i < len nums → entry nums' i = 0 ∨ entry nums' i = 1) ∧
      (∀ i : ℕ, i < len nums → isOne nums' i → isOne nums i)

  /-- The function returns a result r (not an error), and r = true if and only if for every pair of indices i, j with 0 <= i < j < n such that nums[i] = 1 and nums[j] = 1, we have j - i > k. Equivalently, r = false if and only if there exist two 1s whose index difference is at most k.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. -/
  theorem spec_1 (nums : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums) :
      ∃ r : Bool, k_length_apart nums k = ok r ∧
        (r = true ↔ KAPart nums k.val) ∧
        (r = false ↔ KClose nums k.val) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums), ∃ r : Bool, k_length_apart nums k = ok r ∧
          (r = true ↔ KAPart nums k.val) ∧
          (r = false ↔ KClose nums k.val)) := by
    sorry

  /-- For every nums and k satisfying the preconditions, the function returns a result r; it does not fail, panic, overflow, or return an error.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. -/
  theorem spec_2 (nums : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums) :
      ∃ r : Bool, k_length_apart nums k = ok r := by
    have hpos : 0 < len nums := hlen_lb
    have hlenEq : (Slice.len nums).val = len nums := rfl
    -- main induction: for all i, the loop terminates
    have key : ∀ m : ℕ, ∀ (i : Std.Usize) (gap : Std.I64) (ok1 : Bool),
        i.val + m = len nums → gap.val ≤ len nums + i.val →
        (0#i64 : Std.I64) ≤ gap →
        ∃ r : Bool, k_length_apart_loop nums k (Slice.len nums) i gap ok1 = ok r := by
      intro m
      induction m with
      | zero =>
        intro i gap ok1 hsum hgap hg
        have hin : ¬ (i < Slice.len nums) := by
          have hiff := ucast_lt_iff i nums
          have : ¬ (i.val < nums.val.length) := by
            have : (Slice.len nums).val = nums.val.length := rfl
            omega
          exact fun hc => this (hiff.mp hc)
        refine ⟨ok1, ?_⟩
        apply loop_done
        show k_length_apart_loop.body nums k (Slice.len nums) i gap ok1
            = ok (ControlFlow.done ok1)
        unfold k_length_apart_loop.body
        rw [if_neg hin]
      | succ p ih =>
        intro i gap ok1 hsum hgap hg
        have hin : i.val < len nums := by omega
        have hilt : i < Slice.len nums := by
          rw [ucast_lt_iff]; exact hin
        have hib : (i : ℕ) < UScalar.cMax UScalarTy.Usize := by
          have hc : UScalar.cMax UScalarTy.Usize = 4294967295 := by
            unfold UScalar.cMax UScalar.rMax; decide
          have : (i : ℕ) < nums.val.length := by
            have := hilt; rw [ucast_lt_iff] at this; exact this
          omega
        have hgb : -2 ^ (64 - 1) ≤ (gap : ℤ) + 1 ∧ (gap : ℤ) + 1 < 2 ^ (64 - 1) := by
          have hcast : (gap : ℤ) = (gap.val : ℤ) := rfl
          have hgval : (0 : ℤ) ≤ (gap : ℤ) := by
            have hge : (0#i64 : Std.I64).val ≤ gap.val := (IScalar.le_equiv _ _).mp hg
            have h0 : (0#i64 : Std.I64).val = 0 := by decide
            have hge0 : (0 : ℤ) ≤ (gap.val : ℤ) := by exact_mod_cast hge
            rw [hcast]; exact hge0
          constructor
          · have hneg : (-(2 ^ (64 - 1)) : ℤ) ≤ 0 := by norm_num
            have heq : (-2 ^ (64 - 1) : ℤ) = -(2 ^ (64 - 1)) := by ring
            rw [heq]; linarith [hgval]
          · have hlen_le : len nums ≤ 100000 := hlen_ub
            have hgap_le : gap.val ≤ len nums + i.val := hgap
            have hi_le : i.val < UScalar.cMax UScalarTy.Usize := hib
            have hc : UScalar.cMax UScalarTy.Usize = 4294967295 := by
              unfold UScalar.cMax UScalar.rMax; decide
            -- gap.val + 1 ≤ 4295067294 < 2^63
            have hboundN : gap.val + 1 ≤ 4295067294 := by omega
            have hbound : (gap.val : ℤ) + 1 ≤ 4295067294 := by exact_mod_cast hboundN
            have hlt : (4295067294 : ℤ) < 2 ^ (64 - 1) := by norm_num
            rw [hcast]
            have : (gap : ℤ) = (gap.val : ℤ) := rfl
            linarith [hbound, hlt]
        obtain ⟨s, hs, hsval, hsnonneg, hsbound⟩ :=
          body_eq_cont nums k (Slice.len nums) i gap ok1 hilt rfl hib hgb hg
        have heq : k_length_apart_loop nums k (Slice.len nums) i gap ok1
            = loop (fun (i1,gap1,ok2) =>
                k_length_apart_loop.body nums k (Slice.len nums) i1 gap1 ok2) (i, gap, ok1) :=
          rfl
        rw [heq, loop_cont _ _ _ hs]
        refine ih (s.1) s.2.1 s.2.2 (by omega) ?_ ?_
        · -- new gap bound: s.2.1.val ≤ len + s.1.val
          have hsval1 : s.1.val = i.val + 1 := hsval
          omega
        · -- 0#i64 ≤ s.2.1
          exact hsnonneg
    have hkgap : (0#i64 : Std.I64) ≤ k := by
      rw [IScalar.le_equiv]
      have h0 : (0#i64 : Std.I64).val = 0 := by decide
      rw [h0]; exact hk_lb
    apply key (len nums) (0#usize) k true
    · show (0#usize : Std.Usize).val + len nums = len nums
      have : (0#usize : Std.Usize).val = 0 := by decide
      omega
    · show k.val ≤ len nums + (0#usize : Std.Usize).val
      have : (0#usize : Std.Usize).val = 0 := by decide
      omega
    · exact hkgap

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums), ∃ r : Bool, k_length_apart nums k = ok r) := by
    sorry

  /-- If k >= n - 1, then the function returns a result r and r = true if and only if nums contains at most one index i with nums[i] = 1.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. -/
  theorem spec_3 (nums : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums)
      (hk : (len nums : ℤ) - 1 ≤ k.val) :
      ∃ r : Bool, k_length_apart nums k = ok r ∧ (r = true ↔ AtMostOne nums) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums)
        (hk : (len nums : ℤ) - 1 ≤ k.val), ∃ r : Bool, k_length_apart nums k = ok r ∧ (r = true ↔ AtMostOne nums)) := by
    sorry

  /-- Whenever the function returns a result r with r = false, there exist indices i < j such that nums[i] = 1, nums[j] = 1, j - i <= k, and no index h with i < h < j has nums[h] = 1 (that is, i and j are consecutive positions of 1 in nums).
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. -/
  theorem spec_4 (nums : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums) :
      ∀ r : Bool, k_length_apart nums k = ok r → r = false →
        ∃ (i j : ℕ), Consecutive nums i j ∧ (j : ℤ) - (i : ℤ) ≤ k.val := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums), ∀ r : Bool, k_length_apart nums k = ok r → r = false →
          ∃ (i j : ℕ), Consecutive nums i j ∧ (j : ℤ) - (i : ℤ) ≤ k.val) := by
    sorry

  /-- If k_length_apart nums k2 returns a result r2 with r2 = true, then k_length_apart nums k1 returns a result r1 with r1 = true.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. Let k1 and k2 be integers with 0 <= k1 <= k2 <= n. -/
  theorem spec_5 (nums : Slice Std.I64) (k1 k2 : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hbin : binary nums)
      (hk1_lb : 0 ≤ k1.val) (hk12 : k1.val ≤ k2.val)
      (hk2_ub : k2.val ≤ (len nums : ℤ)) :
      ∀ r2 : Bool, k_length_apart nums k2 = ok r2 → r2 = true →
        ∃ r1 : Bool, k_length_apart nums k1 = ok r1 ∧ r1 = true := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (nums : Slice Std.I64) (k1 k2 : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hbin : binary nums)
        (hk1_lb : 0 ≤ k1.val) (hk12 : k1.val ≤ k2.val)
        (hk2_ub : k2.val ≤ (len nums : ℤ)), ∀ r2 : Bool, k_length_apart nums k2 = ok r2 → r2 = true →
          ∃ r1 : Bool, k_length_apart nums k1 = ok r1 ∧ r1 = true) := by
    sorry

  /-- Then k_length_apart nums k and k_length_apart nums' k return the same boolean result: both true or both false.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. Let a >= 0 and b >= 0, and let nums' be an array of length a + n + b with 1 <= len(nums') <= 100000 such that nums'[a + i] = nums[i] for 0 <= i < n, and nums'[j] = 0 for 0 <= j < a or a + n <= j < a + n + b. -/
  theorem spec_6 (nums nums' : Slice Std.I64) (k : Std.I64) (a b : ℕ)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums)
      (hlen'_lb : 1 ≤ len nums') (hlen'_ub : len nums' ≤ 100000)
      (hpad : Padded nums nums' a b) :
      (∀ r : Bool, k_length_apart nums k = ok r →
          ∃ r' : Bool, k_length_apart nums' k = ok r' ∧ r' = r) ∧
        (∀ r' : Bool, k_length_apart nums' k = ok r' →
          ∃ r : Bool, k_length_apart nums k = ok r ∧ r = r') := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums nums' : Slice Std.I64) (k : Std.I64) (a b : ℕ)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums)
        (hlen'_lb : 1 ≤ len nums') (hlen'_ub : len nums' ≤ 100000)
        (hpad : Padded nums nums' a b), (∀ r : Bool, k_length_apart nums k = ok r →
            ∃ r' : Bool, k_length_apart nums' k = ok r' ∧ r' = r) ∧
          (∀ r' : Bool, k_length_apart nums' k = ok r' →
            ∃ r : Bool, k_length_apart nums k = ok r ∧ r = r')) := by
    sorry

  /-- The function returns a result r and r = true if and only if for every index i with 0 <= i < n and nums[i] = 1, and for every d with 1 <= d <= k and i + d < n, we have nums[i + d] = 0.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. -/
  theorem spec_7 (nums : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums) :
      ∃ r : Bool, k_length_apart nums k = ok r ∧ (r = true ↔ ZeroTail nums k.val) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums), ∃ r : Bool, k_length_apart nums k = ok r ∧ (r = true ↔ ZeroTail nums k.val)) := by
    sorry

  /-- If k_length_apart nums k returns a result r0 with r0 = true, then k_length_apart (nums[l..r]) k returns a result r1 with r1 = true, where nums[l..r] is the contiguous subarray nums[l], nums[l+1], ..., nums[r].
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. Let l and r be indices with 0 <= l <= r < n and r - l + 1 >= k. -/
  theorem spec_8 (nums sub : Slice Std.I64) (k : Std.I64) (l r : ℕ)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums)
      (hlr : l ≤ r) (hrn : r < len nums)
      (hkr : k.val ≤ ((r - l + 1 : ℕ) : ℤ))
      (hsub : IsSub nums sub l r) :
      ∀ r0 : Bool, k_length_apart nums k = ok r0 → r0 = true →
        ∃ r1 : Bool, k_length_apart sub k = ok r1 ∧ r1 = true := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums sub : Slice Std.I64) (k : Std.I64) (l r : ℕ)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums)
        (hlr : l ≤ r) (hrn : r < len nums)
        (hkr : k.val ≤ ((r - l + 1 : ℕ) : ℤ))
        (hsub : IsSub nums sub l r), ∀ r0 : Bool, k_length_apart nums k = ok r0 → r0 = true →
          ∃ r1 : Bool, k_length_apart sub k = ok r1 ∧ r1 = true) := by
    sorry

  /-- Then k_length_apart nums k and k_length_apart rev(nums) k return the same boolean result.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. Let rev(nums) be the array of length n with rev(nums)[i] = nums[n - 1 - i] for 0 <= i < n. -/
  theorem spec_9 (nums numsR : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums)
      (hrev : IsRev nums numsR) :
      (∀ r : Bool, k_length_apart nums k = ok r →
          ∃ r' : Bool, k_length_apart numsR k = ok r' ∧ r' = r) ∧
        (∀ r' : Bool, k_length_apart numsR k = ok r' →
          ∃ r : Bool, k_length_apart nums k = ok r ∧ r = r') := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums numsR : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums)
        (hrev : IsRev nums numsR), (∀ r : Bool, k_length_apart nums k = ok r →
            ∃ r' : Bool, k_length_apart numsR k = ok r' ∧ r' = r) ∧
          (∀ r' : Bool, k_length_apart numsR k = ok r' →
            ∃ r : Bool, k_length_apart nums k = ok r ∧ r = r')) := by
    sorry

  /-- If k_length_apart nums k returns a result r with r = true, then k_length_apart nums' k returns a result r' with r' = true.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. Let nums' be an array of length n such that for every i with 0 <= i < n, nums'[i] = 0 or 1, and if nums'[i] = 1 then nums[i] = 1 (so the 1s of nums' are a subset of the 1s of nums). -/
  theorem spec_10 (nums nums' : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums)
      (hsub : OnesSubset nums nums') :
      ∀ r : Bool, k_length_apart nums k = ok r → r = true →
        ∃ r' : Bool, k_length_apart nums' k = ok r' ∧ r' = true := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums nums' : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums)
        (hsub : OnesSubset nums nums'), ∀ r : Bool, k_length_apart nums k = ok r → r = true →
          ∃ r' : Bool, k_length_apart nums' k = ok r' ∧ r' = true) := by
    sorry

  /-- If there exists an index i with 0 <= i < n - 1 such that nums[i] = 1 and nums[i + 1] = 1, then the function returns a result r and r = true if and only if k = 0.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. -/
  theorem spec_11 (nums : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums)
      (hadj : ∃ i : ℕ, i + 1 < len nums ∧ isOne nums i ∧ isOne nums (i + 1)) :
      ∃ r : Bool, k_length_apart nums k = ok r ∧ (r = true ↔ k.val = 0) := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (nums : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums)
        (hadj : ∃ i : ℕ, i + 1 < len nums ∧ isOne nums i ∧ isOne nums (i + 1)), ∃ r : Bool, k_length_apart nums k = ok r ∧ (r = true ↔ k.val = 0)) := by
    sorry

  end AegisSpec.KLengthApart
