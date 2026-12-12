import Aegis.IsGoodArray.Code.Funs

/-
Proof of `spec_12` (check-if-it-is-a-good-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsGoodArray.Semantics

/-!
Semantics of the `gcd_i64_loop` and `is_good_array_loop` definitions from the
Aeneas `is_good_array` application.
-/

open Aeneas Aeneas.Std Aegis.IsGoodArray

namespace Aegis.IsGoodArray.Semantics

theorem check_bounds_eq_true (n : Nat) (h : n < 2 ^ UScalarTy.numBits UScalarTy.Usize) :
    Aeneas.Std.UScalar.check_bounds UScalarTy.Usize n = true := by
  unfold Aeneas.Std.UScalar.check_bounds
  exact decide_eq_true_iff.mpr h

theorem one_usize_val : (1#usize : Std.Usize).val = 1 := by
  unfold Aeneas.Std.Usize.ofNat Aeneas.Std.UScalar.val Aeneas.Std.UScalar.ofNat
    Aeneas.Std.UScalar.ofNatCore Aeneas.Std.UScalar.bv
  rfl



/-- Value of `i + 1#usize` as a monadic Result, when no overflow. -/
theorem add_one_usize_val (i : Std.Usize) (hb : i.val + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize) :
    ∃ u : Std.UScalar UScalarTy.Usize, i + 1#usize = Result.ok u ∧ u.val = i.val + 1 := by
  refine ⟨Aeneas.Std.UScalar.ofNatCore (ty := UScalarTy.Usize) (i.val + 1) hb, ?_, ?_⟩
  · show Aeneas.Std.UScalar.add i (1#usize) = Result.ok _
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    have hval : i.val + (1#usize : Std.Usize).val = i.val + 1 := by rw [one_usize_val]
    rw [hval]
    have hc : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize (i.val + 1) = true :=
      check_bounds_eq_true _ hb
    simp only [hc]
    rfl
  · rfl

/-- Value of `Slice.len` as a natural number. -/
theorem slice_len_val (nums : Slice Std.I64) :
    (Std.Slice.len nums).val = (↑nums : List Std.I64).length := by
  unfold Aeneas.Std.Slice.len
  rfl

/-- Value of the `Std.I64` result of `%`. -/
theorem mod_val (a b : Std.I64) (hb : (b.val : ℤ) ≠ 0) :
    (a % b : Result Std.I64) = Result.ok (⟨a.bv.srem b.bv⟩ : Std.I64) := by
  show (a.rem b : Result Std.I64) = _
  unfold Aeneas.Std.IScalar.rem
  rw [if_pos]
  change (b.val ≠ 0 : Bool) = true
  simp [hb]

/-- The value of the BitVec `srem` result as an integer. -/
theorem srem_val (a b : Std.I64) :
    (⟨a.bv.srem b.bv⟩ : Std.I64).val = a.val.tmod b.val := by
  show (a.bv.srem b.bv).toInt = a.val.tmod b.val
  exact BitVec.toInt_srem a.bv b.bv

/-- Semantics of `gcd_i64_loop`: for nonnegative arguments it computes the gcd. -/
theorem gcd_i64_loop_val (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) :
    ∃ v : Std.I64, gcd_i64_loop a b = Result.ok v ∧ v.val = (Int.gcd a b : ℤ) := by
  -- strong induction on n = b.val.natAbs
  generalize hn : b.val.natAbs = n
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    subst hn
    by_cases hbz : b.val = 0
    · -- b = 0 case
      refine ⟨a, ?_, ?_⟩
      · -- unfold one step
        rw [gcd_i64_loop.eq_1]
        unfold gcd_i64_loop.body
        rw [loop.eq_1]
        simp [hbz]
      · -- value: gcd a 0 = |a| = a.val
        have : Int.gcd a b = a.val.natAbs := by
          rw [hbz, Int.gcd_zero_right]
        rw [this]
        omega
    · -- b ≠ 0 case
      -- the value of a % b
      set rm : Std.I64 := ⟨a.bv.srem b.bv⟩ with hrm
      have hmod : (a % b : Result Std.I64) = Result.ok rm := mod_val a b (by omega)
      -- one step of the loop
      have hstep : gcd_i64_loop a b = gcd_i64_loop b rm := by
        rw [gcd_i64_loop.eq_1]
        unfold gcd_i64_loop.body
        rw [loop.eq_1]
        simp only []
        rw [if_pos (by simpa using hbz)]
        rw [hmod]
        rw [Std.pure_bind, Std.pure_bind]
        rfl
      -- value of rm as integer (emod, since a.val ≥ 0)
      have hrmval : rm.val = a.val % b.val := by
        rw [srem_val a b, Int.tmod_eq_emod_of_nonneg ha]
      -- nonnegativity of rm.val
      have hrmnn : (0 : ℤ) ≤ rm.val := by
        rw [hrmval]; exact Int.emod_nonneg a (by omega)
      -- measure decreases
      have hlt : rm.val.natAbs < b.val.natAbs := by
        rw [hrmval]
        have h1 : a.val % b.val < b.val.natAbs := Int.emod_lt a (by omega)
        omega
      -- apply IH
      obtain ⟨v, hv, hvval⟩ := ih rm.val.natAbs hlt b rm hb hrmnn rfl
      refine ⟨v, ?_, ?_⟩
      · rw [hstep]; exact hv
      · -- value matches: gcd b rm = gcd a b
        rw [hvval]
        show ((Int.gcd b rm : ℕ) : ℤ) = ((Int.gcd a b : ℕ) : ℤ)
        congr 1
        -- Int.gcd b rm = Int.gcd a b
        calc Int.gcd b rm
            = Int.gcd rm b := Int.gcd_comm b rm
          _ = Int.gcd (a.val % b.val) b.val := by rw [hrmval]
          _ = Int.gcd a.val b.val := Int.gcd_emod a.val b.val
          _ = Int.gcd a b := rfl

/-- Folded gcd of a list of `Std.I64` values, starting from `g`. -/
def foldGcd (g : ℤ) (l : List Std.I64) : ℤ :=
  l.foldl (fun (a : ℤ) (x : Std.I64) => (Int.gcd a x.val : ℤ)) g

theorem foldGcd_cons (g : ℤ) (x : Std.I64) (rest : List Std.I64) :
    foldGcd g (x :: rest) = foldGcd (Int.gcd g x.val) rest := by
  unfold foldGcd; simp [List.foldl]

theorem foldGcd_one (l : List Std.I64) : foldGcd 1 l = 1 := by
  induction l with
  | nil => rfl
  | cons x rest ih => rw [foldGcd_cons]; simp [ih]

theorem foldGcd_pos (g : ℤ) (l : List Std.I64) (hg : 1 ≤ g) : 1 ≤ foldGcd g l := by
  induction l generalizing g with
  | nil => simp [foldGcd]; exact hg
  | cons x rest ih =>
      rw [foldGcd_cons]
      have h1 : (1 : ℤ) ≤ (Int.gcd g x.val : ℤ) := by
        have : 1 ≤ Int.gcd g x.val :=
          Int.gcd_pos_of_ne_zero_left x.val (by omega)
        exact_mod_cast this
      exact ih (Int.gcd g x.val) h1

/-- Value of `Slice.index_usize` when the index is in bounds. -/
theorem index_usize_val (nums : Slice Std.I64) (i : Std.Usize) (hi : i.val < nums.leng) :
    nums.index_usize i = Result.ok (nums.val[i.val]'(by
      have hlen : (↑nums : List Std.I64).length = nums.leng := by
        show (nums.list.toList).length = nums.leng
        exact Data.ListN.ListN_length nums.list
      rw [hlen]; exact hi)) := by
  have hlen : (↑nums : List Std.I64).length = nums.leng := by
    show (nums.list.toList).length = nums.leng
    exact Data.ListN.ListN_length nums.list
  have hget : (nums[i]? : Option Std.I64) = some (nums.val[i.val]'(by rw [hlen]; exact hi)) := by
    show ((↑nums : List Std.I64)[i.val]? : Option Std.I64) = _
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hi)]
  unfold Aeneas.Std.Slice.index_usize
  rw [hget]

/-- Semantics of `is_good_array_loop`: starting from index `i`, the loop
computes whether the gcd of `g` and all elements from index `i` onwards equals 1. -/
theorem is_good_array_loop_val (nums : Slice Std.I64) (g : Std.I64)
    (i : Std.Usize) (hg : 1 ≤ g.val)
    (hnn : ∀ y ∈ nums.val, 0 ≤ y.val) :
    ∃ v : Bool, is_good_array_loop nums g i = Result.ok v ∧
      v = decide (foldGcd g.val (nums.val.drop i.val) = 1) := by
  -- strong induction on the number of remaining iterations
  generalize hm : (Std.Slice.len nums - i.val : Nat) = m
  induction m using Nat.strong_induction_on generalizing g i with
  | _ m ih =>
    subst hm
    rw [is_good_array_loop.eq_1]
    unfold is_good_array_loop.body
    rw [loop.eq_1]
    -- reduce the body's first operations
    simp only []
    split
    · -- in bounds : i < len
      rename_i hib
      -- relate i < len to i.val < leng
      have hlen : (↑nums : List Std.I64).length = nums.leng := by
        show (nums.list.toList).length = nums.leng
        exact Data.ListN.ListN_length nums.list
      have hi : i.val < nums.leng := by
        have hval : i.val < (Std.Slice.len nums).val :=
          (Bvify.Usize.lt_bv i (Std.Slice.len nums)).mpr hib
        rw [slice_len_val, hlen] at hval; exact hval
      -- the element at index i
      have hi' : i.val < (↑nums : List Std.I64).length := by rw [hlen]; exact hi
      set x : Std.I64 := nums.val[i.val]'hi' with hxdef
      -- index_usize reduces to x
      have hidx : nums.index_usize i = Result.ok x := index_usize_val nums i hi
      -- gcd reduces: gcd_i64 g i2 = gcd_i64_loop g i2, value Int.gcd g.val x.val
      have hgcd : ∃ v : Std.I64, gcd_i64 g x = Result.ok v ∧ v.val = (Int.gcd g.val x.val : ℤ) := by
        have hxnn : (0 : ℤ) ≤ x.val := hnn x (by
          rw [hxdef]; exact List.getElem_mem hi')
        exact gcd_i64_loop_val g x (by omega) hxnn
      obtain ⟨v, hv, hvval⟩ := hgcd
      -- reduce the nested binds in the goal
      rw [hidx]
      simp only [Std.pure_bind]
      rw [hv]
      simp only [Std.pure_bind]
      -- now goal: match (if v = 1#i64 then ...) with ...
      by_cases hv1 : v = 1#i64
      · -- gcd reached 1: terminate with true
        refine ⟨true, ?_, ?_⟩
        · show _ = Result.ok true
          rw [if_pos hv1]
          simp only [Std.pure_bind]
        · -- foldGcd g.val (drop i) = 1
          -- drop i = x :: drop (i+1)
          have hdrop_eq : nums.val.drop i.val = x :: nums.val.drop (i.val + 1) := by
            rw [hxdef]; exact List.drop_eq_getElem_cons hi'
          rw [hdrop_eq, foldGcd_cons]
          -- gcd g.val x.val = v.val = 1 (since v = 1#i64)
          have hone : (Int.gcd g.val x.val : ℤ) = 1 := by
            rw [← hvval, hv1]; rfl
          rw [hone]; exact (decide_eq_true (foldGcd_one _)).symm
      · -- gcd did not reach 1: recurse
        have hv1' : v ≠ 1#i64 := hv1
        -- the recursion value
        have hg1_nn : (1 : ℤ) ≤ v.val := by
          rw [hvval]
          have : 1 ≤ Int.gcd g.val x.val :=
            Int.gcd_pos_of_ne_zero_left x.val (by omega)
          exact_mod_cast this
        -- measure for i+1: extract the value of i + 1#usize
        have hbnd : i.val + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
          have h := UScalar.hmax (ty := UScalarTy.Usize) (Std.Slice.len nums)
          have hilt : i.val < (Std.Slice.len nums).val :=
            (Bvify.Usize.lt_bv i (Std.Slice.len nums)).mpr hib
          omega
        obtain ⟨u, hu_eq, hu_val⟩ := add_one_usize_val i hbnd
        have hi_len : i.val < (Std.Slice.len nums).val :=
          (Bvify.Usize.lt_bv i (Std.Slice.len nums)).mpr hib
        have hmeasure : (Std.Slice.len nums - u.val : Nat)
            < (Std.Slice.len nums - i.val : Nat) := by
          rw [hu_val]; omega
        obtain ⟨w, hw, hwval⟩ := ih _ hmeasure v u hg1_nn rfl
        refine ⟨w, ?_, ?_⟩
        · -- the loop body for cont
          rw [if_neg hv1']
          rw [hu_eq]
          simp only [Std.pure_bind]
          exact hw
        · -- value equality
          rw [hwval]
          congr 1
          -- foldGcd g.val (drop i) = foldGcd v.val (drop (i+1))
          have hdrop_eq : nums.val.drop i.val = x :: nums.val.drop (i.val + 1) := by
            rw [hxdef]; exact List.drop_eq_getElem_cons hi'
          rw [hdrop_eq, foldGcd_cons]
          congr 1
          -- drop u = drop (i+1) since u.val = i.val + 1
          rw [show (u : ℕ) = i.val + 1 from hu_val]
          -- gcd g.val x.val = v.val
          rw [hvval]
    · -- out of bounds : terminate
      rename_i hob
      have hlen : (↑nums : List Std.I64).length = nums.leng := by
        show (nums.list.toList).length = nums.leng
        exact Data.ListN.ListN_length nums.list
      have hdrop : nums.val.drop i.val = [] := by
        apply List.drop_eq_nil_of_le
        rw [hlen]
        by_contra hlt
        push_neg at hlt
        apply hob
        have hval : i.val < (Std.Slice.len nums).val := by
          rw [slice_len_val, hlen]; exact hlt
        show i < Std.Slice.len nums
        exact (Bvify.Usize.lt_bv i (Std.Slice.len nums)).mpr hval
      have hval : foldGcd g.val (nums.val.drop i.val) = g.val := by
        rw [hdrop]; simp [foldGcd]
      refine ⟨decide (g.val = 1), ?_, ?_⟩
      · rw [Std.pure_bind]
        show Result.ok (decide ((g : Std.I64) = 1#i64)) = Result.ok (decide (g.val = 1))
        have hiff : ((g : Std.I64) = 1#i64) ↔ (g.val = 1) := by
          constructor
          · intro h; rw [h]; rfl
          · intro h
            exact IScalar.val_eq_imp g 1#i64 (by simpa using h)
        rw [decide_eq_decide.mpr hiff]
      · rw [hval]

/-- `foldGcd g l` divides `g`. -/
theorem foldGcd_dvd_self (g : ℤ) (l : List Std.I64) : foldGcd g l ∣ g := by
  induction l generalizing g with
  | nil => simp [foldGcd]
  | cons x rest ih =>
      rw [foldGcd_cons]
      exact dvd_trans (ih (Int.gcd g x.val)) (Int.gcd_dvd_left g x.val)

/-- `foldGcd g l` divides every element of `l`. -/
theorem foldGcd_dvd_mem (g : ℤ) (l : List Std.I64) :
    ∀ x ∈ l, foldGcd g l ∣ x := by
  induction l generalizing g with
  | nil => intro x hx; simp at hx
  | cons head tail ih =>
      intro x hx
      rw [List.mem_cons] at hx
      rw [foldGcd_cons]
      rcases hx with hx | hx
      · rw [hx]
        exact dvd_trans (foldGcd_dvd_self (Int.gcd g (head : ℤ)) tail) (Int.gcd_dvd_right g (head : ℤ))
      · exact ih (Int.gcd g (head : ℤ)) x hx

/-- Semantics of `is_good_array`: it returns `ok (decide (gcd of all elements = 1))`
    when the slice is nonempty. -/
theorem is_good_array_val (nums : Slice Std.I64)
    (hlen : 1 ≤ (↑nums : List Std.I64).length)
    (hnn : ∀ y ∈ nums.val, 1 ≤ y.val) :
    is_good_array nums =
      Result.ok (decide (foldGcd (nums.val[0]'hlen).val (nums.val.drop 1) = 1)) := by
  have hlen' : (↑nums : List Std.I64).length = nums.leng := by
    show (nums.list.toList).length = nums.leng
    exact Data.ListN.ListN_length nums.list
  have h0lt : (0 : ℕ) < nums.leng := by rw [← hlen']; omega
  -- the length is positive so the `i = 0` branch is false
  have hne : (Std.Slice.len nums) ≠ 0#usize := by
    intro h0
    have : (Std.Slice.len nums).val = 0 := by rw [h0]; rfl
    rw [slice_len_val] at this
    omega
  unfold is_good_array
  rw [if_neg hne]
  -- index_usize nums 0 gives nums[0]
  have hidx0 : nums.index_usize 0#usize = Result.ok (nums.val[0]'hlen) := by
    have := index_usize_val nums 0#usize h0lt
    simpa using this
  rw [hidx0]
  -- nonnegativity of nums[0]
  have hg_pos : (1 : ℤ) ≤ (nums.val[0]'hlen).val := by
    have hmem : (nums.val[0]'hlen) ∈ nums.val := by
      have : (0 : ℕ) < (↑nums : List Std.I64).length := by rw [hlen']; exact h0lt
      exact List.getElem_mem this
    have := hnn _ hmem
    omega
  -- apply the loop lemma with g = nums[0], i = 1
  have hnn0 : ∀ y ∈ nums.val, (0 : ℤ) ≤ y.val := fun y hy => by
    have := hnn y hy; omega
  obtain ⟨v, hv, hvval⟩ := is_good_array_loop_val nums (nums.val[0]'hlen) 1#usize hg_pos hnn0
  simp only [Std.pure_bind]
  rw [hv]
  have hone : (1#usize : Std.Usize).val = 1 := one_usize_val
  rw [hvval, hone]

end Aegis.IsGoodArray.Semantics

end -- Aegis.IsGoodArray.Semantics

/-!
# Specifications of `Aegis.IsGoodArray.is_good_array`

LeetCode problem `check-if-it-is-a-good-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
  open Aegis.IsGoodArray (is_good_array)

  namespace AegisSpec.IsGoodArray

  def contents (nums : Slice Std.I64) : List Int := nums.val.map (fun x => x.val)

  def DvdAll (d : Int) (l : List Int) : Prop := ∀ x ∈ l, d ∣ x

  def IsGCDAll (g : Int) (l : List Int) : Prop :=
    0 < g ∧ DvdAll g l ∧ ∀ d : Int, 0 < d → DvdAll d l → d ∣ g

  def IsGCD2 (g : Int) (x y : Int) : Prop := IsGCDAll g [x, y]

  def IsPrimeInt (p : Int) : Prop := 1 < p ∧ ∀ d : Int, 0 < d → d ∣ p → d = 1 ∨ d = p

  def nth (l : List Int) (i : Nat) : Int := l.getD i 0

  def dot : List Int → List Int → Int
    | [], _ => 0
    | _ :: _, [] => 0
    | x :: xs, y :: ys => x * y + dot xs ys

  /-- Let g be the greatest positive integer that divides nums[i] for every i with 0 <= i < len(nums). For every nums satisfying the preconditions, the function returns a result r and r = true if and only if g = 1.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_1 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∃ r : Bool, is_good_array nums = ok r ∧ (r = true ↔ IsGCDAll 1 (contents nums)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∃ r : Bool, is_good_array nums = ok r ∧ (r = true ↔ IsGCDAll 1 (contents nums))) := by
    sorry

  /-- For every nums satisfying the preconditions, the function returns a result r; it does not fail, panic, or overflow.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_2 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∃ r : Bool, is_good_array nums = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∃ r : Bool, is_good_array nums = ok r) := by
    sorry

  /-- For every nums satisfying the preconditions, whenever the function returns true, there exist integers c_0, c_1, ..., c_{len(nums)-1} such that sum_{i=0}^{len(nums)-1} c_i * nums[i] = 1.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_3 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∀ r : Bool, is_good_array nums = ok r → r = true →
        ∃ cs : List Int, cs.length = (contents nums).length ∧
          dot cs (contents nums) = 1 := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∀ r : Bool, is_good_array nums = ok r → r = true →
          ∃ cs : List Int, cs.length = (contents nums).length ∧
            dot cs (contents nums) = 1) := by
    sorry

  /-- For every nums satisfying the preconditions, if there exists an integer d with d > 1 such that d divides nums[i] for every i with 0 <= i < len(nums), then the function returns false.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_4 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hd : ∃ d : Int, 1 < d ∧ DvdAll d (contents nums)) :
      ∃ r : Bool, is_good_array nums = ok r ∧ r = false := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hd : ∃ d : Int, 1 < d ∧ DvdAll d (contents nums)), ∃ r : Bool, is_good_array nums = ok r ∧ r = false) := by
    sorry

  /-- For every nums satisfying the preconditions and every i with 0 <= i < len(nums), if nums[i] = 1, then the function returns true.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_5 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (i : Nat) (hi : i < (contents nums).length) (h1 : nth (contents nums) i = 1) :
      ∃ r : Bool, is_good_array nums = ok r ∧ r = true := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (i : Nat) (hi : i < (contents nums).length) (h1 : nth (contents nums) i = 1), ∃ r : Bool, is_good_array nums = ok r ∧ r = true) := by
    sorry

  /-- For every nums satisfying the preconditions and every i, j with 0 <= i < len(nums), 0 <= j < len(nums), and i != j, if gcd(nums[i], nums[j]) = 1, where gcd(x, y) is the greatest positive integer dividing both x and y, then the function returns true.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_6 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (i j : Nat)
      (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
      (hgcd : IsGCD2 1 (nth (contents nums) i) (nth (contents nums) j)) :
      ∃ r : Bool, is_good_array nums = ok r ∧ r = true := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (i j : Nat)
        (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
        (hgcd : IsGCD2 1 (nth (contents nums) i) (nth (contents nums) j)), ∃ r : Bool, is_good_array nums = ok r ∧ r = true) := by
    sorry

  /-- For every nums satisfying the preconditions and every bijection p from {0, ..., len(nums)-1} to itself, let ys be the array with len(ys) = len(nums) and ys[k] = nums[p(k)] for every k with 0 <= k < len(nums). Then whenever the function returns results r on nums and r' on ys, r = r'.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_7 (nums ys : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hys_len : (contents ys).length = (contents nums).length)
      (p : Nat → Nat)
      (hp_lt : ∀ a, a < (contents nums).length → p a < (contents nums).length)
      (hp_inj : ∀ a b, a < (contents nums).length → b < (contents nums).length → p a = p b → a = b)
      (hys : ∀ k, k < (contents nums).length → nth (contents ys) k = nth (contents nums) (p k)) :
      ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r' := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums ys : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hys_len : (contents ys).length = (contents nums).length)
        (p : Nat → Nat)
        (hp_lt : ∀ a, a < (contents nums).length → p a < (contents nums).length)
        (hp_inj : ∀ a b, a < (contents nums).length → b < (contents nums).length → p a = p b → a = b)
        (hys : ∀ k, k < (contents nums).length → nth (contents ys) k = nth (contents nums) (p k)), ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r') := by
    sorry

  /-- For every nums satisfying the preconditions, every value v, and every pair of distinct indices i, j with nums[i] = v and nums[j] = v, let xs be the array obtained from nums by deleting the element at index j: len(xs) = len(nums)-1, xs[k] = nums[k] for 0 <= k < j, and xs[k] = nums[k+1] for j <= k < len(xs). Then whenever the function returns results r on nums and r' on xs, r = r'.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_8 (nums xs : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (v : Int) (i j : Nat)
      (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
      (hvi : nth (contents nums) i = v) (hvj : nth (contents nums) j = v)
      (hxs_len : (contents xs).length = (contents nums).length - 1)
      (hxs_left : ∀ k, k < j → nth (contents xs) k = nth (contents nums) k)
      (hxs_right : ∀ k, j ≤ k → k < (contents xs).length →
        nth (contents xs) k = nth (contents nums) (k + 1)) :
      ∀ r r' : Bool, is_good_array nums = ok r → is_good_array xs = ok r' → r = r' := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums xs : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (v : Int) (i j : Nat)
        (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
        (hvi : nth (contents nums) i = v) (hvj : nth (contents nums) j = v)
        (hxs_len : (contents xs).length = (contents nums).length - 1)
        (hxs_left : ∀ k, k < j → nth (contents xs) k = nth (contents nums) k)
        (hxs_right : ∀ k, j ≤ k → k < (contents xs).length →
          nth (contents xs) k = nth (contents nums) (k + 1)), ∀ r r' : Bool, is_good_array nums = ok r → is_good_array xs = ok r' → r = r') := by
    sorry

  /-- For every nums satisfying the preconditions with len(nums) < 100000, and every integer k with 1 <= k <= 1000000000, if the function returns true on nums, then the function returns true on the array nums' of length len(nums)+1 with nums'[i] = nums[i] for 0 <= i < len(nums) and nums'[len(nums)] = k.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_9 (nums nums' : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hlen_lt : (contents nums).length < 100000)
      (k : Int) (hk_low : 1 ≤ k) (hk_high : k ≤ 1000000000)
      (h'len : (contents nums').length = (contents nums).length + 1)
      (h'prefix : ∀ i, i < (contents nums).length →
        nth (contents nums') i = nth (contents nums) i)
      (h'last : nth (contents nums') (contents nums).length = k) :
      ∀ r : Bool, is_good_array nums = ok r → r = true →
        ∃ r' : Bool, is_good_array nums' = ok r' ∧ r' = true := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums nums' : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hlen_lt : (contents nums).length < 100000)
        (k : Int) (hk_low : 1 ≤ k) (hk_high : k ≤ 1000000000)
        (h'len : (contents nums').length = (contents nums).length + 1)
        (h'prefix : ∀ i, i < (contents nums).length →
          nth (contents nums') i = nth (contents nums) i)
        (h'last : nth (contents nums') (contents nums).length = k), ∀ r : Bool, is_good_array nums = ok r → r = true →
          ∃ r' : Bool, is_good_array nums' = ok r' ∧ r' = true) := by
    sorry

  /-- For every nums satisfying the preconditions, if the function returns false on nums, then for every nonempty subsequence xs of nums, the function returns false on xs. Here a nonempty subsequence is defined by indices i_0 < i_1 < ... < i_{m-1} with m >= 1 and 0 <= i_0 <= i_{m-1} < len(nums), and xs[k] = nums[i_k] for 0 <= k < m.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_10 (nums xs : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (m : Nat) (hm : 1 ≤ m) (idx : Nat → Nat)
      (hidx_mono : ∀ a b, a < m → b < m → a < b → idx a < idx b)
      (hidx_bound : ∀ a, a < m → idx a < (contents nums).length)
      (hxs_len : (contents xs).length = m)
      (hxs : ∀ a, a < m → nth (contents xs) a = nth (contents nums) (idx a)) :
      ∀ r : Bool, is_good_array nums = ok r → r = false →
        ∃ r' : Bool, is_good_array xs = ok r' ∧ r' = false := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums xs : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (m : Nat) (hm : 1 ≤ m) (idx : Nat → Nat)
        (hidx_mono : ∀ a b, a < m → b < m → a < b → idx a < idx b)
        (hidx_bound : ∀ a, a < m → idx a < (contents nums).length)
        (hxs_len : (contents xs).length = m)
        (hxs : ∀ a, a < m → nth (contents xs) a = nth (contents nums) (idx a)), ∀ r : Bool, is_good_array nums = ok r → r = false →
          ∃ r' : Bool, is_good_array xs = ok r' ∧ r' = false) := by
    sorry

  /-- For every two arrays nums and ys satisfying the preconditions, let g be the greatest positive integer dividing every element of nums, and let h be the greatest positive integer dividing every element of ys. If g = h, then whenever the function returns results r on nums and r' on ys, r = r'.
    Preconditions: nums and ys are slices of 64-bit integers with 1 <= len(nums) <= 100000 and 1 <= len(ys) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000, and for every i with 0 <= i < len(ys), 1 <= ys[i] <= 1000000000. -/
  theorem spec_11 (nums ys : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hys_len : 1 ≤ (contents ys).length)
      (hys_len_max : (contents ys).length ≤ 100000)
      (hys_range : ∀ y ∈ contents ys, 1 ≤ y ∧ y ≤ 1000000000)
      (g h : Int) (hg : IsGCDAll g (contents nums)) (hh : IsGCDAll h (contents ys))
      (hgh : g = h) :
      ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r' := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (nums ys : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hys_len : 1 ≤ (contents ys).length)
        (hys_len_max : (contents ys).length ≤ 100000)
        (hys_range : ∀ y ∈ contents ys, 1 ≤ y ∧ y ≤ 1000000000)
        (g h : Int) (hg : IsGCDAll g (contents nums)) (hh : IsGCDAll h (contents ys))
        (hgh : g = h), ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r') := by
    sorry

  /-- For every nums satisfying the preconditions, if the function returns false on nums, then there exists a prime p, meaning an integer p > 1 whose only positive divisors are 1 and p, such that p divides nums[i] for every i with 0 <= i < len(nums).
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_12 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∀ r : Bool, is_good_array nums = ok r → r = false →
        ∃ p : Int, IsPrimeInt p ∧ DvdAll p (contents nums) := by
    intro r hr hrfalse
    classical
    -- the slice length in ℕ
    have hlen' : (↑nums : List Std.I64).length = nums.leng := by
      show (nums.list.toList).length = nums.leng
      exact Data.ListN.ListN_length nums.list
    have hlen_pos : 0 < (↑nums : List Std.I64).length := by
      have h := hlen; simp only [contents, List.length_map] at h; omega
    have h0lt : (0 : ℕ) < nums.leng := by rw [← hlen']; omega
    -- every element of nums.val is ≥ 1
    have hnn : ∀ y ∈ (nums.val : List Std.I64), (1 : ℤ) ≤ y.val := by
      intro y hy
      have hmem : y.val ∈ contents nums := by
        simp only [contents, List.mem_map]; exact ⟨y, hy, rfl⟩
      exact (hrange y.val hmem).1
    -- semantics: is_good_array returns decide (foldGcd ... = 1)
    have hval := Aegis.IsGoodArray.Semantics.is_good_array_val nums hlen_pos hnn
    set g0 : Std.I64 := nums.val[0]'hlen_pos with hg0
    set G : ℤ := Aegis.IsGoodArray.Semantics.foldGcd g0.val (nums.val.drop 1) with hG
    -- rewrite hr using semantics
    rw [hval] at hr
    -- extract decide = false
    have hdecide : decide (G = 1) = false := by
      have h : (decide (G = 1)) = r := by
        simpa using hr
      rw [h, hrfalse]
    have hne1 : ¬ (G = 1) := by
      simpa using hdecide
    -- G ≥ 1
    have hg0_pos : (1 : ℤ) ≤ g0.val := hnn g0 (by
      have : (0 : ℕ) < (↑nums : List Std.I64).length := by rw [hlen']; exact h0lt
      exact List.getElem_mem this)
    have hG_pos : (1 : ℤ) ≤ G := by
      rw [hG]
      exact Aegis.IsGoodArray.Semantics.foldGcd_pos g0.val (nums.val.drop 1) hg0_pos
    -- G ≥ 2
    have hG2 : (2 : ℤ) ≤ G := by omega
    -- a prime divides G.natAbs
    have hnat_ne : G.natAbs ≠ 1 := by
      intro hcontra
      have : G = 1 ∨ G = -1 := Int.natAbs_eq_iff.mp (by omega) |>.imp id id
      rcases this with h | h
      · exact hne1 h
      · omega
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hnat_ne
    -- p = q as an integer
    refine ⟨(q : ℤ), ?_, ?_⟩
    · -- IsPrimeInt (q : ℤ)
      have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
      refine ⟨?_, ?_⟩
      · -- 1 < q
        have : 1 < q := hq_prime.one_lt
        exact_mod_cast this
      · -- divisor property
        intro d hd hdvd
        -- d.natAbs ∣ q
        have hd_pos : (0 : ℤ) < d := hd
        have hdvd_nat : d.natAbs ∣ q := by
          have : (d.natAbs : ℤ) ∣ (q : ℤ) := by
            rw [Int.natAbs_dvd]
            exact hdvd
          exact_mod_cast this
        rcases Nat.dvd_prime hq_prime |>.mp hdvd_nat with h1 | hq'
        · left
          have : d = (d.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hd_pos)).symm
          rw [this, h1]; norm_num
        · right
          have : d = (d.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hd_pos)).symm
          rw [this, hq']
    · -- DvdAll (q : ℤ) (contents nums)
      -- the list decomposes as head :: drop 1
      have hdecomp : nums.val = g0 :: nums.val.drop 1 := by
        have hpos : (0 : ℕ) < (↑nums : List Std.I64).length := by rw [hlen']; exact h0lt
        have hgd := List.getElem_cons_drop hpos
        simp only [Nat.zero_add, List.drop_zero] at hgd
        exact hgd.symm
      -- G divides every element of nums.val
      have hGdvd_all : ∀ z ∈ nums.val, G ∣ z.val := by
        intro z hz
        rw [hdecomp, List.mem_cons] at hz
        rcases hz with hz | hz
        · rw [hz]; exact Aegis.IsGoodArray.Semantics.foldGcd_dvd_self g0.val (nums.val.drop 1)
        · rw [hG]
          exact Aegis.IsGoodArray.Semantics.foldGcd_dvd_mem g0.val (nums.val.drop 1) z hz
      -- q ∣ G
      have hqG : (q : ℤ) ∣ G := by
        have h1 : (q : ℤ) ∣ (G.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr hq_dvd
        exact Int.dvd_natAbs.mp h1
      intro y hy
      simp only [contents, List.mem_map] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      have : (q : ℤ) ∣ z.val := hqG.trans (hGdvd_all z hz)
      rw [← hzy]
      exact this

  theorem spec_12_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∀ r : Bool, is_good_array nums = ok r → r = false →
          ∃ p : Int, IsPrimeInt p ∧ DvdAll p (contents nums)) := by
    sorry

  end AegisSpec.IsGoodArray
