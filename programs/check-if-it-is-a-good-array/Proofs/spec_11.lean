import Aegis.IsGoodArray.Code.Funs

/-
Proof of `spec_11` (check-if-it-is-a-good-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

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

section GcdHelpers
namespace Aegis.IsGoodArray

/-- Int-valued gcd. -/
def myGcd : Int → Int → Int := fun a b => (Int.gcd a b : Int)

/-- Left fold of `myGcd` over the suffix of `l` starting at index `i`, with seed `g`. -/
def sGcd (l : List Int) (i : Nat) (g : Int) : Int :=
  ((l.drop i).foldl myGcd g)

/-- The `i`-th element of `nums.val.map (·.val)` (for `i < len`) is the `.val` of
the `i`-th element of the slice. -/
theorem map_val_getD (nums : Slice Std.I64) (i : Nat) (hi : i < nums.leng) :
    (nums.val.map (fun x => x.val)).getD i 0 = (nums.val[i]!).val := by
  have hlen : (nums.val : List Std.I64).length = nums.leng :=
    Data.ListN.ListN_length nums.list
  have hi' : i < (nums.val : List Std.I64).length := by rw [hlen]; exact hi
  have hmap : (nums.val.map (fun x => x.val)).length = (nums.val : List Std.I64).length := by
    simp
  rw [List.getD_eq_getElem _ _ (by rw [hmap]; exact hi')]
  simp only [List.getElem_map]
  congr 1
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]

/-- `sGcd` recurrence: folding over the suffix starting at `i` equals folding
over the suffix starting at `i+1` with seed updated by the `i`-th element. -/
theorem sGcd_succ (l : List Int) (i : Nat) (g : Int) (hi : i < l.length) :
    sGcd l i g = sGcd l (i + 1) (myGcd g (l[i]!)) := by
  unfold sGcd
  rw [List.drop_eq_getElem_cons hi, List.foldl_cons]
  congr 2
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Value of the `Std.I64` modulo operation under nonnegativity. -/
theorem i64_mod_val (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) :
    ((⟨a.bv.srem b.bv⟩ : Std.I64)).val = a.val % b.val := by
  show (a.bv.srem b.bv).toInt = a.val % b.val
  have hv : ∀ x : Std.I64, x.val = x.bv.toInt := fun x => rfl
  rw [hv a, hv b, BitVec.toInt_srem, Int.tmod_def, Int.emod_def, Int.tdiv_eq_ediv_of_nonneg
    (by rw [← hv a]; exact ha)]

/-- The result value of `a % b` as a `Std.I64`, under nonnegativity. -/
theorem i64_mod_eq (a b : Std.I64) (hb : b.val ≠ 0) :
    a % b = ok (⟨a.bv.srem b.bv⟩ : Std.I64) := by
  show Aeneas.Std.IScalar.rem a b = ok (⟨a.bv.srem b.bv⟩ : Std.I64)
  unfold Aeneas.Std.IScalar.rem
  rw [if_pos (by simp [hb])]

/-- Index-value lemma: accessing element `i` of slice `nums` returns the `i`-th
element of `contents nums`. -/
theorem index_usize_val (nums : Slice Std.I64) (i : Std.Usize) (hi : i.val < nums.leng) :
    Slice.index_usize nums i = ok (nums.val[i.val]! ) := by
  unfold Aeneas.Std.Slice.index_usize
  split
  · next h =>
    have hne : nums.val[i.val]? ≠ none := by
      rw [Ne, getElem?_eq_none_iff]; simp only [not_not]
      have hlen : (nums.val : List Std.I64).length = nums.leng :=
        Data.ListN.ListN_length nums.list
      rw [hlen]; exact hi
    exact absurd h hne
  · next h =>
    rw [List.getElem!_of_getElem? h]

/-- One unfolding step of `Aeneas.Std.loop`. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x
          match r with
            | cont x => Aeneas.Std.loop body x
            | done x => ok x) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- Base case of `gcd_i64`. -/
theorem gcd_i64_zero (a : Std.I64) :
    Aegis.IsGoodArray.gcd_i64 a (0#i64) = ok a := by
  rw [Aegis.IsGoodArray.gcd_i64.eq_def, Aegis.IsGoodArray.gcd_i64_loop.eq_def,
    loop_step]
  simp only [Aegis.IsGoodArray.gcd_i64_loop.body.eq_def]
  have : ((0#i64 : Std.I64) != (0#i64)) = false := by simp
  rw [this]
  simp only [Bool.false_eq_true, if_false, bind_ok]

/-- Recursion equation for `gcd_i64`. -/
theorem gcd_i64_rec (a b : Std.I64) :
    Aegis.IsGoodArray.gcd_i64 a b =
      (if b != 0#i64 then (do let r ← a % b; Aegis.IsGoodArray.gcd_i64 b r) else ok a) := by
  rw [Aegis.IsGoodArray.gcd_i64.eq_def, Aegis.IsGoodArray.gcd_i64_loop.eq_def, loop_step]
  simp only [Aegis.IsGoodArray.gcd_i64_loop.body.eq_def]
  by_cases hb : (b != 0#i64) = true
  · rw [if_pos hb, if_pos hb]
    rw [Std.bind_assoc]
    simp only [bind_ok]
    rfl
  · rw [if_neg hb, if_neg hb]
    simp only [bind_ok]

/-- Recursive case of `gcd_i64`. -/
theorem gcd_i64_succ (a b : Std.I64) (hb : b ≠ (0#i64)) :
    Aegis.IsGoodArray.gcd_i64 a b =
      (do let r ← a % b
          Aegis.IsGoodArray.gcd_i64 b r) := by
  rw [gcd_i64_rec]
  have hcond : (b != (0#i64)) = true := by simp [hb]
  rw [hcond]
  simp only [if_true]

/-- The `val` of a nonnegative integer cast to `Std.I64` is itself, within range. -/
theorem i64_val_intCast (n : Int) (h0 : 0 ≤ n) (hm : n ≤ 9223372036854775807) :
    ((⟨n⟩ : Std.I64)).val = n := by
  simp only [IScalar.val]
  show (BitVec.ofInt 64 n).toInt = n
  rw [BitVec.toInt_ofInt]
  have h1 : n % (2 ^ 64 : Nat) = n := by
    apply Int.emod_eq_of_lt h0; omega
  rw [Int.bmod_def, h1, if_pos (by norm_num; omega)]

/-- `gcd_i64` computes `myGcd` on nonnegative inputs. -/
theorem gcd_i64_eq_myGcd (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) :
    Aegis.IsGoodArray.gcd_i64 a b = ok (⟨myGcd a.val b.val⟩ : Std.I64) := by
  revert ha hb
  generalize hbn : b.val.toNat = n
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n IH =>
    intro ha hb
    have hn : b.val.toNat = n := hbn
    by_cases hbz : b = (0#i64)
    · subst hbz
      rw [gcd_i64_zero]
      simp only [myGcd]
      have hgcd : Int.gcd a.val (0 : Int) = a.val.natAbs := by
        simp [Int.gcd]
      have h0 : ((0#i64 : Std.I64).val : Int) = 0 := rfl
      rw [h0, hgcd]
      have hbound : a.val ≤ 9223372036854775807 := by
        have hv : ∀ x : Std.I64, x.val = x.bv.toInt := fun x => rfl
        rw [hv a]
        have := BitVec.toInt_lt (w := 64) (x := a.bv)
        omega
      congr 1
      apply IScalar.val_eq_imp
      rw [i64_val_intCast (a.val.natAbs : Int) (by positivity) (by omega)]
      omega
    · have hbval : b.val ≠ 0 := by
        intro hc
        apply hbz
        have hv : ∀ x : Std.I64, x.val = x.bv.toInt := fun x => rfl
        have h0 : (0#i64 : Std.I64).val = 0 := rfl
        have hbv : b.bv.toInt = 0 := by
          rw [← hv b, hc]
        have hbv0 : b.bv = (0#i64 : Std.I64).bv := by
          apply BitVec.eq_of_toInt_eq (n := 64)
          show b.bv.toInt = ((0#i64 : Std.I64).bv).toInt
          have hz : ((0#i64 : Std.I64).bv).toInt = 0 := rfl
          rw [hz]; exact hbv
        exact I64.bv_eq_imp_eq_iff.mpr hbv0
      rw [gcd_i64_succ a b hbz]
      rw [i64_mod_eq a b hbval]
      simp only [bind_ok]
      have hmodval : ((⟨a.bv.srem b.bv⟩ : Std.I64)).val = a.val % b.val :=
        i64_mod_val a b ha hb
      have hlt : ((⟨a.bv.srem b.bv⟩ : Std.I64)).val.toNat < n := by
        rw [← hn]
        have h1 : ((⟨a.bv.srem b.bv⟩ : Std.I64)).val < b.val := by
          rw [hmodval]; exact Int.emod_lt_of_pos a.val (by omega)
        omega
      have hnonneg : ((0#i64 : Std.I64)).val ≤ (⟨a.bv.srem b.bv⟩ : Std.I64).val := by
        rw [hmodval]; exact Int.emod_nonneg a.val (by omega)
      have key := IH ((⟨a.bv.srem b.bv⟩ : Std.I64)).val.toNat hlt b
        (⟨a.bv.srem b.bv⟩ : Std.I64) rfl hb hnonneg
      rw [key]
      congr 1
      rw [hmodval]
      simp only [myGcd]
      have h1 : Int.gcd b (a.val % b.val) = Int.gcd (a.val % b.val) b.val := Int.gcd_comm _ _
      have h2 : Int.gcd (a.val % b.val) b.val = Int.gcd a.val b.val := Int.gcd_emod a.val b.val
      rw [h1, h2]

/-- The `.val` of `Slice.len` is the natural-number length `nums.leng`. -/
theorem slice_len_val (nums : Slice Std.I64) : (Slice.len nums).val = nums.leng := by
  unfold Aeneas.Std.Slice.len Usize.ofNatCore
  show (nums.val : List Std.I64).length = nums.leng
  exact Data.ListN.ListN_length nums.list

/-- `myGcd a b` is bounded above by `max a b` when both are nonnegative. -/
theorem myGcd_le_max (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    myGcd a b ≤ max a b := by
  simp only [myGcd]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hg0 : Int.gcd 0 b = b := by
      have h0 : Int.gcd 0 b = (Nat.gcd 0 b.natAbs : Int) := rfl
      rw [h0, Nat.gcd_zero_left, Int.natAbs_of_nonneg hb]
    rw [hg0]; exact le_max_right 0 b
  · have hdvd : (Int.gcd a b : Int) ∣ a := Int.gcd_dvd_left a b
    have hle := Int.le_of_dvd ha' hdvd
    calc (Int.gcd a b : Int) ≤ a := hle
      _ ≤ max a b := le_max_left a b

/-- The next index value `i + 1#usize` as a `Result`, when there is no overflow. -/
theorem uscalar_add_one_bind {M : Type} (i : Std.Usize)
    (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (f : Std.Usize → Result M) :
    (i + (1#usize)) >>= f = f ⟨i.val + 1, h⟩ := by
  have hb1 : 1 ≤ UScalar.cMax UScalarTy.Usize := by decide
  have hadd : (i + (1#usize) : Result (Std.Usize)) = ok (⟨i.val + 1, h⟩ : Std.Usize) := by
    show UScalar.add i (UScalar.ofNat 1 hb1 : Std.Usize) = _
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
    show ofOption (dite (UScalar.check_bounds UScalarTy.Usize
        (i.val + (UScalar.ofNat (ty := UScalarTy.Usize) 1 hb1).val) = true)
        (fun _ => some (UScalar.ofNatCore _ _)) (fun _ => none)) integerOverflow = _
    have hv : (UScalar.ofNat (ty := UScalarTy.Usize) 1 hb1).val = 1 := rfl
    rw [hv]
    have hb : UScalar.check_bounds UScalarTy.Usize (i.val + 1) = true := by simpa using h
    rw [dif_pos hb]
    rfl
  rw [hadd]
  exact bind_ok _ _

/-- Semantics of `is_good_array_loop`. -/
theorem is_good_array_loop_eq (nums : Slice Std.I64) (g : Std.I64) (i : Std.Usize)
    (hg : 0 ≤ g.val)
    (helem : ∀ j : Nat, j < nums.leng → 0 ≤ (nums.val[j]!).val)
    (hgb : g.val ≤ 9223372036854775807)
    (heb : ∀ j : Nat, j < nums.leng → (nums.val[j]!).val ≤ 9223372036854775807) :
    Aegis.IsGoodArray.is_good_array_loop nums g i =
      ok (decide (sGcd (nums.val.map (fun x => x.val)) i.val g.val = 1)) := by
  generalize hnm : nums.leng - i.val = n
  induction n using Nat.strong_induction_on generalizing i g with
  | _ n IH =>
    by_cases hlt : i < Slice.len nums
    · have hiv : i.val < nums.leng := by
        have : i.val < (Slice.len nums).val := hlt
        rwa [slice_len_val] at this
      have hstep := loop_step (fun p => Aegis.IsGoodArray.is_good_array_loop.body nums p.1 p.2) (g, i)
      rw [show Aegis.IsGoodArray.is_good_array_loop nums g i =
            Aeneas.Std.loop (fun p => Aegis.IsGoodArray.is_good_array_loop.body nums p.1 p.2) (g, i) from rfl,
          hstep]
      simp only [Aegis.IsGoodArray.is_good_array_loop.body.eq_def]
      rw [if_pos hlt]
      rw [index_usize_val nums i hiv]
      simp only [bind_ok]
      rw [gcd_i64_eq_myGcd g (nums.val[i.val]!) hg (helem i.val hiv)]
      simp only [bind_ok]
      set elt : Int := (nums.val[i.val]!).val with helt
      set ng : Std.I64 := (⟨myGcd g.val elt⟩ : Std.I64) with hng
      have hmgnn : 0 ≤ myGcd g.val elt := Int.natCast_nonneg _
      have hmbound : myGcd g.val elt ≤ 9223372036854775807 := by
        have := myGcd_le_max g.val elt hg (by rw [helt]; exact helem i.val hiv)
        have hb := heb i.val hiv
        rw [helt] at this ⊢
        calc myGcd g.val (nums.val[i.val]!).val ≤ max g.val (nums.val[i.val]!).val := this
          _ ≤ 9223372036854775807 := by omega
      have hngval : ng.val = myGcd g.val elt := by
        rw [hng, i64_val_intCast (myGcd g.val elt) hmgnn hmbound]
      have hsucc : sGcd (nums.val.map (fun x => x.val)) i.val g.val
          = sGcd (nums.val.map (fun x => x.val)) (i.val + 1) (myGcd g.val elt) := by
        have hlen2 : (nums.val.map (fun x => x.val)).length = nums.leng := by
          have h1 : (nums.val.map (fun x => x.val)).length = (nums.val : List Std.I64).length := by
            simp
          rw [h1]
          exact Data.ListN.ListN_length nums.list
        have hlt2 : i.val < (nums.val.map (fun x => x.val)).length := by
          omega
        have := sGcd_succ (nums.val.map (fun x => x.val)) i.val g.val hlt2
        rw [this]
        congr 2
        have hiv2 : i.val < (↑nums : List Std.I64).length := by
          have hsl : (↑nums : List Std.I64).length = nums.leng :=
            Data.ListN.ListN_length nums.list
          rw [hsl]; exact hiv
        have heq : (nums.val.map (fun x => x.val))[i.val]! = elt := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiv2,
            Option.map_some, Option.getD_some, helt]
          congr 1
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hiv2, Option.getD_some]
        exact heq
      have hbound : nums.leng < 2 ^ UScalarTy.Usize.numBits := by
        have := UScalar.hmax (Slice.len nums)
        rwa [slice_len_val] at this
      have hj : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
      set j : Std.Usize := (⟨i.val + 1, hj⟩ : Std.Usize) with hjdef
      have hjval : j.val = i.val + 1 := rfl
      have hmeas : nums.leng - j.val < n := by
        rw [hjval]; omega
      have hngb : ng.val ≤ 9223372036854775807 := by rw [hngval]; exact hmbound
      have hngnn : (0 : Int) ≤ ng.val := by rw [hngval]; exact hmgnn
      have hIH := IH (nums.leng - j.val) hmeas ng j hngnn hngb rfl
      rw [hngval] at hIH
      have hng1 : (ng = (1#i64)) ↔ (myGcd g.val elt = 1) := by
        constructor
        · intro hc; rw [hc] at hngval; simpa using hngval.symm
        · intro hc
          apply I64.bv_eq_imp_eq_iff.mpr
          apply BitVec.eq_of_toInt_eq (n := 64)
          show ng.bv.toInt = (1#i64 : Std.I64).bv.toInt
          have hv : ∀ x : Std.I64, x.val = x.bv.toInt := fun x => rfl
          rw [← hv ng, ← hv (1#i64), hngval, hc]; rfl
      by_cases hngc : ng = (1#i64)
      · rw [if_pos hngc]
        simp only [bind_ok]
        congr 1
        rw [eq_comm, decide_eq_true_eq]
        have hval : myGcd g.val elt = 1 := hng1.mp hngc
        rw [hsucc, hval]
        have hfold : ∀ (l : List Int), l.foldl myGcd (1 : Int) = 1 := by
          intro l
          induction l with
          | nil => rfl
          | cons a t ih =>
            rw [List.foldl_cons]
            have h1 : myGcd (1 : Int) a = 1 := by simp [myGcd]
            rw [h1, ih]
        exact hfold _
      · rw [if_neg hngc]
        rw [show (do let i3 ← i + (1#usize); ok (cont (ng, i3)) :
              Result (ControlFlow (Std.I64 × Std.Usize) Bool)) =
              (i + (1#usize)) >>= (fun i3 => ok (cont (ng, i3))) from rfl]
        rw [uscalar_add_one_bind i hj (fun i3 => ok (cont (ng, i3)))]
        simp only [bind_ok]
        show Aeneas.Std.loop (fun p => Aegis.IsGoodArray.is_good_array_loop.body nums p.1 p.2) (ng, j) = _
        rw [show Aeneas.Std.loop (fun p => Aegis.IsGoodArray.is_good_array_loop.body nums p.1 p.2) (ng, j) =
              Aegis.IsGoodArray.is_good_array_loop nums ng j from rfl]
        rw [hIH, hsucc, hjval]
    · have hge : ¬ (i.val < nums.leng) := by
        intro hc
        exact hlt (by
          show i < Slice.len nums
          have : i.val < (Slice.len nums).val := by rw [slice_len_val]; exact hc
          exact_mod_cast this)
      have hstep := loop_step (fun p => Aegis.IsGoodArray.is_good_array_loop.body nums p.1 p.2) (g, i)
      rw [show Aegis.IsGoodArray.is_good_array_loop nums g i =
            Aeneas.Std.loop (fun p => Aegis.IsGoodArray.is_good_array_loop.body nums p.1 p.2) (g, i) from rfl,
          hstep]
      simp only [Aegis.IsGoodArray.is_good_array_loop.body.eq_def]
      rw [if_neg hlt]
      simp only [bind_ok]
      have hdrop : (nums.val.map (fun x => x.val)).drop i.val = [] := by
        apply List.drop_eq_nil_of_le
        have hlen : (nums.val : List Std.I64).length = nums.leng :=
          Data.ListN.ListN_length nums.list
        show (nums.val.map (fun x => x.val)).length ≤ i.val
        simp only [List.length_map]; rw [hlen]; omega
      have hsg : sGcd (nums.val.map (fun x => x.val)) i.val g.val = g.val := by
        unfold sGcd; rw [hdrop]; simp only [List.foldl_nil]
      rw [hsg]
      congr 1
      have h1 : (1#i64 : Std.I64).val = 1 := rfl
      have hev : (g = (1#i64)) ↔ (g.val = 1) := by
        constructor
        · intro hc; rw [hc]; exact h1
        · intro hc
          apply I64.bv_eq_imp_eq_iff.mpr
          apply BitVec.eq_of_toInt_eq (n := 64)
          show g.bv.toInt = (1#i64 : Std.I64).bv.toInt
          have hv : ∀ x : Std.I64, x.val = x.bv.toInt := fun x => rfl
          rw [← hv g, ← hv (1#i64), h1, hc]
      rw [decide_eq_decide]
      exact hev

/-- Semantics of `is_good_array` for a nonempty array. -/
theorem is_good_array_eq (nums : Slice Std.I64)
    (helem : ∀ j : Nat, j < nums.leng → 0 ≤ (nums.val[j]!).val)
    (hgb : (nums.val[0]!).val ≤ 9223372036854775807)
    (heb : ∀ j : Nat, j < nums.leng → (nums.val[j]!).val ≤ 9223372036854775807)
    (hlen : 1 ≤ nums.leng) :
    is_good_array nums =
      ok (decide (sGcd (nums.val.map (fun x => x.val)) 1
        ((nums.val[0]!).val) = 1)) := by
  unfold is_good_array
  have hi0 : (Slice.len nums) ≠ (0#usize) := by
    intro hc
    have : (Slice.len nums).val = 0 := by rw [hc]; rfl
    rw [slice_len_val] at this
    omega
  rw [if_neg hi0]
  rw [index_usize_val nums (0#usize) hlen]
  simp only [bind_ok]
  have hg_nn : (0 : Int) ≤ (nums.val[0]!).val := helem 0 hlen
  have hgb' : (nums.val[0]!).val ≤ 9223372036854775807 := hgb
  exact is_good_array_loop_eq nums (nums.val[0]!) (1#usize)
    hg_nn helem hgb' heb

/-- `myGcd a b` divides `a`. -/
theorem myGcd_dvd_left (a b : Int) : myGcd a b ∣ a := by
  simp only [myGcd]
  exact Int.gcd_dvd_left a b

/-- `myGcd a b` divides `b`. -/
theorem myGcd_dvd_right (a b : Int) : myGcd a b ∣ b := by
  simp only [myGcd]
  exact Int.gcd_dvd_right a b

/-- A divisor of the seed and of every element divides the `foldl myGcd` result. -/
theorem dvd_foldl_myGcd (seed : Int) (l : List Int)
    (d : Int) (hseed : d ∣ seed) (hl : ∀ x ∈ l, d ∣ x) :
    d ∣ l.foldl myGcd seed := by
  induction l generalizing seed with
  | nil => exact hseed
  | cons a t ih =>
    rw [List.foldl_cons]
    apply ih
    · exact dvd_gcd hseed (hl a (List.mem_cons_self))
    · exact fun x hx => hl x (List.mem_cons_of_mem _ hx)

/-- `sGcd` of the full list is divisible by any common divisor. -/
theorem dvd_sGcd (l : List Int) (i : Nat) (g : Int)
    (d : Int) (hd : d ∣ g) (hl : ∀ x ∈ l, d ∣ x) :
    d ∣ sGcd l i g := by
  unfold sGcd
  apply dvd_foldl_myGcd
  · exact hd
  · intro x hx
    exact hl x (List.mem_of_mem_drop hx)

/-- The `foldl myGcd` result divides the seed. -/
theorem foldl_myGcd_dvd_seed (seed : Int) (l : List Int) :
    l.foldl myGcd seed ∣ seed := by
  induction l generalizing seed with
  | nil => exact dvd_refl seed
  | cons a t ih =>
    rw [List.foldl_cons]
    exact dvd_trans (ih (myGcd seed a)) (myGcd_dvd_left seed a)

/-- The `foldl myGcd` result divides every element of the list. -/
theorem foldl_myGcd_dvd_elem (seed : Int) (l : List Int) :
    ∀ x ∈ l, l.foldl myGcd seed ∣ x := by
  induction l generalizing seed with
  | nil => intro x hx; exact absurd hx (List.not_mem_nil)
  | cons a t ih =>
    intro x hx
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with hxa | hx'
    · rw [hxa]
      exact dvd_trans (foldl_myGcd_dvd_seed (myGcd seed a) t) (myGcd_dvd_right seed a)
    · exact ih (myGcd seed a) x hx'

/-- `sGcd` divides the seed. -/
theorem sGcd_dvd_seed (l : List Int) (i : Nat) (g : Int) :
    sGcd l i g ∣ g := by
  unfold sGcd
  exact foldl_myGcd_dvd_seed g (l.drop i)

/-- `sGcd` divides every element of the suffix `l.drop i`. -/
theorem sGcd_dvd_drop_elem (l : List Int) (i : Nat) (g : Int)
    (x : Int) (hx : x ∈ l.drop i) :
    sGcd l i g ∣ x := by
  unfold sGcd
  exact foldl_myGcd_dvd_elem g (l.drop i) x hx

/-- The `foldl myGcd` result is nonnegative when the seed is. -/
theorem foldl_myGcd_nonneg (seed : Int) (hseed : 0 ≤ seed) (l : List Int) :
    0 ≤ l.foldl myGcd seed := by
  induction l generalizing seed with
  | nil => exact hseed
  | cons a t ih =>
    rw [List.foldl_cons]
    apply ih
    simp only [myGcd]
    exact Int.natCast_nonneg _

/-- The `foldl myGcd` result is at least `1` when the seed and every element are. -/
theorem foldl_myGcd_ge_one (seed : Int) (hseed : 1 ≤ seed) (l : List Int)
    (hl : ∀ x ∈ l, 1 ≤ x) :
    1 ≤ l.foldl myGcd seed := by
  induction l generalizing seed with
  | nil => exact hseed
  | cons a t ih =>
    rw [List.foldl_cons]
    apply ih
    · simp only [myGcd]
      have hpos : 0 < seed.natAbs.gcd a.natAbs := Nat.one_le_iff_ne_zero.mpr (by
        intro hc
        have := Nat.gcd_eq_zero_iff.mp hc
        omega)
      exact_mod_cast hpos
    · exact fun x hx => hl x (List.mem_cons_of_mem _ hx)

/-- The computed gcd value `sGcd l 1 (l[0]!)` equals the greatest common
divisor `g`, when the list is nonempty with positive elements. -/
theorem sGcd_eq_isGCDAll (l : List Int) (g : Int)
    (hg : 0 < g ∧ (∀ x ∈ l, g ∣ x) ∧ ∀ d : Int, 0 < d → (∀ x ∈ l, d ∣ x) → d ∣ g)
    (hpos : ∀ x ∈ l, 1 ≤ x) (hlen : 1 ≤ l.length) :
    sGcd l 1 (l[0]!) = g := by
  obtain ⟨hgpos, hg_dvd, hg_max⟩ := hg
  have hpos0 : 0 < l.length := by omega
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_length_pos hpos0
  have hhead : (a :: t)[0]! = a := rfl
  rw [hhead]
  set c := sGcd (a :: t) 1 a with hc
  have hc_head : c ∣ a := sGcd_dvd_seed (a :: t) 1 a
  have hc_dvd_all : ∀ x ∈ (a :: t), c ∣ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hc_head
    · exact sGcd_dvd_drop_elem (a :: t) 1 a x (by simpa using hx')
  have hc_pos : 0 < c := by
    have hcnn : 0 ≤ c := by
      have h2 : c = ((a :: t).drop 1).foldl myGcd a := by rw [hc]; rfl
      rw [h2]
      exact foldl_myGcd_nonneg a (by have := hpos a List.mem_cons_self; omega) ((a :: t).drop 1)
    have ha1 : 1 ≤ a := hpos a List.mem_cons_self
    rcases lt_or_eq_of_le hcnn with h | h
    · exact h
    · exfalso
      have hc0 : c = 0 := h.symm
      have hdvd := hc_head
      rw [hc0] at hdvd
      simp only [zero_dvd_iff] at hdvd
      omega
  have hc_dvd_g : c ∣ g := hg_max c hc_pos hc_dvd_all
  have hg_dvd_c : g ∣ c := dvd_sGcd (a :: t) 1 a g (hg_dvd a List.mem_cons_self) hg_dvd
  exact Int.dvd_antisymm (by omega) (by omega) hc_dvd_g hg_dvd_c

end Aegis.IsGoodArray
end GcdHelpers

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
    -- length facts
    have hlen_nums : (contents nums).length = nums.leng := by
      show (nums.val.map (fun x => x.val)).length = nums.leng
      simp only [List.length_map]
      exact Data.ListN.ListN_length nums.list
    have hlen_ys : (contents ys).length = ys.leng := by
      show (ys.val.map (fun x => x.val)).length = ys.leng
      simp only [List.length_map]
      exact Data.ListN.ListN_length ys.list
    have hlv_nums : (nums.val : List Std.I64).length = nums.leng :=
      Data.ListN.ListN_length nums.list
    have hlv_ys : (ys.val : List Std.I64).length = ys.leng :=
      Data.ListN.ListN_length ys.list
    -- membership of indexed elements in contents
    have mem_nums : ∀ j : Nat, j < nums.leng → (nums.val[j]!).val ∈ contents nums := by
      intro j hj
      have hjv : j < (nums.val : List Std.I64).length := by omega
      have hval : (nums.val[j]!).val = (nums.val.map (fun x => x.val))[j]! := by
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hjv, Option.map_some, Option.getD_some]
      show (nums.val[j]!).val ∈ nums.val.map (fun x => x.val)
      rw [hval]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjv,
        Option.map_some, Option.getD_some]
      have := List.getElem_mem (l := nums.val.map (fun x => x.val)) (n := j) (by
        simp only [List.length_map]; exact hjv)
      simpa using this
    have mem_ys : ∀ j : Nat, j < ys.leng → (ys.val[j]!).val ∈ contents ys := by
      intro j hj
      have hjv : j < (ys.val : List Std.I64).length := by omega
      have hval : (ys.val[j]!).val = (ys.val.map (fun x => x.val))[j]! := by
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hjv, Option.map_some, Option.getD_some]
      show (ys.val[j]!).val ∈ ys.val.map (fun x => x.val)
      rw [hval]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjv,
        Option.map_some, Option.getD_some]
      have := List.getElem_mem (l := ys.val.map (fun x => x.val)) (n := j) (by
        simp only [List.length_map]; exact hjv)
      simpa using this
    -- per-element range facts
    have helem_nums : ∀ j : Nat, j < nums.leng → 0 ≤ (nums.val[j]!).val := by
      intro j hj
      have := hrange _ (mem_nums j hj)
      omega
    have helem_ys : ∀ j : Nat, j < ys.leng → 0 ≤ (ys.val[j]!).val := by
      intro j hj
      have := hys_range _ (mem_ys j hj)
      omega
    have hgb_nums : (nums.val[0]!).val ≤ 9223372036854775807 := by
      have := hrange _ (mem_nums 0 (by rw [← hlen_nums]; exact hlen))
      omega
    have hgb_ys : (ys.val[0]!).val ≤ 9223372036854775807 := by
      have := hys_range _ (mem_ys 0 (by rw [← hlen_ys]; exact hys_len))
      omega
    have heb_nums : ∀ j : Nat, j < nums.leng → (nums.val[j]!).val ≤ 9223372036854775807 := by
      intro j hj
      have := hrange _ (mem_nums j hj)
      omega
    have heb_ys : ∀ j : Nat, j < ys.leng → (ys.val[j]!).val ≤ 9223372036854775807 := by
      intro j hj
      have := hys_range _ (mem_ys j hj)
      omega
    -- seed equals head of contents
    have hlen0_nums : 0 < nums.leng := by omega
    have hlen0_ys : 0 < ys.leng := by omega
    have head_nums : (nums.val.map (fun x => x.val))[0]! = (nums.val[0]!).val := by
      have h0 : (0 : Nat) < (nums.val : List Std.I64).length := by omega
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h0,
        Option.map_some, Option.getD_some]
    have head_ys : (ys.val.map (fun x => x.val))[0]! = (ys.val[0]!).val := by
      have h0 : (0 : Nat) < (ys.val : List Std.I64).length := by omega
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h0,
        Option.map_some, Option.getD_some]
    -- apply semantics
    have eq_nums := Aegis.IsGoodArray.is_good_array_eq nums helem_nums hgb_nums heb_nums
      (by omega)
    have eq_ys := Aegis.IsGoodArray.is_good_array_eq ys helem_ys hgb_ys heb_ys
      (by omega)
    -- sGcd = g / h
    have sg_g : Aegis.IsGoodArray.sGcd (contents nums) 1 ((contents nums)[0]!) = g :=
      Aegis.IsGoodArray.sGcd_eq_isGCDAll (contents nums) g hg
        (fun x hx => (hrange x hx).1) (by omega)
    have sg_h : Aegis.IsGoodArray.sGcd (contents ys) 1 ((contents ys)[0]!) = h :=
      Aegis.IsGoodArray.sGcd_eq_isGCDAll (contents ys) h hh
        (fun x hx => (hys_range x hx).1) (by omega)
    -- restate in the form appearing after `is_good_array_eq`
    have key_nums : Aegis.IsGoodArray.sGcd (nums.val.map (fun x => x.val)) 1 ((nums.val[0]!).val) = g := by
      rw [← head_nums]; exact sg_g
    have key_ys : Aegis.IsGoodArray.sGcd (ys.val.map (fun x => x.val)) 1 ((ys.val[0]!).val) = h := by
      rw [← head_ys]; exact sg_h
    -- main argument
    intro r r' hr hr'
    rw [eq_nums] at hr
    rw [eq_ys] at hr'
    -- r = true ↔ sGcd nums = 1, r' = true ↔ sGcd ys = 1
    have hr_iff : r = true ↔ Aegis.IsGoodArray.sGcd (nums.val.map (fun x => x.val)) 1 ((nums.val[0]!).val) = 1 := by
      have hr_eq : (decide (Aegis.IsGoodArray.sGcd (nums.val.map (fun x => x.val)) 1 ((nums.val[0]!).val) = 1)) = r :=
        ok.injEq.mp hr
      rw [← hr_eq, decide_eq_true_eq]
    have hr'_iff : r' = true ↔ Aegis.IsGoodArray.sGcd (ys.val.map (fun x => x.val)) 1 ((ys.val[0]!).val) = 1 := by
      have hr'_eq : (decide (Aegis.IsGoodArray.sGcd (ys.val.map (fun x => x.val)) 1 ((ys.val[0]!).val) = 1)) = r' :=
        ok.injEq.mp hr'
      rw [← hr'_eq, decide_eq_true_eq]
    rw [key_nums] at hr_iff
    rw [key_ys] at hr'_iff
    -- g = h, so both r and r' are true iff g = 1
    rw [← hgh] at hr'_iff
    by_cases hg1 : g = 1
    · have hr1 : r = true := hr_iff.mpr hg1
      have hr'1 : r' = true := hr'_iff.mpr hg1
      rw [hr1, hr'1]
    · have hr1 : r = false := by
        rcases Bool.eq_false_or_eq_true r with h0 | h0
        · exact absurd (hr_iff.mp h0) hg1
        · exact h0
      have hr'1 : r' = false := by
        rcases Bool.eq_false_or_eq_true r' with h0 | h0
        · exact absurd (hr'_iff.mp h0) hg1
        · exact h0
      rw [hr1, hr'1]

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
    sorry

  theorem spec_12_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∀ r : Bool, is_good_array nums = ok r → r = false →
          ∃ p : Int, IsPrimeInt p ∧ DvdAll p (contents nums)) := by
    sorry

  end AegisSpec.IsGoodArray
