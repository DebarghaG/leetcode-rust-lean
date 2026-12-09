import Aegis.BuyChoco.Code.Funs
import Aeneas

/-
Proof of `spec_9` (buy-two-chocolates).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BuyChoco.SpecHelpers

/-!
# Helper lemmas for `Aegis.BuyChoco.buy_choco` permutation invariance

We show that `buy_choco` finds the two smallest entries of the slice (by value),
so its result depends only on the multiset of entries, hence is invariant under
reordering the prices.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.BuyChoco.SpecHelpers

/-- The step function: incorporate a new price `p` into the current pair
`(min1, min2)` of smallest values seen so far. -/
def stepFn (acc : Std.I64 × Std.I64) (p : Std.I64) : Std.I64 × Std.I64 :=
  if p < acc.1 then (p, acc.1)
  else if p < acc.2 then (acc.1, p)
  else acc

/-- Fold the step function over a list of prices, from a given accumulator. -/
def twoSmAux (acc : Std.I64 × Std.I64) (l : List Std.I64) : Std.I64 × Std.I64 :=
  l.foldl stepFn acc

/-- `stepFn` satisfies the commutativity condition needed for permutation
invariance of the fold: processing `x` then `y` gives the same pair as
processing `y` then `x`. -/
theorem stepFn_comm (acc : Std.I64 × Std.I64) (x y : Std.I64) :
    stepFn (stepFn acc x) y = stepFn (stepFn acc y) x := by
  obtain ⟨a1, a2⟩ := acc
  simp only [stepFn, IScalar.lt_equiv]
  split_ifs <;>
    (refine Prod.ext ?_ ?_ <;>
       · apply IScalar.val_eq_imp <;>
         simp_all only [Lean.Omega.Prod.fst_mk, Lean.Omega.Prod.snd_mk] <;>
         omega)

/-- `twoSmAux` is invariant under reordering of the price list. -/
theorem twoSmAux_perm {l₁ l₂ : List Std.I64} (h : List.Perm l₁ l₂) (acc : Std.I64 × Std.I64) :
    twoSmAux acc l₁ = twoSmAux acc l₂ := by
  unfold twoSmAux
  exact List.Perm.foldl_eq' h (fun x _ y _ z => stepFn_comm z x y) acc

/-- Accessing a slice at a valid `Usize` index via `index_usize` returns the
element of the underlying list (or the default if out of bounds). -/
theorem index_usize_eq_ok (s : Aeneas.Std.Slice Std.I64) (i : Std.Usize)
    (h : i.val < s.val.length) :
    Slice.index_usize s i = Result.ok (s.val[i.val]!) := by
  unfold Slice.index_usize
  have key : s[i]? = s.val[i.val]? := rfl
  rw [key]
  split
  · next he =>
    have hge : s.val[i.val]? = some s.val[i.val] := List.getElem?_eq_getElem h
    rw [he] at hge
    simp at hge
  · next he =>
    have hge : s.val[i.val]? = some s.val[i.val] := List.getElem?_eq_getElem h
    rw [he] at hge
    simp only [Option.some.injEq] at hge
    rw [← List.getElem!_of_getElem? he]

/-- Computing `i + 1#usize` yields the scalar `i.val + 1` when that value is in
range. -/
theorem hadd_one_eq (i : Std.Usize)
    (h : Std.UScalar.check_bounds Std.UScalarTy.Usize (i.val + 1) = true) :
    (i + 1#usize : Result (Std.UScalar Std.UScalarTy.Usize)) =
      Result.ok (Std.UScalar.ofNatCore (i.val + 1)
        (Aeneas.Std.UScalar.check_bounds_imp_inBounds h)) := by
  unfold HAdd.hAdd Aeneas.Std.instHAddUScalarResult Aeneas.Std.UScalar.add
    Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  dsimp only
  have h1 : Std.UScalar.check_bounds Std.UScalarTy.Usize
      (i.val + ((1#usize : Std.UScalar Std.UScalarTy.Usize)).val) = true := by
    simpa using h
  rw [dif_pos h1]
  rfl

/-- The numeric value of the `UScalar Usize` produced by `i + 1#usize`. -/
theorem val_add_one (i : Std.Usize)
    (h : Std.UScalar.check_bounds Std.UScalarTy.Usize (i.val + 1) = true) :
    ((Std.UScalar.ofNatCore (i.val + 1)
        (Aeneas.Std.UScalar.check_bounds_imp_inBounds h)) :
        Std.UScalar Std.UScalarTy.Usize).val = i.val + 1 := rfl

/-- Evaluation of the loop body when the index is in bounds. -/
theorem body_eq_ok_cont (prices : Slice Std.I64) (n : Std.Usize) (m1 m2 : Std.I64)
    (i : Std.Usize) (hlt : i < n) (hbound : i.val < prices.val.length)
    (hcb : Std.UScalar.check_bounds Std.UScalarTy.Usize (i.val + 1) = true) :
    buy_choco_loop.body prices n m1 m2 i =
      ok (cont ((stepFn (m1, m2) (prices.val[i.val]!)).1,
        (stepFn (m1, m2) (prices.val[i.val]!)).2,
        Std.UScalar.ofNatCore (i.val + 1)
          (Aeneas.Std.UScalar.check_bounds_imp_inBounds hcb))) := by
  unfold buy_choco_loop.body
  rw [if_pos hlt]
  have hidx : Slice.index_usize prices i = Result.ok (prices.val[i.val]!) :=
    index_usize_eq_ok prices i hbound
  rw [hidx, hadd_one_eq i hcb]
  simp only [Std.pure_bind, stepFn]
  by_cases hp : prices.val[i.val]! < m1
  · simp only [if_pos hp, Std.pure_bind]
    rfl
  · by_cases hp2 : prices.val[i.val]! < m2
    · simp only [if_neg hp, if_pos hp2, Std.pure_bind]
      rfl
    · simp only [if_neg hp, if_neg hp2, Std.pure_bind]
      rfl

/-- Folding one step of `twoSmAux` on a cons. -/
theorem twoSmAux_cons (acc : Std.I64 × Std.I64) (x : Std.I64) (xs : List Std.I64) :
    twoSmAux acc (x :: xs) = twoSmAux (stepFn acc x) xs := by
  unfold twoSmAux
  rfl

/-- Dropping `i` elements equals the element at `i` consed onto the drop of `i+1`. -/
theorem drop_getElem!_cons {α : Type*} [Inhabited α] (l : List α) (i : ℕ)
    (h : i < l.length) :
    l.drop i = l[i]! :: l.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h]
  congr 1
  exact (List.getElem!_of_getElem? (List.getElem?_eq_getElem h)).symm

/-- A `Usize` value is strictly less than `2 ^ numBits`. -/
theorem uscalar_val_lt_two_pow (i : Std.Usize) :
    i.val < 2 ^ Std.UScalarTy.Usize.numBits := UScalar.hmax i

/-- The loop computes `twoSmAux` over the suffix of the price list starting at `i`,
provided the length of the list stays below the address space so that index
increments never wrap. -/
theorem loop_eq_twoSmAux_aux (prices : Slice Std.I64)
    (hN : (Slice.len prices).val + 1 < 2 ^ Std.UScalarTy.Usize.numBits) :
    ∀ (gap : ℕ) (m1 m2 : Std.I64) (i : Std.Usize),
      (Slice.len prices).val - i.val = gap →
      buy_choco_loop prices m1 m2 (Slice.len prices) i =
        ok (twoSmAux (m1, m2) (prices.val.drop i.val)) := by
  -- strong induction on the gap between the length and the index
  intro gap
  induction gap using Nat.strong_induction_on with
  | _ gap IH =>
    intro m1 m2 i hgap
    set n := (Slice.len prices).val with hndef
    unfold buy_choco_loop
    rw [loop.eq_def]
    have hlen_eq : prices.val.length = n := rfl
    by_cases hlt : i.val < n
    · -- in bounds: step
      have hbound : i.val < prices.val.length := by rw [hlen_eq]; exact hlt
      -- the index increment is in range
      have hcb : Std.UScalar.check_bounds Std.UScalarTy.Usize (i.val + 1) = true := by
        unfold Std.UScalar.check_bounds
        simp only [show (Std.UScalarTy.Usize.numBits) =
          System.Platform.numBits from rfl]
        have hmax := uscalar_val_lt_two_pow i
        have hge : 1 ≤ System.Platform.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> omega
        have hN' : n + 1 < 2 ^ System.Platform.numBits := hN
        have : i.val + 1 < 2 ^ System.Platform.numBits := by
          calc i.val + 1 ≤ n := by omega
            _ ≤ n + 1 := by omega
            _ < 2 ^ System.Platform.numBits := hN'
        simpa using this
      have hlt' : i < (Slice.len prices) := by
        show i.val < (Slice.len prices).val; rw [← hndef]; exact hlt
      dsimp only
      rw [body_eq_ok_cont prices (Slice.len prices) m1 m2 i hlt' hbound hcb]
      -- the next index
      set i1 : Std.Usize := Std.UScalar.ofNatCore (i.val + 1)
        (Aeneas.Std.UScalar.check_bounds_imp_inBounds hcb) with hi1def
      have hi1val : i1.val = i.val + 1 := val_add_one i hcb
      -- recurse
      have hgap' : n - i1.val < gap := by omega
      have IHapp := IH (n - i1.val) hgap' (stepFn (m1, m2) (prices.val[i.val]!)).1
        (stepFn (m1, m2) (prices.val[i.val]!)).2 i1 rfl
      simp only [Std.pure_bind]
      -- rewrite the drop
      have hd : prices.val.drop i.val =
          prices.val[i.val]! :: prices.val.drop (i.val + 1) :=
        drop_getElem!_cons prices.val i.val hbound
      have hi1drop : prices.val.drop i1.val = prices.val.drop (i.val + 1) := by rw [hi1val]
      show buy_choco_loop prices (stepFn (m1, m2) (prices.val[i.val]!)).1
        (stepFn (m1, m2) (prices.val[i.val]!)).2 (Slice.len prices) i1 = _
      rw [IHapp, hi1drop, hd, twoSmAux_cons]
    · -- out of bounds: loop terminates
      have hge : n ≤ i.val := by omega
      have hlen : prices.val.length ≤ i.val := by rw [hlen_eq]; exact hge
      have hdrop : prices.val.drop i.val = [] := by
        apply List.drop_eq_nil_of_le
        exact hlen
      rw [hdrop]
      have hnot : ¬ (i < (Slice.len prices)) := by
        show ¬ (i.val < (Slice.len prices).val)
        rw [← hndef]; omega
      unfold buy_choco_loop.body
      dsimp only
      rw [if_neg hnot]
      simp only [Std.pure_bind]
      rfl

theorem loop_eq_twoSmAux (prices : Slice Std.I64) (m1 m2 : Std.I64) (i : Std.Usize)
    (hN : (Slice.len prices).val + 1 < 2 ^ Std.UScalarTy.Usize.numBits) :
    buy_choco_loop prices m1 m2 (Slice.len prices) i =
      ok (twoSmAux (m1, m2) (prices.val.drop i.val)) :=
  loop_eq_twoSmAux_aux prices hN ((Slice.len prices).val - i.val) m1 m2 i rfl

end Aegis.BuyChoco.SpecHelpers

end -- Aegis.BuyChoco.SpecHelpers

/-!
# Specifications of `Aegis.BuyChoco.buy_choco`

LeetCode problem `buy-two-chocolates`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.BuyChoco

  def vals (prices : Slice Std.I64) : List ℤ := prices.val.map (fun p => p.val)

  def getVal (prices : Slice Std.I64) (i : ℕ) : ℤ := (vals prices)[i]!

  def pairSums : List ℤ → List ℤ
    | [] => []
    | x :: xs => xs.map (fun y => x + y) ++ pairSums xs

  def pairSumMin (l : List ℤ) : ℤ :=
    match pairSums l with
    | [] => 0
    | x :: xs => xs.foldr min x

  def IsReordering (l l' : List ℤ) : Prop := l.Perm l'

  /-- Let n = len(prices), and let s be the minimum of prices[i] + prices[j] over all integer pairs (i, j) with 0 <= i < j < n. The function returns a result r and r = (if s <= money then money - s else money).
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_1 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ) (s : ℤ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (hs : s = pairSumMin (vals prices)) :
      ∃ r : Std.I64, Aegis.BuyChoco.buy_choco prices money = ok r ∧
        r.val = if s ≤ money.val then money.val - s else money.val := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ) (s : ℤ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (hs : s = pairSumMin (vals prices)), ∃ r : Std.I64, Aegis.BuyChoco.buy_choco prices money = ok r ∧
          r.val = if s ≤ money.val then money.val - s else money.val) := by
    sorry

  /-- For every input satisfying the preconditions, the function returns a result r; it does not fail due to overflow, out-of-bounds access, panic, or any other reason.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_2 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100) :
      ∃ r : Std.I64, Aegis.BuyChoco.buy_choco prices money = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100), ∃ r : Std.I64, Aegis.BuyChoco.buy_choco prices money = ok r) := by
    sorry

  /-- Whenever the function returns a result r, 0 <= r <= money.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_3 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r) :
      0 ≤ r.val ∧ r.val ≤ money.val := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r), 0 ≤ r.val ∧ r.val ≤ money.val) := by
    sorry

  /-- Whenever the function returns a result r and there exist indices i, j with 0 <= i < j < n and prices[i] + prices[j] <= money, then 0 <= r <= money - 2, and in particular r < money.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_4 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
      (hpair : ∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j ≤ money.val) :
      0 ≤ r.val ∧ r.val ≤ money.val - 2 ∧ r.val < money.val := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
        (hpair : ∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j ≤ money.val), 0 ≤ r.val ∧ r.val ≤ money.val - 2 ∧ r.val < money.val) := by
    sorry

  /-- Whenever the function returns a result r, the equality r = money holds if and only if for every pair of indices i, j with 0 <= i < j < n, prices[i] + prices[j] > money.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_5 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r) :
      (r.val = money.val ↔
        ∀ i j, i < j → j < n → money.val < getVal prices i + getVal prices j) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r), (r.val = money.val ↔
          ∀ i j, i < j → j < n → money.val < getVal prices i + getVal prices j)) := by
    sorry

  /-- Whenever the function returns a result r with r < money, there exist indices i, j with 0 <= i < j < n such that prices[i] + prices[j] = money - r.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_6 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
      (hlt : r.val < money.val) :
      ∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j = money.val - r.val := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
        (hlt : r.val < money.val), ∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j = money.val - r.val) := by
    sorry

  /-- Whenever the function returns a result r, every pair of indices i, j with 0 <= i < j < n satisfies prices[i] + prices[j] >= money - r.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_7 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r) :
      ∀ i j, i < j → j < n → money.val - r.val ≤ getVal prices i + getVal prices j := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r), ∀ i j, i < j → j < n → money.val - r.val ≤ getVal prices i + getVal prices j) := by
    sorry

  /-- Whenever the function returns a result r, r = 0 if and only if there exist indices i, j with 0 <= i < j < n such that prices[i] + prices[j] = money, and for every pair of indices a, b with 0 <= a < b < n, prices[a] + prices[b] >= money.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_8 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r) :
      (r.val = 0 ↔
        (∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j = money.val) ∧
          (∀ a b, a < b → b < n → money.val ≤ getVal prices a + getVal prices b)) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r), (r.val = 0 ↔
          (∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j = money.val) ∧
            (∀ a b, a < b → b < n → money.val ≤ getVal prices a + getVal prices b))) := by
    sorry

  /-- Whenever the function returns r on (prices, money) and returns r' on (prices', money), r = r'.
    Preconditions: prices and prices' are slices of 64-bit integers of the same length n with 2 <= n <= 50; every entry of prices and of prices' is between 1 and 100; prices' is a reordering (permutation) of the entries of prices; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_9 (prices prices' : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hlen' : n = prices'.val.length)
      (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hbound' : ∀ i, i < n → 1 ≤ getVal prices' i ∧ getVal prices' i ≤ 100)
      (hperm : IsReordering (vals prices) (vals prices'))
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (r r' : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
      (hr' : Aegis.BuyChoco.buy_choco prices' money = ok r') :
      r.val = r'.val := by
    -- address space is large enough
    have hNprices : (Slice.len prices).val + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
      have hlen : (Slice.len prices).val = n := hlen.symm
      simp only [show (Std.UScalarTy.Usize.numBits) = System.Platform.numBits from rfl]
      have hge : 6 ≤ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> omega
      have h64 : (64 : ℕ) ≤ 2 ^ System.Platform.numBits := by
        calc (64 : ℕ) = 2 ^ 6 := by norm_num
          _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hge
      rw [hlen]; omega
    have hNprices' : (Slice.len prices').val + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
      have hlen : (Slice.len prices').val = n := hlen'.symm
      simp only [show (Std.UScalarTy.Usize.numBits) = System.Platform.numBits from rfl]
      have hge : 6 ≤ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> omega
      have h64 : (64 : ℕ) ≤ 2 ^ System.Platform.numBits := by
        calc (64 : ℕ) = 2 ^ 6 := by norm_num
          _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hge
      rw [hlen]; omega
    -- the price lists are permutations of each other
    have hperm' : prices.val.Perm prices'.val := by
      have h := hperm
      unfold vals IsReordering at h
      exact (List.map_perm_map_iff (f := fun p : Std.I64 => p.val)
        (fun a b => IScalar.val_eq_imp _ _)).mp h
    -- evaluate buy_choco on both slices via the loop lemma
    unfold Aegis.BuyChoco.buy_choco at hr hr'
    dsimp only at hr hr'
    rw [Aegis.BuyChoco.SpecHelpers.loop_eq_twoSmAux prices (101#i64) (101#i64) (0#usize)
      hNprices] at hr
    rw [Aegis.BuyChoco.SpecHelpers.loop_eq_twoSmAux prices' (101#i64) (101#i64) (0#usize)
      hNprices'] at hr'
    have hd0 : prices.val.drop (0#usize).val = prices.val := by simp
    have hd0' : prices'.val.drop (0#usize).val = prices'.val := by simp
    rw [hd0] at hr
    rw [hd0'] at hr'
    simp only [Std.pure_bind] at hr hr'
    -- both results are determined by the same twoSmAux value
    rw [Aegis.BuyChoco.SpecHelpers.twoSmAux_perm hperm' ((101#i64), (101#i64))] at hr
    have hor : (ok r : Result Std.I64) = ok r' := hr.symm.trans hr'
    exact congrArg (fun x : Std.I64 => x.val) (Result.ok_injective hor)

  theorem spec_9_neg :
      ¬ (∀ (prices prices' : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hlen' : n = prices'.val.length)
        (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hbound' : ∀ i, i < n → 1 ≤ getVal prices' i ∧ getVal prices' i ≤ 100)
        (hperm : IsReordering (vals prices) (vals prices'))
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (r r' : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
        (hr' : Aegis.BuyChoco.buy_choco prices' money = ok r'), r.val = r'.val) := by
    sorry

  /-- Whenever the function returns r on (prices, money) and returns r' on (prices', money), r' <= r.
    Preconditions: prices and prices' are slices of 64-bit integers of the same length n with 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100 and 1 <= prices'[i] <= 100; for every i with 0 <= i < n, prices'[i] >= prices[i]; money is a 64-bit integer with 1 <= money <= 100; each of prices and prices' has at least one pair of distinct indices whose sum is at most money. -/
  theorem spec_10 (prices prices' : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hlen' : n = prices'.val.length)
      (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hbound' : ∀ i, i < n → 1 ≤ getVal prices' i ∧ getVal prices' i ≤ 100)
      (hmono : ∀ i, i < n → getVal prices i ≤ getVal prices' i)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (hpair : ∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j ≤ money.val)
      (hpair' : ∃ i j, i < j ∧ j < n ∧ getVal prices' i + getVal prices' j ≤ money.val)
      (r r' : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
      (hr' : Aegis.BuyChoco.buy_choco prices' money = ok r') :
      r'.val ≤ r.val := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (prices prices' : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hlen' : n = prices'.val.length)
        (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hbound' : ∀ i, i < n → 1 ≤ getVal prices' i ∧ getVal prices' i ≤ 100)
        (hmono : ∀ i, i < n → getVal prices i ≤ getVal prices' i)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (hpair : ∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j ≤ money.val)
        (hpair' : ∃ i j, i < j ∧ j < n ∧ getVal prices' i + getVal prices' j ≤ money.val)
        (r r' : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
        (hr' : Aegis.BuyChoco.buy_choco prices' money = ok r'), r'.val ≤ r.val) := by
    sorry

  /-- Let s be the minimum of prices[i] + prices[j] over all 0 <= i < j < n. If s <= money1, and the function returns r1 on (prices, money1) and r2 on (prices, money2), then r2 = r1 + d.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money1 and money2 are 64-bit integers with 1 <= money1 <= money2 <= 100, and d = money2 - money1. -/
  theorem spec_11 (prices : Slice Std.I64) (money1 money2 : Std.I64) (n : ℕ) (d : ℤ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money1.val) (hmoney12 : money1.val ≤ money2.val)
      (hmoney2 : money2.val ≤ 100)
      (hd : d = money2.val - money1.val)
      (s : ℤ) (hs : s = pairSumMin (vals prices)) (hsm : s ≤ money1.val)
      (r1 r2 : Std.I64) (hr1 : Aegis.BuyChoco.buy_choco prices money1 = ok r1)
      (hr2 : Aegis.BuyChoco.buy_choco prices money2 = ok r2) :
      r2.val = r1.val + d := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (prices : Slice Std.I64) (money1 money2 : Std.I64) (n : ℕ) (d : ℤ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money1.val) (hmoney12 : money1.val ≤ money2.val)
        (hmoney2 : money2.val ≤ 100)
        (hd : d = money2.val - money1.val)
        (s : ℤ) (hs : s = pairSumMin (vals prices)) (hsm : s ≤ money1.val)
        (r1 r2 : Std.I64) (hr1 : Aegis.BuyChoco.buy_choco prices money1 = ok r1)
        (hr2 : Aegis.BuyChoco.buy_choco prices money2 = ok r2), r2.val = r1.val + d) := by
    sorry

  end AegisSpec.BuyChoco
