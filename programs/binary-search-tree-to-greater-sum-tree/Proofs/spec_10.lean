import Aegis.BstToGst.Code.Funs

/-
Proof of `spec_10` (binary-search-tree-to-greater-sum-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.BstToGst.bst_to_gst`

LeetCode problem `binary-search-tree-to-greater-sum-tree`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.BstToGst


open Aegis.BstToGst

inductive Move where

  | left : Move

  | right : Move
  deriving DecidableEq, Repr

def getAt : Tree → List Move → Tree
  | t, [] => t
  | Tree.Null, _ :: _ => Tree.Null
  | Tree.Node _ l _, Move.left :: p => getAt l p
  | Tree.Node _ _ r, Move.right :: p => getAt r p

def keyAt (t : Tree) (p : List Move) : Option Int :=
  match getAt t p with
  | Tree.Null => none
  | Tree.Node v _ _ => some v.val

def nodeKeys : Tree → List Int
  | Tree.Null => []
  | Tree.Node v l r => nodeKeys l ++ v.val :: nodeKeys r

def nodeCount : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => nodeCount l + 1 + nodeCount r

def IsBST : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r =>
    (∀ w ∈ nodeKeys l, w < v.val) ∧
      (∀ w ∈ nodeKeys r, v.val < w) ∧
        IsBST l ∧ IsBST r

def Occurs (t : Tree) (v : Int) : Prop := v ∈ nodeKeys t

def IsMaxKey (t : Tree) (v : Int) : Prop := ∀ w ∈ nodeKeys t, w ≤ v

def totalSum (t : Tree) : Int := (nodeKeys t).sum

def sumGreater (t : Tree) (v : Int) : Int :=
  ((nodeKeys t).filter (fun w => decide (v < w))).sum

def sumBetween (t : Tree) (lo hi : Int) : Int :=
  ((nodeKeys t).filter (fun w => decide (lo ≤ w ∧ w < hi))).sum

/-- The function returns a result r (it does not fail). For every finite path p of left/right moves from the root (the empty path denotes the root), the node at p in r is Null if and only if the node at p in root is Null. Moreover, for every non-null node u of root, if v is the key of u and p is the path of u, then the node at p in r is non-null and has key v + G(v), where G(v) is the sum of all keys w occurring in root with w > v (and G(v) = 0 if no such key exists).
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_1 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      (∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null) ∧
        (∀ (p : List Move) (v : Int), keyAt root p = some v →
          keyAt r p = some (v + sumGreater root v)) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      (∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null) ∧
        (∀ (p : List Move) (v : Int), keyAt root p = some v →
          keyAt r p = some (v + sumGreater root v))) := by
  sorry

/-- For every input satisfying the preconditions, the function returns a result r (an Ok value, not a failure); in particular there is no panic, out-of-bounds access, or 64-bit overflow.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_2 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r) := by
  sorry

/-- The function returns a result r such that for every finite path p of left/right moves from the root, the node at p in r is Null exactly when the node at p in root is Null (so r has the same pattern of present and absent children as root).
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_3 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null) := by
  sorry

/-- The function returns a result r such that for every non-null node u of root, if v is the key of u and u' is the node of r at the same path, then the key of u' is v + sum{ w | w is a key of some node of root and w > v } (the sum is 0 if no key is greater than v).
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_4 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        keyAt r p = some (v + sumGreater root v) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        keyAt r p = some (v + sumGreater root v)) := by
  sorry

/-- Let S be the sum of all keys of non-null nodes of root. The function returns a result r such that every key y of a non-null node of r satisfies 0 <= y <= S.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_5 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ y ∈ nodeKeys r, 0 ≤ y ∧ y ≤ totalSum root := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ y ∈ nodeKeys r, 0 ≤ y ∧ y ≤ totalSum root) := by
  sorry

/-- The function returns a result r such that for every non-null node u of root with key v, the key of the node at the same path in r is at least v.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_6 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        ∃ y : Int, keyAt r p = some y ∧ v ≤ y := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        ∃ y : Int, keyAt r p = some y ∧ v ≤ y) := by
  sorry

/-- The function returns a result r such that for every non-null node u of root whose key v is not the maximum key among all keys in root, the key of the node at the same path in r is strictly greater than v.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_7 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v → ¬ IsMaxKey root v →
        ∃ y : Int, keyAt r p = some y ∧ v < y := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v → ¬ IsMaxKey root v →
        ∃ y : Int, keyAt r p = some y ∧ v < y) := by
  sorry

/-- Let k_0, k_1, ..., k_{n-1} be the keys of the non-null nodes of root in in-order (left subtree, then node, then right subtree). Let y_0, y_1, ..., y_{n-1} be the keys of the non-null nodes of r in the same in-order. Then for every i with 0 <= i < n-1, y_i >= y_{i+1}.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_8 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (i : Nat) (a b : Int), (nodeKeys r)[i]? = some a →
        (nodeKeys r)[i + 1]? = some b → a ≥ b := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (i : Nat) (a b : Int), (nodeKeys r)[i]? = some a →
        (nodeKeys r)[i + 1]? = some b → a ≥ b) := by
  sorry

/-- The function returns a result r such that for any two non-null nodes u and u' of root with keys a < b, if y and y' are the keys of the nodes at their same paths in r, then y - y' = sum{ w | w is a key of some node of root and a <= w < b }.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_9 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p p' : List Move) (a b y y' : Int), keyAt root p = some a →
        keyAt root p' = some b → a < b → keyAt r p = some y → keyAt r p' = some y' →
          y - y' = sumBetween root a b := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p p' : List Move) (a b y y' : Int), keyAt root p = some a →
        keyAt root p' = some b → a < b → keyAt r p = some y → keyAt r p' = some y' →
          y - y' = sumBetween root a b) := by
  sorry

section BstToGstHelpers

open Aegis.BstToGst

open Aeneas.Std Result in
/-- Scalar addition on `Std.I64` of two in-range values reduces to `ok` of the
integer sum. -/
theorem i64_add {x y : Std.I64} (h : -2 ^ 63 ≤ (x.val : ℤ) + (y.val : ℤ) ∧
    (x.val : ℤ) + (y.val : ℤ) < 2 ^ 63) :
    x + y = ok (IScalar.ofIntCore ((x.val : ℤ) + (y.val : ℤ)) (by
      have hbits : (IScalarTy.I64).numBits = 64 := by decide
      simp only [hbits]; constructor <;> omega)) := by
  show IScalar.tryMk IScalarTy.I64 ((x.val : ℤ) + (y.val : ℤ)) = _
  show ofOption (IScalar.tryMkOpt IScalarTy.I64 ((x.val : ℤ) + (y.val : ℤ)))
      Error.integerOverflow = _
  have hbits : (IScalarTy.I64).numBits = 64 := by decide
  show ofOption (if decide (-2 ^ ((IScalarTy.I64).numBits - 1) ≤
      ((x.val : ℤ) + (y.val : ℤ)) ∧
      ((x.val : ℤ) + (y.val : ℤ)) < 2 ^ ((IScalarTy.I64).numBits - 1)) then
        some (IScalar.ofIntCore ((x.val : ℤ) + (y.val : ℤ)) (by
          simp only [hbits]; constructor <;> omega)) else none) Error.integerOverflow = _
  simp only [hbits]
  rw [if_pos (by simpa using h)]
  rfl

/-- The value of `ofIntCore n _` is `n`. -/
theorem i64_ofIntCore_val (n : ℤ)
    (h : -2 ^ ((IScalarTy.I64).numBits - 1) ≤ n ∧ n < 2 ^ ((IScalarTy.I64).numBits - 1)) :
    (IScalar.ofIntCore n h).val = n :=
  IScalar.ofInt_val_eq h

/-- Small integers (in `[-100000, 100000]`) lie in the `Std.I64` range. -/
theorem i64_small_bounds {n : ℤ} (h1 : -100000 ≤ n) (h2 : n ≤ 100000) :
    -2 ^ ((IScalarTy.I64).numBits - 1) ≤ n ∧ n < 2 ^ ((IScalarTy.I64).numBits - 1) := by
  have hbits : (IScalarTy.I64).numBits = 64 := by decide
  simp only [hbits]; constructor <;> norm_num <;> omega

/-- Any integer in `[-2^63, 2^63]` lies in the `Std.I64` range. -/
theorem i64_full_bounds {n : ℤ} (h1 : -(2 ^ 63) ≤ n) (h2 : n < 2 ^ 63) :
    -2 ^ ((IScalarTy.I64).numBits - 1) ≤ n ∧ n < 2 ^ ((IScalarTy.I64).numBits - 1) := by
  have hbits : (IScalarTy.I64).numBits = 64 := by decide
  have e : (2:ℤ) ^ ((IScalarTy.I64).numBits - 1) = 2 ^ 63 := by
    rw [hbits]
  rw [e]; exact ⟨h1, h2⟩



/-- `build` adds the sum of all keys of `t` to the accumulator, and returns
an output tree.  We track the accumulator value and keep it in the safe range. -/
theorem build_acc_out (t : Tree) (acc : Std.I64)
    (hlo : 0 ≤ acc.val) (hhi : acc.val + (nodeKeys t).sum ≤ 100000)
    (hrange : ∀ k ∈ nodeKeys t, 0 ≤ k ∧ k ≤ 100) :
    ∃ t' acc' : _, build t acc = ok (t', acc') ∧
      acc'.val = acc.val + (nodeKeys t).sum ∧
      0 ≤ acc'.val ∧ acc'.val ≤ 100000 := by
  induction t generalizing acc with
  | Null =>
    refine ⟨Tree.Null, acc, ?_, ?_, hlo, ?_⟩
    · show build Tree.Null acc = ok (Tree.Null, acc)
      simp only [build]
    · simp [nodeKeys]
    · simp [nodeKeys] at hhi ⊢; exact hhi
  | Node v l r ihl ihr =>
    have hsum_split : (nodeKeys (Tree.Node v l r)).sum
        = (nodeKeys l).sum + v.val + (nodeKeys r).sum := by
      simp [nodeKeys, List.sum_append]; ring
    -- key ranges for subtrees
    have hrl : ∀ k ∈ nodeKeys l, 0 ≤ k ∧ k ≤ 100 := by
      intro k hk; exact hrange k (by simp [nodeKeys, hk])
    have hrr : ∀ k ∈ nodeKeys r, 0 ≤ k ∧ k ≤ 100 := by
      intro k hk; exact hrange k (by simp [nodeKeys, hk])
    have hl_nonneg : 0 ≤ (nodeKeys l).sum := by
      apply List.sum_nonneg; intro x hx; exact (hrl x hx).1
    have hv_nonneg : 0 ≤ v.val := (hrange v.val (by simp [nodeKeys])).1
    have hr_nonneg : 0 ≤ (nodeKeys r).sum := by
      apply List.sum_nonneg; intro x hx; exact (hrr x hx).1
    -- bounds for right subtree application
    have hr_lo : 0 ≤ acc.val := hlo
    have hr_hi : acc.val + (nodeKeys r).sum ≤ 100000 := by
      have hle : acc.val + (nodeKeys r).sum ≤ acc.val + (nodeKeys (Tree.Node v l r)).sum := by
        rw [hsum_split]; omega
      omega
    obtain ⟨nr, acc1, heq1, hval1, _, _⟩ := ihr acc hr_lo hr_hi hrr
    -- acc2 = acc1 + v via i64_add
    have ha1_range : 0 ≤ acc1.val ∧ acc1.val ≤ 100000 := by
      rw [hval1]; constructor <;> omega
    have hv_nonneg : 0 ≤ v.val := (hrange v.val (by simp [nodeKeys])).1
    have hv_hi : v.val ≤ 100 := (hrange v.val (by simp [nodeKeys])).2
    have hbig : (100100 : ℤ) < 2 ^ 63 := by norm_num
    set c : Std.I64 := IScalar.ofIntCore (acc1.val + v.val) (i64_full_bounds
        (by omega) (by omega)) with hc_def
    have hc_val : c.val = acc1.val + v.val := i64_ofIntCore_val _ _
    have hadd : acc1 + v = ok c := i64_add (by
        constructor
        · omega
        · omega)
    -- recurse into left subtree with accumulator c
    have hc_lo : 0 ≤ c.val := by rw [hc_val]; omega
    have hc_hi : c.val + (nodeKeys l).sum ≤ 100000 := by
      rw [hc_val, hval1]
      have : (nodeKeys (Tree.Node v l r)).sum = (nodeKeys l).sum + v.val + (nodeKeys r).sum :=
        hsum_split
      omega
    obtain ⟨nl, acc3, heq3, hval3, _, _⟩ := ihl c hc_lo hc_hi hrl
    -- assemble the reduction of build on the node
    refine ⟨Tree.Node c nl nr, acc3, ?_, ?_, ?_, ?_⟩
    · show build (Tree.Node v l r) acc = ok (Tree.Node c nl nr, acc3)
      have e1 : build (Tree.Node v l r) acc =
          ((acc1 + v) >>= fun q =>
            (build l q) >>= fun q2 =>
              ok (Tree.Node q q2.1 nr, q2.2)) := by
        rw [build.eq_2, heq1]
        exact bind_tc_ok (nr, acc1) (fun p => match p with
          | (new_right, acc1) => (acc1 + v) >>= fun q =>
              (build l q) >>= fun q2 =>
                ok (Tree.Node q q2.1 new_right, q2.2))
      rw [e1, hadd]
      have e2 : ((ok c : Result Std.I64) >>= fun q =>
            (build l q) >>= fun q2 => ok (Tree.Node q q2.1 nr, q2.2)) =
          (build l c) >>= fun q2 => ok (Tree.Node c q2.1 nr, q2.2) :=
        bind_tc_ok c (fun q => (build l q) >>= fun q2 =>
              ok (Tree.Node q q2.1 nr, q2.2))
      rw [e2, heq3]
      exact bind_tc_ok (nl, acc3) (fun q2 => ok (Tree.Node c q2.1 nr, q2.2))
    · -- acc3.val = acc.val + sum
      rw [hval3, hc_val, hval1, hsum_split]; ring
    · rw [hval3, hc_val]; omega
    · rw [hval3, hc_val, hval1]; omega

/-- Splitting the "sum of keys greater than `a`" over the key list of a node. -/
theorem filter_sum_node_split (V : Std.I64) (l r : Tree) (a : Int) :
    ((nodeKeys (Tree.Node V l r)).filter (fun w => decide (a < w))).sum
      = ((nodeKeys l).filter (fun w => decide (a < w))).sum
        + (if a < V.val then V.val else 0)
        + ((nodeKeys r).filter (fun w => decide (a < w))).sum := by
  have hnk : nodeKeys (Tree.Node V l r) = nodeKeys l ++ V.val :: nodeKeys r := rfl
  rw [hnk, List.filter_append, List.sum_append]
  have hcons : ((V.val :: nodeKeys r).filter (fun w => decide (a < w))).sum
      = (if a < V.val then V.val else 0) + ((nodeKeys r).filter (fun w => decide (a < w))).sum := by
    rw [List.filter_cons]
    by_cases h : a < V.val <;> simp [h]
  rw [hcons]; ring

/-- Structural reduction of `build` on a node, tracking the returned
accumulator and output tree (no range assumptions). -/
theorem build_node_reduce (key : Std.I64) (l r : Tree) (acc : Std.I64)
    (nr nl : Tree) (acc1 c acc3 : Std.I64)
    (hadd : acc1 + key = ok c)
    (heqR : build r acc = ok (nr, acc1))
    (heqL : build l c = ok (nl, acc3)) :
    build (Tree.Node key l r) acc
      = ok (Tree.Node c nl nr, acc3) := by
  have e1 : build (Tree.Node key l r) acc =
      ((acc1 + key) >>= fun q =>
        (build l q) >>= fun q2 =>
          ok (Tree.Node q q2.1 nr, q2.2)) := by
    rw [build.eq_2, heqR]
    exact bind_tc_ok (nr, acc1) (fun p => match p with
      | (new_right, acc1) => (acc1 + key) >>= fun q =>
          (build l q) >>= fun q2 =>
            ok (Tree.Node q q2.1 new_right, q2.2))
  rw [e1, hadd]
  rw [bind_tc_ok c (fun q => (build l q) >>= fun q2 =>
        ok (Tree.Node q q2.1 nr, q2.2)), heqL]
  exact bind_tc_ok (nl, acc3) (fun q2 => ok (Tree.Node c q2.1 nr, q2.2))

/-- Key membership: if the node at path `p` in `t` is `Node v l r`, then
`v.val` is a key of `t`. -/
theorem key_mem_of_getAt (t : Tree) (p : List Move) (v : Std.I64) (l r : Tree)
    (hget : getAt t p = Tree.Node v l r) : v.val ∈ nodeKeys t := by
  induction t generalizing p with
  | Null => cases p <;> simp [getAt] at hget
  | Node V l r ihl ihr =>
    cases p with
    | nil =>
      simp only [getAt] at hget
      have hVv : V = v := by
        injection hget with h
      subst hVv
      simp [nodeKeys]
    | cons hd tl =>
      cases hd with
      | left =>
        have := ihl tl hget
        simp only [nodeKeys, List.mem_append]; left; exact this
      | right =>
        have := ihr tl hget
        simp only [nodeKeys, List.mem_append]; right; exact List.mem_cons_of_mem _ this

/-- Key transformation: the node at path `p` in the output tree of `build t
acc` has key `acc + v + (sum of keys in t greater than v)`, where `v` is the
key of the node at path `p` in `t`. -/
theorem build_key_at (t : Tree) (acc : Std.I64) (hbst : IsBST t)
    (hlo : 0 ≤ acc.val) (hhi : acc.val + (nodeKeys t).sum ≤ 100000)
    (hrange : ∀ k ∈ nodeKeys t, 0 ≤ k ∧ k ≤ 100) :
    ∀ (p : List Move) (t' acc' : _) (_ : build t acc = ok (t', acc')) (v : Std.I64)
      (l r : Tree), getAt t p = Tree.Node v l r →
      ∃ W : Std.I64, keyAt t' p = some W.val ∧
        W.val = acc.val + v.val + ((nodeKeys t).filter (fun w => decide (v.val < w))).sum := by
  induction t generalizing acc with
  | Null =>
    intro p t' acc' hyp v l r hget
    cases p with
    | nil => exact absurd hget (by simp [getAt])
    | cons hd tl => exact absurd hget (by simp [getAt])
  | Node V l r ihl ihr =>
    obtain ⟨hLlt, hRgt, hbstl, hbr⟩ := hbst
    have hsum_split : (nodeKeys (Tree.Node V l r)).sum
        = (nodeKeys l).sum + V.val + (nodeKeys r).sum := by
      simp [nodeKeys, List.sum_append]; ring
    have hrl : ∀ k ∈ nodeKeys l, 0 ≤ k ∧ k ≤ 100 := by
      intro k hk; exact hrange k (by simp [nodeKeys, hk])
    have hrr : ∀ k ∈ nodeKeys r, 0 ≤ k ∧ k ≤ 100 := by
      intro k hk; exact hrange k (by simp [nodeKeys, hk])
    have hl_nonneg : 0 ≤ (nodeKeys l).sum := by
      apply List.sum_nonneg; intro x hx; exact (hrl x hx).1
    have hv_nonneg : 0 ≤ V.val := (hrange V.val (by simp [nodeKeys])).1
    have hr_nonneg : 0 ≤ (nodeKeys r).sum := by
      apply List.sum_nonneg; intro x hx; exact (hrr x hx).1
    -- bounds for right subtree
    have hr_lo : 0 ≤ acc.val := hlo
    have hr_hi : acc.val + (nodeKeys r).sum ≤ 100000 := by
      have : acc.val + (nodeKeys r).sum ≤ acc.val + (nodeKeys (Tree.Node V l r)).sum := by
        rw [hsum_split]; omega
      omega
    obtain ⟨nr, acc1, heqR, hval1, _, _⟩ := build_acc_out r acc hr_lo hr_hi hrr
    -- acc1 + V as the accumulator fed to the left subtree
    have hv_hi : V.val ≤ 100 := (hrange V.val (by simp [nodeKeys])).2
    set c : Std.I64 := IScalar.ofIntCore (acc1.val + V.val) (i64_full_bounds
        (by omega) (by omega)) with hc_def
    have hc_val : c.val = acc1.val + V.val := i64_ofIntCore_val _ _
    have hadd : acc1 + V = ok c := i64_add (by
        constructor
        · omega
        · omega)
    have hc_lo : 0 ≤ c.val := by rw [hc_val]; omega
    have hc_hi : c.val + (nodeKeys l).sum ≤ 100000 := by
      rw [hc_val, hval1]
      have hhi' : acc.val + ((nodeKeys l).sum + V.val + (nodeKeys r).sum) ≤ 100000 := by
        rw [← hsum_split]; exact hhi
      omega
    obtain ⟨nl, acc3, heqL, hval3, _, _⟩ := build_acc_out l c hc_lo hc_hi hrl
    -- the full node reduction
    have hred : build (Tree.Node V l r) acc = ok (Tree.Node c nl nr, acc3) :=
      build_node_reduce V l r acc nr nl acc1 c acc3 hadd heqR heqL
    intro p t' acc' hyp v l₀ r₀ hget
    rw [hred] at hyp
    -- now hyp : ok (Node c nl nr, acc3) = ok (t', acc')
    have hprod : (Tree.Node c nl nr, acc3) = (t', acc') := Result.ok.injEq.mp hyp
    have ht' : t' = Tree.Node c nl nr := (Prod.mk.injEq .. |>.mp hprod).1.symm
    have ha' : acc' = acc3 := (Prod.mk.injEq .. |>.mp hprod).2.symm
    subst ht'
    subst acc'
    -- key at the output node
    cases p with
    | nil =>
      -- root: getAt (Node V l r) [] = Node V l r, so v = V, l, r
      simp only [getAt] at hget
      obtain ⟨hv, hl, hr⟩ := Tree.Node.injEq .. ▸ hget
      subst hl; subst hr
      -- v.val = V.val
      have hvV : v.val = V.val := by rw [hv]
      refine ⟨c, ?_, ?_⟩
      · simp only [keyAt, getAt]
      · -- c.val = acc.val + v.val + filter-sum_t(v<w)
        have hLzero : ((nodeKeys l).filter (fun w => decide (v.val < w))).sum = 0 := by
          have heq : (nodeKeys l).filter (fun w => decide (v.val < w)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro w hw
            have := hLlt w hw
            simp only [decide_eq_true_eq]
            omega
          rw [heq]; simp
        have hRfull : ((nodeKeys r).filter (fun w => decide (v.val < w))) = nodeKeys r := by
          apply List.filter_eq_self.mpr
          intro w hw
          have := hRgt w hw
          simp only [decide_eq_true_eq]
          omega
        have hIfFalse : (if v.val < V.val then V.val else 0) = 0 := by
          rw [if_neg (by omega)]
        have hsplit := filter_sum_node_split V l r v.val
        rw [hc_val, hval1, hsplit, hLzero, hRfull, hIfFalse]
        omega
    | cons hd tl =>
      cases hd with
      | left =>
        -- left subtree: getAt l tl = Node v l r
        simp only [getAt] at hget
        have hv_lt_V : v.val < V.val := by
          have hmem : v.val ∈ nodeKeys l := key_mem_of_getAt l tl v l₀ r₀ hget
          exact hLlt v.val hmem
        -- apply IH to left subtree with accumulator c
        obtain ⟨W, hkeyW, hvalW⟩ := ihl c hbstl hc_lo hc_hi hrl tl nl acc3 heqL v l₀ r₀ hget
        refine ⟨W, ?_, ?_⟩
        · -- keyAt (Node c nl nr) (left::tl) = keyAt nl tl
          show keyAt (Tree.Node c nl nr) (Move.left :: tl) = some W.val
          simp only [keyAt, getAt]
          exact hkeyW
        · -- value equation
          -- filter_l cancels on both sides; filter_r(v) = full sum of r (all keys > v)
          have hRfull : ((nodeKeys r).filter (fun w => decide (v.val < w))) = nodeKeys r := by
            apply List.filter_eq_self.mpr
            intro w hw
            have := hRgt w hw
            simp only [decide_eq_true_eq]; omega
          have hIfPos : (if v.val < V.val then V.val else 0) = V.val := by
            rw [if_pos hv_lt_V]
          have hsplit := filter_sum_node_split V l r v.val
          rw [hvalW, hsplit, hRfull, hIfPos, hc_val, hval1]
          omega
      | right =>
        -- right subtree: getAt r tl = Node v l r
        simp only [getAt] at hget
        have hV_lt_v : V.val < v.val := by
          have hmem : v.val ∈ nodeKeys r := key_mem_of_getAt r tl v l₀ r₀ hget
          exact hRgt v.val hmem
        -- apply IH to right subtree with accumulator acc
        obtain ⟨W, hkeyW, hvalW⟩ := ihr acc hbr hr_lo hr_hi hrr tl nr acc1 heqR v l₀ r₀ hget
        refine ⟨W, ?_, ?_⟩
        · show keyAt (Tree.Node c nl nr) (Move.right :: tl) = some W.val
          simp only [keyAt, getAt]
          exact hkeyW
        · rw [hvalW, filter_sum_node_split]
          -- filter_l(v) = 0 (all keys of l are < V < v) ; if v<V then 0 ; filter_r(v) stays
          have hLzero : ((nodeKeys l).filter (fun w => decide (v.val < w))).sum = 0 := by
            have heq : (nodeKeys l).filter (fun w => decide (v.val < w)) = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro w hw
              have := hLlt w hw
              simp only [decide_eq_true_eq]; omega
            rw [heq]; simp
          have hIfFalse : (if v.val < V.val then V.val else 0) = 0 := by
            rw [if_neg (by omega)]
          rw [hLzero, hIfFalse]
          omega

/-- If `keyAt t p` is `some v`, then the node at `p` is `Node w l r` with
`w.val = v`. -/
theorem getAt_of_keyAt (t : Tree) (p : List Move) (v : Int)
    (hk : keyAt t p = some v) :
    ∃ (w : Std.I64) (l r : Tree), getAt t p = Tree.Node w l r ∧ w.val = v := by
  rcases hgr : getAt t p with _ | ⟨w, l, r⟩
  · rw [keyAt, hgr] at hk; simp at hk
  · refine ⟨w, l, r, rfl, ?_⟩
    · rw [keyAt, hgr] at hk
      simpa using hk

/-- The key list of a tree has length equal to its node count. -/
theorem nodeKeys_length (t : Tree) : (nodeKeys t).length = nodeCount t := by
  induction t with
  | Null => simp [nodeKeys, nodeCount]
  | Node V l r ihl ihr => simp [nodeKeys, nodeCount, ihl, ihr]; ring

/-- Every key in a tree with bounded keys contributes at most its value, so the
sum is at most `length * 100`. -/
theorem sum_nodeKeys_le (t : Tree) (hrange : ∀ k ∈ nodeKeys t, k ≤ 100) :
    (nodeKeys t).sum ≤ (nodeKeys t).length * 100 := by
  induction t with
  | Null => simp [nodeKeys]
  | Node V l r ihl ihr =>
    have hl := ihl (fun k hk => hrange k (by simp [nodeKeys, hk]))
    have hr := ihr (fun k hk => hrange k (by simp [nodeKeys, hk]))
    have hV : V.val ≤ 100 := hrange V.val (by simp [nodeKeys])
    have hsplit : (nodeKeys (Tree.Node V l r)).sum
        = (nodeKeys l).sum + V.val + (nodeKeys r).sum := by
      simp [nodeKeys, List.sum_append]; ring
    have hlen : (nodeKeys (Tree.Node V l r)).length
        = (nodeKeys l).length + 1 + (nodeKeys r).length := by
      simp [nodeKeys, List.length_append]; ring
    rw [hsplit, hlen]; omega

end BstToGstHelpers

/-- The function returns results r1 and r2 for root1 and root2. For every key v in the common key set, and for any node u1 of root1 and u2 of root2 both having key v, the key at the same path as u1 in r1 equals the key at the same path as u2 in r2.
  Preconditions: root1 and root2 are binary search trees, each with between 1 and 100 non-null nodes; every key in root1 or root2 is an integer with 0 <= key <= 100; all keys in root1 are pairwise distinct and all keys in root2 are pairwise distinct; and the set of keys of root1 is equal to the set of keys of root2. -/
theorem spec_10 (root1 root2 : Tree) (hbst1 : IsBST root1) (hbst2 : IsBST root2)
    (hsize1_lo : 1 ≤ nodeCount root1) (hsize1_hi : nodeCount root1 ≤ 100)
    (hsize2_lo : 1 ≤ nodeCount root2) (hsize2_hi : nodeCount root2 ≤ 100)
    (hkey_range : ∀ k, (k ∈ nodeKeys root1 ∨ k ∈ nodeKeys root2) → 0 ≤ k ∧ k ≤ 100)
    (hkey_nd1 : (nodeKeys root1).Nodup) (hkey_nd2 : (nodeKeys root2).Nodup)
    (hkey_set : ∀ v : Int, Occurs root1 v ↔ Occurs root2 v) :
    ∃ r1 r2 : Tree, bst_to_gst root1 = ok r1 ∧ bst_to_gst root2 = ok r2 ∧
      ∀ (p1 p2 : List Move) (v y1 y2 : Int), keyAt root1 p1 = some v →
        keyAt root2 p2 = some v → keyAt r1 p1 = some y1 → keyAt r2 p2 = some y2 →
          y1 = y2 := by
  -- key ranges restricted to each tree
  have hr1 : ∀ k ∈ nodeKeys root1, 0 ≤ k ∧ k ≤ 100 := fun k hk => hkey_range k (Or.inl hk)
  have hr2 : ∀ k ∈ nodeKeys root2, 0 ≤ k ∧ k ≤ 100 := fun k hk => hkey_range k (Or.inr hk)
  -- the two key lists are permutations of each other (same elements, both nodup)
  have hperm : List.Perm (nodeKeys root1) (nodeKeys root2) := by
    rw [List.perm_ext_iff_of_nodup hkey_nd1 hkey_nd2]
    intro a
    simpa [Occurs] using hkey_set a
  -- sum bounds for the zero accumulator
  have hsum1 : (0#i64).val + (nodeKeys root1).sum ≤ 100000 := by
    have hle := sum_nodeKeys_le root1 (fun k hk => (hr1 k hk).2)
    rw [nodeKeys_length] at hle
    have hz : (0#i64).val = 0 := rfl
    have : (nodeCount root1) * 100 ≤ 100000 := by omega
    rw [hz]; omega
  have hsum2 : (0#i64).val + (nodeKeys root2).sum ≤ 100000 := by
    have hle := sum_nodeKeys_le root2 (fun k hk => (hr2 k hk).2)
    rw [nodeKeys_length] at hle
    have hz : (0#i64).val = 0 := rfl
    have : (nodeCount root2) * 100 ≤ 100000 := by omega
    rw [hz]; omega
  -- build both trees from the zero accumulator
  obtain ⟨r1, a1, hb1, hv1, _, _⟩ := build_acc_out root1 0#i64 (by simp) hsum1 hr1
  obtain ⟨r2, a2, hb2, hv2, _, _⟩ := build_acc_out root2 0#i64 (by simp) hsum2 hr2
  -- bst_to_gst reductions
  have hst1 : bst_to_gst root1 = ok r1 := by
    show (do let (t, _) ← build root1 0#i64; ok t) = ok r1
    rw [hb1]; exact bind_tc_ok (r1, a1) (fun p => ok p.1)
  have hst2 : bst_to_gst root2 = ok r2 := by
    show (do let (t, _) ← build root2 0#i64; ok t) = ok r2
    rw [hb2]; exact bind_tc_ok (r2, a2) (fun p => ok p.1)
  refine ⟨r1, r2, hst1, hst2, ?_⟩
  intro p1 p2 v y1 y2 hk1 hk2 hy1 hy2
  -- the node at p1 in root1 and p2 in root2
  obtain ⟨w1, l1, r1', hg1, hw1⟩ := getAt_of_keyAt root1 p1 v hk1
  obtain ⟨w2, l2, r2', hg2, hw2⟩ := getAt_of_keyAt root2 p2 v hk2
  -- value formula from build_key_at
  obtain ⟨W1, hkeyW1, hval1⟩ :=
    build_key_at root1 0#i64 hbst1 (by simp) hsum1 hr1 p1 r1 a1 hb1 w1 l1 r1' hg1
  obtain ⟨W2, hkeyW2, hval2⟩ :=
    build_key_at root2 0#i64 hbst2 (by simp) hsum2 hr2 p2 r2 a2 hb2 w2 l2 r2' hg2
  -- y1 = W1.val, y2 = W2.val
  rw [hy1] at hkeyW1
  rw [hy2] at hkeyW2
  -- the filter sums agree because the key lists are permutations (both over v)
  have hfilter : ((nodeKeys root1).filter (fun w => decide (v < w))).sum
      = ((nodeKeys root2).filter (fun w => decide (v < w))).sum := by
    exact (hperm.filter (fun w => decide (v < w))).sum_eq
  -- conclude
  have hy1eq : y1 = v + ((nodeKeys root1).filter (fun w => decide (v < w))).sum := by
    have hyW1 : y1 = W1.val := by simpa using hkeyW1
    rw [hyW1, hval1, hw1]; simp
  have hy2eq : y2 = v + ((nodeKeys root2).filter (fun w => decide (v < w))).sum := by
    have hyW2 : y2 = W2.val := by simpa using hkeyW2
    rw [hyW2, hval2, hw2]; simp
  rw [hy1eq, hy2eq, hfilter]

theorem spec_10_neg :
    ¬ (∀ (root1 root2 : Tree) (hbst1 : IsBST root1) (hbst2 : IsBST root2)
    (hsize1_lo : 1 ≤ nodeCount root1) (hsize1_hi : nodeCount root1 ≤ 100)
    (hsize2_lo : 1 ≤ nodeCount root2) (hsize2_hi : nodeCount root2 ≤ 100)
    (hkey_range : ∀ k, (k ∈ nodeKeys root1 ∨ k ∈ nodeKeys root2) → 0 ≤ k ∧ k ≤ 100)
    (hkey_nd1 : (nodeKeys root1).Nodup) (hkey_nd2 : (nodeKeys root2).Nodup)
    (hkey_set : ∀ v : Int, Occurs root1 v ↔ Occurs root2 v), ∃ r1 r2 : Tree, bst_to_gst root1 = ok r1 ∧ bst_to_gst root2 = ok r2 ∧
      ∀ (p1 p2 : List Move) (v y1 y2 : Int), keyAt root1 p1 = some v →
        keyAt root2 p2 = some v → keyAt r1 p1 = some y1 → keyAt r2 p2 = some y2 →
          y1 = y2) := by
  sorry

/-- Let S be the sum of all keys of non-null nodes of root. The function returns a result r such that there exists a non-null node of r whose key is S.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_11 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∃ p : List Move, keyAt r p = some (totalSum root) := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∃ p : List Move, keyAt r p = some (totalSum root)) := by
  sorry

end AegisSpec.BstToGst
