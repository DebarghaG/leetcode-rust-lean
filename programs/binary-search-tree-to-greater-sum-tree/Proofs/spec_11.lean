import Aegis.BstToGst.Code.Funs

/-
Proof of `spec_11` (binary-search-tree-to-greater-sum-tree).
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
  sorry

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

end AegisSpec.BstToGst

section -- inlined from Aegis.BstToGst.Code.Helpers

open Aeneas Aeneas.Std Result

namespace Aegis.BstToGst

/-- Plain integer sum of all keys of a tree. -/
def intSum : Tree → ℤ
  | Tree.Null => 0
  | Tree.Node v l r => intSum l + v.val + intSum r

/-- List of all keys of a tree, in in-order. -/
def keyList : Tree → List Int
  | Tree.Null => []
  | Tree.Node v l r => keyList l ++ v.val :: keyList r

theorem intSum_eq_sum (t : Tree) : intSum t = (keyList t).sum := by
  induction t with
  | Null => simp [intSum, keyList]
  | Node v l r ihL ihR =>
    simp only [intSum, keyList, List.sum_append, List.sum_cons, ihL, ihR]
    ring

/-- The transformed tree plus accumulator computation, mirroring `build`. -/
def transformAndAcc : Tree → Std.I64 → Result (Tree × Std.I64)
  | Tree.Null, acc => ok (Tree.Null, acc)
  | Tree.Node v l r, acc =>
    do
      let (nr, acc1) ← transformAndAcc r acc
      let acc2 ← acc1 + v
      let (nl, acc3) ← transformAndAcc l acc2
      ok (Tree.Node acc2 nl nr, acc3)

theorem build_eq (t : Tree) (acc : Std.I64) :
    build t acc = transformAndAcc t acc := by
  induction t generalizing acc with
  | Null => rw [build.eq_def]; rfl
  | Node v l r ihL ihR =>
    rw [build.eq_def]
    show (do
        let (new_right, acc1) ← build r acc
        let acc2 ← acc1 + v
        let (new_left, acc3) ← build l acc2
        ok (Tree.Node acc2 new_left new_right, acc3)) = _
    rw [transformAndAcc, ihR acc]
    simp only [ihL]
    rfl

-- value of monadic add
theorem add_val (a b : Std.I64) (h : -2 ^ 63 ≤ a.val + b.val ∧ a.val + b.val < 2 ^ 63) :
    (a + b : Result (Std.I64)) = ok (IScalar.ofIntCore (a.val + b.val) h) := by
  show IScalar.add a b = _
  unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt
  have hb : IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true := by
    simp only [IScalar.check_bounds]
    rw [decide_eq_true_eq]
    constructor
    · simpa using h.1
    · simpa using h.2
  rw [dif_pos hb]
  rfl

theorem intSum_nonneg (t : Tree) (hnn : ∀ k ∈ keyList t, 0 ≤ k) :
    0 ≤ intSum t := by
  rw [intSum_eq_sum]
  apply List.sum_nonneg
  intro k hk
  exact hnn k hk

/-- `transformAndAcc` always succeeds under bounds, with the right accumulator value. -/
theorem transformAndAcc_val (t : Tree) (acc : Std.I64)
    (hnn : ∀ k ∈ keyList t, 0 ≤ k) (h0 : 0 ≤ acc.val)
    (hbound : acc.val + intSum t < 2 ^ 63) :
    ∃ T B : _, transformAndAcc t acc = ok (T, B) ∧ B.val = acc.val + intSum t := by
  induction t generalizing acc with
  | Null =>
    refine ⟨Tree.Null, acc, rfl, ?_⟩
    simp [intSum]
  | Node v l r ihL ihR =>
    have hmemL : ∀ k ∈ keyList l, k ∈ keyList (Tree.Node v l r) :=
      fun k hk => List.mem_append_left _ hk
    have hmemR : ∀ k ∈ keyList r, k ∈ keyList (Tree.Node v l r) :=
      fun k hk => List.mem_append_right _ (List.mem_cons_of_mem _ hk)
    have hmemv : v.val ∈ keyList (Tree.Node v l r) := by
      simp [keyList]
    have hnl : ∀ k ∈ keyList l, 0 ≤ k := fun k hk => hnn k (hmemL k hk)
    have hnr : ∀ k ∈ keyList r, 0 ≤ k := fun k hk => hnn k (hmemR k hk)
    have hvnn : (0 : ℤ) ≤ v.val := hnn v.val hmemv
    have hnlsum : 0 ≤ intSum l := intSum_nonneg l hnl
    have hnrsum : 0 ≤ intSum r := intSum_nonneg r hnr
    have htsum : intSum (Tree.Node v l r) = intSum l + v.val + intSum r := rfl
    have hRbound : acc.val + intSum r < 2 ^ 63 := by
      have hle : intSum r ≤ intSum (Tree.Node v l r) := by omega
      omega
    obtain ⟨nr, acc1, hnr1, hv1⟩ := ihR acc hnr h0 hRbound
    have hadd_bounds : -2 ^ 63 ≤ acc1.val + v.val ∧ acc1.val + v.val < 2 ^ 63 := by
      have he : acc1.val = acc.val + intSum r := by rw [hv1]
      have hle : intSum r + v.val ≤ intSum (Tree.Node v l r) := by omega
      omega
    have hadd := add_val acc1 v hadd_bounds
    set acc2 : Std.I64 := IScalar.ofIntCore (acc1.val + v.val) hadd_bounds with hacc2def
    have hacc2val : acc2.val = acc1.val + v.val := by
      have hb : -2 ^ (IScalarTy.I64.numBits - 1) ≤ acc1.val + v.val ∧
          acc1.val + v.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
        have : IScalarTy.I64.numBits = 64 := by decide
        rw [this]; exact hadd_bounds
      exact IScalar.ofInt_val_eq hb
    have hLbound : acc2.val + intSum l < 2 ^ 63 := by rw [hacc2val, hv1]; omega
    have hL0 : (0 : ℤ) ≤ acc2.val := by rw [hacc2val, hv1]; omega
    obtain ⟨nl, acc3, hnl3, hv3⟩ := ihL acc2 hnl hL0 hLbound
    refine ⟨Tree.Node acc2 nl nr, acc3, ?_, ?_⟩
    · show Std.bind (transformAndAcc r acc) _ = _
      rw [hnr1]
      show Std.bind (ok (nr, acc1)) _ = _
      rw [bind_ok]
      show Std.bind (acc1 + v) _ = _
      rw [hadd, bind_ok]
      show Std.bind (transformAndAcc l acc2) _ = _
      rw [hnl3]
      rw [bind_ok]
      rfl
    · rw [hv3, hacc2val, hv1, htsum]; ring

/-- A tree whose keys are all at most `100` has total sum at most `length * 100`. -/
theorem intSum_le (t : Tree) (hmax : ∀ k ∈ keyList t, k ≤ 100) :
    intSum t ≤ (keyList t).length * 100 := by
  induction t with
  | Null => simp [intSum, keyList]
  | Node v l r ihL ihR =>
    have hmaxL : ∀ k ∈ keyList l, k ≤ 100 := fun k hk => hmax k (List.mem_append_left _ hk)
    have hmaxR : ∀ k ∈ keyList r, k ≤ 100 :=
      fun k hk => hmax k (List.mem_append_right _ (List.mem_cons_of_mem _ hk))
    have hv : v.val ≤ 100 := hmax v.val (by simp [keyList])
    have hL := ihL hmaxL
    have hR := ihR hmaxR
    simp only [intSum, keyList, List.length_append, List.length_cons, List.sum_append,
      List.sum_cons]
    have hlenr : (0 : ℤ) ≤ ((keyList r).length : ℤ) := by positivity
    have hlenl : (0 : ℤ) ≤ ((keyList l).length : ℤ) := by positivity
    push_cast
    nlinarith [hL, hR, hv, hlenl, hlenr]

end Aegis.BstToGst

end -- Aegis.BstToGst.Code.Helpers

namespace AegisSpec.BstToGst
open Aegis.BstToGst

open Aegis.BstToGst in
theorem keyList_eq_nodeKeys (t : Tree) : keyList t = nodeKeys t := by
  induction t with
  | Null => rfl
  | Node v l r ihL ihR =>
    simp only [keyList, nodeKeys]
    rw [ihL, ihR]

open Aegis.BstToGst in
/-- Combined existence, value and shape preservation for `transformAndAcc`. -/
theorem transformAndAcc_spec (t : Tree) (acc : Std.I64)
    (hnn : ∀ k ∈ keyList t, 0 ≤ k) (h0 : 0 ≤ acc.val)
    (hbound : acc.val + intSum t < 2 ^ 63) :
    ∃ T B : _, transformAndAcc t acc = ok (T, B) ∧
      B.val = acc.val + intSum t ∧
      (∀ p : List Move, getAt T p = Tree.Null ↔ getAt t p = Tree.Null) := by
  induction t generalizing acc with
  | Null =>
    refine ⟨Tree.Null, acc, rfl, by simp [intSum], ?_⟩
    intro p
    cases p with
    | nil => simp [getAt]
    | cons m p => simp [getAt]
  | Node v l r ihL ihR =>
    have hmemL : ∀ k ∈ keyList l, k ∈ keyList (Tree.Node v l r) :=
      fun k hk => List.mem_append_left _ hk
    have hmemR : ∀ k ∈ keyList r, k ∈ keyList (Tree.Node v l r) :=
      fun k hk => List.mem_append_right _ (List.mem_cons_of_mem _ hk)
    have hmemv : v.val ∈ keyList (Tree.Node v l r) := by simp [keyList]
    have hnl : ∀ k ∈ keyList l, 0 ≤ k := fun k hk => hnn k (hmemL k hk)
    have hnr : ∀ k ∈ keyList r, 0 ≤ k := fun k hk => hnn k (hmemR k hk)
    have hvnn : (0 : ℤ) ≤ v.val := hnn v.val hmemv
    have hnlsum : 0 ≤ intSum l := intSum_nonneg l hnl
    have hnrsum : 0 ≤ intSum r := intSum_nonneg r hnr
    have htsum : intSum (Tree.Node v l r) = intSum l + v.val + intSum r := rfl
    have hRbound : acc.val + intSum r < 2 ^ 63 := by
      have hle : intSum r ≤ intSum (Tree.Node v l r) := by omega
      omega
    obtain ⟨nr, acc1, hnr1, hv1, hshape1⟩ := ihR acc hnr h0 hRbound
    have hadd_bounds : -2 ^ 63 ≤ acc1.val + v.val ∧ acc1.val + v.val < 2 ^ 63 := by
      have he : acc1.val = acc.val + intSum r := by rw [hv1]
      have hle : intSum r + v.val ≤ intSum (Tree.Node v l r) := by omega
      omega
    have hadd := add_val acc1 v hadd_bounds
    set acc2 : Std.I64 := IScalar.ofIntCore (acc1.val + v.val) hadd_bounds with hacc2def
    have hacc2val : acc2.val = acc1.val + v.val := by
      have hb : -2 ^ (IScalarTy.I64.numBits - 1) ≤ acc1.val + v.val ∧
          acc1.val + v.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
        have : IScalarTy.I64.numBits = 64 := by decide
        rw [this]; exact hadd_bounds
      exact IScalar.ofInt_val_eq hb
    have hLbound : acc2.val + intSum l < 2 ^ 63 := by rw [hacc2val, hv1]; omega
    have hL0 : (0 : ℤ) ≤ acc2.val := by rw [hacc2val, hv1]; omega
    obtain ⟨nl, acc3, hnl3, hv3, hshape3⟩ := ihL acc2 hnl hL0 hLbound
    refine ⟨Tree.Node acc2 nl nr, acc3, ?_, ?_, ?_⟩
    · show Std.bind (transformAndAcc r acc) _ = _
      rw [hnr1]
      show Std.bind (ok (nr, acc1)) _ = _
      rw [bind_ok]
      show Std.bind (acc1 + v) _ = _
      rw [hadd, bind_ok]
      show Std.bind (transformAndAcc l acc2) _ = _
      rw [hnl3]
      rw [bind_ok]
      rfl
    · rw [hv3, hacc2val, hv1, htsum]; ring
    · intro p
      cases p with
      | nil => simp [getAt]
      | cons m p =>
        cases m with
        | left => simp only [getAt]; exact hshape3 p
        | right => simp only [getAt]; exact hshape1 p

open Aegis.BstToGst in
/-- The left-most (minimum) node of the transformed tree has key `acc.val + intSum t`,
provided the input tree is non-null. -/
theorem exists_min_path (t : Tree) (acc : Std.I64)
    (hnn : ∀ k ∈ keyList t, 0 ≤ k) (h0 : 0 ≤ acc.val)
    (hbound : acc.val + intSum t < 2 ^ 63) :
    t ≠ Tree.Null →
    ∃ T B p : _, transformAndAcc t acc = ok (T, B) ∧
      getAt T p ≠ Tree.Null ∧ keyAt T p = some (acc.val + intSum t) := by
  induction t generalizing acc with
  | Null => intro h; exact absurd rfl h
  | Node v l r ihL ihR =>
    have hmemL : ∀ k ∈ keyList l, k ∈ keyList (Tree.Node v l r) :=
      fun k hk => List.mem_append_left _ hk
    have hmemR : ∀ k ∈ keyList r, k ∈ keyList (Tree.Node v l r) :=
      fun k hk => List.mem_append_right _ (List.mem_cons_of_mem _ hk)
    have hmemv : v.val ∈ keyList (Tree.Node v l r) := by simp [keyList]
    have hnl : ∀ k ∈ keyList l, 0 ≤ k := fun k hk => hnn k (hmemL k hk)
    have hnr : ∀ k ∈ keyList r, 0 ≤ k := fun k hk => hnn k (hmemR k hk)
    have hvnn : (0 : ℤ) ≤ v.val := hnn v.val hmemv
    have hnlsum : 0 ≤ intSum l := intSum_nonneg l hnl
    have hnrsum : 0 ≤ intSum r := intSum_nonneg r hnr
    have htsum : intSum (Tree.Node v l r) = intSum l + v.val + intSum r := rfl
    have hRbound : acc.val + intSum r < 2 ^ 63 := by
      have hle : intSum r ≤ intSum (Tree.Node v l r) := by omega
      omega
    obtain ⟨nr, acc1, hnr1, hv1, _⟩ := transformAndAcc_spec r acc hnr h0 hRbound
    have hadd_bounds : -2 ^ 63 ≤ acc1.val + v.val ∧ acc1.val + v.val < 2 ^ 63 := by
      have he : acc1.val = acc.val + intSum r := by rw [hv1]
      have hle : intSum r + v.val ≤ intSum (Tree.Node v l r) := by omega
      omega
    have hadd := add_val acc1 v hadd_bounds
    set acc2 : Std.I64 := IScalar.ofIntCore (acc1.val + v.val) hadd_bounds with hacc2def
    have hacc2val : acc2.val = acc1.val + v.val := by
      have hb : -2 ^ (IScalarTy.I64.numBits - 1) ≤ acc1.val + v.val ∧
          acc1.val + v.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
        have : IScalarTy.I64.numBits = 64 := by decide
        rw [this]; exact hadd_bounds
      exact IScalar.ofInt_val_eq hb
    have hLbound : acc2.val + intSum l < 2 ^ 63 := by rw [hacc2val, hv1]; omega
    have hL0 : (0 : ℤ) ≤ acc2.val := by rw [hacc2val, hv1]; omega
    have hnodeval : acc2.val = acc.val + intSum r + v.val := by
      rw [hacc2val, hv1]
    -- Build the node equation given a left-subtree result.
    have hbuild_of : ∀ (nl : Tree) (acc3 : Std.I64),
        transformAndAcc l acc2 = ok (nl, acc3) →
        transformAndAcc (Tree.Node v l r) acc = ok (Tree.Node acc2 nl nr, acc3) := by
      intro nl acc3 heq
      show Std.bind (transformAndAcc r acc) _ = _
      rw [hnr1]
      show Std.bind (ok (nr, acc1)) _ = _
      rw [bind_ok]
      show Std.bind (acc1 + v) _ = _
      rw [hadd, bind_ok]
      show Std.bind (transformAndAcc l acc2) _ = _
      rw [heq]
      rw [bind_ok]
      rfl
    intro _
    rcases eq_or_ne l Tree.Null with hl | hl
    · -- left child is null: the min node is the root itself, path = []
      obtain ⟨nl, acc3, hnl3, _, _⟩ := transformAndAcc_spec l acc2 hnl hL0 hLbound
      refine ⟨Tree.Node acc2 nl nr, acc3, [], hbuild_of nl acc3 hnl3, ?_, ?_⟩
      · simp [getAt]
      · simp only [keyAt, getAt]
        have hln : intSum l = 0 := by rw [hl]; simp [intSum]
        have : acc2.val = acc.val + intSum (Tree.Node v l r) := by
          rw [htsum, hnodeval, hln]; ring
        rw [this]
    · -- left child non-null: recurse into it
      obtain ⟨nl', acc3', p, hbuildL, hneL, hkeyL⟩ := ihL acc2 hnl hL0 hLbound hl
      refine ⟨Tree.Node acc2 nl' nr, acc3', Move.left :: p, hbuild_of nl' acc3' hbuildL, ?_, ?_⟩
      · simp only [getAt]; exact hneL
      · have hstep : keyAt (Tree.Node acc2 nl' nr) (Move.left :: p) = keyAt nl' p := rfl
        rw [hstep, hkeyL]
        congr 1
        rw [hnodeval, htsum]; ring

open Aegis.BstToGst in
theorem keyList_length (t : Tree) : (keyList t).length = nodeCount t := by
  induction t with
  | Null => rfl
  | Node v l r ihL ihR =>
    simp only [keyList, nodeCount, List.length_append, List.length_cons, ihL, ihR]; ring

/-- The accumulator zero used by `build` has value `0`. -/
theorem i64_zero_val : (0#i64 : Std.I64).val = 0 := by decide

/-- Let S be the sum of all keys of non-null nodes of root. The function returns a result r such that there exists a non-null node of r whose key is S.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_11 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∃ p : List Move, keyAt r p = some (totalSum root) := by
  -- nonnegativity and upper bound for the keys of `root`
  have hnn : ∀ k ∈ keyList root, 0 ≤ k := by
    rw [keyList_eq_nodeKeys]; intro k hk; exact (hkey_range k hk).1
  have hmax : ∀ k ∈ keyList root, k ≤ 100 := by
    rw [keyList_eq_nodeKeys]; intro k hk; exact (hkey_range k hk).2
  -- length of the key list equals the node count
  have hlen : (keyList root).length = nodeCount root := keyList_length root
  -- bound on the total sum
  have hsum_le : intSum root ≤ (keyList root).length * 100 := intSum_le root hmax
  have hbound : (0#i64 : Std.I64).val + intSum root < 2 ^ 63 := by
    have hlen_le : (keyList root).length ≤ 100 := by rw [hlen]; exact hsize_hi
    have hle100 : intSum root ≤ 10000 := by
      calc intSum root ≤ (keyList root).length * 100 := hsum_le
        _ ≤ 100 * 100 := by
            have : ((keyList root).length : ℤ) ≤ 100 := by exact_mod_cast hlen_le
            nlinarith
        _ = 10000 := by norm_num
    rw [i64_zero_val]
    omega
  -- existence of the transformed tree with the right value
  -- root is non-null
  have hroot_ne : root ≠ Tree.Null := by
    intro h; rw [h] at hsize_lo; simp [nodeCount] at hsize_lo
  -- the minimum node
  obtain ⟨T, B, p, hT, _hne, hkey⟩ :=
    exists_min_path root (0#i64) hnn (by simp [i64_zero_val]) hbound hroot_ne
  -- `bst_to_gst root = ok T`
  have hbst : bst_to_gst root = ok T := by
    show (do let (t, _) ← build root (0#i64); ok t) = ok T
    rw [build_eq, hT]
    show Std.bind (ok (T, B)) (fun t => ok t.1) = ok T
    rw [bind_ok]
  refine ⟨T, ?_, p, ?_⟩
  · exact hbst
  · have htotal : totalSum root = intSum root := by
      rw [totalSum, ← keyList_eq_nodeKeys, intSum_eq_sum]
    rw [i64_zero_val, zero_add] at hkey
    rw [htotal]
    exact hkey

theorem spec_11_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∃ p : List Move, keyAt r p = some (totalSum root)) := by
  sorry

end AegisSpec.BstToGst
