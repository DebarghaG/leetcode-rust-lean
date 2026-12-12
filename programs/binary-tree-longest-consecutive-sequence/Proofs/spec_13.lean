import Aegis.LongestConsecutive.Code.Funs
import Aeneas

/-
Proof of `spec_13` (binary-tree-longest-consecutive-sequence).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.LongestConsecutive.longest_consecutive`

LeetCode problem `binary-tree-longest-consecutive-sequence`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.LongestConsecutive

open Aegis.LongestConsecutive

def nodeVal : Tree → Option Int
  | Tree.Null => none
  | Tree.Node v _ _ => some v.val

def nodeCount : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => nodeCount l + nodeCount r + 1

def treeHeight : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + max (treeHeight l) (treeHeight r)

def nodeList : Tree → List Tree
  | Tree.Null => []
  | Tree.Node v l r => Tree.Node v l r :: (nodeList l ++ nodeList r)

def valueList : Tree → List Int
  | Tree.Null => []
  | Tree.Node v l r => v.val :: (valueList l ++ valueList r)

def ValuesInRange (t : Tree) : Prop := ∀ x ∈ valueList t, -30000 ≤ x ∧ x ≤ 30000

def leftChild : Tree → Tree
  | Tree.Null => Tree.Null
  | Tree.Node _ l _ => l

def rightChild : Tree → Tree
  | Tree.Null => Tree.Null
  | Tree.Node _ _ r => r

def IsChild (p c : Tree) : Prop :=
  match p with
  | Tree.Null => False
  | Tree.Node _ l r => (c = l ∨ c = r) ∧ c ≠ Tree.Null

def ConsecStep (p c : Tree) : Prop :=
  IsChild p c ∧ ∃ a : Int, nodeVal p = some a ∧ nodeVal c = some (a + 1)

def AtMostOneChild : Tree → Prop
  | Tree.Null => True
  | Tree.Node _ Tree.Null _ => True
  | Tree.Node _ _ Tree.Null => True
  | Tree.Node _ _ _ => False

def ChainStep : List Tree → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => ConsecStep a b ∧ ChainStep (b :: rest)

def IsConsecPath (root : Tree) (path : List Tree) : Prop :=
  path ≠ [] ∧ (∀ u, path.head? = some u → u ∈ nodeList root) ∧ ChainStep path

def extendDown (w : Int) : Tree → Nat
  | Tree.Null => 0
  | Tree.Node a l r =>
      if a.val = w + 1 then 1 + max (extendDown a.val l) (extendDown a.val r) else 0

def maxFromRoot : Tree → Nat
  | Tree.Null => 0
  | Tree.Node v l r => 1 + max (extendDown v.val l) (extendDown v.val r)

def maxDown : Tree → Nat
  | Tree.Null => 0
  | Tree.Node v l r => max (maxDown l) (max (maxDown r) (maxFromRoot (Tree.Node v l r)))

inductive InsertLeaf : Tree → Tree → Prop where
  | left (v w : Std.I64) (rest : Tree) :
      InsertLeaf (Tree.Node v Tree.Null rest)
        (Tree.Node v (Tree.Node w Tree.Null Tree.Null) rest)
  | right (v w : Std.I64) (l : Tree) :
      InsertLeaf (Tree.Node v l Tree.Null)
        (Tree.Node v l (Tree.Node w Tree.Null Tree.Null))
  | node_left {v : Std.I64} {l r l' : Tree} (h : InsertLeaf l l') :
      InsertLeaf (Tree.Node v l r) (Tree.Node v l' r)
  | node_right {v : Std.I64} {l r r' : Tree} (h : InsertLeaf r r') :
      InsertLeaf (Tree.Node v l r) (Tree.Node v l r')

inductive SwapsChildren : Tree → Tree → Prop where
  | null : SwapsChildren Tree.Null Tree.Null
  | keep {v : Std.I64} {l r l' r' : Tree} (hl : SwapsChildren l l')
      (hr : SwapsChildren r r') :
      SwapsChildren (Tree.Node v l r) (Tree.Node v l' r')
  | swap {v : Std.I64} {l r l' r' : Tree} (hl : SwapsChildren l l')
      (hr : SwapsChildren r r') :
      SwapsChildren (Tree.Node v l r) (Tree.Node v r' l')

/-- The function returns a result r and r is the maximum length of a consecutive downward path in root. That is: (1) there exists a downward path n0, n1, ..., n_{r-1} in root (a sequence of r nodes where each n_{i+1} is the left or right child of n_i) such that for every i with 0 <= i < r-1, val(n_{i+1}) = val(n_i) + 1; and (2) for every consecutive downward path in root of length k, k <= r.
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive. -/
theorem spec_1 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        (∃ path : List Tree,
          IsConsecPath root path ∧ res.val = (path.length : Int)) ∧
        (∀ path : List Tree,
          IsConsecPath root path → (path.length : Int) ≤ res.val) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root), ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        (∃ path : List Tree,
          IsConsecPath root path ∧ res.val = (path.length : Int)) ∧
        (∀ path : List Tree,
          IsConsecPath root path → (path.length : Int) ≤ res.val)) := by
  sorry

/-- The function returns a result r and 1 <= r <= n, where n is the total number of nodes in root.
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive. -/
theorem spec_2 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        1 ≤ res.val ∧ res.val ≤ (nodeCount root : Int) := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root), ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        1 ≤ res.val ∧ res.val ≤ (nodeCount root : Int)) := by
  sorry

/-- The function returns r = 1.
  Preconditions: root = Node(v, Null, Null) for some i64 v with -30000 <= v <= 30000. -/
theorem spec_3 (root : Tree) (v : Std.I64)
    (hroot : root = Tree.Node v Tree.Null Tree.Null)
    (hvlo : -30000 ≤ v.val) (hvhi : v.val ≤ 30000) :
    ∃ res : Std.I64, longest_consecutive root = ok res ∧ res.val = 1 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (root : Tree) (v : Std.I64)
    (hroot : root = Tree.Node v Tree.Null Tree.Null)
    (hvlo : -30000 ≤ v.val) (hvhi : v.val ≤ 30000), ∃ res : Std.I64, longest_consecutive root = ok res ∧ res.val = 1) := by
  sorry

/-- The function returns r = 2.
  Preconditions: root is either Node(v, Node(v+1, Null, Null), Null) or Node(v, Null, Node(v+1, Null, Null)), with -30000 <= v <= 29999. -/
theorem spec_4 (root : Tree) (v w : Std.I64)
    (hroot : root = Tree.Node v (Tree.Node w Tree.Null Tree.Null) Tree.Null ∨
      root = Tree.Node v Tree.Null (Tree.Node w Tree.Null Tree.Null))
    (hvlo : -30000 ≤ v.val) (hvhi : v.val ≤ 29999)
    (hw : w.val = v.val + 1) :
    ∃ res : Std.I64, longest_consecutive root = ok res ∧ res.val = 2 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (root : Tree) (v w : Std.I64)
    (hroot : root = Tree.Node v (Tree.Node w Tree.Null Tree.Null) Tree.Null ∨
      root = Tree.Node v Tree.Null (Tree.Node w Tree.Null Tree.Null))
    (hvlo : -30000 ≤ v.val) (hvhi : v.val ≤ 29999)
    (hw : w.val = v.val + 1), ∃ res : Std.I64, longest_consecutive root = ok res ∧ res.val = 2) := by
  sorry

/-- The function returns a result r and there exists a consecutive downward path in root of length r.
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive. -/
theorem spec_5 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        ∃ path : List Tree,
          IsConsecPath root path ∧ res.val = (path.length : Int) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root), ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        ∃ path : List Tree,
          IsConsecPath root path ∧ res.val = (path.length : Int)) := by
  sorry

/-- The function returns a result r and for every consecutive downward path in root of length k, k <= r.
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive. -/
theorem spec_6 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        ∀ path : List Tree,
          IsConsecPath root path → (path.length : Int) ≤ res.val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root), ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        ∀ path : List Tree,
          IsConsecPath root path → (path.length : Int) ≤ res.val) := by
  sorry

/-- Let r be the result of longest_consecutive(root) and r' be the result of longest_consecutive(root'). If both functions return results, then r' >= r.
  Preconditions: root is not Null and satisfies the node count and value range constraints; root' is obtained from root by attaching one new leaf node (with any value in [-30000, 30000]) to an empty left or right child of some node in root, and root' also satisfies the node count and value range constraints. -/
theorem spec_7 (root root' : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hins : InsertLeaf root root')
    (hlo' : 1 ≤ nodeCount root') (hhi' : nodeCount root' ≤ 30000)
    (hval' : ValuesInRange root')
    (res res' : Std.I64)
    (hres : longest_consecutive root = ok res)
    (hres' : longest_consecutive root' = ok res') :
    res.val ≤ res'.val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (root root' : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hins : InsertLeaf root root')
    (hlo' : 1 ≤ nodeCount root') (hhi' : nodeCount root' ≤ 30000)
    (hval' : ValuesInRange root')
    (res res' : Std.I64)
    (hres : longest_consecutive root = ok res)
    (hres' : longest_consecutive root' = ok res'), res.val ≤ res'.val) := by
  sorry

/-- Let r be the result of longest_consecutive(root) and r' be the result of longest_consecutive(root'). If both functions return results, then r' = r.
  Preconditions: root is not Null and satisfies the node count and value range constraints; root' is obtained from root by swapping the left and right subtrees at any set of nodes (i.e., replacing some Node(v, l, r) with Node(v, r, l)). -/
theorem spec_8 (root root' : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hswap : SwapsChildren root root')
    (res res' : Std.I64)
    (hres : longest_consecutive root = ok res)
    (hres' : longest_consecutive root' = ok res') :
    res'.val = res.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (root root' : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hswap : SwapsChildren root root')
    (res res' : Std.I64)
    (hres : longest_consecutive root = ok res)
    (hres' : longest_consecutive root' = ok res'), res'.val = res.val) := by
  sorry

/-- The function returns r = n, where n is the number of nodes in root.
  Preconditions: root is not Null; the tree is a single downward path (each node has at most one child); for every edge from a parent node to a child node, the child's value is exactly the parent's value + 1; all values are in [-30000, 30000]. -/
theorem spec_9 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hchain : ∀ u ∈ nodeList root, AtMostOneChild u)
    (hinc : ∀ u ∈ nodeList root, ∀ c : Tree, IsChild u c →
      ∃ a : Int, nodeVal u = some a ∧ nodeVal c = some (a + 1))
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧ res.val = (nodeCount root : Int) := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hchain : ∀ u ∈ nodeList root, AtMostOneChild u)
    (hinc : ∀ u ∈ nodeList root, ∀ c : Tree, IsChild u c →
      ∃ a : Int, nodeVal u = some a ∧ nodeVal c = some (a + 1))
    (hval : ValuesInRange root), ∃ res : Std.I64,
      longest_consecutive root = ok res ∧ res.val = (nodeCount root : Int)) := by
  sorry

/-- The function returns a result r and r = max(L, R, S), where: L is the maximum length of a consecutive downward path in the left subtree (0 if the left child is Null); R is the maximum length of a consecutive downward path in the right subtree (0 if the right child is Null); and S is the maximum length of a consecutive downward path in root that starts at the root.
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive. -/
theorem spec_10 (root : Tree) (v : Std.I64) (l r : Tree)
    (hroot : root = Tree.Node v l r)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        res.val =
          ((max (max (maxDown l) (maxDown r)) (maxFromRoot root) : Nat) : Int) := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (root : Tree) (v : Std.I64) (l r : Tree)
    (hroot : root = Tree.Node v l r)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root), ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        res.val =
          ((max (max (maxDown l) (maxDown r)) (maxFromRoot root) : Nat) : Int)) := by
  sorry

/-- The function returns a result r and r <= h, where h is the maximum number of nodes on any downward path in root (the height of the tree in nodes).
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive. -/
theorem spec_11 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧ res.val ≤ (treeHeight root : Int) := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root), ∃ res : Std.I64,
      longest_consecutive root = ok res ∧ res.val ≤ (treeHeight root : Int)) := by
  sorry

/-- The function returns a result r and r >= 2.
  Preconditions: root is not Null and satisfies the node count and value range constraints; there exists a node u in root with a child c such that val(c) = val(u) + 1. -/
theorem spec_12 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hedge : ∃ u ∈ nodeList root, ∃ c : Tree, ConsecStep u c) :
    ∃ res : Std.I64, longest_consecutive root = ok res ∧ 2 ≤ res.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hedge : ∃ u ∈ nodeList root, ∃ c : Tree, ConsecStep u c), ∃ res : Std.I64, longest_consecutive root = ok res ∧ 2 ≤ res.val) := by
  sorry

end AegisSpec.LongestConsecutive

section -- inlined from Aegis.LongestConsecutive.Code.I64Add

/-!
# Safe addition on `Std.I64`

Helper lemma: addition on `Std.I64` succeeds whenever the operands are well
within the Int64 range, so no overflow occurs.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.LongestConsecutive.I64AddHelper

/-- Addition on `Std.I64` succeeds whenever the operands are well within
    Int64 range, so no overflow occurs. -/
theorem add_ok_of_bound {a b : Std.I64}
    (ha1 : -(2 : ℤ) ^ 62 ≤ a.val) (ha2 : a.val ≤ 2 ^ 62 - 1)
    (hb1 : -(2 : ℤ) ^ 62 ≤ b.val) (hb2 : b.val ≤ 2 ^ 62 - 1) :
    ∃ c : Std.I64, a + b = ok c := by
  have hsum1 : -(2 : ℤ) ^ 63 ≤ (a.val + b.val) := by nlinarith [ha1, hb1]
  have hsum2 : (a.val + b.val) < 2 ^ 63 := by nlinarith [ha2, hb2]
  have hcb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true := by
    have hnb : IScalarTy.I64.numBits = 64 := rfl
    unfold Aeneas.Std.IScalar.check_bounds
    rw [hnb]; norm_num only
    simp only [decide_eq_true_eq]
    have hpow2 : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
    rw [hpow2] at hsum1 hsum2
    exact ⟨by linarith [hsum1], hsum2⟩
  refine ⟨Aeneas.Std.IScalar.ofIntCore (a.val + b.val) ?_, ?_⟩
  · have hnb : IScalarTy.I64.numBits = 64 := rfl
    rw [hnb]; norm_num only
    exact ⟨hsum1, hsum2⟩
  · show Aeneas.Std.IScalar.add a b = ok _
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos hcb]
    rfl

/-- The value of the sum is the sum of the values, when no overflow occurs. -/
theorem add_ok_val_of_bound {a b : Std.I64}
    (ha1 : -(2 : ℤ) ^ 62 ≤ a.val) (ha2 : a.val ≤ 2 ^ 62 - 1)
    (hb1 : -(2 : ℤ) ^ 62 ≤ b.val) (hb2 : b.val ≤ 2 ^ 62 - 1) :
    ∃ c : Std.I64, a + b = ok c ∧ c.val = a.val + b.val := by
  have hsum1 : -(2 : ℤ) ^ 63 ≤ (a.val + b.val) := by nlinarith [ha1, hb1]
  have hsum2 : (a.val + b.val) < 2 ^ 63 := by nlinarith [ha2, hb2]
  have hcb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true := by
    have hnb : IScalarTy.I64.numBits = 64 := rfl
    unfold Aeneas.Std.IScalar.check_bounds
    rw [hnb]; norm_num only
    simp only [decide_eq_true_eq]
    have hpow2 : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
    rw [hpow2] at hsum1 hsum2
    exact ⟨by linarith [hsum1], hsum2⟩
  refine ⟨Aeneas.Std.IScalar.ofIntCore (a.val + b.val) ?_, ?_, ?_⟩
  · have hnb : IScalarTy.I64.numBits = 64 := rfl
    rw [hnb]; norm_num only
    exact ⟨hsum1, hsum2⟩
  · show Aeneas.Std.IScalar.add a b = ok _
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos hcb]
    rfl
  · show (Aeneas.Std.IScalar.ofIntCore (a.val + b.val) _).val = a.val + b.val
    have hlt : (a.val + b.val) < 2 ^ 64 := by nlinarith [hsum2]
    have hlt63 : (a.val + b.val) < 2 ^ 63 := by nlinarith [hsum2]
    have hge : -(2 : ℤ) ^ 63 ≤ (a.val + b.val) := hsum1
    unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
    have hnb : IScalarTy.I64.numBits = 64 := rfl
    simp only []
    -- goal: (⟨x', h⟩ : BitVec).toInt = a.bv.toInt + b.bv.toInt
    have hv1 : a.bv.toInt = a.val := rfl
    have hv2 : b.bv.toInt = b.val := rfl
    rw [hv1, hv2]
    set m : Nat := ((a.val + b.val) % 2 ^ 64).toNat with hm
    have htnval : BitVec.toNat
        ({ toFin := ⟨((a.val + b.val) % 2 ^ IScalarTy.I64.numBits).toNat,
            by rw [hnb]; omega⟩ } : BitVec IScalarTy.I64.numBits)
        = m := by rw [hm]; rfl
    have hmval : (m : ℤ) = a.val + b.val ∨ (m : ℤ) = a.val + b.val + 2 ^ 64 := by
      rcases le_or_gt 0 (a.val + b.val) with hpos | hneg
      · left; rw [hm]; omega
      · right
        rw [hm]
        have : (0 : ℤ) ≤ (a.val + b.val) % 2 ^ 64 := Int.emod_nonneg _ (by norm_num)
        have hb := Int.emod_lt_of_pos (a.val + b.val) (show (0:ℤ) < 2^64 by norm_num)
        omega
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [htnval]
    rcases le_or_gt 0 (a.val + b.val) with hpos | hneg
    · -- nonnegative: m = sum, condition true
      have hmv : (m : ℤ) = a.val + b.val := hmval.resolve_right (by omega)
      have hcond : 2 * m < 2 ^ IScalarTy.I64.numBits := by
        rw [hnb]; omega
      rw [if_pos hcond]; exact_mod_cast hmv
    · -- negative: m = sum + 2^64, condition false
      have hmv : (m : ℤ) = a.val + b.val + 2 ^ 64 := hmval.resolve_left (by omega)
      have hcond : ¬ 2 * m < 2 ^ IScalarTy.I64.numBits := by
        rw [hnb]; push_cast; omega
      rw [if_neg hcond, hnb]
      push_cast
      omega

end Aegis.LongestConsecutive.I64AddHelper

end -- Aegis.LongestConsecutive.Code.I64Add

section -- inlined from Aegis.LongestConsecutive.Code.Reach

/-!
# Reachability of `dfs`

This module proves that `Aegis.LongestConsecutive.dfs` always returns `ok`
whenever its integer operands stay within a fixed bound, so no
`Std.I64` overflow can occur.
-/

open Aeneas Aeneas.Std Result
open Aegis.LongestConsecutive

namespace Aegis.LongestConsecutive.Reach

/-- The node values of `node` all lie in `[-B, B]`. -/
def NodeValInBounds : Tree → ℤ → Prop
  | Tree.Null, _ => True
  | Tree.Node v l r, B =>
      (-B ≤ v.val ∧ v.val ≤ B) ∧ NodeValInBounds l B ∧ NodeValInBounds r B

/-- Height of a tree (number of nodes on the longest downward path). -/
def htree : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + max (htree l) (htree r)

/-- `NodeValInBounds` is monotone in the bound. -/
theorem NodeValInBounds.mono {node : Tree} {B B' : ℤ} (h : NodeValInBounds node B)
    (hBB' : B ≤ B') : NodeValInBounds node B' := by
  induction node with
  | Null => exact h
  | Node v l r ihl ihr =>
    obtain ⟨hv, hl, hr⟩ := h
    exact ⟨⟨by omega, by omega⟩, ihl (by omega), ihr (by omega)⟩

/-- If all integer operands of `dfs` stay within a fixed bound `B` (with
    `B + height ≤ 2^63 - 2`), then `dfs` returns a result. -/
theorem dfs_ok_of_bound :
    ∀ (node : Tree) (prev prev_len : Std.I64) (has_prev : Bool) (B : ℤ),
      0 ≤ B →
      -B ≤ prev.val → prev.val ≤ B →
      -B ≤ prev_len.val → prev_len.val ≤ B →
      NodeValInBounds node B →
      B + (htree node : ℤ) ≤ 2 ^ 62 - 2 →
      B ≤ 2 ^ 62 - 2 →
      ∃ v : Std.I64, dfs node prev has_prev prev_len = ok v := by
  intro node
  induction node with
  | Null =>
    intro prev prev_len has_prev B _ _ _ _ _ _ _ _
    exact ⟨0#i64, by simp only [dfs]⟩
  | Node v left right ihl ihr =>
    intro prev prev_len has_prev B hB0 hprev1 hprev2 hpl1 hpl2 hvals hBub hBub2
    obtain ⟨hvrange, hvl, hvr⟩ := hvals
    have h1val : (1#i64).val = 1 := by rfl
    have hpow : (-2 : ℤ) ^ 62 = 2 ^ 62 := by norm_num
    simp only [dfs]
    -- height facts for the children
    have hlheight : htree left < htree (Tree.Node v left right) := by
      simp only [htree]; omega
    have hrheight : htree right < htree (Tree.Node v left right) := by
      simp only [htree]; omega
    -- value range for children: v lies in `[-(B+1), B+1]`
    have hvrange' : -(B + 1) ≤ v.val ∧ v.val ≤ B + 1 := by omega
    cases has_prev with
    | false =>
      simp only [Bool.false_eq_true, ite_false, bind_ok]
      -- cur = 1#i64
      obtain ⟨lb, hlb⟩ := ihr v (1#i64) true (B + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (hvr.mono (by omega)) (by omega) (by omega)
      obtain ⟨rb, hrb⟩ := ihl v (1#i64) true (B + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (hvl.mono (by omega)) (by omega) (by omega)
      rw [hlb, hrb]
      simp only [bind_ok]
      by_cases pin : rb > (1#i64)
      · rw [if_pos pin]
        simp only [bind_ok]
        by_cases pout : lb > rb
        · exact ⟨lb, by rw [if_pos pout]⟩
        · exact ⟨rb, by rw [if_neg pout]⟩
      · rw [if_neg pin]
        simp only [bind_ok]
        by_cases pout : lb > (1#i64)
        · exact ⟨lb, by rw [if_pos pout]⟩
        · exact ⟨1#i64, by rw [if_neg pout]⟩
    | true =>
      simp only [ite_true]
      -- `prev + 1#i64` succeeds
      obtain ⟨i0, hi0⟩ : ∃ c : Std.I64, prev + (1#i64 : Std.I64) = ok c := by
        obtain ⟨c, hc⟩ := Aegis.LongestConsecutive.I64AddHelper.add_ok_of_bound
          (a := prev) (b := (1#i64 : Std.I64))
          (by nlinarith [hprev1, hBub2]) (by nlinarith [hprev2, hBub2])
          (by rw [h1val]; nlinarith [hB0]) (by rw [h1val]; nlinarith [hB0])
        exact ⟨c, hc⟩
      -- value equations for the two additions
      obtain ⟨plen0, hplen0, hplen0val⟩ :=
        Aegis.LongestConsecutive.I64AddHelper.add_ok_val_of_bound
          (a := prev_len) (b := (1#i64 : Std.I64))
          (by nlinarith [hpl1, hBub2]) (by nlinarith [hpl2, hBub2])
          (by rw [h1val]; nlinarith [hB0]) (by rw [h1val]; nlinarith [hB0])
      rw [hi0, hplen0]
      simp only [bind_ok]
      -- now `cur = if v = i0 then ok plen0 else ok 1#i64`
      by_cases hvi : v = i0
      · -- cur = ok plen0
        rw [if_pos hvi]
        simp only [bind_ok]
        -- recursive calls at bound B+1 with prev = v, prev_len = plen0
        obtain ⟨lb, hlb⟩ := ihr v plen0 true (B + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (hvr.mono (by omega)) (by omega) (by omega)
        obtain ⟨rb, hrb⟩ := ihl v plen0 true (B + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (hvl.mono (by omega)) (by omega) (by omega)
        rw [hlb, hrb]
        simp only [bind_ok]
        by_cases pin : rb > plen0
        · rw [if_pos pin]
          simp only [bind_ok]
          by_cases pout : lb > rb
          · exact ⟨lb, by rw [if_pos pout]⟩
          · exact ⟨rb, by rw [if_neg pout]⟩
        · rw [if_neg pin]
          simp only [bind_ok]
          by_cases pout : lb > plen0
          · exact ⟨lb, by rw [if_pos pout]⟩
          · exact ⟨plen0, by rw [if_neg pout]⟩
      · rw [if_neg hvi]
        simp only [bind_ok]
        -- cur = ok 1#i64
        obtain ⟨lb, hlb⟩ := ihr v (1#i64) true (B + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (hvr.mono (by omega)) (by omega) (by omega)
        obtain ⟨rb, hrb⟩ := ihl v (1#i64) true (B + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (hvl.mono (by omega)) (by omega) (by omega)
        rw [hlb, hrb]
        simp only [bind_ok]
        by_cases pin : rb > (1#i64)
        · rw [if_pos pin]
          simp only [bind_ok]
          by_cases pout : lb > rb
          · exact ⟨lb, by rw [if_pos pout]⟩
          · exact ⟨rb, by rw [if_neg pout]⟩
        · rw [if_neg pin]
          simp only [bind_ok]
          by_cases pout : lb > (1#i64)
          · exact ⟨lb, by rw [if_pos pout]⟩
          · exact ⟨1#i64, by rw [if_neg pout]⟩

end Aegis.LongestConsecutive.Reach

end -- Aegis.LongestConsecutive.Code.Reach

namespace AegisSpec.LongestConsecutive
open Aegis.LongestConsecutive

/-- The function returns a result r (i.e., it does not fail).
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive. -/
theorem spec_13 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64, longest_consecutive root = ok res := by
  -- Use the reachability lemma with bound `B = nodeCount root + 30000`.
  set B : ℤ := (nodeCount root : ℤ) + 30000 with hBdef
  have hncle : (nodeCount root : ℤ) ≤ 30000 := by exact_mod_cast hhi
  have hncpos : (0 : ℤ) ≤ (nodeCount root : ℤ) := by positivity
  -- `htree root ≤ nodeCount root`.
  have hheight : ∀ t : Tree, Reach.htree t ≤ nodeCount t := by
    intro t
    induction t with
    | Null => simp [Reach.htree, nodeCount]
    | Node v left right ihl ihr =>
      simp only [Reach.htree, nodeCount]
      omega
  -- every node value lies in `[-30000, 30000]`, hence in `[-B, B]`.
  have hvals : Reach.NodeValInBounds root B := by
    have hB30 : (30000 : ℤ) ≤ B := by rw [hBdef]; linarith
    have hVI : ∀ t : Tree, ValuesInRange t →
        Reach.NodeValInBounds t (30000 : ℤ) := by
      intro t
      induction t with
      | Null => intro _; exact trivial
      | Node v left right ihl ihr =>
        intro htval
        have hl : ValuesInRange left := fun x hx =>
          htval x (by simp [valueList, hx])
        have hr : ValuesInRange right := fun x hx =>
          htval x (by simp [valueList, hx])
        obtain ⟨hlv, hrv⟩ := htval v.val (by simp [valueList])
        refine ⟨⟨hlv, hrv⟩, ihl hl, ihr hr⟩
    have hroot := hVI root hval
    exact hroot.mono (by omega)
  have hB0 : (0 : ℤ) ≤ B := by rw [hBdef]; linarith
  have hBub2 : B ≤ 2 ^ 62 - 2 := by
    rw [hBdef]; nlinarith [hncle]
  have hhtree_ub : B + (Reach.htree root : ℤ) ≤ 2 ^ 62 - 2 := by
    have hh : (Reach.htree root : ℤ) ≤ (nodeCount root : ℤ) := by
      exact_mod_cast hheight root
    rw [hBdef]; nlinarith [hncle, hh]
  have hv0 : (0#i64 : Std.I64).val = 0 := rfl
  obtain ⟨v, hv⟩ := Reach.dfs_ok_of_bound root 0#i64 0#i64 false B
    hB0 (by rw [hv0]; omega) (by rw [hv0]; omega)
    (by rw [hv0]; omega) (by rw [hv0]; omega) hvals hhtree_ub hBub2
  exact ⟨v, by unfold longest_consecutive; rw [hv]⟩

theorem spec_13_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root), ∃ res : Std.I64, longest_consecutive root = ok res) := by
  sorry

/-- The function returns a result r and r = 1.
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive; for every node u in root and every child c of u, val(c) != val(u)+1. -/
theorem spec_14 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hnone : ∀ u ∈ nodeList root, ∀ c : Tree, ¬ ConsecStep u c) :
    ∃ res : Std.I64, longest_consecutive root = ok res ∧ res.val = 1 := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hnone : ∀ u ∈ nodeList root, ∀ c : Tree, ¬ ConsecStep u c), ∃ res : Std.I64, longest_consecutive root = ok res ∧ res.val = 1) := by
  sorry

end AegisSpec.LongestConsecutive
