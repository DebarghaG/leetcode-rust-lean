import Aegis.AddOneRow.Code.Funs

/-
Proof of `spec_11` (add-one-row-to-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.AddOneRow.add_one_row`

LeetCode problem `add-one-row-to-tree`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
  open Aegis.AddOneRow

  namespace AegisSpec.AddOneRow

  inductive Dir where

  | left : Dir

  | right : Dir
  deriving DecidableEq, Repr

  def getPath : Tree → List Dir → Option Tree
    | t, [] => some t
    | Tree.Null, _ :: _ => none
    | Tree.Node _ l _, Dir.left :: rest => getPath l rest
    | Tree.Node _ _ r, Dir.right :: rest => getPath r rest

  def height : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => 1 + max (height l) (height r)

  def size : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => 1 + size l + size r

  def valueOf : Tree → Option Std.I64
    | Tree.Null => none
    | Tree.Node v _ _ => some v

  def valuesOf : Tree → List ℤ
    | Tree.Null => []
    | Tree.Node v l r => v.val :: (valuesOf l ++ valuesOf r)

  def levelBelow : Tree → Nat → List Tree
    | Tree.Null, _ => []
    | Tree.Node v l r, 0 => [Tree.Node v l r]
    | Tree.Node _ l r, k + 1 => levelBelow l k ++ levelBelow r k

  def level (t : Tree) (k : Nat) : List Tree :=
    match k with
    | 0 => []
    | k + 1 => levelBelow t k

  def numAt (t : Tree) (k : Nat) : Nat := (level t k).length

  def nodeCount (t : Tree) (v : ℤ) : Nat := (valuesOf t).count v

  def ValuesInRange (lo hi : ℤ) : Tree → Prop
    | Tree.Null => True
    | Tree.Node v l r =>
        lo ≤ v.val ∧ v.val ≤ hi ∧ ValuesInRange lo hi l ∧ ValuesInRange lo hi r

  def insertRowAux : Tree → Std.I64 → Nat → Tree
    | Tree.Null, _, _ => Tree.Null
    | Tree.Node v l r, val, 0 =>
        Tree.Node v (Tree.Node val l Tree.Null) (Tree.Node val Tree.Null r)
    | Tree.Node v l r, val, k + 1 =>
        Tree.Node v (insertRowAux l val k) (insertRowAux r val k)

  def transform (root : Tree) (val : Std.I64) : Nat → Tree
    | 0 => root
    | 1 => Tree.Node val root Tree.Null
    | k + 2 => insertRowAux root val k

  /-- Whenever the function returns a result r, r is the tree obtained from root by the following unique transformation. If depth = 1, then r = Node(val, root, Null). If depth > 1, let S be the set of nodes of root at depth depth-1 (root depth 1; S is empty when depth-1 > height(root), where height(Null)=0 and height(Node(_,l,r))=1+max(height(l),height(r))). For every cur in S, let L and R be cur's left and right children in root. The transformation leaves every node not in S and every edge not incident from a node in S unchanged, and replaces cur's left child by Node(val, L, Null) and cur's right child by Node(val, Null, R). Thus each cur in S keeps its value and original depth, gets two new children of value val, the new left child has right child Null and left subtree L, and the new right child has left child Null and right subtree R. If S is empty, r = root.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. (No upper bound on depth is assumed; depth may exceed height(root)+1.) -/
  theorem spec_1 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r) :
      r = transform root val depth.val.toNat := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r), r = transform root val depth.val.toNat) := by
    sorry

  /-- For every root, val and depth satisfying the preconditions, the function returns a result r; it does not fail, panic, or overflow.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_2 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val) :
      ∃ r : Tree, add_one_row root val depth = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val), ∃ r : Tree, add_one_row root val depth = ok r) := by
    sorry

  /-- Whenever the function returns a result r, let size(t) be the number of Node constructors in t (size(Null)=0 and size(Node(_,l,r))=1+size(l)+size(r)). If depth = 1 then size(r) = size(root)+1. If depth > 1 then size(r) = size(root) + 2*c, where c is the number of nodes of root at depth depth-1 (c=0 if depth-1 > height(root)).
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_3 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r) :
      (depth.val = 1 → size r = size root + 1) ∧
        (1 < depth.val → size r = size root + 2 * numAt root (depth.val.toNat - 1)) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r), (depth.val = 1 → size r = size root + 1) ∧
          (1 < depth.val → size r = size root + 2 * numAt root (depth.val.toNat - 1))) := by
    sorry

  /-- Whenever the function returns a result r, let H = height(root), where height(Null)=0 and height(Node(_,l,r))=1+max(height(l),height(r)). If depth = 1 or (depth > 1 and depth <= H+1), then height(r) = H+1. If depth > H+1, then height(r) = H.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_4 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r) :
      ((depth.val = 1 ∨ (1 < depth.val ∧ depth.val ≤ (height root : ℤ) + 1)) →
          height r = height root + 1) ∧
        ((height root : ℤ) + 1 < depth.val → height r = height root) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r), ((depth.val = 1 ∨ (1 < depth.val ∧ depth.val ≤ (height root : ℤ) + 1)) →
            height r = height root + 1) ∧
          ((height root : ℤ) + 1 < depth.val → height r = height root)) := by
    sorry

  /-- Whenever the function returns a result r, for a tree t let N_t(k) be the number of nodes of t at depth k (root depth 1; N_t(k)=0 for k<1 or k>height(t)). If depth = 1, then N_r(1)=1 and N_r(k)=N_root(k-1) for every integer k >= 2. If depth > 1, then N_r(k)=N_root(k) for every 1 <= k < depth, N_r(depth)=2*N_root(depth-1), and N_r(k)=N_root(k-1) for every k > depth.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_5 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r) :
      ((depth.val = 1 →
          numAt r 1 = 1 ∧ (∀ k : Nat, 2 ≤ k → numAt r k = numAt root (k - 1))) ∧
        (1 < depth.val →
          (∀ k : Nat, 1 ≤ k → k < depth.val.toNat → numAt r k = numAt root k) ∧
            numAt r depth.val.toNat = 2 * numAt root (depth.val.toNat - 1) ∧
              (∀ k : Nat, depth.val.toNat < k → numAt r k = numAt root (k - 1)))) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r), ((depth.val = 1 →
            numAt r 1 = 1 ∧ (∀ k : Nat, 2 ≤ k → numAt r k = numAt root (k - 1))) ∧
          (1 < depth.val →
            (∀ k : Nat, 1 ≤ k → k < depth.val.toNat → numAt r k = numAt root k) ∧
              numAt r depth.val.toNat = 2 * numAt root (depth.val.toNat - 1) ∧
                (∀ k : Nat, depth.val.toNat < k → numAt r k = numAt root (k - 1))))) := by
    sorry

  /-- Whenever the function returns a result r, the following holds. If depth = 1, the root of r has value val. If depth > 1, every node of r at depth depth (root depth 1) has value val; if there are no such nodes this is vacuous.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_6 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r) :
      (depth.val = 1 → valueOf r = some val) ∧
        (1 < depth.val →
          ∀ t : Tree, t ∈ level r depth.val.toNat → valueOf t = some val) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r), (depth.val = 1 → valueOf r = some val) ∧
          (1 < depth.val →
            ∀ t : Tree, t ∈ level r depth.val.toNat → valueOf t = some val)) := by
    sorry

  /-- Whenever the function returns a result r and depth > 1, for every node cur of root at depth depth-1, let L be cur's left child in root (L may be Null). Let cur' be the node of r reached from the root by the same sequence of left/right child steps as cur. Then cur' exists, has the same value as cur, and cur' has left child Node(val, L, Null). Equivalently, the new left child has value val, its left subtree is exactly L, and its right child is Null.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_7 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r)
      (hdep : 1 < depth.val)
      (p : List Dir) (v : Std.I64) (L R : Tree)
      (hp : getPath root p = some (Tree.Node v L R))
      (hlen : p.length + 1 = depth.val.toNat - 1) :
      ∃ R' : Tree, getPath r p = some (Tree.Node v (Tree.Node val L Tree.Null) R') := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r)
        (hdep : 1 < depth.val)
        (p : List Dir) (v : Std.I64) (L R : Tree)
        (hp : getPath root p = some (Tree.Node v L R))
        (hlen : p.length + 1 = depth.val.toNat - 1), ∃ R' : Tree, getPath r p = some (Tree.Node v (Tree.Node val L Tree.Null) R')) := by
    sorry

  /-- Whenever the function returns a result r and depth > 1, for every node cur of root at depth depth-1, let R be cur's right child in root (R may be Null). Let cur' be the node of r reached from the root by the same sequence of left/right child steps as cur. Then cur' exists, has the same value as cur, and cur' has right child Node(val, Null, R). Equivalently, the new right child has value val, its left child is Null, and its right subtree is exactly R.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_8 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r)
      (hdep : 1 < depth.val)
      (p : List Dir) (v : Std.I64) (L R : Tree)
      (hp : getPath root p = some (Tree.Node v L R))
      (hlen : p.length + 1 = depth.val.toNat - 1) :
      ∃ L' : Tree, getPath r p = some (Tree.Node v L' (Tree.Node val Tree.Null R)) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r)
        (hdep : 1 < depth.val)
        (p : List Dir) (v : Std.I64) (L R : Tree)
        (hp : getPath root p = some (Tree.Node v L R))
        (hlen : p.length + 1 = depth.val.toNat - 1), ∃ L' : Tree, getPath r p = some (Tree.Node v L' (Tree.Node val Tree.Null R))) := by
    sorry

  /-- Whenever the function returns a result r and depth > 2, for every node cur of root at depth k with 1 <= k <= depth-2, let cur' be the node of r reached from the root by the same sequence of left/right child steps as cur. Then cur' exists and has the same value as cur. Also, if cur has a left child cL in root, then the left child of cur' in r is the node reached by the same step sequence as cL; if cur has no left child, neither does cur'. The same holds for the right child.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_9 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r)
      (hdep : 2 < depth.val)
      (p : List Dir) (v : Std.I64) (L R : Tree)
      (hp : getPath root p = some (Tree.Node v L R))
      (hlen : p.length + 1 ≤ depth.val.toNat - 2) :
      (∃ L' R' : Tree, getPath r p = some (Tree.Node v L' R')) ∧
        getPath r (p ++ [Dir.left]) = getPath root (p ++ [Dir.left]) ∧
          getPath r (p ++ [Dir.right]) = getPath root (p ++ [Dir.right]) := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r)
        (hdep : 2 < depth.val)
        (p : List Dir) (v : Std.I64) (L R : Tree)
        (hp : getPath root p = some (Tree.Node v L R))
        (hlen : p.length + 1 ≤ depth.val.toNat - 2), (∃ L' R' : Tree, getPath r p = some (Tree.Node v L' R')) ∧
          getPath r (p ++ [Dir.left]) = getPath root (p ++ [Dir.left]) ∧
            getPath r (p ++ [Dir.right]) = getPath root (p ++ [Dir.right])) := by
    sorry

  /-- Whenever the function returns a result r, for every integer v, let count(t,v) be the number of nodes of t with stored value v. If depth = 1 then count(r,v) = count(root,v) + (1 if v = val else 0). If depth > 1 and c is the number of nodes of root at depth depth-1, then count(r,v) = count(root,v) + (2*c if v = val else 0).
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_10 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r) :
      ((depth.val = 1 →
          ∀ v : ℤ, nodeCount r v = nodeCount root v + (if v = val.val then 1 else 0)) ∧
        (1 < depth.val →
          ∀ v : ℤ,
            nodeCount r v =
              nodeCount root v +
                (if v = val.val then 2 * numAt root (depth.val.toNat - 1) else 0))) := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r), ((depth.val = 1 →
            ∀ v : ℤ, nodeCount r v = nodeCount root v + (if v = val.val then 1 else 0)) ∧
          (1 < depth.val →
            ∀ v : ℤ,
              nodeCount r v =
                nodeCount root v +
                  (if v = val.val then 2 * numAt root (depth.val.toNat - 1) else 0)))) := by
    sorry

  /-- Structural clone of a tree. -/
  def pClone : Tree → Tree
    | Tree.Null => Tree.Null
    | Tree.Node v l r => Tree.Node v (pClone l) (pClone r)

  /-- The scalar value of `c + 1` when no overflow occurs. -/
  private theorem scalar_add_one_eq (c : Std.I64) (h : c.val + 1 ≤ IScalar.cMax IScalarTy.I64) :
      ∃ s : Std.I64, (c + 1#i64 : Result (Std.I64)) = ok s ∧ s.val = c.val + 1 := by
    refine ⟨Aeneas.Std.I64.ofInt (c.val + 1) ?_, ?_, ?_⟩
    · have hmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := by decide
      have hmin : IScalar.cMin IScalarTy.I64 = -(2^63) := by decide
      have hlt : c.val < 2^63 := by
        have := BitVec.toInt_lt (x := c.bv); simpa using this
      have hle : -(2^63) ≤ c.val := by
        have := BitVec.le_toInt (x := c.bv); simpa using this
      rw [hmax] at h; rw [hmin]; omega
    · have hmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := by decide
      have hlt : c.val < 2^63 := by
        have := BitVec.toInt_lt (x := c.bv); simpa using this
      have hle : -(2^63) ≤ c.val := by
        have := BitVec.le_toInt (x := c.bv); simpa using this
      unfold Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalar.add
      show Aeneas.Std.IScalar.tryMk _ _ = ok _
      unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
      have hb : IScalar.check_bounds IScalarTy.I64 (c.val + (1#i64 : Std.I64).val) = true := by
        have hmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := by decide
        have hv : (1#i64 : Std.I64).val = 1 := by decide
        have hlt : c.val < 2^63 := by
          have := BitVec.toInt_lt (x := c.bv); simpa using this
        have hle : -(2^63) ≤ c.val := by
          have := BitVec.le_toInt (x := c.bv); simpa using this
        simp only [IScalar.check_bounds, hv]
        have hn : IScalarTy.I64.numBits - 1 = 63 := by
          have : IScalarTy.I64.numBits = 64 := by decide
          omega
        rw [hn, decide_eq_true_eq]
        constructor <;> omega
      rw [dif_pos hb]
      rfl
    · exact Aeneas.Std.IScalar.ofInt_val_eq _

 /-- If `c + 1` succeeds (is `ok`), its value is `c.val + 1`, with no overflow assumption. -/
  private theorem scalar_add_one_ok_val (c : Std.I64) (i : Std.I64)
      (hi : (c + 1#i64 : Result (Std.I64)) = ok i) : i.val = c.val + 1 := by
    have hi2 : Aeneas.Std.IScalar.add c (1#i64) = ok i := hi
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk
      Aeneas.Std.IScalar.tryMkOpt at hi2
    have hv : (1#i64 : Std.I64).val = 1 := by decide
    have hlt : c.val < 2^63 := by
      have := BitVec.toInt_lt (x := c.bv); simpa using this
    have hle : -(2^63) ≤ c.val := by
      have := BitVec.le_toInt (x := c.bv); simpa using this
    have hmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := by decide
    have hn : IScalarTy.I64.numBits - 1 = 63 := by
      have : IScalarTy.I64.numBits = 64 := by decide
      omega
    by_cases hb : IScalar.check_bounds IScalarTy.I64 (c.val + (1#i64 : Std.I64).val) = true
    · rw [dif_pos hb] at hi2
      have heq : i = Aeneas.Std.I64.ofIntCore (c.val + (1#i64 : Std.I64).val) _ :=
        (ok.injEq.mp hi2).symm
      rw [heq, Aeneas.Std.I64.ofInt_val_eq, hv]
    · rw [dif_neg hb] at hi2
      exact absurd hi2 (by simp)

 /-- If `c + 1` would overflow, it cannot be `ok`. -/
  private theorem scalar_add_one_not_ok_overflow (c : Std.I64) (i : Std.I64)
      (hov : ¬ (c.val + 1 ≤ IScalar.cMax IScalarTy.I64)) :
      ¬ ((c + 1#i64 : Result (Std.I64)) = ok i) := by
    intro hi
    have hi2 : Aeneas.Std.IScalar.add c (1#i64) = ok i := hi
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk
      Aeneas.Std.IScalar.tryMkOpt at hi2
    have hv : (1#i64 : Std.I64).val = 1 := by decide
    have hlt : c.val < 2^63 := by
      have := BitVec.toInt_lt (x := c.bv); simpa using this
    have hle : -(2^63) ≤ c.val := by
      have := BitVec.le_toInt (x := c.bv); simpa using this
    have hmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := by decide
    have hn : IScalarTy.I64.numBits - 1 = 63 := by
      have : IScalarTy.I64.numBits = 64 := by decide
      omega
    by_cases hb : IScalar.check_bounds IScalarTy.I64 (c.val + (1#i64 : Std.I64).val) = true
    · rw [dif_pos hb] at hi2
      apply hov
      simp only [IScalar.check_bounds, hv] at hb
      rw [hn, decide_eq_true_eq] at hb
      have := hb.2
      omega
    · rw [dif_neg hb] at hi2
      exact absurd hi2 (by simp)

 /-- If `c + 1` would overflow, it reduces to an error. -/
  private theorem scalar_add_one_eq_fail_overflow (c : Std.I64)
      (hov : ¬ (c.val + 1 ≤ IScalar.cMax IScalarTy.I64)) :
      (c + 1#i64 : Result (Std.I64)) = fail integerOverflow := by
    show Aeneas.Std.IScalar.add c (1#i64) = fail integerOverflow
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk
      Aeneas.Std.IScalar.tryMkOpt
    have hv : (1#i64 : Std.I64).val = 1 := by decide
    have hlt : c.val < 2^63 := by
      have := BitVec.toInt_lt (x := c.bv); simpa using this
    have hle : -(2^63) ≤ c.val := by
      have := BitVec.le_toInt (x := c.bv); simpa using this
    have hmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := by decide
    have hn : IScalarTy.I64.numBits - 1 = 63 := by
      have : IScalarTy.I64.numBits = 64 := by decide
      omega
    have hb : ¬ IScalar.check_bounds IScalarTy.I64 (c.val + (1#i64 : Std.I64).val) = true := by
      simp only [IScalar.check_bounds, hv]
      rw [hn, decide_eq_true_eq]
      intro hcontra
      apply hov
      rw [hmax]
      have := hcontra.2
      omega
    rw [dif_neg hb]
    rfl

  /-- Structural clone of a tree (mirrors `clone_tree`). -/
  private def plainClone : Tree → Tree
    | Tree.Null => Tree.Null
    | Tree.Node v l r => Tree.Node v (plainClone l) (plainClone r)

  /-- Plain-tree mirror of `add_helper`, parametrized by `depth` and `cur_depth` as naturals. -/
  private def plainHelper : Tree → Std.I64 → Nat → Nat → Tree
    | Tree.Null, _, _, _ => Tree.Null
    | Tree.Node v l r, val, depth, cd =>
        if cd + 1 = depth then
          Tree.Node v (Tree.Node val (plainClone l) Tree.Null) (Tree.Node val Tree.Null (plainClone r))
        else
          Tree.Node v (plainHelper l val depth (cd + 1)) (plainHelper r val depth (cd + 1))

 /-- `clone_tree` returns a structural clone. -/
  private theorem clone_tree_eq (t : Tree) : clone_tree t = ok (plainClone t) := by
    induction t using Tree.rec with
    | Null => rw [clone_tree.eq_def]; rfl
    | Node v l r ihl ihr =>
      conv_lhs => rw [clone_tree.eq_def]
      show (clone_tree l >>= fun t1 => clone_tree r >>= fun t2 => ok (Tree.Node v t1 t2)) = _
      rw [ihl, ihr]
      simp only [bind_tc_ok]
      rfl

/-- Extraction: if `a >>= f = ok s`, then `a = ok y` for some `y` with `f y = ok s`. -/
  private theorem result_bind_ok {α β : Type u} (a : Result α) (f : α → Result β) (s : β)
      (hs : (a >>= f) = ok s) : ∃ y, a = ok y ∧ f y = ok s := by
    revert hs
    induction a using Aeneas.Std.Result.cases
    · intro hs; refine ⟨_, rfl, ?_⟩; rw [bind_tc_ok] at hs; exact hs
    · intro hs; exact absurd hs (by simp)
    · intro hs; exact absurd hs (by simp)

 /-- Structural characterization of `add_helper` via the plain mirror. -/
  private theorem add_helper_eq :
      ∀ (t : Tree) (val depth : Std.I64) (cur_depth : Std.I64) (s : Tree),
        0 ≤ cur_depth.val →
        add_helper t val depth cur_depth = ok s →
          s = plainHelper t val depth.val.toNat cur_depth.val.toNat := by
    intro t val depth
    induction t using Tree.rec with
    | Null =>
      intro cur_depth s hpos hs
      have : s = Tree.Null := by
        have h0 : add_helper Tree.Null val depth cur_depth = ok Tree.Null := by
          rw [add_helper.eq_def]
        rw [h0] at hs
        exact (ok.injEq.mp hs).symm
      rw [this]; rfl
    | Node v l r ihl ihr =>
      intro cur_depth s hpos hs
      rw [add_helper.eq_def] at hs
      have hs2 : (cur_depth + 1#i64 >>= fun i =>
          if i = depth then
            (clone_tree l >>= fun t1 => clone_tree r >>= fun t2 =>
              ok (Tree.Node v (Tree.Node val t1 Tree.Null) (Tree.Node val Tree.Null t2)))
          else
            (add_helper l val depth i >>= fun t1 => add_helper r val depth i >>= fun t2 =>
              ok (Tree.Node v t1 t2))) = ok s := hs
      clear hs
      by_cases hov : cur_depth.val + 1 ≤ IScalar.cMax IScalarTy.I64
      · obtain ⟨i, hcur, hiv⟩ := scalar_add_one_eq cur_depth hov
        rw [hcur, bind_tc_ok] at hs2
        have hivn : i.val = cur_depth.val.toNat + 1 := by
          have hc : (cur_depth.val.toNat : ℤ) = cur_depth.val := by
            omega
          omega
        by_cases hid : i = depth
        · -- transform branch
          rw [if_pos hid] at hs2
          have hdepth_eq : depth.val.toNat = cur_depth.val.toNat + 1 := by
            have hival : i.val = depth.val := by rw [hid]
            omega
          have hcl : plainHelper (Tree.Node v l r) val depth.val.toNat cur_depth.val.toNat
              = Tree.Node v (Tree.Node val (plainClone l) Tree.Null)
                  (Tree.Node val Tree.Null (plainClone r)) := by
            unfold plainHelper
            rw [if_pos hdepth_eq.symm]
          rw [hdepth_eq] at hcl ⊢
          rw [hcl]
          -- reduce hs2 via clone_tree_eq
          have hcll := clone_tree_eq l
          have hclr := clone_tree_eq r
          rw [hcll, hclr] at hs2
          simp only [bind_tc_ok] at hs2
          exact (ok.injEq.mp hs2).symm
        · -- recursion branch
          rw [if_neg hid] at hs2
          -- hs2 : (let t1 ← add_helper l .. i; let t2 ← add_helper r .. i; ok (Node v t1 t2)) = ok s
          obtain ⟨t1, hl, ht1⟩ := result_bind_ok (add_helper l val depth i)
            (fun t => add_helper r val depth i >>= fun t2 => ok (Tree.Node v t t2)) s hs2
          obtain ⟨t2, hr, ht2⟩ := result_bind_ok (add_helper r val depth i)
            (fun t2 => ok (Tree.Node v t1 t2)) s ht1
          have hipos : 0 ≤ i.val := by omega
          have hpl := ihl i t1 hipos hl
          have hpr := ihr i t2 hipos hr
          have hsval : Tree.Node v t1 t2 = s := ok.injEq.mp ht2
          have hivn2 : i.val.toNat = cur_depth.val.toNat + 1 := by omega
          have hgoal : s = Tree.Node v (plainHelper l val depth.val.toNat (cur_depth.val.toNat + 1))
              (plainHelper r val depth.val.toNat (cur_depth.val.toNat + 1)) := by
            rw [← hsval, hpl, hpr, hivn2]
          have hne : ¬ (cur_depth.val.toNat + 1 = depth.val.toNat) := by
            intro hc
            apply hid
            apply IScalar.val_eq_imp
            -- goal: i.val = depth.val
            have hdlo : (0 : ℤ) ≤ depth.val := by
              by_contra hneg
              push_neg at hneg
              have : depth.val.toNat = 0 := by omega
              omega
            omega
          rw [hgoal]
          have hrhs : plainHelper (Tree.Node v l r) val depth.val.toNat cur_depth.val.toNat
              = Tree.Node v (plainHelper l val depth.val.toNat (cur_depth.val.toNat + 1))
                  (plainHelper r val depth.val.toNat (cur_depth.val.toNat + 1)) := by
            rw [plainHelper, if_neg hne]
          rw [hrhs]
      · -- overflow: contradiction.
        have hfail := scalar_add_one_eq_fail_overflow cur_depth hov
        rw [hfail, bind_tc_fail] at hs2
        exact absurd hs2 (by simp)

  /-- `plainClone` preserves the full tree structure (including values). -/
  private theorem plainClone_eq_self (t : Tree) : plainClone t = t := by
    induction t using Tree.rec with
    | Null => rfl
    | Node v l r ihl ihr =>
      show Tree.Node v (plainClone l) (plainClone r) = _
      rw [ihl, ihr]

  /-- Descending a path in `plainClone t` reaches the same node as in `t`. -/
  private theorem plainClone_getPath (t : Tree) (p : List Dir) (y : Tree) :
      getPath (plainClone t) p = some y ↔ getPath t p = some y := by
    induction p generalizing t with
    | nil =>
      simp only [getPath, plainClone_eq_self]
    | cons d rest ih =>
      cases t with
      | Null => simp [getPath, plainClone_eq_self]
      | Node v l r =>
        cases d with
        | left =>
          simp only [getPath, plainClone_eq_self]
        | right =>
          simp only [getPath, plainClone_eq_self]

  /-- While no transform depth is reached, descending in `plainHelper` mirrors the
    descent in the original tree, ending at the `plainHelper` of the target node. -/
  private theorem plainHelper_descent :
      ∀ (val : Std.I64) (D cd : Nat) (t : Tree) (p : List Dir) (y : Tree),
        (∀ k < p.length, cd + k ≠ D - 1) →
        getPath t p = some y →
        getPath (plainHelper t val D cd) p
          = some (plainHelper y val D (cd + p.length)) := by
    intro val D cd
    intro t p y
    induction p generalizing cd t y with
    | nil =>
      intro hlen hp
      show getPath (plainHelper t val D cd) [] = some (plainHelper y val D (cd + 0))
      simp only [getPath]
      have hty : t = y := by simpa [getPath] using hp
      rw [hty, Nat.add_zero]
    | cons d rest ih =>
      intro hlen hp
      cases t with
      | Null => simp [getPath] at hp
      | Node v l r =>
        have hcd0 : cd ≠ D - 1 := by
          have := hlen 0 (by simp); simpa using this
        have hne : ¬ (cd + 1 = D) := by omega
        -- plainHelper (Node v l r) val D cd = Node v (plainHelper l (cd+1)) (plainHelper r (cd+1))
        have hph : plainHelper (Tree.Node v l r) val D cd
            = Tree.Node v (plainHelper l val D (cd + 1)) (plainHelper r val D (cd + 1)) := by
          rw [plainHelper, if_neg hne]
        cases d with
        | left =>
          rw [hph]
          simp only [getPath] at hp ⊢
          have hlen_eq : cd + (Dir.left :: rest).length = (cd + 1) + rest.length := by
            simp only [List.length_cons]; omega
          rw [hlen_eq]
          refine ih (cd + 1) l y ?_ hp
          intro k hk
          have := hlen (k + 1) (by simp [hk])
          omega
        | right =>
          rw [hph]
          simp only [getPath] at hp ⊢
          have hlen_eq : cd + (Dir.right :: rest).length = (cd + 1) + rest.length := by
            simp only [List.length_cons]; omega
          rw [hlen_eq]
          refine ih (cd + 1) r y ?_ hp
          intro k hk
          have := hlen (k + 1) (by simp [hk])
          omega

  /-- Forward decomposition of `getPath` on an appended path. -/
  private theorem getPath_append_some {t : Tree} {p q : List Dir} {w : Tree}
      (h : getPath t (p ++ q) = some w) :
      ∃ u, getPath t p = some u ∧ getPath u q = some w := by
    induction p generalizing t with
    | nil =>
      refine ⟨t, ?_, ?_⟩
      · simp only [getPath]
      · exact h
    | cons d rest ih =>
      cases t with
      | Null => simp [getPath] at h
      | Node v l r =>
        cases d with
        | left =>
          simp only [List.cons_append, getPath] at h
          obtain ⟨u, hl, hq⟩ := ih (t := l) h
          exact ⟨u, by simpa [getPath] using hl, hq⟩
        | right =>
          simp only [List.cons_append, getPath] at h
          obtain ⟨u, hl, hq⟩ := ih (t := r) h
          exact ⟨u, by simpa [getPath] using hl, hq⟩

  /-- Building an appended-path descent from its two pieces. -/
  private theorem getPath_append_some_eq {t u w : Tree} {p q : List Dir}
      (hp : getPath t p = some u) (hq : getPath u q = some w) :
      getPath t (p ++ q) = some w := by
    induction p generalizing t with
    | nil =>
      -- here hp : getPath t [] = some u, so u = t
      have hut : u = t := by simpa [getPath] using hp.symm
      subst hut
      simpa [getPath] using hq
    | cons d rest ih =>
      cases t with
      | Null => simp [getPath] at hp
      | Node v l r =>
        cases d with
        | left =>
          simp only [List.cons_append, getPath] at hp ⊢
          exact ih (t := l) (by simpa [getPath] using hp)
        | right =>
          simp only [List.cons_append, getPath] at hp ⊢
          exact ih (t := r) (by simpa [getPath] using hp)

  /-- The transform step: at `cd + 1 = D`, descending two copies of `s0` from
    `plainHelper (Node v l r) val D cd` lands in `plainClone` of the chosen child. -/
  private theorem plainHelper_transform_step (val : Std.I64) (D : Nat) (v : Std.I64)
      (l r : Tree) (cd : Nat) (hcd : cd + 1 = D) (s0 : Dir) (rest : List Dir) :
      getPath (plainHelper (Tree.Node v l r) val D cd) (s0 :: s0 :: rest)
        = getPath (plainClone (if s0 = Dir.left then l else r)) rest := by
    have hph : plainHelper (Tree.Node v l r) val D cd
        = Tree.Node v (Tree.Node val (plainClone l) Tree.Null)
            (Tree.Node val Tree.Null (plainClone r)) := by
      rw [plainHelper, if_pos hcd]
    rcases s0 with _ | _
    · -- s0 = left
      simp only [hph, getPath, if_pos rfl, if_true]
    · -- s0 = right
      simp only [hph, getPath, show (Dir.right ≠ Dir.left) from by decide, if_false]

  /-- Whenever the function returns a result r and depth > 1, for every node x of root at depth k >= depth, x appears in r at depth k+1 with the same value. More precisely, let cur be the ancestor of x at depth depth-1, and write the path from cur to x as s0,s1,...,s_{k-depth}, where each s_i is L or R. Then the path from cur to x in r is s0,s0,s1,...,s_{k-depth}: the first step goes to the new val child, the second step goes back to the original child subtree, and the remaining steps are unchanged. All parent-child links inside the original subtrees below the new row are unchanged.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_11 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r)
      (hdep : 1 < depth.val)
      (pref : List Dir) (s0 : Dir) (rest : List Dir) (x : Tree)
      (hlen : pref.length = depth.val.toNat - 2)
      (hx : getPath root (pref ++ [s0] ++ rest) = some x) :
      getPath r (pref ++ [s0, s0] ++ rest) = some x := by
    set D := depth.val.toNat with hD
    -- depth ≠ 1 since 1 < depth.val
    have hdepth_ne : depth ≠ 1#i64 := by
      intro hc; rw [hc] at hdep; simp at hdep
    -- unfold add_one_row to add_helper
    have hrow : add_one_row root val depth = add_helper root val depth 1#i64 := by
      unfold add_one_row
      rw [if_neg hdepth_ne]
    -- characterize r via add_helper_eq with cur_depth = 1
    have hr_eq : r = plainHelper root val D (1#i64).val.toNat := by
      rw [hrow] at hr
      exact add_helper_eq root val depth (1#i64) r (by norm_num) hr
    have hone : (1#i64 : Std.I64).val.toNat = 1 := by decide
    rw [hone] at hr_eq
    rw [hr_eq]
    -- decompose hx along pref
    obtain ⟨y, hpy, hyrest⟩ := getPath_append_some (p := pref) (q := [s0] ++ rest)
      (by simpa using hx)
    -- decompose hyrest along [s0]
    obtain ⟨yL, hs0step, hxrest⟩ := getPath_append_some (p := [s0]) (q := rest)
      (by simpa using hyrest)
    -- y is a Node (else hyrest is none)
    cases y with
    | Null => simp [getPath] at hyrest
    | Node v l r =>
      -- the descent condition: no intermediate depth hits D-1
      have hcond : ∀ k < pref.length, (1 : Nat) + k ≠ D - 1 := by
        intro k hk
        rw [hlen] at hk
        omega
      -- descent along pref reaches plainHelper y at cd = 1 + pref.length
      have hdesc := plainHelper_descent val D 1 root pref (Tree.Node v l r) hcond hpy
      -- 1 + pref.length = D - 1
      have hlen_eq : 1 + pref.length = D - 1 := by
        rw [hlen]; omega
      rw [hlen_eq] at hdesc
      -- expand plainHelper (Node v l r) val D (D-1) at cd = D-1
      have hDpos : (D - 1) + 1 = D := by omega
      have hstep := plainHelper_transform_step val D v l r (D - 1) hDpos s0 rest
      -- combine: path through r.  First rewrite the target path shape.
      have hpath : (pref ++ [s0, s0] ++ rest)
          = pref ++ (s0 :: s0 :: rest) := by
        rw [List.append_assoc]
        congr 1
      rw [hpath]
      refine getPath_append_some_eq
        (t := plainHelper root val D 1)
        (u := plainHelper (Tree.Node v l r) val D (D - 1))
        (q := s0 :: s0 :: rest)
        hdesc ?_
      · rw [hstep]
        cases s0 with
        | left =>
          have hyL : yL = l := by simpa [getPath] using hs0step.symm
          rw [hyL] at hxrest
          simp only [if_pos rfl]
          exact (plainClone_getPath (l) rest x).mpr hxrest
        | right =>
          have hyL : yL = r := by simpa [getPath] using hs0step.symm
          rw [hyL] at hxrest
          simp only [show (Dir.right ≠ Dir.left) from by decide, if_false]
          exact (plainClone_getPath (r) rest x).mpr hxrest

  theorem spec_11_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r)
        (hdep : 1 < depth.val)
        (pref : List Dir) (s0 : Dir) (rest : List Dir) (x : Tree)
        (hlen : pref.length = depth.val.toNat - 2)
        (hx : getPath root (pref ++ [s0] ++ rest) = some x), getPath r (pref ++ [s0, s0] ++ rest) = some x) := by
    sorry

  /-- Whenever the function returns a result r and depth > 1, let c be the number of nodes of root at depth depth-1. If c > 0, then r has exactly 2*c nodes at depth depth, all of value val; in particular r contains at least two distinct nodes with value val at depth depth.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_12 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r)
      (hdep : 1 < depth.val)
      (hpos : 0 < numAt root (depth.val.toNat - 1)) :
      numAt r depth.val.toNat = 2 * numAt root (depth.val.toNat - 1) ∧
        (∀ t : Tree, t ∈ level r depth.val.toNat → valueOf t = some val) ∧
          2 ≤ numAt r depth.val.toNat := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r)
        (hdep : 1 < depth.val)
        (hpos : 0 < numAt root (depth.val.toNat - 1)), numAt r depth.val.toNat = 2 * numAt root (depth.val.toNat - 1) ∧
          (∀ t : Tree, t ∈ level r depth.val.toNat → valueOf t = some val) ∧
            2 ≤ numAt r depth.val.toNat) := by
    sorry

  end AegisSpec.AddOneRow
