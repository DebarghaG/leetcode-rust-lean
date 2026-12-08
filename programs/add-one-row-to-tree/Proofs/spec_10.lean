import Aegis.AddOneRow.Code.Funs

/-
Proof of `spec_10` (add-one-row-to-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.AddOneRow.add_one_row`

LeetCode problem `add-one-row-to-tree`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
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

  /-- Helper: `numAt` recursion for a node at depth indices `k+2`. -/
  lemma numAt_node (v : Std.I64) (l r : Tree) (k : Nat) :
      numAt (Tree.Node v l r) (k + 2) = numAt l (k + 1) + numAt r (k + 1) := by
    simp only [numAt, level, levelBelow, List.length_append]

  /-- Helper: `nodeCount` of `insertRowAux`. Each node at depth `k+1` of `t`
    gets two new children of value `val`. -/
  lemma nodeCount_insertRowAux (t : Tree) (val : Std.I64) (k : Nat) (v : ℤ) :
      nodeCount (insertRowAux t val k) v
        = nodeCount t v + (if v = val.val then 2 * numAt t (k + 1) else 0) := by
    induction t generalizing k val with
    | Null =>
        simp only [insertRowAux, nodeCount, valuesOf, numAt, level, List.count_nil,
          add_zero]
        split <;> rfl
    | Node v l r ihl ihr =>
        cases k with
        | zero =>
            simp only [insertRowAux, nodeCount, valuesOf, List.count_cons,
              List.count_append, List.count_nil, add_zero]
            have hn : numAt (Tree.Node v l r) (0 + 1) = 1 := by
              simp [numAt, level, levelBelow]
            rw [hn]
            simp only [beq_iff_eq]
            split_ifs <;> omega
        | succ k =>
            have hL := ihl val k
            have hR := ihr val k
            simp only [insertRowAux, nodeCount, valuesOf, List.count_cons,
              List.count_append] at hL hR ⊢
            rw [numAt_node]
            rw [hL, hR]
            split_ifs <;> ring

  /-- Helper: `nodeCount` of the `depth = 1` transformation. -/
  lemma nodeCount_transform_one (root : Tree) (val : Std.I64) (v : ℤ) :
      nodeCount (Tree.Node val root Tree.Null) v
        = nodeCount root v + (if v = val.val then 1 else 0) := by
    simp only [nodeCount, valuesOf, List.count_cons, List.count_append,
      List.count_nil, add_zero]
    simp only [beq_iff_eq]
    split_ifs <;> omega

  -- KEY scalar lemmas



  -- increment reduces to tryMk
  lemma scalar_add_one (c : IScalar IScalarTy.I64) :
      (c + 1#i64 : Result (IScalar IScalarTy.I64))
        = IScalar.tryMk IScalarTy.I64 (c.val + 1) := rfl

  -- tryMk of an in-range value is ok with that value
  lemma tryMk_in_range (x : ℤ) (h : -2 ^ (64 - 1) ≤ x ∧ x < 2 ^ (64 - 1)) :
      IScalar.tryMk IScalarTy.I64 x
        = ok (IScalar.ofIntCore x (by
            simpa [IScalarTy.numBits] using h)) := by
    show ofOption (IScalar.tryMkOpt IScalarTy.I64 x) Error.integerOverflow = _
    unfold IScalar.tryMkOpt
    have hcb : IScalar.check_bounds IScalarTy.I64 x = true := by
      simp only [IScalar.check_bounds]
      rw [decide_eq_true_eq]
      simpa [IScalarTy.numBits] using h
    rw [dif_pos hcb]
    rfl

  -- value of ofIntCore is the integer itself (in range)
  lemma ofIntCore_val (x : ℤ) (h : -2 ^ (64 - 1) ≤ x ∧ x < 2 ^ (64 - 1)) :
      (IScalar.ofIntCore (ty := IScalarTy.I64) x h).val = x := by
    show BitVec.toInt (IScalar.ofIntCore (ty := IScalarTy.I64) x h).bv = x
    have hbv : (IScalar.ofIntCore (ty := IScalarTy.I64) x h).bv
        = BitVec.ofInt 64 x := rfl
    rw [hbv]
    exact BitVec.toInt_ofInt_eq_self (by norm_num)
      (by simpa [IScalarTy.numBits] using h.1)
      (by simpa [IScalarTy.numBits] using h.2)



  /-- Helper: `clone_tree` is the identity. -/
  lemma clone_tree_eq (t : Tree) : clone_tree t = ok t := by
    induction t with
    | Null => simp [clone_tree]
    | Node v l r ihl ihr =>
        simp only [clone_tree, ihl, ihr, bind_ok]

  -- Characterise Std.I64 equality via values.
  lemma stdI64_eq_iff (d e : Std.I64) :
      (d = e) ↔ (d.val = e.val) := by
    exact?

  -- value of the monadic increment
  lemma scalar_add_one_val (c : Std.I64)
      (h : -2 ^ (64 - 1) ≤ c.val + 1 ∧ c.val + 1 < 2 ^ (64 - 1)) :
      ∀ (i : Std.I64), (c + 1#i64 = ok i) → i.val = c.val + 1 := by
    intro i hi
    rw [scalar_add_one, tryMk_in_range _ h] at hi
    rw [Result.ok.injEq] at hi
    rw [← hi, ofIntCore_val _ h]



  -- the monadic increment is ok with the expected value (in range)
  lemma scalar_add_one_ok (c : Std.I64)
      (h : -2 ^ (64 - 1) ≤ c.val + 1 ∧ c.val + 1 < 2 ^ (64 - 1)) :
      (c + 1#i64) = ok (IScalar.ofIntCore (c.val + 1) (by
        simpa [IScalarTy.numBits] using h)) := by
    rw [scalar_add_one, tryMk_in_range _ h]

  -- Main structural relation: `add_helper t val depth d` produces
  -- `insertRowAux t val (n-1)` when the gap `depth - d` equals `n ≥ 1`.
  lemma add_helper_eq :
      ∀ (n : Nat) (t : Tree) (val : Std.I64) (depth d : Std.I64),
        1 ≤ n → d.val.toNat + n = depth.val.toNat → depth.val < 2 ^ 63 →
        0 ≤ d.val →
        add_helper t val depth d = ok (insertRowAux t val (n - 1)) := by
    intro n
    induction n with
    | zero => intro t val depth d hn hsum _ _; omega
    | succ m ih =>
        intro t val depth d hn hsum hdeep hdnonneg
        cases t with
        | Null =>
            show add_helper Tree.Null val depth d = ok Tree.Null
            simp [add_helper]
        | Node v l r =>
            -- value conversions
            have hdv : d.val = (d.val.toNat : ℤ) := (Int.toNat_of_nonneg hdnonneg).symm
            have hdv2 : depth.val = (depth.val.toNat : ℤ) :=
              (Int.toNat_of_nonneg (by omega)).symm
            -- the increment value is in range (no overflow since d.val < depth ≤ 2^63-1)
            have hdhi : d.val < 2 ^ 63 := by omega
            have hrange : -2 ^ (64 - 1) ≤ d.val + 1 ∧ d.val + 1 < 2 ^ (64 - 1) := by
              constructor <;> omega
            -- the increment equals ok with value d.val + 1
            set i0 : Std.I64 := IScalar.ofIntCore (d.val + 1) (by
              simpa [IScalarTy.numBits] using hrange) with hi0def
            have hi0val : i0.val = d.val + 1 := by
              rw [hi0def]; exact ofIntCore_val _ hrange
            have hi0nonneg : 0 ≤ i0.val := by rw [hi0val]; omega
            have hadd : (d + 1#i64) = ok i0 := by
              rw [scalar_add_one_ok d hrange]
            -- unfold the Node step
            have hunfold : add_helper (Tree.Node v l r) val depth d
                = (do
                    let i ← d + 1#i64
                    if i = depth then
                        do let t1 ← clone_tree l
                           let t2 ← clone_tree r
                           ok (Tree.Node v (Tree.Node val t1 Tree.Null) (Tree.Node val Tree.Null t2))
                    else
                        do let t1 ← add_helper l val depth i
                           let t2 ← add_helper r val depth i
                           ok (Tree.Node v t1 t2)) := by
              conv_lhs => rw [add_helper]
            rw [hunfold, hadd]
            simp only [bind_ok]
            by_cases hcase : i0 = depth
            · -- base case: i0 = depth, so gap m+1 means depth.val = d.val + 1, m = 0
              rw [if_pos hcase]
              have hdepth_eq : depth.val = d.val + 1 := by
                rw [← hi0val, hcase]
              have hm0 : m = 0 := by omega
              subst hm0
              simp only [Nat.add_sub_cancel]
              rw [clone_tree_eq, clone_tree_eq]
              simp only [bind_ok, insertRowAux]
            · -- recursive case: i0 ≠ depth, recurse with gap m
              rw [if_neg hcase]
              have hm_pos : 1 ≤ m := by
                rcases Nat.eq_zero_or_pos m with hm | hm
                · exfalso
                  apply hcase
                  rw [stdI64_eq_iff]
                  rw [hi0val]
                  have hi0n : d.val = (d.val.toNat : ℤ) := hdv
                  have hdepn : depth.val = (depth.val.toNat : ℤ) := hdv2
                  omega
                · exact hm
              have hi0lt : i0.val < depth.val := by
                rw [hi0val]
                have hi0n : d.val = (d.val.toNat : ℤ) := hdv
                have hdepn : depth.val = (depth.val.toNat : ℤ) := hdv2
                omega
              have hi0lo : 0 ≤ i0.val := hi0nonneg
              have hsum_l : i0.val.toNat + m = depth.val.toNat := by
                have hi0n : i0.val = (i0.val.toNat : ℤ) :=
                  (Int.toNat_of_nonneg hi0nonneg).symm
                have hdepn : depth.val = (depth.val.toNat : ℤ) := hdv2
                omega
              have ihl := ih l val depth i0 (by omega) hsum_l hdeep hi0lo
              have ihr := ih r val depth i0 (by omega) hsum_l hdeep hi0lo
              rw [ihl, ihr]
              simp only [bind_ok, Nat.add_sub_cancel]
              conv_rhs => rw [show m = (m - 1) + 1 from by omega]
              simp only [insertRowAux]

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
    have hdepth_lt : depth.val < 2 ^ 63 := by
      have hv : depth.val = depth.bv.toInt := rfl
      have := BitVec.toInt_lt (x := depth.bv)
      omega
    have hone : ((1#i64 : Std.I64)).val = 1 := rfl
    constructor
    · intro h1 v
      -- depth = 1, so add_one_row takes the clone branch
      have hdepth1 : depth = (1#i64) := by
        rw [stdI64_eq_iff, h1, hone]
      rw [hdepth1, add_one_row, if_pos rfl, clone_tree_eq] at hr
      simp only [bind_ok] at hr
      rw [Result.ok.injEq] at hr
      subst hr
      exact nodeCount_transform_one root val v
    · intro h2 v
      have hne : depth ≠ (1#i64) := by
        intro h
        rw [stdI64_eq_iff] at h
        rw [hone] at h
        omega
      -- compute the add_helper result
      have hn_ge : 2 ≤ depth.val.toNat := by omega
      have hsum : ((1#i64 : Std.I64)).val.toNat + (depth.val.toNat - 1)
          = depth.val.toNat := by rw [hone]; omega
      have hrow : add_one_row root val depth
          = ok (insertRowAux root val (depth.val.toNat - 2)) := by
        rw [add_one_row, if_neg hne]
        have := add_helper_eq (depth.val.toNat - 1) root val depth (1#i64)
          (by omega) hsum hdepth_lt (by rw [hone]; norm_num)
        simpa only [show depth.val.toNat - 1 - 1 = depth.val.toNat - 2 from by omega]
          using this
      rw [hrow, Result.ok.injEq] at hr
      subst hr
      have hk1 : (depth.val.toNat - 2) + 1 = depth.val.toNat - 1 := by omega
      have := nodeCount_insertRowAux root val (depth.val.toNat - 2) v
      rw [hk1] at this
      exact this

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
    sorry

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
