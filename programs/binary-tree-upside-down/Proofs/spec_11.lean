import Aegis.UpsideDownBinaryTree.Code.Funs

/-
Proof of `spec_11` (binary-tree-upside-down).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.UpsideDownBinaryTree.upside_down_binary_tree`

LeetCode problem `binary-tree-upside-down`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.UpsideDownBinaryTree

  open Aegis.UpsideDownBinaryTree

  def numNodes : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => 1 + numNodes l + numNodes r

  def height : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => 1 + max (height l) (height r)

  def numLeaves : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ Tree.Null Tree.Null => 1
    | Tree.Node _ l r => numLeaves l + numLeaves r

  def countVal : Tree → Int → Nat
    | Tree.Null, _ => 0
    | Tree.Node v l r, a => (if v.val = a then 1 else 0) + countVal l a + countVal r a

  def nodeVals : Tree → List Int
    | Tree.Null => []
    | Tree.Node v l r => v.val :: (nodeVals l ++ nodeVals r)

  def nodes : Tree → List Tree
    | Tree.Null => []
    | Tree.Node v l r => Tree.Node v l r :: (nodes l ++ nodes r)

  def leftChild : Tree → Tree
    | Tree.Null => Tree.Null
    | Tree.Node _ l _ => l

  def rightChild : Tree → Tree
    | Tree.Null => Tree.Null
    | Tree.Node _ _ r => r

  def treeVal : Tree → Option Int
    | Tree.Null => none
    | Tree.Node v _ _ => some v.val

  def isLeaf (t : Tree) : Prop :=
    ∀ (v : Std.I64) (l u : Tree), t = Tree.Node v l u → l = Tree.Null ∧ u = Tree.Null

  def leftSpine : Tree → List Tree
    | Tree.Null => []
    | Tree.Node v l r => Tree.Node v l r :: leftSpine l

  def rightSpine : Tree → List Tree
    | Tree.Null => []
    | Tree.Node v l r => Tree.Node v l r :: rightSpine r

  def validInput (t : Tree) : Prop :=
    numNodes t ≤ 10
      ∧ (∀ a, a ∈ nodeVals t → (1 : Int) ≤ a ∧ a ≤ 10)
      ∧ (∀ n, n ∈ nodes t →
          ∀ (v : Std.I64) (l u : Tree), n = Tree.Node v l u →
            u ≠ Tree.Null → l ≠ Tree.Null ∧ isLeaf u)

  def cloneTree : Tree → Tree
    | Tree.Null => Tree.Null
    | Tree.Node v l r => Tree.Node v (cloneTree l) (cloneTree r)

  def upsideDownAux : Tree → Tree → Tree → Tree
    | Tree.Null, _, acc => acc
    | Tree.Node v l r, prevR, acc =>
      upsideDownAux l r (Tree.Node v (cloneTree prevR) acc)

  def upsideDownResult (root : Tree) : Tree := upsideDownAux root Tree.Null Tree.Null

  /-- If root = Null, the function returns Result.ok Null. Otherwise let v_0,...,v_k (k >= 0) be the left spine of root: v_0 is root, for 0 <= i < k the left child of v_i is v_{i+1}, and the left child of v_k is Null. For 0 <= i < k let R_i be the right child of v_i (possibly Null); the guarantee implies each non-null R_i is a leaf and R_k is Null. The function returns Result.ok r, where r is the tree consisting exactly of nodes w_0,...,w_k plus, for each i with 0 <= i < k and R_i non-null, one copy u_i of R_i, with these parent-child relations: w_k is the root of r; for every i with 1 <= i <= k, the left child of w_i is u_{i-1} if R_{i-1} is non-null and Null otherwise, and the right child of w_i is w_{i-1}; w_0 has both children Null; every u_i has the same value and children as R_i (hence is a leaf under the guarantee); and there are no other nodes or edges in r. Each w_i has the same value as v_i.
    Preconditions: root is a valid problem input: its number of nodes is between 0 and 10, every node value is in [1,10], and every node that is a right child has a left sibling (a left child of the same parent) and has no children. -/
  theorem spec_1 (root : Tree) (hvalid : validInput root) :
      upside_down_binary_tree root = Result.ok (upsideDownResult root) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (root : Tree) (hvalid : validInput root), upside_down_binary_tree root = Result.ok (upsideDownResult root)) := by
    sorry

  /-- The function returns a result Result.ok r for some Tree r; it never fails, overflows, or panics.
    Preconditions: root is a valid problem input: its number of nodes is between 0 and 10, every node value is in [1,10], and every right child has a left sibling and no children. -/
  theorem spec_2 (root : Tree) (hvalid : validInput root) :
      ∃ r : Tree, upside_down_binary_tree root = Result.ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (root : Tree) (hvalid : validInput root), ∃ r : Tree, upside_down_binary_tree root = Result.ok r) := by
    sorry

  /-- Let r be the tree returned by the function. Then r = Null if and only if root = Null.
    Preconditions: root is a valid problem input: its number of nodes is between 0 and 10, every node value is in [1,10], and every right child has a left sibling and no children. -/
  theorem spec_3 (root : Tree) (hvalid : validInput root) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        (r = Tree.Null ↔ root = Tree.Null) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (root : Tree) (hvalid : validInput root), ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
          (r = Tree.Null ↔ root = Tree.Null)) := by
    sorry

  /-- Let r be the returned tree. Define len_nodes(Null)=0 and len_nodes(Node(_,l,u))=1+len_nodes(l)+len_nodes(u). Then len_nodes(r)=len_nodes(root).
    Preconditions: root is a valid problem input: its number of nodes is between 0 and 10, every node value is in [1,10], and every right child has a left sibling and no children. -/
  theorem spec_4 (root : Tree) (hvalid : validInput root) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        numNodes r = numNodes root := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (root : Tree) (hvalid : validInput root), ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
          numNodes r = numNodes root) := by
    sorry

  /-- Let r be the returned tree. For every integer a, the number of nodes in r whose value is a equals the number of nodes in root whose value is a.
    Preconditions: root is a valid problem input: its number of nodes is between 0 and 10, every node value is in [1,10], and every right child has a left sibling and no children. -/
  theorem spec_5 (root : Tree) (hvalid : validInput root) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        ∀ a : Int, countVal r a = countVal root a := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (root : Tree) (hvalid : validInput root), ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
          ∀ a : Int, countVal r a = countVal root a) := by
    sorry

  /-- The value at the root of the returned tree r is the value of v_k, the last node on the left spine of root.
    Preconditions: root is a non-null valid problem input, with left spine v_0,...,v_k: v_0=root, v_{i+1} is the left child of v_i for 0 <= i < k, and v_k has no left child. -/
  theorem spec_6 (root : Tree) (hvalid : validInput root) (hne : root ≠ Tree.Null) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        treeVal r = treeVal ((leftSpine root).getLastD Tree.Null) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (root : Tree) (hvalid : validInput root) (hne : root ≠ Tree.Null), ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
          treeVal r = treeVal ((leftSpine root).getLastD Tree.Null)) := by
    sorry

  /-- Let w_i be the node in the returned tree r corresponding to v_i. If k=0 then the root of r has no right child. If k>=1 then each w_i with 1 <= i <= k has right child w_{i-1}, and w_0 has no right child. Hence the right spine of r is exactly w_k,w_{k-1},...,w_0.
    Preconditions: root is a non-null valid problem input, with left spine v_0,...,v_k (v_0=root, v_{i+1} is the left child of v_i for 0 <= i < k, and v_k has no left child). -/
  theorem spec_7 (root : Tree) (hvalid : validInput root) (hne : root ≠ Tree.Null) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        (rightSpine r).length = (leftSpine root).length
          ∧ (rightSpine r).map treeVal = ((leftSpine root).map treeVal).reverse := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (root : Tree) (hvalid : validInput root) (hne : root ≠ Tree.Null), ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
          (rightSpine r).length = (leftSpine root).length
            ∧ (rightSpine r).map treeVal = ((leftSpine root).map treeVal).reverse) := by
    sorry

  /-- Let w_i be the node in the returned tree r corresponding to v_i. If k=0 then the root of r has no left child. If k>=1 then the left child of the root of r is a copy of R_{k-1}, the right child of v_{k-1}, or Null if v_{k-1} has no right child. More generally, for every i with 1 <= i <= k, the left child of w_i is a copy of R_{i-1}.
    Preconditions: root is a non-null valid problem input, with left spine v_0,...,v_k and right children R_i of v_i for 0 <= i < k (possibly Null). -/
  theorem spec_8 (root : Tree) (hvalid : validInput root) (hne : root ≠ Tree.Null) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        (rightSpine r).map leftChild
          = (((leftSpine root).map rightChild).dropLast).reverse ++ [Tree.Null] := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (root : Tree) (hvalid : validInput root) (hne : root ≠ Tree.Null), ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
          (rightSpine r).map leftChild
            = (((leftSpine root).map rightChild).dropLast).reverse ++ [Tree.Null]) := by
    sorry

  /-- In the returned tree r, the node w_0 corresponding to the original root v_0 is a leaf: both of its children are Null. In particular, if k=0 then r is a single leaf with the same value as root.
    Preconditions: root is a non-null valid problem input, with left spine v_0,...,v_k (v_0=root, v_{i+1} is the left child of v_i for 0 <= i < k, and v_k has no left child). -/
  theorem spec_9 (root : Tree) (hvalid : validInput root) (hne : root ≠ Tree.Null) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        leftChild ((rightSpine r).getLastD Tree.Null) = Tree.Null
          ∧ rightChild ((rightSpine r).getLastD Tree.Null) = Tree.Null
          ∧ ((leftSpine root).length = 1 →
              ∃ (v : Std.I64) (l u : Tree),
                root = Tree.Node v l u ∧ r = Tree.Node v Tree.Null Tree.Null) := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (root : Tree) (hvalid : validInput root) (hne : root ≠ Tree.Null), ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
          leftChild ((rightSpine r).getLastD Tree.Null) = Tree.Null
            ∧ rightChild ((rightSpine r).getLastD Tree.Null) = Tree.Null
            ∧ ((leftSpine root).length = 1 →
                ∃ (v : Std.I64) (l u : Tree),
                  root = Tree.Node v l u ∧ r = Tree.Node v Tree.Null Tree.Null)) := by
    sorry

  /-- Define height(Null)=0 and height(Node(_,l,u))=1+max(height(l),height(u)). Let r be the returned tree. Then height(r)=height(root).
    Preconditions: root is a valid problem input: its number of nodes is between 0 and 10, every node value is in [1,10], and every right child has a left sibling and no children. -/
  theorem spec_10 (root : Tree) (hvalid : validInput root) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        height r = height root := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (root : Tree) (hvalid : validInput root), ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
          height r = height root) := by
    sorry

  -- The deepest-right node of a tree.
  def rmostNode : Tree → Tree
    | Tree.Null => Tree.Null
    | Tree.Node v l Tree.Null => Tree.Node v l Tree.Null
    | Tree.Node v l (Tree.Node w2 l2 r2) => rmostNode (Tree.Node w2 l2 r2)

  -- Helper: clone preserves leaf count.
  theorem numLeaves_clone : ∀ t : Tree, numLeaves (cloneTree t) = numLeaves t := by
    intro t
    induction t with
    | Null => rfl
    | Node v l r ihl ihr =>
      show numLeaves (Tree.Node v (cloneTree l) (cloneTree r)) = numLeaves (Tree.Node v l r)
      cases l with
      | Null =>
        cases r with
        | Null => rfl
        | Node a b c =>
          show numLeaves (Tree.Null) + numLeaves (cloneTree (Tree.Node a b c))
            = numLeaves (Tree.Null) + numLeaves (Tree.Node a b c)
          rw [ihr]
      | Node a b c =>
        cases r with
        | Null =>
          show numLeaves (cloneTree (Tree.Node a b c)) + numLeaves (Tree.Null)
            = numLeaves (Tree.Node a b c) + numLeaves (Tree.Null)
          rw [ihl]
        | Node e f g =>
          show numLeaves (cloneTree (Tree.Node a b c)) + numLeaves (cloneTree (Tree.Node e f g))
            = numLeaves (Tree.Node a b c) + numLeaves (Tree.Node e f g)
          rw [ihl, ihr]

  -- Helper: `attach_rightmost` never fails; it returns `ok` for every input.
  theorem attach_rightmost_ok :
      ∀ (t : Tree) (nl : Tree) (pv : Std.I64), ∃ s : Tree, attach_rightmost t nl pv = Result.ok s := by
    intro t
    induction t with
    | Null => intro nl pv; exact ⟨Tree.Null, by rw [attach_rightmost.eq_1]⟩
    | Node w left right ihl ihr =>
      intro nl pv
      cases right with
      | Null => exact ⟨Tree.Node w nl (Tree.Node pv Tree.Null Tree.Null), by rw [attach_rightmost.eq_2]⟩
      | Node w2 l2 r2 =>
        obtain ⟨s, hs⟩ := ihr nl pv
        refine ⟨Tree.Node w left s, ?_⟩
        rw [attach_rightmost.eq_3, hs]
        simp only [Std.pure_bind]

  -- Helper: `attach_rightmost` on a non-null target produces a non-null tree.
  theorem attach_rightmost_ne_null :
      ∀ (t : Tree) (nl : Tree) (pv : Std.I64), t ≠ Tree.Null →
        ∀ s : Tree, attach_rightmost t nl pv = Result.ok s → s ≠ Tree.Null := by
    intro t
    induction t with
    | Null => intro nl pv hne; exact absurd rfl hne
    | Node w left right ihl ihr =>
      intro nl pv hne s hok
      cases right with
      | Null =>
        rw [attach_rightmost.eq_2] at hok
        have hs : Tree.Node w nl (Tree.Node pv Tree.Null Tree.Null) = s := by simpa using hok
        subst hs; simp
      | Node w2 l2 r2 =>
        obtain ⟨s', hs'⟩ := attach_rightmost_ok (Tree.Node w2 l2 r2) nl pv
        have heq3 : attach_rightmost (Tree.Node w left (Tree.Node w2 l2 r2)) nl pv
            = Result.ok (Tree.Node w left s') := by
          rw [attach_rightmost.eq_3, hs']; simp only [Std.pure_bind]
        rw [heq3] at hok
        have hr : s = Tree.Node w left s' := by simpa using hok.symm
        subst hr; simp

  -- Helper: `attach_rightmost` on a non-null target produces a tree whose deepest-right node is
  -- the newly created leaf node `Node pv Null Null`.
  theorem rmostNode_attach_rightmost :
      ∀ (t : Tree) (nl : Tree) (pv : Std.I64) (s : Tree),
        attach_rightmost t nl pv = Result.ok s → t ≠ Tree.Null →
        rmostNode s = Tree.Node pv Tree.Null Tree.Null := by
    intro t
    induction t with
    | Null => intro nl pv s _ h; exact absurd rfl h
    | Node w left right ihl ihr =>
      intro nl pv s hok hne
      cases right with
      | Null =>
        rw [attach_rightmost.eq_2] at hok
        have hs : Tree.Node w nl (Tree.Node pv Tree.Null Tree.Null) = s := by
          simpa using hok
        subst hs
        rfl
      | Node w2 l2 r2 =>
        obtain ⟨s', hs'⟩ := attach_rightmost_ok (Tree.Node w2 l2 r2) nl pv
        have heq3 : attach_rightmost (Tree.Node w left (Tree.Node w2 l2 r2)) nl pv
            = Result.ok (Tree.Node w left s') := by
          rw [attach_rightmost.eq_3, hs']
          simp only [Std.pure_bind]
        rw [heq3] at hok
        have hr : s = Tree.Node w left s' := by simpa using hok.symm
        subst hr
        have hs'ne : s' ≠ Tree.Null :=
          attach_rightmost_ne_null (Tree.Node w2 l2 r2) nl pv (by simp) s' hs'
        cases s' with
        | Null => exact absurd rfl hs'ne
        | Node a b c =>
          show rmostNode (Tree.Node w left (Tree.Node a b c)) = _
          rw [rmostNode]
          exact ihr nl pv (Tree.Node a b c) hs' (by simp)

  -- Helper: leaf count of a node with non-null right child splits additively.
  theorem numLeaves_node_right_ne_null :
      ∀ (v : Std.I64) (l r : Tree), r ≠ Tree.Null →
        numLeaves (Tree.Node v l r) = numLeaves l + numLeaves r := by
    intro v l r hr
    cases l with
    | Null =>
      cases r with
      | Null => exact absurd rfl hr
      | Node a b c => simp only [numLeaves]
    | Node a b c => simp only [numLeaves]

  -- Helper: leaf count of a node with non-null left child splits additively.
  theorem numLeaves_node_left_ne_null :
      ∀ (v : Std.I64) (l r : Tree), l ≠ Tree.Null →
        numLeaves (Tree.Node v l r) = numLeaves l + numLeaves r := by
    intro v l r hl
    cases l with
    | Null => exact absurd rfl hl
    | Node a b c =>
      cases r with
      | Null => simp only [numLeaves]
      | Node e f g => simp only [numLeaves]

  -- Helper: if the deepest-right node of `t` is a leaf, `attach_rightmost` preserves leaf count.
  theorem attach_rightmost_spec :
      ∀ (t : Tree) (nl : Tree) (pv : Std.I64), t ≠ Tree.Null → isLeaf (rmostNode t) →
        ∃ S : Tree, attach_rightmost t nl pv = Result.ok S ∧ S ≠ Tree.Null ∧
          numLeaves S = numLeaves t + numLeaves nl := by
    intro t
    induction t with
    | Null => intro nl pv hne _; exact absurd rfl hne
    | Node w left right ihl ihr =>
      intro nl pv hne hleaf
      cases right with
      | Null =>
        rw [rmostNode] at hleaf
        have hl : left = Tree.Null := (hleaf w left Tree.Null rfl).1
        subst hl
        rw [attach_rightmost.eq_2]
        refine ⟨Tree.Node w nl (Tree.Node pv Tree.Null Tree.Null), rfl, by simp, ?_⟩
        show numLeaves (Tree.Node w nl (Tree.Node pv Tree.Null Tree.Null))
            = numLeaves (Tree.Node w Tree.Null Tree.Null) + numLeaves nl
        simp only [numLeaves]; omega
      | Node w2 l2 r2 =>
        have hrne : (Tree.Node w2 l2 r2 : Tree) ≠ Tree.Null := by simp
        have hleaf' : isLeaf (rmostNode (Tree.Node w2 l2 r2)) := by
          have heq : rmostNode (Tree.Node w left (Tree.Node w2 l2 r2))
              = rmostNode (Tree.Node w2 l2 r2) := by rw [rmostNode]
          rw [heq] at hleaf; exact hleaf
        obtain ⟨S, hS, hSne, hSval⟩ := ihr nl pv hrne hleaf'
        refine ⟨Tree.Node w left S, ?_, by simpa using hSne, ?_⟩
        · rw [attach_rightmost.eq_3, hS]; simp only [Std.pure_bind]
        · show numLeaves (Tree.Node w left S)
              = numLeaves (Tree.Node w left (Tree.Node w2 l2 r2)) + numLeaves nl
          have e1 : numLeaves (Tree.Node w left (Tree.Node w2 l2 r2))
              = numLeaves left + numLeaves (Tree.Node w2 l2 r2) := by simp only [numLeaves]
          have e2 : numLeaves (Tree.Node w left S)
              = numLeaves left + numLeaves S :=
            numLeaves_node_right_ne_null w left S hSne
          rw [e1, e2, hSval]; ring

  -- Helper: `clone_tree` (from the runtime) never fails; it returns `ok` for every tree.
  theorem clone_tree_ok : ∀ (t : Tree), ∃ s : Tree, clone_tree t = Result.ok s := by
    intro t
    induction t with
    | Null => exact ⟨Tree.Null, clone_tree.eq_1⟩
    | Node v a b ihA ihB =>
      obtain ⟨s1, hs1⟩ := ihA
      obtain ⟨s2, hs2⟩ := ihB
      refine ⟨Tree.Node v s1 s2, ?_⟩
      rw [clone_tree.eq_2, hs1, hs2]
      simp only [Std.pure_bind]

  -- Helper: `clone_tree` of a non-null tree is non-null.
  theorem clone_tree_ne_null : ∀ (t : Tree) (s : Tree), clone_tree t = Result.ok s →
      t ≠ Tree.Null → s ≠ Tree.Null := by
    intro t s hs hne
    cases t with
    | Null => exact absurd rfl hne
    | Node v a b =>
      obtain ⟨s1, hs1⟩ := clone_tree_ok a
      obtain ⟨s2, hs2⟩ := clone_tree_ok b
      rw [clone_tree.eq_2, hs1, hs2] at hs
      simp only [Std.pure_bind] at hs
      have hsN : s = Tree.Node v s1 s2 := by simpa using hs.symm
      subst hsN; exact fun hc => by injection hc

  -- Helper: leaf count is preserved by `clone_tree` (from the runtime).
  theorem numLeaves_of_clone_tree_ok : ∀ (t : Tree) (s : Tree), clone_tree t = Result.ok s →
      numLeaves s = numLeaves t := by
    intro t
    induction t with
    | Null =>
      intro s hs
      rw [clone_tree.eq_1] at hs
      have hsN : s = Tree.Null := by simpa using hs.symm
      subst hsN; rfl
    | Node v a b ihA ihB =>
      intro s hs
      obtain ⟨s1, hs1⟩ := clone_tree_ok a
      obtain ⟨s2, hs2⟩ := clone_tree_ok b
      rw [clone_tree.eq_2, hs1, hs2] at hs
      have hsN : s = Tree.Node v s1 s2 := by simpa using hs.symm
      subst hsN
      have ha := ihA s1 hs1
      have hb := ihB s2 hs2
      cases a with
      | Null =>
        have hs1N : s1 = Tree.Null := by rw [clone_tree.eq_1] at hs1; simpa using hs1.symm
        subst hs1N
        cases b with
        | Null =>
          have hs2N : s2 = Tree.Null := by rw [clone_tree.eq_1] at hs2; simpa using hs2.symm
          subst hs2N; rfl
        | Node p q w =>
          rw [numLeaves_node_right_ne_null v Tree.Null s2 (clone_tree_ne_null _ s2 hs2 (by simp)), hb]
          rfl
      | Node p q w =>
        cases b with
        | Null =>
          have hs2N : s2 = Tree.Null := by rw [clone_tree.eq_1] at hs2; simpa using hs2.symm
          subst hs2N
          have hs1N : s1 ≠ Tree.Null :=
            clone_tree_ne_null (Tree.Node p q w) s1 hs1 (by simp)
          rw [numLeaves_node_left_ne_null v s1 Tree.Null hs1N, ha]
          simp only [numLeaves]
        | Node e f g =>
          rw [numLeaves_node_right_ne_null v s1 s2 (clone_tree_ne_null _ s2 hs2 (by simp)), ha, hb]
          simp only [numLeaves]

  -- Helper: a left subtree of a valid tree is valid.
  theorem validInput_left : ∀ (t : Tree), validInput t →
      ∀ (v : Std.I64) (l u : Tree), t = Tree.Node v l u → validInput l := by
    intro t hvalid
    induction t with
    | Null => intro v l u hsub; exact absurd hsub (by simp)
    | Node v left right ihl ihr =>
      intro v' l' u' hsub
      injection hsub with hv hl hu
      subst hv; subst hl; subst hu
      refine ⟨?_, ?_, ?_⟩
      · show numNodes left ≤ 10
        have h : numNodes (Tree.Node v left right) = 1 + numNodes left + numNodes right := rfl
        have h2 := hvalid.1
        rw [h] at h2
        omega
      · intro a ha
        have : a ∈ nodeVals (Tree.Node v left right) := by
          simp only [nodeVals]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ ha)
        exact hvalid.2.1 a this
      · intro n hn v' l' u' hnv hnu
        have hmem : n ∈ nodes (Tree.Node v left right) := by
          simp only [nodes]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ hn)
        exact hvalid.2.2 n hmem v' l' u' hnv hnu

  -- Helper: the deepest-right node of `transform l` (for valid, non-null `l`) is a leaf.
  theorem rmostNode_transform :
      ∀ (l : Tree), validInput l → l ≠ Tree.Null →
        ∃ s : Tree, transform l = Result.ok s ∧ s ≠ Tree.Null ∧ isLeaf (rmostNode s) := by
    intro l
    induction l with
    | Null => intro _ h; exact absurd rfl h
    | Node v left right ihl ihr =>
      intro hvalid hne
      cases left with
      | Null =>
        -- l = Node v Null right; validity forces right = Null (right child needs left sibling)
        have hr : right = Tree.Null := by
          by_contra hnr
          have := (hvalid.2.2 (Tree.Node v Tree.Null right) (by simp only [nodes]; exact List.mem_cons_self)
            v Tree.Null right rfl hnr).1
          exact this rfl
        subst hr
        -- l = Node v Null Null, transform = clone = Node v Null Null
        refine ⟨Tree.Node v Tree.Null Tree.Null, ?_, by simp, ?_⟩
        · rw [transform.eq_2, clone_tree.eq_2]
          simp only [clone_tree.eq_1, Std.pure_bind]
        · show isLeaf (rmostNode (Tree.Node v Tree.Null Tree.Null))
          intro a b c hbc
          injection hbc with ha hb hc
          subst ha; subst hb; subst hc; exact ⟨rfl, rfl⟩
      | Node a b c =>
        have hvalidL : validInput (Tree.Node a b c) :=
          validInput_left (Tree.Node v (Tree.Node a b c) right) hvalid v (Tree.Node a b c) right rfl
        obtain ⟨r1, hr1, hr1ne, hr1leaf⟩ := ihl hvalidL (by simp)
        obtain ⟨t1, ht1⟩ := clone_tree_ok right
        obtain ⟨S, hS, hSne, hSval⟩ :=
          attach_rightmost_spec r1 t1 v hr1ne hr1leaf
        -- transform (Node v (Node a b c) right) = ok S
        have htf : transform (Tree.Node v (Tree.Node a b c) right) = Result.ok S := by
          rw [transform.eq_3, hr1, ht1]
          simp only [Std.pure_bind]
          exact hS
        refine ⟨S, htf, hSne, ?_⟩
        have hrmost : rmostNode S = Tree.Node v Tree.Null Tree.Null := by
          apply rmostNode_attach_rightmost
          · exact hS
          · exact hr1ne
        rw [hrmost]
        intro a b cc hbc
        injection hbc with ha hb hc
        subst ha; subst hb; subst hc; exact ⟨rfl, rfl⟩

  -- Helper: leaf count is preserved by `transform`, for valid trees.
  theorem numLeaves_transform :
      ∀ (t : Tree), validInput t → ∀ r : Tree, transform t = Result.ok r → numLeaves r = numLeaves t := by
    intro t
    induction t with
    | Null =>
      intro _ r hok
      rw [transform.eq_1] at hok
      have hr : r = Tree.Null := by simpa using hok.symm
      subst hr
      rfl
    | Node v left right ihl ihr =>
      intro hvalid r hok
      cases left with
      | Null =>
        -- left = Null; validity forces right = Null, t is a leaf
        have hr : right = Tree.Null := by
          by_contra hnr
          have := (hvalid.2.2 (Tree.Node v Tree.Null right) (by simp only [nodes]; exact List.mem_cons_self)
            v Tree.Null right rfl hnr).1
          exact this rfl
        subst hr
        rw [transform.eq_2, clone_tree.eq_2] at hok
        simp only [clone_tree.eq_1, Std.pure_bind] at hok
        have hrval : r = Tree.Node v Tree.Null Tree.Null := by simpa using hok.symm
        subst hrval; rfl
      | Node a b c =>
        have hvalidL : validInput (Tree.Node a b c) :=
          validInput_left (Tree.Node v (Tree.Node a b c) right) hvalid v (Tree.Node a b c) right rfl
        obtain ⟨nr, hnr, hnrne, hrnraleaf⟩ := rmostNode_transform (Tree.Node a b c) hvalidL (by simp)
        obtain ⟨t1, ht1⟩ := clone_tree_ok right
        obtain ⟨S, hS, _, hSval⟩ :=
          attach_rightmost_spec nr t1 v hnrne hrnraleaf
        have htf : transform (Tree.Node v (Tree.Node a b c) right) = Result.ok S := by
          rw [transform.eq_3, hnr, ht1]
          simp only [Std.pure_bind]
          exact hS
        rw [htf] at hok
        have hr : r = S := by simpa using hok.symm
        subst hr
        rw [hSval, numLeaves_of_clone_tree_ok right t1 ht1]
        rw [show numLeaves (Tree.Node v (Tree.Node a b c) right)
            = numLeaves (Tree.Node a b c) + numLeaves right from by simp only [numLeaves]]
        have hnl : numLeaves nr = numLeaves (Tree.Node a b c) := ihl hvalidL nr hnr
        rw [hnl]

  /-- Call a node a leaf if it is non-null and both of its children are Null. Let leaves(t) be the number of leaves in a tree t. If r is the returned tree, then leaves(r)=leaves(root).
    Preconditions: root is a valid problem input: its number of nodes is between 0 and 10, every node value is in [1,10], and every right child has a left sibling and no children. -/
  theorem spec_11 (root : Tree) (hvalid : validInput root) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        numLeaves r = numLeaves root := by
    intro r hok
    exact numLeaves_transform root hvalid r hok

  theorem spec_11_neg :
      ¬ (∀ (root : Tree) (hvalid : validInput root), ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
          numLeaves r = numLeaves root) := by
    sorry

  /-- In the returned tree r, every non-null left child is a leaf (both of its children are Null).
    Preconditions: root is a valid problem input: its number of nodes is between 0 and 10, every node value is in [1,10], and every right child has a left sibling and no children. -/
  theorem spec_12 (root : Tree) (hvalid : validInput root) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        ∀ n, n ∈ nodes r →
          ∀ (v : Std.I64) (l u : Tree), n = Tree.Node v l u →
            l ≠ Tree.Null → isLeaf l := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (root : Tree) (hvalid : validInput root), ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
          ∀ n, n ∈ nodes r →
            ∀ (v : Std.I64) (l u : Tree), n = Tree.Node v l u →
              l ≠ Tree.Null → isLeaf l) := by
    sorry

  end AegisSpec.UpsideDownBinaryTree
