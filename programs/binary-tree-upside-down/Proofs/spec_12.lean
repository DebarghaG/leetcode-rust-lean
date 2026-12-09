import Aegis.UpsideDownBinaryTree.Code.Funs

/-
Proof of `spec_12` (binary-tree-upside-down).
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

  /-- Call a node a leaf if it is non-null and both of its children are Null. Let leaves(t) be the number of leaves in a tree t. If r is the returned tree, then leaves(r)=leaves(root).
    Preconditions: root is a valid problem input: its number of nodes is between 0 and 10, every node value is in [1,10], and every right child has a left sibling and no children. -/
  theorem spec_11 (root : Tree) (hvalid : validInput root) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        numLeaves r = numLeaves root := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (root : Tree) (hvalid : validInput root), ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
          numLeaves r = numLeaves root) := by
    sorry

end AegisSpec.UpsideDownBinaryTree

section -- inlined from Aegis.UpsideDownBinaryTree.UpsideDownHelpers

namespace Aegis.UpsideDownBinaryTree

open Aeneas Aeneas.Std Result

/-- Injectivity of `Result.ok` in the Aeneas `ITree`-based `Result`. -/
theorem ok_injective {a b : Tree} (h : Result.ok a = Result.ok b) : a = b :=
  Result.ok.injEq ▸ h

/-- Pure reference model of `clone_tree`. -/
def cloneFn : Tree → Tree
  | Tree.Null => Tree.Null
  | Tree.Node v l r => Tree.Node v (cloneFn l) (cloneFn r)

/-- Pure reference model of `attach_rightmost`. -/
def attachRightmostFn : Tree → Tree → Std.I64 → Tree
  | Tree.Null, new_left, parent_val => Tree.Null
  | Tree.Node v l r, new_left, parent_val =>
    match r with
    | Tree.Null => Tree.Node v new_left (Tree.Node parent_val Tree.Null Tree.Null)
    | Tree.Node _ _ _ => Tree.Node v l (attachRightmostFn r new_left parent_val)

/-- Pure reference model of `transform`. -/
def transformFn : Tree → Tree
  | Tree.Null => Tree.Null
  | Tree.Node v l r =>
    match l with
    | Tree.Null => Tree.Node v Tree.Null (cloneFn r)
    | Tree.Node _ _ _ => attachRightmostFn (transformFn l) (cloneFn r) v

theorem clone_tree_eq (t : Tree) : clone_tree t = ok (cloneFn t) := by
  induction t with
  | Null => exact clone_tree.eq_1
  | Node v l r ihl ihr =>
    rw [clone_tree.eq_def]
    simp only [ihl, ihr, cloneFn, bind_ok]

theorem attach_rightmost_eq (t : Tree) (new_left : Tree) (parent_val : Std.I64) :
    attach_rightmost t new_left parent_val = ok (attachRightmostFn t new_left parent_val) := by
  induction t with
  | Null => rw [attach_rightmost.eq_1]; rfl
  | @Node v l r ihl ihr =>
    rw [attach_rightmost.eq_def]
    dsimp only
    cases r with
    | Null => rfl
    | Node a b c => simp only [attachRightmostFn, ihr, bind_ok]

theorem transform_eq (t : Tree) : transform t = ok (transformFn t) := by
  induction t with
  | Null => exact transform.eq_1
  | @Node v l r ihl ihr =>
    rw [transform.eq_def]
    dsimp only
    cases l with
    | Null =>
      rw [transformFn.eq_def]
      exact clone_tree_eq _
    | Node a b c =>
      rw [transformFn.eq_def]
      dsimp only
      rw [ihl, clone_tree_eq]
      simp only [bind_ok]
      rw [attach_rightmost_eq]

/-- Local copy of the `isLeaf` predicate (must agree with the one in `Specs.lean`). -/
def isLeaf (t : Tree) : Prop :=
    ∀ (v : Std.I64) (l u : Tree), t = Tree.Node v l u → l = Tree.Null ∧ u = Tree.Null

/-- Good-left: every non-null left child in the subtree is a leaf. -/
def GL : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r => (l ≠ Tree.Null → isLeaf l) ∧ GL l ∧ GL r

/-- Reference model of `nodes` matching the definition in `Specs.lean`. -/
def nodesFn : Tree → List Tree
  | Tree.Null => []
  | Tree.Node v l r => Tree.Node v l r :: (nodesFn l ++ nodesFn r)

/-- Right children are leaves: every non-null right child anywhere in the subtree is a leaf. -/
def RightLeaf (t : Tree) : Prop :=
  ∀ n, n ∈ nodesFn t →
    ∀ (v : Std.I64) (l u : Tree), n = Tree.Node v l u → u ≠ Tree.Null → isLeaf u

theorem RightLeaf_left {v : Std.I64} {l r : Tree} (h : RightLeaf (Tree.Node v l r)) :
    RightLeaf l := by
  intro m hm v' l' u hmn hu
  exact h m (by simp only [nodesFn, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl hm)) v' l' u hmn hu

theorem RightLeaf_right {v : Std.I64} {l r : Tree} (h : RightLeaf (Tree.Node v l r)) :
    RightLeaf r := by
  intro m hm v' l' u hmn hu
  exact h m (by simp only [nodesFn, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr hm)) v' l' u hmn hu

theorem isLeaf_cloneFn {t : Tree} (ht : t = Tree.Null ∨ isLeaf t) :
    isLeaf (cloneFn t) := by
  cases t with
  | Null => intro v l u h; exact absurd h (by simp [cloneFn])
  | Node a b c =>
    rcases ht with h | h
    · exact absurd h (by simp [cloneFn])
    · -- isLeaf (Node a b c) means b = Null ∧ c = Null
      obtain ⟨hb, hc⟩ := h a b c rfl
      subst hb hc
      intro v l u hu
      have hcl : cloneFn (Tree.Node a Tree.Null Tree.Null)
          = Tree.Node a (cloneFn Tree.Null) (cloneFn Tree.Null) := rfl
      rw [hcl] at hu
      simp only [cloneFn] at hu
      rw [Tree.Node.injEq] at hu
      exact ⟨hu.2.1.symm, hu.2.2.symm⟩

theorem GL_Null : GL Tree.Null := trivial

theorem GL_left {v : Std.I64} {l r : Tree} (h : GL (Tree.Node v l r)) : GL l := h.2.1

theorem GL_right {v : Std.I64} {l r : Tree} (h : GL (Tree.Node v l r)) : GL r := h.2.2

theorem GL_Node_null {v : Std.I64} : GL (Tree.Node v Tree.Null Tree.Null) :=
  ⟨fun hc => absurd rfl hc, GL_Null, GL_Null⟩

theorem GL_of_null_or_leaf {nl : Tree} (h : nl = Tree.Null ∨ isLeaf nl) : GL nl := by
  rcases h with h | h
  · subst h; exact GL_Null
  · cases nl with
    | Null => exact GL_Null
    | Node w a b =>
      have hleaf := h w a b rfl
      obtain ⟨ha, hb⟩ := hleaf
      subst ha; subst hb
      exact GL_Node_null

theorem GL_cloneFn {t : Tree} (ht : GL t) : GL (cloneFn t) := by
  induction t with
  | Null => exact GL_Null
  | @Node v l r ihl ihr =>
    show GL (Tree.Node v (cloneFn l) (cloneFn r))
    refine ⟨?_, ihl (GL_left ht), ihr (GL_right ht)⟩
    intro hc
    apply isLeaf_cloneFn
    rcases eq_or_ne l Tree.Null with hl | hl
    · exact Or.inl hl
    · exact Or.inr (ht.1 hl)

theorem attachRightmostFn_GL {t : Tree} {nl : Tree} {pv : Std.I64}
    (ht : GL t) (hnl : nl = Tree.Null ∨ isLeaf nl) :
    GL (attachRightmostFn t nl pv) := by
  induction t with
  | Null => exact GL_Null
  | @Node v l r ihl ihr =>
    cases r with
    | Null =>
      -- result = Node v nl (Node pv Null Null)
      show GL (Tree.Node v nl (Tree.Node pv Tree.Null Tree.Null))
      refine ⟨?_, GL_of_null_or_leaf hnl, GL_Node_null⟩
      intro hc
      rcases hnl with h | h
      · exact absurd h hc
      · exact h
    | Node a b c =>
      -- result = Node v l (attachRightmostFn r nl pv)
      -- left child = l, use ht.1; recurse on r via ihr
      exact ⟨ht.1, GL_left ht, ihr (GL_right ht)⟩

theorem transformFn_GL : ∀ {t : Tree}, RightLeaf t → GL (transformFn t) := by
  intro t
  induction t with
  | Null => intro _; exact GL_Null
  | @Node v l r ihl ihr =>
    intro hRL
    cases l with
    | Null =>
      -- transformFn = Node v Null (cloneFn r); left child is Null, trivially good
      show GL (Tree.Node v Tree.Null (cloneFn r))
      refine ⟨fun hc => absurd rfl hc, GL_Null, ?_⟩
      -- right child r is Null or leaf (from RightLeaf)
      have hr : cloneFn r = Tree.Null ∨ isLeaf (cloneFn r) := by
        rcases eq_or_ne r Tree.Null with h | h
        · left; subst h; rfl
        · right
          apply isLeaf_cloneFn
          right
          exact hRL (Tree.Node v Tree.Null r) (by simp [nodesFn]) v Tree.Null r rfl h
      exact GL_of_null_or_leaf hr
    | @Node a b c =>
      -- transformFn = attachRightmostFn (transformFn l) (cloneFn r) v
      rw [transformFn.eq_def]
      dsimp only
      -- right child r is Null or leaf (from RightLeaf)
      have hr : cloneFn r = Tree.Null ∨ isLeaf (cloneFn r) := by
        rcases eq_or_ne r Tree.Null with h | h
        · left; subst h; rfl
        · right
          apply isLeaf_cloneFn
          right
          exact hRL (Tree.Node v (Tree.Node a b c) r) (by simp [nodesFn]) v (Tree.Node a b c) r rfl h
      exact attachRightmostFn_GL (ihl (RightLeaf_left hRL)) hr

/-- Connectivity: in a tree satisfying `GL`, every non-null left child
    that appears as a node is a leaf. -/
theorem GL_nodesFn {t : Tree} (hGL : GL t) :
    ∀ n, n ∈ nodesFn t →
      ∀ (v : Std.I64) (l u : Tree), n = Tree.Node v l u → l ≠ Tree.Null → isLeaf l := by
  induction t with
  | Null => intro n hn; simp [nodesFn] at hn
  | @Node v l r ihl ihr =>
    intro n hn v' l' u hmn hl
    simp only [nodesFn, List.mem_cons, List.mem_append] at hn
    rcases hn with hn | hn | hn
    · -- n = Node v l r itself
      subst hn
      rw [Tree.Node.injEq] at hmn
      obtain ⟨_, hll, _⟩ := hmn
      subst hll
      exact hGL.1 hl
    · -- n in nodesFn l
      exact ihl (GL_left hGL) n hn v' l' u hmn hl
    · -- n in nodesFn r
      exact ihr (GL_right hGL) n hn v' l' u hmn hl

end Aegis.UpsideDownBinaryTree

end -- Aegis.UpsideDownBinaryTree.UpsideDownHelpers

namespace AegisSpec.UpsideDownBinaryTree
open Aegis.UpsideDownBinaryTree

  /-- In the returned tree r, every non-null left child is a leaf (both of its children are Null).
    Preconditions: root is a valid problem input: its number of nodes is between 0 and 10, every node value is in [1,10], and every right child has a left sibling and no children. -/
  theorem spec_12 (root : Tree) (hvalid : validInput root) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        ∀ n, n ∈ nodes r →
          ∀ (v : Std.I64) (l u : Tree), n = Tree.Node v l u →
            l ≠ Tree.Null → isLeaf l := by
    intro r hr n hn v l u hu hl
    -- r = transformFn root
    have hr_eq : r = Aegis.UpsideDownBinaryTree.transformFn root := by
      have h1 : transform root = Result.ok (Aegis.UpsideDownBinaryTree.transformFn root) :=
        Aegis.UpsideDownBinaryTree.transform_eq root
      have h2 : upside_down_binary_tree root = Result.ok r := hr
      unfold upside_down_binary_tree at h2
      rw [h1] at h2
      exact (Aegis.UpsideDownBinaryTree.ok_injective h2).symm
    -- membership equivalence: nodesFn and nodes are definitionally equal
    have hmem : ∀ (s : Tree) (x : Tree),
        (x ∈ Aegis.UpsideDownBinaryTree.nodesFn s ↔ x ∈ nodes s) := by
      intro s
      induction s with
      | Null =>
        intro x
        rw [Aegis.UpsideDownBinaryTree.nodesFn, nodes]
      | @Node v l r ihl ihr =>
        intro x
        rw [Aegis.UpsideDownBinaryTree.nodesFn, nodes,
          List.mem_cons, List.mem_append, List.mem_cons, List.mem_append]
        rw [ihl, ihr]
    -- RightLeaf root from validInput's third clause
    have hRL : Aegis.UpsideDownBinaryTree.RightLeaf root := by
      intro m hm v' l' u hmn hu
      -- membership in nodesFn m equals membership in nodes m (definitionally equal)
      exact (hvalid.2.2 m ((hmem root m).mp hm) v' l' u hmn hu).2
    -- GL (transformFn root)
    have hGL : Aegis.UpsideDownBinaryTree.GL (transformFn root) :=
      Aegis.UpsideDownBinaryTree.transformFn_GL hRL
    -- conclude via connectivity lemma
    have hn' : n ∈ Aegis.UpsideDownBinaryTree.nodesFn (transformFn root) := by
      rw [← hr_eq]; exact (hmem r n).mpr hn
    exact Aegis.UpsideDownBinaryTree.GL_nodesFn hGL n hn' v l u hu hl

  theorem spec_12_neg :
      ¬ (∀ (root : Tree) (hvalid : validInput root), ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
          ∀ n, n ∈ nodes r →
            ∀ (v : Std.I64) (l u : Tree), n = Tree.Node v l u →
              l ≠ Tree.Null → isLeaf l) := by
    sorry

  end AegisSpec.UpsideDownBinaryTree
