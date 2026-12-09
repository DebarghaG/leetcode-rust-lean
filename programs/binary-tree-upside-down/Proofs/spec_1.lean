import Aegis.UpsideDownBinaryTree.Code.Funs

/-
Proof of `spec_1` (binary-tree-upside-down).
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

  namespace UpsideDownHelpers

  open Aeneas Aeneas.Std Result

 /-- `clone_tree` always succeeds, returning the deep clone. -/
  theorem clone_tree_eq (t : Tree) : clone_tree t = Result.ok (cloneTree t) := by
    induction t with
    | Null => simp [clone_tree, cloneTree]
    | Node v left right ihl ihr =>
      simp only [clone_tree, cloneTree] at ihr ⊢
      rw [show (do let t1 ← clone_tree left; let t2 ← clone_tree right; ok (Tree.Node v t1 t2))
          = clone_tree left >>= (fun t1 => clone_tree right >>= (fun t2 => ok (Tree.Node v t1 t2))) from rfl]
      rw [ihl, ihr]
      show Std.bind (ok (cloneTree left)) _ = _
      rw [bind_ok]
      show Std.bind (ok (cloneTree right)) _ = _
      rw [bind_ok]

  /-- Pure functional version of `attach_rightmost`: modifies the rightmost node of `t`
  so that its left child becomes `new_left` and its right child becomes
  `Tree.Node parent Null Null`. -/
  def attachMod : Tree → Tree → Std.I64 → Tree
    | Tree.Null, _, _ => Tree.Null
    | Tree.Node w a b, new_left, parent =>
      match b with
      | Tree.Null => Tree.Node w new_left (Tree.Node parent Tree.Null Tree.Null)
      | Tree.Node _ _ _ => Tree.Node w a (attachMod b new_left parent)

 /-- `attach_rightmost` always succeeds and agrees with the functional `attachMod`. -/
  theorem attach_rightmost_eq (t : Tree) (new_left : Tree) (parent : Std.I64) :
      attach_rightmost t new_left parent = Result.ok (attachMod t new_left parent) := by
    induction t using Tree.rec with
    | Null =>
      simp only [attach_rightmost, attachMod]
    | Node w a b ih _ihb =>
      rw [attach_rightmost.eq_def, attachMod.eq_def]
      dsimp only
      rw [_ihb]
      simp only [bind_ok]
      cases b with
      | Null => rfl
      | Node c d e => rfl

  /-- Result of `attachMod`: modifies the rightmost node of `t` to have left child `nl`
  and right child `Tree.Node p Null Null`. -/
  def attachModRes : Tree → Tree → Std.I64 → Tree
    | Tree.Null, _, _ => Tree.Null
    | Tree.Node w a b, nl, p =>
      match b with
      | Tree.Null => Tree.Node w nl (Tree.Node p Tree.Null Tree.Null)
      | Tree.Node _ _ _ => Tree.Node w a (attachModRes b nl p)

  theorem attachMod_eq_attachModRes (t : Tree) (nl : Tree) (p : Std.I64) :
      attachMod t nl p = attachModRes t nl p := by
    induction t using Tree.rec with
    | Null => rfl
    | Node w a b ihl ihr =>
      cases b with
      | Null => rfl
      | Node c d e =>
        show Tree.Node w a (attachMod (Tree.Node c d e) nl p)
            = Tree.Node w a (attachModRes (Tree.Node c d e) nl p)
        rw [ihr]

  /-- Modify the rightmost node of a plain tree. -/
  def modifyRightmostNode : Tree → Tree → Std.I64 → Tree
    | Tree.Null, _, _ => Tree.Null
    | Tree.Node w a b, nl, p =>
      match b with
      | Tree.Null => Tree.Node w nl (Tree.Node p Tree.Null Tree.Null)
      | Tree.Node c d e => Tree.Node w a (modifyRightmostNode b nl p)

 /-- Modify the rightmost node of `upsideDownAux s prevR acc`. -/
  def modifyRightmost : Tree → Tree → Tree → Tree → Std.I64 → Tree
    | Tree.Null, _, acc, nl, p => modifyRightmostNode acc nl p
    | Tree.Node w0 a0 r0, prevR, acc, nl, p =>
        modifyRightmost a0 r0 (Tree.Node w0 (cloneTree prevR) acc) nl p

  /-- The "result" tree: modifying the rightmost node of `upsideDownAux s prevR acc`. -/
  def formRM : Tree → Tree → Tree → Tree → Std.I64 → Tree
    | Tree.Null, _, acc, nl, p => modifyRightmostNode acc nl p
    | Tree.Node w0 a0 r0, prevR, acc, nl, p =>
        upsideDownAux (Tree.Node w0 a0 r0) prevR (modifyRightmostNode acc nl p)

  theorem modifyRightmost_formRM (nl : Tree) (p : Std.I64) :
      ∀ (s : Tree) (prevR acc : Tree), acc ≠ Tree.Null →
        modifyRightmost s prevR acc nl p = formRM s prevR acc nl p := by
    intro s
    induction s using Tree.rec with
    | Null => intro prevR acc hacc; rfl
    | Node w0 a0 r0 ih =>
        intro prevR acc hacc
        show modifyRightmost a0 r0 (Tree.Node w0 (cloneTree prevR) acc) nl p = formRM (Tree.Node w0 a0 r0) prevR acc nl p
        have hW : (Tree.Node w0 (cloneTree prevR) acc) ≠ Tree.Null := by
          intro h; cases h
        rw [ih r0 (Tree.Node w0 (cloneTree prevR) acc) hW]
        simp only [formRM]
        cases a0 with
        | Null =>
          cases acc with
          | Null => exact absurd rfl hacc
          | Node c d e => rfl
        | Node a1 a1l a1r =>
          cases acc with
          | Null => exact absurd rfl hacc
          | Node c d e => rfl

  theorem attachModRes_eq_modifyRightmostNode (t : Tree) (nl : Tree) (p : Std.I64) :
      attachModRes t nl p = modifyRightmostNode t nl p := by
    induction t using Tree.rec with
    | Null => rfl
    | Node w a b ihl ihr =>
      cases b with
      | Null => rfl
      | Node c d e =>
        show Tree.Node w a (attachModRes (Tree.Node c d e) nl p)
            = Tree.Node w a (modifyRightmostNode (Tree.Node c d e) nl p)
        rw [ihr]

  theorem attachModRes_upsideDownAux :
      ∀ (s : Tree) (prevR acc : Tree) (nl : Tree) (p : Std.I64),
        attachModRes (upsideDownAux s prevR acc) nl p = modifyRightmost s prevR acc nl p := by
    intro s
    induction s using Tree.rec with
    | Null =>
      intro prevR acc nl p
      show attachModRes acc nl p = modifyRightmost Tree.Null prevR acc nl p
      show attachModRes acc nl p = modifyRightmostNode acc nl p
      exact attachModRes_eq_modifyRightmostNode acc nl p
    | Node w0 a0 r0 ih =>
      intro prevR acc nl p
      show attachModRes (upsideDownAux a0 r0 (Tree.Node w0 (cloneTree prevR) acc)) nl p
          = modifyRightmost a0 r0 (Tree.Node w0 (cloneTree prevR) acc) nl p
      exact ih r0 (Tree.Node w0 (cloneTree prevR) acc) nl p

  theorem attachMod_aux_eq (w : Std.I64) (a s t : Tree) (v : Std.I64) :
      attachMod (upsideDownAux (Tree.Node w a s) Tree.Null Tree.Null) (cloneTree t) v =
        upsideDownAux (Tree.Node w a s) t (Tree.Node v Tree.Null Tree.Null) := by
    rw [attachMod_eq_attachModRes, attachModRes_upsideDownAux]
    show modifyRightmost a s (Tree.Node w (cloneTree Tree.Null) Tree.Null) (cloneTree t) v = _
    simp only [cloneTree]
    rw [modifyRightmost_formRM (cloneTree t) v (s := a) (prevR := s) (acc := Tree.Node w Tree.Null Tree.Null)
          (by intro h; cases h)]
    cases a with
    | Null =>
      show modifyRightmostNode (Tree.Node w Tree.Null Tree.Null) (cloneTree t) v = _
      show _ = upsideDownAux (Tree.Node w Tree.Null s) t (Tree.Node v Tree.Null Tree.Null)
      simp only [upsideDownAux]
      rfl
    | Node a1 a1l a1r =>
      show upsideDownAux (Tree.Node a1 a1l a1r) s (modifyRightmostNode (Tree.Node w Tree.Null Tree.Null) (cloneTree t) v) = _
      show _ = upsideDownAux (Tree.Node w (Tree.Node a1 a1l a1r) s) t (Tree.Node v Tree.Null Tree.Null)
      simp only [upsideDownAux]
      rfl

 /-- If a valid node has a null left child, it cannot have a non-null right child:
  the right child would be a non-null right child whose left sibling is `Null`. -/
  theorem validInput_forces_rnull (t : Tree) (hvalid : validInput t) :
      ∀ (v : Std.I64) (r : Tree), t = Tree.Node v Tree.Null r → r = Tree.Null := by
    intro v r ht
    by_contra hr
    have hmem : Tree.Node v Tree.Null r ∈ nodes t := by
      rw [ht]
      simp [nodes]
    have := hvalid.2.2 (Tree.Node v Tree.Null r) hmem v Tree.Null r rfl hr
    exact this.1 rfl

 /-- `validInput` is inherited by left and right subtrees. -/
  theorem validInput_left (t : Tree) (hvalid : validInput t)
      (v : Std.I64) (l r : Tree) (ht : t = Tree.Node v l r) :
      validInput l := by
    subst ht
    refine ⟨?_, ?_, ?_⟩
    · have h1 : numNodes (Tree.Node v l r)
          = 1 + numNodes l + numNodes r := rfl
      have := hvalid.1
      omega
    · intro a ha
      have hmem : a ∈ nodeVals (Tree.Node v l r) := by
        simp only [nodeVals]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ ha)
      exact hvalid.2.1 a hmem
    · intro n hn v' l' u' hn_eq hu'
      have hmem : n ∈ nodes (Tree.Node v l r) := by
        simp only [nodes]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hn)
      exact hvalid.2.2 n hmem v' l' u' hn_eq hu'

  /-- Main lemma: for a valid input, `transform t = ok (upsideDownAux t Null Null)`. -/
  theorem transform_eq (t : Tree) (hvalid : validInput t) :
      transform t = Result.ok (upsideDownAux t Tree.Null Tree.Null) := by
    induction t using Tree.rec with
    | Null =>
      simp only [transform]
      rfl
    | Node v l r ihl ihr =>
      cases l with
      | Null =>
        have hr : r = Tree.Null := validInput_forces_rnull _ hvalid v r rfl
        subst hr
        simp only [transform]
        rw [clone_tree_eq]
        show Result.ok (cloneTree (Tree.Node v Tree.Null Tree.Null))
            = Result.ok (upsideDownAux (Tree.Node v Tree.Null Tree.Null) Tree.Null Tree.Null)
        simp only [cloneTree]
        rfl
      | Node w a r' =>
        simp only [transform]
        rw [ihl (validInput_left _ hvalid v (Tree.Node w a r') r rfl)]
        rw [bind_ok]
        rw [clone_tree_eq]
        rw [bind_ok]
        rw [attach_rightmost_eq]
        show Result.ok (attachMod (upsideDownAux (Tree.Node w a r') Tree.Null Tree.Null) (cloneTree r) v)
            = Result.ok (upsideDownAux (Tree.Node v (Tree.Node w a r') r) Tree.Null Tree.Null)
        rw [attachMod_aux_eq]
        show _ = Result.ok (upsideDownAux (Tree.Node w a r') r (Tree.Node v Tree.Null Tree.Null))
        rfl

  end UpsideDownHelpers

  /-- If root = Null, the function returns Result.ok Null. Otherwise let v_0,...,v_k (k >= 0) be the left spine of root: v_0 is root, for 0 <= i < k the left child of v_i is v_{i+1}, and the left child of v_k is Null. For 0 <= i < k let R_i be the right child of v_i (possibly Null); the guarantee implies each non-null R_i is a leaf and R_k is Null. The function returns Result.ok r, where r is the tree consisting exactly of nodes w_0,...,w_k plus, for each i with 0 <= i < k and R_i non-null, one copy u_i of R_i, with these parent-child relations: w_k is the root of r; for every i with 1 <= i <= k, the left child of w_i is u_{i-1} if R_{i-1} is non-null and Null otherwise, and the right child of w_i is w_{i-1}; w_0 has both children Null; every u_i has the same value and children as R_i (hence is a leaf under the guarantee); and there are no other nodes or edges in r. Each w_i has the same value as v_i.
    Preconditions: root is a valid problem input: its number of nodes is between 0 and 10, every node value is in [1,10], and every node that is a right child has a left sibling (a left child of the same parent) and has no children. -/
  theorem spec_1 (root : Tree) (hvalid : validInput root) :
      upside_down_binary_tree root = Result.ok (upsideDownResult root) := by
    show transform root = Result.ok (upsideDownAux root Tree.Null Tree.Null)
    exact UpsideDownHelpers.transform_eq root hvalid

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
