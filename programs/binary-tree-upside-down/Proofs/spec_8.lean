import Aegis.UpsideDownBinaryTree.Code.Funs

/-
Proof of `spec_8` (binary-tree-upside-down).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.UpsideDownBinaryTree.upside_down_binary_tree`

LeetCode problem `binary-tree-upside-down`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace UpsideDownLemmas

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.UpsideDownBinaryTree

/-- `transform` on a null tree. -/
theorem transform_null : transform Tree.Null = ok Tree.Null := by
  simp only [transform]

/-- `transform` on a tree whose left child is null. -/
theorem transform_left_null (v : Std.I64) (r : Tree) :
    transform (Tree.Node v Tree.Null r) = clone_tree (Tree.Node v Tree.Null r) := by
  simp only [transform]

/-- `transform` on a tree whose left child is a node. -/
theorem transform_left_node (v v1 : Std.I64) (l r R : Tree) :
    transform (Tree.Node v (Tree.Node v1 l r) R)
      = ((transform (Tree.Node v1 l r)) >>= (fun new_root =>
          (clone_tree R) >>= (fun t1 =>
            attach_rightmost new_root t1 v))) := by
  simp only [transform]; rfl

/-- `attach_rightmost` on a null tree. -/
theorem attach_rightmost_null (nl : Tree) (pv : Std.I64) :
    attach_rightmost Tree.Null nl pv = ok Tree.Null := by
  simp only [attach_rightmost]

/-- `attach_rightmost` on a node with null right child. -/
theorem attach_rightmost_node_right_null (v : Std.I64) (l nl : Tree) (pv : Std.I64) :
    attach_rightmost (Tree.Node v l Tree.Null) nl pv
      = ok (Tree.Node v nl (Tree.Node pv Tree.Null Tree.Null)) := by
  simp only [attach_rightmost]

/-- `attach_rightmost` on a node whose right child is a node. -/
theorem attach_rightmost_node_right_node (v : Std.I64) (l : Tree) (w : Std.I64)
    (a b : Tree) (nl : Tree) (pv : Std.I64) :
    attach_rightmost (Tree.Node v l (Tree.Node w a b)) nl pv
      = ((attach_rightmost (Tree.Node w a b) nl pv) >>= (fun nr => ok (Tree.Node v l nr))) := by
  simp only [attach_rightmost]; rfl

/-- `clone_tree` returns a structurally equal tree. -/
theorem clone_eq (t : Tree) : clone_tree t = ok t := by
  induction t with
  | Null => simp only [clone_tree]
  | Node v l r ihl ihr =>
    rw [show clone_tree (Tree.Node v l r)
          = ((clone_tree l) >>= (fun t1 => (clone_tree r) >>= (fun t2 =>
              ok (Tree.Node v t1 t2)))) from by
            simp only [clone_tree]; rfl]
    rw [ihl, ihr]
    simp

/-- A node is never null. -/
theorem node_ne_null (v : Std.I64) (l r : Tree) : Tree.Node v l r ≠ Tree.Null := by
  intro h; cases h

/-- The explicit "flipped" tree structure (mirroring `transform`). -/
def attachNode : Tree → Tree → Std.I64 → Tree
  | Tree.Null, _, _ => Tree.Null
  | Tree.Node v l Tree.Null, nl, pv => Tree.Node v nl (Tree.Node pv Tree.Null Tree.Null)
  | Tree.Node v l (Tree.Node w a b), nl, pv => Tree.Node v l (attachNode (Tree.Node w a b) nl pv)

/-- `attach_rightmost` equals `ok (attachNode ...)`. -/
theorem attach_rightmost_eq (s : Tree) (nl : Tree) (pv : Std.I64) :
    attach_rightmost s nl pv = ok (attachNode s nl pv) := by
  induction s with
  | Null => rw [attach_rightmost_null]; rfl
  | Node v l r ihl ihr =>
    match r with
    | Tree.Null => rw [attach_rightmost_node_right_null]; rfl
    | Tree.Node w a b =>
      rw [attach_rightmost_node_right_node, ihr]
      rw [bind_tc_ok]; rfl

/-- The flipped tree (as a `Result`, mirroring `transform`). -/
def flip : Tree → Result Tree
  | Tree.Null => ok Tree.Null
  | Tree.Node v Tree.Null r => clone_tree (Tree.Node v Tree.Null r)
  | Tree.Node v l r =>
      (flip l) >>= (fun nl => (clone_tree r) >>= (fun cr => ok (attachNode nl cr v)))

/-- `transform t = ok (flip t)`. -/
theorem transform_eq_flip (t : Tree) : transform t = flip t := by
  match t with
  | Tree.Null => rw [transform_null]; rfl
  | Tree.Node v Tree.Null r =>
    rw [transform_left_null, show flip (Tree.Node v Tree.Null r)
          = clone_tree (Tree.Node v Tree.Null r) from rfl]
  | Tree.Node v (Tree.Node v1 l2 r2) r =>
    rw [transform_left_node,
        show flip (Tree.Node v (Tree.Node v1 l2 r2) r)
          = (flip (Tree.Node v1 l2 r2)) >>= (fun nl => (clone_tree r) >>= (fun cr =>
              ok (attachNode nl cr v))) from rfl,
        transform_eq_flip (Tree.Node v1 l2 r2), clone_eq]
    simp only [bind_tc_ok, attach_rightmost_eq]

/-- The flipped tree, as a plain `Tree` (resolving `clone_tree` to structural equality). -/
def flipPlain : Tree → Tree
  | Tree.Null => Tree.Null
  | Tree.Node v Tree.Null r => Tree.Node v Tree.Null r
  | Tree.Node v l r => attachNode (flipPlain l) r v

/-- `flip t = ok (flipPlain t)`. -/
theorem flip_eq_ok_flipPlain (t : Tree) : flip t = ok (flipPlain t) := by
  induction t with
  | Null => rfl
  | Node v l r ihl ihr =>
    match l, ihr with
    | Tree.Null, _ =>
      show clone_tree (Tree.Node v Tree.Null r) = ok (Tree.Node v Tree.Null r)
      rw [clone_eq]
    | Tree.Node v1 a b, ihr =>
      show (flip (Tree.Node v1 a b)) >>= (fun nl => (clone_tree r) >>= (fun cr => ok (attachNode nl cr v)))
        = ok (attachNode (flipPlain (Tree.Node v1 a b)) r v)
      rw [ihl, clone_eq]
      simp only [bind_tc_ok]

/-- An algebraic identity on lists used to simplify the dropped-last right-child sequence. -/
theorem dropLast_reverse_identity {α : Type*} (M : List α) (r z : α) (hM : M ≠ []) :
    ((M.dropLast).reverse ++ [z]).dropLast ++ [r, z]
      = ((r :: M).dropLast).reverse ++ [z] := by
  match M, hM with
  | [x], _ => rfl
  | x :: y :: rest, _ =>
    have htail : (y :: rest) ≠ [] := by simp
    have hinner : ((y :: rest).dropLast.reverse ++ [x] ++ [z]).dropLast
        = (y :: rest).dropLast.reverse ++ [x] := by
      have e : ((y :: rest).dropLast.reverse ++ [x] ++ [z])
          = (((y :: rest).dropLast.reverse ++ [x]) ++ [z]) := rfl
      rw [e, List.dropLast_append_of_ne_nil (by simp : ([z] : List α) ≠ [])]
      simp
    rw [List.dropLast_cons_of_ne_nil htail, List.reverse_cons,
        List.dropLast_cons_of_ne_nil (by simp : (x :: y :: rest) ≠ []),
        List.reverse_cons, hinner,
        List.dropLast_cons_of_ne_nil htail,
        List.reverse_cons]
    conv_rhs => rw [List.append_assoc]
    rfl

end UpsideDownLemmas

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

  open UpsideDownLemmas in
  /-- `flipPlain` of a non-null tree is non-null. -/
  theorem flipPlain_ne_null : ∀ t : Tree, t ≠ Tree.Null → flipPlain t ≠ Tree.Null := by
    intro t
    induction t with
    | Null => intro h; exact absurd rfl h
    | Node v l r ihl ihr =>
      intro _
      cases l with
      | Null => exact node_ne_null _ _ _
      | Node v1 a b =>
        -- flipPlain (Node v (Node v1 a b) r) = attachNode (flipPlain (Node v1 a b)) r v
        have hfl : flipPlain (Tree.Node v1 a b) ≠ Tree.Null := ihl (node_ne_null _ _ _)
        show attachNode (flipPlain (Tree.Node v1 a b)) r v ≠ Tree.Null
        revert hfl
        generalize flipPlain (Tree.Node v1 a b) = s
        cases s with
        | Null => intro hfl; exact absurd rfl hfl
        | Node w a2 b2 =>
          cases b2 with
          | Null => intro _; exact node_ne_null _ _ _
          | Node c d e => intro _; exact node_ne_null _ _ _

  open UpsideDownLemmas in
  /-- The left-child map of the right spine of `attachNode s nl pv`. -/
  theorem rightSpine_attachNode_map_leftChild (s : Tree) (nl : Tree) (pv : Std.I64) (hs : s ≠ Tree.Null) :
      (rightSpine (attachNode s nl pv)).map leftChild
        = ((rightSpine s).map leftChild).dropLast ++ [nl, Tree.Null] := by
    induction s with
    | Null => exact absurd rfl hs
    | Node w a b ihl ihr =>
      match b with
      | Tree.Null =>
        simp only [attachNode, rightSpine, leftChild, List.map_cons, List.dropLast_cons_of_ne_nil,
          List.nil_append]
        rfl
      | Tree.Node c d e =>
        have hbne : (Tree.Node c d e : Tree) ≠ Tree.Null := node_ne_null _ _ _
        have hblist : (rightSpine (Tree.Node w a (Tree.Node c d e))).map leftChild ≠ [] := by
          simp [rightSpine]
        have hstep : attachNode (Tree.Node w a (Tree.Node c d e)) nl pv
            = Tree.Node w a (attachNode (Tree.Node c d e) nl pv) := rfl
        rw [hstep]
        simp only [rightSpine, leftChild, List.map_cons]
        rw [ihr hbne]
        simp only [rightSpine, leftChild, List.map_cons]
        rw [List.dropLast_cons_cons]
        rfl

  open UpsideDownLemmas in
  /-- If a valid tree has a null left child, then its right child is also null. -/
  def rightChildOfLeftNullForcedNull (t : Tree) (hvalid : validInput t) :
      ∀ (v : Std.I64) (r : Tree), t = Tree.Node v Tree.Null r → r = Tree.Null := by
    intro v r ht
    by_contra hr
    subst ht
    have hmem : (Tree.Node v Tree.Null r : Tree) ∈ nodes (Tree.Node v Tree.Null r) := by
      simp [nodes]
    have h2 := hvalid.2.2 _ hmem v Tree.Null r rfl hr
    exact h2.1 rfl

  open UpsideDownLemmas in
  /-- Validity propagates to the left child of a non-null tree whose left child is a node. -/
  def validInput_left_of_node (t : Tree) (hvalid : validInput t) :
      ∀ (v : Std.I64) (l r : Tree), t = Tree.Node v l r → validInput l := by
    intro v l r ht
    obtain ⟨hnum, hvals, hstruc⟩ := hvalid
    subst ht
    refine ⟨?_, ?_, ?_⟩
    · -- numNodes l ≤ 10
      have hle : numNodes l ≤ numNodes (Tree.Node v l r) := by
        simp only [numNodes]; omega
      omega
    · -- vals in range
      intro a ha
      apply hvals
      have hmem : a ∈ nodeVals l → a ∈ nodeVals (Tree.Node v l r) := by
        intro h
        simp only [nodeVals]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
      exact hmem ha
    · -- structural
      intro n hn v' l' u' hn' hu'
      apply hstruc
      · -- n ∈ nodes (Tree.Node v l r)
        have hmem : n ∈ nodes l → n ∈ nodes (Tree.Node v l r) := by
          intro h
          simp only [nodes, List.mem_append, List.mem_cons]
          exact Or.inr (Or.inl h)
        exact hmem hn
      · exact hn'
      · exact hu'

  open UpsideDownLemmas in
  /-- Characterization of the left-child map of the right spine of the flipped tree. -/
  theorem rightSpine_flipPlain_map_leftChild :
      ∀ t : Tree, validInput t → t ≠ Tree.Null →
        (rightSpine (flipPlain t)).map leftChild
          = (((leftSpine t).map rightChild).dropLast).reverse ++ [Tree.Null] := by
    intro t
    induction t with
    | Null => intro _ h; exact absurd rfl h
    | Node v l r ihl ihr =>
      intro hvalid hne
      cases l with
      | Null =>
        -- right child forced null
        have hr : r = Tree.Null := rightChildOfLeftNullForcedNull (Tree.Node v Tree.Null r) hvalid v r rfl
        subst hr
        show (rightSpine (flipPlain (Tree.Node v Tree.Null Tree.Null))).map leftChild
            = (((leftSpine (Tree.Node v Tree.Null Tree.Null)).map rightChild).dropLast).reverse
                ++ [Tree.Null]
        simp only [flipPlain, rightSpine, leftSpine, leftChild, rightChild, List.map_cons,
          List.map_nil, List.dropLast_nil, List.reverse_nil, List.nil_append]
        rfl
      | Node v1 a b =>
        have hl_valid : validInput (Tree.Node v1 a b) :=
          validInput_left_of_node (Tree.Node v (Tree.Node v1 a b) r) hvalid v (Tree.Node v1 a b) r rfl
        have hl_ne : (Tree.Node v1 a b : Tree) ≠ Tree.Null := node_ne_null _ _ _
        have ih := ihl hl_valid hl_ne
        have hflip : flipPlain (Tree.Node v (Tree.Node v1 a b) r)
            = attachNode (flipPlain (Tree.Node v1 a b)) r v := rfl
        have hs_ne : flipPlain (Tree.Node v1 a b) ≠ Tree.Null :=
          flipPlain_ne_null _ hl_ne
        rw [hflip, rightSpine_attachNode_map_leftChild _ _ _ hs_ne, ih,
          dropLast_reverse_identity _ r Tree.Null (by
            simp only [leftSpine, List.map_cons]
            intro hcontra
            exact absurd hcontra.symm (by simp [leftSpine]))]
        simp only [leftSpine, rightChild, List.map_cons]

  open UpsideDownLemmas in
  theorem spec_8 (root : Tree) (hvalid : validInput root) (hne : root ≠ Tree.Null) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        (rightSpine r).map leftChild
          = (((leftSpine root).map rightChild).dropLast).reverse ++ [Tree.Null] := by
    intro r hr
    -- transform root = flip root = ok (flipPlain root)
    have htf : transform root = flip root := transform_eq_flip root
    have hud : upside_down_binary_tree root = flip root := by
      rw [show upside_down_binary_tree root = transform root from rfl, htf]
    have hval : flip root = Result.ok r := by rw [← hud]; exact hr
    have hval2 : flip root = Result.ok (flipPlain root) := flip_eq_ok_flipPlain root
    have hroot : r = flipPlain root := by
      have := hval.symm.trans hval2
      exact Result.ok.injEq.mp this
    rw [hroot]
    exact rightSpine_flipPlain_map_leftChild root hvalid hne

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
