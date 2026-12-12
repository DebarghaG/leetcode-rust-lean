import Aegis.UpsideDownBinaryTree.Code.Funs

/-
Proof of `spec_4` (binary-tree-upside-down).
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

 theorem ok_inj {α : Type u} {x y : α}
    (h : (Result.ok x : Result α) = Result.ok y) : x = y := by
  unfold Result at h
  exact Data.Coinductive.ret_inj.mp h

  def numNodes : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => 1 + numNodes l + numNodes r

  def treeSz : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => 1 + treeSz l + treeSz r

  /-- The bottom node of the right spine of a tree has a `Null` left child. -/
  def BottomLeftNull : Tree → Prop
    | Tree.Null => True
    | Tree.Node w left right =>
        match right with
        | Tree.Null => left = Tree.Null
        | Tree.Node _ _ _ => BottomLeftNull right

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
  example (v : Std.I64) (l1 r1 : Tree) :
      ((Result.ok l1 : Result Tree) >>= fun t1 =>
          (Result.ok r1 : Result Tree) >>= fun t2 =>
            Result.ok (Tree.Node v t1 t2))
        = Result.ok (Tree.Node v l1 r1) := by
    simp

  def numNodes_clone (t : Tree) :
      ∃ r : Tree, clone_tree t = Result.ok r ∧ numNodes r = numNodes t := by
    induction t with
    | Null => exact ⟨Tree.Null, by simp [clone_tree], rfl⟩
    | Node v l r ihl ihr =>
      obtain ⟨l1, hl1, hcl1⟩ := ihl
      obtain ⟨r1, hr1, hcr1⟩ := ihr
      refine ⟨Tree.Node v l1 r1, ?_, ?_⟩
      · show clone_tree (Tree.Node v l r) = Result.ok (Tree.Node v l1 r1)
        simp [clone_tree, hl1, hr1]
      · show numNodes (Tree.Node v l1 r1) = _
        simp [numNodes, hcl1, hcr1]

  def numNodes_attach (t : Tree) (new_left : Tree) (pv : Std.I64)
      (hne : t ≠ Tree.Null) (hbl : BottomLeftNull t) :
      ∃ r : Tree, attach_rightmost t new_left pv = Result.ok r ∧
        numNodes r = numNodes t + numNodes new_left + 1 := by
    match t with
    | Tree.Null => exact absurd rfl hne
    | Tree.Node w left right =>
      match right with
      | Tree.Null =>
        -- bottom node w, hbl : left = Tree.Null
        have hleft : left = Tree.Null := hbl
        subst hleft
        exact ⟨Tree.Node w new_left (Tree.Node pv Tree.Null Tree.Null), by
          show attach_rightmost (Tree.Node w Tree.Null Tree.Null) new_left pv = _
          simp only [attach_rightmost], by
          simp only [numNodes]⟩
      | Tree.Node w' left' right' =>
        have hbl' : BottomLeftNull (Tree.Node w' left' right') := hbl
        obtain ⟨r1, hr1, hc1⟩ := numNodes_attach (Tree.Node w' left' right') new_left pv
          (by simp) hbl'
        refine ⟨Tree.Node w left r1, ?_, ?_⟩
        · show attach_rightmost (Tree.Node w left (Tree.Node w' left' right')) new_left pv = _
          simp [attach_rightmost, hr1]
        · show numNodes (Tree.Node w left r1) = _
          simp only [numNodes, hc1]
          ring

  -- `validInput` is inherited by children and sub-nodes.
  theorem validInput_left (v : Std.I64) (l r : Tree) (h : validInput (Tree.Node v l r)) :
      validInput l := by
    obtain ⟨hsize, hvals, hnodes⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · simp only [numNodes] at hsize ⊢; omega
    · intro a ha
      have hsub : nodeVals l ⊆ nodeVals (Tree.Node v l r) := by
        intro x hx
        simp only [nodeVals, List.mem_cons, List.mem_append] at hx ⊢
        tauto
      exact hvals a (hsub ha)
    · intro n hn
      have hsub : nodes l ⊆ nodes (Tree.Node v l r) := by
        intro x hx
        simp only [nodes, List.mem_cons, List.mem_append] at hx ⊢
        tauto
      intro a b c heq hc
      exact hnodes n (hsub hn) a b c heq hc

  theorem validInput_right (v : Std.I64) (l r : Tree) (h : validInput (Tree.Node v l r)) :
      validInput r := by
    obtain ⟨hsize, hvals, hnodes⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · simp only [numNodes] at hsize ⊢; omega
    · intro a ha
      have hsub : nodeVals r ⊆ nodeVals (Tree.Node v l r) := by
        intro x hx
        simp only [nodeVals, List.mem_cons, List.mem_append] at hx ⊢
        tauto
      exact hvals a (hsub ha)
    · intro n hn
      have hsub : nodes r ⊆ nodes (Tree.Node v l r) := by
        intro x hx
        simp only [nodes, List.mem_cons, List.mem_append] at hx ⊢
        tauto
      intro a b c heq hc
      exact hnodes n (hsub hn) a b c heq hc

  -- Every subtree appearing in `nodes t` is itself a valid input.
  theorem validInput_of_mem_nodes (t : Tree) :
      validInput t → ∀ n, n ∈ nodes t → validInput n := by
    induction t with
    | Null => intro h n hn; simp [nodes] at hn
    | Node v l r ihl ihr =>
      intro h n hn
      simp only [nodes, List.mem_cons, List.mem_append] at hn
      rcases hn with heq | hnl | hnr
      · rw [heq]; exact h
      · exact ihl (validInput_left v l r h) n hnl
      · exact ihr (validInput_right v l r h) n hnr

  -- `clone_tree` preserves `BottomLeftNull`. Recursion descends the right spine.
  theorem clone_bottomNull (t : Tree) (h : BottomLeftNull t) :
      ∃ r : Tree, clone_tree t = Result.ok r ∧ BottomLeftNull r := by
    match t with
    | Tree.Null => exact ⟨Tree.Null, by simp [clone_tree], trivial⟩
    | Tree.Node v left right =>
      cases right with
      | Null =>
        -- right = Null ⇒ BottomLeftNull t says left = Null
        have hleft : left = Tree.Null := h
        subst hleft
        exact ⟨Tree.Node v Tree.Null Tree.Null, by simp [clone_tree], rfl⟩
      | Node w' left' right' =>
        -- recurse on the right child (which has BottomLeftNull `h`)
        obtain ⟨c2, hc2, hbc2⟩ :=
          clone_bottomNull (Tree.Node w' left' right') h
        -- explicit clones of the left child and of left', right'
        obtain ⟨c1, hc1, _⟩ := numNodes_clone left
        obtain ⟨a1, ha1, _⟩ := numNodes_clone left'
        obtain ⟨a2, ha2, _⟩ := numNodes_clone right'
        -- recover the explicit Node form of c2
        have hc2eq : c2 = Tree.Node w' a1 a2 := by
          have key : (Result.ok c2 : Result Tree) = Result.ok (Tree.Node w' a1 a2) := by
            rw [← hc2]
            show clone_tree (Tree.Node w' left' right') = _
            simp [clone_tree, ha1, ha2]
          exact ok_inj key
        refine ⟨Tree.Node v c1 c2, ?_, ?_⟩
        · show clone_tree (Tree.Node v left (Tree.Node w' left' right')) = _
          simp only [clone_tree]
          rw [hc1, ha1, ha2, hc2eq]
          simp
        · show BottomLeftNull (Tree.Node v c1 c2)
          rw [hc2eq] at hbc2 ⊢
          exact hbc2

  -- Explicit (tree-valued) recursion mirroring `attach_rightmost`.
  def attachRightmostAux : (t : Tree) → (new_left : Tree) → (pv : Std.I64) → Tree :=
    fun t new_left pv =>
      match t with
      | Tree.Null => Tree.Null
      | Tree.Node w left right =>
        match right with
        | Tree.Null => Tree.Node w new_left (Tree.Node pv Tree.Null Tree.Null)
        | Tree.Node w' left' right' =>
          Tree.Node w left (attachRightmostAux (Tree.Node w' left' right') new_left pv)

  -- `attach_rightmost` computes the explicit tree.
  theorem attach_rightmost_eq (t : Tree) (new_left : Tree) (pv : Std.I64)
      (hne : t ≠ Tree.Null) :
      attach_rightmost t new_left pv = Result.ok (attachRightmostAux t new_left pv) := by
    match t with
    | Tree.Null => exact absurd rfl hne
    | Tree.Node w left right =>
      match right with
      | Tree.Null =>
        show attach_rightmost (Tree.Node w left Tree.Null) new_left pv = _
        simp [attach_rightmost, attachRightmostAux]
      | Tree.Node w' left' right' =>
        have hne' : (Tree.Node w' left' right') ≠ Tree.Null := by simp
        have hrec : attach_rightmost (Tree.Node w' left' right') new_left pv
            = Result.ok (attachRightmostAux (Tree.Node w' left' right') new_left pv) :=
          attach_rightmost_eq (Tree.Node w' left' right') new_left pv hne'
        show attach_rightmost (Tree.Node w left (Tree.Node w' left' right')) new_left pv
            = Result.ok (attachRightmostAux (Tree.Node w left (Tree.Node w' left' right')) new_left pv)
        simp only [attach_rightmost]
        rw [hrec]
        simp only [bind_ok, attachRightmostAux]

  -- `attachRightmostAux` of any `Node` tree is itself a `Node` (three fields).
  theorem attachRightmostAux_isNode (w : Std.I64) (left right : Tree) (new_left : Tree)
      (pv : Std.I64) :
      ∃ (a : Std.I64) (b c : Tree), attachRightmostAux (Tree.Node w left right) new_left pv
        = Tree.Node a b c := by
    match right with
    | Tree.Null => exact ⟨w, new_left, Tree.Node pv Tree.Null Tree.Null, rfl⟩
    | Tree.Node w' left' right' =>
      -- output = Node w left (attachRightmostAux (Node w' left' right'))
      exact ⟨w, left, attachRightmostAux (Tree.Node w' left' right') new_left pv, rfl⟩

  -- The right child of `attachRightmostAux (Node w left right)` is itself a `Node`.
  theorem attachRightmostAux_rightChild_isNode (w : Std.I64) (left right : Tree)
      (new_left : Tree) (pv : Std.I64) :
      ∃ (a : Std.I64) (b c : Tree), attachRightmostAux (Tree.Node w left right) new_left pv
        = Tree.Node a b c ∧ ∃ (a' : Std.I64) (b' c' : Tree), c = Tree.Node a' b' c' := by
    match right with
    | Tree.Null => exact ⟨w, new_left, Tree.Node pv Tree.Null Tree.Null, rfl,
        ⟨pv, Tree.Null, Tree.Null, rfl⟩⟩
    | Tree.Node w' left' right' =>
      obtain ⟨a', b', c', hc'⟩ :=
        attachRightmostAux_isNode w' left' right' new_left pv
      exact ⟨w, left, attachRightmostAux (Tree.Node w' left' right') new_left pv, rfl,
        a', b', c', hc'⟩

  -- If the right child of `Node a b c` is itself a Node, then `BottomLeftNull` of the
  -- whole tree is equivalent to `BottomLeftNull` of that right child.
  theorem bottomLeftNull_of_rightNode (a : Std.I64) (b c : Tree)
      (hc : ∃ (a' : Std.I64) (b' c' : Tree), c = Tree.Node a' b' c') (h : BottomLeftNull c) :
      BottomLeftNull (Tree.Node a b c) := by
    cases c with
    | Null => exact absurd hc (by simp)
    | Node a' b' c' => exact h

  -- `attachRightmostAux` preserves `BottomLeftNull`.
  theorem attachRightmostAux_bottomNull (t : Tree) (new_left : Tree) (pv : Std.I64)
      (hbl : BottomLeftNull t) :
      BottomLeftNull (attachRightmostAux t new_left pv) := by
    match t with
    | Tree.Null => simp only [attachRightmostAux, BottomLeftNull]
    | Tree.Node w left right =>
      match right with
      | Tree.Null => simp only [attachRightmostAux, BottomLeftNull]
      | Tree.Node w' left' right' =>
        have hrec : BottomLeftNull (attachRightmostAux (Tree.Node w' left' right') new_left pv) :=
          attachRightmostAux_bottomNull (Tree.Node w' left' right') new_left pv hbl
        -- the right child `attachRightmostAux (Node w' left' right')` is a Node `a' b' c'`
        obtain ⟨a', b', c', hcX⟩ :=
          attachRightmostAux_isNode w' left' right' new_left pv
        -- the goal is defeq to `BottomLeftNull (Node w left Y)` with Y the right child
        exact bottomLeftNull_of_rightNode w left
          (attachRightmostAux (Tree.Node w' left' right') new_left pv)
          ⟨a', b', c', hcX⟩ hrec

  -- `attach_rightmost` preserves `BottomLeftNull` when the tree is non-null.
  theorem attach_rightmost_bottomNull (t : Tree) (new_left : Tree) (pv : Std.I64)
      (hne : t ≠ Tree.Null) (hbl : BottomLeftNull t) :
      ∃ r : Tree, attach_rightmost t new_left pv = Result.ok r ∧ BottomLeftNull r := by
    exact ⟨attachRightmostAux t new_left pv,
      attach_rightmost_eq t new_left pv hne,
      attachRightmostAux_bottomNull t new_left pv hbl⟩

  -- `transform` of a non-null tree yields a non-null tree.
  theorem transform_count (t : Tree) (hvalid : validInput t) :
      ∃ r : Tree, transform t = Result.ok r ∧ numNodes r = numNodes t ∧ BottomLeftNull r := by
    match t with
    | Tree.Null => exact ⟨Tree.Null, by show transform Tree.Null = _; simp [transform], by simp only [numNodes], trivial⟩
    | Tree.Node v left right =>
      cases left with
      | Null =>
        -- left = Null ⇒ validInput forces right = Null, so t = Node v Null Null
        have hright : right = Tree.Null := by
          by_contra hr
          have := (hvalid.2.2 (Tree.Node v Tree.Null right) (by simp [nodes]) v Tree.Null right rfl hr).1
          exact this rfl
        subst hright
        -- transform t = clone_tree t
        obtain ⟨r, hr, hcount⟩ := numNodes_clone (Tree.Node v Tree.Null Tree.Null)
        obtain ⟨r2, hr2, hbl2⟩ := clone_bottomNull (Tree.Node v Tree.Null Tree.Null) (by trivial)
        have hrr : r = r2 := by
          have heq2 : (Result.ok r : Result Tree) = Result.ok r2 := hr.symm.trans hr2
          exact ok_inj heq2
        refine ⟨r2, ?_, ?_, ?_⟩
        · have ht : transform (Tree.Node v Tree.Null Tree.Null)
              = clone_tree (Tree.Node v Tree.Null Tree.Null) := by
            simp only [transform]
          rw [ht, hr2]
        · rw [← hrr]; exact hcount
        · exact hbl2
      | Node w left' right' =>
        -- recurse on the left child (a whole node), which is a valid input
        have hvalid_node : validInput (Tree.Node w left' right') :=
          validInput_of_mem_nodes _ hvalid _
            (by simp [nodes])
        obtain ⟨rl, hrl, hcountl, hblrl⟩ :=
          transform_count (Tree.Node w left' right') hvalid_node
        have hne_rl : rl ≠ Tree.Null := by
          intro hnull
          have hcontra : numNodes rl = numNodes (Tree.Node w left' right') := hcountl
          rw [hnull] at hcontra
          simp [numNodes] at hcontra
        obtain ⟨rc, hrc, hcountc⟩ := numNodes_clone right
        obtain ⟨r, hr, hcount⟩ := numNodes_attach rl rc v hne_rl hblrl
        obtain ⟨r3, hr3, hbl3⟩ :=
          attach_rightmost_bottomNull rl rc v hne_rl hblrl
        have hrr3 : r = r3 := by
          have heq3 : (Result.ok r : Result Tree) = Result.ok r3 := hr.symm.trans hr3
          exact ok_inj heq3
        refine ⟨r, ?_, ?_, ?_⟩
        · show transform (Tree.Node v (Tree.Node w left' right') right) = Result.ok r
          have htf : transform (Tree.Node v (Tree.Node w left' right') right)
              = attach_rightmost rl rc v := by
            simp only [transform]
            rw [hrl, hrc]
            simp only [bind_ok]
          rw [htf, hr]
        · show numNodes r = numNodes (Tree.Node v (Tree.Node w left' right') right)
          rw [hcount, hcountc, hcountl]
          simp only [numNodes]; ring
        · rw [hrr3]; exact hbl3

  theorem spec_4 (root : Tree) (hvalid : validInput root) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        numNodes r = numNodes root := by
    intro r hr
    obtain ⟨r', hr', hcount, _⟩ := transform_count root hvalid
    have heq : upside_down_binary_tree root = Result.ok r' := by
      show transform root = Result.ok r'
      exact hr'
    have hrr : r = r' := by
      have heq2 : (Result.ok r : Result Tree) = Result.ok r' := hr.symm.trans heq
      exact ok_inj heq2
    rw [hrr, hcount]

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
