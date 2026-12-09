import Aegis.UpsideDownBinaryTree.Code.Funs

/-
Proof of `spec_10` (binary-tree-upside-down).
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

  theorem transform_Null :
      Aegis.UpsideDownBinaryTree.transform Tree.Null = Result.ok Tree.Null := by
    unfold Aegis.UpsideDownBinaryTree.transform
    rfl

  theorem transform_Node_left_null (v : Std.I64) (r : Tree) :
      Aegis.UpsideDownBinaryTree.transform (Tree.Node v Tree.Null r) =
        clone_tree (Tree.Node v Tree.Null r) := by
    unfold Aegis.UpsideDownBinaryTree.transform
    rfl

  theorem transform_Node_left_node (v v' : Std.I64) (l r l' r' : Tree) :
      Aegis.UpsideDownBinaryTree.transform (Tree.Node v (Tree.Node v' l' r') r) =
        (do let n ← Aegis.UpsideDownBinaryTree.transform (Tree.Node v' l' r');
            let t1 ← Aegis.UpsideDownBinaryTree.clone_tree r;
            Aegis.UpsideDownBinaryTree.attach_rightmost n t1 v) := by
    conv_lhs => unfold Aegis.UpsideDownBinaryTree.transform

  open Aegis.UpsideDownBinaryTree in
  theorem clone_tree_Null : clone_tree Tree.Null = Result.ok Tree.Null := by
    conv_lhs => unfold Aegis.UpsideDownBinaryTree.clone_tree

  open Aegis.UpsideDownBinaryTree in
  theorem clone_tree_Node (v : Std.I64) (l r : Tree) :
      clone_tree (Tree.Node v l r) =
        (do let t1 ← clone_tree l; let t2 ← clone_tree r;
            Result.ok (Tree.Node v t1 t2)) := by
    conv_lhs => unfold Aegis.UpsideDownBinaryTree.clone_tree

  open Aegis.UpsideDownBinaryTree in
  theorem clone_tree_ok (t : Tree) : ∃ s : Tree, clone_tree t = Result.ok s := by
    induction t with
    | Null => exact ⟨Tree.Null, clone_tree_Null⟩
    | Node v l r ihl ihr =>
      obtain ⟨sl, hsl⟩ := ihl
      obtain ⟨sr, hsr⟩ := ihr
      refine ⟨Tree.Node v sl sr, ?_⟩
      rw [clone_tree_Node, hsl, hsr]
      simp

  open Aegis.UpsideDownBinaryTree in
  theorem attach_rightmost_Null (new_left : Tree) (p : Std.I64) :
      attach_rightmost Tree.Null new_left p = Result.ok Tree.Null := by
    rw [Aegis.UpsideDownBinaryTree.attach_rightmost]

  open Aegis.UpsideDownBinaryTree in
  theorem attach_rightmost_Node_null_right (a : Std.I64) (lc new_left : Tree) (p : Std.I64) :
      attach_rightmost (Tree.Node a lc Tree.Null) new_left p =
        Result.ok (Tree.Node a new_left (Tree.Node p Tree.Null Tree.Null)) := by
    rw [Aegis.UpsideDownBinaryTree.attach_rightmost]

  open Aegis.UpsideDownBinaryTree in
  theorem attach_rightmost_ok (t : Tree) (new_left : Tree) (p : Std.I64) :
      ∃ s : Tree, attach_rightmost t new_left p = Result.ok s := by
    induction t with
    | Null => exact ⟨Tree.Null, attach_rightmost_Null _ _⟩
    | Node a lc rc ihl ihr =>
      rcases rc with _ | ⟨b, lc2, rc2⟩
      · exact ⟨Tree.Node a new_left (Tree.Node p Tree.Null Tree.Null), attach_rightmost_Node_null_right _ _ _ _⟩
      · obtain ⟨s, hs⟩ := ihr
        refine ⟨Tree.Node a lc s, ?_⟩
        show attach_rightmost (Tree.Node a lc (Tree.Node b lc2 rc2)) new_left p
            = Result.ok (Tree.Node a lc s)
        rw [Aegis.UpsideDownBinaryTree.attach_rightmost, hs]
        simp

  -- length of the right spine
  def rsl : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ _ r => 1 + rsl r

  -- Height of the result of attach_rightmost, by the shape of the input tree.
  open Aegis.UpsideDownBinaryTree in
  theorem attach_rightmost_node_null (a : Std.I64) (lc new_left : Tree) (p : Std.I64) :
      attach_rightmost (Tree.Node a lc Tree.Null) new_left p
        = Result.ok (Tree.Node a new_left (Tree.Node p Tree.Null Tree.Null)) := by
    conv_lhs => unfold Aegis.UpsideDownBinaryTree.attach_rightmost

  theorem attach_rightmost_node_node (a : Std.I64) (lc : Tree) (b : Std.I64) (lc2 rc2 : Tree)
      (new_left : Tree) (p : Std.I64) :
      ∃ s' : Tree, attach_rightmost (Tree.Node a lc (Tree.Node b lc2 rc2)) new_left p
        = Result.ok (Tree.Node a lc s')
          ∧ attach_rightmost (Tree.Node b lc2 rc2) new_left p = Result.ok s' := by
    obtain ⟨s', hs'⟩ := attach_rightmost_ok (Tree.Node b lc2 rc2) new_left p
    refine ⟨s', ?_, hs'⟩
    show attach_rightmost (Tree.Node a lc (Tree.Node b lc2 rc2)) new_left p
        = Result.ok (Tree.Node a lc s')
    conv_lhs => unfold Aegis.UpsideDownBinaryTree.attach_rightmost
    rw [hs']
    simp

  -- Structural (well-formedness) preservation: right-spine left children are leaves.
  open Aegis.UpsideDownBinaryTree in
  theorem height_attach_rightmost_Null (new_left : Tree) (p : Std.I64) :
      ∃ s : Tree, attach_rightmost Tree.Null new_left p = Result.ok s ∧ height s = 0 := by
    exact ⟨Tree.Null, attach_rightmost_Null _ _, rfl⟩

  open Aegis.UpsideDownBinaryTree in
  theorem height_attach_rightmost_node_null (a : Std.I64) (lc new_left : Tree) (p : Std.I64) :
      ∃ s : Tree, attach_rightmost (Tree.Node a lc Tree.Null) new_left p = Result.ok s
        ∧ height s = 1 + max (height new_left) 1 := by
    exact ⟨Tree.Node a new_left (Tree.Node p Tree.Null Tree.Null),
      attach_rightmost_Node_null_right _ _ _ _, rfl⟩

  -- Predicate: every node on the right spine has a left child of height ≤ 1.
  def spineLeaves : Tree → Prop
    | Tree.Null => True
    | Tree.Node _ lc R => height lc ≤ 1 ∧ spineLeaves R

  -- Height of attach_rightmost on a right-chain with leaf left children (non-null input).
  theorem height_attach_rightmost_chain (T : Tree) (new_left : Tree) (p : Std.I64)
      (hTne : T ≠ Tree.Null) (hT : spineLeaves T) (hnl : height new_left ≤ 1) :
      ∃ s : Tree, attach_rightmost T new_left p = Result.ok s ∧ height s = rsl T + 1 := by
    -- induct on the right-spine length
    revert hTne hT hnl
    generalize hn : rsl T = n
    induction n using Nat.strong_induction_on generalizing T with
    | _ n ih =>
      intro hTne hT hnl
      subst hn
      cases T with
      | Null => exact absurd rfl hTne
      | Node a lc R =>
        rcases R with _ | ⟨b, lc2, rc2⟩
        · -- R = Null: base
          refine ⟨Tree.Node a new_left (Tree.Node p Tree.Null Tree.Null),
            attach_rightmost_Node_null_right _ _ _ _, ?_⟩
          have hlc : height lc ≤ 1 := hT.1
          have hleaf : height (Tree.Node p Tree.Null Tree.Null) = 1 := rfl
          simp only [rsl, height]
          omega
        · -- R = Node: recursive
          have hR : spineLeaves (Tree.Node b lc2 rc2) := hT.2
          have hlt : rsl (Tree.Node b lc2 rc2) < rsl (Tree.Node a lc (Tree.Node b lc2 rc2)) := by
            simp [rsl]
          have hTneR : (Tree.Node b lc2 rc2 : Tree) ≠ Tree.Null := by
            intro h; cases h
          obtain ⟨s', hs', hs'h⟩ := ih (rsl (Tree.Node b lc2 rc2)) hlt
            (Tree.Node b lc2 rc2) rfl hTneR hR hnl
          obtain ⟨s'', hs''eq, hs''⟩ :=
            attach_rightmost_node_node a lc b lc2 rc2 new_left p
          have hseq : s' = s'' := by
            have : Result.ok s' = Result.ok s'' := hs'.symm.trans hs''
            simpa using this
          subst hseq
          refine ⟨Tree.Node a lc s', hs''eq, ?_⟩
          have hlc : height lc ≤ 1 := hT.1
          simp only [height, rsl] at *
          omega

  /-- Define height(Null)=0 and height(Node(_,l,u))=1+max(height(l),height(u)). Let r be the returned tree. Then height(r)=height(root).
    Preconditions: root is a valid problem input: its number of nodes is between 0 and 10, every node value is in [1,10], and every right child has a left sibling and no children. -/
  -- Monotonicity of validInput on subtrees.
  theorem validInput_left {v : Std.I64} {l r : Tree} (h : validInput (Tree.Node v l r)) :
      validInput l := by
    obtain ⟨hn, hv, hc⟩ := h
    have hnn : numNodes (Tree.Node v l r) = 1 + numNodes l + numNodes r := rfl
    refine ⟨?_, ?_, ?_⟩
    · omega
    · intro a ha
      apply hv
      simp only [nodeVals] at *
      exact List.mem_cons_of_mem _ (List.mem_append_left _ ha)
    · intro n hn' v' l' u' heq
      have hmem : n ∈ nodes (Tree.Node v l r) :=
        List.mem_cons_of_mem _ (List.mem_append_left _ hn')
      exact hc n hmem v' l' u' heq

  theorem validInput_right {v : Std.I64} {l r : Tree} (h : validInput (Tree.Node v l r)) :
      validInput r := by
    obtain ⟨hn, hv, hc⟩ := h
    have hnn : numNodes (Tree.Node v l r) = 1 + numNodes l + numNodes r := rfl
    refine ⟨?_, ?_, ?_⟩
    · omega
    · intro a ha
      apply hv
      simp only [nodeVals] at *
      exact List.mem_cons_of_mem _ (List.mem_append_right _ ha)
    · intro n hn' v' l' u' heq
      have hmem : n ∈ nodes (Tree.Node v l r) :=
        List.mem_cons_of_mem _ (List.mem_append_right _ hn')
      exact hc n hmem v' l' u' heq

  -- Height of a valid comb equals its left-spine length.
  theorem height_eq_leftSpine_length (s : Tree) (hs : validInput s) :
      height s = (leftSpine s).length := by
    revert hs
    induction s with
    | Null => intro _; simp [height, leftSpine]
    | Node v l r ihl ihr =>
      intro hs
      rcases l with _ | ⟨v', l', r'⟩
      · -- l = Null, so r = Null by validInput
        have hr : r = Tree.Null := by
          by_contra hne
          have hmem : (Tree.Node v Tree.Null r : Tree) ∈ nodes (Tree.Node v Tree.Null r) := by
            simp only [nodes]; exact List.mem_cons_self
          exact (hs.2.2 (Tree.Node v Tree.Null r) hmem v Tree.Null r rfl hne).1 rfl
        subst hr
        simp [height, leftSpine]
      · -- l = Node v' l' r'
        have hlval : validInput (Tree.Node v' l' r') := validInput_left hs
        have hheight_l : height (Tree.Node v' l' r') = (leftSpine (Tree.Node v' l' r')).length :=
          ihl hlval
        -- r is a leaf or null, so height r ≤ 1 ≤ height l
        have hr_le : height r ≤ height (Tree.Node v' l' r') := by
          rcases r with _ | ⟨w, lr1, lr2⟩
          · have hl1 : (leftSpine (Tree.Node v' l' r')).length ≥ 1 := by simp [leftSpine]
            rw [hheight_l]
            simp only [height]; omega
          · -- r = Node w lr1 lr2 : must be a leaf by validInput
            have hmem : (Tree.Node v (Tree.Node v' l' r') (Tree.Node w lr1 lr2) : Tree) ∈
                nodes (Tree.Node v (Tree.Node v' l' r') (Tree.Node w lr1 lr2)) := by
              simp only [nodes]; exact List.mem_cons_self
            have hleaf := (hs.2.2 (Tree.Node v (Tree.Node v' l' r') (Tree.Node w lr1 lr2)) hmem
              v (Tree.Node v' l' r') (Tree.Node w lr1 lr2) rfl
              (by simp)).2
            have hr_leaf := hleaf w lr1 lr2 rfl
            have hrval : validInput (Tree.Node w lr1 lr2) := validInput_right hs
            have hrh : height (Tree.Node w lr1 lr2) =
                (leftSpine (Tree.Node w lr1 lr2)).length := ihr hrval
            have hleaf_len : (leftSpine (Tree.Node w lr1 lr2)).length = 1 := by
              simp only [leftSpine, hr_leaf.1, hr_leaf.2]; rfl
            have hl1 : (leftSpine (Tree.Node v' l' r')).length ≥ 1 := by simp [leftSpine]
            have hr_height : height (Tree.Node w lr1 lr2) = 1 := by
              rw [hrh, hleaf_len]
            have hl_height : height (Tree.Node v' l' r') ≥ 1 := by
              simp only [height]; omega
            -- goal: height (Node w lr1 lr2) ≤ height (Node v' l' r')
            rw [hr_height]
            omega
        have hheight_exp : height (Tree.Node v' l' r') = 1 + max (height l') (height r') := rfl
        have hlen : (leftSpine (Tree.Node v' l' r')).length = (leftSpine l').length + 1 := by
          simp [leftSpine]
        simp only [height, leftSpine, List.length_cons]
        omega

  -- spineLeaves is preserved by attach_rightmost when the attached left child is short.
  open Aegis.UpsideDownBinaryTree in
  theorem spineLeaves_attach_rightmost :
      ∀ (t' : Tree) (nl : Tree) (v : Std.I64), spineLeaves t' → height nl ≤ 1 →
        ∀ s, attach_rightmost t' nl v = Result.ok s → spineLeaves s := by
    intro t'
    induction t' with
    | Null =>
      intro nl v _ _ s hs
      have hsN : s = Tree.Null := by
        have := hs
        rw [attach_rightmost_Null] at this
        exact (Result.ok.injEq).mp this.symm
      subst hsN; simp only [spineLeaves]
    | Node a lc rc ihl ihr =>
      intro nl v hT hnl s hs
      rcases rc with _ | ⟨b, lc2, rc2⟩
      · -- rc = Null: base
        have heq : attach_rightmost (Tree.Node a lc Tree.Null) nl v
            = Result.ok (Tree.Node a nl (Tree.Node v Tree.Null Tree.Null)) :=
          attach_rightmost_Node_null_right _ _ _ _
        rw [heq] at hs
        have hseq : s = Tree.Node a nl (Tree.Node v Tree.Null Tree.Null) :=
          (Result.ok.injEq).mp hs.symm
        subst hseq
        simp only [spineLeaves]
        exact ⟨hnl, by simp [height], True.intro⟩
      · -- rc = Node: recursive
        obtain ⟨s1, hs1, hs2⟩ := attach_rightmost_node_node a lc b lc2 rc2 nl v
        rw [hs1] at hs
        have hseq : s = Tree.Node a lc s1 := (Result.ok.injEq).mp hs.symm
        subst hseq
        have hsub : spineLeaves s1 := ihr nl v hT.2 hnl s1 hs2
        simp only [spineLeaves]
        exact ⟨hT.1, hsub⟩

  -- rsl grows by exactly one under attach_rightmost on a non-null tree.
  open Aegis.UpsideDownBinaryTree in
  theorem rsl_attach_rightmost :
      ∀ (t : Tree) (nl : Tree) (p : Std.I64), t ≠ Tree.Null →
        ∀ s, attach_rightmost t nl p = Result.ok s → rsl s = rsl t + 1 := by
    intro t
    induction t with
    | Null => intro nl p h _; exact absurd rfl h
    | Node a lc rc ihl ihr =>
      intro nl p hne s hs
      rcases rc with _ | ⟨b, lc2, rc2⟩
      · -- rc = Null
        have heq : attach_rightmost (Tree.Node a lc Tree.Null) nl p
            = Result.ok (Tree.Node a nl (Tree.Node p Tree.Null Tree.Null)) :=
          attach_rightmost_Node_null_right _ _ _ _
        rw [heq] at hs
        have hseq : s = Tree.Node a nl (Tree.Node p Tree.Null Tree.Null) :=
          (Result.ok.injEq).mp hs.symm
        subst hseq
        simp [rsl]
      · -- rc = Node
        obtain ⟨s1, hs1, hs2⟩ := attach_rightmost_node_node a lc b lc2 rc2 nl p
        rw [hs1] at hs
        have hseq : s = Tree.Node a lc s1 := (Result.ok.injEq).mp hs.symm
        subst hseq
        have hneR : (Tree.Node b lc2 rc2 : Tree) ≠ Tree.Null := by intro h; cases h
        have := ihr nl p hneR s1 hs2
        simp only [rsl] at this ⊢
        omega

  -- The shape produced by transform on a valid input.
  theorem transformShape :
      ∀ (s : Tree), validInput s →
        ∃ t : Tree, transform s = Result.ok t ∧ spineLeaves t ∧
          rsl t = (leftSpine s).length ∧ height t = height s := by
    intro s
    generalize hn : numNodes s = n
    induction n using Nat.strong_induction_on generalizing s with
    | _ n ih =>
      subst hn
      intro hs
      cases s with
      | Null =>
        exact ⟨Tree.Null, transform_Null, True.intro, by simp [rsl, leftSpine], by simp [height]⟩
      | Node v l r =>
        rcases l with _ | ⟨v', l', r'⟩
        · -- l = Null ⇒ r = Null (single node)
          have hr : r = Tree.Null := by
            by_contra hne
            have hmem : (Tree.Node v Tree.Null r : Tree) ∈ nodes (Tree.Node v Tree.Null r) := by
              simp only [nodes]; exact List.mem_cons_self
            exact (hs.2.2 (Tree.Node v Tree.Null r) hmem v Tree.Null r rfl hne).1 rfl
          subst hr
          refine ⟨Tree.Node v Tree.Null Tree.Null, ?_, ?_, ?_, ?_⟩
          · have ht : transform (Tree.Node v Tree.Null Tree.Null)
                = clone_tree (Tree.Node v Tree.Null Tree.Null) := transform_Node_left_null v Tree.Null
            have hcl : clone_tree (Tree.Node v Tree.Null Tree.Null)
                = Result.ok (Tree.Node v Tree.Null Tree.Null) := by
              rw [clone_tree_Node]; simp [clone_tree_Null]
            rw [ht, hcl]
          · simp only [spineLeaves]; exact ⟨by simp [height], True.intro⟩
          · simp [rsl, leftSpine]
          · simp [height]
        · -- l = Node v' l' r'
          have hlval : validInput (Tree.Node v' l' r') := validInput_left hs
          have hlt : numNodes (Tree.Node v' l' r') < numNodes (Tree.Node v (Tree.Node v' l' r') r) := by
            have : numNodes (Tree.Node v (Tree.Node v' l' r') r)
                = 1 + numNodes (Tree.Node v' l' r') + numNodes r := rfl
            omega
          obtain ⟨t', ht'eq, ht'spine, ht'rsl, ht'height⟩ :=
            ih (numNodes (Tree.Node v' l' r')) hlt (Tree.Node v' l' r') rfl hlval
          -- r is a leaf (right child with left sibling), so height r ≤ 1
          have hr_leaf : height r ≤ 1 := by
            rcases r with _ | ⟨w, lr1, lr2⟩
            · simp [height]
            · -- r = Node w lr1 lr2 ; it is a leaf (right child of the root) by validInput
              have hmem : (Tree.Node v (Tree.Node v' l' r') (Tree.Node w lr1 lr2) : Tree) ∈
                  nodes (Tree.Node v (Tree.Node v' l' r') (Tree.Node w lr1 lr2)) := by
                simp only [nodes]; exact List.mem_cons_self
              -- apply the constraint to the ROOT node, whose right child is r
              have hleaf := (hs.2.2 (Tree.Node v (Tree.Node v' l' r') (Tree.Node w lr1 lr2)) hmem
                v (Tree.Node v' l' r') (Tree.Node w lr1 lr2) rfl (by simp)).2
              -- hleaf : isLeaf (Node w lr1 lr2) ⇒ lr1 = Null ∧ lr2 = Null
              have hr_leaf_eq := hleaf w lr1 lr2 rfl
              obtain ⟨e1, e2⟩ := hr_leaf_eq
              subst e1; subst e2
              simp [height]
          -- clone r has height ≤ 1
          have hclone_r : ∃ cr : Tree, clone_tree r = Result.ok cr ∧ height cr ≤ 1 := by
            obtain ⟨cr, hcr⟩ := clone_tree_ok r
            refine ⟨cr, hcr, ?_⟩
            rcases r with _ | ⟨w, lr1, lr2⟩
            · -- r = Null ⇒ cr = Null
              have hcn : cr = Tree.Null := by
                rw [clone_tree_Null] at hcr
                exact ((Result.ok.injEq).mp hcr).symm
              subst hcn; simp [height]
            · -- r = Node w lr1 lr2 : leaf (right child of the root)
              have hmem : (Tree.Node v (Tree.Node v' l' r') (Tree.Node w lr1 lr2) : Tree) ∈
                  nodes (Tree.Node v (Tree.Node v' l' r') (Tree.Node w lr1 lr2)) := by
                simp only [nodes]; exact List.mem_cons_self
              -- apply the constraint to the ROOT node, whose right child is r
              have hleaf := (hs.2.2 (Tree.Node v (Tree.Node v' l' r') (Tree.Node w lr1 lr2)) hmem
                v (Tree.Node v' l' r') (Tree.Node w lr1 lr2) rfl (by simp)).2
              have hr_leaf_eq := hleaf w lr1 lr2 rfl
              -- cr = Node w Null Null, height 1 ≤ 1
              have hcr_eq : cr = Tree.Node w Tree.Null Tree.Null := by
                rw [clone_tree_Node, hr_leaf_eq.1, hr_leaf_eq.2] at hcr
                simp only [clone_tree_Null, bind_ok] at hcr
                exact ((Result.ok.injEq).mp hcr).symm
              rw [hcr_eq]; simp [height]
          obtain ⟨cr, hcr_eq, hcr_height⟩ := hclone_r
          -- result of transform
          have htransform : transform (Tree.Node v (Tree.Node v' l' r') r)
              = (do let nn ← transform (Tree.Node v' l' r');
                    let tt1 ← clone_tree r;
                    attach_rightmost nn tt1 v) := transform_Node_left_node v v' l' r l' r'
          -- combine
          obtain ⟨s, hs_eq⟩ := attach_rightmost_ok t' cr v
          have hres : transform (Tree.Node v (Tree.Node v' l' r') r) = Result.ok s := by
            rw [htransform, ht'eq, hcr_eq]
            simp only [bind_ok]
            exact hs_eq
          -- spineLeaves of s
          have hsp : spineLeaves s :=
            spineLeaves_attach_rightmost t' cr v ht'spine hcr_height s hs_eq
          -- rsl s = rsl t' + 1
          have hne_t' : t' ≠ Tree.Null := by
            intro h
            have hge : height (Tree.Node v' l' r') ≥ 1 := by simp only [height]; omega
            rw [h] at ht'height
            simp only [height] at ht'height
            omega
          have hrsl_s : rsl s = rsl t' + 1 :=
            rsl_attach_rightmost t' cr v hne_t' s hs_eq
          -- height s = rsl t' + 1 via chain lemma
          have hheight_s : height s = rsl t' + 1 := by
            obtain ⟨s2, hs2_eq, hs2_h⟩ :=
              height_attach_rightmost_chain t' cr v hne_t' ht'spine hcr_height
            have : s = s2 := by
              have h1 : Result.ok s = Result.ok s2 := by rw [← hs_eq, hs2_eq]
              exact (Result.ok.injEq).mp h1
            rw [this]; exact hs2_h
          -- height parent = height t' + 1
          have hheight_parent : height (Tree.Node v (Tree.Node v' l' r') r) = height t' + 1 := by
            have hl_height : height (Tree.Node v' l' r') ≥ 1 := by simp only [height]; omega
            have hr_le : height r ≤ height (Tree.Node v' l' r') := le_trans hr_leaf hl_height
            have hexp : height (Tree.Node v (Tree.Node v' l' r') r)
                = 1 + max (height (Tree.Node v' l' r')) (height r) := rfl
            have hmax : max (height (Tree.Node v' l' r')) (height r)
                = height (Tree.Node v' l' r') := max_eq_left hr_le
            rw [hexp, hmax, ht'height]
            omega
          -- leftSpine length = rsl t'
          have hleftlen : (leftSpine (Tree.Node v (Tree.Node v' l' r') r)).length
              = rsl t' + 1 := by
            have hlval' : validInput (Tree.Node v' l' r') := validInput_left hs
            have hh := height_eq_leftSpine_length (Tree.Node v' l' r') hlval'
            have hlen2 : (leftSpine (Tree.Node v' l' r')).length = (leftSpine l').length + 1 := by
              simp [leftSpine]
            simp only [leftSpine, List.length_cons]
            omega
          have hrsleq : rsl t' = height t' := by
            rw [ht'rsl, ht'height, height_eq_leftSpine_length _ hlval]
          exact ⟨s, hres, hsp, by rw [hleftlen]; exact hrsl_s, by rw [hheight_s, hheight_parent, hrsleq]⟩

  theorem spec_10 (root : Tree) (hvalid : validInput root) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        height r = height root := by
    intro r hr
    obtain ⟨t, heq, _, _, hht⟩ := transformShape root hvalid
    -- upside_down_binary_tree root = transform root
    have hr' : transform root = Result.ok r := hr
    have : r = t := by
      have h1 : Result.ok r = Result.ok t := by rw [← hr', heq]
      exact (Result.ok.injEq).mp h1
    rw [this, hht]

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
