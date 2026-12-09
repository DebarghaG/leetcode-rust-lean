import Aegis.UpsideDownBinaryTree.Code.Funs

/-
Proof of `spec_5` (binary-tree-upside-down).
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

  namespace UpsideDownHelpers

  open ControlFlow Error

 /-- value-count of a tree (mirrors `countVal` in this file). -/
  def cval : Tree → Int → Nat
    | Tree.Null, _ => 0
    | Tree.Node v l r, a => (if v.val = a then 1 else 0) + cval l a + cval r a

 /-- Plain (non-Result) clone, mirroring `clone_tree`. -/
  def plainClone : Tree → Tree
    | Tree.Null => Tree.Null
    | Tree.Node v l r => Tree.Node v (plainClone l) (plainClone r)

  theorem cval_plainClone (t : Tree) (a : Int) : cval (plainClone t) a = cval t a := by
    induction t with
    | Null => rfl
    | Node v l r ihl ihr =>
      simp only [plainClone, cval, ihl, ihr]

 /-- Plain (non-Result) attach_rightmost, mirroring `attach_rightmost`. -/
  def plainAttach : Tree → Tree → Std.I64 → Tree
    | Tree.Null, _, _ => Tree.Null
    | Tree.Node v left Tree.Null, new_left, parent_val =>
        Tree.Node v new_left (Tree.Node parent_val Tree.Null Tree.Null)
    | Tree.Node v left right, new_left, parent_val =>
        Tree.Node v left (plainAttach right new_left parent_val)

  theorem plainAttach_ne_null {t : Tree} (new_left : Tree) (parent_val : Std.I64)
      (ht : t ≠ Tree.Null) : plainAttach t new_left parent_val ≠ Tree.Null := by
    cases t with
    | Null => exact absurd rfl ht
    | Node v left right =>
      cases right with
      | Null => simp only [plainAttach]; exact fun h => nomatch h
      | Node w a b => simp only [plainAttach]; exact fun h => nomatch h

 /-- Plain (non-Result) transform, mirroring `transform`. -/
  def plainTransform : Tree → Tree
    | Tree.Null => Tree.Null
    | Tree.Node v l r =>
      match l with
      | Tree.Null => plainClone (Tree.Node v l r)
      | Tree.Node _ _ _ => plainAttach (plainTransform l) (plainClone r) v

  theorem plainTransform_ne_null : ∀ w : Tree, w ≠ Tree.Null → plainTransform w ≠ Tree.Null := by
    intro w
    induction w with
    | Null => intro h; exact absurd rfl h
    | Node v l r ih =>
      intro _
      cases l with
      | Null =>
        show plainClone (Tree.Node v Tree.Null r) ≠ Tree.Null
        intro h
        simp only [plainClone] at h
        exact nomatch h
      | Node l1 l2 l3 =>
        show plainAttach (plainTransform (Tree.Node l1 l2 l3)) (plainClone r) v ≠ Tree.Null
        apply plainAttach_ne_null _ _
        exact ih (fun h => nomatch h)

 /-- The left child of the rightmost node of a tree. -/
  def baseLeft : Tree → Tree
    | Tree.Null => Tree.Null
    | Tree.Node v l Tree.Null => l
    | Tree.Node v l right => baseLeft right

 /-- Every non-null right child is a leaf (both children `Null`). -/
  def RLeafTree : Tree → Prop
    | Tree.Null => True
    | Tree.Node v l u =>
        u = Tree.Null ∨
          (∀ (w : Std.I64) (l r : Tree), u = Tree.Node w l r → l = Tree.Null ∧ r = Tree.Null)

  theorem plainClone_leaf {w : Std.I64} :
      plainClone (Tree.Node w Tree.Null Tree.Null) = Tree.Node w Tree.Null Tree.Null := rfl

  theorem baseLeft_node_right {v : Std.I64} (left right : Tree) (hr : right ≠ Tree.Null) :
      baseLeft (Tree.Node v left right) = baseLeft right := by
    cases right with
    | Null => exact absurd rfl hr
    | Node w a2 b2 => rfl

  theorem baseLeft_plainAttach (t : Tree) (nl : Tree) (pv : Std.I64) (ht : t ≠ Tree.Null) :
      baseLeft (plainAttach t nl pv) = Tree.Null := by
    induction t with
    | Null => exact absurd rfl ht
    | Node v left right ihl ihr =>
      cases right with
      | Null =>
        show baseLeft (Tree.Node v nl (Tree.Node pv Tree.Null Tree.Null)) = Tree.Null
        simp [baseLeft]
      | Node w a2 b2 =>
        have hr : (Tree.Node w a2 b2 : Tree) ≠ Tree.Null := fun h => nomatch h
        show baseLeft (Tree.Node v left (plainAttach (Tree.Node w a2 b2) nl pv)) = Tree.Null
        have hpn : plainAttach (Tree.Node w a2 b2) nl pv ≠ Tree.Null :=
          plainAttach_ne_null _ _ hr
        have heq : baseLeft (Tree.Node v left (plainAttach (Tree.Node w a2 b2) nl pv))
            = baseLeft (plainAttach (Tree.Node w a2 b2) nl pv) :=
          baseLeft_node_right _ _ hpn
        rw [heq]; exact ihr hr

  theorem plainTransform_ne_null' : ∀ w : Tree, w ≠ Tree.Null → plainTransform w ≠ Tree.Null :=
    plainTransform_ne_null

  theorem baseLeft_plainTransform_eq_null :
      ∀ w : Tree, w ≠ Tree.Null → RLeafTree w → baseLeft (plainTransform w) = Tree.Null := by
    intro w
    induction w with
    | Null => intro h; exact absurd rfl h
    | Node v l r ih =>
      intro _ hleaf
      cases l with
      | Null =>
        show baseLeft (plainClone (Tree.Node v Tree.Null r)) = Tree.Null
        cases r with
        | Null =>
          show baseLeft (plainClone (Tree.Node v Tree.Null Tree.Null)) = Tree.Null
          rw [plainClone_leaf]; simp [baseLeft]
        | Node w a2 b2 =>
          have hleaf2 : a2 = Tree.Null ∧ b2 = Tree.Null := by
            rcases hleaf with h | h
            · exact absurd h (by simp)
            · exact h w a2 b2 rfl
          obtain ⟨h1, h2⟩ := hleaf2
          subst h1; subst h2
          have hcl : plainClone (Tree.Node v Tree.Null (Tree.Node w Tree.Null Tree.Null))
              = Tree.Node v Tree.Null (Tree.Node w Tree.Null Tree.Null) := by
            simp only [plainClone, plainClone_leaf]
          rw [hcl]
          simp [baseLeft]
      | Node l1 l2 l3 =>
        show baseLeft (plainAttach (plainTransform (Tree.Node l1 l2 l3)) (plainClone r) v) = Tree.Null
        exact baseLeft_plainAttach _ _ _ (plainTransform_ne_null' _ (by simp))

  theorem plainAttach_cval : ∀ (t : Tree) (nl : Tree) (pv : Std.I64) (a : Int),
      t ≠ Tree.Null →
      cval (plainAttach t nl pv) a + cval (baseLeft t) a
        = cval t a + cval nl a + (if pv.val = a then 1 else 0) := by
    intro t
    induction t with
    | Null =>
      intro nl pv a hne; exact absurd rfl hne
    | Node v left right ihl ihr =>
      intro nl pv a _hne
      show cval (plainAttach (Tree.Node v left right) nl pv) a
          + cval (baseLeft (Tree.Node v left right)) a
        = cval (Tree.Node v left right) a + cval nl a + (if pv.val = a then 1 else 0)
      cases right with
      | Null =>
        simp only [plainAttach, baseLeft, cval]; ring
      | Node w a2 b2 =>
        have hr : (Tree.Node w a2 b2 : Tree) ≠ Tree.Null := fun h => nomatch h
        have hrec := ihr nl pv a hr
        simp only [plainAttach, baseLeft, cval] at hrec ⊢
        omega

 /-- Structural leaf guarantee: every node's right child (if non-null) is a leaf,
      and both subtrees satisfy the same guarantee. -/
  def Safe : Tree → Prop
    | Tree.Null => True
    | Tree.Node v l u =>
        (u = Tree.Null ∨
          ∀ (w : Std.I64) (l r : Tree), u = Tree.Node w l r → l = Tree.Null ∧ r = Tree.Null)
        ∧ Safe l ∧ Safe u

  theorem Safe.RLeaf {t : Tree} (h : Safe t) : RLeafTree t := by
    cases t with
    | Null => trivial
    | Node v l u => exact h.1

  theorem clone_tree_eq (t : Tree) : clone_tree t = ok (plainClone t) := by
    induction t with
    | Null => simp only [clone_tree, plainClone]
    | Node v l r ihl ihr =>
      simp only [clone_tree.eq_2, plainClone]
      rw [ihl, ihr]
      simp only [bind_ok]

  theorem attach_rightmost_eq (t : Tree) (nl : Tree) (pv : Std.I64) :
      attach_rightmost t nl pv = ok (plainAttach t nl pv) := by
    induction t with
    | Null => simp only [attach_rightmost.eq_1, plainAttach]
    | Node v left right ihl ihr =>
      cases right with
      | Null => simp only [attach_rightmost.eq_2, plainAttach]
      | Node w a2 b2 =>
        have hr : (Tree.Node w a2 b2 : Tree) ≠ Tree.Null := fun h => nomatch h
        simp only [attach_rightmost.eq_3, plainAttach]
        rw [ihr]
        simp only [bind_ok]

  theorem transform_eq (t : Tree) : transform t = ok (plainTransform t) := by
    induction t with
    | Null => simp only [transform.eq_1, plainTransform]
    | Node v l r ihl ihr =>
      cases l with
      | Null =>
        simp only [transform.eq_2, plainTransform]
        rw [clone_tree_eq]
      | Node l1 l2 l3 =>
        simp only [transform.eq_3, plainTransform]
        show (do
            let new_root ← transform (Tree.Node l1 l2 l3)
            let t1 ← clone_tree r
            attach_rightmost new_root t1 v)
          = ok (plainAttach (plainTransform (Tree.Node l1 l2 l3)) (plainClone r) v)
        rw [ihl, clone_tree_eq]
        simp only [bind_ok]
        rw [attach_rightmost_eq]

  theorem cval_plainTransform : ∀ w : Tree, Safe w → ∀ a : Int,
      cval (plainTransform w) a = cval w a := by
    intro w
    induction w with
    | Null => intro _ a; rfl
    | Node v l r ihl ihr =>
      intro hsafe a
      obtain ⟨hr_leaf, hsl, hsr⟩ := hsafe
      cases l with
      | Null =>
        show cval (plainClone (Tree.Node v Tree.Null r)) a = cval (Tree.Node v Tree.Null r) a
        rw [cval_plainClone]
      | Node l1 l2 l3 =>
        show cval (plainAttach (plainTransform (Tree.Node l1 l2 l3)) (plainClone r) v) a
          = cval (Tree.Node v (Tree.Node l1 l2 l3) r) a
        have hlne : (Tree.Node l1 l2 l3 : Tree) ≠ Tree.Null := fun h => nomatch h
        have hbl : baseLeft (plainTransform (Tree.Node l1 l2 l3)) = Tree.Null := by
          apply baseLeft_plainTransform_eq_null
          · exact hlne
          · exact hsl.RLeaf
        have hrec := plainAttach_cval (plainTransform (Tree.Node l1 l2 l3)) (plainClone r) v a
          (plainTransform_ne_null' _ hlne)
        rw [hbl] at hrec
        simp only [cval] at hrec
        have hcl : cval (plainClone r) a = cval r a := cval_plainClone r a
        have htl : cval (plainTransform (Tree.Node l1 l2 l3)) a = cval (Tree.Node l1 l2 l3) a :=
          ihl hsl a
        show cval (plainAttach (plainTransform (Tree.Node l1 l2 l3)) (plainClone r) v) a
          = (if v.val = a then 1 else 0) + cval (Tree.Node l1 l2 l3) a + cval r a
        omega

 /-- `countVal` and `cval` are the same function. -/
  theorem countVal_eq_cval (t : Tree) (a : Int) : countVal t a = cval t a := by
    induction t with
    | Null => rfl
    | Node v l r ihl ihr =>
      simp only [countVal, cval, ihl, ihr]

   theorem nodes_mem_left (v : Std.I64) (l u : Tree) (n : Tree) :
      n ∈ nodes l → n ∈ nodes (Tree.Node v l u) := by
    intro hn
    simp only [nodes]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hn)

  theorem nodes_mem_right (v : Std.I64) (l u : Tree) (n : Tree) :
      n ∈ nodes u → n ∈ nodes (Tree.Node v l u) := by
    intro hn
    simp only [nodes]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ hn)

/-- The structural clause of `validInput` implies the leaf guarantee `Safe`. -/
  theorem safe_of_struct (t : Tree)
      (hstruct : ∀ n, n ∈ nodes t →
          ∀ (v : Std.I64) (l u : Tree), n = Tree.Node v l u →
            u ≠ Tree.Null → l ≠ Tree.Null ∧ isLeaf u) : Safe t := by
    induction t with
    | Null => trivial
    | Node v l u ihl ihu =>
      have hs_l : ∀ n, n ∈ nodes l →
          ∀ (v' : Std.I64) (l' u' : Tree), n = Tree.Node v' l' u' →
            u' ≠ Tree.Null → l' ≠ Tree.Null ∧ isLeaf u' := by
        intro n hn v' l' u' hn_eq hne
        exact hstruct n (nodes_mem_left v l u n hn) v' l' u' hn_eq hne
      have hs_u : ∀ n, n ∈ nodes u →
          ∀ (v' : Std.I64) (l' u' : Tree), n = Tree.Node v' l' u' →
            u' ≠ Tree.Null → l' ≠ Tree.Null ∧ isLeaf u' := by
        intro n hn v' l' u' hn_eq hne
        exact hstruct n (nodes_mem_right v l u n hn) v' l' u' hn_eq hne
      refine ⟨?_, ihl hs_l, ihu hs_u⟩
      cases u with
      | Null => exact Or.inl rfl
      | Node w a b =>
        refine Or.inr ?_
        intro w' l' r' hu
        have hne : (Tree.Node w a b : Tree) ≠ Tree.Null := fun h => nomatch h
        have hleaf := hstruct (Tree.Node v l (Tree.Node w a b))
          (by simp [nodes]) v l (Tree.Node w a b) rfl hne
        exact hleaf.2 w' l' r' hu

/-- A valid input satisfies the structural leaf guarantee `Safe`. -/
  theorem validInput_safe (t : Tree) (h : validInput t) : Safe t :=
    safe_of_struct t h.2.2

  end UpsideDownHelpers

  theorem ok_inj {a b : Tree} (h : ok a = ok b) : a = b := by
    unfold Aeneas.Std.Result at h
    injection h with h1
    have h2 := congrFun h1 1
    simp only at h2
    injection h2

  /-- Let r be the returned tree. For every integer a, the number of nodes in r whose value is a equals the number of nodes in root whose value is a.
    Preconditions: root is a valid problem input: its number of nodes is between 0 and 10, every node value is in [1,10], and every right child has a left sibling and no children. -/
  theorem spec_5 (root : Tree) (hvalid : validInput root) :
      ∀ r : Tree, upside_down_binary_tree root = Result.ok r →
        ∀ a : Int, countVal r a = countVal root a := by
    intro r hr a
    -- upside_down_binary_tree root = do transform root
    have hr' : transform root = Result.ok r := by
      have : upside_down_binary_tree root = (do transform root : Result Tree) := rfl
      rw [this] at hr
      exact hr
    -- identify r with plainTransform root
    have hr_eq : r = UpsideDownHelpers.plainTransform root := by
      have h := UpsideDownHelpers.transform_eq root
      rw [h] at hr'
      exact (ok_inj hr').symm
    subst hr_eq
    -- countVal (plainTransform root) a = cval (plainTransform root) a = cval root a = countVal root a
    rw [UpsideDownHelpers.countVal_eq_cval,
        UpsideDownHelpers.cval_plainTransform root (UpsideDownHelpers.validInput_safe root hvalid) a,
        UpsideDownHelpers.countVal_eq_cval]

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
