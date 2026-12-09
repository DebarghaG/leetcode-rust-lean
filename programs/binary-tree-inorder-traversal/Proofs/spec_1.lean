import Aegis.InorderTraversal.Code.Funs

/-
Proof of `spec_1` (binary-tree-inorder-traversal).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.InorderTraversal.inorder_traversal`

LeetCode problem `binary-tree-inorder-traversal`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.InorderTraversal

namespace AegisSpec.InorderTraversal

open Aeneas Aeneas.Std Result ControlFlow

namespace InorderHelpers

/-- Small vectors: a vector whose underlying list has length `≤ 100` fits below
`U32.max`, so `push` on it cannot overflow. -/
theorem le_u32_max (n : Nat) (h : n ≤ 100) : n ≤ U32.max := by
  have hb : U32.numBits = 32 := U32.numBits_eq
  simp only [U32.max]
  rw [hb]; omega

/-- `push` succeeds and appends the element to the underlying list. -/
theorem push_spec (out : alloc.vec.Vec I64) (v : I64) (h : out.val.length ≤ 100) :
    ∃ w : alloc.vec.Vec I64, out.push v = ok w ∧ w.val = out.val ++ [v] := by
  have hA : ((out.val).length + 1 ≤ U32.max) := by
    have hb : U32.numBits = 32 := U32.numBits_eq
    simp only [U32.max]
    rw [hb]; omega
  have hP : ((decide ((out.val).length + 1 ≤ U32.max) : Bool) || decide ((out.val).length + 1 ≤ Usize.max)) = true := by
    rw [decide_eq_true hA]; rfl
  unfold alloc.vec.Vec.push
  rw [dite_eq_left hP]
  refine ⟨_, rfl, ?_⟩
  simp [alloc.vec.Vec.from, alloc.vec.Vec.val]

/-- The monadic index operation succeeds, returning the `i`-th element, when the
index is within bounds. -/
theorem index_spec (rv : alloc.vec.Vec I64) (i : Usize) (h : (i:Nat) < rv.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice I64) rv i
      = ok (rv.val[(i:Nat)]'h) := by
  show (fun i s => s.index_usize i) i rv.slice = _
  beta_reduce
  unfold Slice.index_usize
  have hge : rv.slice[i]? = some (rv.val[(i:Nat)]'h) := by
    show (rv.val[(i:Nat)]?) = _
    rw [List.getElem?_eq_getElem]
  rw [hge]

/-- The value of the monadic `i + 1` addition: it wraps the scalar sum, and when
the result fits below `cMax` the value is exactly `i.val + 1`. -/
theorem add_one_spec (i : Usize) (hc : (i.val + 1) ≤ UScalar.cMax UScalarTy.Usize) :
    ∃ k : UScalar UScalarTy.Usize,
      (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok k ∧ k.val = i.val + 1 := by
  have hlt : (i.val + 1) < 2 ^ UScalarTy.Usize.numBits :=
    UScalar.bound_suffices UScalarTy.Usize _ hc
  have hb : UScalar.check_bounds UScalarTy.Usize
      (i.val + ((1#usize : UScalar UScalarTy.Usize)).val) = true := by
    unfold UScalar.check_bounds
    rw [decide_eq_true_eq]; exact hlt
  refine ⟨UScalar.ofNatCore (ty := UScalarTy.Usize)
    (i.val + ((1#usize : UScalar UScalarTy.Usize)).val) hlt, ?_, ?_⟩
  · show (UScalar.add i (1#usize) : Result _) = _
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
    rw [dite_eq_left hb]
    rfl
  · rfl

/-- One iteration of the body, when `i < length`, transforms `out` by pushing the
`i`-th element and recurses at index `i + 1`. -/
theorem body_spec (rv : alloc.vec.Vec I64) (out : alloc.vec.Vec I64) (i : Usize)
    (h : (i : Usize) < rv.len) (hi : i.val < 100) (W : alloc.vec.Vec I64)
    (hW : out.push (rv.val[(i:Nat)]) = ok W) :
    ∃ i3 : UScalar UScalarTy.Usize,
      inorder_loop.body rv out i = ok (cont (W, i3)) ∧ i3.val = i.val + 1 := by
  have hc : (i.val + 1) ≤ UScalar.cMax UScalarTy.Usize := by
    exact le_trans (by omega) (by decide : (100 : ℕ) ≤ UScalar.cMax UScalarTy.Usize)
  obtain ⟨k, hk, hkval⟩ := add_one_spec i hc
  refine ⟨k, ?_, hkval⟩
  rw [inorder_loop.body.eq_def]
  simp only []
  rw [if_pos h]
  rw [index_spec rv i h]
  simp
  rw [hW, hk]
  simp

/-- The loop executes one iteration and recurses on the updated state. -/
theorem loop_step_spec (rv : alloc.vec.Vec I64) (out : alloc.vec.Vec I64) (i : Usize)
    (h : (i : Usize) < rv.len) (W : alloc.vec.Vec I64) (i3 : UScalar UScalarTy.Usize)
    (hbody : inorder_loop.body rv out i = ok (cont (W, i3))) :
    inorder_loop out rv i = inorder_loop W rv i3 := by
  rw [inorder_loop.eq_def, Aeneas.Std.loop.eq_def]
  simp only []
  rw [hbody]
  simp
  rfl

/-- The loop processes all remaining entries of `right_values` from index `i`,
appending them to `out`. -/
theorem loop_spec (m : Nat) :
    ∀ (i : Usize) (out rv : alloc.vec.Vec I64),
      rv.val.length - i.val = m → rv.val.length ≤ 100 →
      out.val.length + (rv.val.length - i.val) ≤ 100 →
      ∃ w : alloc.vec.Vec I64,
        inorder_loop out rv i = ok w ∧ w.val = out.val ++ rv.val.drop i.val := by
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro i out rv hlen hlen100 hbound
    by_cases hlt : (i:Nat) < rv.val.length
    · obtain ⟨W, hWpush, hWval⟩ := push_spec out (rv.val[(i:Nat)]'hlt) (by omega)
      obtain ⟨i3, hbody, hival⟩ := body_spec rv out i (by simpa using hlt) (by omega) W hWpush
      have hstep := loop_step_spec rv out i (by simpa using hlt) W i3 hbody
      have hWlen : W.val.length = out.val.length + 1 := by
        rw [hWval]; simp
      have hbound' : W.val.length + (rv.val.length - i3.val) ≤ 100 := by
        rw [hWlen, hival]; omega
      obtain ⟨w, hwloop, hwval⟩ := IH (rv.val.length - i3.val) (by omega) i3 W rv rfl hlen100 hbound'
      refine ⟨w, ?_, ?_⟩
      · rw [hstep, hwloop]
      · rw [hwval, hWval]
        have hi3 : i3.val = i.val + 1 := hival
        have hdrop : rv.val.drop i.val = rv.val[(i:Nat)]'hlt :: rv.val.drop i3.val := by
          have h1 : rv.val.drop i.val = rv.val[(i:Nat)]'hlt :: rv.val.drop (i.val + 1) :=
            List.drop_eq_getElem_cons hlt
          rw [h1, ← hi3]
        rw [hdrop, List.append_assoc]
        rfl
    · refine ⟨out, ?_, ?_⟩
      · rw [inorder_loop.eq_def, Aeneas.Std.loop.eq_def]
        simp only []
        rw [inorder_loop.body.eq_def]
        simp only []
        rw [if_neg (by simpa using hlt)]
        simp
      · have : rv.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        rw [this, List.append_nil]

end InorderHelpers

def inorderList : Tree → List I64
  | Tree.Null => []
  | Tree.Node v l r => inorderList l ++ [v] ++ inorderList r

def nodeCount : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + nodeCount l + nodeCount r

def allNodesP (p : I64 → Prop) : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r => p v ∧ allNodesP p l ∧ allNodesP p r

def boundedValues (t : Tree) : Prop :=
  allNodesP (fun v => -100 ≤ v.val ∧ v.val ≤ 100) t

def problemConstraints (t : Tree) : Prop :=
  0 ≤ nodeCount t ∧ nodeCount t ≤ 100 ∧ boundedValues t

def nodeCountConstraint (t : Tree) : Prop :=
  0 ≤ nodeCount t ∧ nodeCount t ≤ 100

def listValueCount (x : Int) (l : List I64) : Nat :=
  l.countP (fun v => v.val == x)

def treeValueCount (x : Int) : Tree → Nat
  | Tree.Null => 0
  | Tree.Node v l r =>
    (if v.val = x then 1 else 0) + treeValueCount x l + treeValueCount x r

def leftSpine : Tree → List I64
  | Tree.Null => []
  | Tree.Node v l _ => v :: leftSpine l

def rightSpine : Tree → List I64
  | Tree.Null => []
  | Tree.Node v _ r => v :: rightSpine r

def leftmostValue? : Tree → Option I64
  | Tree.Null => none
  | Tree.Node v l _ =>
    match leftmostValue? l with
    | none => some v
    | some w => some w

def rightmostValue? : Tree → Option I64
  | Tree.Null => none
  | Tree.Node v _ r =>
    match rightmostValue? r with
    | none => some v
    | some w => some w

def IsSubtreeOf (sub : Tree) : Tree → Prop
  | Tree.Null => sub = Tree.Null
  | Tree.Node v l r => sub = Tree.Node v l r ∨ IsSubtreeOf sub l ∨ IsSubtreeOf sub r

def NoLeftChild : Tree → Prop
  | Tree.Null => True
  | Tree.Node _ l r => l = Tree.Null ∧ NoLeftChild l ∧ NoLeftChild r

def NoRightChild : Tree → Prop
  | Tree.Null => True
  | Tree.Node _ l r => r = Tree.Null ∧ NoRightChild l ∧ NoRightChild r

/-- Length of the reorder list equals the number of nodes. -/
theorem inorderList_length : ∀ (t : Tree), (inorderList t).length = nodeCount t := by
  intro t
  induction t with
  | Null => rfl
  | Node v l r ihl ihr =>
    simp only [inorderList, nodeCount, List.length_append, List.length_singleton, ihl, ihr]
    omega

/-- For every tree with at most 100 nodes, `inorder` terminates successfully and
the resulting vector's underlying list is the inorder sequence. -/
theorem inorder_exists (t : Tree) (ht : nodeCount t ≤ 100) :
    ∃ r : alloc.vec.Vec I64,
      inorder t = ok r ∧ r.val = inorderList t := by
  cases t with
  | Null =>
    refine ⟨alloc.vec.Vec.new I64, ?_, ?_⟩
    · exact Aegis.InorderTraversal.inorder.eq_1
    · rfl
  | Node v l r =>
    have hl : nodeCount l ≤ 100 := by
      simp only [nodeCount] at ht ⊢; omega
    have hr : nodeCount r ≤ 100 := by
      simp only [nodeCount] at ht ⊢; omega
    obtain ⟨ol, hol, holval⟩ := inorder_exists l hl
    obtain ⟨or, hor, horval⟩ := inorder_exists r hr
    have holen : ol.val.length = nodeCount l := by
      rw [holval, inorderList_length]
    have hrlen : or.val.length = nodeCount r := by
      rw [horval, inorderList_length]
    obtain ⟨out1, hpush, hout1val⟩ := InorderHelpers.push_spec ol v (by omega)
    have h0 : ((0#usize : UScalar UScalarTy.Usize)).val = 0 := rfl
    have hbound : out1.val.length +
        (or.val.length - ((0#usize : UScalar UScalarTy.Usize)).val) ≤ 100 := by
      rw [h0, Nat.sub_zero]
      have hlen1 : out1.val.length = nodeCount l + 1 := by
        rw [hout1val, List.length_append, List.length_singleton, holen]
      rw [hlen1, hrlen]
      simp only [nodeCount] at ht ⊢; omega
    have hrlen100 : or.val.length ≤ 100 := by omega
    obtain ⟨w, hwloop, hwval⟩ :=
      InorderHelpers.loop_spec (or.val.length) (0#usize : UScalar UScalarTy.Usize)
        out1 or rfl hrlen100 hbound
    refine ⟨w, ?_, ?_⟩
    · rw [Aegis.InorderTraversal.inorder.eq_2, hol, hor]
      simp only [bind_ok]
      rw [hpush]
      simp only [bind_ok]
      exact hwloop
    · rw [hwval, hout1val, h0, List.drop_zero, inorderList, ← holval, ← horval]

/-- The function returns a result r and the sequence of elements of r equals the inorder sequence of root. Define inorder(t) recursively: inorder(Null) = [] and inorder(Node(v, l, r)) = inorder(l) ++ [v] ++ inorder(r). Then len(r) = len(inorder(root)) and for every i with 0 <= i < len(r), r[i] = (inorder(root))[i].
  Preconditions: The number of nodes in root is between 0 and 100 inclusive, and every node value v satisfies -100 <= v <= 100. -/
theorem spec_1 (root : Tree) (h : problemConstraints root) :
    ∃ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r ∧
        r.val.length = (inorderList root).length ∧
        ∀ i : Nat, i < r.val.length → (r.val[i]!).val = ((inorderList root)[i]!).val := by
  obtain ⟨r, hrtr, hrval⟩ := inorder_exists root h.2.1
  refine ⟨r, ?_, ?_, ?_⟩
  · exact hrtr
  · rw [hrval]
  · intro i hi
    rw [hrval] at hi ⊢

theorem spec_1_neg :
    ¬ (∀ (root : Tree) (h : problemConstraints root), ∃ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r ∧
        r.val.length = (inorderList root).length ∧
        ∀ i : Nat, i < r.val.length → (r.val[i]!).val = ((inorderList root)[i]!).val) := by
  sorry

/-- Whenever the function returns a result r, len(r) equals the number of nodes in root, where the number of nodes is defined by nodes(Null) = 0 and nodes(Node(v, l, r)) = 1 + nodes(l) + nodes(r).
  Preconditions: None (the property holds for every tree). -/
theorem spec_2 :
    ∀ (root : Tree) (r : alloc.vec.Vec I64),
      inorder_traversal root = ok r → r.val.length = nodeCount root := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (root : Tree) (r : alloc.vec.Vec I64),
      inorder_traversal root = ok r → r.val.length = nodeCount root) := by
  sorry

/-- Whenever the function returns a result r, for every integer x, the number of occurrences of x in r equals the number of nodes in root whose value is x.
  Preconditions: The number of nodes in root is between 0 and 100 inclusive, and every node value v satisfies -100 <= v <= 100. -/
theorem spec_3 (root : Tree) (h : problemConstraints root) :
    ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r →
        ∀ x : Int, listValueCount x r.val = treeValueCount x root := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (root : Tree) (h : problemConstraints root), ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r →
        ∀ x : Int, listValueCount x r.val = treeValueCount x root) := by
  sorry

/-- Whenever the function returns a result r, for every index i with 0 <= i < len(r), -100 <= r[i] <= 100.
  Preconditions: The number of nodes in root is between 0 and 100 inclusive, and every node value v satisfies -100 <= v <= 100. -/
theorem spec_4 (root : Tree) (h : problemConstraints root) :
    ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r →
        ∀ (i : Nat) (hi : i < r.val.length),
          -100 ≤ (r.val[i]).val ∧ (r.val[i]).val ≤ 100 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (root : Tree) (h : problemConstraints root), ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r →
        ∀ (i : Nat) (hi : i < r.val.length),
          -100 ≤ (r.val[i]).val ∧ (r.val[i]).val ≤ 100) := by
  sorry

/-- Whenever the function returns a result r, len(r) > 0, and r[0] equals the value of the leftmost node of root (the node reached by starting at root and repeatedly taking the left child until there is no left child), and r[len(r)-1] equals the value of the rightmost node of root (the node reached by starting at root and repeatedly taking the right child until there is no right child).
  Preconditions: root ≠ Null and the tree satisfies the problem constraints: at most 100 nodes and every node value v with -100 <= v <= 100. -/
theorem spec_5 (root : Tree) (hne : root ≠ Tree.Null) (h : problemConstraints root) :
    ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r →
        ∃ lv rv : I64,
          leftmostValue? root = some lv ∧ rightmostValue? root = some rv ∧
            0 < r.val.length ∧
            (r.val[0]!).val = lv.val ∧ (r.val[r.val.length - 1]!).val = rv.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (root : Tree) (hne : root ≠ Tree.Null) (h : problemConstraints root), ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r →
        ∃ lv rv : I64,
          leftmostValue? root = some lv ∧ rightmostValue? root = some rv ∧
            0 < r.val.length ∧
            (r.val[0]!).val = lv.val ∧ (r.val[r.val.length - 1]!).val = rv.val) := by
  sorry

/-- Whenever the function returns a result r, the sequence of elements of r equals inorder(L) ++ [v] ++ inorder(R), where inorder is the standard inorder sequence (inorder(Null)=[]; inorder(Node(w, a, b))=inorder(a)++[w]++inorder(b)).
  Preconditions: root = Node(v, L, R) for some value v and subtrees L and R; the tree satisfies the problem constraints. -/
theorem spec_6 (root : Tree) (v : I64) (L R : Tree) (hroot : root = Tree.Node v L R)
    (h : problemConstraints root) :
    ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r → r.val = inorderList L ++ [v] ++ inorderList R := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (root : Tree) (v : I64) (L R : Tree) (hroot : root = Tree.Node v L R)
    (h : problemConstraints root), ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r → r.val = inorderList L ++ [v] ++ inorderList R) := by
  sorry

/-- The function returns a result r (it does not fail).
  Preconditions: The number of nodes in root is between 0 and 100 inclusive. -/
theorem spec_7 (root : Tree) (h : nodeCountConstraint root) :
    ∃ r : alloc.vec.Vec I64, inorder_traversal root = ok r := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (root : Tree) (h : nodeCountConstraint root), ∃ r : alloc.vec.Vec I64, inorder_traversal root = ok r) := by
  sorry

/-- Whenever the function returns a result r, the elements of r are exactly the values along the unique right-descending path from root to the deepest node, in order from root to leaf. If root = Null, r is empty.
  Preconditions: Every node in root has no left child (i.e., for every node, its left subtree is Null); the tree satisfies the problem constraints. -/
theorem spec_8 (root : Tree) (hleft : NoLeftChild root) (h : problemConstraints root) :
    ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r → r.val = rightSpine root := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (root : Tree) (hleft : NoLeftChild root) (h : problemConstraints root), ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r → r.val = rightSpine root) := by
  sorry

/-- Whenever the function returns a result r, the elements of r are exactly the values along the unique left-descending path from root to the deepest node, in order from deepest to root. If root = Null, r is empty.
  Preconditions: Every node in root has no right child (i.e., for every node, its right subtree is Null); the tree satisfies the problem constraints. -/
theorem spec_9 (root : Tree) (hright : NoRightChild root) (h : problemConstraints root) :
    ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r → r.val = (leftSpine root).reverse := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (root : Tree) (hright : NoRightChild root) (h : problemConstraints root), ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r → r.val = (leftSpine root).reverse) := by
  sorry

/-- Define inorder(Null) = [] and inorder(Node(w, A, B)) = inorder(A) ++ [w] ++ inorder(B). Whenever the function returns Ok r, for every subtree occurrence Node(w, L, R) of root there exist sequences P and Q such that r = P ++ inorder(L) ++ [w] ++ inorder(R) ++ Q.
  Preconditions: The tree root satisfies the problem constraints: 0 <= nodes(root) <= 100 and every node value v satisfies -100 <= v <= 100. -/
theorem spec_10 (root : Tree) (h : problemConstraints root) :
    ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r →
        ∀ (w : I64) (L R : Tree),
          IsSubtreeOf (Tree.Node w L R) root →
            ∃ P Q : List I64, r.val = P ++ inorderList L ++ [w] ++ inorderList R ++ Q := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (root : Tree) (h : problemConstraints root), ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r →
        ∀ (w : I64) (L R : Tree),
          IsSubtreeOf (Tree.Node w L R) root →
            ∃ P Q : List I64, r.val = P ++ inorderList L ++ [w] ++ inorderList R ++ Q) := by
  sorry

end AegisSpec.InorderTraversal
