import Aegis.InorderTraversal.Code.Funs

/-
Proof of `spec_8` (binary-tree-inorder-traversal).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.InorderTraversal.InorderLoopLemmas

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.InorderTraversal

namespace Aegis.InorderTraversal.Lemmas

theorem small_lt_two_pow : (101 : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
  have h32 : (32 : ℕ) ≤ Aeneas.Std.UScalarTy.Usize.numBits := by
    show (32 : ℕ) ≤ System.Platform.numBits
    exact System.Platform.le_numBits
  have hpow : (2:ℕ) ^ 32 ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
    Nat.pow_le_pow_right (by norm_num) h32
  have : (101:ℕ) < 2 ^ 32 := by norm_num
  omega

theorem push_val_eq (v : Std.I64) (x : alloc.vec.Vec Std.I64) (hb : x.val.length + 1 ≤ U32.max) :
    ∃ w : alloc.vec.Vec Std.I64, alloc.vec.Vec.push x v = ok w ∧ w.val = x.val.concat v := by
  have hcond : (decide (x.val.length + 1 ≤ U32.max) || decide (x.val.length + 1 ≤ Usize.max)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; left; exact hb
  refine ⟨alloc.vec.Vec.from (x.val.concat v) (alloc.vec.Vec.push._proof_2 x v hcond), ?_, ?_⟩
  · unfold Aeneas.Std.alloc.vec.Vec.push
    rw [dif_pos hcond]
  · exact alloc.vec.Vec.from_val _ _

theorem index_eq_ok (rv : alloc.vec.Vec Std.I64) (i : Usize) (h : (i : ℕ) < rv.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) rv i = ok (rv.val[(i : ℕ)]!) := by
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) rv i = rv.slice.index_usize i := rfl
  rw [hidx]
  unfold Aeneas.Std.Slice.index_usize
  have hslice : rv.slice[i]? = some (rv.val[(i : ℕ)]!) := by
    rw [Slice.getElem?_Usize_eq]
    have hlen : (i : ℕ) < (↑rv.slice : List Std.I64).length := h
    rw [List.getElem?_eq_getElem hlen]
    congr 1
    rw [List.Inhabited_getElem_eq_getElem! (↑rv.slice : List Std.I64) (i : ℕ) hlen]
    rfl
  rw [hslice]

theorem add_one_eq (i : Usize) (hb : ((i : ℕ) + 1) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ k : Usize, (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok k ∧ (k : ℕ) = (i : ℕ) + 1 := by
  have hofnat1 : ((1#usize : UScalar UScalarTy.Usize) : ℕ) = 1 := by decide
  have hbnd : ((i : ℕ) + ((1#usize : UScalar UScalarTy.Usize) : ℕ)) < 2 ^ UScalarTy.Usize.numBits := by
    rw [hofnat1]; exact hb
  refine ⟨UScalar.ofNatCore ((i : ℕ) + ((1#usize : UScalar UScalarTy.Usize) : ℕ)) hbnd, ?_, ?_⟩
  · show UScalar.add i (1#usize) = _
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
    have hcb : UScalar.check_bounds UScalarTy.Usize ((i : ℕ) + ((1#usize : UScalar UScalarTy.Usize) : ℕ)) = true := by
      unfold UScalar.check_bounds
      rw [decide_eq_true_eq]
      exact hbnd
    rw [dif_pos hcb]
    rfl
  · rw [UScalar.ofNatCore_val_eq hbnd, hofnat1]

theorem loop_eq : ∀ (n : ℕ) (out rv : alloc.vec.Vec Std.I64) (i : Usize),
    ((i : ℕ) + n = rv.val.length) →
    (out.val.length + (rv.val.length - i) ≤ U32.max) →
    rv.val.length ≤ 100 →
    ∃ w : alloc.vec.Vec Std.I64,
      inorder_loop out rv i = ok w ∧ w.val = out.val ++ rv.val.drop i := by
  intro n
  induction n with
  | zero =>
    intro out rv i hi bound hsmall
    have hge : ¬ (i < rv.len) := by
      simp only [not_lt]
      show rv.val.length ≤ (i : ℕ)
      omega
    refine ⟨out, ?_, ?_⟩
    · unfold inorder_loop
      rw [loop.eq_1]
      simp only [inorder_loop.body]
      rw [if_neg hge]
      rw [Std.pure_bind]
    · have : rv.val.drop i = [] := by
        apply List.drop_eq_nil_of_le
        omega
      rw [this, List.append_nil]
  | succ m ih =>
    intro out rv i hi bound hsmall
    have hilt : (i : ℕ) < rv.val.length := by omega
    unfold inorder_loop
    rw [loop.eq_1]
    simp only [inorder_loop.body]
    rw [if_pos (show i < rv.len by exact hilt)]
    rw [index_eq_ok rv i hilt]
    rw [Std.pure_bind]
    -- now: out1 ← push out (rv.val[(i:ℕ)]!); i3 ← i+1#usize; ok (cont out1 i3)
    have hb1 : out.val.length + 1 ≤ U32.max := by
      have hge : (i : ℕ) ≤ rv.val.length := le_of_lt hilt
      omega
    obtain ⟨w1, hw1eq, hw1val⟩ := push_val_eq (rv.val[(i : ℕ)]!) out hb1
    have hw1len : w1.val.length = out.val.length + 1 := by
      rw [hw1val, List.length_concat]
    rw [hw1eq]
    rw [Std.pure_bind]
    have hb2 : ((i : ℕ) + 1) < 2 ^ UScalarTy.Usize.numBits := by
      have := small_lt_two_pow
      omega
    obtain ⟨k, hkeq, hkval⟩ := add_one_eq i hb2
    rw [hkeq]
    rw [Std.pure_bind]
    -- recursion at index k
    obtain ⟨w, hwloop, hwval⟩ := ih w1 rv k (by omega) (by omega) hsmall
    refine ⟨w, ?_, ?_⟩
    · rw [Std.pure_bind]
      exact hwloop
    · -- w.val = w1.val ++ rv.val.drop k
      --   = out.val.concat (rv.val[i]!) ++ rv.val.drop k
      -- goal: w.val = out.val ++ rv.val.drop i
      rw [hwval, hw1val]
      -- out.val.concat (rv.val[i]!) = out.val ++ [rv.val[i]!]
      rw [List.concat_eq_append]
      -- goal: out.val ++ [rv[i]!] ++ rv.drop k = out.val ++ rv.drop i
      have hdrop : rv.val[(i : ℕ)]! :: rv.val.drop (k : ℕ) = rv.val.drop (i : ℕ) := by
        rw [hkval]
        have hcons := List.getElem_cons_drop (i := (i : ℕ)) hilt
        -- hcons : rv.val[i] :: rv.val.drop (i+1) = rv.val.drop i
        rw [← hcons]
        congr 1
        have hsome : rv.val[(i : ℕ)]? = some (rv.val[(i : ℕ)]'hilt) :=
          List.getElem?_eq_getElem hilt
        exact List.getElem!_of_getElem? hsome
      -- [rv[i]!] ++ rv.drop k = rv.drop i, so associativity closes it
      have hdrop2 : [(rv.val[(i : ℕ)]!)] ++ rv.val.drop (k : ℕ) = rv.val.drop (i : ℕ) := by
        rw [show [(rv.val[(i : ℕ)]!)] ++ rv.val.drop (k : ℕ)
              = rv.val[(i : ℕ)]! :: rv.val.drop (k : ℕ) from rfl, hdrop]
      rw [List.append_assoc, hdrop2]

end Aegis.InorderTraversal.Lemmas

end -- Aegis.InorderTraversal.InorderLoopLemmas

/-!
# Specifications of `Aegis.InorderTraversal.inorder_traversal`

LeetCode problem `binary-tree-inorder-traversal`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.InorderTraversal

namespace AegisSpec.InorderTraversal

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

/-- The function returns a result r and the sequence of elements of r equals the inorder sequence of root. Define inorder(t) recursively: inorder(Null) = [] and inorder(Node(v, l, r)) = inorder(l) ++ [v] ++ inorder(r). Then len(r) = len(inorder(root)) and for every i with 0 <= i < len(r), r[i] = (inorder(root))[i].
  Preconditions: The number of nodes in root is between 0 and 100 inclusive, and every node value v satisfies -100 <= v <= 100. -/
theorem spec_1 (root : Tree) (h : problemConstraints root) :
    ∃ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r ∧
        r.val.length = (inorderList root).length ∧
        ∀ i : Nat, i < r.val.length → (r.val[i]!).val = ((inorderList root)[i]!).val := by
  sorry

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

/-- The right spine of a tree has no more elements than the tree has nodes. -/
theorem rightSpine_length_le (t : Tree) : (rightSpine t).length ≤ nodeCount t := by
  induction t with
  | Null => simp [rightSpine, nodeCount]
  | Node a b c ih =>
    simp only [rightSpine, nodeCount, List.length_cons]
    omega

/-- Auxiliary totality+correctness statement for `spec_8`: under the left-child-free
  and problem constraints, `inorder_traversal` actually returns a result whose value
  is exactly `rightSpine root`. Proved by structural induction on the tree. -/
theorem spec_8_aux (root : Tree) (hleft : NoLeftChild root) (h : problemConstraints root) :
    ∃ rv : alloc.vec.Vec I64,
      inorder_traversal root = ok rv ∧ rv.val = rightSpine root := by
  induction root with
  | Null =>
    refine ⟨alloc.vec.Vec.new Std.I64, ?_, ?_⟩
    · unfold inorder_traversal inorder; rfl
    · show (alloc.vec.Vec.new Std.I64).val = rightSpine Tree.Null
      simp only [rightSpine]
      rfl
  | Node v l r ihl ihr =>
    -- left child must be Null
    obtain ⟨hl, hlnull, hlr⟩ := hleft
    subst hl
    -- constraints on the right subtree
    obtain ⟨hc1, hcnt, hbv⟩ := h
    have hcr : problemConstraints r := by
      refine ⟨?_, ?_, ?_⟩
      · show (0 : Nat) ≤ nodeCount r; omega
      · show nodeCount r ≤ 100; simp only [nodeCount] at hcnt; omega
      · exact hbv.2.2
    -- recursive result for the right subtree
    obtain ⟨rv, hir, hrval⟩ := ihr hlr hcr
    -- bound on the right subtree's result length
    have hrsmall : rv.val.length ≤ 100 := by
      have hrc : nodeCount r ≤ 100 := by
        simp only [nodeCount] at hcnt; omega
      have heq : rv.val.length = (rightSpine r).length := by rw [hrval]
      have hle : (rightSpine r).length ≤ nodeCount r := rightSpine_length_le r
      omega
    -- push bound
    have hU32 : (101 : ℕ) ≤ U32.max := by rw [U32.max_eq]; norm_num
    have hnewlen : (alloc.vec.Vec.new Std.I64).val.length = 0 := by simp
    have hb : (alloc.vec.Vec.new Std.I64).val.length + 1 ≤ U32.max := by
      rw [hnewlen]; omega
    obtain ⟨w1, hw1eq, hw1val⟩ :=
      Lemmas.push_val_eq v (alloc.vec.Vec.new Std.I64) hb
    have hw1len : w1.val.length = 1 := by
      rw [hw1val]; simp
    have hN : inorder Tree.Null = ok (alloc.vec.Vec.new Std.I64) := by
      unfold inorder; rfl
    -- reduce the traversal do-block; result is `inorder_loop w1 rv 0`
    have htraversal :
        inorder_traversal (Tree.Node v Tree.Null r) = inorder_loop w1 rv 0#usize := by
      show inorder (Tree.Node v Tree.Null r) = _
      unfold inorder
      rw [hN, Std.pure_bind]
      -- now: (Vec.new).push v >>= fun out1 => (inorder r) >>= ...
      rw [hw1eq, Std.pure_bind]
      -- now: (inorder r) >>= fun rvv => loop w1 rvv 0
      have hir' : inorder r = ok rv := hir
      rw [hir', Std.pure_bind]
    have hz : ((0#usize : UScalar UScalarTy.Usize) : ℕ) = 0 := by decide
    obtain ⟨w, hwloop, hwval⟩ :=
      Lemmas.loop_eq rv.val.length w1 rv 0#usize (by simp) (by
        rw [hw1len, hz]; omega) hrsmall
    refine ⟨w, ?_, ?_⟩
    · rw [htraversal, hwloop]
    · -- w.val = rightSpine (Node v Null r) = v :: rightSpine r
      rw [hwval, hz]
      have hdrop : rv.val.drop 0 = rv.val := by simp
      rw [hdrop, hw1val]
      have hnew : (alloc.vec.Vec.new Std.I64).val = [] := by simp
      rw [hnew]
      show ([].concat v) ++ rv.val = rightSpine (Tree.Node v Tree.Null r)
      rw [hrval]
      simp [rightSpine]

/-- Whenever the function returns a result r, the elements of r are exactly the values along the unique right-descending path from root to the deepest node, in order from root to leaf. If root = Null, r is empty.
  Preconditions: Every node in root has no left child (i.e., for every node, its left subtree is Null); the tree satisfies the problem constraints. -/
theorem spec_8 (root : Tree) (hleft : NoLeftChild root) (h : problemConstraints root) :
    ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r → r.val = rightSpine root := by
  obtain ⟨rv, htr, hval⟩ := spec_8_aux root hleft h
  intro r hr
  rw [htr] at hr
  rw [Result.ok.injEq] at hr
  rw [← hr, hval]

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
