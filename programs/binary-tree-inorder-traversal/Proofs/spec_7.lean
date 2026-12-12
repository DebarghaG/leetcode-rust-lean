import Aegis.InorderTraversal.Code.Funs

/-
Proof of `spec_7` (binary-tree-inorder-traversal).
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

/-- Push succeeds when there is room. -/
theorem push_ok (v : alloc.vec.Vec I64) (a : I64) (h : v.val.length + 1 ≤ U32.max) :
    ∃ w, alloc.vec.Vec.push v a = ok w := by
  unfold alloc.vec.Vec.push
  rw [dif_pos (by simp [h])]
  exact ⟨_, rfl⟩

/-- The length of the slice's underlying list equals the vec's length. -/
theorem slice_val_length (rv : alloc.vec.Vec I64) :
    (Aeneas.Std.Slice.val rv.slice).length = rv.val.length := by
  exact?

/-- Index succeeds when in bounds. -/
theorem index_ok (rv : alloc.vec.Vec I64) (i : Usize) (h : (i:Nat) < rv.val.length) :
    ∃ v, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice I64) rv i = ok v := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
    core.slice.index.Usize.index Aeneas.Std.Slice.index_usize
  have hsome : rv.slice[i]?.isSome := by
    have hlen : (i:Nat) < (Aeneas.Std.Slice.val rv.slice).length := by
      rw [slice_val_length]; exact h
    show (Aeneas.Std.Slice.val rv.slice)[(i:Nat)]?.isSome
    rw [List.getElem?_eq_getElem hlen]
    rfl
  rw [Option.isSome_iff_exists] at hsome
  obtain ⟨x, hx⟩ := hsome
  refine ⟨x, ?_⟩
  dsimp only
  rw [hx]

/-- Value of the literal `1#usize` as a `Nat` is `1`. -/
theorem uscalar_one_val : ((1#usize) : Usize).val = 1 := by
  set_option pp.all true in
  rfl

/-- The number of bits of `Usize` is at least `32`. -/
theorem uscalar_numBits_ge :
    32 ≤ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize := by
  show 32 ≤ (System.Platform.getNumBits Unit.unit : Nat)
  rcases (System.Platform.getNumBits Unit.unit).2 with h | h <;> omega

theorem u32_numBits : Aeneas.Std.U32.numBits = 32 := by
  exact Aeneas.Std.U32.numBits_eq

/-- The maximum value of `U32` is less than `2 ^ 32`. -/
theorem u32_max_lt : (U32.max : Nat) < 2 ^ 32 := by
  simp only [Aeneas.Std.U32.max, u32_numBits]
  omega

theorem listN_toList_fromList {α : Type} (l : List α) :
    (Data.ListN.ListN.fromList l).toList = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show (Data.ListN.ListN.cons x (Data.ListN.ListN.fromList xs)).toList = x :: xs
    rw [show (Data.ListN.ListN.cons x (Data.ListN.ListN.fromList xs)).toList
      = x :: (Data.ListN.ListN.fromList xs).toList from rfl, ih]

theorem push_length (v : alloc.vec.Vec I64) (a : I64) (h : v.val.length + 1 ≤ U32.max) :
    ∃ w, alloc.vec.Vec.push v a = ok w ∧ w.val.length = v.val.length + 1 := by
  unfold alloc.vec.Vec.push
  rw [dif_pos (by simp [h])]
  refine ⟨_, rfl, ?_⟩
  show ((alloc.vec.Vec.from ((v.val.concat a)) _ : alloc.vec.Vec I64)).val.length = v.val.length + 1
  show (Aeneas.Std.Slice.from (v.val.concat a) _).val.length = v.val.length + 1
  show ((Data.ListN.ListN.fromList (v.val.concat a)).toList).length = v.val.length + 1
  rw [listN_toList_fromList, List.length_concat]

/-- Monadic addition of a small value with `1` succeeds with the successor value. -/
theorem uscalar_succ_ok (x : Usize) (h : (x.val : Nat) + 1 ≤ U32.max) :
    ∃ v : Usize, x + (1#usize) = ok v ∧ (v.val : Nat) = (x.val : Nat) + 1 := by
  have hnb : 32 ≤ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize := uscalar_numBits_ge
  have hlt : (x.val + 1) < 2 ^ (Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) := by
    calc x.val + 1 ≤ U32.max := h
      _ < 2 ^ 32 := u32_max_lt
      _ ≤ 2 ^ (Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) := by
          apply Nat.pow_le_pow_right (by norm_num) hnb
  refine ⟨Aeneas.Std.UScalar.ofNatCore (x.val + 1) hlt, ?_, ?_⟩
  · show Aeneas.Std.UScalar.add x (1#usize) = ok _
    show Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize
        (x.val + ((1#usize) : Usize).val) = ok _
    rw [uscalar_one_val]
    have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize (x.val + 1) = true := by
      show decide ((x.val + 1) < 2 ^ (Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize))
        = true
      rw [decide_eq_true_eq]; exact hlt
    show Result.ofOption (Aeneas.Std.UScalar.tryMkOpt Aeneas.Std.UScalarTy.Usize (x.val + 1))
        Error.integerOverflow = ok _
    rw [Aeneas.Std.UScalar.tryMkOpt, dif_pos hb]
    rfl
  · show (Aeneas.Std.UScalar.ofNatCore (x.val + 1) hlt).val = x.val + 1
    show ((⟨x.val + 1, hlt⟩ : Fin (2 ^ (Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize)))).val
      = x.val + 1
    rfl

/-- The loop always terminates and returns a result, provided the push never
  hits the size limit. -/
theorem inorder_loop_ok (out rv : alloc.vec.Vec I64) (i : Usize)
    (hbound : out.val.length + ((rv.val.length : Nat) - (i : Nat)) ≤ U32.max)
    (hlen : (rv.val.length : Nat) ≤ U32.max) :
    ∃ w, inorder_loop out rv i = ok w ∧
      w.val.length = out.val.length + ((rv.val.length : Nat) - (i : Nat)) := by
  -- strong induction on the measure rv.len - i
  generalize hn : (rv.val.length : Nat) - (i : Nat) = n
  induction n using Nat.strong_induction_on generalizing out rv i with
  | _ n ih =>
    subst hn
    rw [inorder_loop.eq_def]
    show ∃ w, loop (fun x => match x with
        | (out1, i1) => inorder_loop.body rv out1 i1) (out, i) = ok w ∧ _
    rw [loop.eq_def]
    simp only [inorder_loop.body]
    by_cases hlt : (i : Nat) < (rv.val.length : Nat)
    · -- i < len: index and push, then recurse with i+1
      have hfalse : (i < rv.len) := by exact_mod_cast hlt
      rw [if_pos hfalse]
      obtain ⟨i2, hi2⟩ := index_ok rv i hlt
      have hpush : out.val.length + 1 ≤ U32.max := by
        have h1 : 1 ≤ (rv.val.length : Nat) - (i : Nat) := by omega
        omega
      obtain ⟨out1, hout1, hout1len⟩ := push_length out i2 hpush
      have hdec : (rv.val.length : Nat) - ((i : Nat) + 1) < (rv.val.length : Nat) - (i : Nat) := by
        omega
      -- the monadic successor index succeeds with value (i : Nat) + 1
      have hiub : (i : Nat) + 1 ≤ U32.max := by
        have : (i : Nat) < (rv.val.length : Nat) := hlt
        omega
      obtain ⟨J, hJeq, hJnat⟩ := uscalar_succ_ok i hiub
      have key := ih ((rv.val.length : Nat) - ((i : Nat) + 1)) hdec out1 rv J
        (by rw [hJnat]; omega) hlen (by rw [hJnat])
      obtain ⟨w, hw, hwlen⟩ := key
      refine ⟨w, ?_, ?_⟩
      · simp only [hi2, hout1, hJeq, bind_ok]
        exact hw
      · rw [hwlen, hout1len]
        omega
    · -- i ≥ len: body returns done out
      have hfalse : ¬ (i < rv.len) := by
        intro hcon
        apply hlt
        exact_mod_cast hcon
      rw [if_neg hfalse]
      refine ⟨out, ?_, ?_⟩
      · simp
      · have : (rv.val.length : Nat) - (i : Nat) = 0 := by omega
        rw [this]; simp

/-- The function returns a result r (it does not fail).
  Preconditions: The number of nodes in root is between 0 and 100 inclusive. -/
theorem u32_max_ge : (100 : Nat) ≤ U32.max := by
  simp only [Aeneas.Std.U32.max, u32_numBits]; norm_num

theorem spec_7 (root : Tree) (h : nodeCountConstraint root) :
    ∃ r : alloc.vec.Vec I64, inorder_traversal root = ok r := by
  suffices H : ∀ t : Tree, nodeCount t ≤ U32.max →
      ∃ r : alloc.vec.Vec I64,
        inorder t = ok r ∧ r.val.length ≤ nodeCount t by
    obtain ⟨r, hr, _⟩ := H root (by
      have h2 := h.2
      have := u32_max_ge
      omega)
    exact ⟨r, hr⟩
  intro t
  induction t with
  | Null =>
    intro _
    refine ⟨alloc.vec.Vec.new I64, ?_, ?_⟩
    · show inorder Tree.Null = ok (alloc.vec.Vec.new I64)
      unfold inorder
      rfl
    · show (alloc.vec.Vec.new I64).val.length ≤ nodeCount Tree.Null
      simp [nodeCount]
  | Node v l r ihl ihr =>
    intro hmax
    have hcard : nodeCount (Tree.Node v l r) = 1 + nodeCount l + nodeCount r := rfl
    have hlm : nodeCount l ≤ U32.max := by omega
    have hrm : nodeCount r ≤ U32.max := by omega
    obtain ⟨ol, hol, holn⟩ := ihl hlm
    obtain ⟨or, hor, horn⟩ := ihr hrm
    -- push the value ol
    have hpush : ol.val.length + 1 ≤ U32.max := by
      have : ol.val.length + 1 ≤ nodeCount l + 1 := by omega
      omega
    obtain ⟨out1, hout1, hout1len⟩ := push_length ol v hpush
    -- or.length ≤ U32.max
    have hrlen : or.val.length ≤ U32.max := by
      have : or.val.length ≤ nodeCount r := horn
      omega
    -- bound for the loop
    have hz : ((0#usize : Usize) : Nat) = 0 := rfl
    have hbound : out1.val.length + ((or.val.length : Nat) - (0 : Nat)) ≤ U32.max := by
      have hle : out1.val.length + ((or.val.length : Nat) - (0 : Nat))
          ≤ nodeCount (Tree.Node v l r) := by
        rw [hcard]; omega
      omega
    obtain ⟨w, hw, hwn⟩ := inorder_loop_ok out1 or 0#usize hbound hrlen
    refine ⟨w, ?_, ?_⟩
    · show inorder (Tree.Node v l r) = ok w
      simp only [inorder, hol, hor, hout1, bind_ok]
      exact hw
    · show w.val.length ≤ nodeCount (Tree.Node v l r)
      have hwc : w.val.length = out1.val.length + ((or.val.length : Nat) - ((0#usize : Usize) : Nat)) := hwn
      rw [hz] at hwc
      show w.val.length ≤ 1 + nodeCount l + nodeCount r
      omega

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
