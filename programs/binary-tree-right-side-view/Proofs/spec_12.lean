import Aegis.RightSideView.Code.Funs

/-
Proof of `spec_12` (binary-tree-right-side-view).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.RightSideView.UsizeHelper

/-!
Helper lemmas about the Aeneas `Std.Usize` type used in `collect_right`.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.UsizeHelper

open Aegis.RightSideView

/-- `UScalar.add` computes `tryMk` of the sum of the underlying naturals. -/
theorem add_eq_tryMk (x y : Std.Usize) :
    UScalar.add x y = UScalar.tryMk UScalarTy.Usize (x.val + y.val) := rfl

/-- `1#usize` has value `1`. -/
theorem one_val : (1#usize).val = 1 := rfl

/-- `0#usize` has value `0`. -/
theorem zero_val : (0#usize).val = 0 := rfl

/-- The number of bits of the standard usize is at least 32. -/
theorem numBits_ge : 32 ≤ UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> rw [UScalarTy.numBits, h] <;> omega

/-- In-bounds test for the standard usize: a value `x` is in bounds iff
`x < 2 ^ numBits`. -/
theorem tryMk_eq_ok_of_lt {x : ℕ} (hx : x < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.tryMk UScalarTy.Usize x =
      ok (UScalar.ofNatCore x (by
        have := numBits_ge
        omega)) := by
  unfold UScalar.tryMk UScalar.tryMkOpt
  have hb : UScalar.check_bounds UScalarTy.Usize x = true := by
    unfold UScalar.check_bounds
    simp only [decide_eq_true_eq]
    exact hx
  rw [dif_pos hb]
  rfl

/-- The value of `ofNatCore` is the original natural. -/
theorem ofNatCore_val (x : ℕ) (h : x < 2 ^ UScalarTy.Usize.numBits) :
    (UScalar.ofNatCore x h).val = x := UScalar.ofNatCore_val_eq h

/-- Adding `1#usize` to `depth` succeeds (no overflow) when `depth.val + 1` is in bounds,
and the result has value `depth.val + 1`. -/
theorem add_one_eq {depth : Std.Usize}
    (hb : depth.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    depth + (1#usize) =
      ok (UScalar.ofNatCore (depth.val + 1) (by have := numBits_ge; omega)) := by
  show UScalar.add depth (1#usize) = _
  rw [add_eq_tryMk, one_val]
  exact tryMk_eq_ok_of_lt hb

/-- The result value of `depth + 1#usize` when in bounds has natural value `depth.val + 1`. -/
theorem val_add_one {depth : Std.Usize}
    (hb : depth.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ((UScalar.ofNatCore (depth.val + 1) (by have := numBits_ge; omega)) : Std.Usize).val
      = depth.val + 1 := ofNatCore_val _ hb

end AegisSpec.UsizeHelper

end -- Aegis.RightSideView.UsizeHelper

/-!
# Specifications of `Aegis.RightSideView.right_side_view`

LeetCode problem `binary-tree-right-side-view`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.RightSideView

  open Aegis.RightSideView

  def values : Tree → List Std.I64
    | Tree.Null => []
    | Tree.Node v l r => v :: (values l ++ values r)

  def nodeCount : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => nodeCount l + nodeCount r + 1

  def AllValuesBounded (t : Tree) : Prop :=
    ∀ v : Std.I64, v ∈ values t → -100 ≤ v.val ∧ v.val ≤ 100

  def depths : Tree → Finset Nat
    | Tree.Null => ∅
    | Tree.Node _ l r => insert 0 ((depths l).image Nat.succ ∪ (depths r).image Nat.succ)

  def HasNodeAtDepth (t : Tree) (d : Nat) : Prop := d ∈ depths t

  def height : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => 1 + max (height l) (height r)

  def valueAtPath : Tree → List Bool → Option Std.I64
    | Tree.Null, _ => none
    | Tree.Node v _ _, [] => some v
    | Tree.Node _ l _, false :: p => valueAtPath l p
    | Tree.Node _ _ r, true :: p => valueAtPath r p

  def pathLt : List Bool → List Bool → Prop
    | [], [] => False
    | [], _ :: _ => True
    | _ :: _, [] => False
    | false :: xs, false :: ys => pathLt xs ys
    | false :: _, true :: _ => True
    | true :: _, false :: _ => False
    | true :: xs, true :: ys => pathLt xs ys

  def RightmostAt (t : Tree) (d : Nat) (v : Std.I64) : Prop :=
    ∃ p : List Bool, p.length = d ∧ valueAtPath t p = some v ∧
      ∀ q : List Bool, q.length = d → valueAtPath t q ≠ none → ¬ pathLt p q

  def UniqueNodeAt (t : Tree) (d : Nat) (v : Std.I64) : Prop :=
    ∃ p : List Bool, p.length = d ∧ valueAtPath t p = some v ∧
      ∀ q : List Bool, q.length = d → valueAtPath t q ≠ none → q = p

  def AtMostOneChild : Tree → Prop
    | Tree.Null => True
    | Tree.Node _ l r => (l = Tree.Null ∨ r = Tree.Null) ∧ AtMostOneChild l ∧ AtMostOneChild r

  def Perfect : Tree → Nat → Prop
    | Tree.Null, _ => False
    | Tree.Node _ l r, 0 => l = Tree.Null ∧ r = Tree.Null
    | Tree.Node _ l r, n + 1 => Perfect l n ∧ Perfect r n

  def valueOnRightSpine : Tree → Nat → Option Std.I64
    | Tree.Null, _ => none
    | Tree.Node v _ _, 0 => some v
    | Tree.Node _ _ r, n + 1 => valueOnRightSpine r n

  /-- Let H be the set of depths d ≥ 0 for which root has at least one node at depth d (the root, when present, has depth 0; a child of a depth-d node has depth d+1). For nodes at the same depth, order them left-to-right by their root-to-node paths, where at the first differing step a left-child step is before a right-child step. Whenever right_side_view returns a result r, len(r) = |H|, and for every d with 0 ≤ d < len(r), r[d] is the value of the unique node at depth d that is rightmost at that depth, i.e. no node at depth d is to the right of it.
    Preconditions: root is a Tree with at most 100 Node constructors, and every node value v satisfies -100 ≤ v ≤ 100. -/
  theorem spec_1 (root : Tree)
      (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        r.val.length = (depths root).card ∧
        ∀ (d : Nat) (hd : d < r.val.length), RightmostAt root d (r.val[d]'hd) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (root : Tree)
        (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root), ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
          r.val.length = (depths root).card ∧
          ∀ (d : Nat) (hd : d < r.val.length), RightmostAt root d (r.val[d]'hd)) := by
    sorry

  /-- For every root satisfying the preconditions, right_side_view returns a result r and does not fail (no panic, out-of-bounds access, or arithmetic overflow).
    Preconditions: root is a Tree with at most 100 Node constructors, and every node value v satisfies -100 ≤ v ≤ 100. -/
  theorem spec_2 (root : Tree)
      (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root) :
      ∃ r : alloc.vec.Vec Std.I64, right_side_view root = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (root : Tree)
        (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root), ∃ r : alloc.vec.Vec Std.I64, right_side_view root = ok r) := by
    sorry

  /-- Whenever right_side_view returns a result r, len(r) equals the number of nonnegative depths d at which root has at least one node. Equivalently, if root is Null then len(r) = 0, and if root is not Null then len(r) = 1 + max{d ≥ 0 | root has a node at depth d}, where depth 0 is the root.
    Preconditions: root is a Tree with at most 100 Node constructors, and every node value v satisfies -100 ≤ v ≤ 100. -/
  theorem spec_3 (root : Tree)
      (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        r.val.length = (depths root).card ∧
        (root = Tree.Null → r.val.length = 0) ∧
        (root ≠ Tree.Null → r.val.length = height root) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (root : Tree)
        (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root), ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
          r.val.length = (depths root).card ∧
          (root = Tree.Null → r.val.length = 0) ∧
          (root ≠ Tree.Null → r.val.length = height root)) := by
    sorry

  /-- Whenever right_side_view returns a result r, len(r) ≥ 1 and r[0] is the value stored at the root node of root.
    Preconditions: root is not Null, root has at most 100 nodes, and every node value in root satisfies -100 ≤ v ≤ 100. -/
  theorem spec_4 (v : Std.I64) (l rr : Tree)
      (hcount : nodeCount (Tree.Node v l rr) ≤ 100)
      (hbounded : AllValuesBounded (Tree.Node v l rr)) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view (Tree.Node v l rr) = ok r →
        1 ≤ r.val.length ∧
        ∀ (h0 : 0 < r.val.length), (r.val[0]'h0).val = v.val := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (v : Std.I64) (l rr : Tree)
        (hcount : nodeCount (Tree.Node v l rr) ≤ 100)
        (hbounded : AllValuesBounded (Tree.Node v l rr)), ∀ r : alloc.vec.Vec Std.I64, right_side_view (Tree.Node v l rr) = ok r →
          1 ≤ r.val.length ∧
          ∀ (h0 : 0 < r.val.length), (r.val[0]'h0).val = v.val) := by
    sorry

  /-- Whenever right_side_view returns a result r, for every i with 0 ≤ i < len(r), there exists a node n at depth i of root such that the value of n is r[i] and no node at depth i of root is strictly to the right of n. Nodes at the same depth are ordered left-to-right by their root-to-node paths: at the first step where two paths differ, a left-child step is to the left of a right-child step.
    Preconditions: root is a Tree with at most 100 Node constructors, and every node value v satisfies -100 ≤ v ≤ 100. -/
  theorem spec_5 (root : Tree)
      (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        ∀ (i : Nat) (hi : i < r.val.length), RightmostAt root i (r.val[i]'hi) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (root : Tree)
        (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root), ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
          ∀ (i : Nat) (hi : i < r.val.length), RightmostAt root i (r.val[i]'hi)) := by
    sorry

  /-- Whenever right_side_view returns a result r, for every i with 0 ≤ i < len(r), -100 ≤ r[i] ≤ 100.
    Preconditions: root is a Tree with at most 100 Node constructors, and every node value v satisfies -100 ≤ v ≤ 100. -/
  theorem spec_6 (root : Tree)
      (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        ∀ (i : Nat) (hi : i < r.val.length),
          -100 ≤ (r.val[i]'hi).val ∧ (r.val[i]'hi).val ≤ 100 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (root : Tree)
        (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root), ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
          ∀ (i : Nat) (hi : i < r.val.length),
            -100 ≤ (r.val[i]'hi).val ∧ (r.val[i]'hi).val ≤ 100) := by
    sorry

  /-- Whenever right_side_view returns a result r, len(r) is at most the number of Node constructors in root; in particular len(r) ≤ 100.
    Preconditions: root is a Tree with at most 100 Node constructors, and every node value v satisfies -100 ≤ v ≤ 100. -/
  theorem spec_7 (root : Tree)
      (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        r.val.length ≤ nodeCount root ∧ r.val.length ≤ 100 := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (root : Tree)
        (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root), ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
          r.val.length ≤ nodeCount root ∧ r.val.length ≤ 100) := by
    sorry

  /-- Whenever right_side_view returns a result r, len(r) ≥ 2, and r[1] = w, the value stored at the root of the right subtree of root.
    Preconditions: root = Node(v, L, Node(w, A, B)) for some value v, value w, and trees L, A, B; all node values are in [-100,100] and root has at most 100 nodes. -/
  theorem spec_8 (v w : Std.I64) (L A B : Tree)
      (hcount : nodeCount (Tree.Node v L (Tree.Node w A B)) ≤ 100)
      (hbounded : AllValuesBounded (Tree.Node v L (Tree.Node w A B))) :
      ∀ r : alloc.vec.Vec Std.I64,
        right_side_view (Tree.Node v L (Tree.Node w A B)) = ok r →
        2 ≤ r.val.length ∧
        ∀ (h1 : 1 < r.val.length), (r.val[1]'h1).val = w.val := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (v w : Std.I64) (L A B : Tree)
        (hcount : nodeCount (Tree.Node v L (Tree.Node w A B)) ≤ 100)
        (hbounded : AllValuesBounded (Tree.Node v L (Tree.Node w A B))), ∀ r : alloc.vec.Vec Std.I64,
          right_side_view (Tree.Node v L (Tree.Node w A B)) = ok r →
          2 ≤ r.val.length ∧
          ∀ (h1 : 1 < r.val.length), (r.val[1]'h1).val = w.val) := by
    sorry

  /-- Whenever right_side_view returns a result r, len(r) ≥ 2 and r[1] = w, the value stored at the root of the left subtree of root.
    Preconditions: root = Node(v, Node(w, A, B), Null) for some value v, value w, and trees A, B; all node values are in [-100,100] and root has at most 100 nodes. -/
  theorem spec_9 (v w : Std.I64) (A B : Tree)
      (hcount : nodeCount (Tree.Node v (Tree.Node w A B) Tree.Null) ≤ 100)
      (hbounded : AllValuesBounded (Tree.Node v (Tree.Node w A B) Tree.Null)) :
      ∀ r : alloc.vec.Vec Std.I64,
        right_side_view (Tree.Node v (Tree.Node w A B) Tree.Null) = ok r →
        2 ≤ r.val.length ∧
        ∀ (h1 : 1 < r.val.length), (r.val[1]'h1).val = w.val := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (v w : Std.I64) (A B : Tree)
        (hcount : nodeCount (Tree.Node v (Tree.Node w A B) Tree.Null) ≤ 100)
        (hbounded : AllValuesBounded (Tree.Node v (Tree.Node w A B) Tree.Null)), ∀ r : alloc.vec.Vec Std.I64,
          right_side_view (Tree.Node v (Tree.Node w A B) Tree.Null) = ok r →
          2 ≤ r.val.length ∧
          ∀ (h1 : 1 < r.val.length), (r.val[1]'h1).val = w.val) := by
    sorry

  /-- Whenever right_side_view returns a result r, len(r) equals the number of nodes in root, and for every i with 0 ≤ i < len(r), r[i] is the value of the unique node at depth i in root. Thus r lists the values along the unique root-to-leaf path from top to bottom, and r is empty when root is Null.
    Preconditions: Every node in root has at most one non-Null child (so root is either Null or a single downward path); every node value is in [-100,100]; root has at most 100 nodes. -/
  theorem spec_10 (root : Tree)
      (hpath : AtMostOneChild root)
      (hbounded : AllValuesBounded root) (hcount : nodeCount root ≤ 100) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        r.val.length = nodeCount root ∧
        ∀ (i : Nat) (hi : i < r.val.length), UniqueNodeAt root i (r.val[i]'hi) := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (root : Tree)
        (hpath : AtMostOneChild root)
        (hbounded : AllValuesBounded root) (hcount : nodeCount root ≤ 100), ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
          r.val.length = nodeCount root ∧
          ∀ (i : Nat) (hi : i < r.val.length), UniqueNodeAt root i (r.val[i]'hi)) := by
    sorry

  /-- Whenever right_side_view returns a result r, for every depth d ≥ 1 with d < len(r), consider depth d-1 measured from the root of a subtree. If R has at least one node at depth d-1, then r[d] is the value of the rightmost node at depth d-1 in R, using the same left-to-right path order inside R; otherwise L has at least one node at depth d-1 and r[d] is the value of the rightmost node at depth d-1 in L.
    Preconditions: root = Node(v, L, R) for some value v and trees L, R; every node value is in [-100,100]; root has at most 100 nodes. -/
  theorem spec_11 (v : Std.I64) (L R : Tree)
      (hcount : nodeCount (Tree.Node v L R) ≤ 100)
      (hbounded : AllValuesBounded (Tree.Node v L R)) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view (Tree.Node v L R) = ok r →
        ∀ (d : Nat) (hd1 : 1 ≤ d) (hd : d < r.val.length),
          (HasNodeAtDepth R (d - 1) → RightmostAt R (d - 1) (r.val[d]'hd)) ∧
          (¬ HasNodeAtDepth R (d - 1) →
            HasNodeAtDepth L (d - 1) ∧ RightmostAt L (d - 1) (r.val[d]'hd)) := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (v : Std.I64) (L R : Tree)
        (hcount : nodeCount (Tree.Node v L R) ≤ 100)
        (hbounded : AllValuesBounded (Tree.Node v L R)), ∀ r : alloc.vec.Vec Std.I64, right_side_view (Tree.Node v L R) = ok r →
          ∀ (d : Nat) (hd1 : 1 ≤ d) (hd : d < r.val.length),
            (HasNodeAtDepth R (d - 1) → RightmostAt R (d - 1) (r.val[d]'hd)) ∧
            (¬ HasNodeAtDepth R (d - 1) →
              HasNodeAtDepth L (d - 1) ∧ RightmostAt L (d - 1) (r.val[d]'hd))) := by
    sorry

  -- ===================================================================
  -- Characterization of `collect_right`
  -- ===================================================================

  open Aegis.RightSideView in
 /-- The list of values along the right spine of a tree, from its root downward. -/
  def spineFrom : Tree → List Std.I64
    | Tree.Null => []
    | Tree.Node v _ r => v :: spineFrom r

  @[simp] theorem spineFrom_null : spineFrom Tree.Null = [] := rfl
  @[simp] theorem spineFrom_node (v : Std.I64) (l r : Tree) :
      spineFrom (Tree.Node v l r) = v :: spineFrom r := rfl

  /-- `valueOnRightSpine` agrees with indexing into the right-spine list. -/
  theorem valueOnRightSpine_eq_spineElem {t : Tree} (d : Nat)
      (hd : d < (spineFrom t).length) :
      valueOnRightSpine t d = (spineFrom t)[d]? := by
    induction d generalizing t with
    | zero =>
      cases t with
      | Null => simp at hd
      | Node v l r =>
        simp only [spineFrom_node, valueOnRightSpine, List.getElem?_cons_zero]
    | succ d ih =>
      cases t with
      | Null => simp at hd
      | Node v l r =>
        have hd' : d < (spineFrom r).length := by
          simp only [spineFrom_node, List.length_cons] at hd
          exact Nat.lt_of_succ_lt_succ hd
        simp only [spineFrom_node]
        rw [List.getElem?_cons_succ]
        exact ih (t := r) hd'

  open Aegis.RightSideView in
 /-- Length of the right spine of a perfect tree of height `n` is `n+1`. -/
  theorem spineFrom_length {n : Nat} {t : Tree} (ht : Perfect t n) :
      (spineFrom t).length = n + 1 := by
    induction n generalizing t with
    | zero =>
      cases t with
      | Null => exact (ht : False).elim
      | Node v l r =>
        have hl : l = Tree.Null := ht.1
        have hr : r = Tree.Null := ht.2
        subst hl; subst hr; rfl
    | succ n ih =>
      cases t with
      | Null => exact (ht : False).elim
      | Node v l r =>
        have hR : Perfect r n := ht.2
        rw [spineFrom_node, List.length_cons, ih hR]

  /-- A perfect tree of height `n` has `2^(n+1) - 1` nodes. -/
  theorem nodeCount_perfect {n : Nat} {t : Tree} (ht : Perfect t n) :
      nodeCount t = 2 ^ (n + 1) - 1 := by
    induction n generalizing t with
    | zero =>
      cases t with
      | Null => exact (ht : False).elim
      | Node v l r =>
        have hl : l = Tree.Null := ht.1
        have hr : r = Tree.Null := ht.2
        subst hl; subst hr; rfl
    | succ n ih =>
      cases t with
      | Null => exact (ht : False).elim
      | Node v l r =>
        have hR : Perfect r n := ht.2
        have hL : Perfect l n := ht.1
        rw [nodeCount, ih hL, ih hR]
        have hpow : (2:ℕ) ^ (n + 1) ≥ 1 := Nat.one_le_two_pow
        have : (2:ℕ) ^ (n + 1 + 1) = 2 ^ (n + 1) + 2 ^ (n + 1) := by
          rw [pow_succ]; ring
        omega

  private theorem list_getElem (l : List Std.I64) :
      ∀ (d : Nat), d < l.length → l[d]? = some (l[d]!) := by
    induction l with
    | nil => intro d hd; simp at hd
    | cons x xs ih =>
      intro d hd
      cases d with
      | zero => simp
      | succ d =>
        simp only [List.length_cons] at hd
        have hd' : d < xs.length := Nat.lt_of_succ_lt_succ hd
        have := ih d hd'
        simpa using this

  private theorem concat_getElem (xs : List Std.I64) (v : Std.I64) :
      ∀ (d : Nat), d < xs.length → (xs.concat v)[d]? = some (xs[d]!) := by
    induction xs with
    | nil => intro d hd; simp at hd
    | cons x xs ih =>
      intro d hd
      cases d with
      | zero => simp
      | succ d =>
        simp only [List.concat_cons] at *
        have hd' : d < xs.length := Nat.lt_of_succ_lt_succ hd
        have := ih d hd'
        simpa using this

  private theorem slice_getElem (l : List Std.I64) (h : l.length ≤ Usize.max) (d : Nat)
      (hd : d < l.length) :
      (Slice.from l h)[d]? = some (l[d]!) := by
    show ((Slice.from l h).val)[d]? = some (l[d]!)
    have hval : (Slice.from l h).val = l := by
      show (Data.ListN.ListN.fromList l).toList = l
      exact Data.ListN.ListN.from_to_inverse
    rw [hval]
    exact list_getElem l d hd

  open Aegis.RightSideView in
 /-- `push` succeeds (size check passes) when the resulting length fits in `U32.max`. -/
  theorem push_eq (out : alloc.vec.Vec Std.I64) (v : Std.I64)
      (hsize : ((out : List Std.I64).concat v).length ≤ Usize.max)
      (hs : decide (((out : List Std.I64).length + 1 ≤ U32.max) ||
        ((out : List Std.I64).length + 1 ≤ Usize.max)) = true) :
      out.push v = ok (alloc.vec.Vec.from ((out : List Std.I64).concat v) hsize) := by
    unfold alloc.vec.Vec.push
    dsimp only
    exact dif_pos hs

  open Aegis.RightSideView in
 /-- If the output buffer already covers every level of a perfect tree of height `n`
  (measured from depth `d`), then `collect_right` leaves it unchanged. -/
  theorem collect_right_full {n : Nat} {t : Tree} {d : Usize} {out : alloc.vec.Vec Std.I64}
      (ht : Perfect t n) (hbig : (d : Nat) + n + 1 ≤ out.len)
      (hbound : (d : Nat) + n + 1 < 2 ^ UScalarTy.Usize.numBits) :
      collect_right t d out = ok out := by
    induction n generalizing t d out with
    | zero =>
      match t, ht with
      | Tree.Null, ht => exact ht.elim
      | Tree.Node v l r, ht =>
        have hl : l = Tree.Null := ht.1
        have hr : r = Tree.Null := ht.2
        subst hl; subst hr
        unfold collect_right
        have hne' : ¬ ((d : Usize) = out.len) := by
          intro h
          have hv : (d : Nat) = out.len.val := congrArg UScalar.val h
          omega
        have hb1 : (d : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
        rw [AegisSpec.UsizeHelper.add_one_eq hb1]
        simp only [if_neg hne', bind_ok, collect_right]
    | succ n ih =>
      cases t with
      | Null => exact (ht : False).elim
      | Node v l r =>
        have hR : Perfect r n := ht.2
        have hL : Perfect l n := ht.1
        unfold collect_right
        have hne' : ¬ ((d : Usize) = out.len) := by
          intro h
          have hv : (d : Nat) = out.len.val := congrArg UScalar.val h
          omega
        simp only [if_neg hne', bind_ok]
        -- depth increment succeeds
        have hb1 : (d : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
        rw [AegisSpec.UsizeHelper.add_one_eq hb1]
        set W : Std.Usize := UScalar.ofNatCore ((d : Nat) + 1)
          (by have := AegisSpec.UsizeHelper.numBits_ge; omega) with hW
        have hWval : (W : Nat) = (d : Nat) + 1 :=
          AegisSpec.UsizeHelper.val_add_one hb1
        -- recurse on right subtree via IH
        have hright : collect_right r W out = ok out := by
          refine ih (t := r) (d := W) (out := out) hR ?_ ?_
          · rw [hWval]; omega
          · rw [hWval]; omega
        -- recurse on left subtree via full lemma at height n
        have hleft : collect_right l W out = ok out := by
          refine ih (t := l) (d := W) (out := out) hL ?_ ?_
          · rw [hWval]; omega
          · rw [hWval]; omega
        simp only [hright, bind_ok, hleft]

  open Aegis.RightSideView in
 /-- Main characterization: for a perfect tree of height `n` at depth `d` with an output
  buffer of length exactly `d`, `collect_right` appends the right spine values. -/
  theorem collect_right_main {n : Nat} {t : Tree} {d : Usize} {out : alloc.vec.Vec Std.I64}
      (ht : Perfect t n) (hbound : (d : Nat) + n + 1 < U32.max) (hlen : out.len = d) :
      ∃ W : alloc.vec.Vec Std.I64,
        collect_right t d out = ok W ∧ (W : List Std.I64) = (out : List Std.I64) ++ spineFrom t := by
    induction n generalizing t d out with
    | zero =>
      match t, ht with
      | Tree.Null, ht => exact ht.elim
      | Tree.Node v l r, ht =>
        have hl : l = Tree.Null := ht.1
        have hr : r = Tree.Null := ht.2
        subst hl; subst hr
        -- condition depth = out.len is true
        have hcond : (d : Usize) = out.len := hlen.symm
        have hlen0 : (out : List Std.I64).length = (d : Nat) := by
          have := congrArg UScalar.val hlen
          simpa using this
        -- size facts for the push
        have hle : (out : List Std.I64).length + 1 ≤ U32.max := by
          rw [hlen0]; omega
        have hsizelen : ((out : List Std.I64).concat v).length ≤ Usize.max := by
          rw [List.length_concat]
          calc (out : List Std.I64).length + 1 ≤ U32.max := hle
            _ ≤ Usize.max := by
                rw [Usize.max_def, Usize.numBits_def]
                have h := AegisSpec.UsizeHelper.numBits_ge
                have hpow : (2:ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
                  Nat.pow_le_pow_right (by norm_num) h
                have hU32 : U32.max = 2 ^ 32 - 1 := U32.max_eq
                omega
        have hsdecide : decide (((out : List Std.I64).length + 1 ≤ U32.max) ||
            ((out : List Std.I64).length + 1 ≤ Usize.max)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, eq_iff_iff,
            true_iff, and_true, or_true, implies_true]
          exact Or.inl hle
        have hpush := push_eq out v hsizelen hsdecide
        have hb1 : (d : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have h := AegisSpec.UsizeHelper.numBits_ge
          have hpow : (2:ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
            Nat.pow_le_pow_right (by norm_num) h
          have hU32 : U32.max = 2 ^ 32 - 1 := U32.max_eq
          omega
        have hdepth : d + (1#usize) =
            ok (UScalar.ofNatCore ((d : Nat) + 1) (by have := hb1; exact hb1)) :=
          AegisSpec.UsizeHelper.add_one_eq hb1
        refine ⟨alloc.vec.Vec.from ((out : List Std.I64).concat v) hsizelen, ?_, ?_⟩
        · show collect_right (Tree.Node v Tree.Null Tree.Null) d out = _
          unfold collect_right
          simp only [if_pos hcond, bind_ok, hpush, collect_right, hdepth]
        · rw [alloc.vec.Vec.from_val, List.concat_eq_append]
          simp [spineFrom_node]
    | succ n ih =>
      cases t with
      | Null => exact (ht : False).elim
      | Node v l r =>
        have hR : Perfect r n := ht.2
        have hL : Perfect l n := ht.1
        have hcond : (d : Usize) = out.len := hlen.symm
        have hlen0 : (out : List Std.I64).length = (d : Nat) := by
          have := congrArg UScalar.val hlen
          simpa using this
        have hle : (out : List Std.I64).length + 1 ≤ U32.max := by
          rw [hlen0]; omega
        have hsizelen : ((out : List Std.I64).concat v).length ≤ Usize.max := by
          rw [List.length_concat]
          calc (out : List Std.I64).length + 1 ≤ U32.max := hle
            _ ≤ Usize.max := by
                rw [Usize.max_def, Usize.numBits_def]
                have h := AegisSpec.UsizeHelper.numBits_ge
                have hpow : (2:ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
                  Nat.pow_le_pow_right (by norm_num) h
                have hU32 : U32.max = 2 ^ 32 - 1 := U32.max_eq
                omega
        have hsdecide : decide (((out : List Std.I64).length + 1 ≤ U32.max) ||
            ((out : List Std.I64).length + 1 ≤ Usize.max)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, eq_iff_iff,
            true_iff, and_true, or_true, implies_true]
          exact Or.inl hle
        have hpush := push_eq out v hsizelen hsdecide
        unfold collect_right
        simp only [if_pos hcond, bind_ok, hpush]
        -- length of out1 = out ++ [v]
        set out1 : alloc.vec.Vec Std.I64 :=
          alloc.vec.Vec.from ((out : List Std.I64).concat v) hsizelen with hout1
        have hout1list : (out1 : List Std.I64) = (out : List Std.I64).concat v := by
          rw [hout1]; exact alloc.vec.Vec.from_val _ _
        have hout1len : out1.len.val = (d : Nat) + 1 := by
          have hval : (out1.len : Nat) = (out1 : List Std.I64).length :=
            alloc.vec.Vec.len_val out1
          rw [hval, hout1list, List.length_concat, hlen0]
        -- explicit depth for the recursive calls: value d.val + 1
        have hb1 : (d : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have h := AegisSpec.UsizeHelper.numBits_ge
          have hpow : (2:ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
            Nat.pow_le_pow_right (by norm_num) h
          have hU32 : U32.max = 2 ^ 32 - 1 := U32.max_eq
          omega
        set D : Std.Usize := UScalar.ofNatCore ((d : Nat) + 1) hb1 with hD
        have hDval : (D : Nat) = (d : Nat) + 1 :=
          AegisSpec.UsizeHelper.ofNatCore_val _ hb1
        have hout1len' : out1.len = D := by
          apply UScalar.val_eq_imp _ _
          rw [hout1len, hDval]
        -- IH on right subtree
        obtain ⟨W1, hW1rec, hW1list⟩ :=
          ih (t := r) (d := D) (out := out1) hR (by rw [hDval]; omega) hout1len'
        -- full lemma on left subtree
        have hW1len : (W1 : List Std.I64).length = (d : Nat) + n + 2 := by
          have hspine : (spineFrom r).length = n + 1 := spineFrom_length hR
          rw [hW1list, hout1list, List.concat_eq_append]
          simp only [List.length_append, List.length_singleton, hspine, hlen0]; omega
        have hW1lenU : W1.len.val = (d : Nat) + n + 2 := by
          have hval : (W1.len : Nat) = (W1 : List Std.I64).length :=
            alloc.vec.Vec.len_val W1
          rw [hval, hW1len]
        have hbigleft : (D : Nat) + n + 1 ≤ W1.len := by
          rw [hDval, hW1lenU]; omega
        have hboundleft : (D : Nat) + n + 1 < 2 ^ UScalarTy.Usize.numBits := by
          rw [hDval]
          have h := AegisSpec.UsizeHelper.numBits_ge
          have hpow : (2:ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
            Nat.pow_le_pow_right (by norm_num) h
          have hU32 : U32.max = 2 ^ 32 - 1 := U32.max_eq
          omega
        have hW2rec : collect_right l D W1 = ok W1 :=
          collect_right_full (t := l) (d := D) (out := W1) hL hbigleft hboundleft
        have hdepth : d + (1#usize) = ok D := by
          have hb1' : (d : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := hb1
          exact AegisSpec.UsizeHelper.add_one_eq hb1'
        refine ⟨W1, ?_, ?_⟩
        · rw [hdepth]
          simp only [bind_ok, hW1rec, hW2rec]
        · rw [hW1list, hout1list, List.concat_eq_append]
          have hsp : spineFrom (Tree.Node v l r) = v :: spineFrom r := rfl
          rw [hsp, List.append_assoc]
          simp [List.concat_eq_append]

  /-- Let h be the height of the nonempty perfect tree root. Whenever right_side_view returns a result r, len(r) = h+1, and for every d with 0 ≤ d ≤ h, r[d] is the value of the node reached from the root by taking the right child exactly d times.
    Preconditions: root is a nonempty perfect binary tree of height h for some h ≥ 0: root is not Null, every node at depth < h has two non-Null children, every node at depth h is a leaf, and there are no nodes at depth > h. Every node value is in [-100,100], and root has at most 100 nodes. -/
  theorem spec_12 (root : Tree) (h : Nat)
      (hperfect : Perfect root h)
      (hbounded : AllValuesBounded root) (hcount : nodeCount root ≤ 100) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        r.val.length = h + 1 ∧
        ∀ (d : Nat) (hd : d ≤ h), valueOnRightSpine root d = r.val[d]? := by
    intro r hr
    -- bound on height from the node-count bound
    have hnc : nodeCount root = 2 ^ (h + 1) - 1 := nodeCount_perfect hperfect
    have hh : h ≤ 5 := by
      have hle : 2 ^ (h + 1) - 1 ≤ 100 := by rw [← hnc]; exact hcount
      have hpow : (2:ℕ) ^ (h + 1) ≥ 1 := Nat.one_le_two_pow
      by_contra hcon
      push_neg at hcon
      have : (2:ℕ) ^ (h + 1) ≥ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [show (2:ℕ)^7 = 128 from rfl] at this
      omega
    have hbound : ((0#usize : Std.Usize) : Nat) + h + 1 < U32.max := by
      have hU32 : U32.max = 2 ^ 32 - 1 := U32.max_eq
      rw [AegisSpec.UsizeHelper.zero_val]
      omega
    have hlen : (alloc.vec.Vec.new Std.I64).len = (0#usize : Std.Usize) := by
      apply UScalar.val_eq_imp _ _
      rw [AegisSpec.UsizeHelper.zero_val]
      rfl
    -- apply the characterization
    obtain ⟨W, hWrec, hWlist⟩ :=
      collect_right_main (t := root) (d := (0#usize : Std.Usize)) (n := h) hperfect hbound hlen
    -- identify r with W
    have hrW : (ok r : Result (alloc.vec.Vec Std.I64)) = ok W := by
      rw [← hr, ← hWrec]
      rfl
    have hrWval : r = W := by
      have h := hrW
      rw [Result.ok.injEq] at h
      exact h
    -- the underlying list of r is the right spine
    have hrlist : (r : List Std.I64) = spineFrom root := by
      rw [hrWval, hWlist]
      have hnew : (alloc.vec.Vec.new Std.I64 : List Std.I64) = [] := by
        simp
      rw [hnew, List.nil_append]
    -- length
    have hlenr : r.val.length = h + 1 := by
      have : r.val = (r : List Std.I64) := rfl
      rw [this, hrlist, spineFrom_length hperfect]
    refine ⟨hlenr, ?_⟩
    intro d hd
    -- d is in bounds of the spine list
    have hlenroot : (spineFrom root).length = h + 1 := spineFrom_length hperfect
    have hdlt : d < (spineFrom root).length := by rw [hlenroot]; omega
    -- r.val is the spine list
    have hrv : r.val = spineFrom root := by
      have h1 : r.val = (r : List Std.I64) := rfl
      rw [h1, hrlist]
    rw [hrv, ← valueOnRightSpine_eq_spineElem d hdlt]

  theorem spec_12_neg :
      ¬ (∀ (root : Tree) (h : Nat)
        (hperfect : Perfect root h)
        (hbounded : AllValuesBounded root) (hcount : nodeCount root ≤ 100), ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
          r.val.length = h + 1 ∧
          ∀ (d : Nat) (hd : d ≤ h), valueOnRightSpine root d = r.val[d]?) := by
    sorry

  end AegisSpec.RightSideView
