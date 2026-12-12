import Aegis.RightSideView.Code.Funs

/-
Proof of `spec_10` (binary-tree-right-side-view).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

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

  namespace Spec10

  open Classical

 /-- The list of node values along the unique path from the root to a leaf in an
"At most one child" tree. -/
noncomputable def fullPath : Tree → List Std.I64
  | Tree.Null => []
  | Tree.Node v l r =>
      if l = Tree.Null then v :: fullPath r
      else v :: fullPath l

theorem fullPath_length (t : Tree) (h : AtMostOneChild t) :
    (fullPath t).length = nodeCount t := by
  induction t with
  | Null => simp [fullPath, nodeCount]
  | Node v l r ihl ihr =>
    rcases h with ⟨hlr, hl, hr⟩
    simp only [fullPath, nodeCount]
    rcases hlr with hl | hr
    · subst hl
      simp only [fullPath, ite_true, List.length_cons]
      rw [ihr hr]
      simp [nodeCount]
    · subst hr
      by_cases hlNull : l = Tree.Null
      · subst hlNull
        simp [fullPath, nodeCount]
      · simp only [fullPath, hlNull, ite_false, List.length_cons]
        rw [ihl hl]
        simp [nodeCount]

/-- Uniqueness of the root-to-depth-`d` path in an "at most one child" tree:
any two paths of the same length that both land on a node are equal. -/
theorem valueAtPath_unique (t : Tree) (h : AtMostOneChild t) :
    ∀ (q q' : List Bool), q.length = q'.length →
      valueAtPath t q ≠ none → valueAtPath t q' ≠ none → q = q' := by
  induction t using Tree.rec with
  | Null => intro q q' _ hqne _; simp [valueAtPath] at hqne
  | Node v l r ihl ihr =>
    rcases h with ⟨hlr, hl, hr⟩
    intro q q' hq hqne hq'ne
    rcases q with _ | ⟨b, qs⟩
    · rcases q' with _ | ⟨b', qs'⟩
      · rfl
      · simp only [List.length_cons, List.length_nil] at hq; omega
    · rcases q' with _ | ⟨b', qs'⟩
      · simp only [List.length_cons, List.length_nil] at hq; omega
      · rcases hlr with hl | hr
        · subst hl
          have hb : b = true := by
            cases b with
            | false => simp [valueAtPath] at hqne
            | true => rfl
          have hb' : b' = true := by
            cases b' with
            | false => simp [valueAtPath] at hq'ne
            | true => rfl
          subst hb; subst hb'
          have hlen : qs.length = qs'.length := by simpa using hq
          have := ihr hr qs qs' hlen (by simp only [valueAtPath] at hqne ⊢; exact hqne)
            (by simp only [valueAtPath] at hq'ne ⊢; exact hq'ne)
          simp [this]
        · subst hr
          have hb : b = false := by
            cases b with
            | true => simp [valueAtPath] at hqne
            | false => rfl
          have hb' : b' = false := by
            cases b' with
            | true => simp [valueAtPath] at hq'ne
            | false => rfl
          subst hb; subst hb'
          have hlen : qs.length = qs'.length := by simpa using hq
          have := ihl hl qs qs' hlen (by simp only [valueAtPath] at hqne ⊢; exact hqne)
            (by simp only [valueAtPath] at hq'ne ⊢; exact hq'ne)
          simp [this]

/-- The `0`-th element of `fullPath` of a node is its value. -/
theorem getElem_fullPath_zero (v : Std.I64) (l r : Tree) :
    (fullPath (Tree.Node v l r))[0]'(by
      rcases eq_or_ne l Tree.Null with hl | hl <;>
        simp [fullPath, hl, List.length_cons]) = v := by
  rcases eq_or_ne l Tree.Null with hl | hl
  · simp [fullPath, hl]
  · simp [fullPath, hl]

/-- For a node with null left child, the `(i+1)`-th element of `fullPath` is the
`i`-th element of the path of the right subtree. -/
theorem getElem_fullPath_succ_right (v : Std.I64) (r : Tree) (i : Nat)
    (hi : i + 1 < (fullPath (Tree.Node v Tree.Null r)).length) :
    (fullPath (Tree.Node v Tree.Null r))[i + 1]'hi = (fullPath r)[i]'(by
      have : (fullPath (Tree.Node v Tree.Null r)).length = (fullPath r).length + 1 := by
        simp [fullPath, List.length_cons]
      omega) := by
  simp only [fullPath, if_true]
  rw [List.getElem_cons_succ]

/-- For a node with non-null left child, the `(i+1)`-th element of `fullPath` is
the `i`-th element of the path of the left subtree. -/
theorem getElem_fullPath_succ_left (v : Std.I64) (l r : Tree) (i : Nat)
    (hl : l ≠ Tree.Null) (hi : i + 1 < (fullPath (Tree.Node v l r)).length) :
    (fullPath (Tree.Node v l r))[i + 1]'hi = (fullPath l)[i]'(by
      have : (fullPath (Tree.Node v l r)).length = (fullPath l).length + 1 := by
        simp [fullPath, hl, List.length_cons]
      omega) := by
  simp only [fullPath, hl, ite_false]
  rw [List.getElem_cons_succ]

theorem uniqueNodeAt_fullPath (t : Tree) (h : AtMostOneChild t) :
    ∀ (i : Nat) (hi : i < (fullPath t).length),
      UniqueNodeAt t i ((fullPath t)[i]'hi) := by
  induction t using Tree.rec with
  | Null => intro i hi; simp [fullPath] at hi
  | Node v l r ihl ihr =>
    rcases h with ⟨hlr, hl, hr⟩
    rcases hlr with hl | hr
    · subst hl
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        refine ⟨[], rfl, ?_, ?_⟩
        · simp only [valueAtPath, getElem_fullPath_zero]
        · intro q hq _
          rcases q with _ | ⟨b, qs⟩
          · rfl
          · exfalso
            cases b with
            | false => simp [valueAtPath] at *
            | true => simp [valueAtPath] at *
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hjr : j < (fullPath r).length := by
          have : (fullPath (Tree.Node v Tree.Null r)).length = (fullPath r).length + 1 := by
            simp [fullPath, List.length_cons]
          omega
        obtain ⟨p, hplen, hpval, hpu⟩ := ihr hr j hjr
        refine ⟨true :: p, by simp only [List.length_cons]; omega, ?_, ?_⟩
        · show valueAtPath (Tree.Node v Tree.Null r) (true :: p) = _
          rw [valueAtPath, getElem_fullPath_succ_right v r j hi]
          exact hpval
        · intro q hq hqne
          rcases q with _ | ⟨b, qs⟩
          · simp at hq
          · have hb : b = true := by
              cases b with
              | false => simp [valueAtPath] at hqne
              | true => rfl
            subst hb
            have hqs : qs.length = j := by simp only [List.length_cons] at hq; omega
            have := hpu qs hqs (by simp only [valueAtPath] at hqne; exact hqne)
            simp [this]
    · subst hr
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        refine ⟨[], rfl, ?_, ?_⟩
        · simp only [valueAtPath, getElem_fullPath_zero]
        · intro q hq _
          rcases q with _ | ⟨b, qs⟩
          · rfl
          · exfalso
            cases b with
            | false => simp [valueAtPath] at *
            | true => simp [valueAtPath] at *
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rcases eq_or_ne l Tree.Null with hln | hln
        · subst hln
          simp only [fullPath, eq_self_iff_true, if_true, List.length_cons, List.length_nil] at hi
          omega
        · have hil : j < (fullPath l).length := by
            have : (fullPath (Tree.Node v l Tree.Null)).length = (fullPath l).length + 1 := by
              simp [fullPath, hln, List.length_cons]
            omega
          obtain ⟨p, hplen, hpval, hpu⟩ := ihl hl j hil
          refine ⟨false :: p, by simp only [List.length_cons]; omega, ?_, ?_⟩
          · show valueAtPath (Tree.Node v l Tree.Null) (false :: p) = _
            rw [valueAtPath, getElem_fullPath_succ_left v l Tree.Null j hln hi]
            exact hpval
          · intro q hq hqne
            rcases q with _ | ⟨b, qs⟩
            · simp at hq
            · have hb : b = false := by
                cases b with
                | true => simp [valueAtPath] at hqne
                | false => rfl
              subst hb
              have hqs : qs.length = j := by simp only [List.length_cons] at hq; omega
              have := hpu qs hqs (by simp only [valueAtPath] at hqne; exact hqne)
              simp [this]

/-- The underlying list of `Vec.from` is the given list. -/
theorem val_from_eq {α : Type u} (l : List α) (h : l.length ≤ Usize.max) :
    (alloc.vec.Vec.from l h).v = l :=
  alloc.vec.Vec.from_val l h

/-- The length of `Vec.from` equals the length of the given list. -/
theorem len_from_eq {α : Type u} (l : List α) (h : l.length ≤ Usize.max) :
    ((alloc.vec.Vec.from l h).len : Nat) = l.length := by
  rw [alloc.vec.Vec.len_val]
  show (alloc.vec.Vec.from l h).v.length = l.length
  rw [val_from_eq]

/-- The length field of a `Vec` equals the length of its underlying list. -/
theorem len_eq_length {α : Type u} (v : alloc.vec.Vec α) :
    ((v.len : Nat)) = v.v.length := by
  rw [alloc.vec.Vec.len_val]

/-- When there is room, the full path lists the root value, then the path of the
right subtree, then the path of the left subtree. -/
theorem fullPath_node_eq (v : Std.I64) (l r : Tree) (h : AtMostOneChild (Tree.Node v l r)) :
    fullPath (Tree.Node v l r) = [v] ++ fullPath r ++ fullPath l := by
  rcases h with ⟨hlr, hl, hr⟩
  simp only [fullPath]
  rcases hlr with hl | hr
  · subst hl; simp [fullPath]
  · subst hr; by_cases hlNull : l = Tree.Null
    · subst hlNull; simp [fullPath]
    · simp only [hlNull, ite_false, fullPath, List.nil_append, List.cons_append]

/-- `push` succeeds when there is room. -/
theorem push_eq_ok (out : alloc.vec.Vec Std.I64) (v : Std.I64)
    (h : out.v.length + 1 ≤ Usize.max) :
    out.push v = Result.ok (alloc.vec.Vec.from (out.v.concat v)
      (by rw [List.length_concat]; omega)) := by
  conv_lhs => rw [alloc.vec.Vec.push]
  apply dif_pos
  have hb : (out.v.length + 1 ≤ Usize.max) := by simpa using h
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr (by simpa using hb)

/-- Adding `1` to a `Usize` in the monadic setting succeeds when there is room. -/
theorem hadd_one (d : Std.Usize) (hb : (d : Nat) + 1 ≤ Std.Usize.max) :
    ∃ z : Std.Usize, (d + 1#usize : Result Std.Usize) = Result.ok z ∧ ((z : Nat) = (d : Nat) + 1) := by
  have heq : (d + 1#usize : Result Std.Usize) = UScalar.add d (1#usize) := rfl
  rw [heq]
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  have hlt : (d : Nat) + (↑(1#usize) : Nat) < 2 ^ (Std.UScalarTy.Usize.numBits) := by
    have h1 : (↑(1#usize) : Nat) = 1 := rfl
    have hnb : (Std.UScalarTy.Usize.numBits) = System.Platform.numBits := rfl
    rw [h1, hnb]
    have hrp : UScalar.rMax Std.UScalarTy.Usize = 2 ^ System.Platform.numBits - 1 :=
      UScalar.rMax_eq_pow_numBits _
    have hmax : Std.Usize.max = UScalar.rMax Std.UScalarTy.Usize := by
      rw [UScalar.rMax_eq_max, UScalar.max_USize_eq]
    omega
  have hcb : UScalar.check_bounds Std.UScalarTy.Usize ((d : Nat) + (↑(1#usize) : Nat)) = true := by
    unfold UScalar.check_bounds
    simp only [decide_eq_true_eq]
    exact hlt
  rw [dif_pos hcb]
  refine ⟨UScalar.ofNatCore ((d : Nat) + (↑(1#usize) : Nat)) hlt, ?_, ?_⟩
  · show Result.ofOption (some _) _ = Result.ok _
    rfl
  · show (UScalar.ofNatCore ((d : Nat) + (↑(1#usize) : Nat)) hlt : Std.Usize).val = _
    rw [UScalar.ofNatCore_val_eq]
    rfl

/-- Characterisation of `collect_right` on "at most one child" trees: starting
from a buffer whose length equals the current depth, it returns the buffer
followed by the values along the unique root-to-leaf path. -/
theorem collect_right_eq_aux (n : Nat) :
    ∀ (t : Tree), AtMostOneChild t → nodeCount t = n →
      ∀ (d : Std.Usize) (out : alloc.vec.Vec Std.I64), out.len = d →
        out.v.length + nodeCount t ≤ Usize.max →
      ∃ w : alloc.vec.Vec Std.I64, collect_right t d out = Result.ok w ∧ w.v = out.v ++ fullPath t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t h hn d out hout hbound
    induction t using Tree.rec with
    | Null =>
      refine ⟨out, ?_, by simp [fullPath]⟩
      conv_lhs => rw [collect_right.eq_def]
    | Node v l r ihl ihr =>
      have hdi : d = out.len := hout.symm
      have hpush : out.v.length + 1 ≤ Usize.max := by
        have : 1 ≤ nodeCount (Tree.Node v l r) := by simp [nodeCount]
        omega
      rw [collect_right.eq_def]
      have hcond : d = out.len := hdi
      simp only [hcond, if_true] at *
      rw [push_eq_ok out v hpush]
      simp only [bind_ok]
      have hlen : ((out.len : Nat)) = out.v.length := len_eq_length out
      have hb1 : ((out.len : Nat)) + 1 ≤ Usize.max := by rw [hlen]; exact hpush
      obtain ⟨i1, hi1, hi1val⟩ := hadd_one out.len hb1
      have hconc_len : (out.v.concat v).length = out.v.length + 1 := List.length_concat
      set B := alloc.vec.Vec.from (out.v.concat v) (by rw [List.length_concat]; omega) with hBdef
      have hBv : B.v = out.v.concat v := val_from_eq _ _
      have hBl : ((B.len : Nat)) = out.v.length + 1 := by rw [len_from_eq, hconc_len]
      have hcount : nodeCount (Tree.Node v l r) = nodeCount l + nodeCount r + 1 := by
        simp [nodeCount]
      have hnl : nodeCount l < n := by omega
      have hnr : nodeCount r < n := by omega
      have hright_bound : B.v.length + nodeCount r ≤ Usize.max := by
        rw [hBv, hconc_len]
        omega
      obtain ⟨w2, hw2eq, hw2v⟩ := ih (nodeCount r) hnr r h.2.2 rfl i1 B
        (by apply UScalar.val_eq_imp_iff.mpr; rw [hBl, hi1val, hlen]) hright_bound
      have hBvlen : B.v.length = out.v.length + 1 := by rw [hBv, hconc_len]
      rcases h.1 with hl | hr
      · subst hl
        refine ⟨w2, ?_, ?_⟩
        · rw [hi1]
          simp only [bind_ok]
          rw [hw2eq]
          simp only [bind_ok]
          conv_lhs => rw [collect_right.eq_def]
        · rw [fullPath_node_eq v Tree.Null r h, hw2v, hBv]
          simp only [fullPath, List.concat_eq_append]
          simp [List.append_assoc]
      · subst hr
        have hw2len : w2.v.length = out.v.length + 1 := by
          rw [hw2v, hBv, List.length_append, fullPath_length Tree.Null trivial,
            hconc_len]
          simp [nodeCount]
        have hleft_bound' : w2.v.length + nodeCount l ≤ Usize.max := by
          rw [hw2len]; omega
        obtain ⟨w, hweq, hwv⟩ := ih (nodeCount l) hnl l h.2.1 rfl i1 w2
          (by apply UScalar.val_eq_imp_iff.mpr; rw [len_eq_length w2, hi1val, hlen, hw2len]) hleft_bound'
        refine ⟨w, ?_, ?_⟩
        · rw [hi1]
          simp only [bind_ok]
          rw [hw2eq]
          simp only [bind_ok]
          exact hweq
        · rw [fullPath_node_eq v l Tree.Null h, hwv, hw2v, hBv]
          simp only [fullPath, List.concat_eq_append]
          simp [List.append_assoc]

theorem collect_right_eq (t : Tree) (h : AtMostOneChild t) (d : Std.Usize)
    (out : alloc.vec.Vec Std.I64) (hout : out.len = d)
    (hbound : out.v.length + nodeCount t ≤ Usize.max) :
    ∃ w : alloc.vec.Vec Std.I64, collect_right t d out = Result.ok w ∧ w.v = out.v ++ fullPath t :=
  collect_right_eq_aux (nodeCount t) t h rfl d out hout hbound

end Spec10

  /-- Whenever right_side_view returns a result r, len(r) equals the number of nodes in root, and for every i with 0 ≤ i < len(r), r[i] is the value of the unique node at depth i in root. Thus r lists the values along the unique root-to-leaf path from top to bottom, and r is empty when root is Null.
    Preconditions: Every node in root has at most one non-Null child (so root is either Null or a single downward path); every node value is in [-100,100]; root has at most 100 nodes. -/
  theorem spec_10 (root : Tree)
      (hpath : AtMostOneChild root)
      (hbounded : AllValuesBounded root) (hcount : nodeCount root ≤ 100) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        r.val.length = nodeCount root ∧
        ∀ (i : Nat) (hi : i < r.val.length), UniqueNodeAt root i (r.val[i]'hi) := by
    intro r hr
    -- the empty starting buffer
    set out0 : alloc.vec.Vec Std.I64 := alloc.vec.Vec.new Std.I64 with hout0
    have hout0len : out0.len = (0#usize : Std.Usize) := rfl
    have hout0vlen : out0.v.length = 0 := rfl
    -- bound: nodeCount root ≤ Usize.max
    have hbound : out0.v.length + nodeCount root ≤ Usize.max := by
      rw [hout0vlen]
      have h100 : (100 : Nat) ≤ Std.Usize.max := by
        have hnb : (Std.UScalarTy.Usize.numBits) = System.Platform.numBits := rfl
        have hrp : UScalar.rMax Std.UScalarTy.Usize = 2 ^ System.Platform.numBits - 1 :=
          UScalar.rMax_eq_pow_numBits _
        have hmax : Std.Usize.max = UScalar.rMax Std.UScalarTy.Usize := by
          rw [UScalar.rMax_eq_max, UScalar.max_USize_eq]
        have hle : (32 : Nat) ≤ System.Platform.numBits := System.Platform.le_numBits
        have : (100 : Nat) ≤ 2 ^ System.Platform.numBits - 1 := by
          have : (2 : Nat) ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hle
          omega
        omega
      omega
    obtain ⟨w, hweq, hwv⟩ := Spec10.collect_right_eq root hpath 0#usize out0 hout0len hbound
    -- right_side_view root reduces to collect_right root 0 out0
    have hr' : collect_right root 0#usize out0 = ok r := hr
    have hrw : r = w := by
      have hrw0 : (ok r : Result (alloc.vec.Vec Std.I64)) = ok w := by rw [← hr', hweq]
      exact Result.ok.injEq ▸ hrw0
    subst hrw
    -- the underlying list of r is fullPath root
    have hout0vnil : out0.v = [] := rfl
    have hrv : r.v = Spec10.fullPath root := by
      rw [hwv, hout0vnil]
      simp
    have hlen : (Spec10.fullPath root).length = nodeCount root :=
      Spec10.fullPath_length root hpath
    constructor
    · -- length
      change r.v.length = nodeCount root
      have : r.v.length = (Spec10.fullPath root).length := by rw [hrv]
      rw [this, hlen]
    · -- per-index uniqueness
      intro i hi
      have hrvlen : r.v.length = (Spec10.fullPath root).length := by rw [hrv]
      have hi' : i < r.v.length := hi
      have hilt : i < (Spec10.fullPath root).length := by rw [← hrvlen]; exact hi'
      have hval : r.val[i]'hi = (Spec10.fullPath root)[i]'hilt := by
        have heq : r.val[i]'hi = r.v[i]'hi := rfl
        rw [heq]
        exact List.getElem_of_eq hrv hi'
      rw [hval]
      exact Spec10.uniqueNodeAt_fullPath root hpath i hilt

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

  /-- Let h be the height of the nonempty perfect tree root. Whenever right_side_view returns a result r, len(r) = h+1, and for every d with 0 ≤ d ≤ h, r[d] is the value of the node reached from the root by taking the right child exactly d times.
    Preconditions: root is a nonempty perfect binary tree of height h for some h ≥ 0: root is not Null, every node at depth < h has two non-Null children, every node at depth h is a leaf, and there are no nodes at depth > h. Every node value is in [-100,100], and root has at most 100 nodes. -/
  theorem spec_12 (root : Tree) (h : Nat)
      (hperfect : Perfect root h)
      (hbounded : AllValuesBounded root) (hcount : nodeCount root ≤ 100) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        r.val.length = h + 1 ∧
        ∀ (d : Nat) (hd : d ≤ h), valueOnRightSpine root d = r.val[d]? := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (root : Tree) (h : Nat)
        (hperfect : Perfect root h)
        (hbounded : AllValuesBounded root) (hcount : nodeCount root ≤ 100), ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
          r.val.length = h + 1 ∧
          ∀ (d : Nat) (hd : d ≤ h), valueOnRightSpine root d = r.val[d]?) := by
    sorry

  end AegisSpec.RightSideView
