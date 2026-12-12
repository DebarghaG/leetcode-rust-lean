import Aegis.RightSideView.Code.Funs

/-
Proof of `spec_2` (binary-tree-right-side-view).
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

  -- A general eliminator for the Aeneas `Result` monad: a WP-spec on a
  -- computation guarantees it terminates with `ok` of some value satisfying `p`.
  theorem spec_gives_ok {α : Type} (m : Result α) (p : α → Prop)
      (h : Aeneas.Std.WP.spec (α := α) m p) : ∃ v, p v ∧ m = ok v := by
    cases m with
    | ret v => exact ⟨v, (Aeneas.Std.WP.spec_ok (p := p) v).1 h, rfl⟩
    | div => exact absurd (Aeneas.Std.WP.spec_div.1 h) (by simp)
    | vis e k => exact absurd (Aeneas.Std.WP.spec_vis e k |>.1 h) (by simp)

  -- The value of the `Usize` literal `1` is `1`.
  theorem usize_one_val : (1#usize : Std.Usize).val = 1 := by
    rfl

  -- Adding one to a `Usize` whose value plus one is at most `Usize.max`
  -- succeeds without overflow.
  theorem usize_add_one_ok (d : Std.Usize)
      (h : d.val + 1 ≤ Aeneas.Std.Usize.max) :
      ∃ w : Std.Usize, (d + 1#usize : Result Std.Usize) = ok w ∧ w.val = d.val + 1 := by
    have hle : d.val + (1#usize : Std.Usize).val ≤ UScalar.max (UScalarTy.Usize) := by
      rw [usize_one_val, UScalar.max_USize_eq]
      exact h
    have hspec := UScalar.add_spec (x := d) (y := (1#usize : Std.Usize)) hle
    obtain ⟨w, hw, hweq⟩ := spec_gives_ok (d + 1#usize : Result Std.Usize)
      (fun z => (z.val : Nat) = (d.val : Nat) + (1#usize : Std.Usize).val) hspec
    refine ⟨w, hweq, ?_⟩
    simpa using hw

  open Aegis.RightSideView in
  -- The conditional push performed at each node succeeds as long as the
  -- vector is not already at the maximum size, and grows the length by at most
  -- one.
  theorem condPush_ok {depth : Std.Usize} (out : alloc.vec.Vec Std.I64)
      (value : Std.I64) (h : out.length + 1 ≤ Aeneas.Std.Usize.max) :
      ∃ out1 : alloc.vec.Vec Std.I64,
        (if depth = out.len
          then alloc.vec.Vec.push out value
          else ok out) = ok out1 ∧ out1.length ≤ out.length + 1 := by
    have hlen : out.length = List.length (Aeneas.Std.alloc.vec.Vec.val (α := Std.I64) out) := rfl
    have hlt : List.length (Aeneas.Std.alloc.vec.Vec.val (α := Std.I64) out)
        < Aeneas.Std.Usize.max := by rw [← hlen]; omega
    by_cases hcase : depth = out.len
    · have hspec := Aeneas.Std.alloc.vec.Vec.push_spec out value hlt
      obtain ⟨w, hw, hweq⟩ := spec_gives_ok
        (alloc.vec.Vec.push out value)
        (fun w1 => w1.val = out.val ++ [value]) hspec
      refine ⟨w, ?_, ?_⟩
      · rw [if_pos hcase]; exact hweq
      · have hwlen : w.length = List.length (Aeneas.Std.alloc.vec.Vec.val (α := Std.I64) w) := rfl
        have houtlen : out.length = List.length (Aeneas.Std.alloc.vec.Vec.val (α := Std.I64) out) := rfl
        rw [hwlen, houtlen, hw]
        simp
    · refine ⟨out, by rw [if_neg hcase], ?_⟩
      simp

  open Aegis.RightSideView in
  theorem collect_right_ok (N : ℕ) :
      ∀ (t : Tree) (depth : Std.Usize) (out : alloc.vec.Vec Std.I64),
        depth.val + nodeCount t ≤ Aeneas.Std.Usize.max →
        depth.val + nodeCount t ≤ N → out.length + nodeCount t ≤ N →
        out.length + nodeCount t ≤ Aeneas.Std.Usize.max →
        ∃ r : alloc.vec.Vec Std.I64,
          collect_right t depth out = ok r ∧ r.length ≤ out.length + nodeCount t := by
    intro t
    induction t with
    | Null =>
      intro depth out _ _ _ _
      refine ⟨out, ?_, ?_⟩
      · rw [collect_right]
      · simp [nodeCount]
    | Node value left right ihl ihr =>
      intro depth out hmax hdepth hout houtmax
      simp only [nodeCount] at hmax hdepth hout houtmax
      rw [collect_right.eq_def]
      dsimp only
      -- Step 1: conditional push
      obtain ⟨out1, hout1eq, hout1len⟩ := condPush_ok (depth := depth) out value
        (by omega)
      -- reduce the first bind
      rw [hout1eq]
      -- Step 2: depth increment
      have hdepthb : depth.val + 1 ≤ Aeneas.Std.Usize.max :=
        le_trans (by omega) hmax
      obtain ⟨i1, hi1eq, hi1val⟩ := usize_add_one_ok depth hdepthb
      rw [hi1eq]
      have hi1v : i1.val = depth.val + 1 := hi1val
      -- max-bounds for the two children (omega treats `nodeCount _` as atoms)
      have hmr : i1.val + nodeCount right ≤ Aeneas.Std.Usize.max := by omega
      have hml : i1.val + nodeCount left ≤ Aeneas.Std.Usize.max := by omega
      have hr1 : i1.val + nodeCount right ≤ N := by omega
      have hr2 : out1.length + nodeCount right ≤ N := by omega
      have hl1 : i1.val + nodeCount left ≤ N := by omega
      -- max-bounds on the vector for the two children
      have hmr2 : out1.length + nodeCount right ≤ Aeneas.Std.Usize.max := by omega
      -- Step 3: recurse on right subtree
      obtain ⟨out2, hout2eq, hout2len⟩ := ihr i1 out1 hmr hr1 hr2 hmr2
      have hl2 : out2.length + nodeCount left ≤ N := by omega
      have hl2m : out2.length + nodeCount left ≤ Aeneas.Std.Usize.max := by omega
      have key :
          (do let out1 ← ok out1; let i1 ← ok i1;
              let out2 ← collect_right right i1 out1;
              collect_right left i1 out2) = collect_right left i1 out2 := by
        simp only [hout2eq, Aeneas.Std.bind_ok]
      rw [key]
      -- Step 4: recurse on left subtree
      obtain ⟨r, hreq, hrlen⟩ := ihl i1 out2 hml hl1 hl2 hl2m
      refine ⟨r, hreq, ?_⟩
      show r.length ≤ out.length + nodeCount (Tree.Node value left right)
      simp only [nodeCount]; omega

  /-- For every root satisfying the preconditions, right_side_view returns a result r and does not fail (no panic, out-of-bounds access, or arithmetic overflow).
    Preconditions: root is a Tree with at most 100 Node constructors, and every node value v satisfies -100 ≤ v ≤ 100. -/
  theorem spec_2 (root : Tree)
      (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root) :
      ∃ r : alloc.vec.Vec Std.I64, right_side_view root = ok r := by
    have hbig : (100 : Nat) ≤ Aeneas.Std.Usize.max := by
      have hpow : Aeneas.Std.Usize.max + 1 = 2 ^ System.Platform.numBits :=
        Aeneas.Std.Usize.max_succ_eq_pow
      have h8 : (8 : Nat) ≤ System.Platform.numBits := System.Platform.eight_le_numBits
      have h2 : (2:Nat)^8 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h8
      omega
    have hncmax : nodeCount root ≤ Aeneas.Std.Usize.max := le_trans hcount hbig
    have hnc100 : nodeCount root ≤ 100 := hcount
    have hzero : (0#usize : Std.Usize).val = 0 := rfl
    have hnewzero : (alloc.vec.Vec.new Std.I64).length = 0 := rfl
    obtain ⟨r, hr, _⟩ := collect_right_ok 100 root (0#usize) (alloc.vec.Vec.new Std.I64)
      (by simp [hzero, hncmax]) (by simp [hzero, hnc100]) (by simp [hnewzero, hnc100])
      (by simp [hnewzero, hncmax])
    exact ⟨r, hr⟩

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
