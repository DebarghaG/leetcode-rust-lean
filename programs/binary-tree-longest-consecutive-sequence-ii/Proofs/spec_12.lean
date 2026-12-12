import Aegis.LongestConsecutive.Code.Funs

/-
Proof of `spec_12` (binary-tree-longest-consecutive-sequence-ii).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.LongestConsecutive.longest_consecutive`

LeetCode problem `binary-tree-longest-consecutive-sequence-ii`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.LongestConsecutive

  open Aegis.LongestConsecutive

  def nodeValue : Tree → Int
    | Tree.Null => 0
    | Tree.Node v _ _ => v.val

  def nodeCount : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => nodeCount l + nodeCount r + 1

  def Occurs (u : Tree) : Tree → Prop
    | Tree.Null => False
    | Tree.Node v l r => u = Tree.Node v l r ∨ Occurs u l ∨ Occurs u r

  def singletonNode : Tree → List Tree
    | Tree.Null => []
    | t@(Tree.Node _ _ _) => [t]

  def childNodes : Tree → List Tree
    | Tree.Null => []
    | Tree.Node _ l r => singletonNode l ++ singletonNode r

  def ParentOf (p c : Tree) : Prop := c ∈ childNodes p

  def Adjacent (u w : Tree) : Prop := ParentOf u w ∨ ParentOf w u

  def ChainRel {α : Type} (R : α → α → Prop) : List α → Prop
    | [] => True
    | [_] => True
    | u :: w :: rest => R u w ∧ ChainRel R (w :: rest)

  def IsConsecPath (root : Tree) (vs : List Tree) : Prop :=
    vs ≠ [] ∧
      (∀ v ∈ vs, Occurs v root) ∧
      vs.Nodup ∧
      ∃ s : Int,
        (s = 1 ∨ s = -1) ∧
          ChainRel (fun u w => Adjacent u w ∧ nodeValue w = nodeValue u + s) vs

  noncomputable def maxConsecPathLen (root : Tree) : Nat :=
    by
    classical
    exact
      (List.range (nodeCount root + 1)).foldr
        (fun k acc =>
          if ∃ vs : List Tree, IsConsecPath root vs ∧ vs.length = k then Nat.max k acc else acc)
        0

  def mirror : Tree → Tree
    | Tree.Null => Tree.Null
    | Tree.Node v l r => Tree.Node v (mirror r) (mirror l)

  def i64OfInt (n : Int) : Std.I64 := ⟨BitVec.ofInt 64 n⟩

  def addToValues (c : Int) : Tree → Tree
    | Tree.Null => Tree.Null
    | Tree.Node v l r => Tree.Node (i64OfInt (v.val + c)) (addToValues c l) (addToValues c r)

  def StepInt (x y : Int) : Prop := y = x + 1 ∨ y = x - 1

  def spineValues : Tree → List Int
    | Tree.Null => []
    | Tree.Node v Tree.Null Tree.Null => [v.val]
    | Tree.Node v Tree.Null (Tree.Node w l r) => v.val :: spineValues (Tree.Node w l r)
    | Tree.Node v (Tree.Node w l r) _ => v.val :: spineValues (Tree.Node w l r)

  def IsRun (a : List Int) (i j : Nat) : Prop :=
    i ≤ j ∧
      j < a.length ∧
        ∃ s : Int, (s = 1 ∨ s = -1) ∧ ChainRel (fun x y => y = x + s) ((a.drop i).take (j + 1 - i))

  noncomputable def maxRunLen (a : List Int) : Nat :=
    by
    classical
    exact
      ((List.range a.length).flatMap
          (fun i => (List.range a.length).map (fun j => (i, j)))).foldr
        (fun p acc => if IsRun a p.1 p.2 then Nat.max (p.2 - p.1 + 1) acc else acc)
        0

  /-- Whenever longest_consecutive(root) returns a result r, r is exactly the following maximum. Consider every finite sequence (v0, ..., v_{k-1}) with k >= 1 of distinct nodes of root such that (a) for each i with 0 <= i < k-1, either v_i is the parent of v_{i+1} or v_{i+1} is the parent of v_i; and (b) there exists s in {1, -1} such that for every i with 0 <= i < k-1, value(v_{i+1}) = value(v_i) + s. For such a sequence let its length be k. Then r is the maximum length among all such sequences in root.
    Preconditions: root is a Tree with at least one node and at most 30000 nodes, and every node value v satisfies -30000 <= v <= 30000. -/
  theorem spec_1 (root : Tree)
      (hpos : 1 ≤ nodeCount root)
      (hsize : nodeCount root ≤ 30000)
      (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000) :
      ∀ r : Std.I64,
        longest_consecutive root = ok r → r.val = (maxConsecPathLen root : Int) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (root : Tree)
        (hpos : 1 ≤ nodeCount root)
        (hsize : nodeCount root ≤ 30000)
        (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000), ∀ r : Std.I64,
          longest_consecutive root = ok r → r.val = (maxConsecPathLen root : Int)) := by
    sorry

  /-- For every root satisfying the preconditions, longest_consecutive(root) returns a result r (it does not fail, panic, or overflow).
    Preconditions: root is a Tree with at least one node and at most 30000 nodes, and every node value v satisfies -30000 <= v <= 30000. -/
  theorem spec_2 (root : Tree)
      (hpos : 1 ≤ nodeCount root)
      (hsize : nodeCount root ≤ 30000)
      (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000) :
      ∃ r : Std.I64, longest_consecutive root = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (root : Tree)
        (hpos : 1 ≤ nodeCount root)
        (hsize : nodeCount root ≤ 30000)
        (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000), ∃ r : Std.I64, longest_consecutive root = ok r) := by
    sorry

  /-- Whenever longest_consecutive(root) returns a result r, 1 <= r <= n, where n is the number of nodes of root.
    Preconditions: root is a Tree with at least one node and at most 30000 nodes, and every node value v satisfies -30000 <= v <= 30000. -/
  theorem spec_3 (root : Tree)
      (hpos : 1 ≤ nodeCount root)
      (hsize : nodeCount root ≤ 30000)
      (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000) :
      ∀ r : Std.I64,
        longest_consecutive root = ok r → 1 ≤ r.val ∧ r.val ≤ (nodeCount root : Int) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (root : Tree)
        (hpos : 1 ≤ nodeCount root)
        (hsize : nodeCount root ≤ 30000)
        (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000), ∀ r : Std.I64,
          longest_consecutive root = ok r → 1 ≤ r.val ∧ r.val ≤ (nodeCount root : Int)) := by
    sorry

  /-- Whenever longest_consecutive(root) returns a result r, there exists a consecutive path in root, meaning a sequence of distinct nodes along parent-child edges in which all consecutive value differences equal the same sign 1 or -1, having exactly r nodes.
    Preconditions: root is a Tree with at least one node and at most 30000 nodes, and every node value v satisfies -30000 <= v <= 30000. -/
  theorem spec_4 (root : Tree)
      (hpos : 1 ≤ nodeCount root)
      (hsize : nodeCount root ≤ 30000)
      (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000) :
      ∀ r : Std.I64,
        longest_consecutive root = ok r →
          ∃ vs : List Tree, IsConsecPath root vs ∧ (vs.length : Int) = r.val := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (root : Tree)
        (hpos : 1 ≤ nodeCount root)
        (hsize : nodeCount root ≤ 30000)
        (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000), ∀ r : Std.I64,
          longest_consecutive root = ok r →
            ∃ vs : List Tree, IsConsecPath root vs ∧ (vs.length : Int) = r.val) := by
    sorry

  /-- Whenever longest_consecutive(root) returns a result r, every consecutive path in root, meaning every sequence of distinct nodes along parent-child edges in which all consecutive value differences equal the same sign 1 or -1, has at most r nodes.
    Preconditions: root is a Tree with at least one node and at most 30000 nodes, and every node value v satisfies -30000 <= v <= 30000. -/
  theorem spec_5 (root : Tree)
      (hpos : 1 ≤ nodeCount root)
      (hsize : nodeCount root ≤ 30000)
      (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000) :
      ∀ r : Std.I64,
        longest_consecutive root = ok r →
          ∀ vs : List Tree, IsConsecPath root vs → (vs.length : Int) ≤ r.val := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (root : Tree)
        (hpos : 1 ≤ nodeCount root)
        (hsize : nodeCount root ≤ 30000)
        (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000), ∀ r : Std.I64,
          longest_consecutive root = ok r →
            ∀ vs : List Tree, IsConsecPath root vs → (vs.length : Int) ≤ r.val) := by
    sorry

  /-- Whenever longest_consecutive(root) returns a result r, r = 1.
    Preconditions: root = Node(v, Null, Null) for some integer v with -30000 <= v <= 30000. -/
  theorem spec_6 (v : Std.I64)
      (hv : -30000 ≤ v.val ∧ v.val ≤ 30000) :
      ∀ r : Std.I64,
        longest_consecutive (Tree.Node v Tree.Null Tree.Null) = ok r → r.val = 1 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (v : Std.I64)
        (hv : -30000 ≤ v.val ∧ v.val ≤ 30000), ∀ r : Std.I64,
          longest_consecutive (Tree.Node v Tree.Null Tree.Null) = ok r → r.val = 1) := by
    sorry

  /-- Whenever longest_consecutive(root) returns a result r, r = 2.
    Preconditions: root has exactly two nodes; thus it is either Node(v, Node(w, Null, Null), Null) or Node(v, Null, Node(w, Null, Null)) for integers v and w, with -30000 <= v <= 30000, -30000 <= w <= 30000, and |v - w| = 1. -/
  theorem spec_7 (v w : Std.I64)
      (hv : -30000 ≤ v.val ∧ v.val ≤ 30000)
      (hw : -30000 ≤ w.val ∧ w.val ≤ 30000)
      (hdiff : StepInt v.val w.val) :
      (∀ r : Std.I64,
          longest_consecutive (Tree.Node v (Tree.Node w Tree.Null Tree.Null) Tree.Null) = ok r →
            r.val = 2) ∧
        ∀ r : Std.I64,
          longest_consecutive (Tree.Node v Tree.Null (Tree.Node w Tree.Null Tree.Null)) = ok r →
            r.val = 2 := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (v w : Std.I64)
        (hv : -30000 ≤ v.val ∧ v.val ≤ 30000)
        (hw : -30000 ≤ w.val ∧ w.val ≤ 30000)
        (hdiff : StepInt v.val w.val), (∀ r : Std.I64,
            longest_consecutive (Tree.Node v (Tree.Node w Tree.Null Tree.Null) Tree.Null) = ok r →
              r.val = 2) ∧
          ∀ r : Std.I64,
            longest_consecutive (Tree.Node v Tree.Null (Tree.Node w Tree.Null Tree.Null)) = ok r →
              r.val = 2) := by
    sorry

  /-- Whenever longest_consecutive(root) returns a result r, r = 3.
    Preconditions: root has exactly three nodes and consists of a root node with value v and two leaf children whose values are v - 1 and v + 1, one on the left and one on the right in either order, with -30000 <= v - 1 < v + 1 <= 30000. -/
  theorem spec_8 (v : Std.I64)
      (hlo : -30000 ≤ v.val - 1)
      (hhi : v.val + 1 ≤ 30000) :
      (∀ r : Std.I64,
          longest_consecutive
              (Tree.Node v
                (Tree.Node (i64OfInt (v.val - 1)) Tree.Null Tree.Null)
                (Tree.Node (i64OfInt (v.val + 1)) Tree.Null Tree.Null)) =
            ok r →
            r.val = 3) ∧
        ∀ r : Std.I64,
          longest_consecutive
              (Tree.Node v
                (Tree.Node (i64OfInt (v.val + 1)) Tree.Null Tree.Null)
                (Tree.Node (i64OfInt (v.val - 1)) Tree.Null Tree.Null)) =
            ok r →
            r.val = 3 := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (v : Std.I64)
        (hlo : -30000 ≤ v.val - 1)
        (hhi : v.val + 1 ≤ 30000), (∀ r : Std.I64,
            longest_consecutive
                (Tree.Node v
                  (Tree.Node (i64OfInt (v.val - 1)) Tree.Null Tree.Null)
                  (Tree.Node (i64OfInt (v.val + 1)) Tree.Null Tree.Null)) =
              ok r →
              r.val = 3) ∧
          ∀ r : Std.I64,
            longest_consecutive
                (Tree.Node v
                  (Tree.Node (i64OfInt (v.val + 1)) Tree.Null Tree.Null)
                  (Tree.Node (i64OfInt (v.val - 1)) Tree.Null Tree.Null)) =
              ok r →
              r.val = 3) := by
    sorry

  /-- Whenever longest_consecutive(root) returns a result r, r >= 2.
    Preconditions: root is a Tree with at least one node and at most 30000 nodes, every node value v satisfies -30000 <= v <= 30000, and there exists a node u of root with a child c such that |value(u) - value(c)| = 1. -/
  theorem spec_9 (root : Tree)
      (hpos : 1 ≤ nodeCount root)
      (hsize : nodeCount root ≤ 30000)
      (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000)
      (hedge : ∃ u c : Tree, Occurs u root ∧ ParentOf u c ∧ StepInt (nodeValue u) (nodeValue c)) :
      ∀ r : Std.I64, longest_consecutive root = ok r → 2 ≤ r.val := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (root : Tree)
        (hpos : 1 ≤ nodeCount root)
        (hsize : nodeCount root ≤ 30000)
        (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000)
        (hedge : ∃ u c : Tree, Occurs u root ∧ ParentOf u c ∧ StepInt (nodeValue u) (nodeValue c)), ∀ r : Std.I64, longest_consecutive root = ok r → 2 ≤ r.val) := by
    sorry

  /-- For every node u of root, let T_u be the subtree of root consisting of u and all descendants of u, with the same left/right child structure and node values. Whenever longest_consecutive(root) returns a result r and longest_consecutive(T_u) returns a result r_u, we have r_u <= r.
    Preconditions: root is a Tree with at least one node and at most 30000 nodes, and every node value v satisfies -30000 <= v <= 30000. -/
  theorem spec_10 (root : Tree)
      (hpos : 1 ≤ nodeCount root)
      (hsize : nodeCount root ≤ 30000)
      (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000) :
      ∀ u : Tree,
        Occurs u root →
          ∀ r ru : Std.I64,
            longest_consecutive root = ok r →
              longest_consecutive u = ok ru → ru.val ≤ r.val := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (root : Tree)
        (hpos : 1 ≤ nodeCount root)
        (hsize : nodeCount root ≤ 30000)
        (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000), ∀ u : Tree,
          Occurs u root →
            ∀ r ru : Std.I64,
              longest_consecutive root = ok r →
                longest_consecutive u = ok ru → ru.val ≤ r.val) := by
    sorry

  /-- Let mirror(root) be the tree obtained from root by recursively swapping the left and right child of every node. Whenever longest_consecutive(root) returns a result r, longest_consecutive(mirror(root)) also returns the same result r; conversely, whenever longest_consecutive(mirror(root)) returns r, longest_consecutive(root) returns r.
    Preconditions: root is a Tree with at least one node and at most 30000 nodes, and every node value v satisfies -30000 <= v <= 30000. -/
  theorem spec_11 (root : Tree)
      (hpos : 1 ≤ nodeCount root)
      (hsize : nodeCount root ≤ 30000)
      (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000) :
      (∀ r : Std.I64,
          longest_consecutive root = ok r → longest_consecutive (mirror root) = ok r) ∧
        ∀ r : Std.I64,
          longest_consecutive (mirror root) = ok r → longest_consecutive root = ok r := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (root : Tree)
        (hpos : 1 ≤ nodeCount root)
        (hsize : nodeCount root ≤ 30000)
        (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000), (∀ r : Std.I64,
            longest_consecutive root = ok r → longest_consecutive (mirror root) = ok r) ∧
          ∀ r : Std.I64,
            longest_consecutive (mirror root) = ok r → longest_consecutive root = ok r) := by
    sorry

  private def IR (x : Int) : Prop := -2^(64-1) ≤ x ∧ x < 2^(64-1)

  private lemma val_i64OfInt (x : Int) (h : IR x) : (i64OfInt x).val = x := by
    unfold i64OfInt Aeneas.Std.IScalar.val
    have hbv : (⟨BitVec.ofInt 64 x⟩ : IScalar IScalarTy.I64).bv = BitVec.ofInt 64 x := rfl
    rw [hbv, BitVec.toInt_ofInt_eq_self (by norm_num) h.1 h.2]

  private lemma tryMk_in_range (x : Int) (h : IR x) :
      (Aeneas.Std.IScalar.tryMk IScalarTy.I64 x)
        = ok (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) x h) := by
    unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 x = true := by
      unfold Aeneas.Std.IScalar.check_bounds
      norm_num [IR] at h ⊢
      omega
    rw [dif_pos hb]
    rfl

  private lemma ofIntCore_eq_i64OfInt (z : Int) (h : IR z) :
      Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) z h = i64OfInt z := by rfl

  private lemma beq_i64OfInt (x y : Int) (hx : IR x) (hy : IR y) :
      (BEq.beq (i64OfInt x) (i64OfInt y) = true) ↔ (x = y) := by
    show decide ((i64OfInt x).bv = (i64OfInt y).bv) = true ↔ (x = y)
    unfold i64OfInt
    rw [decide_eq_true_eq, ← BitVec.toInt_inj,
      BitVec.toInt_ofInt_eq_self (by norm_num) hx.1 hx.2,
      BitVec.toInt_ofInt_eq_self (by norm_num) hy.1 hy.2]

  private lemma i64OfInt_inj (x y : Int) (hx : IR x) (hy : IR y) :
      (i64OfInt x = i64OfInt y) ↔ (x = y) := by
    constructor
    · intro h
      have : (i64OfInt x).bv = (i64OfInt y).bv := by rw [h]
      rw [show (i64OfInt x).bv = BitVec.ofInt 64 x from rfl,
          show (i64OfInt y).bv = BitVec.ofInt 64 y from rfl,
          ← BitVec.toInt_inj,
          BitVec.toInt_ofInt_eq_self (by norm_num) hx.1 hx.2,
          BitVec.toInt_ofInt_eq_self (by norm_num) hy.1 hy.2] at this
      exact this
    · intro h; rw [h]

  private lemma add_i64OfInt (x y : Int) (hx : IR x) (hy : IR y) (hxy : IR (x + y)) :
      (i64OfInt x + i64OfInt y : Result (Std.I64)) = ok (i64OfInt (x + y)) := by
    show Aeneas.Std.IScalar.add (i64OfInt x) (i64OfInt y) = ok (i64OfInt (x + y))
    unfold Aeneas.Std.IScalar.add
    show Aeneas.Std.IScalar.tryMk IScalarTy.I64 ((i64OfInt x).val + (i64OfInt y).val)
        = ok (i64OfInt (x + y))
    rw [val_i64OfInt x hx, val_i64OfInt y hy]
    rw [tryMk_in_range (x + y) hxy, ofIntCore_eq_i64OfInt (x + y) hxy]

  private lemma sub_i64OfInt (x y : Int) (hx : IR x) (hy : IR y) (hxy : IR (x - y)) :
      (i64OfInt x - i64OfInt y : Result (Std.I64)) = ok (i64OfInt (x - y)) := by
    show Aeneas.Std.IScalar.sub (i64OfInt x) (i64OfInt y) = ok (i64OfInt (x - y))
    show Aeneas.Std.IScalar.tryMk IScalarTy.I64 ((i64OfInt x).val - (i64OfInt y).val)
        = ok (i64OfInt (x - y))
    rw [val_i64OfInt x hx, val_i64OfInt y hy]
    rw [tryMk_in_range (x - y) hxy, ofIntCore_eq_i64OfInt (x - y) hxy]

  private lemma add_one_val_int (a : Int) (ha : IR a) (h2 : IR (a + 1)) :
      ((i64OfInt a + 1#i64 : Result (Std.I64))) = ok (i64OfInt (a + 1)) := by
    have h1 : IR (1 : Int) := ⟨by norm_num, by norm_num⟩
    exact add_i64OfInt a 1 ha h1 h2

  private lemma add_neg_one_val_int (a : Int) (ha : IR a) (h2 : IR (a - 1)) :
      ((i64OfInt a - 1#i64 : Result (Std.I64))) = ok (i64OfInt (a - 1)) := by
    have h1 : IR (1 : Int) := ⟨by norm_num, by norm_num⟩
    have key := sub_i64OfInt a 1 ha h1 h2
    have he1 : i64OfInt (1 : Int) = 1#i64 := by decide
    rw [he1] at key
    exact key

  private lemma i64OfInt_val_self (v : Std.I64) : i64OfInt v.val = v := by
    apply I64.bv_eq_imp_eq_iff.mpr
    show BitVec.ofInt 64 v.val = v.bv
    exact BitVec.ofInt_toInt

  private lemma add_one_val_i64 (v : Std.I64) (hv : IR v.val) (h : IR (v.val + 1)) :
      (v + 1#i64 : Result (Std.I64)) = ok (i64OfInt (v.val + 1)) := by
    conv_lhs => rw [show v = i64OfInt v.val from (i64OfInt_val_self v).symm]
    exact add_one_val_int v.val hv h

  private lemma add_neg_one_val_i64 (v : Std.I64) (hv : IR v.val) (h : IR (v.val - 1)) :
      (v - 1#i64 : Result (Std.I64)) = ok (i64OfInt (v.val - 1)) := by
    conv_lhs => rw [show v = i64OfInt v.val from (i64OfInt_val_self v).symm]
    exact add_neg_one_val_int v.val hv h

  -- structural simp lemmas for addToValues
  private lemma is_null_addToValues (c : Int) (t : Tree) :
      is_null (addToValues c t) = is_null t := by
    cases t <;> rfl

  private lemma node_val_addToValues_null (c : Int) :
      node_val (addToValues c Tree.Null) = ok (0#i64) := rfl

  private lemma node_val_addToValues_node (c : Int) (w : Std.I64) (ll lr : Tree) :
      node_val (addToValues c (Tree.Node w ll lr)) = ok (i64OfInt (w.val + c)) := rfl

  private lemma occurs_self_node (v : Std.I64) (l r : Tree) :
      Occurs (Tree.Node v l r) (Tree.Node v l r) := Or.inl rfl

  private lemma cond_add_self (a b c : Int) : (a + c = b + c + 1) ↔ (a = b + 1) := by omega

  private lemma cond_sub_self (a b c : Int) : (a + c = b + c - 1) ↔ (a = b - 1) := by omega

  private lemma val_eq_i64OfInt_iff (w : Std.I64) (x : Int) (hx : IR x) :
      (w = i64OfInt x) ↔ (w.val = x) := by
    constructor
    · intro h; rw [h]; exact val_i64OfInt x hx
    · intro h; rw [← i64OfInt_val_self w, h]

  private lemma dfs_addToValues (c : Int) : ∀ t : Tree,
      (∀ w : Tree, Occurs w t →
        (-30000 ≤ (nodeValue w) + c ∧ (nodeValue w) + c ≤ 30000)) →
      (∀ w : Tree, Occurs w t →
        (-30000 ≤ (nodeValue w) ∧ (nodeValue w) ≤ 30000)) →
      dfs (addToValues c t) = dfs t := by
    intro t
    induction t with
    | Null => intro _ _; rfl
    | Node v l r ihl ihr =>
      intro hbound horig
      show dfs (Tree.Node (i64OfInt (v.val + c)) (addToValues c l) (addToValues c r))
          = dfs (Tree.Node v l r)
      unfold dfs
      -- value bounds
      have hvorig : -30000 ≤ v.val ∧ v.val ≤ 30000 := by
        have := horig (Tree.Node v l r) (by left; rfl)
        simpa only [nodeValue] using this
      have hvR : IR (v.val + c) := by
        have := hbound (Tree.Node v l r) (by left; rfl)
        simp only [nodeValue] at this; norm_num [IR]; omega
      have hv0 : IR v.val := by norm_num [IR]; omega
      -- restricted hypotheses for children
      have ihl' : dfs (addToValues c l) = dfs l := by
        apply ihl
        · intro w hw; exact hbound w (Or.inr (Or.inl hw))
        · intro w hw; exact horig w (Or.inr (Or.inl hw))
      have ihr' : dfs (addToValues c r) = dfs r := by
        apply ihr
        · intro w hw; exact hbound w (Or.inr (Or.inr hw))
        · intro w hw; exact horig w (Or.inr (Or.inr hw))
      have hvc1 : IR (v.val + c + 1) := by
        have := hbound (Tree.Node v l r) (by left; rfl)
        simp only [nodeValue] at this; norm_num [IR]; omega
      have hvcn1 : IR (v.val + c - 1) := by
        have := hbound (Tree.Node v l r) (by left; rfl)
        simp only [nodeValue] at this; norm_num [IR]; omega
      have hv1 : IR (v.val + 1) := by norm_num [IR]; omega
      have hvn1 : IR (v.val - 1) := by norm_num [IR]; omega
      -- rewrite the root arithmetic on both sides
      rw [show (i64OfInt (v.val + c) + 1#i64 : Result Std.I64)
            = ok (i64OfInt (v.val + c + 1)) from add_one_val_int (v.val + c) hvR hvc1,
          show (i64OfInt (v.val + c) - 1#i64 : Result Std.I64)
            = ok (i64OfInt (v.val + c - 1)) from add_neg_one_val_int (v.val + c) hvR hvcn1,
          show (v + 1#i64 : Result Std.I64)
            = ok (i64OfInt (v.val + 1)) from add_one_val_i64 v hv0 hv1,
          show (v - 1#i64 : Result Std.I64)
            = ok (i64OfInt (v.val - 1)) from add_neg_one_val_i64 v hv0 hvn1]
      simp only [bind_ok]
      rcases l with _ | ⟨w, ll, lr⟩ <;> rcases r with _ | ⟨u, rl, rr⟩ <;>
        simp only [is_null_addToValues, node_val_addToValues_null,
          node_val_addToValues_node, ihl', ihr']
      · -- Null.Null
        simp only [bind_ok, is_null, node_val, dfs, cond_true, if_true]
      · -- Null.Node
        · have huval : -30000 ≤ u.val ∧ u.val ≤ 30000 := by
            have := horig (Tree.Node u rl rr) (Or.inr (Or.inr (occurs_self_node u rl rr)))
            simpa only [nodeValue] using this
          have hoccu : Occurs (Tree.Node u rl rr)
              (Tree.Node v Tree.Null (Tree.Node u rl rr)) :=
            Or.inr (Or.inr (occurs_self_node u rl rr))
          have hcb : -60000 ≤ c ∧ c ≤ 60000 := by
            have hr := hbound (Tree.Node u rl rr) hoccu
            simp only [nodeValue] at hr
            constructor <;> omega
          have huR : IR (u.val + c) := by
            have := huval.1; have := huval.2; have := hcb.1; have := hcb.2
            norm_num [IR]; omega
          have hCu1 : (i64OfInt (u.val + c) = i64OfInt (v.val + c + 1))
              ↔ (u = i64OfInt (v.val + 1)) := by
            rw [i64OfInt_inj _ _ huR hvc1, cond_add_self,
              val_eq_i64OfInt_iff u (v.val + 1) hv1]
          have hCun1 : (i64OfInt (u.val + c) = i64OfInt (v.val + c - 1))
              ↔ (u = i64OfInt (v.val - 1)) := by
            rw [i64OfInt_inj _ _ huR hvcn1, cond_sub_self,
              val_eq_i64OfInt_iff u (v.val - 1) hvn1]
          simp only [bind_ok, is_null, node_val, dfs, cond_true, if_true,
            Bool.false_eq_true, if_false, hCu1, hCun1]
      · -- Node.Null
        · have hwval : -30000 ≤ w.val ∧ w.val ≤ 30000 := by
            have := horig (Tree.Node w ll lr) (Or.inr (Or.inl (occurs_self_node w ll lr)))
            simpa only [nodeValue] using this
          have hoccw : Occurs (Tree.Node w ll lr)
              (Tree.Node v (Tree.Node w ll lr) Tree.Null) :=
            Or.inr (Or.inl (occurs_self_node w ll lr))
          have hcb : -60000 ≤ c ∧ c ≤ 60000 := by
            have hr := hbound (Tree.Node w ll lr) hoccw
            simp only [nodeValue] at hr
            constructor <;> omega
          have hwR : IR (w.val + c) := by
            have := hwval.1; have := hwval.2; have := hcb.1; have := hcb.2
            norm_num [IR]; omega
          have hCw1 : (i64OfInt (w.val + c) = i64OfInt (v.val + c + 1))
              ↔ (w = i64OfInt (v.val + 1)) := by
            rw [i64OfInt_inj _ _ hwR hvc1, cond_add_self,
              val_eq_i64OfInt_iff w (v.val + 1) hv1]
          have hCwn1 : (i64OfInt (w.val + c) = i64OfInt (v.val + c - 1))
              ↔ (w = i64OfInt (v.val - 1)) := by
            rw [i64OfInt_inj _ _ hwR hvcn1, cond_sub_self,
              val_eq_i64OfInt_iff w (v.val - 1) hvn1]
          simp only [bind_ok, is_null, node_val, dfs, cond_true, if_true,
            Bool.false_eq_true, if_false, hCw1, hCwn1]
      · -- Node.Node
        have hoccw : Occurs (Tree.Node w ll lr)
            (Tree.Node v (Tree.Node w ll lr) (Tree.Node u rl rr)) :=
          Or.inr (Or.inl (occurs_self_node w ll lr))
        have hoccu : Occurs (Tree.Node u rl rr)
            (Tree.Node v (Tree.Node w ll lr) (Tree.Node u rl rr)) :=
          Or.inr (Or.inr (occurs_self_node u rl rr))
        have hwval : -30000 ≤ w.val ∧ w.val ≤ 30000 := by
          have := horig _ hoccw
          simpa only [nodeValue] using this
        have huval : -30000 ≤ u.val ∧ u.val ≤ 30000 := by
          have := horig _ hoccu
          simpa only [nodeValue] using this
        have hcb : -60000 ≤ c ∧ c ≤ 60000 := by
          have hr := hbound (Tree.Node v (Tree.Node w ll lr) (Tree.Node u rl rr))
            (Or.inl rfl)
          simp only [nodeValue] at hr
          constructor <;> omega
        have hwR : IR (w.val + c) := by
          have := hwval.1; have := hwval.2; norm_num [IR]; omega
        have huR : IR (u.val + c) := by
          have := huval.1; have := huval.2; norm_num [IR]; omega
        -- conditions on shifted side are equivalent to those on original side
        have hCw1 : (i64OfInt (w.val + c) = i64OfInt (v.val + c + 1))
            ↔ (w = i64OfInt (v.val + 1)) := by
          rw [i64OfInt_inj _ _ hwR hvc1, cond_add_self,
            val_eq_i64OfInt_iff w (v.val + 1) hv1]
        have hCwn1 : (i64OfInt (w.val + c) = i64OfInt (v.val + c - 1))
            ↔ (w = i64OfInt (v.val - 1)) := by
          rw [i64OfInt_inj _ _ hwR hvcn1, cond_sub_self,
            val_eq_i64OfInt_iff w (v.val - 1) hvn1]
        have hCu1 : (i64OfInt (u.val + c) = i64OfInt (v.val + c + 1))
            ↔ (u = i64OfInt (v.val + 1)) := by
          rw [i64OfInt_inj _ _ huR hvc1, cond_add_self,
            val_eq_i64OfInt_iff u (v.val + 1) hv1]
        have hCun1 : (i64OfInt (u.val + c) = i64OfInt (v.val + c - 1))
            ↔ (u = i64OfInt (v.val - 1)) := by
          rw [i64OfInt_inj _ _ huR hvcn1, cond_sub_self,
            val_eq_i64OfInt_iff u (v.val - 1) hvn1]
        simp only [bind_ok, node_val, hCw1, hCwn1, hCu1, hCun1]

  /-- For every integer c such that -30000 <= value(u) + c <= 30000 for every node u of root, let root+c be the tree obtained by adding c to every node value. Whenever longest_consecutive(root) returns a result r, longest_consecutive(root+c) also returns the same result r; conversely, whenever longest_consecutive(root+c) returns r, longest_consecutive(root) returns r.
    Preconditions: root is a Tree with at least one node and at most 30000 nodes, and every node value v satisfies -30000 <= v <= 30000. -/
  theorem spec_12 (root : Tree)
      (hpos : 1 ≤ nodeCount root)
      (hsize : nodeCount root ≤ 30000)
      (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000) :
      ∀ c : Int,
        (∀ u, Occurs u root → -30000 ≤ nodeValue u + c ∧ nodeValue u + c ≤ 30000) →
          (∀ r : Std.I64,
              longest_consecutive root = ok r →
                longest_consecutive (addToValues c root) = ok r) ∧
            ∀ r : Std.I64,
              longest_consecutive (addToValues c root) = ok r →
                longest_consecutive root = ok r := by
    intro c hshift
    have hdfs : dfs (addToValues c root) = dfs root :=
      dfs_addToValues c root hshift hval
    have heq : longest_consecutive (addToValues c root)
        = longest_consecutive root := by
      unfold longest_consecutive
      rw [hdfs]
    refine ⟨?_, ?_⟩ <;> intro r hr
    · rw [heq]; exact hr
    · rw [← heq]; exact hr

  theorem spec_12_neg :
      ¬ (∀ (root : Tree)
        (hpos : 1 ≤ nodeCount root)
        (hsize : nodeCount root ≤ 30000)
        (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000), ∀ c : Int,
          (∀ u, Occurs u root → -30000 ≤ nodeValue u + c ∧ nodeValue u + c ≤ 30000) →
            (∀ r : Std.I64,
                longest_consecutive root = ok r →
                  longest_consecutive (addToValues c root) = ok r) ∧
              ∀ r : Std.I64,
                longest_consecutive (addToValues c root) = ok r →
                  longest_consecutive root = ok r) := by
    sorry

  /-- Let p0, p1, ..., p_{n-1} be the nodes obtained starting at the root and repeatedly taking the unique child until no child remains, and let a_i = value(p_i). Whenever longest_consecutive(root) returns a result r, r is the maximum of j - i + 1 over all pairs of indices 0 <= i <= j < n such that there exists s in {1, -1} with a_{k+1} = a_k + s for every k with i <= k < j.
    Preconditions: root is a Tree with at least one node and at most 30000 nodes, every node value v satisfies -30000 <= v <= 30000, and every node of root has at most one child. -/
  theorem spec_13 (root : Tree)
      (hpos : 1 ≤ nodeCount root)
      (hsize : nodeCount root ≤ 30000)
      (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000)
      (hchain : ∀ u, Occurs u root → (childNodes u).length ≤ 1) :
      ∀ r : Std.I64,
        longest_consecutive root = ok r → r.val = (maxRunLen (spineValues root) : Int) := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (root : Tree)
        (hpos : 1 ≤ nodeCount root)
        (hsize : nodeCount root ≤ 30000)
        (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000)
        (hchain : ∀ u, Occurs u root → (childNodes u).length ≤ 1), ∀ r : Std.I64,
          longest_consecutive root = ok r → r.val = (maxRunLen (spineValues root) : Int)) := by
    sorry

  /-- Whenever longest_consecutive(root) returns a result r, r >= 3.
    Preconditions: root is a Tree with at least one node and at most 30000 nodes, every node value v satisfies -30000 <= v <= 30000, and there exists a node u of root with value x having two children c1 and c2 with value(c1) = x - 1 and value(c2) = x + 1, in either order. -/
  theorem spec_14 (root : Tree)
      (hpos : 1 ≤ nodeCount root)
      (hsize : nodeCount root ≤ 30000)
      (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000)
      (hfork : ∃ (u c1 c2 : Tree),
        Occurs u root ∧ ParentOf u c1 ∧ ParentOf u c2 ∧ c1 ≠ c2 ∧
          nodeValue c1 = nodeValue u - 1 ∧ nodeValue c2 = nodeValue u + 1) :
      ∀ r : Std.I64, longest_consecutive root = ok r → 3 ≤ r.val := by
    sorry

  theorem spec_14_neg :
      ¬ (∀ (root : Tree)
        (hpos : 1 ≤ nodeCount root)
        (hsize : nodeCount root ≤ 30000)
        (hval : ∀ u, Occurs u root → -30000 ≤ nodeValue u ∧ nodeValue u ≤ 30000)
        (hfork : ∃ (u c1 c2 : Tree),
          Occurs u root ∧ ParentOf u c1 ∧ ParentOf u c2 ∧ c1 ≠ c2 ∧
            nodeValue c1 = nodeValue u - 1 ∧ nodeValue c2 = nodeValue u + 1), ∀ r : Std.I64, longest_consecutive root = ok r → 3 ≤ r.val) := by
    sorry

  end AegisSpec.LongestConsecutive
