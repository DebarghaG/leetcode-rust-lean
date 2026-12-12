import Aegis.LongestConsecutive.Code.Funs

/-
Proof of `spec_8` (binary-tree-longest-consecutive-sequence-ii).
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

  -- Helper lemmas for spec_8 (computed once).
  section Spec8Helpers

  open Aeneas.Std Result in
  theorem ival_spec8 (n : Int) (h1 : -(2:ℤ) ^ 63 ≤ n) (h2 : n < 2 ^ 63) :
      (i64OfInt n).val = n := by
    unfold i64OfInt Aeneas.Std.IScalar.val
    have e : (2:ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
    rw [e] at *
    exact BitVec.toInt_ofInt_eq_self (by norm_num) h1 h2

  theorem tryMk_bounds_spec8 (x : Int)
      (h : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x) :
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x = ok ⟨BitVec.ofInt 64 x⟩ := by
    unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos h]
    rfl

  theorem cb_add_one_spec8 (v : Std.I64) (hlo : -30000 ≤ v.val - 1) (hhi : v.val + 1 ≤ 30000) :
      Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (v.val + 1) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    simp only [Aeneas.Std.IScalarTy.numBits]
    norm_num
    refine ⟨by nlinarith [hlo], by nlinarith [hhi]⟩

  theorem cb_sub_one_spec8 (v : Std.I64) (hlo : -30000 ≤ v.val - 1) (hhi : v.val + 1 ≤ 30000) :
      Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (v.val - 1) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    simp only [Aeneas.Std.IScalarTy.numBits]
    norm_num
    refine ⟨by nlinarith [hlo], by nlinarith [hhi]⟩

  theorem res_add_one_spec8 (v : Std.I64) (hlo : -30000 ≤ v.val - 1) (hhi : v.val + 1 ≤ 30000) :
      (v + 1#i64 : Result Std.I64) = ok ⟨BitVec.ofInt 64 (v.val + 1)⟩ := by
    show Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (v.val + 1) = _
    exact tryMk_bounds_spec8 _ (cb_add_one_spec8 v hlo hhi)

  theorem res_sub_one_spec8 (v : Std.I64) (hlo : -30000 ≤ v.val - 1) (hhi : v.val + 1 ≤ 30000) :
      (v - 1#i64 : Result Std.I64) = ok ⟨BitVec.ofInt 64 (v.val - 1)⟩ := by
    show Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (v.val - 1) = _
    exact tryMk_bounds_spec8 _ (cb_sub_one_spec8 v hlo hhi)

  theorem m1_spec8 : ((1#i64 * 1000000#i64 : Result Std.I64)) = ok 1000000#i64 := rfl
  theorem a1_spec8 : ((1000000#i64 + 1#i64 : Result Std.I64)) = ok 1000001#i64 := rfl
  theorem m2_spec8 : ((1000001#i64 * 1000000#i64 : Result Std.I64)) = ok 1000001000000#i64 := rfl
  theorem a2_spec8 : ((1000001000000#i64 + 1#i64 : Result Std.I64)) = ok 1000001000001#i64 := rfl
  theorem m3_spec8 : ((3#i64 * B : Result Std.I64)) = ok 3000000#i64 := by
    show (3#i64 * B : Result Std.I64) = ok 3000000#i64
    unfold Aegis.LongestConsecutive.B; rfl
  theorem a3_spec8 : ((3000000#i64 + 2#i64 : Result Std.I64)) = ok 3000002#i64 := rfl
  theorem m4_spec8 : ((3000002#i64 * B : Result Std.I64)) = ok 3000002000000#i64 := by
    show (3000002#i64 * B : Result Std.I64) = ok 3000002000000#i64
    unfold Aegis.LongestConsecutive.B; rfl
  theorem a4_spec8 : ((3000002000000#i64 + 2#i64 : Result Std.I64)) = ok 3000002000002#i64 := rfl

  theorem dfs_leaf_spec8 (w : Std.I64) :
      dfs (Tree.Node w Tree.Null Tree.Null) = Result.ok (1000001000001#i64) := by
    unfold dfs
    simp only [is_null, bind_ok, if_true]
    show (_ : Result Std.I64) = _
    norm_num [B]
    have h1 : (1#i64 + 1#i64 : Result Std.I64) = ok 2#i64 := rfl
    have h2 : (2#i64 - 1#i64 : Result Std.I64) = ok 1#i64 := rfl
    have hcond : (1 < ((1#i64 : Std.I64) : ℤ)) = False := by decide
    rw [h1, bind_ok, h2, bind_ok]
    simp only [hcond, ite_false]
    rw [bind_ok, m1_spec8, bind_ok, a1_spec8, bind_ok, m2_spec8, bind_ok, a2_spec8]

theorem bval_spec8 : (B : Std.I64).val = 1000000 := by
  show (Aegis.LongestConsecutive.B : Std.I64).val = 1000000
  unfold Aegis.LongestConsecutive.B; rfl

theorem mod_leaf_spec8 : (1000001000001#i64 % B : Result Std.I64) = ok 1#i64 := by
  show Aeneas.Std.IScalar.rem (1000001000001#i64) B = ok 1#i64
  unfold Aeneas.Std.IScalar.rem Aegis.LongestConsecutive.B
  have hb : (((1000000#i64 : Std.I64)).val != 0) = true := rfl
  rw [if_pos hb]
  congr 1

theorem mod_small_spec8 : (1000001#i64 % B : Result Std.I64) = ok 1#i64 := by
  show Aeneas.Std.IScalar.rem (1000001#i64) B = ok 1#i64
  unfold Aeneas.Std.IScalar.rem Aegis.LongestConsecutive.B
  have hb : (((1000000#i64 : Std.I64)).val != 0) = true := rfl
  rw [if_pos hb]
  congr 1

theorem div_small_spec8 : (1000001#i64 / B : Result Std.I64) = ok 1#i64 := by
  show Aeneas.Std.IScalar.div (1000001#i64) B = ok 1#i64
  unfold Aeneas.Std.IScalar.div Aegis.LongestConsecutive.B
  have hb : (((1000000#i64 : Std.I64)).val != 0) = true := rfl
  rw [if_pos hb]
  have hcond : (decide (((1000001#i64 : Std.I64)).val = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64)
      && decide (((1000000#i64 : Std.I64)).val = -1)) = false := by
    have hsecond : (decide (((1000000#i64 : Std.I64)).val = -1)) = false := by decide
    rw [hsecond]; exact Bool.and_false _
  rw [hcond, if_pos (by decide)]
  congr 1

theorem div_leaf_spec8 : (1000001000001#i64 / B : Result Std.I64) = ok 1000001#i64 := by
  show Aeneas.Std.IScalar.div (1000001000001#i64) B = ok 1000001#i64
  unfold Aeneas.Std.IScalar.div Aegis.LongestConsecutive.B
  have hb : (((1000000#i64 : Std.I64)).val != 0) = true := rfl
  rw [if_pos hb]
  have hcond : (decide (((1000001000001#i64 : Std.I64)).val = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64)
      && decide (((1000000#i64 : Std.I64)).val = -1)) = false := by
    have hsecond : (decide (((1000000#i64 : Std.I64)).val = -1)) = false := by decide
    rw [hsecond]; exact Bool.and_false _
  rw [hcond, if_pos (by decide)]
  congr 1

theorem nv_leaf_spec8 (w : Std.I64) :
    node_val (Tree.Node w Tree.Null Tree.Null) = Result.ok w := rfl

theorem dfs_root1_spec8 (v : Std.I64) (hlo : -30000 ≤ v.val - 1) (hhi : v.val + 1 ≤ 30000) :
    dfs (Tree.Node v
        (Tree.Node (i64OfInt (v.val - 1)) Tree.Null Tree.Null)
        (Tree.Node (i64OfInt (v.val + 1)) Tree.Null Tree.Null)) =
      Result.ok (3000002000002#i64) := by
  have cLinc : ¬ (i64OfInt (v.val - 1) = (⟨BitVec.ofInt 64 (v.val + 1)⟩ : Std.I64)) := by
    intro h
    have := congrArg Aeneas.Std.IScalar.val h
    rw [show (⟨BitVec.ofInt 64 (v.val + 1)⟩ : Std.I64) = i64OfInt (v.val + 1) from rfl,
        ival_spec8 _ (by nlinarith) (by nlinarith),
        ival_spec8 _ (by nlinarith) (by nlinarith)] at this
    omega
  have cLdec : (i64OfInt (v.val - 1) = (⟨BitVec.ofInt 64 (v.val - 1)⟩ : Std.I64)) := rfl
  have cRinc : (i64OfInt (v.val + 1) = (⟨BitVec.ofInt 64 (v.val + 1)⟩ : Std.I64)) := rfl
  have cRdec : ¬ (i64OfInt (v.val + 1) = (⟨BitVec.ofInt 64 (v.val - 1)⟩ : Std.I64)) := by
    intro h
    have := congrArg Aeneas.Std.IScalar.val h
    rw [show (⟨BitVec.ofInt 64 (v.val - 1)⟩ : Std.I64) = i64OfInt (v.val - 1) from rfl,
        ival_spec8 _ (by nlinarith) (by nlinarith),
        ival_spec8 _ (by nlinarith) (by nlinarith)] at this
    omega
  unfold dfs
  simp only [is_null, node_val, bind_ok, dfs_leaf_spec8]
  simp only [show ((false = true) : Prop) = False from by decide, ite_false]
  simp only [mod_leaf_spec8, div_leaf_spec8, bind_ok]
  rw [mod_small_spec8, div_small_spec8]
  simp only [res_add_one_spec8 v hlo hhi, res_sub_one_spec8 v hlo hhi, bind_ok]
  simp only [if_neg cLinc, if_pos cLdec, if_pos cRinc, if_neg cRdec]
  norm_num [bind_ok]
  have h2 : ((1#i64 + 1#i64 : Result Std.I64)) = ok 2#i64 := rfl
  have hv2 : ((2#i64 : Std.I64).val) = 2 := rfl
  simp only [h2, bind_ok, hv2]
  norm_num
  have hi : ((2#i64 + 2#i64 : Result Std.I64)) = ok 4#i64 := rfl
  have hcand : ((4#i64 - 1#i64 : Result Std.I64)) = ok 3#i64 := rfl
  rw [hi, bind_ok, hcand, bind_ok]
  have hif : ((if 1 < ((3#i64 : Std.I64) : ℤ) then (ok 3#i64 : Result Std.I64) else ok 1#i64))
      = ok 3#i64 := by
    rw [if_pos (by norm_num)]
  rw [hif, bind_ok, m3_spec8, bind_ok, a3_spec8, bind_ok, m4_spec8, bind_ok, a4_spec8]

theorem dfs_root2_spec8 (v : Std.I64) (hlo : -30000 ≤ v.val - 1) (hhi : v.val + 1 ≤ 30000) :
    dfs (Tree.Node v
        (Tree.Node (i64OfInt (v.val + 1)) Tree.Null Tree.Null)
        (Tree.Node (i64OfInt (v.val - 1)) Tree.Null Tree.Null)) =
      Result.ok (3000002000002#i64) := by
  have cLinc : (i64OfInt (v.val + 1) = (⟨BitVec.ofInt 64 (v.val + 1)⟩ : Std.I64)) := rfl
  have cLdec : ¬ (i64OfInt (v.val + 1) = (⟨BitVec.ofInt 64 (v.val - 1)⟩ : Std.I64)) := by
    intro h
    have := congrArg Aeneas.Std.IScalar.val h
    rw [show (⟨BitVec.ofInt 64 (v.val - 1)⟩ : Std.I64) = i64OfInt (v.val - 1) from rfl,
        ival_spec8 _ (by nlinarith) (by nlinarith),
        ival_spec8 _ (by nlinarith) (by nlinarith)] at this
    omega
  have cRinc : ¬ (i64OfInt (v.val - 1) = (⟨BitVec.ofInt 64 (v.val + 1)⟩ : Std.I64)) := by
    intro h
    have := congrArg Aeneas.Std.IScalar.val h
    rw [show (⟨BitVec.ofInt 64 (v.val + 1)⟩ : Std.I64) = i64OfInt (v.val + 1) from rfl,
        ival_spec8 _ (by nlinarith) (by nlinarith),
        ival_spec8 _ (by nlinarith) (by nlinarith)] at this
    omega
  have cRdec : (i64OfInt (v.val - 1) = (⟨BitVec.ofInt 64 (v.val - 1)⟩ : Std.I64)) := rfl
  unfold dfs
  simp only [is_null, node_val, bind_ok, dfs_leaf_spec8]
  simp only [show ((false = true) : Prop) = False from by decide, ite_false]
  simp only [mod_leaf_spec8, div_leaf_spec8, bind_ok]
  rw [mod_small_spec8, div_small_spec8]
  simp only [res_add_one_spec8 v hlo hhi, res_sub_one_spec8 v hlo hhi, bind_ok]
  simp only [if_pos cLinc, if_neg cLdec, if_neg cRinc, if_pos cRdec]
  norm_num [bind_ok]
  have h2 : ((1#i64 + 1#i64 : Result Std.I64)) = ok 2#i64 := rfl
  have hv2 : ((2#i64 : Std.I64).val) = 2 := rfl
  simp only [h2, bind_ok, hv2]
  norm_num
  have hi : ((2#i64 + 2#i64 : Result Std.I64)) = ok 4#i64 := rfl
  have hcand : ((4#i64 - 1#i64 : Result Std.I64)) = ok 3#i64 := rfl
  rw [hi, bind_ok, hcand, bind_ok]
  have hif : ((if 1 < ((3#i64 : Std.I64) : ℤ) then (ok 3#i64 : Result Std.I64) else ok 1#i64))
      = ok 3#i64 := by
    rw [if_pos (by norm_num)]
  rw [hif, bind_ok, m3_spec8, bind_ok, a3_spec8, bind_ok, m4_spec8, bind_ok, a4_spec8]

theorem bb_spec8 : ((B * B : Result Std.I64)) = ok 1000000000000#i64 := by
  show (B * B : Result Std.I64) = ok 1000000000000#i64
  unfold Aegis.LongestConsecutive.B; rfl

theorem div_big_spec8 :
    ((3000002000002#i64 / 1000000000000#i64 : Result Std.I64)) = ok 3#i64 := by
  show Aeneas.Std.IScalar.div (3000002000002#i64) (1000000000000#i64) = ok 3#i64
  unfold Aeneas.Std.IScalar.div
  have hb : (((1000000000000#i64 : Std.I64)).val != 0) = true := rfl
  rw [if_pos hb]
  have hcond : (decide (((3000002000002#i64 : Std.I64)).val = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64)
      && decide (((1000000000000#i64 : Std.I64)).val = -1)) = false := by
    have hsecond : (decide (((1000000000000#i64 : Std.I64)).val = -1)) = false := by decide
    rw [hsecond]; exact Bool.and_false _
  rw [hcond, if_pos (by decide)]
  congr 1

theorem lc_root1_spec8 (v : Std.I64) (hlo : -30000 ≤ v.val - 1) (hhi : v.val + 1 ≤ 30000) :
    longest_consecutive (Tree.Node v
        (Tree.Node (i64OfInt (v.val - 1)) Tree.Null Tree.Null)
        (Tree.Node (i64OfInt (v.val + 1)) Tree.Null Tree.Null)) = ok 3#i64 := by
  unfold longest_consecutive
  rw [dfs_root1_spec8 v hlo hhi, bind_ok, bb_spec8, bind_ok, div_big_spec8]

theorem lc_root2_spec8 (v : Std.I64) (hlo : -30000 ≤ v.val - 1) (hhi : v.val + 1 ≤ 30000) :
    longest_consecutive (Tree.Node v
        (Tree.Node (i64OfInt (v.val + 1)) Tree.Null Tree.Null)
        (Tree.Node (i64OfInt (v.val - 1)) Tree.Null Tree.Null)) = ok 3#i64 := by
  unfold longest_consecutive
  rw [dfs_root2_spec8 v hlo hhi, bind_ok, bb_spec8, bind_ok, div_big_spec8]

  end Spec8Helpers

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
    refine ⟨?_, ?_⟩
    · intro r hr
      rw [lc_root1_spec8 v hlo hhi] at hr
      have h3 : (3#i64 : Std.I64) = r := Result.ok.injEq.mp hr
      rw [← h3]
      rfl
    · intro r hr
      rw [lc_root2_spec8 v hlo hhi] at hr
      have h3 : (3#i64 : Std.I64) = r := Result.ok.injEq.mp hr
      rw [← h3]
      rfl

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
    sorry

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
