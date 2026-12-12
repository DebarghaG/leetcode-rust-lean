import Aegis.PreorderTraversal.Code.Funs

/-
Proof of `spec_1` (binary-tree-preorder-traversal).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.PreorderTraversal.preorder_traversal`

LeetCode problem `binary-tree-preorder-traversal`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.PreorderTraversal

  open Aegis.PreorderTraversal

  def nodeCount : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ left right => nodeCount left + nodeCount right + 1

  def IsFiniteTree (_root : Tree) : Prop := True

  def valuesBounded : Tree → Prop
    | Tree.Null => True
    | Tree.Node v left right =>
      (-100 : Int) ≤ v.val ∧ v.val ≤ 100 ∧ valuesBounded left ∧ valuesBounded right

  def preorderVals : Tree → List Int
    | Tree.Null => []
    | Tree.Node v left right => v.val :: (preorderVals left ++ preorderVals right)

  def preorderNth (root : Tree) (i : Nat) : Int := (preorderVals root).getD i 0

  def listValueCount (x : Int) (l : List Aeneas.Std.I64) : Nat :=
    (l.filter (fun v => v.val = x)).length

  def treeValueCount (x : Int) : Tree → Nat
    | Tree.Null => 0
    | Tree.Node v left right =>
      (if v.val = x then 1 else 0) + treeValueCount x left + treeValueCount x right

open Aeneas Aeneas.Std Result ControlFlow Error in
/-- Length of the preorder value list equals the node count. -/
theorem preorderVals_length (t : Aegis.PreorderTraversal.Tree) :
    (preorderVals t).length = nodeCount t := by
  induction t with
  | Null => rfl
  | Node v l r ihl ihr =>
    simp only [preorderVals, nodeCount, List.length_append, List.length_cons, ihl, ihr]

open Aeneas Aeneas.Std Result ControlFlow Error in
/-- Any natural number below a small bound is below `Usize.max`. -/
theorem le_usize_max (n : Nat) (hn : n ≤ 101) : n ≤ Usize.max := by
  have hval : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    simp [Usize.max, Usize.numBits]
  rcases System.Platform.numBits_eq with h | h <;>
    · rw [h] at hval
      omega

open Aeneas Aeneas.Std Result ControlFlow Error in
/-- `U32.max` is at most `Usize.max`. -/
theorem U32_max_le_usize_max : U32.max ≤ Usize.max := by
  have h32 : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  have hval : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    simp [Usize.max, Usize.numBits]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] at hval <;> rw [h32] <;> omega

open Aeneas Aeneas.Std Result ControlFlow Error in
/-- Any natural number below `U32.max` is below `Usize.max`. -/
theorem le_usize_max_of_le_U32 (n : Nat) (hn : n ≤ U32.max) : n ≤ Usize.max :=
  le_trans hn U32_max_le_usize_max

open Aeneas Aeneas.Std Result ControlFlow Error in
/-- When the length budget allows, `push` returns `ok` of the concatenated vector. -/
theorem push_eq_ok (v : alloc.vec.Vec Std.I64) (x : Std.I64)
    (h : v.val.length + 1 ≤ U32.max) :
    alloc.vec.Vec.push v x =
      ok (alloc.vec.Vec.from (v.val.concat x)
        (by rw [List.length_concat]; exact le_usize_max_of_le_U32 _ h)) := by
  rw [alloc.vec.Vec.push.eq_def]
  have hcond : (decide ((v.val.length) + 1 ≤ U32.max) || decide ((v.val.length) + 1 ≤ Usize.max)) = true := by
    rw [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl h
  rw [dif_pos hcond]

/-- The preorder-value list in its native `Std.I64` type. -/
def preorderValsV : Tree → List Std.I64
    | Tree.Null => []
    | Tree.Node v left right => v :: (preorderValsV left ++ preorderValsV right)

theorem preorderValsV_map (t : Tree) :
    (preorderValsV t).map (fun v => v.val) = preorderVals t := by
  induction t with
  | Null => rfl
  | Node v l r ihl ihr =>
    simp only [preorderValsV, preorderVals, List.map_cons, List.map_append, ihl, ihr]

theorem preorderValsV_length (t : Tree) :
    (preorderValsV t).length = nodeCount t := by
  induction t with
  | Null => rfl
  | Node v l r ihl ihr =>
    simp only [preorderValsV, nodeCount, List.length_append, List.length_cons, ihl, ihr]

open Aeneas Aeneas.Std Result ControlFlow Error in
/-- Main equation: the value list of `preorder_helper` is the preorder values appended
    to the output buffer, provided the length budget holds. -/
theorem preorder_helper_val (t : Aegis.PreorderTraversal.Tree)
    (out : alloc.vec.Vec Std.I64)
    (hbudget : out.val.length + nodeCount t ≤ U32.max) :
    preorder_helper t out =
      ok (alloc.vec.Vec.from (out.val ++ preorderValsV t) (by
        rw [List.length_append, preorderValsV_length]; exact le_usize_max_of_le_U32 _ hbudget)) := by
  rw [preorder_helper.eq_def]
  cases t with
  | Null =>
    show ok out = ok (alloc.vec.Vec.from (out.val ++ preorderValsV Tree.Null) _)
    congr 1
    rw [alloc.vec.Vec.eq_iff, alloc.vec.Vec.from_val, preorderValsV, List.append_nil]
  | Node v left right =>
    show (do let out1 ← out.push v
              let out2 ← preorder_helper left out1
              preorder_helper right out2)
        = ok (alloc.vec.Vec.from (out.val ++ preorderValsV (Tree.Node v left right)) _)
    simp only [nodeCount] at hbudget
    -- push succeeds
    have hpush : out.val.length + 1 ≤ U32.max := by
      have hh : out.val.length + (nodeCount left + nodeCount right + 1) ≤ U32.max := hbudget
      omega
    rw [push_eq_ok out v hpush]
    rw [Std.pure_bind]
    -- left recursion
    set out1 : alloc.vec.Vec Std.I64 :=
      alloc.vec.Vec.from (out.val.concat v)
        (by rw [List.length_concat]; exact le_usize_max_of_le_U32 _ hpush) with hout1
    have hout1len : out1.val.length = out.val.length + 1 := by
      rw [hout1, alloc.vec.Vec.from_val]
      exact List.length_concat
    have hleft : out1.val.length + nodeCount left ≤ U32.max := by
      rw [hout1len]
      have hh : out.val.length + (nodeCount left + nodeCount right + 1) ≤ U32.max := hbudget
      omega
    rw [preorder_helper_val left out1 hleft]
    rw [Std.pure_bind]
    -- right recursion
    have hrightbudget : (out1.val ++ preorderValsV left).length ≤ U32.max := by
      rw [List.length_append, preorderValsV_length, hout1len]
      have hh : out.val.length + (nodeCount left + nodeCount right + 1) ≤ U32.max := hbudget
      omega
    set out2 : alloc.vec.Vec Std.I64 :=
      alloc.vec.Vec.from (out1.val ++ preorderValsV left)
        (le_usize_max_of_le_U32 _ hrightbudget)
      with hout2
    have hout2len : out2.val.length = out1.val.length + (preorderValsV left).length := by
      rw [hout2, alloc.vec.Vec.from_val]
      exact List.length_append
    have hright : out2.val.length + nodeCount right ≤ U32.max := by
      rw [hout2len, preorderValsV_length, hout1len]
      have hh : out.val.length + (nodeCount left + nodeCount right + 1) ≤ U32.max := hbudget
      omega
    rw [preorder_helper_val right out2 hright]
    -- final list algebra: both sides are ok of equal vectors
    congr 1
    rw [alloc.vec.Vec.eq_iff, alloc.vec.Vec.from_val, alloc.vec.Vec.from_val,
      hout1, alloc.vec.Vec.from_val, alloc.vec.Vec.from_val]
    show (out.val.concat v ++ preorderValsV left) ++ preorderValsV right
      = out.val ++ preorderValsV (Tree.Node v left right)
    rw [preorderValsV, List.concat_eq_append]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

  /-- Whenever `preorder_traversal(root)` returns `Ok(r)`, the vector r is exactly the preorder traversal of root. Define P(Tree.Null) = [] and P(Tree.Node(v,L,R)) = [v] concatenated with P(L) concatenated with P(R). Then len(r) = n and for every index i with 0 <= i < len(r), r[i] is the i-th element (0-indexed) of P(root). Equivalently, the values are visited in the order: root (if present), then the entire preorder traversal of the left subtree, then the entire preorder traversal of the right subtree.
    Preconditions: root is a finite binary tree. Let n be the number of Tree.Node constructors in root. The problem constraints hold: 0 <= n <= 100, and every node value v stored in root satisfies -100 <= v <= 100. -/
  theorem spec_1 (root : Aegis.PreorderTraversal.Tree)
      (hfinite : IsFiniteTree root)
      (hsize : nodeCount root ≤ 100)
      (hbounded : valuesBounded root) :
      ∀ r, preorder_traversal root = ok r →
        r.val.map (fun v => v.val) = preorderVals root ∧
        r.val.length = nodeCount root ∧
        (∀ (i : Nat) (hi : i < r.val.length), r.val[i].val = preorderNth root i) := by
    intro r hr
    -- budget: nodeCount root ≤ U32.max
    have h100 : (100 : Nat) ≤ U32.max := by
      have h32 : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
      rw [h32]; omega
    have hnew : (alloc.vec.Vec.new Std.I64).val.length = 0 := by
      simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.length_nil]
    have hbudget : (alloc.vec.Vec.new Std.I64).val.length + nodeCount root ≤ U32.max := by
      rw [hnew, Nat.zero_add]
      exact le_trans hsize h100
    -- unfold the traversal
    have hr' : preorder_helper root (alloc.vec.Vec.new Std.I64) = ok r := hr
    rw [preorder_helper_val root (alloc.vec.Vec.new Std.I64) hbudget] at hr'
    -- extract r
    have heq : alloc.vec.Vec.from ((alloc.vec.Vec.new Std.I64).val ++ preorderValsV root) _ = r :=
      ok_injective hr'
    have hnewval : (alloc.vec.Vec.new Std.I64).val = [] := by
      rw [alloc.vec.Vec.new, alloc.vec.Vec.from_val]
    have hrval : r.val = preorderValsV root := by
      rw [← heq, alloc.vec.Vec.from_val, hnewval, List.nil_append]
    refine ⟨?_, ?_, ?_⟩
    · -- map of values equals preorderVals
      rw [hrval, preorderValsV_map]
    · -- length
      rw [hrval, preorderValsV_length]
    · -- indexing
      intro i hi
      have hib : i < (preorderValsV root).length := hrval ▸ hi
      show r.val[i].val = preorderNth root i
      rw [preorderNth, ← preorderValsV_map root,
        List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hib),
        List.getElem_map]
      congr 1
      simp only [hrval]

  theorem spec_1_neg :
      ¬ (∀ (root : Aegis.PreorderTraversal.Tree)
        (hfinite : IsFiniteTree root)
        (hsize : nodeCount root ≤ 100)
        (hbounded : valuesBounded root), ∀ r, preorder_traversal root = ok r →
          r.val.map (fun v => v.val) = preorderVals root ∧
          r.val.length = nodeCount root ∧
          (∀ (i : Nat) (hi : i < r.val.length), r.val[i].val = preorderNth root i)) := by
    sorry

  /-- The call `preorder_traversal(root)` returns `Ok(r)` for some vector r of 64-bit integers; it never returns `Err`.
    Preconditions: root is a finite binary tree. Let n be the number of Tree.Node constructors in root. The problem constraints hold: 0 <= n <= 100, and every node value v stored in root satisfies -100 <= v <= 100. -/
  theorem spec_2 (root : Aegis.PreorderTraversal.Tree)
      (hfinite : IsFiniteTree root)
      (hsize : nodeCount root ≤ 100)
      (hbounded : valuesBounded root) :
      ∃ r : alloc.vec.Vec Aeneas.Std.I64, preorder_traversal root = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (root : Aegis.PreorderTraversal.Tree)
        (hfinite : IsFiniteTree root)
        (hsize : nodeCount root ≤ 100)
        (hbounded : valuesBounded root), ∃ r : alloc.vec.Vec Aeneas.Std.I64, preorder_traversal root = ok r) := by
    sorry

  /-- Whenever `preorder_traversal(root)` returns `Ok(r)`, for every 64-bit integer x, the number of indices i with 0 <= i < len(r) and r[i] = x equals the number of nodes in root whose stored value is x.
    Preconditions: root is a finite binary tree. Let n be the number of Tree.Node constructors in root. The problem constraints hold: 0 <= n <= 100, and every node value v stored in root satisfies -100 <= v <= 100. -/
  theorem spec_3 (root : Aegis.PreorderTraversal.Tree)
      (hfinite : IsFiniteTree root)
      (hsize : nodeCount root ≤ 100)
      (hbounded : valuesBounded root) :
      ∀ r, preorder_traversal root = ok r →
        ∀ x : Aeneas.Std.I64, listValueCount x.val r.val = treeValueCount x.val root := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (root : Aegis.PreorderTraversal.Tree)
        (hfinite : IsFiniteTree root)
        (hsize : nodeCount root ≤ 100)
        (hbounded : valuesBounded root), ∀ r, preorder_traversal root = ok r →
          ∀ x : Aeneas.Std.I64, listValueCount x.val r.val = treeValueCount x.val root) := by
    sorry

  /-- Whenever `preorder_traversal(root)` returns `Ok(r)`, for every index i with 0 <= i < len(r), -100 <= r[i] <= 100.
    Preconditions: root is a finite binary tree. Let n be the number of Tree.Node constructors in root. The problem constraints hold: 0 <= n <= 100, and every node value v stored in root satisfies -100 <= v <= 100. -/
  theorem spec_4 (root : Aegis.PreorderTraversal.Tree)
      (hfinite : IsFiniteTree root)
      (hsize : nodeCount root ≤ 100)
      (hbounded : valuesBounded root) :
      ∀ r, preorder_traversal root = ok r →
        ∀ (i : Nat) (hi : i < r.val.length), (-100 : Int) ≤ r.val[i].val ∧ r.val[i].val ≤ 100 := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (root : Aegis.PreorderTraversal.Tree)
        (hfinite : IsFiniteTree root)
        (hsize : nodeCount root ≤ 100)
        (hbounded : valuesBounded root), ∀ r, preorder_traversal root = ok r →
          ∀ (i : Nat) (hi : i < r.val.length), (-100 : Int) ≤ r.val[i].val ∧ r.val[i].val ≤ 100) := by
    sorry

  end AegisSpec.PreorderTraversal
