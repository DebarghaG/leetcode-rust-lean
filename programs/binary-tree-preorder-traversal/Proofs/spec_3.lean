import Aegis.PreorderTraversal.Code.Funs

/-
Proof of `spec_3` (binary-tree-preorder-traversal).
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
    sorry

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

  -- Value semantics of `alloc.vec.Vec.from`: coercion to list recovers the source list.
  theorem from_val' {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
      (↑(alloc.vec.Vec.from l h) : List α) = l :=
    alloc.vec.Vec.from_val l h

  -- Inversion principle for the Aenees Std.Result monad: if `m >>= f = ok r`
  -- then `m` must have succeeded with some value `a` and `f a = ok r`.
  theorem bind_ok_inj {α β : Type} (m : Aeneas.Std.Result α)
      (f : α → Aeneas.Std.Result β) (r : β) (h : m >>= f = ok r) :
      ∃ a, m = Aeneas.Std.Result.ok a ∧ f a = ok r := by
    cases m with
    | ret a =>
        refine ⟨a, rfl, ?_⟩
        have h2 : Aeneas.Std.bind (Aeneas.Std.Result.ok a) f = ok r := h
        rw [Aeneas.Std.bind_ok] at h2
        exact h2
    | div => exact absurd h (by simp)
    | vis k => exact absurd h (by simp)

  -- Value semantics of `alloc.vec.Vec.push` when it succeeds.
  theorem push_val' {α : Type} (v : alloc.vec.Vec α) (x : α)
      (out : alloc.vec.Vec α) (h : alloc.vec.Vec.push v x = ok out) :
      (↑out : List α) = (↑v : List α) ++ [x] := by
    rw [alloc.vec.Vec.push] at h
    split_ifs at h with hcheck
    · -- ok branch: ok (from ((↑v).concat x) _) = ok out
      have heq : alloc.vec.Vec.from ((↑v : List α).concat x) _ = out :=
        Result.ok.injEq.mp h
      have hout : (↑out : List α) = (↑v : List α).concat x := by
        conv_lhs => rw [← heq]
        exact from_val' _ _
      rw [hout, List.concat_eq_append]
    · exact absurd h (by simp)

  -- Main structural property of `preorder_helper`: the value list of the result,
  -- viewed as integers, is the value list of `out` followed by the preorder
  -- traversal values of `t`.
  theorem preorder_helper_val (t : Aegis.PreorderTraversal.Tree) :
      ∀ (out : alloc.vec.Vec Aeneas.Std.I64) (r : alloc.vec.Vec Aeneas.Std.I64),
        preorder_helper t out = ok r →
        ((↑r : List Aeneas.Std.I64).map (fun w => w.val)) =
          (↑out : List Aeneas.Std.I64).map (fun w => w.val) ++ preorderVals t := by
    induction t with
    | Null =>
      intro out r hr
      -- preorder_helper Null out = ok out
      have hr' : preorder_helper Aegis.PreorderTraversal.Tree.Null out = ok out := by
        rw [preorder_helper]
      rw [preorder_helper] at hr
      have hro : r = out := by
        have h2 : ok out = ok r := hr
        exact (Result.ok.injEq.mp h2).symm
      rw [hro]
      simp [preorderVals]
    | Node v left right ih_left ih_right =>
      intro out r hr
      -- Unfold the Node equation of the fixpoint.
      rw [preorder_helper] at hr
      -- The body is `bind (push out v) (fun out1 => bind (left out1) (fun out2 => right out2))`.
      -- Invert the outer bind: `push out v = ok out1` and the inner computation = ok r.
      obtain ⟨out1, hpush, hbody⟩ := bind_ok_inj (alloc.vec.Vec.push out v) _ r hr
      -- `push out v = ok out1` gives the value semantics of push.
      have hpushval : (↑out1 : List Aeneas.Std.I64) = (↑out : List Aeneas.Std.I64) ++ [v] :=
        push_val' out v _ hpush
      -- Invert the inner bind from `left out1`.
      obtain ⟨out2, hleft, hbody2⟩ := bind_ok_inj (preorder_helper left out1) _ r hbody
      -- `hbody2 : preorder_helper right out2 = ok r`.
      have hright : preorder_helper right out2 = ok r := hbody2
      -- Apply IHs to left and right subtrees (with their own starting buffers).
      have hL := ih_left out1 out2 hleft
      have hR := ih_right out2 r hright
      -- Now combine: map r = map out2 ++ preorderVals right,
      --           hL : map out2 = map out1 ++ preorderVals left,
      --           hpushval : out1 = out ++ [v].
      rw [hR, hL, hpushval]
      simp [preorderVals]

  -- Counting lemma: the number of nodes in `t` with value `x` equals the number
  -- of occurrences of `x` in the preorder value list.
  theorem preorderVals_filter_length (x : Int) (t : Aegis.PreorderTraversal.Tree) :
      ((preorderVals t).filter (fun v => v = x)).length = treeValueCount x t := by
    induction t with
    | Null => simp [preorderVals, treeValueCount]
    | Node v left right ih_left ih_right =>
      show ((preorderVals (Tree.Node v left right)).filter (fun v => v = x)).length
        = treeValueCount x (Tree.Node v left right)
      rw [show preorderVals (Tree.Node v left right)
            = v.val :: (preorderVals left ++ preorderVals right) from rfl]
      rw [treeValueCount, List.filter_cons]
      by_cases hv : v.val = x
      · simp only [hv, decide_true, if_true, List.length_cons, List.filter_append,
          List.length_append, ih_left, ih_right]
        omega
      · simp only [hv, decide_false, Bool.false_eq_true, if_false, List.length_append,
          List.filter_append, ih_left, ih_right]
        omega

  -- `listValueCount x r.val` is the length of the filter of the value list.
  theorem listValueCount_eq (x : Int) (l : alloc.vec.Vec Aeneas.Std.I64) :
      listValueCount x l.val = ((l.val.map (fun w => w.val)).filter (fun v => v = x)).length := by
    unfold listValueCount
    rw [List.filter_map, List.length_map]
    congr 1

  /-- Whenever `preorder_traversal(root)` returns `Ok(r)`, for every 64-bit integer x, the number of indices i with 0 <= i < len(r) and r[i] = x equals the number of nodes in root whose stored value is x.
    Preconditions: root is a finite binary tree. Let n be the number of Tree.Node constructors in root. The problem constraints hold: 0 <= n <= 100, and every node value v stored in root satisfies -100 <= v <= 100. -/


  theorem spec_3 (root : Aegis.PreorderTraversal.Tree)
      (hfinite : IsFiniteTree root)
      (hsize : nodeCount root ≤ 100)
      (hbounded : valuesBounded root) :
      ∀ r, preorder_traversal root = ok r →
        ∀ x : Aeneas.Std.I64, listValueCount x.val r.val = treeValueCount x.val root := by
    intro r hr x
    -- Unfold `preorder_traversal`.
    have hr' : preorder_helper root (alloc.vec.Vec.new Aeneas.Std.I64) = ok r := hr
    -- Apply the structural value lemma.
    have hval := preorder_helper_val root (alloc.vec.Vec.new Aeneas.Std.I64) r hr'
    -- The new vector is empty, so its value map is the empty list.
    have hnew : ((↑(alloc.vec.Vec.new Aeneas.Std.I64) : List Aeneas.Std.I64).map
        (fun w => w.val)) = [] := by
      show ((↑(alloc.vec.Vec.from ([] : List Aeneas.Std.I64) _) : List Aeneas.Std.I64).map
        (fun w => w.val)) = []
      rw [from_val']
      rfl
    rw [hnew, List.nil_append] at hval
    -- Now relate the count on `r` to the count on `preorderVals root`.
    rw [listValueCount_eq, hval, preorderVals_filter_length]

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
