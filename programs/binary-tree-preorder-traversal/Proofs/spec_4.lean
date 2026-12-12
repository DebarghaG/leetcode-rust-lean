import Aegis.PreorderTraversal.Code.Funs

/-
Proof of `spec_4` (binary-tree-preorder-traversal).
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

  def ValueBounded (x : Std.I64) : Prop := (-100 : Int) ≤ x.val ∧ x.val ≤ 100

  theorem push_val_aux (α : Type) (v : alloc.vec.Vec α) (x : α) (w : alloc.vec.Vec α)
      (h : v.push x = ok w) : w.val = v.val ++ [x] := by
    rw [alloc.vec.Vec.push] at h
    split at h
    · obtain rfl := Result.ok_injective h
      rw [alloc.vec.Vec.from_val, List.concat_eq_append]
    · exact absurd h (by simp)

  /-- Invariant: every element produced by `preorder_helper t out` is bounded,
    provided every element of `out` is bounded and `valuesBounded t` holds. -/
  theorem preorder_helper_bound (t : Tree) :
      valuesBounded t → ∀ (out : alloc.vec.Vec Std.I64),
        (∀ x, x ∈ out.val → ValueBounded x) →
        ∀ res, preorder_helper t out = ok res →
          ∀ x, x ∈ res.val → ValueBounded x := by
    induction t using Tree.rec with
    | Null =>
      intro _ out hout res hres x hx
      have hout_eq : res = out := by
        have heq := preorder_helper.eq_def Tree.Null out
        rw [heq] at hres
        exact (Result.ok_injective hres).symm
      subst hout_eq
      exact hout x hx
    | Node v left right ihl ihr =>
      intro hbound out hout res hres x hx
      obtain ⟨hv1, hv2, hlb, hrb⟩ := hbound
      have hvb : ValueBounded v := ⟨hv1, hv2⟩
      -- rewrite the goal using the equation lemma, then reduce the match
      rw [preorder_helper.eq_def] at hres
      dsimp only at hres
      -- hres : (out.push v >>= fun out1 => preorder_helper left out1 >>= fun out2 => preorder_helper right out2) = ok res
      -- case on the push result
      cases hP : out.push v with
      | ret out1 =>
        rw [hP, bind_ok] at hres
        have hout1val : out1.val = out.val ++ [v] :=
          push_val_aux (α := Std.I64) out v out1 hP
        have hout1 : ∀ y, y ∈ out1.val → ValueBounded y := by
          intro y hy
          rw [hout1val] at hy
          rcases List.mem_append.1 hy with hy' | hy'
          · exact hout y hy'
          · simp only [List.mem_singleton] at hy'
            subst hy'
            exact hvb
        -- case on left subtree result
        cases hL : preorder_helper left out1 with
        | ret out2 =>
          rw [hL, bind_ok] at hres
          have hout2 : ∀ y, y ∈ out2.val → ValueBounded y :=
            ihl hlb out1 hout1 out2 hL
          exact ihr hrb out2 hout2 res hres x hx
        | vis i k =>
          rw [hL, bind_vis] at hres
          simp at hres
        | div =>
          rw [hL, bind_div] at hres
          simp at hres
      | vis i k =>
        rw [hP, bind_vis] at hres
        simp at hres
      | div =>
        rw [hP, bind_div] at hres
        simp at hres

  /-- Whenever `preorder_traversal(root)` returns `Ok(r)`, for every index i with 0 <= i < len(r), -100 <= r[i] <= 100.
    Preconditions: root is a finite binary tree. Let n be the number of Tree.Node constructors in root. The problem constraints hold: 0 <= n <= 100, and every node value v stored in root satisfies -100 <= v <= 100. -/
  theorem spec_4 (root : Aegis.PreorderTraversal.Tree)
      (hfinite : IsFiniteTree root)
      (hsize : nodeCount root ≤ 100)
      (hbounded : valuesBounded root) :
      ∀ r, preorder_traversal root = ok r →
        ∀ (i : Nat) (hi : i < r.val.length), (-100 : Int) ≤ r.val[i].val ∧ r.val[i].val ≤ 100 := by
    intro r hres i hi
    -- the empty starting vector has no elements, so its membership premise holds vacuously
    have hempty : ∀ x, x ∈ (alloc.vec.Vec.new Std.I64).val → ValueBounded x := by
      intro x hx
      simp at hx
    -- preorder_traversal root = preorder_helper root (new)
    have htr : preorder_traversal root
        = preorder_helper root (alloc.vec.Vec.new Std.I64) := rfl
    rw [htr] at hres
    have hbound := preorder_helper_bound root hbounded (alloc.vec.Vec.new Std.I64)
      hempty r hres
    -- r.val[i] is an element of r.val
    have hmem : r.val[i] ∈ r.val := List.getElem_mem hi
    exact hbound r.val[i] hmem

  theorem spec_4_neg :
      ¬ (∀ (root : Aegis.PreorderTraversal.Tree)
        (hfinite : IsFiniteTree root)
        (hsize : nodeCount root ≤ 100)
        (hbounded : valuesBounded root), ∀ r, preorder_traversal root = ok r →
          ∀ (i : Nat) (hi : i < r.val.length), (-100 : Int) ≤ r.val[i].val ∧ r.val[i].val ≤ 100) := by
    sorry

  end AegisSpec.PreorderTraversal
