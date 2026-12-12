import Aegis.PreorderTraversal.Code.Funs

/-
Proof of `spec_2` (binary-tree-preorder-traversal).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.PreorderTraversal.preorder_traversal`

LeetCode problem `binary-tree-preorder-traversal`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

/-- Length of a vector built with `Vec.from` equals the length of the list. -/
theorem vecFrom_length {α : Type*} (l : List α) (h : l.length ≤ Usize.max) :
    (alloc.vec.Vec.from l h).length = l.length := by
  simp [Aeneas.Std.alloc.vec.Vec.length]

/-- `U32.max ≤ Usize.max` on the target architecture. -/
theorem U32_le_Usize : U32.max ≤ Usize.max := by
  rw [Aeneas.Std.U32.max_eq, Aeneas.Std.Usize.max_def, Usize.numBits_eq]
  have h := System.Platform.le_numBits
  calc (4294967295 : Nat) = 2 ^ 32 - 1 := by norm_num
    _ ≤ 2 ^ System.Platform.numBits - 1 := by
        apply Nat.sub_le_sub_right
        exact Nat.pow_le_pow_right (by norm_num) h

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
    have key : ∀ (t : Aegis.PreorderTraversal.Tree)
        (out : alloc.vec.Vec Aeneas.Std.I64),
        out.length + nodeCount t ≤ U32.max →
        ∃ r : alloc.vec.Vec Aeneas.Std.I64,
          Aegis.PreorderTraversal.preorder_helper t out = ok r ∧
          r.length = out.length + nodeCount t := by
      intro t out hsz
      induction t generalizing out with
      | Null =>
        refine ⟨out, ?_, ?_⟩
        · show Aegis.PreorderTraversal.preorder_helper Tree.Null out = ok out
          unfold Aegis.PreorderTraversal.preorder_helper
          rfl
        · simp [nodeCount]
      | Node v left right ihl ihr =>
        -- push out v succeeds because the size bound holds
        have hbound : out.length + 1 ≤ U32.max := by
          have h := hsz
          simp only [nodeCount] at h
          omega
        have hlenEq : out.val.length = out.length := rfl
        have hcond : (decide ((out.val.length + 1 : Nat) ≤ U32.max) ||
            decide ((out.val.length + 1 : Nat) ≤ Usize.max)) = true := by
          rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          left
          rw [hlenEq]
          exact hbound
        set w : alloc.vec.Vec Aeneas.Std.I64 :=
          alloc.vec.Vec.from (out.val.concat v)
            (by
              have hUsize : (out.val.concat v).length ≤ Usize.max := by
                simp only [List.length_concat, hlenEq]
                have := U32_le_Usize
                have h := hsz
                simp only [nodeCount] at h
                omega
              exact hUsize) with hwdef
        have hw : alloc.vec.Vec.push out v = ok w := by
          unfold Aeneas.Std.alloc.vec.Vec.push
          rw [dif_pos hcond]
        have hwlen : w.length = out.length + 1 := by
          rw [hwdef, vecFrom_length, List.length_concat, hlenEq]
        obtain ⟨r1, hr1, hr1len⟩ := ihl w (by
          have h := hsz
          simp only [nodeCount] at h
          omega)
        have e1 : r1.length = out.length + 1 + nodeCount left := by
          rw [hr1len, hwlen]
        obtain ⟨r2, hr2, hr2len⟩ := ihr r1 (by
          have h := hsz
          simp only [nodeCount] at h
          rw [e1]
          omega)
        refine ⟨r2, ?_, ?_⟩
        · show Aegis.PreorderTraversal.preorder_helper (Tree.Node v left right) out = ok r2
          unfold Aegis.PreorderTraversal.preorder_helper
          show (alloc.vec.Vec.push out v) >>= (fun out1 =>
            preorder_helper left out1 >>= fun out2 => preorder_helper right out2) = ok r2
          rw [hw, bind_tc_ok, hr1, bind_tc_ok, hr2]
        · have e1 : r1.length = out.length + 1 + nodeCount left := by
            rw [hr1len, hwlen]
          rw [hr2len, e1]
          simp only [nodeCount]
          omega
    have hfinal : (alloc.vec.Vec.new Aeneas.Std.I64).length + nodeCount root ≤ U32.max := by
      have hlen0 : (alloc.vec.Vec.new Aeneas.Std.I64).length = 0 := rfl
      rw [hlen0]
      have hs : nodeCount root ≤ 100 := hsize
      have hbig : (100 : Nat) ≤ U32.max := by rw [Aeneas.Std.U32.max_eq]; norm_num
      omega
    obtain ⟨r, hr⟩ := key root _ hfinal
    exact ⟨r, hr.1⟩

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
