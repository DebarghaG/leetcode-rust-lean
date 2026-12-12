import Aegis.InorderTraversal.Code.Funs

/-
Proof of `spec_2` (binary-tree-inorder-traversal).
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

/-- Injectivity of the `ok` constructor of the (coinductive) `Result` type. -/
theorem result_ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b :=
  Aeneas.Std.Result.ok.injEq.mp h




namespace AegisSpec.InorderTraversal

run_cmd do
  let env ← Lean.getEnv
  for nm in env.constants.toList.map Prod.fst do
    let s := nm.toString
    if (s.splitOn "inorder_loop").length > 1 then
      Lean.logInfo s

/-- index_usize in bounds: it succeeds (returns some value) when in bounds. -/
theorem index_usize_ok_exists (v : alloc.vec.Vec Std.I64) (i : Std.Usize)
    (h : (i:Nat) < v.val.length) :
    ∃ val : Std.I64, v.index_usize i = ok val := by
  rw [alloc.vec.Vec.index_usize.eq_1]
  split
  · rename_i hnone
    exfalso
    rw [show (i:Nat) = UScalar.val i from rfl, alloc.vec.Vec.getElem?_Nat_eq] at hnone
    have hlist : (v.val)[(UScalar.val i)]? = some (v.val[(UScalar.val i)]'h) :=
      List.getElem?_eq_getElem h
    rw [hlist] at hnone
    exact absurd hnone (by simp)
  · rename_i x _heq
    exact ⟨x, rfl⟩

/-- If `push` succeeds, the result has length one more. -/
theorem push_ok_length (v : alloc.vec.Vec Std.I64) (x : Std.I64) {w : alloc.vec.Vec Std.I64}
    (hw : alloc.vec.Vec.push v x = ok w) :
    w.val.length = v.val.length + 1 := by
  unfold alloc.vec.Vec.push at hw
  by_cases hgood : (decide ((v.val.length : Nat) + 1 ≤ U32.max) || decide ((v.val.length : Nat) + 1 ≤ Usize.max)) = true
  · rw [dif_pos hgood] at hw
    have hvw := result_ok_inj hw.symm
    rw [hvw, alloc.vec.Vec.from_val, List.length_concat]
  · rw [dif_neg hgood] at hw
    exact absurd hw (by simp)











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
  intro root r hr
  unfold inorder_traversal at hr
  have hloop : ∀ (n : Nat) (out right : alloc.vec.Vec I64) (i : Std.Usize) (res : alloc.vec.Vec I64),
      (right.val.length : Nat) - (i : Nat) = n →
      Aegis.InorderTraversal.inorder_loop out right i = ok res →
      ((res.val.length : Nat) = (out.val.length : Nat) + ((right.val.length : Nat) - (i : Nat))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro out right i res hn hres
      rw [inorder_loop.eq_1, loop.eq_1] at hres
      unfold Aegis.InorderTraversal.inorder_loop.body at hres
      dsimp only at hres
      by_cases hlt : i < right.len
      · -- positive case: loop iterates
        rw [if_pos hlt] at hres
        -- the body computes: index right i, then push, then i+1, giving cont (push out i2, i+1)
        obtain ⟨i2, hi2⟩ := index_usize_ok_exists right i (by
          simpa [alloc.vec.Vec.len] using hlt)
        simp only [show (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) right i)
            = right.index_usize i from rfl] at hres
        rw [hi2] at hres
        simp only [bind_ok] at hres
        -- now hres : (push out i2 >>= fun out1 => (i+1 >>= fun i3 => ok (cont (out1,i3)))) >>= matchfn = ok res
        -- extract the actual push result from hres
        cases hpush : out.push i2 with
        | ret out1 =>
          -- push succeeded; next state is (out1, i+1)
          simp only [hpush, bind_ok] at hres
          -- hres : (do let i3 ← i + 1#usize; ok (cont (out1, i3))) >>= matchfn = ok res
          -- generalize the monadic index value
          generalize hval : (i + 1#usize : Result Std.Usize) = a at hres
          cases ha : a with
          | ret v =>
            -- the index computed to v; next state (out1, v)
            simp only [ha, bind_ok] at hres
            -- hres : loop (out1, v) = ok res
            have hnext : Aegis.InorderTraversal.inorder_loop out1 right v = ok res := hres
            -- the value v must equal i + 1 definitionally; record its coercion
            have hvval : (v : Nat) = (i : Nat) + 1 := by
              rw [ha] at hval
              -- hval : i + 1#usize = ok v ; unfold the monadic add
              have hadd : (i + 1#usize : Result Std.Usize)
                  = UScalar.tryMk Std.UScalarTy.Usize ((i : Nat) + 1) := rfl
              rw [hadd] at hval
              unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt at hval
              -- hval : ofOption (if bounds then some (ofNatCore ..) else none) overflow = ok v
              by_cases hb : decide (((i : Nat) + 1) < 2 ^ Std.UScalarTy.Usize.numBits) = true
              · rw [dif_pos hb] at hval
                -- hval : ofOption (some (ofNatCore ..)) overflow = ok v
                have hbound : ((i : Nat) + 1) < 2 ^ Std.UScalarTy.Usize.numBits := by
                  simpa using hb
                -- ofOption (some a) err reduces to ret a definitionally
                have hval' : (ok (UScalar.ofNatCore ((i : Nat) + 1) hbound) : Result Std.Usize)
                    = ok v := hval
                have hsome : (UScalar.ofNatCore ((i : Nat) + 1) hbound) = v :=
                  result_ok_inj hval'
                rw [← hsome]
                exact UScalar.ofNatCore_val_eq _
              · exfalso
                rw [dif_neg hb] at hval
                -- hval : ofOption none overflow = ok v, but ofOption none = fail
                simp at hval
            have hlen : out1.val.length = out.val.length + 1 :=
              push_ok_length out i2 hpush
            have hltt : (right.val.length : Nat) - (v : Nat) < n := by
              rw [hvval]
              have : (i : Nat) < right.val.length := by simpa [alloc.vec.Vec.len] using hlt
              omega
            have := ih _ hltt out1 right v res rfl hnext
            rw [hlen] at this
            have hge : (i : Nat) < right.val.length := by simpa [alloc.vec.Vec.len] using hlt
            omega
          | div =>
            -- index computation failed: contradiction
            simp only [ha, bind_div] at hres
            exact absurd hres (by simp)
          | vis e k =>
            simp only [ha, bind_vis] at hres
            exact absurd hres (by simp)
        | vis e k =>
          -- push returned a side-effect: contradiction with = ok res
          simp only [hpush, bind_vis] at hres
          exact absurd hres (by simp)
        | div =>
          -- push failed: then the whole computation fails, contradiction with = ok res
          simp only [hpush, bind_fail] at hres
          exact absurd hres (by simp)
      · -- negative case: inner block reduces to ok (done out), so res = out
        rw [if_neg hlt] at hres
        have hres' : res = out := by
          symm; simpa using hres
        rw [hres']
        have hge : (right.val.length : Nat) ≤ (i : Nat) := Nat.le_of_not_lt hlt
        have hz : (right.val.length : Nat) - (i : Nat) = 0 := Nat.sub_eq_zero_of_le hge
        rw [hz, Nat.add_zero]
  -- structural induction over the tree relating length of the result to nodeCount
  have aux : ∀ (node : Tree) (res : alloc.vec.Vec I64),
      Aegis.InorderTraversal.inorder node = ok res →
      res.val.length = nodeCount node := by
    intro node
    induction node with
    | Null =>
      intro res hres
      unfold Aegis.InorderTraversal.inorder at hres
      have h2 : (ok (alloc.vec.Vec.new Std.I64) : Result _) = ok res := hres
      have hres_eq : alloc.vec.Vec.new Std.I64 = res := result_ok_inj h2
      rw [← hres_eq]
      simp [nodeCount]
    | Node v l r ihl ihr =>
      intro res hres
      -- unfold inorder on the node and destructure the monadic chain
      unfold Aegis.InorderTraversal.inorder at hres
      -- case on the result of `inorder l`
      cases hl : Aegis.InorderTraversal.inorder l with
      | ret outl =>
        -- inorder l succeeded; bind reduces
        simp only [hl, bind_ok] at hres
        -- now hres : (push outl v >>= fun out1 => (inorder r >>= fun rv => inorder_loop out1 rv 0)) = ok res
        cases hpush : alloc.vec.Vec.push outl v with
        | ret out1 =>
          simp only [hpush, bind_ok] at hres
          -- hres : (inorder r >>= fun rv => inorder_loop out1 rv 0) = ok res
          cases hr' : Aegis.InorderTraversal.inorder r with
          | ret rv =>
            simp only [hr', bind_ok] at hres
            -- hres : inorder_loop out1 rv 0 = ok res
            have hlen_r : rv.val.length = nodeCount r := ihr rv hr'
            have hloop_res := hloop (rv.val.length - 0) out1 rv _ res rfl hres
            have hpush_len : out1.val.length = outl.val.length + 1 :=
              push_ok_length outl v hpush
            have hlen_l : outl.val.length = nodeCount l := ihl outl hl
            -- res.length = out1.length + rv.length = (outl.length+1) + nodeCount r
            -- nodeCount (Node v l r) = 1 + nodeCount l + nodeCount r
            have hzero : ((0#usize : Std.Usize) : Nat) = 0 := rfl
            show res.val.length = 1 + nodeCount l + nodeCount r
            omega
          | div => simp only [hr', bind_div] at hres; exact absurd hres (by simp)
          | vis e k => simp only [hr', bind_vis] at hres; exact absurd hres (by simp)
        | div => simp only [hpush, bind_fail] at hres; exact absurd hres (by simp)
        | vis e k => simp only [hpush, bind_vis] at hres; exact absurd hres (by simp)
      | div => simp only [hl, bind_div] at hres; exact absurd hres (by simp)
      | vis e k => simp only [hl, bind_vis] at hres; exact absurd hres (by simp)
  exact aux root r hr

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

/-- The function returns a result r (it does not fail).
  Preconditions: The number of nodes in root is between 0 and 100 inclusive. -/
theorem spec_7 (root : Tree) (h : nodeCountConstraint root) :
    ∃ r : alloc.vec.Vec I64, inorder_traversal root = ok r := by
  sorry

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
