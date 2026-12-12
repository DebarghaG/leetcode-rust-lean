import Aegis.InorderTraversal.Code.Funs

/-
Proof of `spec_10` (binary-tree-inorder-traversal).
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

namespace AegisSpec.InorderTraversal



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
  sorry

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

/-- Subtree decomposition: if `Node w L R` is a subtree of `t`, then the inorder
    list of `t` contains `inorderList L ++ [w] ++ inorderList R` as a contiguous
    segment. -/
theorem inorder_subtree_decomp : ∀ (t : Tree) (w : I64) (L R : Tree),
    IsSubtreeOf (Tree.Node w L R) t →
      ∃ P Q : List I64,
        inorderList t = P ++ inorderList L ++ [w] ++ inorderList R ++ Q := by
  intro t
  induction t with
  | Null =>
    intro w L R hsub
    -- IsSubtreeOf on Null forces sub = Null, contradiction with Node
    exact absurd hsub (by simp [IsSubtreeOf])
  | Node v a b IHl IHr =>
    intro w L R hsub
    -- IsSubtreeOf on Node: sub = Node v a b, or subtree of a, or subtree of b
    rcases hsub with heq | hla | hrb
    · -- Node w L R = Node v a b, so w=v, L=a, R=b
      rw [Tree.Node.injEq] at heq
      obtain ⟨hw, hL, hR⟩ := heq
      subst hw; subst hL; subst hR
      refine ⟨[], [], ?_⟩
      simp only [inorderList]
      ac_rfl
    · -- subtree of left child a
      obtain ⟨P, Q, hPQ⟩ := IHl w L R hla
      refine ⟨P, Q ++ [v] ++ inorderList b, ?_⟩
      simp only [inorderList]
      rw [hPQ]
      ac_rfl
    · -- subtree of right child b
      obtain ⟨P, Q, hPQ⟩ := IHr w L R hrb
      refine ⟨inorderList a ++ [v] ++ P, Q, ?_⟩
      simp only [inorderList]
      rw [hPQ]
      ac_rfl

theorem spec_10_neg :
    ¬ (∀ (root : Tree) (h : problemConstraints root), ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r →
        ∀ (w : I64) (L R : Tree),
          IsSubtreeOf (Tree.Node w L R) root →
            ∃ P Q : List I64, r.val = P ++ inorderList L ++ [w] ++ inorderList R ++ Q) := by
  sorry

/-! ### Helper lemmas about the Aeneas vector operations -/

open Aeneas.Std

/-- The index operation returns the element at the given in-bounds index. -/
theorem index_eq_ok (rv : alloc.vec.Vec Std.I64) (i : Std.Usize)
    (h : (i : Nat) < rv.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) rv i
      = ok (rv.val[(i:Nat)]!) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
    core.slice.index.Usize.index
  show rv.index_usize i = ok (rv.val[(i:Nat)]!)
  unfold Aeneas.Std.alloc.vec.Vec.index_usize
  rcases hcase : rv.val[(i:Nat)]? with _ | x
  · rw [List.getElem?_eq_getElem h] at hcase
    exact absurd hcase (by simp)
  · have hx : x = rv.val[(i:Nat)]! := (List.getElem!_of_getElem? hcase).symm
    show ok x = ok (rv.val[(i:Nat)]!)
    rw [hx]

/-- The underlying list of `Slice.from l h` is `l`. -/
theorem slice_from_val {l : List Std.I64} (h : l.length ≤ Usize.max) :
    ((⟨Slice.from l h⟩ : alloc.vec.Vec Std.I64) : List Std.I64) = l := by
  show (⟨Slice.from l h⟩ : alloc.vec.Vec Std.I64).val = l
  unfold Aeneas.Std.alloc.vec.Vec.val Aeneas.Std.Slice.val Aeneas.Std.Slice.from
  exact Aeneas.Data.ListN.ListN.from_to_inverse

/-- The push operation appends an element to the underlying list. -/
theorem push_val {v : alloc.vec.Vec Std.I64} {x : Std.I64} {out1 : alloc.vec.Vec Std.I64}
    (h : v.push x = ok out1) : out1.val = v.val ++ [x] := by
  rw [Aeneas.Std.alloc.vec.Vec.push] at h
  split at h
  · simp only [Result.ok.injEq] at h
    subst h
    unfold Aeneas.Std.alloc.vec.Vec.from
    calc ((⟨Slice.from (v.val.concat x) _⟩ : alloc.vec.Vec Std.I64) : List Std.I64)
        = v.val.concat x := slice_from_val _
      _ = v.val ++ [x] := List.concat_eq_append
  · exact absurd h (by simp)

/-- One unfolding step of the loop (equation lemma). -/
theorem inorder_loop_eq (out rv : alloc.vec.Vec Std.I64) (i : Std.Usize) :
    Aegis.InorderTraversal.inorder_loop out rv i =
      (do
        let r ← Aegis.InorderTraversal.inorder_loop.body rv out i
        match r with
          | ControlFlow.cont x => Aegis.InorderTraversal.inorder_loop x.1 rv x.2
          | ControlFlow.done x => ok x) := by
  conv_lhs => rw [show Aegis.InorderTraversal.inorder_loop out rv i
    = Aeneas.Std.loop
        (fun p => match p with
          | (out1, i1) => Aegis.InorderTraversal.inorder_loop.body rv out1 i1)
        (out, i) from rfl]
  unfold Aeneas.Std.loop Aegis.InorderTraversal.inorder_loop
  simp only []
  congr 1
  funext r
  cases r <;> rfl

theorem push_always (v : alloc.vec.Vec Std.I64) (x : Std.I64)
    (hb : v.val.length + 1 ≤ Usize.max) :
    ∃ w : alloc.vec.Vec Std.I64, v.push x = ok w := by
  unfold Aeneas.Std.alloc.vec.Vec.push
  have hdec : (decide ((v.val.length + 1) ≤ U32.max) || decide ((v.val.length + 1) ≤ Usize.max))
      = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    right
    exact hb
  rw [dif_pos hdec]
  exact ⟨_, rfl⟩




example (rv out : alloc.vec.Vec Std.I64) (i : Std.Usize) :
    Aegis.InorderTraversal.inorder_loop.body rv out i =
      (do
        let i1 := alloc.vec.Vec.len rv
        if i < i1
        then
          let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
            rv i
          let out1 ← alloc.vec.Vec.push out i2
          let i3 ← i + 1#usize
          ok (ControlFlow.cont (out1, i3))
        else ok (ControlFlow.done out)) := by
  rfl

/-- The Nat value of the scalar literal `1#usize`. -/
theorem uscalar_one_nat : ((1#usize : Std.Usize) : Nat) = 1 := by
  rfl

/-- The zero scalar of type `Std.Usize`. -/
def usizeZero : Std.Usize := 0#usize

theorem usizeZero_nat : ((usizeZero : Std.Usize) : Nat) = 0 := by
  rfl

/-- `tryMk` succeeds with value `x` when `x < 2^numBits`. -/
theorem uscalar_tryMk_eq (x : Nat) (h : x < 2 ^ UScalarTy.Usize.numBits) :
    (UScalar.tryMk UScalarTy.Usize x) = ok (UScalar.ofNatCore (ty := UScalarTy.Usize) x h) := by
  show Aeneas.Std.Result.ofOption (UScalar.tryMkOpt UScalarTy.Usize x) _ = _
  unfold Aeneas.Std.UScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · show UScalar.check_bounds UScalarTy.Usize x = true
    unfold Aeneas.Std.UScalar.check_bounds
    rw [decide_eq_true_eq]
    exact h

theorem cMax_u32_lt_two_pow :
    UScalar.cMax UScalarTy.Usize < 2 ^ UScalarTy.Usize.numBits := by
  unfold Aeneas.Std.UScalar.cMax Aeneas.Std.UScalar.rMax
  show (U32.rMax : ℕ) < 2 ^ UScalarTy.Usize.numBits
  unfold Aeneas.Std.U32.rMax
  rw [UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num

/-- `Usize.max + 1 = 2^numBits`. -/
theorem uMax_succ_eq_pow :
    Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by
  rw [UScalarTy.Usize_numBits_eq]
  exact Usize.max_succ_eq_pow

/-- `101 ≤ Usize.max`. -/
theorem hundred_le_uMax : (101 : Nat) ≤ Usize.max := by
  have h := uMax_succ_eq_pow
  have hge : (128 : Nat) ≤ 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
  omega

/-- The Nat value produced by `ofNatCore`. -/
theorem uscalar_ofNatCore_nat (x : Nat) (h : x < 2 ^ UScalarTy.Usize.numBits) :
    (((UScalar.ofNatCore (ty := UScalarTy.Usize) x h) : Std.Usize) : Nat) = x := by
  rfl

/-- The Nat value of `a + 1#usize` when there is no wraparound. -/
theorem uscalar_add_one_eq (a : Std.Usize) (ha : (a : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ((a + 1#usize : Result (UScalar UScalarTy.Usize)))
      = ok (UScalar.ofNatCore (ty := UScalarTy.Usize) ((a : Nat) + 1) ha) := by
  show UScalar.add a (1#usize) = ok _
  unfold Aeneas.Std.UScalar.add
  rw [uscalar_one_nat, uscalar_tryMk_eq]

/-- The body computation in the in-bounds case. -/
theorem inorder_loop_body_in_bounds (rv out : alloc.vec.Vec Std.I64) (i : Std.Usize)
    (hlt : (i : Nat) < rv.val.length) (hob : out.val.length + 1 ≤ Usize.max) :
    ∃ out1 : alloc.vec.Vec Std.I64, ∃ j : Std.Usize,
      Aegis.InorderTraversal.inorder_loop.body rv out i
        = ok (ControlFlow.cont (out1, j)) ∧
          out1.val = out.val ++ [rv.val[(i:Nat)]!] ∧
          (j : Nat) = (i : Nat) + 1 := by
  have hlen : rv.len = rv.val.length := rfl
  have hcnd : i < rv.len := by
    show (i : Nat) < rv.val.length
    exact_mod_cast hlt
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
      rv i = ok (rv.val[(i:Nat)]!) := index_eq_ok rv i hlt
  obtain ⟨out1, hout1⟩ := push_always out (rv.val[(i:Nat)]!) hob
  -- the no-wraparound bound for i+1
  have hbnd : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have h1 : (i : Nat) < Usize.max := lt_of_lt_of_le hlt (by
      calc rv.val.length ≤ Usize.max := alloc.vec.Vec.len_ineq rv
        _ = Usize.max := rfl)
    have h2 := uMax_succ_eq_pow
    omega
  refine ⟨out1, UScalar.ofNatCore (ty := UScalarTy.Usize) ((i : Nat) + 1) hbnd, ?_, ?_, ?_⟩
  · show Aegis.InorderTraversal.inorder_loop.body rv out i = _
    unfold Aegis.InorderTraversal.inorder_loop.body
    simp only [if_pos hcnd]
    rw [hidx]
    simp only [bind_ok]
    rw [hout1, uscalar_add_one_eq i hbnd]
    simp only [bind_ok]
  · exact push_val hout1
  · exact uscalar_ofNatCore_nat _ _

/-- The body computation in the out-of-bounds case. -/
theorem inorder_loop_body_out_of_bounds (rv out : alloc.vec.Vec Std.I64) (i : Std.Usize)
    (hge : ¬ ((i : Nat) < rv.val.length)) :
    Aegis.InorderTraversal.inorder_loop.body rv out i = ok (ControlFlow.done out) := by
  have hlen : rv.len = rv.val.length := rfl
  have hge' : ¬ (i < rv.len) := by
    intro hc
    apply hge
    have hc2 : (i : Nat) < (rv.len : Nat) := by exact_mod_cast hc
    rw [← hlen]; exact hc2
  unfold Aegis.InorderTraversal.inorder_loop.body
  simp only [if_neg hge']



/-- Correctness of the loop: it appends the suffix `rv.val.drop i` to `out.val`. -/
theorem inorder_loop_spec :
    ∀ (n : Nat) (out rv : alloc.vec.Vec Std.I64) (i : Std.Usize),
      rv.val.length - (i : Nat) = n →
      ∀ r : alloc.vec.Vec Std.I64,
      Aegis.InorderTraversal.inorder_loop out rv i = ok r →
      r.val = out.val ++ rv.val.drop (i : Nat) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro out rv i hlen r hloop
    rw [inorder_loop_eq] at hloop
    by_cases hlt : (i : Nat) < rv.val.length
    · -- in-bounds case: body indexes and pushes
      have hlen : rv.len = rv.val.length := rfl
      have hcnd : i < rv.len := by
        show (i : Nat) < rv.val.length; exact_mod_cast hlt
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
          rv i = ok (rv.val[(i:Nat)]!) := index_eq_ok rv i hlt
      -- unfold one step
      unfold Aegis.InorderTraversal.inorder_loop.body at hloop
      rw [if_pos hcnd, hidx] at hloop
      simp only [bind_ok] at hloop
      -- hloop : (let out1 ← push out (rv[i]!); let i3 ← i+1; ok (cont (out1,i3))) = ok r
      cases hp : alloc.vec.Vec.push out (rv.val[(i:Nat)]!) with
      | ret out1 =>
          rw [hp] at hloop
          simp only [bind_ok] at hloop
          -- no-wraparound bound for i+1
          have hbnd : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
            have h1 : (i : Nat) < Usize.max := lt_of_lt_of_le hlt
              (by calc rv.val.length ≤ Usize.max := alloc.vec.Vec.len_ineq rv)
            have h2 := uMax_succ_eq_pow
            omega
          -- resolve the increment
          have hinc : (i + 1#usize : Result (UScalar UScalarTy.Usize))
              = ok (UScalar.ofNatCore (ty := UScalarTy.Usize) ((i : Nat) + 1) hbnd) :=
            uscalar_add_one_eq i hbnd
          cases hincv : (i + 1#usize : Result (UScalar UScalarTy.Usize)) with
          | ret val =>
              rw [hincv] at hloop
              simp only [bind_ok] at hloop
              -- val = ofNatCore (i+1) since both equal i+1#usize
              have hval : val = UScalar.ofNatCore (ty := UScalarTy.Usize) ((i : Nat) + 1) hbnd := by
                have heq : ok val = ok (UScalar.ofNatCore (ty := UScalarTy.Usize) ((i : Nat) + 1) hbnd) := by
                  rw [← hincv, hinc]
                exact Result.ok_injective heq
              subst hval
              -- hloop : inorder_loop out1 rv (ofNatCore (i+1)) = ok r
              have hjnat : ((UScalar.ofNatCore (ty := UScalarTy.Usize) ((i : Nat) + 1) hbnd)
                  : Nat) = (i : Nat) + 1 := uscalar_ofNatCore_nat _ _
              have hsub : rv.val.length - ((UScalar.ofNatCore
                  (ty := UScalarTy.Usize) ((i : Nat) + 1) hbnd) : Nat) < n := by
                omega
              have hr := IH _ hsub out1 rv
                (UScalar.ofNatCore (ty := UScalarTy.Usize) ((i : Nat) + 1) hbnd)
                rfl r hloop
              have hout1 : out1.val = out.val ++ [rv.val[(i:Nat)]!] := push_val hp
              rw [hr, hout1, hjnat]
              have hdrop : rv.val.drop (i : Nat)
                  = rv.val[(i:Nat)]! :: rv.val.drop ((i : Nat) + 1) := by
                have hge : rv.val[(i:Nat)]! = rv.val[(i:Nat)] := by
                  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                  rfl
                rw [List.drop_eq_getElem_cons hlt, hge]
                rfl
              rw [hdrop]
              simp
          | vis e =>
              rw [hincv] at hloop
              simp at hloop
          | div =>
              rw [hincv] at hloop
              simp at hloop
      | vis e =>
          rw [hp] at hloop
          simp at hloop
      | div =>
          rw [hp] at hloop
          simp at hloop
    · -- out-of-bounds case: body returns done
      have hbody := inorder_loop_body_out_of_bounds rv out i hlt
      rw [hbody] at hloop
      simp only [bind_ok] at hloop
      -- hloop : ok out = ok r, so r = out
      have hr : r = out := by
        have h2 : ok out = ok r := hloop
        exact Result.ok_injective h2.symm
      rw [hr]
      -- goal: out.val = out.val ++ rv.val.drop i
      have : rv.val.drop (i : Nat) = [] := by
        apply List.drop_eq_nil_of_le
        omega
      rw [this, List.append_nil]

/-- Length of the inorder list equals the node count. -/
theorem length_inorderList : ∀ t : Tree, (inorderList t).length = nodeCount t := by
  intro t
  induction t with
  | Null => rfl
  | Node v l r IHl IHr =>
      simp only [inorderList, nodeCount, List.length_append, List.length_cons,
        List.length_nil, IHl, IHr]; ring

/-- The tree correctness lemma: the output of `inorder` on a tree with at most 100
    nodes is exactly its inorder sequence. -/
theorem inorder_spec : ∀ (t : Tree) (r : alloc.vec.Vec Std.I64),
    nodeCount t ≤ 100 → inorder t = ok r → r.val = inorderList t := by
  intro t
  induction t with
  | Null =>
    intro r _ h
    -- unfold inorder on Null
    have hstep : Aegis.InorderTraversal.inorder Tree.Null
        = ok (alloc.vec.Vec.new Std.I64) := by
      unfold Aegis.InorderTraversal.inorder; rfl
    rw [hstep] at h
    have hr : r = (alloc.vec.Vec.new Std.I64) := by
      have h2 : ok (alloc.vec.Vec.new Std.I64) = ok r := h
      exact Result.ok_injective h2.symm
    rw [hr]
    show (alloc.vec.Vec.new Std.I64).val = []
    rfl
  | Node v l r IHl IHr =>
    intro rr hbound h
    -- unfold one step of inorder on Node
    have hstep : Aegis.InorderTraversal.inorder (Tree.Node v l r) =
        (do
          let out ← Aegis.InorderTraversal.inorder l
          let out1 ← alloc.vec.Vec.push out v
          let rv_vals ← Aegis.InorderTraversal.inorder r
          Aegis.InorderTraversal.inorder_loop out1 rv_vals 0#usize) := by
      conv_lhs => unfold Aegis.InorderTraversal.inorder
    rw [hstep] at h
    -- the left subtree bound
    have hcl : nodeCount l ≤ 100 := by
      simp only [nodeCount] at hbound ⊢; omega
    have hcr : nodeCount r ≤ 100 := by
      simp only [nodeCount] at hbound ⊢; omega
    have h100 : (101 : Nat) ≤ Usize.max := hundred_le_uMax
    -- reduce the left bind
    cases hl : Aegis.InorderTraversal.inorder l with
    | ret out =>
        -- out.val = inorderList l
        have hlval : out.val = inorderList l := IHl out hcl hl
        rw [hl] at h
        simp only [bind_ok] at h
        -- push out v
        have hob : out.val.length + 1 ≤ Usize.max := by
          rw [hlval, length_inorderList]; omega
        cases hp : alloc.vec.Vec.push out v with
        | ret out1 =>
            rw [hp] at h
            simp only [bind_ok] at h
            cases hr : Aegis.InorderTraversal.inorder r with
            | ret rvv =>
                rw [hr] at h
                simp only [bind_ok] at h
                -- now h : inorder_loop out1 rvv 0 = ok rr
                have hout : out1.val = out.val ++ [v] := push_val hp
                have hrvv : rvv.val = inorderList r := IHr rvv hcr hr
                have hloop := inorder_loop_spec (rvv.val.length - (0:Nat)) out1
                  rvv usizeZero rfl rr h
                simp only [usizeZero_nat, Nat.sub_zero, List.drop_zero] at hloop
                -- combine
                rw [hloop, hout, hrvv, hlval]
                rfl
            | div =>
                rw [hr] at h
                simp at h
            | vis e =>
                rw [hr] at h
                simp at h
        | div =>
            rw [hp] at h
            simp at h
        | vis e =>
            rw [hp] at h
            simp at h
    | div =>
        rw [hl] at h
        simp at h
    | vis e =>
        rw [hl] at h
        simp at h

/-- Define inorder(Null) = [] and inorder(Node(w, A, B)) = inorder(A) ++ [w] ++ inorder(B). Whenever the function returns Ok r, for every subtree occurrence Node(w, L, R) of root there exist sequences P and Q such that r = P ++ inorder(L) ++ [w] ++ inorder(R) ++ Q.
  Preconditions: The tree root satisfies the problem constraints: 0 <= nodes(root) <= 100 and every node value v satisfies -100 <= v <= 100. -/
theorem spec_10 (root : Tree) (h : problemConstraints root) :
    ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r →
        ∀ (w : I64) (L R : Tree),
          IsSubtreeOf (Tree.Node w L R) root →
            ∃ P Q : List I64, r.val = P ++ inorderList L ++ [w] ++ inorderList R ++ Q := by
  intro r htr w L R hsub
  -- the traversal computes inorder root
  have hin : Aegis.InorderTraversal.inorder root = ok r := by
    have : Aegis.InorderTraversal.inorder_traversal root = Aegis.InorderTraversal.inorder root := rfl
    rw [this] at htr
    exact htr
  have hbound : nodeCount root ≤ 100 := h.2.1
  have hval : r.val = inorderList root := inorder_spec root r hbound hin
  obtain ⟨P, Q, hPQ⟩ := inorder_subtree_decomp root w L R hsub
  exact ⟨P, Q, by rw [hval, hPQ]⟩

end AegisSpec.InorderTraversal
