import Aegis.InorderTraversal.Code.Funs
import Aeneas

/-
Proof of `spec_3` (binary-tree-inorder-traversal).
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

end AegisSpec.InorderTraversal

section -- inlined from Aegis.InorderTraversal.InorderHelpers

/-!
Helper lemmas reasoning about the Aeneas-generated `inorder` / `inorder_loop`
definitions used by `Aegis.InorderTraversal`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.InorderTraversal

/-- Injectivity of the `ok` constructor on results. -/
theorem ok_inj {α : Type u} {a b : α}
    (h : (ok a : Aeneas.Std.Result α) = ok b) : a = b := by
  have := congrArg (· >>= fun x => (ok x : Aeneas.Std.Result α)) h
  simpa using this

namespace AegisDev.InorderHelpers


/-- `Usize.numBits` is either `32` or `64`, hence at least `32`. -/
theorem three2_le_numBits : 32 ≤ UScalarTy.Usize.numBits := by
  have h : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [h]
  rcases System.Platform.numBits_eq with h | h <;> omega

/-- The maximum value of `Usize` is strictly less than `2 ^ numBits`. -/
theorem cMax_lt_two_pow_numBits :
    Aeneas.Std.UScalar.cMax UScalarTy.Usize < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : Aeneas.Std.UScalar.cMax UScalarTy.Usize = UScalar.rMax UScalarTy.U32 := rfl
  have h3 : Aeneas.Std.UScalar.rMax UScalarTy.U32 = 4294967295 := by decide
  have h2 : 32 ≤ UScalarTy.Usize.numBits := three2_le_numBits
  rw [h1, h3]
  calc (4294967295 : ℕ) < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h2

/-- The scalar increment in the Result monad reduces to `ok` of the sum,
when there is no overflow. -/
theorem scalar_inc_eq (i : Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Aeneas.Std.Result (UScalar UScalarTy.Usize)) =
      ok (⟨i.val + 1, h⟩ : UScalar UScalarTy.Usize) := by
  show Aeneas.Std.UScalar.tryMk UScalarTy.Usize (i.val + 1) = _
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.check_bounds
  rw [dif_pos (by simpa using h)]
  rfl

/-- The underlying list of `Vec.from l h` is `l`. -/
theorem vecFrom_val {α : Type u} (l : List α) (h : l.length ≤ Aeneas.Std.Usize.max) :
    (Aeneas.Std.alloc.vec.Vec.from (α := α) l h).val = l := by
  unfold Aeneas.Std.alloc.vec.Vec.from
  simp [Aeneas.Std.alloc.vec.Vec.val]

/-- `push` appends the element when the result fits in the size bound. -/
theorem push_val {α : Type u} (v : alloc.vec.Vec α) (x : α)
    (hbound : v.val.length + 1 ≤ Aeneas.Std.Usize.max) :
    ∃ s : alloc.vec.Vec α,
      alloc.vec.Vec.push v x = ok s ∧ s.val = v.val ++ [x] := by
  have hp : (decide (v.val.length + 1 ≤ Aeneas.Std.U32.max) ||
      decide (v.val.length + 1 ≤ Aeneas.Std.Usize.max)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr hbound
  unfold Aeneas.Std.alloc.vec.Vec.push
  simp only
  rw [dif_pos hp]
  refine ⟨_, rfl, ?_⟩
  have := vecFrom_val (α := α) (v.val.concat x) (by simp; omega)
  simpa [List.concat_eq_append] using this

/-- `index` returns the element when the index is in bounds. -/
theorem index_eq {rv : alloc.vec.Vec Std.I64} (i : Usize) (h : i.val < rv.len) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) rv i
      = ok (rv.val[i.val]) := by
  unfold Aeneas.Std.alloc.vec.Vec.index
  show (rv.slice).index_usize i = ok (rv.val[i.val])
  unfold Aeneas.Std.Slice.index_usize
  unfold Aeneas.Std.instGetElem?SliceUsizeLtNatValLengthVal
  have hge : rv.slice[i]? = some (rv.val[i.val]) := by
    show rv.val[i.val]? = some (rv.val[i.val])
    exact List.getElem?_eq_getElem h
  rw [hge]

/-- The loop, started at index `i`, appends the tail `rv.val.drop i` to `out`. -/
theorem loop_val :
    ∀ (n : Nat) (out : alloc.vec.Vec Std.I64) (rv : alloc.vec.Vec Std.I64) (i : Usize),
      rv.len - i.val = n → out.val.length + (rv.len - i.val) ≤ Aeneas.Std.Usize.max →
      ∃ s : alloc.vec.Vec Std.I64,
        inorder_loop out rv i = ok s ∧ s.val = out.val ++ rv.val.drop i.val := by
  intro n
  induction n with
  | zero =>
    intro out rv i hi hb
    -- i ≥ rv.len so drop is empty; loop returns ok out
    refine ⟨out, ?_, ?_⟩
    · have hge : rv.len ≤ i.val := by omega
      unfold Aegis.InorderTraversal.inorder_loop
      rw [Aeneas.Std.loop.eq_1]
      simp only [Aegis.InorderTraversal.inorder_loop.body]
      have hcond : ¬ (i < rv.len) := by
        intro hlt
        have : i.val < rv.len := hlt
        omega
      rw [if_neg hcond]
      show (pure (done out) :
          Aeneas.Std.Result (ControlFlow (alloc.vec.Vec Std.I64 × Usize) (alloc.vec.Vec Std.I64)))
          >>= _ = ok out
      simp
    · have hge : rv.len ≤ i.val := by omega
      have hd : rv.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using hge)
      rw [hd, List.append_nil]
  | succ m ih =>
    intro out rv i hi hb
    have hlt : i.val < rv.len := by omega
    have hcond : i < rv.len := by show i.val < rv.len; exact hlt
    unfold Aegis.InorderTraversal.inorder_loop
    rw [Aeneas.Std.loop.eq_1]
    simp only [Aegis.InorderTraversal.inorder_loop.body]
    rw [if_pos hcond]
    -- reduce the inner do block: index, push, increment
    have hbound_push : out.val.length + 1 ≤ Aeneas.Std.Usize.max := by
      have : rv.len - i.val ≥ 1 := by omega
      omega
    have i2eq := index_eq (rv := rv) i hlt
    obtain ⟨out1, out1eq, out1val⟩ := push_val out (rv.val[i.val]) hbound_push
    -- the index `i` is in bounds so the increment has no overflow
    have hbound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have hlen : rv.len.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax rv.len
      omega
    -- reduce the inner do block: rewrite index then push
    rw [i2eq]
    simp only [bind_ok]
    rw [out1eq]
    simp only [bind_ok]
    rw [scalar_inc_eq i hbound]
    simp only [bind_ok]
    -- now the goal is about `inorder_loop out1 rv ⟨i.val+1, hbound⟩`
    have hi' : rv.len - (⟨i.val + 1, hbound⟩ : Usize).val = m := by
      show rv.len - (i.val + 1) = m; omega
    have hb' : out1.val.length + (rv.len - (⟨i.val + 1, hbound⟩ : Usize).val) ≤
        Aeneas.Std.Usize.max := by
      show out1.val.length + (rv.len - (i.val + 1)) ≤ Aeneas.Std.Usize.max
      rw [out1val, List.length_append, List.length_cons, List.length_nil]; omega
    obtain ⟨s, hs1, hs2⟩ := ih out1 rv ⟨i.val + 1, hbound⟩ hi' hb'
    refine ⟨s, ?_, ?_⟩
    · exact hs1
    · rw [hs2, out1val]
      -- list identity: (out ++ [rv[i]]) ++ drop (i+1) = out ++ drop i
      rw [List.append_assoc]
      congr 1
      -- goal: [rv[i]] ++ drop (i+1) = drop i
      have hds : rv.val.drop i.val = rv.val[i.val] :: rv.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hds, List.cons_append]
      rfl

/-- If a bind in the Result monad yields `ok`, the first component must have
been `ok`. -/
theorem bind_eq_ok {α β : Type u} (m : Aeneas.Std.Result α) (f : α → Aeneas.Std.Result β)
    (x : β) (h : (m >>= f) = ok x) : ∃ a : α, m = ok a := by
  cases m with
  | ret a => exact ⟨a, rfl⟩
  | div => simp at h
  | vis i k => simp at h

end AegisDev.InorderHelpers

/-- Inorder list mirror definition (matches `inorderList` in `Specs.lean`). -/
def inorderList' : Tree → List Std.I64
  | Tree.Null => []
  | Tree.Node v l r => inorderList' l ++ [v] ++ inorderList' r

/-- Number of nodes in a `Tree`. -/
def treeNodeCount : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + treeNodeCount l + treeNodeCount r

/-- The length of the inorder list equals the number of nodes. -/
theorem length_inorderList'_le (t : Tree) :
    (inorderList' t).length ≤ treeNodeCount t := by
  induction t with
  | Null => simp [inorderList', treeNodeCount]
  | Node v l r ihl ihr =>
    simp only [inorderList', treeNodeCount, List.length_append, List.length_cons,
      List.length_nil]
    omega

/-- Characterisation of `inorder` as a list. -/
theorem inorder_val (root : Tree)
    (hb : treeNodeCount root ≤ Aeneas.Std.Usize.max) :
    ∀ (r : alloc.vec.Vec Std.I64),
      inorder root = ok r → r.val = inorderList' root := by
  induction root with
  | Null =>
    intro r hr
    simp only [inorder] at hr
    have hrval : r = alloc.vec.Vec.new Std.I64 := ok_inj hr.symm
    have : r.val = [] := by rw [hrval]; rfl
    rw [this]; rfl
  | Node v l r ihl ihr =>
    intro res hres
    have hcount : treeNodeCount (Tree.Node v l r) = 1 + treeNodeCount l + treeNodeCount r := rfl
    have hbl : treeNodeCount l ≤ Aeneas.Std.Usize.max := by omega
    have hbr : treeNodeCount r ≤ Aeneas.Std.Usize.max := by omega
    -- unfold the fixpoint on the Node constructor
    rw [inorder.eq_def] at hres
    -- reduce the match on the Node constructor (definitionally a do-block)
    have hr' : (inorder l >>= fun out =>
        out.push v >>= fun out1 =>
          inorder r >>= fun rv => inorder_loop out1 rv 0#usize) = ok res := hres
    -- the outer bind must come from `inorder l = ok a`
    obtain ⟨a, ha⟩ := AegisDev.InorderHelpers.bind_eq_ok (inorder l) _ res hr'
    have hav : a.val = inorderList' l := ihl hbl a ha
    -- rewrite `inorder l = ok a` into hr' and simplify the bind
    rw [ha] at hr'
    simp only [bind_tc_ok] at hr'
    -- now hr' : (push a v >>= fun out1 => inorder r >>= ...) = ok r
    -- bound for the push
    have hbound_push : a.val.length + 1 ≤ Aeneas.Std.Usize.max := by
      have hlen : a.val.length ≤ treeNodeCount l := by
        rw [hav]; exact length_inorderList'_le l
      have hb' : 1 + treeNodeCount l + treeNodeCount r ≤ Aeneas.Std.Usize.max := hb
      omega
    obtain ⟨out1', out1eq, out1val⟩ := AegisDev.InorderHelpers.push_val a v hbound_push
    -- rewrite the push result into hr'
    rw [out1eq] at hr'
    simp only [bind_tc_ok] at hr'
    -- now hr' : (inorder r >>= fun rv => loop out1' rv 0) = ok r
    obtain ⟨rv, hrv⟩ := AegisDev.InorderHelpers.bind_eq_ok (inorder r) _ res hr'
    have hrvval : rv.val = inorderList' r := ihr hbr rv hrv
    -- rewrite `inorder r = ok rv` into hr' to expose the loop call
    rw [hrv] at hr'
    simp only [bind_tc_ok] at hr'
    -- now hr' : loop out1' rv 0 = ok res
    -- bound for loop
    have havl : a.val.length = (inorderList' l).length := by rw [hav]
    have hbound_loop : out1'.val.length + (rv.len - (0#usize).val) ≤ Aeneas.Std.Usize.max := by
      have hl1 : out1'.val.length = (inorderList' l).length + 1 := by
        rw [out1val, List.length_append, List.length_cons, List.length_nil, havl]
      have hl2 : rv.val.length = (inorderList' r).length := by rw [hrvval]
      have hle1 := length_inorderList'_le l
      have hle2 := length_inorderList'_le r
      have hb' : 1 + treeNodeCount l + treeNodeCount r ≤ Aeneas.Std.Usize.max := hb
      have hl1' : (inorderList' l).length ≤ treeNodeCount l := hle1
      have hl2' : rv.val.length ≤ treeNodeCount r := by rw [hrvval]; exact hle2
      have hrvlen : rv.len = rv.val.length := rfl
      omega
    obtain ⟨s, hs1, hs2⟩ :=
      AegisDev.InorderHelpers.loop_val rv.len out1' rv 0#usize (by simp) hbound_loop
    -- combine: loop out1' rv 0 = ok res and = ok s
    have hrs : s = res := ok_inj (hs1.symm.trans hr')
    have hrv0 : rv.val.drop (0#usize).val = rv.val := by simp
    -- compute res.val
    have : res.val = s.val := by rw [← hrs]
    rw [this, hs2, out1val, hrv0, hav, hrvval]
    -- goal: (inorderList' l ++ [v]) ++ inorderList' r = inorderList' (Node v l r)
    rfl

theorem traversal_eq (root : Tree) (r : alloc.vec.Vec Std.I64) :
    inorder_traversal root = ok r ↔ inorder root = ok r := by
  constructor <;> intro h <;> exact h

theorem Usize_numBits_ge : 32 ≤ Usize.numBits := by
  rw [Usize.numBits_def]
  exact AegisDev.InorderHelpers.three2_le_numBits

theorem Usize_max_eq : Aeneas.Std.Usize.max = 2 ^ Usize.numBits - 1 := by
  simp only [Aeneas.Std.Usize.max]

/-- `100` is at most the maximum value of `Usize`. -/
theorem le_hundred_le_Usize_max :
    (100 : Nat) ≤ Aeneas.Std.Usize.max := by
  rw [Usize_max_eq]
  have h : (100 : Nat) ≤ 2 ^ 32 - 1 := by norm_num
  calc (100 : Nat) ≤ 2 ^ 32 - 1 := h
    _ ≤ 2 ^ Usize.numBits - 1 := by
        apply Nat.sub_le_sub_right
        exact Nat.pow_le_pow_right (by norm_num) Usize_numBits_ge

end -- Aegis.InorderTraversal.InorderHelpers

namespace AegisSpec.InorderTraversal

/-- Counting lemma: the number of occurrences of `x` in the inorder list of a
tree equals `treeValueCount x`. -/
theorem listValueCount_inorderList' (x : Int) (t : Tree) :
    listValueCount x (inorderList' t) = treeValueCount x t := by
  induction t with
  | Null => rfl
  | Node v l r ihl ihr =>
    show listValueCount x (inorderList' l ++ [v] ++ inorderList' r)
        = (if v.val = x then 1 else 0) + treeValueCount x l + treeValueCount x r
    simp only [listValueCount, List.countP_append, List.countP_cons, List.countP_nil]
    have hl : List.countP (fun w => w.val == x) (inorderList' l) = treeValueCount x l := ihl
    have hr : List.countP (fun w => w.val == x) (inorderList' r) = treeValueCount x r := ihr
    rw [hl, hr]
    rcases eq_or_ne (v.val : Int) x with hv | hv
    · have hb : ((v.val : Int) == x) = true := by simp [hv]
      rw [if_pos hv, if_pos hb]; omega
    · have hb : ¬ ((v.val : Int) == x) := by simp [hv]
      rw [if_neg hv, if_neg hb]; omega

/-- `treeNodeCount` (from the helper module) agrees with the local `nodeCount`. -/
theorem treeNodeCount_eq_nodeCount (t : Tree) :
    treeNodeCount t = nodeCount t := by
  induction t with
  | Null => rfl
  | Node v l r ihl ihr => simp only [treeNodeCount, nodeCount]; omega

theorem spec_3 (root : Tree) (h : problemConstraints root) :
    ∀ r : alloc.vec.Vec I64,
      inorder_traversal root = ok r →
        ∀ x : Int, listValueCount x r.val = treeValueCount x root := by
  intro r hres x
  -- unfold the traversal to the `inorder` fixpoint
  rw [traversal_eq] at hres
  -- bound on the number of nodes
  have hbound : treeNodeCount root ≤ Aeneas.Std.Usize.max := by
    have hle : nodeCount root ≤ 100 := h.2.1
    rw [treeNodeCount_eq_nodeCount]
    have h100 : (100 : Nat) ≤ Aeneas.Std.Usize.max := le_hundred_le_Usize_max
    omega
  -- the underlying list of r is the inorder list of root
  have hval : r.val = inorderList' root :=
    inorder_val root hbound r hres
  rw [hval]
  exact listValueCount_inorderList' x root

set_option pp.all true in
#print Aeneas.Std.alloc.vec.Vec.push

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
