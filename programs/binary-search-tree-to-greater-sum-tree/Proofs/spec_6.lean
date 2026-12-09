import Aegis.BstToGst.Code.Funs

/-
Proof of `spec_6` (binary-search-tree-to-greater-sum-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.BstToGst.bst_to_gst`

LeetCode problem `binary-search-tree-to-greater-sum-tree`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.BstToGst

open Aegis.BstToGst

inductive Move where

  | left : Move

  | right : Move
  deriving DecidableEq, Repr

def getAt : Tree → List Move → Tree
  | t, [] => t
  | Tree.Null, _ :: _ => Tree.Null
  | Tree.Node _ l _, Move.left :: p => getAt l p
  | Tree.Node _ _ r, Move.right :: p => getAt r p

def keyAt (t : Tree) (p : List Move) : Option Int :=
  match getAt t p with
  | Tree.Null => none
  | Tree.Node v _ _ => some v.val

def nodeKeys : Tree → List Int
  | Tree.Null => []
  | Tree.Node v l r => nodeKeys l ++ v.val :: nodeKeys r

def nodeCount : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => nodeCount l + 1 + nodeCount r

def IsBST : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r =>
    (∀ w ∈ nodeKeys l, w < v.val) ∧
      (∀ w ∈ nodeKeys r, v.val < w) ∧
        IsBST l ∧ IsBST r

def Occurs (t : Tree) (v : Int) : Prop := v ∈ nodeKeys t

def IsMaxKey (t : Tree) (v : Int) : Prop := ∀ w ∈ nodeKeys t, w ≤ v

def totalSum (t : Tree) : Int := (nodeKeys t).sum

def sumGreater (t : Tree) (v : Int) : Int :=
  ((nodeKeys t).filter (fun w => decide (v < w))).sum

def sumBetween (t : Tree) (lo hi : Int) : Int :=
  ((nodeKeys t).filter (fun w => decide (lo ≤ w ∧ w < hi))).sum

/-- The function returns a result r (it does not fail). For every finite path p of left/right moves from the root (the empty path denotes the root), the node at p in r is Null if and only if the node at p in root is Null. Moreover, for every non-null node u of root, if v is the key of u and p is the path of u, then the node at p in r is non-null and has key v + G(v), where G(v) is the sum of all keys w occurring in root with w > v (and G(v) = 0 if no such key exists).
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_1 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      (∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null) ∧
        (∀ (p : List Move) (v : Int), keyAt root p = some v →
          keyAt r p = some (v + sumGreater root v)) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      (∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null) ∧
        (∀ (p : List Move) (v : Int), keyAt root p = some v →
          keyAt r p = some (v + sumGreater root v))) := by
  sorry

/-- For every input satisfying the preconditions, the function returns a result r (an Ok value, not a failure); in particular there is no panic, out-of-bounds access, or 64-bit overflow.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_2 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r) := by
  sorry

/-- The function returns a result r such that for every finite path p of left/right moves from the root, the node at p in r is Null exactly when the node at p in root is Null (so r has the same pattern of present and absent children as root).
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_3 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null) := by
  sorry

/-- The function returns a result r such that for every non-null node u of root, if v is the key of u and u' is the node of r at the same path, then the key of u' is v + sum{ w | w is a key of some node of root and w > v } (the sum is 0 if no key is greater than v).
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_4 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        keyAt r p = some (v + sumGreater root v) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        keyAt r p = some (v + sumGreater root v)) := by
  sorry

/-- Let S be the sum of all keys of non-null nodes of root. The function returns a result r such that every key y of a non-null node of r satisfies 0 <= y <= S.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_5 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ y ∈ nodeKeys r, 0 ≤ y ∧ y ≤ totalSum root := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ y ∈ nodeKeys r, 0 ≤ y ∧ y ≤ totalSum root) := by
  sorry

/-! ## Helper lemmas for spec_6 -/

open Aegis.BstToGst

/-- `check_bounds` for `I64` evaluates to `true` for in-range integers. -/
theorem i64_check_bounds (x : ℤ) (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) :
    Aeneas.Std.IScalar.check_bounds IScalarTy.I64 x = true := by
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  unfold Aeneas.Std.IScalar.check_bounds
  rw [hnum]
  exact decide_eq_true_eq.mpr ⟨h1, h2⟩

/-- The underlying value of an integer coercion into `Std.I64` is the integer
    itself, when it is in range. -/
theorem i64_intCast_val (n : ℤ) (h1 : -(2:ℤ) ^ 63 ≤ n) (h2 : n < 2 ^ 63) :
    IScalar.val (ty := IScalarTy.I64) (↑n #iscalar) = n := by
  have hval : ∀ (x : BitVec (IScalarTy.I64.numBits)),
      IScalar.val (ty := IScalarTy.I64) (IScalar.mk x) = x.toInt := fun _ => rfl
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  have hstep : IScalar.val (ty := IScalarTy.I64) (↑n #iscalar)
      = ((Int.cast n : BitVec (IScalarTy.I64.numBits))).toInt := hval _
  rw [hstep, hnum, BitVec.toInt_intCast]
  -- `Int.bmod n (2^64) = n` for in-range n
  have hbmod : Int.bmod n (2 ^ 64) = n := by
    apply Int.bmod_eq_of_le
    · have h : ((2:Nat) ^ 64 : ℤ) = 2 ^ 64 := by norm_num
      push_cast [h]
      omega
    · have h : ((2:Nat) ^ 64 : ℤ) = 2 ^ 64 := by norm_num
      push_cast [h]
      omega
  rw [hbmod]

/-- Underlying-value of addition of two `Std.I64` scalars, when the sum is
    nonnegative and below `2^63`. -/
theorem i64_add_val (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val)
    (hlt : a.val + b.val < 2 ^ 63) :
    a + b = ok (⟨a.val + b.val⟩ : Std.I64) := by
  show (Aeneas.Std.IScalar.add a b) = _
  rw [Aeneas.Std.IScalar.add, Aeneas.Std.IScalar.tryMk,
    Aeneas.Std.IScalar.tryMkOpt]
  have hcheck : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (↑a + ↑b) = true :=
    i64_check_bounds _ (by omega) (by omega)
  rw [dif_pos hcheck]
  show (ofOption (some (IScalar.ofIntCore (↑a + ↑b) _)) _ : Result _) = _
  apply congrArg ok
  apply Aeneas.Std.IScalar.val_eq_imp
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  have key := Aeneas.Std.IScalar.ofInt_val_eq
    (ty := IScalarTy.I64) (x := ↑a + ↑b)
    ⟨by rw [hnum]; omega, by rw [hnum]; omega⟩
  rw [key]
  have hcast : (Int.cast ↑a + Int.cast ↑b : BitVec (IScalarTy.I64.numBits))
      = (Int.cast (↑a + ↑b) : BitVec (IScalarTy.I64.numBits)) := by
    push_cast; ring
  rw [hcast]
  exact (i64_intCast_val (↑a + ↑b) (by omega) (by omega)).symm

/-- The accumulator added along a path: the sum of keys of left-ancestors of the
    node reached by `p` in `t`. -/
def addSum : Tree → List Move → Int
  | Tree.Null, _ => 0
  | Tree.Node v l r, [] => 0
  | Tree.Node v l r, Move.left :: p' => v.val + addSum l p'
  | Tree.Node v l r, Move.right :: p' => addSum r p'

-- Note: `a + b` on `Std.I64` is `IScalar.add`, which returns a `Result`.
-- `i64_add_val` characterizes its value when in range; we additionally need the
-- `ok` form, which follows from the same proof as `i64_add_val`.

@[simp] theorem getAt_left (a : Std.I64) (l r : Tree) (p : List Move) :
    getAt (Tree.Node a l r) (Move.left :: p) = getAt l p := rfl

@[simp] theorem getAt_right (a : Std.I64) (l r : Tree) (p : List Move) :
    getAt (Tree.Node a l r) (Move.right :: p) = getAt r p := rfl

/-- The keys of any subtree reached by a path form a subset of the root's keys. -/
theorem nodeKeys_getAt_subset (root : Tree) (p : List Move) :
    ∀ k ∈ nodeKeys (getAt root p), k ∈ nodeKeys root := by
  induction p generalizing root with
  | nil =>
    intro k hk
    simpa only [getAt] using hk
  | cons h p' ih =>
    intro k hk
    cases root with
    | Null => simp only [getAt, nodeKeys, List.mem_nil_iff] at hk
    | Node v l r =>
      cases h with
      | left =>
        have hmem := ih l k hk
        show k ∈ nodeKeys (Tree.Node v l r)
        simp only [nodeKeys]
        exact List.mem_append_left _ hmem
      | right =>
        have hmem := ih r k hk
        show k ∈ nodeKeys (Tree.Node v l r)
        simp only [nodeKeys]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hmem)

/-- Every key in a reached subtree is nonnegative. -/
theorem key_range_subtree (root : Tree)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100) (p : List Move) :
    ∀ k ∈ nodeKeys (getAt root p), 0 ≤ k ∧ k ≤ 100 := by
  intro k hk
  exact hkey_range k (nodeKeys_getAt_subset root p k hk)

/-- A list of integers all at most `100` has sum at most `100 * length`. -/
theorem list_sum_le (l : List Int) (h : ∀ k ∈ l, k ≤ 100) :
    l.sum ≤ 100 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a ≤ 100 := h a (by simp)
    have ht : ∀ k ∈ t, k ≤ 100 := fun k hk => h k (by simp [hk])
    have := ih ht
    simp only [List.sum_cons, List.length_cons]
    push_cast
    linarith [this, ha]

/-- The length of the key list of any tree equals its node count. -/
theorem nodeKeys_length_eq (t : Tree) :
    (nodeKeys t).length = nodeCount t := by
  induction t with
  | Null => simp [nodeKeys, nodeCount]
  | Node v l r ihl ihr =>
    simp only [nodeKeys, nodeCount, List.length_append, List.length_cons]
    omega

/-- The node count of any reached subtree is at most that of the root. -/
theorem nodeCount_getAt_le (root : Tree) (p : List Move) :
    nodeCount (getAt root p) ≤ nodeCount root := by
  induction p generalizing root with
  | nil => simp [getAt]
  | cons h p' ih =>
    cases root with
    | Null => simp [getAt]
    | Node v l r =>
      cases h with
      | left => have := ih l; simp only [getAt, nodeCount]; omega
      | right => have := ih r; simp only [getAt, nodeCount]; omega

/-- The length of the key list of any reached subtree is at most `100`. -/
theorem nodeKeys_length_le (root : Tree) (hsize_hi : nodeCount root ≤ 100)
    (p : List Move) :
    (nodeKeys (getAt root p)).length ≤ 100 := by
  rw [nodeKeys_length_eq]
  have hle := nodeCount_getAt_le root p
  omega

/-- The total of keys in a reached subtree is at most `10000`. -/
theorem totalSum_subtree_le (root : Tree)
    (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100) (p : List Move) :
    totalSum (getAt root p) ≤ 10000 := by
  unfold totalSum
  have hsub : ∀ k ∈ nodeKeys (getAt root p), k ≤ 100 :=
    fun k hk => (key_range_subtree root hkey_range p k hk).2
  have h := list_sum_le (nodeKeys (getAt root p)) hsub
  have hlen := nodeKeys_length_le root hsize_hi p
  have : (100 : Int) * (nodeKeys (getAt root p)).length ≤ 100 * 100 := by
    have : ((nodeKeys (getAt root p)).length : Int) ≤ 100 := by exact_mod_cast hlen
    nlinarith [this]
  linarith [h, this]

/-- Nonnegativity of the accumulator-along-a-path. -/
theorem addSum_nonneg (t : Tree) (p : List Move)
    (hnonneg : ∀ k ∈ nodeKeys t, 0 ≤ k) : 0 ≤ addSum t p := by
  induction p generalizing t with
  | nil => cases t <;> simp [addSum]
  | cons h p' ih =>
    cases t with
    | Null => simp [addSum]
    | Node v l r =>
      cases h with
      | left =>
        simp only [addSum]
        have hl : ∀ k ∈ nodeKeys l, 0 ≤ k := fun k hk => hnonneg k (by
          show k ∈ nodeKeys (Tree.Node v l r); simp only [nodeKeys]
          exact List.mem_append_left _ hk)
        have := ih l hl
        have hv : 0 ≤ v.val := hnonneg v.val (by
          show v.val ∈ nodeKeys (Tree.Node v l r); simp only [nodeKeys]
          exact List.mem_append_right _ (List.mem_cons_self ..))
        linarith
      | right =>
        simp only [addSum]
        have hr : ∀ k ∈ nodeKeys r, 0 ≤ k := fun k hk => hnonneg k (by
          show k ∈ nodeKeys (Tree.Node v l r); simp only [nodeKeys]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hk))
        exact ih r hr

/-- The total of keys in a tree with nonnegative keys is nonnegative. -/
theorem totalSum_nonneg (t : Tree) (hnonneg : ∀ k ∈ nodeKeys t, 0 ≤ k) :
    0 ≤ totalSum t := by
  simp only [totalSum]
  exact List.sum_nonneg (fun k hk => hnonneg k hk)

/-- Reduction of the `build` do-block on a node once the three subcomputations
    are known to succeed. -/
theorem build_node_reduce (v : Std.I64) (l r : Tree) (acc : Std.I64)
    (Tr : Tree) (a1 : Std.I64) (w : Std.I64) (Tl : Tree) (a3 : Std.I64)
    (h1 : build r acc = ok (Tr, a1)) (h2 : a1 + v = ok w)
    (h3 : build l w = ok (Tl, a3)) :
    (do
        let (new_right, acc1) ← build r acc
        let acc2 ← acc1 + v
        let (new_left, acc3) ← build l acc2
        ok (Tree.Node acc2 new_left new_right, acc3))
      = ok (Tree.Node w Tl Tr, a3) := by
  rw [h1]
  simp only [bind_ok]
  show (do
        let acc2 ← a1 + v
        let (new_left, acc3) ← build l acc2
        ok (Tree.Node acc2 new_left Tr, acc3))
      = ok (Tree.Node w Tl Tr, a3)
  rw [h2]
  simp only [bind_ok]
  show (do
        let (new_left, acc3) ← build l w
        ok (Tree.Node w new_left Tr, acc3))
      = ok (Tree.Node w Tl Tr, a3)
  rw [h3]
  simp only [bind_ok]
  exact congrArg ok (Prod.ext rfl rfl)

/-- The accumulator returned by `build t acc` equals `acc + totalSum t`, and
    the tree component is some tree `T`.  The invariant keeps every intermediate
    sum in the safe integer range so that the `Std.I64` additions all succeed. -/
theorem build_eq_val (t : Tree) (acc : Std.I64)
    (hnn : ∀ k ∈ nodeKeys t, 0 ≤ k)
    (ha : 0 ≤ acc.val) (hinv : acc.val + totalSum t ≤ 10000) :
    ∃ (T : Tree) (accf : Std.I64),
      build t acc = ok (T, accf) ∧ accf.val = acc.val + totalSum t := by
  induction t generalizing acc with
  | Null =>
    refine ⟨Tree.Null, acc, ?_, by simp [totalSum, nodeKeys]⟩
    show build Tree.Null acc = ok (Tree.Null, acc)
    simp only [build]
  | Node v l r ihl ihr =>
    simp only [build]
    -- key-nonnegativity for the subtrees
    have hnl : ∀ k ∈ nodeKeys l, 0 ≤ k := by
      intro k hk
      apply hnn
      show k ∈ nodeKeys (Tree.Node v l r)
      simp only [nodeKeys]
      exact List.mem_append_left _ hk
    have hnr : ∀ k ∈ nodeKeys r, 0 ≤ k := by
      intro k hk
      apply hnn
      show k ∈ nodeKeys (Tree.Node v l r)
      simp only [nodeKeys]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hk)
    have hv0 : (0 : Int) ≤ v.val := by
      apply hnn
      show v.val ∈ nodeKeys (Tree.Node v l r)
      simp only [nodeKeys]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    have hrl : (0 : Int) ≤ totalSum r := totalSum_nonneg r hnr
    have hll : (0 : Int) ≤ totalSum l := totalSum_nonneg l hnl
    -- totalSum identity
    have htot : totalSum (Tree.Node v l r)
        = totalSum l + v.val + totalSum r := by
      simp only [totalSum, nodeKeys, List.sum_append, List.sum_cons]; ring
    -- recurse into right subtree with `acc`
    obtain ⟨Tr, a1, ha1eq, ha1val⟩ := ihr acc hnr ha (by
      have h := hinv; rw [htot] at h; nlinarith [hrl, hv0])
    -- the new accumulator value after adding `v`
    set w : Std.I64 := (↑(a1.val + v.val) #iscalar : Std.I64) with hwdef
    have hwval : w.val = a1.val + v.val := by
      rw [hwdef]; exact i64_intCast_val _ (by omega) (by omega)
    -- add v : a1 + v succeeds in range
    have hadd : a1 + v = ok w := by
      have h0 := i64_add_val a1 v (by nlinarith [ha1val, hrl, ha]) hv0 (by nlinarith [ha1val, hrl, ha])
      rw [h0]
      apply congrArg ok
      rw [hwdef]
      congr 1
      push_cast
      ring
    -- recurse into left subtree with the new accumulator
    have ha2nn : (0 : Int) ≤ w.val := by rw [hwval]; omega
    have ha2inv : w.val + totalSum l ≤ 10000 := by
      rw [hwval]
      have h := hinv; rw [htot] at h; nlinarith [hll, hv0, hrl, ha1val]
    obtain ⟨Tl, a3, ha3eq, ha3val⟩ := ihl w hnl ha2nn ha2inv
    -- reduce the do-block: rewrite the three subcomputations, then reduce binds.
    have hred : (do
        let (new_right, acc1) ← build r acc
        let acc2 ← acc1 + v
        let (new_left, acc3) ← build l acc2
        ok (Tree.Node acc2 new_left new_right, acc3))
        = ok (Tree.Node w Tl Tr, a3) := by
      exact build_node_reduce v l r acc Tr a1 w Tl a3 ha1eq hadd ha3eq
    refine ⟨Tree.Node w Tl Tr, a3, hred, ?_⟩
    rw [ha3val, hwval, htot, ha1val]
    ring

/-- Along any path `p` reaching a non-null node with key `v`, the build produces a
    tree whose node at `p` has key at least `v`.  The accumulator only grows by
    adding nonnegative keys. -/
theorem key_build (p : List Move) :
    ∀ (t : Tree) (acc₀ : Std.I64), 0 ≤ acc₀.val → acc₀.val + totalSum t ≤ 10000 →
      (∀ k ∈ nodeKeys t, 0 ≤ k) →
      ∀ (v : Std.I64) (l r : Tree), getAt t p = Tree.Node v l r →
        ∃ (T : Tree) (accf : Std.I64),
          build t acc₀ = ok (T, accf) ∧
            ∃ y, keyAt T p = some y ∧ v.val ≤ y := by
  induction p with
  | nil =>
    intro t acc₀ ha hinv hnn v l r hget
    have ht : t = Tree.Node v l r := by simpa only [getAt] using hget
    subst ht
    -- t = Node v l r; building it processes r, then adds v, then l.
    -- key at path [] of the result is acc₀.val + totalSum l + v.val + totalSum r ≥ v.val.
    have hv0 : (0 : Int) ≤ v.val := by
      apply hnn; show v.val ∈ nodeKeys (Tree.Node v l r)
      simp only [nodeKeys]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hrl : (0 : Int) ≤ totalSum r := totalSum_nonneg r (fun k hk => hnn k (by
      show k ∈ nodeKeys (Tree.Node v l r); simp only [nodeKeys]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hk)))
    have hll : (0 : Int) ≤ totalSum l := totalSum_nonneg l (fun k hk => hnn k (by
      show k ∈ nodeKeys (Tree.Node v l r); simp only [nodeKeys]
      exact List.mem_append_left _ hk))
    have htot : totalSum (Tree.Node v l r) = totalSum l + v.val + totalSum r := by
      simp only [totalSum, nodeKeys, List.sum_append, List.sum_cons]; ring
    -- recurse into right subtree with `acc₀`
    obtain ⟨Tr, a1, ha1eq, ha1val⟩ :=
      build_eq_val r acc₀ (fun k hk => hnn k (by
        show k ∈ nodeKeys (Tree.Node v l r); simp only [nodeKeys]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hk))) ha (by
        have h := hinv; rw [htot] at h; nlinarith [hrl, hv0])
    set w : Std.I64 := (↑(a1.val + v.val) #iscalar : Std.I64) with hwdef
    have hwval : w.val = a1.val + v.val := by
      rw [hwdef]; exact i64_intCast_val _ (by omega) (by omega)
    have hadd : a1 + v = ok w := by
      have h0 := i64_add_val a1 v (by omega) hv0 (by omega)
      rw [h0]; apply congrArg ok; rw [hwdef]; congr 1; push_cast; ring
    have ha2nn : (0 : Int) ≤ w.val := by rw [hwval]; omega
    have ha2inv : w.val + totalSum l ≤ 10000 := by
      rw [hwval]
      have h := hinv; rw [htot] at h; nlinarith [hll, hv0, hrl, ha1val]
    obtain ⟨Tl, a3, ha3eq, ha3val⟩ :=
      build_eq_val l w (fun k hk => hnn k (by
        show k ∈ nodeKeys (Tree.Node v l r); simp only [nodeKeys]
        exact List.mem_append_left _ hk)) ha2nn ha2inv
    have hred : (do
        let (new_right, acc1) ← build r acc₀
        let acc2 ← acc1 + v
        let (new_left, acc3) ← build l acc2
        ok (Tree.Node acc2 new_left new_right, acc3))
        = ok (Tree.Node w Tl Tr, a3) :=
      build_node_reduce v l r acc₀ Tr a1 w Tl a3 ha1eq hadd ha3eq
    refine ⟨Tree.Node w Tl Tr, a3, ?_, w.val, rfl, ?_⟩
    · simp only [build]; exact hred
    · have h1 : w.val = a1.val + v.val := hwval
      have h2 : a1.val = acc₀.val + totalSum r := ha1val
      omega
  | cons h p' ih =>
    intro t acc₀ ha hinv hnn v l r hget
    cases t with
    | Null => simp only [getAt] at hget; exact absurd hget (by simp)
    | Node v₀ l₀ r₀ =>
      cases h with
      | left =>
        -- getAt (Node v₀ l₀ r₀) (left :: p') = getAt l₀ p'
        simp only [getAt_left] at hget
        -- nonnegativity of keys of l₀ and r₀
        have hnl : ∀ k ∈ nodeKeys l₀, 0 ≤ k := fun k hk => hnn k (by
          show k ∈ nodeKeys (Tree.Node v₀ l₀ r₀)
          simp only [nodeKeys]; exact List.mem_append_left _ hk)
        have hnr : ∀ k ∈ nodeKeys r₀, 0 ≤ k := fun k hk => hnn k (by
          show k ∈ nodeKeys (Tree.Node v₀ l₀ r₀)
          simp only [nodeKeys]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hk))
        have hv0 : (0 : Int) ≤ v₀.val := hnn v₀.val (by
          show v₀.val ∈ nodeKeys (Tree.Node v₀ l₀ r₀)
          simp only [nodeKeys]; exact List.mem_append_right _ (List.mem_cons_self ..))
        have hrl : (0 : Int) ≤ totalSum r₀ := totalSum_nonneg r₀ (fun k hk => hnn k (by
          show k ∈ nodeKeys (Tree.Node v₀ l₀ r₀)
          simp only [nodeKeys]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hk)))
        have hll : (0 : Int) ≤ totalSum l₀ := totalSum_nonneg l₀ hnl
        -- build r₀ with acc₀ succeeds: gives Tr, a1 with a1.val = acc₀ + totalSum r₀
        have htsum : totalSum (Tree.Node v₀ l₀ r₀) = totalSum l₀ + v₀.val + totalSum r₀ := by
          simp only [totalSum, nodeKeys, List.sum_append, List.sum_cons]; ring
        obtain ⟨Tr, a1, ha1eq, ha1val⟩ :=
          build_eq_val r₀ acc₀ hnr ha (by
            have h := hinv; rw [htsum] at h; nlinarith [hrl, hv0, hll])
        -- a1.val = acc₀.val + totalSum r₀
        have ha1nn : (0 : Int) ≤ a1.val := by omega
        -- new accumulator after adding node key v₀
        set w : Std.I64 := (↑(a1.val + v₀.val) #iscalar : Std.I64) with hwdef
        have hwval : w.val = a1.val + v₀.val := by
          rw [hwdef]; exact i64_intCast_val _ (by omega) (by omega)
        have hadd : a1 + v₀ = ok w := by
          have h0 := i64_add_val a1 v₀ ha1nn hv0 (by omega)
          rw [h0]; apply congrArg ok; rw [hwdef]; congr 1; push_cast; ring
        have ha2nn : (0 : Int) ≤ w.val := by rw [hwval]; omega
        have ha2inv : w.val + totalSum l₀ ≤ 10000 := by
          rw [hwval]
          have h := hinv; rw [htsum] at h; omega
        -- recurse via ih into l₀ with accumulator w; the reached node has key v
        obtain ⟨Tl, a3, ha3eq, y, hy_eq, hy_bound⟩ := ih l₀ w ha2nn ha2inv hnl v l r hget
        -- now reduce build (Node v₀ l₀ r₀) acc₀
        have hred : (do
            let (new_right, acc1) ← build r₀ acc₀
            let acc2 ← acc1 + v₀
            let (new_left, acc3) ← build l₀ acc2
            ok (Tree.Node acc2 new_left new_right, acc3))
            = ok (Tree.Node w Tl Tr, a3) :=
          build_node_reduce v₀ l₀ r₀ acc₀ Tr a1 w Tl a3 ha1eq hadd ha3eq
        refine ⟨Tree.Node w Tl Tr, a3, ?_, y, ?_, hy_bound⟩
        · simp only [build]; exact hred
        · -- keyAt (Node w Tl Tr) (left :: p') = keyAt Tl p'
          have hkey : keyAt (Tree.Node w Tl Tr) (Move.left :: p') = keyAt Tl p' := rfl
          rw [hkey]; exact hy_eq
      | right =>
        -- getAt (Node v₀ l₀ r₀) (right :: p') = getAt r₀ p'
        simp only [getAt_right] at hget
        have hnl : ∀ k ∈ nodeKeys l₀, 0 ≤ k := fun k hk => hnn k (by
          show k ∈ nodeKeys (Tree.Node v₀ l₀ r₀)
          simp only [nodeKeys]; exact List.mem_append_left _ hk)
        have hnr : ∀ k ∈ nodeKeys r₀, 0 ≤ k := fun k hk => hnn k (by
          show k ∈ nodeKeys (Tree.Node v₀ l₀ r₀)
          simp only [nodeKeys]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hk))
        have hv0 : (0 : Int) ≤ v₀.val := hnn v₀.val (by
          show v₀.val ∈ nodeKeys (Tree.Node v₀ l₀ r₀)
          simp only [nodeKeys]; exact List.mem_append_right _ (List.mem_cons_self ..))
        have hrl : (0 : Int) ≤ totalSum r₀ := totalSum_nonneg r₀ (fun k hk => hnn k (by
          show k ∈ nodeKeys (Tree.Node v₀ l₀ r₀)
          simp only [nodeKeys]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hk)))
        have hll : (0 : Int) ≤ totalSum l₀ := totalSum_nonneg l₀ hnl
        -- subtree invariant for r₀
        have hrinv : acc₀.val + totalSum r₀ ≤ 10000 := by
          have h := hinv
          have htsum : totalSum (Tree.Node v₀ l₀ r₀)
              = totalSum l₀ + v₀.val + totalSum r₀ := by
            simp only [totalSum, nodeKeys, List.sum_append, List.sum_cons]; ring
          rw [htsum] at h; nlinarith [hll, hv0]
        -- recurse via ih into r₀ with acc₀ (unchanged); reached node has key v, subtrees l, r
        obtain ⟨Tr, a1, ha1eq, y, hy_eq, hy_bound⟩ := ih r₀ acc₀ ha hrinv hnr v l r hget
        -- build_eq_val r₀ acc₀ gives the (same) tree and the accumulator value
        have htsum2 : totalSum (Tree.Node v₀ l₀ r₀) = totalSum l₀ + v₀.val + totalSum r₀ := by
          simp only [totalSum, nodeKeys, List.sum_append, List.sum_cons]; ring
        obtain ⟨Tr', a1', ha1'eq, ha1'val⟩ :=
          build_eq_val r₀ acc₀ hnr ha (by
            have h := hinv; rw [htsum2] at h; nlinarith [hll, hv0, hrl])
        -- both describe build r₀ acc₀, so the tree and accumulator coincide
        have heq : ok (Tr, a1) = ok (Tr', a1') := ha1eq.symm.trans ha1'eq
        rw [Result.ok.injEq, Prod.mk.injEq] at heq
        have hTr : Tr = Tr' := heq.1
        -- a1'.val = acc₀.val + totalSum r₀
        have ha1'nn : (0 : Int) ≤ a1'.val := by omega
        set w : Std.I64 := (↑(a1'.val + v₀.val) #iscalar : Std.I64) with hwdef
        have hwval : w.val = a1'.val + v₀.val := by
          rw [hwdef]; exact i64_intCast_val _ (by omega) (by omega)
        have hadd : a1' + v₀ = ok w := by
          have h0 := i64_add_val a1' v₀ ha1'nn hv0 (by omega)
          rw [h0]; apply congrArg ok; rw [hwdef]; congr 1; push_cast; ring
        have ha2nn : (0 : Int) ≤ w.val := by rw [hwval]; omega
        have ha2inv : w.val + totalSum l₀ ≤ 10000 := by
          rw [hwval]
          have h := hinv; rw [htsum2] at h; omega
        obtain ⟨Tl, a2, ha2eq, ha2bound⟩ :=
          build_eq_val l₀ w hnl (by rw [hwval]; omega) ha2inv
        -- reduction of the whole do-block
        have hred : (do
            let (new_right, acc1) ← build r₀ acc₀
            let acc2 ← acc1 + v₀
            let (new_left, acc3) ← build l₀ acc2
            ok (Tree.Node acc2 new_left new_right, acc3))
            = ok (Tree.Node w Tl Tr', a2) :=
          build_node_reduce v₀ l₀ r₀ acc₀ Tr' a1' w Tl a2 ha1'eq hadd ha2eq
        refine ⟨Tree.Node w Tl Tr', a2, ?_, y, ?_, hy_bound⟩
        · simp only [build]; exact hred
        · have hkey : keyAt (Tree.Node w Tl Tr') (Move.right :: p') = keyAt Tr' p' := rfl
          rw [hkey]; rw [hTr] at hy_eq; exact hy_eq

/-- Every key of a subtree is bounded above by `100 * nodeCount`, which keeps the
    accumulator in range. -/
theorem spec_6 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        ∃ y : Int, keyAt r p = some y ∧ v ≤ y := by
  -- nonnegativity of all keys of root
  have hnn : ∀ k ∈ nodeKeys root, 0 ≤ k := fun k hk => (hkey_range k hk).1
  -- total sum bounded so the accumulator stays in range
  have hsum : totalSum root ≤ 10000 := by
    have h := totalSum_subtree_le root hsize_hi hkey_range []
    simpa only [getAt] using h
  -- building root from accumulator 0 succeeds
  obtain ⟨r, accf, hbuild, _⟩ := build_eq_val root 0#i64 hnn (by simp) (by simp; omega)
  refine ⟨r, ?_, ?_⟩
  · -- bst_to_gst root = ok r
    show (do let (t, _) ← build root 0#i64; ok t) = ok r
    rw [hbuild]; simp only [bind_ok]; rfl
  · intro p v hkey
    -- determine the node reached by path p
    rcases hp : getAt root p with _ | ⟨w, l, r'⟩
    · simp only [keyAt, hp] at hkey
      exact absurd hkey (by simp)
    · -- keyAt root p = some w.val = some v
      have hwv : w.val = v := by
        have hk2 : keyAt root p = some w.val := by simp only [keyAt, hp]
        rw [hk2] at hkey
        exact Option.some.inj hkey
      -- invariant for the path
      have hpath_nn : ∀ k ∈ nodeKeys (getAt root p), 0 ≤ k := fun k hk =>
        (key_range_subtree root hkey_range p k hk).1
      have hpath_sum : totalSum (getAt root p) ≤ 10000 :=
        totalSum_subtree_le root hsize_hi hkey_range p
      -- apply key_build to the reached node
      obtain ⟨T2, accf2, hbuild2, y, hy_eq, hy_bound⟩ :=
        key_build p root 0#i64 (by simp) (by simp; omega) hnn w l r' hp
      -- both describe build root 0#i64, so the trees coincide
      have heq : ok (r, accf) = ok (T2, accf2) := hbuild.symm.trans hbuild2
      rw [Result.ok.injEq, Prod.mk.injEq] at heq
      have hrT : r = T2 := heq.1
      refine ⟨y, ?_, ?_⟩
      · rw [hrT]; exact hy_eq
      · rw [← hwv]; exact hy_bound

theorem spec_6_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        ∃ y : Int, keyAt r p = some y ∧ v ≤ y) := by
  sorry

/-- The function returns a result r such that for every non-null node u of root whose key v is not the maximum key among all keys in root, the key of the node at the same path in r is strictly greater than v.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_7 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v → ¬ IsMaxKey root v →
        ∃ y : Int, keyAt r p = some y ∧ v < y := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v → ¬ IsMaxKey root v →
        ∃ y : Int, keyAt r p = some y ∧ v < y) := by
  sorry

/-- Let k_0, k_1, ..., k_{n-1} be the keys of the non-null nodes of root in in-order (left subtree, then node, then right subtree). Let y_0, y_1, ..., y_{n-1} be the keys of the non-null nodes of r in the same in-order. Then for every i with 0 <= i < n-1, y_i >= y_{i+1}.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_8 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (i : Nat) (a b : Int), (nodeKeys r)[i]? = some a →
        (nodeKeys r)[i + 1]? = some b → a ≥ b := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (i : Nat) (a b : Int), (nodeKeys r)[i]? = some a →
        (nodeKeys r)[i + 1]? = some b → a ≥ b) := by
  sorry

/-- The function returns a result r such that for any two non-null nodes u and u' of root with keys a < b, if y and y' are the keys of the nodes at their same paths in r, then y - y' = sum{ w | w is a key of some node of root and a <= w < b }.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_9 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p p' : List Move) (a b y y' : Int), keyAt root p = some a →
        keyAt root p' = some b → a < b → keyAt r p = some y → keyAt r p' = some y' →
          y - y' = sumBetween root a b := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p p' : List Move) (a b y y' : Int), keyAt root p = some a →
        keyAt root p' = some b → a < b → keyAt r p = some y → keyAt r p' = some y' →
          y - y' = sumBetween root a b) := by
  sorry

/-- The function returns results r1 and r2 for root1 and root2. For every key v in the common key set, and for any node u1 of root1 and u2 of root2 both having key v, the key at the same path as u1 in r1 equals the key at the same path as u2 in r2.
  Preconditions: root1 and root2 are binary search trees, each with between 1 and 100 non-null nodes; every key in root1 or root2 is an integer with 0 <= key <= 100; all keys in root1 are pairwise distinct and all keys in root2 are pairwise distinct; and the set of keys of root1 is equal to the set of keys of root2. -/
theorem spec_10 (root1 root2 : Tree) (hbst1 : IsBST root1) (hbst2 : IsBST root2)
    (hsize1_lo : 1 ≤ nodeCount root1) (hsize1_hi : nodeCount root1 ≤ 100)
    (hsize2_lo : 1 ≤ nodeCount root2) (hsize2_hi : nodeCount root2 ≤ 100)
    (hkey_range : ∀ k, (k ∈ nodeKeys root1 ∨ k ∈ nodeKeys root2) → 0 ≤ k ∧ k ≤ 100)
    (hkey_nd1 : (nodeKeys root1).Nodup) (hkey_nd2 : (nodeKeys root2).Nodup)
    (hkey_set : ∀ v : Int, Occurs root1 v ↔ Occurs root2 v) :
    ∃ r1 r2 : Tree, bst_to_gst root1 = ok r1 ∧ bst_to_gst root2 = ok r2 ∧
      ∀ (p1 p2 : List Move) (v y1 y2 : Int), keyAt root1 p1 = some v →
        keyAt root2 p2 = some v → keyAt r1 p1 = some y1 → keyAt r2 p2 = some y2 →
          y1 = y2 := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (root1 root2 : Tree) (hbst1 : IsBST root1) (hbst2 : IsBST root2)
    (hsize1_lo : 1 ≤ nodeCount root1) (hsize1_hi : nodeCount root1 ≤ 100)
    (hsize2_lo : 1 ≤ nodeCount root2) (hsize2_hi : nodeCount root2 ≤ 100)
    (hkey_range : ∀ k, (k ∈ nodeKeys root1 ∨ k ∈ nodeKeys root2) → 0 ≤ k ∧ k ≤ 100)
    (hkey_nd1 : (nodeKeys root1).Nodup) (hkey_nd2 : (nodeKeys root2).Nodup)
    (hkey_set : ∀ v : Int, Occurs root1 v ↔ Occurs root2 v), ∃ r1 r2 : Tree, bst_to_gst root1 = ok r1 ∧ bst_to_gst root2 = ok r2 ∧
      ∀ (p1 p2 : List Move) (v y1 y2 : Int), keyAt root1 p1 = some v →
        keyAt root2 p2 = some v → keyAt r1 p1 = some y1 → keyAt r2 p2 = some y2 →
          y1 = y2) := by
  sorry

/-- Let S be the sum of all keys of non-null nodes of root. The function returns a result r such that there exists a non-null node of r whose key is S.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_11 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∃ p : List Move, keyAt r p = some (totalSum root) := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∃ p : List Move, keyAt r p = some (totalSum root)) := by
  sorry

end AegisSpec.BstToGst
