import Aegis.BstToGst.Code.Funs

/-
Proof of `spec_5` (binary-search-tree-to-greater-sum-tree).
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

/-- Sum of all keys in `t` strictly greater than `w`. -/
def sumGT (t : Tree) (w : Int) : Int :=
  ((nodeKeys t).filter (fun u => decide (w < u))).sum

theorem nodeKeys_node (v : Std.I64) (l r : Tree) :
    nodeKeys (Tree.Node v l r) = nodeKeys l ++ v.val :: nodeKeys r := rfl

theorem sumGT_null (w : Int) : sumGT Tree.Null w = 0 := rfl

theorem sumGT_node (v : Std.I64) (l r : Tree) (w : Int) :
    sumGT (Tree.Node v l r) w =
      sumGT l w + (if w < v.val then v.val else 0) + sumGT r w := by
  simp only [sumGT, nodeKeys_node, List.filter_append, List.sum_append,
    List.filter_cons]
  split_ifs with h <;> simp_all <;> ring

/-- If every key of `l` is below `w`, then no key of `l` exceeds `w`, so `sumGT l w = 0`. -/
theorem sumGT_eq_zero_of_forall_lt (l : Tree) (w : Int)
    (h : ∀ u ∈ nodeKeys l, u < w) : sumGT l w = 0 := by
  unfold sumGT
  have : List.filter (fun u => decide (w < u)) (nodeKeys l) = [] := by
    rw [List.filter_eq_nil_iff]
    intro u hu hd
    have := h u hu
    rw [decide_eq_true_eq] at hd
    omega
  rw [this, List.sum_nil]

/-- If every key of `r` exceeds `w`, then every key of `r` is kept in `sumGT r w`. -/
theorem sumGT_eq_sum_of_forall_gt (r : Tree) (w : Int)
    (h : ∀ u ∈ nodeKeys r, w < u) : sumGT r w = totalSum r := by
  unfold sumGT totalSum
  congr 1
  rw [List.filter_eq_self]
  intro u hu
  have := h u hu
  simp only [decide_eq_true_eq]
  omega

/-- `sumGT` of a node at its own key equals the total sum of its right subtree. -/
theorem sumGT_node_self (v : Std.I64) (l r : Tree)
    (hlv : ∀ w ∈ nodeKeys l, w < v.val) (hvr : ∀ w ∈ nodeKeys r, v.val < w) :
    sumGT (Tree.Node v l r) v.val = totalSum r := by
  rw [sumGT_node]
  have h1 : ¬ (v.val < v.val) := by omega
  rw [if_neg h1, add_zero]
  rw [sumGT_eq_zero_of_forall_lt l v.val hlv, zero_add]
  exact sumGT_eq_sum_of_forall_gt r v.val hvr

/-- `sumGT` of a node at a left key `u` (below `v.val`). -/
theorem sumGT_node_left (v : Std.I64) (l r : Tree) (u : Int)
    (hu : u < v.val) :
    sumGT (Tree.Node v l r) u = sumGT l u + v.val + sumGT r u := by
  rw [sumGT_node, if_pos hu]

/-- `sumGT` of a node at a right key `u` (above `v.val`). -/
theorem sumGT_node_right (v : Std.I64) (l r : Tree) (u : Int)
    (hlv : ∀ w ∈ nodeKeys l, w < v.val) (hu : v.val < u)
    (hvr : ∀ w ∈ nodeKeys r, v.val < w) :
    sumGT (Tree.Node v l r) u = sumGT r u := by
  rw [sumGT_node, if_neg (by omega)]
  have hz : sumGT l u = 0 := by
    apply sumGT_eq_zero_of_forall_lt
    intro x hx
    have := hlv x hx
    omega
  rw [hz]
  simp

/-- The deterministic value of an `I64` addition, when the result is in range. -/
theorem i64_add_ok (a b : Std.I64) (h : -2 ^ 63 ≤ a.val + b.val ∧ a.val + b.val < 2 ^ 63) :
    ∃ w : Std.I64, a + b = ok w ∧ w.val = a.val + b.val := by
  have hcb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val + b.val) = true := by
    have hn : (Aeneas.Std.IScalarTy.I64).numBits = 64 := by decide
    simp only [Aeneas.Std.IScalar.check_bounds, hn]
    rw [decide_eq_true_eq]
    simpa using h
  refine ⟨Aeneas.Std.IScalar.ofIntCore (a.val + b.val) ?_, ?_, ?_⟩
  · exact h
  · show Aeneas.Std.IScalar.add a b = ok _
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos hcb]
    rfl
  · exact Aeneas.Std.IScalar.ofInt_val_eq h

theorem build_node_eq (v : Std.I64) (l r : Tree) (acc : Std.I64) :
    build (Tree.Node v l r) acc
      = (build r acc) >>= fun p => (p.2 + v) >>= fun acc2 =>
          (build l acc2) >>= fun q => ok (Tree.Node acc2 q.1 p.1, q.2) := by
  simp only [build]
  congr 1

/-- Characterization of the keys produced by `build`: each key `w` of `t` becomes
`w + acc + (sum of keys of t strictly greater than w)`. -/
theorem build_nodeKeys (t : Tree) :
    ∀ (acc : Std.I64), 0 ≤ acc.val → acc.val + totalSum t ≤ 10000 →
      (∀ w ∈ nodeKeys t, 0 ≤ w ∧ w ≤ 100) → IsBST t →
      ∃ t' acc', build t acc = ok (t', acc') ∧
        nodeKeys t' = (nodeKeys t).map (fun w => w + acc + sumGT t w) ∧
        acc' = acc + totalSum t := by
  induction t with
  | Null =>
    intro acc _ _ _ _
    refine ⟨Tree.Null, acc, ?_, ?_, ?_⟩
    · simp [build]
    · simp [nodeKeys, sumGT]
    · simp [totalSum, nodeKeys]
  | Node v l r ihl ihr =>
    intro acc acc_lo acc_hi hkr hbst
    obtain ⟨hlv, hvr, hbl, hbr⟩ := hbst
    have hkr_l : ∀ w ∈ nodeKeys l, 0 ≤ w ∧ w ≤ 100 := fun w hw =>
      hkr w (by rw [nodeKeys_node]; exact List.mem_append_left _ hw)
    have hkr_r : ∀ w ∈ nodeKeys r, 0 ≤ w ∧ w ≤ 100 := fun w hw =>
      hkr w (by rw [nodeKeys_node]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw))
    have hvk : v.val ∈ nodeKeys (Tree.Node v l r) := by
      rw [nodeKeys_node]; exact List.mem_append_right _ (List.mem_cons_self)
    have hkr_v : 0 ≤ v.val ∧ v.val ≤ 100 := hkr v hvk
    have hts : totalSum (Tree.Node v l r) = totalSum l + v.val + totalSum r := by
      simp only [totalSum, nodeKeys_node, List.sum_append, List.sum_cons]
      omega
    have hsl : (0:Int) ≤ totalSum l := by
      rw [totalSum]; apply List.sum_nonneg
      intro x hx; exact (hkr_l x hx).1
    -- recurse on right subtree
    obtain ⟨nr, acc1, hnr, hnr_keys, hacc1⟩ := ihr acc acc_lo (by
      have : acc.val + totalSum r ≤ acc.val + totalSum (Tree.Node v l r) := by
        rw [hts]; omega
      omega) hkr_r hbr
    -- acc1 = acc + totalSum r ; value
    have acc1_val : acc1.val = acc.val + totalSum r := hacc1
    -- add acc1 + v
    have hadd_lo : 0 ≤ acc1.val + v.val := by
      have h1 : (0:Int) ≤ totalSum r := by
        rw [totalSum]
        apply List.sum_nonneg
        intro x hx; exact (hkr_r x hx).1
      omega
    have hadd_hi : acc1.val + v.val ≤ 10000 := by
      have hid : acc1.val + v.val = acc.val + v.val + totalSum r := by
        rw [acc1_val]; ring
      omega
    have hhi2 : acc1.val + v.val < 2 ^ 63 := by
      have : (10000 : Int) < 2 ^ 63 := by norm_num
      omega
    obtain ⟨w, hw_eq, hw_val⟩ := i64_add_ok acc1 v ⟨by omega, hhi2⟩
    -- recurse on left subtree with acc2 = w
    have hw_lo : 0 ≤ w.val := by rw [hw_val]; exact hadd_lo
    have hw_hi : w.val + totalSum l ≤ 10000 := by
      -- w.val = acc1.val + v.val = acc.val + totalSum r + v.val
      have : w.val = acc.val + totalSum (Tree.Node v l r) - totalSum l := by
        rw [hw_val, acc1_val, hts]; ring
      omega
    obtain ⟨nl, acc3, hnl, hnl_keys, hacc3⟩ := ihl w hw_lo hw_hi hkr_l hbl
    -- assemble
    refine ⟨Tree.Node w nl nr, acc3, ?_, ?_, ?_⟩
    · -- build reduction
      show build (Tree.Node v l r) acc = ok (Tree.Node w nl nr, acc3)
      rw [build_node_eq, hnr]
      simp only [bind_tc_ok, hw_eq, hnl]
    · -- keys
      have hw_eq_acc : w.val = acc.val + totalSum r + v.val := by
        rw [hw_val, acc1_val]
      -- left part identity
      have hleft : (nodeKeys l).map (fun u => u + w + sumGT l u) =
          (nodeKeys l).map (fun u => u + acc + sumGT (Tree.Node v l r) u) := by
        apply List.map_congr_left
        intro u hu
        have hu_lt : u < v.val := hlv u hu
        rw [sumGT_node_left v l r u hu_lt]
        -- need u + w + sumGT l u = u + acc + (sumGT l u + v.val + sumGT r u)
        have htr : sumGT r u = totalSum r :=
          sumGT_eq_sum_of_forall_gt r u (fun x hx => by have := hvr x hx; omega)
        rw [htr]
        have : w.val = acc.val + totalSum r + v.val := hw_eq_acc
        push_cast
        omega
      -- right part identity: sumGT of node at a right key = sumGT of r
      have hright : (nodeKeys r).map (fun u => u + acc + sumGT r u) =
          (nodeKeys r).map (fun u => u + acc + sumGT (Tree.Node v l r) u) := by
        apply List.map_congr_left
        intro u hu
        have hu_gt : v.val < u := hvr u hu
        rw [sumGT_node_right v l r u hlv hu_gt hvr]
      -- node part
      have hnode : w.val = v.val + acc + sumGT (Tree.Node v l r) v.val := by
        rw [sumGT_node_self v l r hlv hvr, hw_eq_acc]
        push_cast; ring
      show nodeKeys (Tree.Node w nl nr)
        = (nodeKeys (Tree.Node v l r)).map (fun u => u + acc + sumGT (Tree.Node v l r) u)
      simp only [nodeKeys_node, List.map_append, List.map_cons]
      rw [hnl_keys, hnr_keys, hleft, hright, hnode]
    · -- accumulator
      show acc3 = acc + totalSum (Tree.Node v l r)
      have hw_eq_acc : w.val = acc.val + totalSum r + v.val := by
        rw [hw_val, acc1_val]
      rw [hacc3, hts]
      omega

theorem nodeKeys_length (t : Tree) : (nodeKeys t).length = nodeCount t := by
  induction t with
  | Null => rfl
  | Node v l r ihl ihr =>
    show (nodeKeys l ++ v.val :: nodeKeys r).length = nodeCount l + 1 + nodeCount r
    simp only [List.length_append, List.length_cons, ihl, ihr, nodeCount]
    omega

/-- Total sum is bounded by the number of nodes times 100. -/
theorem totalSum_le_count (t : Tree) (hkr : ∀ k ∈ nodeKeys t, 0 ≤ k ∧ k ≤ 100) :
    totalSum t ≤ nodeCount t * 100 := by
  induction t with
  | Null => simp [totalSum, nodeCount, nodeKeys]
  | Node v l r ihl ihr =>
    have hl : ∀ k ∈ nodeKeys l, 0 ≤ k ∧ k ≤ 100 := fun k hk =>
      hkr k (by rw [nodeKeys_node]; exact List.mem_append_left _ hk)
    have hr : ∀ k ∈ nodeKeys r, 0 ≤ k ∧ k ≤ 100 := fun k hk =>
      hkr k (by rw [nodeKeys_node]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hk))
    have hsl := ihl hl
    have hsr := ihr hr
    have hv := hkr v.val (by rw [nodeKeys_node]; exact List.mem_append_right _ (List.mem_cons_self))
    have hsl0 : 0 ≤ totalSum l := by
      rw [totalSum]; apply List.sum_nonneg; intro x hx; exact (hl x hx).1
    have heq : totalSum (Tree.Node v l r) = totalSum l + (v.val + totalSum r) := by
      simp only [totalSum, nodeKeys_node, List.sum_append, List.sum_cons]
    have hc : nodeCount (Tree.Node v l r) = nodeCount l + 1 + nodeCount r := rfl
    rw [heq, hc]
    omega

/-- Every key bound: for a nodup BST, `w + (sum of keys greater than w) ≤ totalSum`. -/
theorem key_plus_sumGT_le (t : Tree) (w : Int) (hnd : (nodeKeys t).Nodup)
    (hkr : ∀ k ∈ nodeKeys t, 0 ≤ k ∧ k ≤ 100) (hw : w ∈ nodeKeys t) :
    w + sumGT t w ≤ totalSum t := by
  unfold sumGT totalSum
  -- split list into keys > w and the rest
  set L := nodeKeys t with hL
  have hsplit := (List.sum_map_filter_add_sum_map_filter_not (fun u => w < u) id L).symm
  simp only [List.map_id] at hsplit
  -- the "not greater" part contains w, and all its elements are ≥ 0
  have hmem : w ∈ L.filter (fun u => decide ¬ (w < u)) := by
    rw [List.mem_filter]
    refine ⟨hw, ?_⟩
    simp
  have hnonneg : ∀ x ∈ L.filter (fun u => decide ¬ (w < u)), 0 ≤ x := by
    intro x hx
    rw [List.mem_filter] at hx
    exact (hkr x hx.1).1
  have hle : w ≤ (L.filter (fun u => decide ¬ (w < u))).sum :=
    List.single_le_sum hnonneg w hmem
  omega

/-- Let S be the sum of all keys of non-null nodes of root. The function returns a result r such that every key y of a non-null node of r satisfies 0 <= y <= S.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_5 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ y ∈ nodeKeys r, 0 ≤ y ∧ y ≤ totalSum root := by
  -- total sum bound
  have hsum_hi : totalSum root ≤ 10000 := by
    have h1 := totalSum_le_count root hkey_range
    have h2 : (nodeCount root : Int) * 100 ≤ 100 * 100 := by
      have : nodeCount root ≤ 100 := hsize_hi
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by norm_num)
    omega
  -- apply the characterization lemma with accumulator 0
  obtain ⟨t', acc', hbt, hkeys, hacc⟩ :=
    build_nodeKeys root (0#i64) (by norm_num) (by simpa using hsum_hi) hkey_range hbst
  refine ⟨t', ?_, ?_⟩
  · -- bst_to_gst root = ok t'
    show (do let (t, _) ← build root (0#i64); ok t) = ok t'
    rw [hbt]
    exact bind_tc_ok (t', acc') (fun p => ok p.1)
  · intro y hy
    rw [hkeys, List.mem_map] at hy
    obtain ⟨w, hw, hy_eq⟩ := hy
    have hw_range := hkey_range w hw
    have hw_lo : 0 ≤ w := hw_range.1
    -- y = w + sumGT root w
    have h0 : ((0#i64 : Std.I64).val : Int) = 0 := by norm_num
    have hy_eq' : y = w + sumGT root w := by
      rw [← hy_eq, h0]; ring
    refine ⟨?_, ?_⟩
    · rw [hy_eq']
      have : 0 ≤ sumGT root w := by
        unfold sumGT
        apply List.sum_nonneg
        intro x hx
        rw [List.mem_filter] at hx
        exact (hkey_range x hx.1).1
      omega
    · rw [hy_eq']
      exact key_plus_sumGT_le root w hkey_nd hkey_range hw

theorem spec_5_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ y ∈ nodeKeys r, 0 ≤ y ∧ y ≤ totalSum root) := by
  sorry

/-- The function returns a result r such that for every non-null node u of root with key v, the key of the node at the same path in r is at least v.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_6 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        ∃ y : Int, keyAt r p = some y ∧ v ≤ y := by
  sorry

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
