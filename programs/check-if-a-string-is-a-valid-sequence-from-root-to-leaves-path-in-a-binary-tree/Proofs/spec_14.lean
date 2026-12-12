import Aegis.IsValidSequence.Code.Funs

/-
Proof of `spec_14` (check-if-a-string-is-a-valid-sequence-from-root-to-leaves-path-in-a-binary-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsValidSequence.is_valid_sequence`

LeetCode problem `check-if-a-string-is-a-valid-sequence-from-root-to-leaves-path-in-a-binary-tree`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.IsValidSequence

  open Aegis.IsValidSequence

  def AllDigits : Tree → Prop
    | Tree.Null => True
    | Tree.Node v l r => 0 ≤ v.val ∧ v.val ≤ 9 ∧ AllDigits l ∧ AllDigits r

  def ArrDigits (arr : Slice Std.I64) : Prop :=
    ∀ (i : Nat) (h : i < arr.val.length), 0 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 9

  def IsLeaf (t : Tree) : Prop := ∃ v, t = Tree.Node v Tree.Null Tree.Null

  def IsChild (p c : Tree) : Prop := ∃ v l r, p = Tree.Node v l r ∧ (c = l ∨ c = r)

  def IsRootLeafPath : Tree → List Tree → Prop
    | _, [] => False
    | t, [n] => n = t ∧ IsLeaf n
    | t, n :: m :: rest => n = t ∧ IsChild n m ∧ IsRootLeafPath m (m :: rest)

  def NodeVals : List Tree → List Int
    | [] => []
    | Tree.Node v _ _ :: rest => v.val :: NodeVals rest
    | Tree.Null :: rest => NodeVals rest

  def TreeHeight : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => 1 + max (TreeHeight l) (TreeHeight r)

  def MinDepth : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ Tree.Null Tree.Null => 1
    | Tree.Node _ Tree.Null r => 1 + MinDepth r
    | Tree.Node _ l Tree.Null => 1 + MinDepth l
    | Tree.Node _ l r => 1 + min (MinDepth l) (MinDepth r)

  def AtMostOneChild : Tree → Prop
    | Tree.Null => True
    | Tree.Node _ l r => (l = Tree.Null ∨ r = Tree.Null) ∧ AtMostOneChild l ∧ AtMostOneChild r

  def AllNodesEq (v : Int) : Tree → Prop
    | Tree.Null => True
    | Tree.Node w l r => w.val = v ∧ AllNodesEq v l ∧ AllNodesEq v r

  /-- Whenever `is_valid_sequence(root, arr)` returns a result `r`, `r = true` if and only if there exists a root-to-leaf path in `root` whose sequence of node values equals `arr`. That is, there exists a sequence of nodes `n_0, n_1, ..., n_{k-1}` such that `k = len(arr)`, `n_0 = root`, `n_{k-1}` is a leaf (i.e., `n_{k-1} = Tree.Node(v, Tree.Null, Tree.Null)` for some integer `v`), for each `i` with `0 <= i < k-1`, `n_{i+1}` is a child of `n_i` (either the left or the right child), and for each `i` with `0 <= i < k`, the value of `n_i` equals `arr[i]`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_1 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root) :
      ∀ r, is_valid_sequence root arr = ok r →
        (r = true ↔
          ∃ ns : List Tree,
            IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
              NodeVals ns = arr.val.map (fun x => x.val)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (htree : AllDigits root), ∀ r, is_valid_sequence root arr = ok r →
          (r = true ↔
            ∃ ns : List Tree,
              IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
                NodeVals ns = arr.val.map (fun x => x.val))) := by
    sorry

  /-- For every tree `root` and every slice `arr` satisfying the preconditions, `is_valid_sequence(root, arr)` returns a result (i.e., it does not fail with overflow, out-of-bounds, or panic).
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_2 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root) :
      ∃ r, is_valid_sequence root arr = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (htree : AllDigits root), ∃ r, is_valid_sequence root arr = ok r) := by
    sorry

  /-- If `root = Tree.Null`, then `is_valid_sequence(root, arr)` returns `false`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; `root = Tree.Null`. -/
  theorem spec_3 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (hroot : root = Tree.Null) :
      is_valid_sequence root arr = ok false := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (hroot : root = Tree.Null), is_valid_sequence root arr = ok false) := by
    sorry

  /-- If `root` is a single leaf node with value `v`, then `is_valid_sequence(root, arr)` returns `true` if and only if `len(arr) = 1` and `arr[0] = v`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; `root = Tree.Node(v, Tree.Null, Tree.Null)` for some integer `v` with `0 <= v <= 9`. -/
  theorem spec_4 (root : Tree) (arr : Slice Std.I64) (v : Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (hv0 : 0 ≤ v.val) (hv9 : v.val ≤ 9)
      (hroot : root = Tree.Node v Tree.Null Tree.Null) :
      ∀ r, is_valid_sequence root arr = ok r →
        (r = true ↔ arr.val.length = 1 ∧ arr.val.map (fun x => x.val) = [v.val]) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64) (v : Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (hv0 : 0 ≤ v.val) (hv9 : v.val ≤ 9)
        (hroot : root = Tree.Node v Tree.Null Tree.Null), ∀ r, is_valid_sequence root arr = ok r →
          (r = true ↔ arr.val.length = 1 ∧ arr.val.map (fun x => x.val) = [v.val])) := by
    sorry

  /-- If `len(arr) = 1`, then `is_valid_sequence(root, arr)` returns `true` if and only if `root = Tree.Node(arr[0], Tree.Null, Tree.Null)`. That is, the root itself must be a leaf (no children) and its value must equal `arr[0]`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; `len(arr) = 1`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_5 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (hlen_one : arr.val.length = 1) (htree : AllDigits root) :
      ∀ r, is_valid_sequence root arr = ok r →
        (r = true ↔ root = Tree.Node (arr.val[0]'(by omega)) Tree.Null Tree.Null) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (hlen_one : arr.val.length = 1) (htree : AllDigits root), ∀ r, is_valid_sequence root arr = ok r →
          (r = true ↔ root = Tree.Node (arr.val[0]'(by omega)) Tree.Null Tree.Null)) := by
    sorry

  /-- Let `height(root)` be defined by `height(Tree.Null) = 0` and `height(Tree.Node(_, l, r)) = 1 + max(height(l), height(r))`. If `len(arr) > height(root)`, then `is_valid_sequence(root, arr)` returns `false`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_6 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root)
      (hgt : TreeHeight root < arr.val.length) :
      is_valid_sequence root arr = ok false := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (htree : AllDigits root)
        (hgt : TreeHeight root < arr.val.length), is_valid_sequence root arr = ok false) := by
    sorry

  /-- Let `min_depth(root)` be defined for a non-null tree as follows: if `root = Tree.Node(v, Tree.Null, Tree.Null)`, then `min_depth(root) = 1`; if exactly one child is non-null (say `Tree.Node(v, child, Tree.Null)` or `Tree.Node(v, Tree.Null, child)`), then `min_depth(root) = 1 + min_depth(child)`; if both children are non-null, then `min_depth(root) = 1 + min(min_depth(left), min_depth(right))`. If `len(arr) < min_depth(root)`, then `is_valid_sequence(root, arr)` returns `false`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; `root` is not `Tree.Null`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_7 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (hne : root ≠ Tree.Null) (htree : AllDigits root)
      (hlt : arr.val.length < MinDepth root) :
      is_valid_sequence root arr = ok false := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (hne : root ≠ Tree.Null) (htree : AllDigits root)
        (hlt : arr.val.length < MinDepth root), is_valid_sequence root arr = ok false) := by
    sorry

  /-- If `arr[0] != v`, then `is_valid_sequence(root, arr)` returns `false`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; `root = Tree.Node(v, _, _)` for some integer `v` with `0 <= v <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_8 (root : Tree) (arr : Slice Std.I64) (v : Std.I64) (left right : Tree)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (hv0 : 0 ≤ v.val) (hv9 : v.val ≤ 9)
      (hroot : root = Tree.Node v left right)
      (hne : (arr.val[0]'(by omega)).val ≠ v.val) :
      is_valid_sequence root arr = ok false := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64) (v : Std.I64) (left right : Tree)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (hv0 : 0 ≤ v.val) (hv9 : v.val ≤ 9)
        (hroot : root = Tree.Node v left right)
        (hne : (arr.val[0]'(by omega)).val ≠ v.val), is_valid_sequence root arr = ok false) := by
    sorry

  /-- If `is_valid_sequence(root, arr)` returns `true`, then there exists a root-to-leaf path in `root` whose sequence of node values equals `arr`. That is, there exists a sequence of nodes `n_0, n_1, ..., n_{k-1}` such that `k = len(arr)`, `n_0 = root`, `n_{k-1}` is a leaf, for each `i` with `0 <= i < k-1`, `n_{i+1}` is a child of `n_i`, and for each `i` with `0 <= i < k`, the value of `n_i` equals `arr[i]`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_9 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root)
      (hok : is_valid_sequence root arr = ok true) :
      ∃ ns : List Tree,
        IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
          NodeVals ns = arr.val.map (fun x => x.val) := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (htree : AllDigits root)
        (hok : is_valid_sequence root arr = ok true), ∃ ns : List Tree,
          IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
            NodeVals ns = arr.val.map (fun x => x.val)) := by
    sorry

  /-- Under the precondition that `root` is non-null and every node has at most one child, the tree has exactly one root-to-leaf path. Let that path's value sequence be `seq` (a list of length `k`, where `k` is the number of nodes on the path). Then `is_valid_sequence(root, arr)` returns `true` if and only if `arr` equals `seq` (i.e., `len(arr) = k` and for all `i` with `0 <= i < k`, `arr[i] = seq[i]`).
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive; `root != Tree.Null`; every node in `root` has at most one child (i.e., for every node `Tree.Node(_, l, r)`, either `l = Tree.Null` or `r = Tree.Null`). -/
  theorem spec_10 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root)
      (hne : root ≠ Tree.Null) (hone : AtMostOneChild root) :
      ∃ seq : List Int,
        (∃ ns : List Tree, IsRootLeafPath root ns ∧ NodeVals ns = seq) ∧
          (∀ ns : List Tree, IsRootLeafPath root ns → NodeVals ns = seq) ∧
            ∀ r, is_valid_sequence root arr = ok r →
              (r = true ↔ arr.val.map (fun x => x.val) = seq) := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (htree : AllDigits root)
        (hne : root ≠ Tree.Null) (hone : AtMostOneChild root), ∃ seq : List Int,
          (∃ ns : List Tree, IsRootLeafPath root ns ∧ NodeVals ns = seq) ∧
            (∀ ns : List Tree, IsRootLeafPath root ns → NodeVals ns = seq) ∧
              ∀ r, is_valid_sequence root arr = ok r →
                (r = true ↔ arr.val.map (fun x => x.val) = seq)) := by
    sorry

  /-- If there is no root-to-leaf path in `root` of length exactly `len(arr)`, then `is_valid_sequence(root, arr)` returns `false`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_11 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root)
      (hnone : ¬ ∃ ns : List Tree, IsRootLeafPath root ns ∧ ns.length = arr.val.length) :
      is_valid_sequence root arr = ok false := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (htree : AllDigits root)
        (hnone : ¬ ∃ ns : List Tree, IsRootLeafPath root ns ∧ ns.length = arr.val.length), is_valid_sequence root arr = ok false) := by
    sorry

  /-- Under the precondition that all node values and all elements of `arr` are equal to the same digit `v`, `is_valid_sequence(root, arr)` returns `true` if and only if there exists a root-to-leaf path in `root` of length `len(arr)`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; there exists an integer `v` with `0 <= v <= 9` such that every node in `root` has value `v` and every element of `arr` equals `v`. -/
  theorem spec_12 (root : Tree) (arr : Slice Std.I64) (v : Int)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (hv0 : 0 ≤ v) (hv9 : v ≤ 9) (htree : AllNodesEq v root)
      (harr : ∀ (i : Nat) (h : i < arr.val.length), (arr.val[i]'h).val = v) :
      ∀ r, is_valid_sequence root arr = ok r →
        (r = true ↔ ∃ ns : List Tree, IsRootLeafPath root ns ∧ ns.length = arr.val.length) := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64) (v : Int)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (hv0 : 0 ≤ v) (hv9 : v ≤ 9) (htree : AllNodesEq v root)
        (harr : ∀ (i : Nat) (h : i < arr.val.length), (arr.val[i]'h).val = v), ∀ r, is_valid_sequence root arr = ok r →
          (r = true ↔ ∃ ns : List Tree, IsRootLeafPath root ns ∧ ns.length = arr.val.length)) := by
    sorry

  /-- If `root` is a leaf and `len(arr) > 1`, then `is_valid_sequence(root, arr)` returns `false`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; `root = Tree.Node(v, Tree.Null, Tree.Null)` for some integer `v` with `0 <= v <= 9`; `len(arr) > 1`. -/
  theorem spec_13 (root : Tree) (arr : Slice Std.I64) (v : Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (hv0 : 0 ≤ v.val) (hv9 : v.val ≤ 9)
      (hroot : root = Tree.Node v Tree.Null Tree.Null) (hgt : 1 < arr.val.length) :
      is_valid_sequence root arr = ok false := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64) (v : Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (hv0 : 0 ≤ v.val) (hv9 : v.val ≤ 9)
        (hroot : root = Tree.Node v Tree.Null Tree.Null) (hgt : 1 < arr.val.length), is_valid_sequence root arr = ok false) := by
    sorry

  open Aegis.IsValidSequence in
  private theorem slice_index_usize_eq (arr : Slice Std.I64) (idx : Std.Usize)
      (h : (idx : Nat) < arr.val.length) :
      arr.index_usize idx = ok (arr.val[(idx : Nat)]'h) := by
    simp [Slice.index_usize]
    rw [List.getElem?_eq_getElem h]

  private theorem slice_len_toNat (arr : Slice Std.I64) :
      ((arr.len : Nat)) = arr.val.length := by
    rfl

  /-- If adding `k` to `idx` stays below the modulus, the result-monad sum reduces
    to `ok` of the sum of the underlying naturals. -/
  private theorem uscalar_add_ofNat_eq_ok (idx : Std.Usize) (k : ℕ)
      (hk : k ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize)
      (hbound : ((idx : Nat) + k) ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize) :
      (idx + Aeneas.Std.UScalar.ofNat k hk : Result Std.Usize)
        = ok (Aeneas.Std.UScalar.ofNat ((idx : Nat) + k) hbound) := by
    show Aeneas.Std.UScalar.add idx (Aeneas.Std.UScalar.ofNat k hk) = _
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    have hval : ((Aeneas.Std.UScalar.ofNat k hk : Std.Usize) : Nat) = k :=
      Aeneas.Std.UScalar.ofNatCore_val_eq (Aeneas.Std.UScalar.bound_suffices _ k hk)
    have hbound' : ((idx : Nat) + ((Aeneas.Std.UScalar.ofNat k hk : Std.Usize) : Nat))
        < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      rw [hval]
      exact Aeneas.Std.UScalar.bound_suffices _ _ hbound
    have hcond : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize
        ((idx : Nat) + ((Aeneas.Std.UScalar.ofNat k hk : Std.Usize) : Nat)) = true := by
      simp only [Aeneas.Std.UScalar.check_bounds]
      rw [hval]
      exact decide_eq_true_eq.mpr (Aeneas.Std.UScalar.bound_suffices _ _ hbound)
    rw [dif_pos hcond]
    rfl

  /-- `valid_from` is total: it always returns `ok` of some boolean, never an error. -/
  private theorem valid_from_total (arr : Slice Std.I64)
      (hlen : arr.val.length ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize) :
      ∀ (node : Tree) (idx : Std.Usize),
        ∃ b : Bool, valid_from node arr idx = ok b := by
    have hone_le : (1 : ℕ) ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by decide
    intro node
    induction node with
    | Null => intro idx; exact ⟨false, by rw [valid_from.eq_def]; simp⟩
    | Node v l r ihl ihr =>
      intro idx
      rw [valid_from.eq_def]
      by_cases hge : idx ≥ arr.len
      · exact ⟨false, by rw [if_pos hge]⟩
      · have hidxlt : (idx : Nat) < arr.val.length := by
          have hlt : idx < arr.len := lt_of_not_ge hge
          have hh : ((idx : Nat)) < ((arr.len : Nat)) :=
            (UScalar.lt_equiv idx arr.len).mp hlt
          simpa only [slice_len_toNat] using hh
        rw [if_neg hge]
        dsimp only
        rw [slice_index_usize_eq arr idx hidxlt]
        simp only [bind_ok]
        by_cases hv : v != arr.val[(idx : Nat)]'hidxlt
        · exact ⟨false, by rw [if_pos (by simpa using hv)]⟩
        · rw [if_neg (by simpa using hv)]
          have hbound1 : ((idx : Nat) + 1) ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
            omega
          rw [show (1#usize : Std.Usize) = Aeneas.Std.UScalar.ofNat 1 hone_le from rfl,
            uscalar_add_ofNat_eq_ok idx 1 hone_le hbound1]
          simp only [bind_ok]
          by_cases heq : (Aeneas.Std.UScalar.ofNat ((idx : Nat) + 1) hbound1) = arr.len
          · rw [if_pos heq]
            rcases l with _ | ⟨vl, ll, lr⟩
            · rcases r with _ | ⟨vr, rl, rr⟩
              · exact ⟨true, rfl⟩
              · exact ⟨false, rfl⟩
            · exact ⟨false, rfl⟩
          · rw [if_neg heq]
            obtain ⟨bl, hbl⟩ := ihl (Aeneas.Std.UScalar.ofNat ((idx : Nat) + 1) hbound1)
            obtain ⟨br, hbr⟩ := ihr (Aeneas.Std.UScalar.ofNat ((idx : Nat) + 1) hbound1)
            rw [hbl, bind_ok]
            by_cases hblt : bl = true
            · exact ⟨true, by rw [if_pos (by simpa using hblt)]⟩
            · rw [if_neg (by simpa using hblt), hbr]
              exact ⟨br, rfl⟩

  /-- If a path from `node` down to a leaf has value list equal to `arr.val.map(·.val)` starting
    at position `idx`, then `valid_from node arr idx` returns `true`. -/
  private theorem valid_from_of_path (arr : Slice Std.I64) :
      ∀ (idx : Std.Usize) (ns : List Tree) (node : Tree),
        IsRootLeafPath node ns →
        NodeVals ns = (arr.val.map (fun x => x.val)).drop (idx : Nat) →
        (idx : Nat) + ns.length = arr.val.length →
        (idx : Nat) + ns.length ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize →
        valid_from node arr idx = ok true := by
    intro idx ns node hp hvals hlen hbound
    induction ns generalizing node idx with
    | nil => exact absurd hp (by simp [IsRootLeafPath])
    | cons n rest ih =>
      have hone_le : (1 : ℕ) ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by decide
      rcases rest with _ | ⟨m, rest'⟩
      · -- leaf case: path is [n], node = n a leaf
        simp only [IsRootLeafPath] at hp
        obtain ⟨rfl, hleaf⟩ := hp
        obtain ⟨v, rfl⟩ := hleaf
        -- Nat-level facts
        have hlen1 : (idx : Nat) + 1 = arr.val.length := by
          simpa using hlen
        have hidx_lt : (idx : Nat) < arr.val.length := by omega
        -- value match: arr.val[idx] = v
        have hval : arr.val[(idx : Nat)]'hidx_lt = v := by
          have hhead : ([v.val] : List Int) =
              (arr.val.map (fun x => x.val)).drop (idx : Nat) := hvals
          have hidx_map : (idx : Nat) < (arr.val.map (fun x => x.val)).length := by
            simp only [List.length_map]; omega
          rw [List.drop_eq_getElem_cons hidx_map] at hhead
          rw [show ([v.val] : List Int) = v.val :: [] from rfl,
            List.cons.injEq] at hhead
          simp only [List.getElem_map] at hhead
          exact IScalar.val_eq_imp _ _ hhead.1.symm
        -- unfold valid_from on this specific node
        show valid_from (Tree.Node v Tree.Null Tree.Null) arr idx = ok true
        rw [valid_from]
        -- condition idx ≥ arr.len is false
        have hge : ¬ (idx ≥ arr.len) := by
          intro h
          have : ((idx : Nat)) ≥ ((arr.len : Nat)) := UScalar.le_equiv arr.len idx |>.mp h
          simp only [slice_len_toNat] at this
          omega
        rw [if_neg hge]
        -- index_usize
        rw [slice_index_usize_eq arr idx hidx_lt]
        -- rewrite i1 := arr[idx] to v throughout
        simp only [hval]
        -- reduce the outer bind: ok v >>= f = f v
        refine (bind_tc_ok v _).trans ?_
        -- now goal: if (v != v) = true then ok false else (inner)
        rw [if_neg (by simp)]
        -- the index increment: idx + 1#usize = ok arr.len
        have hbound1 : ((idx : Nat) + 1) ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
          simpa using hbound
        have hsum : (idx + 1#usize : Result Std.Usize) = ok arr.len := by
          rw [show (1#usize : Std.Usize) = Aeneas.Std.UScalar.ofNat 1 hone_le from rfl]
          rw [uscalar_add_ofNat_eq_ok idx 1 hone_le hbound1]
          -- ok (ofNat (idx+1) hbound1) = ok arr.len
          congr 1
          -- ofNat (idx+1) = arr.len as UScalar; compare values
          apply UScalar.val_eq_imp
          -- ↑(ofNat (idx+1)) = ↑arr.len
          rw [UScalar.ofNatCore_val_eq (Aeneas.Std.UScalar.bound_suffices _ _ hbound1)]
          rw [slice_len_toNat]
          exact hlen1
        -- substitute hsum into the do-block and reduce
        rw [hsum, bind_ok, if_pos rfl]
      · -- recursive step: path is n :: m :: rest'
        -- destruct the root-path structure
        simp only [IsRootLeafPath] at hp
        obtain ⟨hnt, hchild, hpath⟩ := hp
        -- node = n = Tree.Node v l r
        obtain ⟨v, l, r, hnodedef, hchild_eq⟩ := hchild
        subst hnt
        subst hnodedef
        -- the IH applies to whichever child m is
        -- Nat facts
        have hidx_lt : (idx : Nat) < arr.val.length := by
          have : (idx : Nat) + (Tree.Node v l r :: m :: rest').length = arr.val.length := hlen
          simp only [List.length_cons] at this
          omega
        -- head value match: arr.val[idx] = v
        have hval : arr.val[(idx : Nat)]'hidx_lt = v := by
          have hhead : (v.val :: NodeVals (m :: rest')) =
              (arr.val.map (fun x => x.val)).drop (idx : Nat) := hvals
          have hidx_map : (idx : Nat) < (arr.val.map (fun x => x.val)).length := by
            simp only [List.length_map]; omega
          rw [List.drop_eq_getElem_cons hidx_map] at hhead
          rw [List.cons.injEq] at hhead
          simp only [List.getElem_map] at hhead
          exact IScalar.val_eq_imp _ _ hhead.1.symm
        -- unfold valid_from on node = Tree.Node v l r
        rw [valid_from.eq_def]
        -- idx ≥ arr.len is false
        have hge : ¬ (idx ≥ arr.len) := by
          intro h
          have hh : ((idx : Nat)) ≥ ((arr.len : Nat)) := UScalar.le_equiv arr.len idx |>.mp h
          simp only [slice_len_toNat] at hh
          omega
        rw [if_neg hge]
        rw [slice_index_usize_eq arr idx hidx_lt]
        simp only [hval]
        refine (bind_tc_ok v _).trans ?_
        rw [if_neg (by simp)]
        -- now: let i2 ← idx + 1#usize; if i2 = arr.len then ok true else
        --   (recurse on children). We must show this = ok true.
        have hlen_cons : (Tree.Node v l r :: m :: rest').length = 1 + (m :: rest').length := by
          rw [List.length_cons, List.length_cons]; omega
        have hlen_mrest : 1 ≤ (m :: rest').length := by
          rw [List.length_cons]; omega
        -- idx + 1 ≤ cMax
        have hbound1 : ((idx : Nat) + 1) ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
          have hb : (idx : Nat) + (Tree.Node v l r :: m :: rest').length
              ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := hbound
          rw [hlen_cons] at hb
          omega
        have hlen2 : (idx : Nat) + 1 < arr.val.length := by
          have hb : (idx : Nat) + (Tree.Node v l r :: m :: rest').length = arr.val.length := hlen
          rw [hlen_cons] at hb
          omega
        have hlen_mrest0 : (m :: rest').length = 1 + rest'.length := by
          rw [List.length_cons]; omega
        have hsum : (idx + 1#usize : Result Std.Usize)
            = ok (Aeneas.Std.UScalar.ofNat ((idx : Nat) + 1) hbound1) := by
          rw [show (1#usize : Std.Usize) = Aeneas.Std.UScalar.ofNat 1 hone_le from rfl]
          rw [uscalar_add_ofNat_eq_ok idx 1 hone_le hbound1]
        -- the index increment value as a Nat differs from arr.len
        have hne : ((Aeneas.Std.UScalar.ofNat ((idx : Nat) + 1) hbound1) : Std.Usize)
            ≠ arr.len := by
          intro hcontra
          apply absurd hlen2
          have : ((Aeneas.Std.UScalar.ofNat ((idx : Nat) + 1) hbound1) : Nat)
              = ((arr.len : Nat)) := by rw [hcontra]
          rw [UScalar.ofNatCore_val_eq (Aeneas.Std.UScalar.bound_suffices _ _ hbound1)] at this
          rw [slice_len_toNat] at this
          omega
        -- bounds for the recursive call
        have hbound2 : (((Aeneas.Std.UScalar.ofNat ((idx : Nat) + 1) hbound1) : Std.Usize) : Nat)
            + (m :: rest').length ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
          rw [UScalar.ofNatCore_val_eq (Aeneas.Std.UScalar.bound_suffices _ _ hbound1)]
          have hb : (idx : Nat) + (Tree.Node v l r :: m :: rest').length
              ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := hbound
          rw [hlen_cons] at hb
          omega
        have hlenrec : ((idx : Nat) + 1) + (m :: rest').length = arr.val.length := by
          have hb : (idx : Nat) + (Tree.Node v l r :: m :: rest').length = arr.val.length := hlen
          rw [hlen_cons] at hb
          omega
        -- NodeVals of the subpath equals the dropped value list
        have hvalsrec : NodeVals (m :: rest') =
            (arr.val.map (fun x => x.val)).drop
              (((Aeneas.Std.UScalar.ofNat ((idx : Nat) + 1) hbound1) : Std.Usize) : Nat) := by
          rw [UScalar.ofNatCore_val_eq (Aeneas.Std.UScalar.bound_suffices _ _ hbound1)]
          -- hvals : v.val :: NodeVals (m::rest') = drop idx (map ...)
          have hidx_map_arr : (idx : Nat) < arr.val.length := hidx_lt
          have hidx_map : (idx : Nat) < (arr.val.map (fun x => x.val)).length := by
            simp only [List.length_map]; exact hidx_map_arr
          have hd : (arr.val.map (fun x => x.val)).drop (idx : Nat)
              = (arr.val[(idx : Nat)]'hidx_map_arr).val ::
                (arr.val.map (fun x => x.val)).drop ((idx : Nat) + 1) := by
            rw [List.drop_eq_getElem_cons hidx_map, List.getElem_map]
          rw [hd] at hvals
          -- hvals : v.val :: NodeVals (m::rest') = arr[idx].val :: drop (idx+1)
          have hcons := List.cons.inj hvals
          rw [hval] at hcons
          exact hcons.2
        -- apply IH at idx' = ofNat (idx+1), node = m
        have hih : valid_from m arr
            (Aeneas.Std.UScalar.ofNat ((idx : Nat) + 1) hbound1) = ok true :=
          ih (Aeneas.Std.UScalar.ofNat ((idx : Nat) + 1) hbound1) m hpath
            hvalsrec hlenrec hbound2
        -- reduce the do-block
        rw [hsum, bind_ok, if_neg (by simpa using hne)]
        -- goal: do let b ← valid_from l arr i2; if b then ok true else valid_from r arr i2 = ok true
        -- m equals l or r
        rcases hchild_eq with rfl | rfl
        · -- m = l : b = valid_from l = ok true
          simp [hih, bind_ok]
        · -- m = r : b = valid_from l; recurse to r, result from valid_from r = ok true
          -- valid_from l returns some bool; whichever it is, valid_from r = ok true
          have hl : ∃ b : Bool, valid_from l arr
              (Aeneas.Std.UScalar.ofNat ((idx : Nat) + 1) hbound1) = ok b :=
            valid_from_total arr (by omega) l _
          obtain ⟨b, hb⟩ := hl
          rw [hb, bind_ok]
          cases b with
          | true => simp
          | false => simp only [Bool.false_eq_true, if_false]; rw [hih]

  /-- If there exists a root-to-leaf path in `root` whose sequence of node values equals `arr`, then `is_valid_sequence(root, arr)` returns `true`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_14 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root)
      (hex : ∃ ns : List Tree,
        IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
          NodeVals ns = arr.val.map (fun x => x.val)) :
      is_valid_sequence root arr = ok true := by
    obtain ⟨ns, hp, hlen_eq, hvals_eq⟩ := hex
    have hone_le : (1 : ℕ) ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by decide
    have h5000 : (5000 : ℕ) ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by decide
    have hbound : (((0#usize : Std.Usize) : Nat)) + ns.length ≤
        Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
      have : ((0#usize : Std.Usize) : Nat) = 0 := rfl
      omega
    simp only [is_valid_sequence]
    rw [if_neg (by
      intro h
      have hlen0 : ((arr.len : Nat)) = 0 := by
        have hh : ((arr.len : Nat)) = ((0#usize : Std.Usize) : Nat) := by rw [h]
        simpa using hh
      simp only [slice_len_toNat] at hlen0
      omega)]
    exact valid_from_of_path arr 0#usize ns root hp
      (by
        show NodeVals ns = (arr.val.map (fun x => x.val)).drop ((0#usize : Std.Usize) : Nat)
        rw [show ((0#usize : Std.Usize) : Nat) = 0 from rfl, List.drop_zero]
        exact hvals_eq)
      (by simpa using hlen_eq)
      hbound

  theorem spec_14_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (htree : AllDigits root)
        (hex : ∃ ns : List Tree,
          IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
            NodeVals ns = arr.val.map (fun x => x.val)), is_valid_sequence root arr = ok true) := by
    sorry

  end AegisSpec.IsValidSequence
