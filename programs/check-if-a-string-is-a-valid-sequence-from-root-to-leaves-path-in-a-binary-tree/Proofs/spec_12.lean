import Aegis.IsValidSequence.Code.Funs

/-
Proof of `spec_12` (check-if-a-string-is-a-valid-sequence-from-root-to-leaves-path-in-a-binary-tree).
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

  theorem child_idx_result (idx : Std.Usize) (h : idx.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
      (idx + 1#usize : Result Std.Usize) = ok ⟨⟨idx.val + 1, h⟩⟩ := by
    show Aeneas.Std.UScalar.add idx (1#usize : Std.Usize) = ok ⟨⟨idx.val + 1, h⟩⟩
    show Aeneas.Std.UScalar.tryMk UScalarTy.Usize (idx.val + (1#usize : Std.Usize).val)
        = ok ⟨⟨idx.val + 1, h⟩⟩
    have hone : (1#usize : Std.Usize).val = 1 := rfl
    have hval : idx.val + (1#usize : Std.Usize).val = idx.val + 1 := by rw [hone]
    have hcond : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize
        (idx.val + (1#usize : Std.Usize).val) = true := by
      unfold Aeneas.Std.UScalar.check_bounds
      simp only [hval, decide_eq_true_eq]
      exact h
    show Aeneas.Std.Result.ofOption (Aeneas.Std.UScalar.tryMkOpt UScalarTy.Usize
        (idx.val + (1#usize : Std.Usize).val)) Aeneas.Std.Error.integerOverflow
        = ok ⟨⟨idx.val + 1, h⟩⟩
    rw [show Aeneas.Std.UScalar.tryMkOpt UScalarTy.Usize
        (idx.val + (1#usize : Std.Usize).val) = some ⟨idx.val + 1, h⟩ from by
      unfold Aeneas.Std.UScalar.tryMkOpt
      rw [dif_pos hcond]
      rfl]
    rfl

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

/-- When `idx` is in bounds, `Slice.index_usize arr idx` succeeds with the element
`arr[idx]`. -/
theorem index_usize_eq (arr : Slice Std.I64) (idx : Std.Usize)
    (h : idx.val < arr.val.length) :
    Slice.index_usize arr idx = ok (arr[idx]) := by
  rw [Slice.index_usize]
  have hb : arr[idx]? = some (arr[idx]) := by
    simp only [Slice.getElem?_Usize_eq, Slice.getElem_Usize_eq,
      getElem?_eq_some_getElem_iff]
  rw [hb]

/-- No root-to-leaf path can start at a null node. -/
theorem null_path_false : ∀ (ns : List Tree), ¬ IsRootLeafPath Tree.Null ns := by
  intro ns
  cases ns with
  | nil => intro h; exact absurd h (by simp [IsRootLeafPath])
  | cons a rest =>
    cases rest with
    | nil =>
      intro h
      obtain ⟨ha, hleaf⟩ := h
      subst ha
      exact absurd hleaf (by simp [IsLeaf])
    | cons b _ =>
      intro h
      obtain ⟨ha, hchild, _⟩ := h
      subst ha
      exact absurd hchild (by simp [IsChild])

/-- `ok false` is never equal to `ok true`. -/
theorem null_ok_false : ¬ ((ok false : Result Bool) = ok true) := by
  intro h
  exact absurd h (by simp)

/-- If `IsRootLeafPath p (m :: rest)` holds then `m = p` (first node after the
head is the head itself). -/
theorem path_head_eq {p m : Tree} {rest : List Tree}
    (h : IsRootLeafPath p (m :: rest)) : m = p := by
  cases rest with
  | nil => exact h.1
  | cons m' rest' => exact h.1

/-- Given a path from `left` whose head is `left`, build a path from the parent
`Tree.Node w left right`. -/
theorem cons_path_left {w : Std.I64} {left right : Tree} {m : Tree} {rest : List Tree}
    (hml : m = left) (hpath : IsRootLeafPath left (m :: rest)) :
    IsRootLeafPath (Tree.Node w left right) (Tree.Node w left right :: m :: rest) := by
  subst hml
  exact ⟨rfl, ⟨w, m, right, rfl, Or.inl rfl⟩, hpath⟩

/-- Given a path from `right` whose head is `right`, build a path from the parent
`Tree.Node w left right`. -/
theorem cons_path_right {w : Std.I64} {left right : Tree} {m : Tree} {rest : List Tree}
    (hmr : m = right) (hpath : IsRootLeafPath right (m :: rest)) :
    IsRootLeafPath (Tree.Node w left right) (Tree.Node w left right :: m :: rest) := by
  subst hmr
  exact ⟨rfl, ⟨w, left, m, rfl, Or.inr rfl⟩, hpath⟩

/-- Whenever `idx` is in bounds and the `idx + 1` bound holds, `valid_from`
returns a result (never errors). -/
theorem valid_from_total (arr : Slice Std.I64) (hlen_cMax : arr.val.length ≤ UScalar.cMax UScalarTy.Usize) :
      ∀ (k : Nat) (node : Tree) (idx : Std.Usize),
        arr.val.length - idx.val = k → idx.val < arr.val.length →
        idx.val + 1 < 2 ^ UScalarTy.Usize.numBits →
        ∃ r : Bool, valid_from node arr idx = ok r := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro node idx hlen hidx hbound
    rw [valid_from.eq_def]
    rw [if_neg (by simpa using hidx)]
    cases node with
    | Null => exact ⟨false, rfl⟩
    | Node w left right =>
      -- index_usize is in bounds
      have hidx_lt : idx.val < arr.val.length := hidx
      have hidx_usize : Slice.index_usize arr idx = ok (arr[idx]) :=
        index_usize_eq arr idx hidx_lt
      rw [hidx_usize]
      simp only [Std.pure_bind]
      -- value check branch
      by_cases hwv : w.val = (arr.val[idx.val]'hidx_lt).val
      · rw [if_neg (by simp [hwv])]
        -- now `let i2 ← idx + 1#usize`
        rw [child_idx_result idx hbound]
        simp only [Std.pure_bind]
        by_cases hone : idx.val + 1 = arr.val.length
        · -- leaf
          refine ⟨match left, right with
            | Tree.Null, Tree.Null => true
            | _, _ => false, ?_⟩
          -- the `if ci = arr.len` is true because ci.val = idx+1 = len
          have hci_eq : (⟨⟨idx.val + 1, hbound⟩⟩ : Std.Usize) = Slice.len arr := by
            apply UScalar.val_eq_imp_iff.mpr
            show (⟨⟨idx.val + 1, hbound⟩⟩ : Std.Usize).val = (Slice.len arr).val
            show idx.val + 1 = arr.val.length
            exact hone
          rw [if_pos hci_eq]
          cases left with
          | Null =>
            cases right with
            | Null => rfl
            | Node _ _ _ => rfl
          | Node _ _ _ => rfl
        · -- recursive
          have hclen : arr.val.length - (idx.val + 1) < k := by omega
          set ci : Std.Usize := ⟨⟨idx.val + 1, hbound⟩⟩ with hci_def
          have hci_val : ci.val = idx.val + 1 := rfl
          have hidx1_lt : ci.val < arr.val.length := by rw [hci_val]; omega
          have hnum : (32 : ℕ) ≤ UScalarTy.Usize.numBits := by
            have := System.Platform.le_numBits
            exact this
          have hbound_ci : ci.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
            have hc : UScalar.cMax UScalarTy.Usize = 4294967295 := by decide
            have h2 : (4294967295 : ℕ) < 2 ^ 32 := by norm_num
            have h3 : (2 : ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
              Nat.pow_le_pow_right (by norm_num) hnum
            -- in recursive branch idx + 1 < len ≤ cMax
            have hidx_lt2 : idx.val + 1 < arr.val.length := by
              rcases Nat.lt_or_ge (idx.val + 1) arr.val.length with h | h
              · exact h
              · exact absurd (by omega : idx.val + 1 = arr.val.length) hone
            omega
          rcases ih _ hclen left ci (by rw [hci_val]) hidx1_lt hbound_ci with
            ⟨r1, hr1⟩
          rcases ih _ hclen right ci (by rw [hci_val]) hidx1_lt hbound_ci with
            ⟨r2, hr2⟩
          refine ⟨if r1 then true else r2, ?_⟩
          -- the `if ci = arr.len` is false
          have hci_ne : ci ≠ Slice.len arr := by
            intro heq
            apply hone
            have hv : ci.val = (Slice.len arr).val := by rw [heq]
            rw [hci_val] at hv
            have : (Slice.len arr).val = arr.val.length := rfl
            omega
          rw [if_neg hci_ne, hr1, hr2]
          by_cases hb : r1
          · simp [hb]
          · simp [hb]
      · rw [if_pos (by simp [hwv])]
        exact ⟨false, rfl⟩

/-- Characterization of `valid_from` under the all-values-equal-`v` condition.
When every node value is `v` and every element of `arr` (at indices `≥ idx`) is `v`,
`valid_from` succeeds iff there is a root-to-leaf path from `node` of length
`len arr - idx`. -/
  theorem valid_from_iff (v : Int) (arr : Slice Std.I64) :
      ∀ (k : Nat) (node : Tree) (idx : Std.Usize),
        arr.val.length - idx.val = k →
        AllNodesEq v node →
        arr.val.length ≤ UScalar.cMax UScalarTy.Usize →
        (∀ (j : Nat) (hj : idx.val ≤ j) (hj2 : j < arr.val.length),
          (arr.val[j]'(by omega)).val = v) →
        (valid_from node arr idx = ok true ↔
          ∃ ns : List Tree, IsRootLeafPath node ns ∧ ns.length = arr.val.length - idx.val) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro node idx hlen htree hlen_cMax harr
      -- a path from a node always has positive length
      have hpath_pos : ∀ (m : Tree) (ns : List Tree), IsRootLeafPath m ns → 0 < ns.length := by
        intro m ns hpath
        cases ns with
        | nil => exact absurd hpath (by simp [IsRootLeafPath])
        | cons _ _ => simp
      by_cases hge : idx.val ≥ arr.val.length
      · -- idx beyond the array: `valid_from` returns false and no path of length 0 exists.
        have hfalse : valid_from node arr idx = ok false := by
          rw [valid_from.eq_def]
          rw [if_pos (by simpa using hge)]
        have hnone : ¬ ∃ ns : List Tree, IsRootLeafPath node ns ∧ ns.length = arr.val.length - idx.val := by
          rintro ⟨ns, hpath, hlen0⟩
          have := hpath_pos node ns hpath
          omega
        rw [hfalse]
        exact iff_of_false (by simp) hnone
      · -- idx < len arr
        push_neg at hge
        have hrem_pos : 0 < arr.val.length - idx.val := by omega
        cases node with
        | Null =>
          -- `valid_from` on Null returns false; no path exists from a null node.
          have hfalse : valid_from Tree.Null arr idx = ok false := by
            rw [valid_from.eq_def, if_neg (by simpa using hge)]
          have hnone : ¬ ∃ ns : List Tree, IsRootLeafPath Tree.Null ns ∧ ns.length = arr.val.length - idx.val := by
            rintro ⟨ns, hpath, _⟩
            exact absurd hpath (null_path_false ns)
          rw [hfalse]
          exact iff_of_false (fun h => absurd h null_ok_false) hnone
        | Node w left right =>
          -- value check passes since both node value and arr element equal `v`
          have hwv : w.val = v := htree.1
          have hav : (arr.val[idx.val]'(by omega)).val = v := harr idx.val (le_refl _) hge
          have hweq : w.val = (arr.val[idx.val]'(by omega)).val := by rw [hwv, hav]
          have hI64 : w = (arr.val[idx.val]'(by omega)) := by
            exact IScalar.val_eq_imp w (arr.val[idx.val]'(by omega)) hweq
          -- reduce `index_usize` to the in-bounds element
          have hidx : Slice.index_usize arr idx = ok (arr.val[idx.val]'(by omega)) :=
            index_usize_eq arr idx (by omega)
          -- the value of `idx + 1` as a natural number
          have hnum : (32 : ℕ) ≤ UScalarTy.Usize.numBits := by
            have := System.Platform.le_numBits
            exact this
          have hbound : idx.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
            have hc : UScalar.cMax UScalarTy.Usize = 4294967295 := by decide
            have h2 : (4294967295 : ℕ) < 2 ^ 32 := by norm_num
            have h3 : (2 : ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
              Nat.pow_le_pow_right (by norm_num) hnum
            have hidxlt : idx.val < arr.val.length := hge
            have hlenle : arr.val.length ≤ UScalar.cMax UScalarTy.Usize := hlen_cMax
            omega
          set ci : Std.Usize := ⟨⟨idx.val + 1, hbound⟩⟩ with hci_def
          have hci_val : ci.val = idx.val + 1 := rfl
          have hlift : (idx + 1#usize : Result Std.Usize) = ok ci :=
            child_idx_result idx hbound
          rw [valid_from.eq_def]
          rw [if_neg (by simpa using hge)]
          rw [hidx]
          rw [hlift]
          simp only [Std.pure_bind]
          rw [if_neg (by rw [hI64]; simp)]
          -- IH applied to the left and right children (remaining length one less)
          have hrem_lt : arr.val.length - (idx.val + 1) < arr.val.length - idx.val := by omega
          have ihc : ∀ (child : Tree), AllNodesEq v child →
              (valid_from child arr ci = ok true ↔
                ∃ ns : List Tree, IsRootLeafPath child ns ∧
                  ns.length = arr.val.length - (idx.val + 1)) := by
            intro child hchild
            exact ih (arr.val.length - (idx.val + 1)) (by omega) child ci
              (by rw [hci_val]) hchild hlen_cMax
              (by
                intro j hj hj2
                exact harr j (by rw [hci_val] at hj; omega) hj2)
          -- split on whether `idx + 1 = len`
          by_cases hone : idx.val + 1 = arr.val.length
          · -- leaf case: remaining length 1, path is `[node]`
            have hlen_eq : arr.val.length - idx.val = 1 := by omega
            have hcond : ci = Slice.len arr := by
              apply UScalar.val_eq_imp_iff.mpr
              show ci.val = (Slice.len arr).val
              rw [hci_val]; exact hone
            rw [hlen_eq, if_pos hcond]
            constructor
            · intro hok
              -- the match on children forces both to be Null
              refine ⟨[Tree.Node w left right], ⟨rfl, ?_⟩, rfl⟩
              -- prove the node is a leaf: both children Null
              cases left with
              | Null =>
                cases right with
                | Null => exact ⟨w, rfl⟩
                | Node a _ _ => exact absurd hok (by simp)
              | Node a _ _ => exact absurd hok (by simp)
            · rintro ⟨ns, hpath, hlen0⟩
              -- a path of length 1 from `node` means `node` is a leaf
              -- `hlen0 : ns.length = arr.val.length - (idx.val + 1) + 1`, and that equals 1
              have hns1 : ns.length = 1 := by
                have hone0 : arr.val.length - (idx.val + 1) = 0 := by omega
                omega
              -- so ns = [node]
              obtain ⟨n, hn⟩ := List.length_eq_one_iff.mp hns1
              subst hn
              -- hpath : IsRootLeafPath (Node w left right) [n] = (n = node ∧ IsLeaf n)
              obtain ⟨hne, hleaf⟩ := hpath
              subst hne
              obtain ⟨_, heq⟩ := hleaf
              injection heq with hw' hnl hnr
              subst hnl; subst hnr
              rfl
          · -- recursive case: remaining length ≥ 2
            have hlen_eq : arr.val.length - idx.val = (arr.val.length - (idx.val + 1)) + 1 := by
              omega
            have hne_len : ci ≠ Slice.len arr := by
              intro heq
              apply hone
              have hv : ci.val = (Slice.len arr).val := by rw [heq]
              rw [hci_val] at hv
              have : (Slice.len arr).val = arr.val.length := rfl
              omega
            rw [hlen_eq, if_neg hne_len]
            -- the LHS reduces to: if left recursion true then ok true else right recursion
            constructor
            · intro hok
              -- left subtree succeeds with some value r1 (never errors in bounds)
              have hbound_ci : ci.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
                have hc : UScalar.cMax UScalarTy.Usize = 4294967295 := by decide
                have h2 : (4294967295 : ℕ) < 2 ^ 32 := by norm_num
                have h3 : (2 : ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
                  Nat.pow_le_pow_right (by norm_num) hnum
                have hidx_lt2 : idx.val + 1 < arr.val.length := by
                  rcases Nat.lt_or_ge (idx.val + 1) arr.val.length with h | h
                  · exact h
                  · exact absurd (by omega : idx.val + 1 = arr.val.length) hone
                omega
              obtain ⟨r1, hr1⟩ :=
                valid_from_total arr hlen_cMax (arr.val.length - (idx.val + 1)) left ci
                  (by rw [hci_val]) (by rw [hci_val]; omega) hbound_ci
              rw [hr1] at hok
              simp only [Std.pure_bind] at hok
              by_cases hb : r1
              · -- r1 = true: left gives a path
                have hbtrue : valid_from left arr ci = ok true := by
                  rw [hr1]; simp [hb]
                obtain ⟨ns, hpath, hlen0⟩ := (ihc left htree.2.1).mp hbtrue
                cases ns with
                | nil => exact absurd hpath (by simp [IsRootLeafPath])
                | cons m rest =>
                  have hm : m = left := path_head_eq hpath
                  refine ⟨Tree.Node w left right :: m :: rest, ?_, ?_⟩
                  · exact cons_path_left hm hpath
                  · show (m :: rest).length + 1 = arr.val.length - (idx.val + 1) + 1
                    omega
              · -- r1 = false: body is valid_from right arr ci = ok true
                simp only [hb, Bool.false_eq_true, if_false] at hok
                have hright : valid_from right arr ci = ok true := hok
                obtain ⟨ns, hpath, hlen0⟩ := (ihc right htree.2.2).mp hright
                cases ns with
                | nil => exact absurd hpath (by simp [IsRootLeafPath])
                | cons m rest =>
                  have hm : m = right := path_head_eq hpath
                  refine ⟨Tree.Node w left right :: m :: rest, ?_, ?_⟩
                  · exact cons_path_right hm hpath
                  · show (m :: rest).length + 1 = arr.val.length - (idx.val + 1) + 1
                    omega
            · rintro ⟨ns, hpath, hlen0⟩
              -- ns = node :: rest, rest starts with a child of node
              cases ns with
              | nil => exact absurd hpath (by simp [IsRootLeafPath])
              | cons a rest =>
                cases rest with
                | nil =>
                  -- ns = [a], length 1, but required length is len-(idx+1)+1 ≥ 2
                  simp only [List.length_cons, List.length_nil] at hlen0
                  omega
                | cons m rest' =>
                  -- IsRootLeafPath node (node :: m :: rest')
                  -- first component: a = node
                  have ha_eq : a = Tree.Node w left right := hpath.1
                  subst ha_eq
                  -- now hpath.2.1 : IsChild (Node w left right) m
                  have hchild := hpath.2.1
                  obtain ⟨vv, l, r, heq, hleft_or_right⟩ := hchild
                  -- from heq, l = left and r = right
                  have hl_eq : left = l := by injection heq with _ h _
                  have hr_eq : right = r := by injection heq with _ _ h
                  subst hl_eq; subst hr_eq
                  -- m is left or right child
                  have hpath_m : IsRootLeafPath m (m :: rest') := hpath.2.2
                  have hlen_m : (m :: rest').length = arr.val.length - (idx.val + 1) := by
                    simp only [List.length_cons] at hlen0 ⊢
                    omega
                  rcases hleft_or_right with hl | hr
                  · -- m = left
                    rw [hl] at hpath_m hlen_m
                    have hb : valid_from left arr ci = ok true :=
                      (ihc left htree.2.1).mpr ⟨left :: rest', hpath_m, hlen_m⟩
                    rw [hb]; simp
                  · -- m = right
                    rw [hr] at hpath_m hlen_m
                    have hb : valid_from right arr ci = ok true :=
                      (ihc right htree.2.2).mpr ⟨right :: rest', hpath_m, hlen_m⟩
                    -- the body is `do let b ← valid_from left arr ci; if b then ok true else ...`,
                    -- and `valid_from right arr ci = ok true`, so it is `ok true` whatever `b` is.
                    -- left does not error since ci is in bounds.
                    have hidx_lt2 : idx.val + 1 < arr.val.length := by
                      rcases Nat.lt_or_ge (idx.val + 1) arr.val.length with h | h
                      · exact h
                      · exact absurd (by omega : idx.val + 1 = arr.val.length) hone
                    have hbound_ci : ci.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
                      have hc : UScalar.cMax UScalarTy.Usize = 4294967295 := by decide
                      have h2 : (4294967295 : ℕ) < 2 ^ 32 := by norm_num
                      have h3 : (2 : ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
                        Nat.pow_le_pow_right (by norm_num) hnum
                      omega
                    obtain ⟨r1, hr1⟩ :=
                      valid_from_total arr hlen_cMax (arr.val.length - (idx.val + 1)) left ci
                        (by rw [hci_val]) (by rw [hci_val]; omega) hbound_ci
                    rw [hr1]
                    by_cases h1 : r1
                    · simp [h1]
                    · simp [h1, hb]

  /-- Under the precondition that all node values and all elements of `arr` are equal to the same digit `v`, `is_valid_sequence(root, arr)` returns `true` if and only if there exists a root-to-leaf path in `root` of length `len(arr)`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; there exists an integer `v` with `0 <= v <= 9` such that every node in `root` has value `v` and every element of `arr` equals `v`. -/
  theorem spec_12 (root : Tree) (arr : Slice Std.I64) (v : Int)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (hv0 : 0 ≤ v) (hv9 : v ≤ 9) (htree : AllNodesEq v root)
      (harr : ∀ (i : Nat) (h : i < arr.val.length), (arr.val[i]'h).val = v) :
      ∀ r, is_valid_sequence root arr = ok r →
        (r = true ↔ ∃ ns : List Tree, IsRootLeafPath root ns ∧ ns.length = arr.val.length) := by
    -- Since `len arr ≥ 1`, `is_valid_sequence root arr = valid_from root arr 0`.
    have hlen0 : (Slice.len arr).val = arr.val.length := rfl
    have hz0 : (0#usize : Std.Usize).val = 0 := rfl
    have hne0 : (Slice.len arr) ≠ (0#usize) := by
      intro heq
      have : (Slice.len arr).val = (0#usize).val := by rw [heq]
      rw [hz0] at this
      simp only [hlen0] at this
      omega
    have hbridge : is_valid_sequence root arr = valid_from root arr 0#usize := by
      rw [is_valid_sequence.eq_def]
      rw [if_neg (by simpa using hne0)]
    have hlen_cMax : arr.val.length ≤ UScalar.cMax UScalarTy.Usize := by
      have hc : UScalar.cMax UScalarTy.Usize = 4294967295 := by decide
      omega
    have harr' : ∀ (j : Nat) (hj : (0#usize).val ≤ j) (hj2 : j < arr.val.length),
        (arr.val[j]'(by omega)).val = v := by
      intro j _ hj2
      exact harr j hj2
    intro r hok
    rw [hbridge] at hok
    have hiff := valid_from_iff v arr arr.val.length root 0#usize
      (by simp [hlen0]) htree hlen_cMax harr'
    have hzero : ((0#usize) : ℕ) = 0 := rfl
    rw [hzero] at hiff
    rcases Bool.eq_false_or_eq_true r with hr | hr
    · -- r = true
      subst hr
      constructor
      · intro _; exact hiff.mp hok
      · intro _; rfl
    · -- r = false: no path can exist
      subst hr
      constructor
      · intro h
        exact absurd h (by simp)
      · intro hex
        have htrue : valid_from root arr 0#usize = ok true := hiff.mpr hex
        rw [hok] at htrue
        exact absurd htrue (by simp)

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

  /-- If there exists a root-to-leaf path in `root` whose sequence of node values equals `arr`, then `is_valid_sequence(root, arr)` returns `true`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_14 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root)
      (hex : ∃ ns : List Tree,
        IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
          NodeVals ns = arr.val.map (fun x => x.val)) :
      is_valid_sequence root arr = ok true := by
    sorry

  theorem spec_14_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (htree : AllDigits root)
        (hex : ∃ ns : List Tree,
          IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
            NodeVals ns = arr.val.map (fun x => x.val)), is_valid_sequence root arr = ok true) := by
    sorry

  end AegisSpec.IsValidSequence
