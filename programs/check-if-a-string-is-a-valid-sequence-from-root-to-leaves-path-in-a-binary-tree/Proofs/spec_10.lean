import Aegis.IsValidSequence.Code.Funs

/-
Proof of `spec_10` (check-if-a-string-is-a-valid-sequence-from-root-to-leaves-path-in-a-binary-tree).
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

end AegisSpec.IsValidSequence

section -- inlined from Aegis.IsValidSequence.ValidFromHelpers

/-!
Characterization of `valid_from` in terms of a path-matching predicate, plus
helper lemmas for the `spec_10` proof.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.IsValidSequence

/-- Predicate: the tree `node`, starting at natural index `idx` of `arr`, matches a
root-to-leaf path whose values coincide with `arr[idx]`, `arr[idx+1]`, .... -/
def Matches (node : Tree) (arr : Slice Std.I64) (idx : Nat) : Prop :=
  idx < arr.len ∧
    match node with
    | Tree.Null => False
    | Tree.Node v left right =>
      arr.val.getD idx default = v.val ∧
        (if idx + 1 = arr.len then left = Tree.Null ∧ right = Tree.Null
         else Matches left arr (idx + 1) ∨ Matches right arr (idx + 1))

/-- In-bounds indexing via `Slice.index_usize` returns the array element. -/
theorem index_usize_eq (arr : Slice Std.I64) (i : Std.Usize) (h : i < arr.len) :
    Slice.index_usize arr i = ok (arr.val[i.val]'(by
      have := (UScalar.lt_equiv i arr.len).mp h
      simpa using this)) := by
  unfold Slice.index_usize
  have hbound : i.val < arr.val.length := by
    have := (UScalar.lt_equiv i arr.len).mp h
    simpa using this
  rw [show arr[i]? = (arr.val)[i.val]? from rfl,
      List.getElem?_eq_getElem hbound]

/-- `getD` agrees with bounded indexing in bounds. -/
theorem getD_eq_getElem (arr : Slice Std.I64) (i : Std.Usize) (h : i < arr.len) :
    arr.val.getD i.val default = arr.val[i.val]'(by
      have hb := (UScalar.lt_equiv i arr.len).mp h; simpa using hb) := by
  have hbound : i.val < arr.val.length := by
    have hb := (UScalar.lt_equiv i arr.len).mp h; simpa using hb
  exact List.getD_eq_getElem arr.val default hbound

/-- Succ-ing a Usize index by one, in bounds, adds one to its value. -/
theorem add_one_val (idx y : Std.Usize) (hy : y.val = 1)
    (hlt : idx.val + y.val < 2 ^ Std.UScalarTy.Usize.numBits) :
    ∃ w : Std.Usize, UScalar.add idx y = ok w ∧ w.val = idx.val + y.val := by
  refine ⟨UScalar.ofNatCore (idx.val + y.val) hlt, ?_, rfl⟩
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  have hb : UScalar.check_bounds Std.UScalarTy.Usize (idx.val + 1) = true := by
    unfold UScalar.check_bounds
    rw [show idx.val + 1 = idx.val + y.val from by rw [hy]]
    exact decide_eq_true_eq.mpr hlt
  simp only [hy, hb, ↓reduceDIte]
  rfl

/-- Number of nodes in a tree. -/
def treeSize : Tree → ℕ
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + treeSize l + treeSize r

/-- Peeling a bind over `ok`: if `f x` terminates in `ok b`, so does the
computation that binds `ok x`. -/
theorem exists_bind_ok {α : Type} (x : α) (f : α → Result Bool)
    (h : ∃ b, f x = ok b) : ∃ b, (do let y ← ok x; f y) = ok b := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, (bind_tc_ok x f).trans hb⟩

/-- Termination: in bounds, `valid_from` always returns `ok b`. -/
theorem vf_term (n : ℕ) :
    ∀ (node : Tree), treeSize node = n → ∀ (arr : Slice Std.I64) (idx : Std.Usize),
      idx < arr.len → ∃ b : Bool, valid_from node arr idx = ok b := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro node hsize arr idx hidx
    cases node with
    | Null =>
      have hvf : valid_from Tree.Null arr idx = ok false := by
        rw [valid_from.eq_def]
        rw [if_neg (by exact fun h => absurd h (not_le.mpr hidx))]
      exact ⟨false, hvf⟩
    | Node v left right =>
      have hbound : idx.val < arr.val.length := by
        have := (UScalar.lt_equiv idx arr.len).mp hidx; simpa using this
      have hi1 : Slice.index_usize arr idx = ok (arr.val[idx.val]'hbound) :=
        index_usize_eq arr idx hidx
      have hlt : idx.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
        have h1 : arr.len.val < 2 ^ Std.UScalarTy.Usize.numBits := UScalar.hmax arr.len
        have h2 := (UScalar.lt_equiv idx arr.len).mp hidx
        omega
      obtain ⟨hsucc, hsucc_eq⟩ := add_one_val idx ((1:ℕ)#usize) rfl (by simpa using hlt)
      have hsuccval : hsucc.val = idx.val + 1 := by rw [hsucc_eq.2]; rfl
      rw [valid_from.eq_def, if_neg (by exact fun h => absurd h (not_le.mpr hidx))]
      dsimp only
      -- peel the first bind over `ok`
      rw [hi1]
      refine exists_bind_ok _ _ ?_
      by_cases hveq : v = arr.val[idx.val]'hbound
      · -- value matches: proceed to successor index
        have hne : (v != arr.val[idx.val]'hbound) = false := by simp [hveq]
        simp only [hne, Bool.false_eq_true, if_false]
        -- successor bind: idx + 1 = ok hsucc
        rw [show idx + (1:ℕ)#usize = ok hsucc from hsucc_eq.1]
        refine exists_bind_ok _ _ ?_
        by_cases hlen : idx.val + 1 = arr.len
        · -- leaf
          have hi2eq : hsucc = arr.len := by
            apply UScalar.val_eq_imp_iff.mpr
            rw [hsucc_eq.2]
            have := (UScalar.lt_equiv idx arr.len).mp hidx
            simpa using hlen
          rw [if_pos hi2eq]
          cases left <;> cases right <;>
            first
              | exact ⟨true, rfl⟩
              | exact ⟨false, rfl⟩
        · -- recurse
          have hi2eq : hsucc ≠ arr.len := by
            intro hc
            apply hlen
            have := congrArg (·.val) hc
            rw [hsuccval] at this
            simpa using this
          rw [if_neg hi2eq]
          have hsucc_lt : hsucc < arr.len := by
            apply (UScalar.lt_equiv hsucc arr.len).mpr
            rw [hsuccval]
            have h2 := (UScalar.lt_equiv idx arr.len).mp hidx
            have : arr.len.val = arr.len := rfl
            omega
          have hsize_left : treeSize left < n := by
            have : treeSize (Tree.Node v left right) = 1 + treeSize left + treeSize right := rfl
            omega
          have hsize_right : treeSize right < n := by
            have : treeSize (Tree.Node v left right) = 1 + treeSize left + treeSize right := rfl
            omega
          obtain ⟨bL, hL⟩ := IH (treeSize left) hsize_left left rfl arr hsucc hsucc_lt
          obtain ⟨bR, hR⟩ := IH (treeSize right) hsize_right right rfl arr hsucc hsucc_lt
          rw [hL, hR]
          refine exists_bind_ok _ _ ?_
          exact ⟨if bL then true else bR, by cases bL <;> cases bR <;> simp⟩
      · -- value mismatch
        have hne : (v != arr.val[idx.val]'hbound) = true := by simp [hveq]
        simp only [hne, if_true]
        exact ⟨false, rfl⟩

/-- Characterization of `valid_from` in terms of `Matches`, by strong induction on
the size of the tree. -/
theorem valid_from_iff_matches (n : ℕ) :
    ∀ (node : Tree), treeSize node = n → ∀ (arr : Slice Std.I64) (idx : Std.Usize),
      idx < arr.len → (valid_from node arr idx = ok true ↔ Matches node arr idx.val) := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro node hsize arr idx hidx
    cases node with
    | Null =>
      -- Matches Null is False; valid_from Null = ok false
      have hvf : valid_from Tree.Null arr idx = ok false := by
        rw [valid_from.eq_def]
        simp only [ge_iff_le]
        rw [if_neg (by exact fun h => absurd h (not_le.mpr hidx))]
      simp only [Matches, hvf]
      simp
    | Node v left right =>
      -- Facts about bounds
      have hbound : idx.val < arr.val.length := by
        have := (UScalar.lt_equiv idx arr.len).mp hidx; simpa using this
      -- index_usize returns the array element
      have hi1 : Slice.index_usize arr idx = ok (arr.val[idx.val]'hbound) :=
        index_usize_eq arr idx hidx
      -- value at idx equals v iff Matches value condition
      have hval : arr.val.getD idx.val default = arr.val[idx.val]'hbound :=
        getD_eq_getElem arr idx hidx
      -- the successor index
      have hlt : idx.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
        have h1 : arr.len.val < 2 ^ Std.UScalarTy.Usize.numBits := UScalar.hmax arr.len
        have h2 := (UScalar.lt_equiv idx arr.len).mp hidx
        omega
      -- value of the successor index
      obtain ⟨hsucc, hsucc_eq⟩ := add_one_val idx ((1:ℕ)#usize) rfl (by simpa using hlt)
      -- Unfold the fixpoint definition
      rw [valid_from.eq_def]
      rw [if_neg (by exact fun h => absurd h (not_le.mpr hidx))]
      -- Simplify the first bind over index_usize
      simp only [hi1, Std.pure_bind]
      -- Now goal involves: if (v != i1) = true then ok false else (succ block)
      by_cases hveq : v = arr.val[idx.val]'hbound
      · -- values match: proceed to successor
        have hne : (v != arr.val[idx.val]'hbound) = false := by simp [hveq]
        rw [hne]
        simp only [Bool.false_eq_true, if_false]
        -- succ block: let i2 ← idx + 1; if i2 = i3 then leaf else recurse
        rw [show idx + (1:ℕ)#usize = ok hsucc from hsucc_eq.1]
        simp only [Std.pure_bind]
        -- Matches Node: value ∧ (if idx+1=len then leaf else recurse)
        simp only [Matches, hval, hveq, true_and]
        by_cases hlen : idx.val + 1 = arr.len
        · -- leaf case
          rw [if_pos hlen]
          have hi2eq : hsucc = arr.len := by
            apply UScalar.val_eq_imp_iff.mpr
            rw [hsucc_eq.2]
            have := (UScalar.lt_equiv idx arr.len).mp hidx
            simpa using hlen
          rw [if_pos hi2eq]
          -- both sides: (match left/right ...) = ok true ↔ (left = Null ∧ right = Null)
          cases left <;> cases right <;>
            first
              | (simp; exact hidx)
              | simp
        · -- recursive case
          have hsuccval : hsucc.val = idx.val + 1 := by
            rw [hsucc_eq.2]; rfl
          have hi2eq : hsucc ≠ arr.len := by
            intro hc
            apply hlen
            have := congrArg (·.val) hc
            rw [hsuccval] at this
            simpa using this
          rw [if_neg hi2eq, if_neg hlen]
          -- succ index less than arr.len
          have hsucc_lt : hsucc < arr.len := by
            apply (UScalar.lt_equiv hsucc arr.len).mpr
            rw [hsuccval]
            have h2 := (UScalar.lt_equiv idx arr.len).mp hidx
            have : arr.len.val = arr.len := rfl
            omega
          -- treeSize of children < n
          have hsize_left : treeSize left < n := by
            have : treeSize (Tree.Node v left right) = 1 + treeSize left + treeSize right := rfl
            omega
          have hsize_right : treeSize right < n := by
            have : treeSize (Tree.Node v left right) = 1 + treeSize left + treeSize right := rfl
            omega
          -- reduce the do-block on valid_from left/right using termination + IH
          obtain ⟨bL, hL⟩ := vf_term (treeSize left) left rfl arr hsucc hsucc_lt
          obtain ⟨bR, hR⟩ := vf_term (treeSize right) right rfl arr hsucc hsucc_lt
          -- characterize left/right matches in terms of bL/bR
          have hLval : Matches left arr (idx.val + 1) ↔ bL = true := by
            have hiff := IH (treeSize left) hsize_left left rfl arr hsucc hsucc_lt
            rw [hsuccval, hL] at hiff
            simp only [Result.ok.injEq, eq_comm] at hiff
            exact hiff.symm
          have hRval : Matches right arr (idx.val + 1) ↔ bR = true := by
            have hiff := IH (treeSize right) hsize_right right rfl arr hsucc hsucc_lt
            rw [hsuccval, hR] at hiff
            simp only [Result.ok.injEq, eq_comm] at hiff
            exact hiff.symm
          rw [hL, hR]
          have hred : (do
              let b ← ok bL
              if b = true then ok true else ok bR) =
              (if bL = true then ok true else ok bR) :=
            bind_tc_ok bL (fun b => if b = true then ok true else ok bR)
          rw [hred]
          -- goal: (if bL = true then ok true else ok bR = ok true) ↔ Matches node
          -- Matches node unfolded to: idx<len ∧ (left match ∨ right match)
          constructor
          · intro h
            refine ⟨hidx, ?_⟩
            by_cases hbL : bL = true
            · rw [if_pos hbL] at h; exact Or.inl (hLval.mpr hbL)
            · rw [if_neg hbL] at h
              exact Or.inr (hRval.mpr (by simpa using h))
          · rintro ⟨_, h⟩
            rcases h with hl | hr
            · have hbL : bL = true := hLval.mp hl
              simp [hbL]
            · have hbR : bR = true := hRval.mp hr
              simp [hbR]
      · -- values mismatch
        have hne : (v != arr.val[idx.val]'hbound) = true := by simp [hveq]
        rw [hne]
        simp only [if_true]
        -- Matches Node value condition fails
        simp only [Matches, hval]
        constructor
        · intro h; exact absurd h (by simp)
        · intro h
          exact absurd h.2.1.symm (by simpa using hveq)

end Aegis.IsValidSequence

end -- Aegis.IsValidSequence.ValidFromHelpers

namespace AegisSpec.IsValidSequence
open Aegis.IsValidSequence

  -- Prepend a node `p` to a path starting at a child `c`, when `c` is a child of `p`.
  theorem path_cons (p c : Tree) (hpc : IsChild p c) (ns : List Tree)
      (h : IsRootLeafPath c ns) : IsRootLeafPath p (p :: ns) := by
    cases ns with
    | nil => exact absurd h (by simp [IsRootLeafPath])
    | cons m rest =>
      -- ns = m :: rest, with m = c
      cases rest with
      | nil =>
        -- ns = [m], h : m = c ∧ IsLeaf m
        have h2 : m = c ∧ IsLeaf m := h
        obtain ⟨hmc, hleaf⟩ := h2
        subst hmc
        -- goal: IsRootLeafPath p (p :: m :: [])
        exact ⟨rfl, hpc, rfl, hleaf⟩
      | cons k rest =>
        -- ns = m :: k :: rest, h : m = c ∧ IsChild m k ∧ IsRootLeafPath k (k :: rest)
        have h2 : m = c ∧ IsChild m k ∧ IsRootLeafPath k (k :: rest) := h
        obtain ⟨hmc, hchild, htail⟩ := h2
        subst hmc
        -- goal: IsRootLeafPath p (p :: m :: k :: rest)
        exact ⟨rfl, hpc, rfl, hchild, htail⟩

  -- Existence of a root-to-leaf path in a non-null tree.
  theorem path_exists : ∀ (t : Tree), t ≠ Tree.Null →
      ∃ ns : List Tree, IsRootLeafPath t ns := by
    intro t
    induction t with
    | Null => intro h; exact absurd rfl h
    | Node v left right IHl IHR =>
      intro _
      by_cases hln : left = Tree.Null
      · -- left is null
        subst hln
        by_cases hrn : right = Tree.Null
        · -- leaf
          subst hrn
          exact ⟨[Tree.Node v Tree.Null Tree.Null], rfl, ⟨v, rfl⟩⟩
        · -- recurse on right child
          obtain ⟨ps, hps⟩ := IHR hrn
          cases ps with
          | nil => exact absurd hps (by simp [IsRootLeafPath])
          | cons m rest =>
            exact ⟨(Tree.Node v Tree.Null right) :: m :: rest,
              path_cons (Tree.Node v Tree.Null right) right
                ⟨v, Tree.Null, right, rfl, Or.inr rfl⟩ (m :: rest) hps⟩
      · -- left non-null
        obtain ⟨ps, hps⟩ := IHl hln
        cases ps with
        | nil => exact absurd hps (by simp [IsRootLeafPath])
        | cons m rest =>
          exact ⟨(Tree.Node v left right) :: m :: rest,
            path_cons (Tree.Node v left right) left
              ⟨v, left, right, rfl, Or.inl rfl⟩ (m :: rest) hps⟩

  -- No root-to-leaf path starts at the null tree.
  theorem no_path_null (ns : List Tree) : ¬ IsRootLeafPath Tree.Null ns := by
    intro h
    cases ns with
    | nil => exact absurd h (by simp [IsRootLeafPath])
    | cons m rest =>
      cases rest with
      | nil =>
        have h2 : m = Tree.Null ∧ IsLeaf m := h
        obtain ⟨hmn, hleaf⟩ := h2
        subst hmn
        obtain ⟨v, hv⟩ := hleaf
        exact absurd hv (by simp)
      | cons k rest =>
        have h2 : m = Tree.Null ∧ IsChild m k ∧ IsRootLeafPath k (k :: rest) := h
        obtain ⟨hmn, hchild, _⟩ := h2
        subst hmn
        obtain ⟨v, l0, r0, hcc, _⟩ := hchild
        exact absurd hcc (by simp)

  -- A leaf node has no non-null children.
  theorem leaf_no_child (t c : Tree) (ht : IsLeaf t) (hc : IsChild t c)
      (hcne : c ≠ Tree.Null) : False := by
    obtain ⟨v, hv⟩ := ht
    obtain ⟨w, l0, r0, hcc, hcl⟩ := hc
    rw [hv, Tree.Node.injEq] at hcc
    obtain ⟨_, hl0, hr0⟩ := hcc
    -- l0 = Null, r0 = Null, so c = Null, contradiction
    apply hcne
    rcases hcl with hcl | hcl
    · rw [hcl, ← hl0]
    · rw [hcl, ← hr0]

  -- Two (non-null) children of an `AtMostOneChild` node are equal.
  theorem child_unique (t m q : Tree) (hone : AtMostOneChild t)
      (hm : IsChild t m) (hq : IsChild t q) (hmne : m ≠ Tree.Null)
      (hqne : q ≠ Tree.Null) : m = q := by
    obtain ⟨v, l, r, ht, hml⟩ := hm
    obtain ⟨w, l', r', hq', hql⟩ := hq
    subst ht
    -- From the two node representations, l = l' and r = r'.
    rw [Tree.Node.injEq] at hq'
    obtain ⟨_, hll, hrr⟩ := hq'
    -- Now m, q ∈ {l, r} and {l', r'} = {l, r}; with ≤1 child, equal.
    rcases hone.1 with hl | hrnull
    · -- l = Null, so the only possibly-nonnull child is r (= r')
      cases hml with
      | inl hml => rw [hml, hl] at hmne; exact absurd rfl hmne
      | inr hml =>
        cases hql with
        | inl hql =>
          -- q = l' = l = Null
          rw [hql, ← hll, hl] at hqne; exact absurd rfl hqne
        | inr hql => rw [hml, hql, hrr]
    · -- r = Null, so the only possibly-nonnull child is l (= l')
      cases hml with
      | inl hml =>
        cases hql with
        | inl hql => rw [hml, hql, hll]
        | inr hql =>
          -- q = r' = r = Null
          rw [hql, ← hrr, hrnull] at hqne; exact absurd rfl hqne
      | inr hml => rw [hml, hrnull] at hmne; exact absurd rfl hmne

  -- The children of an `AtMostOneChild` node also have at most one child.
  theorem AtMostOneChild_left {v : Std.I64} (l r : Tree)
      (hone : AtMostOneChild (Tree.Node v l r)) : AtMostOneChild l := hone.2.1

  theorem AtMostOneChild_right {v : Std.I64} (l r : Tree)
      (hone : AtMostOneChild (Tree.Node v l r)) : AtMostOneChild r := hone.2.2

  -- Uniqueness of the root-to-leaf path in a tree where every node has at most one child.
  theorem path_unique : ∀ (n : ℕ) (t : Tree) (hone : AtMostOneChild t)
      (ns ns' : List Tree), ns.length ≤ n →
      IsRootLeafPath t ns → IsRootLeafPath t ns' → ns = ns' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro t hone ns ns' hlen h h'
      cases ns with
      | nil => exact absurd h (by simp [IsRootLeafPath])
      | cons a l =>
        cases l with
        | nil =>
          -- ns = [a], IsRootLeafPath t [a]: a = t ∧ IsLeaf a, so t is a leaf
          have hns : a = t ∧ IsLeaf a := h
          obtain ⟨hat, hleaf⟩ := hns
          -- ns' must be [b] with b = t
          cases ns' with
          | nil => exact absurd h' (by simp [IsRootLeafPath])
          | cons b l' =>
            cases l' with
            | nil =>
              -- ns' = [b], b = t ∧ IsLeaf b
              have hns' : b = t ∧ IsLeaf b := h'
              obtain ⟨hbt, _⟩ := hns'
              subst hat; subst hbt; rfl
            | cons c rest =>
              -- ns' = b :: c :: rest: IsChild b c with b = t; but t is a leaf (IsLeaf t)
              have hns' : b = t ∧ IsChild b c ∧ IsRootLeafPath c (c :: rest) := h'
              obtain ⟨hbt, hchild, htailc⟩ := hns'
              -- t = a is a leaf, so cannot have a child
              -- c is non-null since a path starts at c
              have hcne : c ≠ Tree.Null := by
                intro hc0; exact no_path_null (c :: rest) (hc0 ▸ htailc)
              -- IsChild a c: from IsChild b c with b = t = a
              exact (leaf_no_child a c hleaf (by rw [hat.trans hbt.symm]; exact hchild) hcne).elim
        | cons k rest =>
          -- ns = a :: k :: rest: a = t ∧ IsChild a k ∧ IsRootLeafPath k (k :: rest)
          have hns : a = t ∧ IsChild a k ∧ IsRootLeafPath k (k :: rest) := h
          obtain ⟨hat, hchild, htail⟩ := hns
          -- a = t is a Node; record the shape so we can use `hone`.
          have hshape := hchild
          obtain ⟨v, l0, r0, hat_node, hkr⟩ := hshape
          -- t = a = Node v l0 r0, so hone : AtMostOneChild (Node v l0 r0)
          have ht_node : t = Tree.Node v l0 r0 := by rw [← hat, hat_node]
          have hone_node : AtMostOneChild (Tree.Node v l0 r0) := ht_node ▸ hone
          -- k is one of the two children, so AtMostOneChild k
          have honek : AtMostOneChild k := by
            rcases hkr with hk | hk
            · rw [hk]; exact AtMostOneChild_left l0 r0 hone_node
            · rw [hk]; exact AtMostOneChild_right l0 r0 hone_node
          -- ns' cases
          cases ns' with
          | nil => exact absurd h' (by simp [IsRootLeafPath])
          | cons b l' =>
            cases l' with
            | nil =>
              -- ns' = [b]: b = t ∧ IsLeaf t; but t = a has child k
              have hns' : b = t ∧ IsLeaf b := h'
              obtain ⟨hbt, hleafb⟩ := hns'
              -- t = a = b is a leaf, but has child k; contradiction
              have hkne : k ≠ Tree.Null := by
                intro k0; exact no_path_null (k :: rest) (k0 ▸ htail)
              have hleafa : IsLeaf a := by rw [← hbt.trans hat.symm]; exact hleafb
              exact (leaf_no_child a k hleafa hchild hkne).elim
            | cons c rest2 =>
              -- ns' = b :: c :: rest2: b = t ∧ IsChild b c ∧ IsRootLeafPath c (c :: rest2)
              have hns' : b = t ∧ IsChild b c ∧ IsRootLeafPath c (c :: rest2) := h'
              obtain ⟨hbt, hchild', htail'⟩ := hns'
              -- a = t = b, IsChild a k and IsChild b c ⇒ k = c by child_unique
              have hchild_tk : IsChild t k := by rw [← hat]; exact hchild
              have hchild_tc : IsChild t c := by rw [← hbt]; exact hchild'
              have hkne' : k ≠ Tree.Null := by
                intro k0; exact no_path_null (k :: rest) (k0 ▸ htail)
              have hcne' : c ≠ Tree.Null := by
                intro c0; exact no_path_null (c :: rest2) (c0 ▸ htail')
              have hkeq : k = c := child_unique t k c hone hchild_tk hchild_tc hkne' hcne'
              -- recurse on tails: IsRootLeafPath k (k :: rest) and IsRootLeafPath k (k :: rest2)
              have htail'k : IsRootLeafPath k (k :: rest2) := hkeq ▸ htail'
              have htail_eq : k :: rest = k :: rest2 := by
                refine IH (k :: rest).length ?_ k honek (k :: rest) (k :: rest2)
                  le_rfl htail htail'k
                · have : (a :: k :: rest).length = (k :: rest).length + 1 := rfl
                  omega
              injection htail_eq with d hd
              -- ns = a :: k :: rest, ns' = b :: c :: rest2, a=t=b, k=c, rest=rest2
              subst hd
              rw [hat, hbt, hkeq]

  -- A path never begins with the null tree.
  theorem path_head_ne_null {t : Tree} {ns : List Tree}
      (h : IsRootLeafPath t ns) : t ≠ Tree.Null := by
    cases ns with
    | nil => exact absurd h (by simp [IsRootLeafPath])
    | cons a l =>
      -- IsRootLeafPath t (a :: l): head a = t in all valid cases
      cases l with
      | nil =>
        have h2 : a = t ∧ IsLeaf a := h
        obtain ⟨hat, hleaf⟩ := h2
        obtain ⟨v, hv⟩ := hleaf
        intro hc
        have hnull : a = Tree.Null := hat.trans hc
        exact absurd hnull (by rw [hv]; simp)
      | cons k rest =>
        have h2 : a = t ∧ IsChild a k ∧ IsRootLeafPath k (k :: rest) := h
        exact fun hc => no_path_null (a :: k :: rest) (hc ▸ h)

  -- Every path is a nonempty list with the given tree as its head.
  theorem path_eq_cons {t : Tree} {ns : List Tree}
      (h : IsRootLeafPath t ns) : ∃ rest, ns = t :: rest := by
    cases ns with
    | nil => exact absurd h (by simp [IsRootLeafPath])
    | cons a l =>
      cases l with
      | nil => exact ⟨[], (h : a = t ∧ _).1.symm ▸ rfl⟩
      | cons k rest => exact ⟨k :: rest, (h : a = t ∧ _ ∧ _).1.symm ▸ rfl⟩

  -- Backward direction: a root-to-leaf path whose values match `arr.drop idx`
  -- yields a `Matches` at `idx`.  By structural induction on the path.
  theorem path_to_matches (arr : Slice Std.I64) :
      ∀ (idx : Nat) (ns : List Tree) (node : Tree),
        idx < arr.val.length →
        IsRootLeafPath node ns → ns.length + idx = arr.val.length →
        NodeVals ns = (arr.val.drop idx).map (fun x => x.val) →
        Matches node arr idx := by
    intro idx ns node
    induction ns generalizing idx node with
    | nil =>
      intro _ hns _ _
      exact absurd hns (by simp [IsRootLeafPath])
    | cons n l ih =>
      intro hidx hns hlen hvals
      cases l with
      | nil =>
        -- ns = [n], path is a leaf
        have hns2 : n = node ∧ IsLeaf n := hns
        obtain ⟨hn, hleaf⟩ := hns2
        obtain ⟨v, hv⟩ := hleaf
        subst hn
        -- node = Tree.Node v Null Null
        subst hv
        -- idx + 1 = arr.val.length
        have hlen1 : idx + 1 = arr.val.length := by
          simp only [List.length_cons, List.length_nil] at hlen; omega
        have hidx_lt : idx < arr.len := by
          have : (arr.len : Nat) = arr.val.length := rfl
          omega
        refine ⟨hidx_lt, ?_⟩
        have hval_eq : arr.val.getD idx default = v.val := by
          have hg : arr.val.getD idx default = arr.val[idx]'hidx :=
            List.getD_eq_getElem arr.val default hidx
          -- hvals : NodeVals [Tree.Node v Null Null] = map (drop idx)
          -- NodeVals [Node v Null Null] = [v.val], drop idx = [arr[idx]]
          have hdrop1 : arr.val.drop (idx + 1) = [] := by
            apply List.eq_nil_of_length_eq_zero
            rw [List.length_drop]; omega
          have hcons1 := List.getElem_cons_drop (i := idx) hidx
          have hveq : ([v.val] : List Int) = (arr.val.drop idx).map (fun x => x.val) := by
            simpa [NodeVals] using hvals
          rw [← hcons1, hdrop1] at hveq
          simp only [List.map_cons, List.map_nil] at hveq
          rw [hg]; exact (List.cons_eq_cons.mp hveq).1.symm
        simp only []
        rw [if_pos (by simpa using hlen1)]
        exact ⟨hval_eq, trivial, trivial⟩
      | cons m rest =>
        -- ns = n :: m :: rest
        have hns2 : n = node ∧ IsChild n m ∧ IsRootLeafPath m (m :: rest) := hns
        obtain ⟨hn, hchild, htail⟩ := hns2
        subst hn
        -- shape of node from IsChild
        obtain ⟨w, l0, r0, hnode, hmlr⟩ := hchild
        subst hnode
        -- drop idx relation
        have hcons : arr.val[idx]'hidx :: arr.val.drop (idx + 1) = arr.val.drop idx :=
          List.getElem_cons_drop (i := idx) hidx
        -- NodeVals cons = w.val :: NodeVals (m::rest); drop idx = arr[idx] :: drop (idx+1)
        have hvals' : w.val :: NodeVals (m :: rest) =
            (arr.val.drop idx).map (fun x => x.val) := hvals
        rw [← hcons] at hvals'
        simp only [List.map_cons] at hvals'
        rw [List.cons.injEq] at hvals'
        have hhead := hvals'.1
        have htail_eq : NodeVals (m :: rest) = (arr.val.drop (idx + 1)).map (fun x => x.val) :=
          hvals'.2
        -- length relation for recursion
        have hlen_tail : (m :: rest).length + (idx + 1) = arr.val.length := by
          simp only [List.length_cons] at hlen ⊢; omega
        have hidx1_lt : idx + 1 < arr.val.length := by
          have hge : (m :: rest).length ≥ 1 := by simp
          omega
        -- recurse
        have hmatch_m : Matches m arr (idx + 1) :=
          ih (idx + 1) m hidx1_lt htail hlen_tail htail_eq
        have hidx_lt : idx < arr.len := by
          have : (arr.len : Nat) = arr.val.length := rfl
          omega
        refine ⟨hidx_lt, ?_⟩
        rw [if_neg (by
          have hge : (m :: rest).length ≥ 1 := by simp
          have hlt : idx + 1 < arr.len := by
            have : (arr.len : Nat) = arr.val.length := rfl
            omega
          omega)]
        refine ⟨?_, ?_⟩
        · have hg : arr.val.getD idx default = arr.val[idx]'hidx :=
            List.getD_eq_getElem arr.val default hidx
          rw [hg]; exact hhead.symm
        · rcases hmlr with hm | hm
          · left; rw [← hm]; exact hmatch_m
          · right; rw [← hm]; exact hmatch_m
  theorem matches_to_path_aux (arr : Slice Std.I64) :
      ∀ (m idx : Nat) (node : Tree), idx < arr.val.length → arr.val.length - idx = m →
        (Matches node arr idx ↔
          ∃ ns : List Tree, IsRootLeafPath node ns ∧ ns.length + idx = arr.val.length ∧
            NodeVals ns = (arr.val.drop idx).map (fun x => x.val)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      rintro idx node hidx hmeq
      cases node with
      | Null =>
        constructor
        · intro hM; exact absurd hM.2 (by simp)
        · rintro ⟨ns, hns, _, _⟩
          exact absurd hns (no_path_null ns)
      | Node v left right =>
        have hlenval : (arr.len : Nat) = arr.val.length := rfl
        constructor
        · -- forward: Matches → path
          rintro ⟨_, hveq, hcond⟩
          -- `arr.val[idx] = v.val`
          have hidx_eq : arr.val[idx]'hidx = v.val := by
            have hg : arr.val.getD idx default = arr.val[idx]'hidx :=
              List.getD_eq_getElem arr.val default hidx
            rw [hg] at hveq
            exact_mod_cast hveq
          by_cases hlen : idx + 1 = (arr.len : Nat)
          · -- leaf
            rw [if_pos hlen] at hcond
            obtain ⟨hln, hrn⟩ := hcond
            subst hln; subst hrn
            refine ⟨[Tree.Node v Tree.Null Tree.Null], ⟨rfl, ⟨v, rfl⟩⟩, ?_, ?_⟩
            · simp only [List.length_cons, List.length_nil]; omega
            · simp only [NodeVals, List.map]
              have hdrop1 : arr.val.drop (idx + 1) = [] := by
                apply List.eq_nil_of_length_eq_zero
                rw [List.length_drop]; omega
              have hcons := List.getElem_cons_drop (i := idx) hidx
              rw [← hcons, hdrop1]
              simp only [List.map_cons, List.map_nil]
              rw [← hidx_eq]
          · -- recurse
            rw [if_neg (fun h => hlen h)] at hcond
            have hidx1 : idx + 1 < arr.val.length := by omega
            have hmeasure : arr.val.length - (idx + 1) < m := by omega
            rcases hcond with hl | hr
            · obtain ⟨ns, hns, hlen', hvals⟩ := (IH _ hmeasure (idx + 1) left hidx1 rfl).mp hl
              cases ns with
              | nil => exact absurd hns (by simp [IsRootLeafPath])
              | cons k rest =>
                have hkl : k = left := by
                  cases rest with
                  | nil => exact (hns : k = left ∧ _).1
                  | cons j rest2 => exact (hns : k = left ∧ _ ∧ _).1
                refine ⟨Tree.Node v left right :: k :: rest,
                  ⟨rfl, ⟨v, left, right, rfl, Or.inl hkl⟩, hkl ▸ hns⟩, ?_, ?_⟩
                · simp only [List.length_cons, List.length_nil] at hlen' ⊢; omega
                · have hcons := List.getElem_cons_drop (i := idx) hidx
                  simp only [NodeVals, hvals]
                  rw [← hcons]; simp only [List.map_cons]; congr 1; exact hidx_eq.symm
            · obtain ⟨ns, hns, hlen', hvals⟩ := (IH _ hmeasure (idx + 1) right hidx1 rfl).mp hr
              cases ns with
              | nil => exact absurd hns (by simp [IsRootLeafPath])
              | cons k rest =>
                have hkr : k = right := by
                  cases rest with
                  | nil => exact (hns : k = right ∧ _).1
                  | cons j rest2 => exact (hns : k = right ∧ _ ∧ _).1
                refine ⟨Tree.Node v left right :: k :: rest,
                  ⟨rfl, ⟨v, left, right, rfl, Or.inr hkr⟩, hkr ▸ hns⟩, ?_, ?_⟩
                · simp only [List.length_cons, List.length_nil] at hlen' ⊢; omega
                · have hcons := List.getElem_cons_drop (i := idx) hidx
                  simp only [NodeVals, hvals]
                  rw [← hcons]; simp only [List.map_cons]; congr 1; exact hidx_eq.symm
        · -- backward: path → Matches
          rintro ⟨ns, hns, hlen, hvals⟩
          exact path_to_matches arr idx ns _ hidx hns hlen hvals

  -- Bridge between the index-based `Matches` predicate and the list-based root-to-leaf paths.
  theorem bridge (root : Tree) (arr : Slice Std.I64) (hne : root ≠ Tree.Null) :
      Matches root arr 0 ↔
        ∃ ns : List Tree, IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
          NodeVals ns = arr.val.map (fun x => x.val) := by
    have hzero : arr.val.drop 0 = arr.val := List.drop_zero
    constructor
    · intro hM
      have hb : (0 : Nat) < arr.val.length := by
        have h : (0 : Nat) < (arr.len : Nat) := by
          have := hM; rw [Matches.eq_def] at this; exact this.1
        simpa using h
      obtain ⟨ns, hns, hlen, hvals⟩ :=
        (matches_to_path_aux arr arr.val.length 0 root hb (by omega)).mp hM
      refine ⟨ns, hns, by omega, ?_⟩
      rw [hzero] at hvals; exact hvals
    · rintro ⟨ns, hns, hlen, hvals⟩
      have hb : (0 : Nat) < arr.val.length := by
        have : ns.length ≥ 1 := by
          cases ns with
          | nil => exact absurd hns (by simp [IsRootLeafPath])
          | cons _ _ => simp
        omega
      refine (matches_to_path_aux arr arr.val.length 0 root hb (by omega)).mpr ?_
      refine ⟨ns, hns, by omega, ?_⟩
      rw [hzero]; exact hvals

  -- Every node in a root-to-leaf path is non-null.
  theorem path_all_ne_null {t : Tree} {ns : List Tree}
      (h : IsRootLeafPath t ns) : ∀ n ∈ ns, n ≠ Tree.Null := by
    intro n hn
    cases ns with
    | nil => exact absurd hn (by simp)
    | cons a l =>
      cases l with
      | nil =>
        have hna : n = a := List.mem_singleton.mp hn
        have h2 : a = t ∧ IsLeaf a := h
        obtain ⟨_, v, hv⟩ := h2
        subst hna
        intro hc
        rw [hv] at hc
        exact absurd hc (by simp)
      | cons k rest =>
        have h2 : a = t ∧ IsChild a k ∧ IsRootLeafPath k (k :: rest) := h
        obtain ⟨hat, _, htail⟩ := h2
        rcases List.mem_cons.mp hn with hk | hk
        · -- n = a, head of path, non-null
          subst hk
          intro hc
          exact (path_head_ne_null h) (hat ▸ hc)
        · exact path_all_ne_null htail n hk

  -- The length of `NodeVals` equals the length of a list whose head is non-null,
  -- when all elements are non-null.
  theorem NodeVals_length_general (ls : List Tree)
      (hne : ∀ n ∈ ls, n ≠ Tree.Null) : (NodeVals ls).length = ls.length := by
    induction ls with
    | nil => simp [NodeVals]
    | cons a l ih =>
      have ha : a ≠ Tree.Null := hne a (by simp)
      cases l with
      | nil =>
        -- a is a leaf (singleton path not required; just compute NodeVals)
        -- NodeVals [a] where a ≠ Null: a must be a Node
        cases a with
        | Null => exact absurd rfl ha
        | Node v left right => simp [NodeVals]
      | cons k rest =>
        have hak : k ≠ Tree.Null := hne k (by simp)
        cases a with
        | Null => exact absurd rfl ha
        | Node v left right =>
          simp only [NodeVals, List.length_cons]
          have := ih (fun n hn => hne n (by simp [hn]))
          simp only [List.length_cons] at this
          omega

  -- The length of `NodeVals` equals the length of a path (since all its nodes are non-null).
  theorem NodeVals_length_of_path {t : Tree} {ns : List Tree}
      (h : IsRootLeafPath t ns) : (NodeVals ns).length = ns.length :=
    NodeVals_length_general ns (path_all_ne_null h)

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
    obtain ⟨ns₀, hns₀⟩ := path_exists root hne
    refine ⟨NodeVals ns₀, ⟨ns₀, hns₀, rfl⟩, ?_, ?_⟩
    · -- uniqueness of the path's value sequence
      intro ns hns
      have := path_unique (ns.length) root hone ns ns₀ le_rfl hns hns₀
      rw [this]
    · -- correctness of `is_valid_sequence`
      intro r hr
      -- The slice is nonempty, so `is_valid_sequence` reduces to `valid_from`.
      have hzval : ((0#usize : Std.Usize) : Nat) = 0 := rfl
      have hne0 : Slice.len arr ≠ 0#usize := by
        intro h0
        have hval : (Slice.len arr : Nat) = arr.val.length := rfl
        rw [h0, hzval] at hval
        omega
      have hvf : is_valid_sequence root arr = valid_from root arr (0#usize) := by
        conv_lhs => rw [is_valid_sequence]
        rw [if_neg hne0]
      rw [hvf] at hr
      -- bound for index 0
      have hzval : ((0#usize : Std.Usize) : Nat) = 0 := rfl
      have hbound : (0#usize : Std.Usize) < arr.len := by
        apply (UScalar.lt_equiv (0#usize : Std.Usize) arr.len).mpr
        have hval : arr.len.val = arr.val.length := rfl
        rw [hzval]
        omega
      -- valid_from iff Matches
      have hiff := valid_from_iff_matches (treeSize root) root rfl arr (0#usize : Std.Usize) hbound
      rw [hr] at hiff
      rw [hzval] at hiff
      -- bridge: Matches root arr 0 ↔ unique path equals arr.map
      rw [bridge root arr hne] at hiff
      constructor
      · intro hrtrue
        have hok : (ok r : Result Bool) = ok true := congrArg ok hrtrue
        obtain ⟨ns, hns, hlen, hvals⟩ := hiff.mp hok
        -- uniqueness: ns = ns₀
        have heq := path_unique (ns.length) root hone ns ns₀ le_rfl hns hns₀
        rw [heq] at hvals
        rw [hvals]
      · intro hmap
        have hlen₀ : ns₀.length = arr.val.length := by
          have := NodeVals_length_of_path hns₀
          rw [← hmap] at this
          simpa using this.symm
        have hok : (ok r : Result Bool) = ok true :=
          hiff.mpr ⟨ns₀, hns₀, hlen₀, by rw [hmap]⟩
        simpa using hok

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
