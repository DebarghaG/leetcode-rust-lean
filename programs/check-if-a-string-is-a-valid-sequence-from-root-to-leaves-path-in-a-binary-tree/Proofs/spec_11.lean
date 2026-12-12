import Aegis.IsValidSequence.Code.Funs

/-
Proof of `spec_11` (check-if-a-string-is-a-valid-sequence-from-root-to-leaves-path-in-a-binary-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsValidSequence.is_valid_sequence`

LeetCode problem `check-if-a-string-is-a-valid-sequence-from-root-to-leaves-path-in-a-binary-tree`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

set_option linter.deprecated false

open Aeneas.Std in
#print Aeneas.Std.Result

/-- `2 ^ numBits` for the in-chain `Usize` is at least `2 ^ 32`, hence larger than
    any reasonable bound such as `5000`. -/
theorem two_pow_numBits_gt : (5000 : Nat) < 2 ^ Std.UScalarTy.Usize.numBits := by
  have h : Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [h]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num

/-- Injectivity of `ok` on `Result`. -/
theorem result_ok_inj {α : Type*} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  rw [Aeneas.Std.Result.ok.injEq] at h
  exact h

#print Aeneas.Std.Result.ofOption

/-- For an in-bounds `Usize` index, the slice's `getElem?` returns `some`. -/
theorem slice_getElem?_eq_some {α : Type} (v : Slice α) (i : Usize)
    (h : i.val < v.val.length) :
    getElem? v i = some (getElem v i h) := by
  rw [getElem?]
  show (v.val)[(i : Nat)]? = some (v.val)[(i : Nat)]
  exact List.getElem?_eq_getElem h

/-- For an in-bounds `Usize` index, `Slice.index_usize` returns `ok`. -/
theorem slice_index_usize_ok {α : Type} (v : Slice α) (i : Usize)
    (h : i.val < v.val.length) :
    ∃ x, Slice.index_usize v i = ok x := by
  obtain ⟨x, hx⟩ : ∃ x, getElem? v i = some x := ⟨_, slice_getElem?_eq_some v i h⟩
  refine ⟨x, ?_⟩
  unfold Slice.index_usize
  rw [hx]

/-- The `Nat` value of `ofNatCore` is the natural number it was built from. -/
theorem val_ofNatCore {ty : Aeneas.Std.UScalarTy} (x : Nat) (h : x < 2 ^ ty.numBits) :
    (Aeneas.Std.UScalar.ofNatCore (ty := ty) x h).val = x := rfl

/-- Computing the value extracted when `idx + 1` succeeds (no overflow). -/
theorem probe_add (idx : Std.Usize) (m : Std.Usize)
    (hx : (idx + 1#usize : Result Std.Usize) = ok m) :
    (m.val) = idx.val + 1 := by
  have hval1 : ((1#usize : Std.Usize)).val = 1 := by rfl
  by_cases hb : Aeneas.Std.UScalar.check_bounds Std.UScalarTy.Usize
      (idx.val + ((1#usize : Std.Usize)).val) = true
  · have key : (idx + 1#usize : Result Std.Usize)
        = ok (Aeneas.Std.UScalar.ofNatCore (ty := Std.UScalarTy.Usize)
            (idx.val + ((1#usize : Std.Usize)).val)
            (Aeneas.Std.UScalar.check_bounds_imp_inBounds hb)) := by
      show Aeneas.Std.UScalar.add idx (1#usize) = _
      unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk
      rw [Aeneas.Std.UScalar.tryMkOpt, dite_eq_left hb]
      rfl
    rw [key] at hx
    have hval := result_ok_inj hx
    have hval2 := congrArg Aeneas.Std.UScalar.val hval
    rw [val_ofNatCore, hval1] at hval2
    exact hval2.symm
  · -- check_bounds failed: then `idx + 1` is overflow (`fail`), contradicting `= ok m`
    exfalso
    have key : (idx + 1#usize : Result Std.Usize)
        = Aeneas.Std.Result.ofOption (none : Option Std.Usize)
            Aeneas.Std.Error.integerOverflow := by
      show Aeneas.Std.UScalar.add idx (1#usize) = _
      unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk
      rw [Aeneas.Std.UScalar.tryMkOpt, dite_eq_right hb]
    rw [key] at hx
    -- `hx : fail integerOverflow = ok m`; evaluate both sides to a contradiction
    exact absurd hx (by simp)

/-- When `idx + 1` does not overflow, the addition returns `ok` with the
    expected value. -/
theorem probe_add_ok (idx : Std.Usize)
    (hb : Aeneas.Std.UScalar.check_bounds Std.UScalarTy.Usize
      (idx.val + ((1#usize : Std.Usize)).val) = true) :
    ∃ m, (idx + 1#usize : Result Std.Usize) = ok m ∧ m.val = idx.val + 1 := by
  have key : (idx + 1#usize : Result Std.Usize)
      = ok (Aeneas.Std.UScalar.ofNatCore (ty := Std.UScalarTy.Usize)
          (idx.val + ((1#usize : Std.Usize)).val)
          (Aeneas.Std.UScalar.check_bounds_imp_inBounds hb)) := by
    show Aeneas.Std.UScalar.add idx (1#usize) = _
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk
    rw [Aeneas.Std.UScalar.tryMkOpt, dite_eq_left hb]
    rfl
  refine ⟨_, key, ?_⟩
  show (Aeneas.Std.UScalar.ofNatCore (ty := Std.UScalarTy.Usize)
      (idx.val + ((1#usize : Std.Usize)).val)
      (Aeneas.Std.UScalar.check_bounds_imp_inBounds hb)).val = idx.val + 1
  rw [val_ofNatCore]
  have hval1 : ((1#usize : Std.Usize)).val = 1 := by rfl
  rw [hval1]

theorem stdbind_ok {R S : Type*} (a : R) (f : R → Result S) :
    Std.bind (ok a) f = f a := by
  exact Std.pure_bind a f



open Data.Coinductive in
/-- One-step unfolding equation for `ITree.bind`, obtained from the
    fixpoint characterization. -/
theorem itree_bind_eq {E : Effect} {R : Type*} {S : Type*}
    (t1 : ITree E R) (f : R → ITree E S) :
    ITree.bind t1 f =
      match t1.unfold with
      | ITreeF.ret r => f r
      | ITreeF.div => ITree.div
      | ITreeF.vis i k => ITree.vis i fun o => ITree.bind (k o) f := by
  conv_lhs => unfold ITree.bind
  
  rfl

open Data.Coinductive in
theorem itree_bind_ok {R S : Type*} (a : R) (f : R → ITree RustEffect S) :
    ITree.bind (ITree.ret a) f = f a := by
  rw [itree_bind_eq]; rfl

open Data.Coinductive in
theorem itree_bind_div {R S : Type*} (f : R → ITree RustEffect S) :
    ITree.bind ITree.div f = ITree.div := by
  rw [itree_bind_eq]; rfl

open Data.Coinductive in
theorem itree_bind_vis {R S : Type*} (i : RustEffect.Input) (k : RustEffect.O i → ITree RustEffect R)
    (f : R → ITree RustEffect S) :
    ITree.bind (ITree.vis i k) f = ITree.vis i fun o => ITree.bind (k o) f := by
  rw [itree_bind_eq]; rfl

open Data.Coinductive in
/-- `Std.bind` on a `div`. -/
theorem stdbind_div {R S : Type*} (f : R → Result S) :
    Std.bind (div : Result R) f = div :=
  bind_div f

open Data.Coinductive in
/-- `Std.bind` on a `vis`. -/
theorem stdbind_vis {R S : Type*} (i : RustEffect.Input) (k : RustEffect.O i → Result R)
    (f : R → Result S) :
    Std.bind (vis i k) f = vis i fun o => Std.bind (k o) f :=
  bind_vis i k f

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

  /-- Prepend a parent to a root-to-leaf path that starts at one of the children. -/
  theorem isRootLeafPath_cons {p c : Tree} {ns : List Tree}
      (hc : IsChild p c) (h : IsRootLeafPath c ns) :
      IsRootLeafPath p (p :: ns) := by
    cases ns with
    | nil => exact absurd h (by simp [IsRootLeafPath])
    | cons q rest =>
      have hqc : q = c := by
        revert h
        match c, q, rest with
        | _, q, [] => intro h; exact h.1
        | c, q, m :: rest' => intro h; exact h.1
      subst hqc
      exact ⟨rfl, hc, h⟩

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

 /-- Unfolding equation for `valid_from`, written in terms of `Nat` coercions of the
    `Usize` index. -/
  theorem valid_from_eq (node : Tree) (arr : Slice Std.I64) (idx : Std.Usize) :
      valid_from node arr idx =
        (if (idx : Nat) ≥ arr.val.length then ok false
         else match node with
          | Tree.Null => ok false
          | Tree.Node v left right =>
            (do let i1 ← arr.index_usize idx
                if (v != i1) = true then ok false
                else
                  let i2 ← idx + 1#usize
                  if i2 = (Slice.len arr : Std.Usize)
                  then (match left with
                        | Tree.Null => (match right with
                            | Tree.Null => ok true
                            | Tree.Node _ _ _ => ok false)
                        | Tree.Node _ _ _ => ok false)
                  else
                    let b ← valid_from left arr i2
                    if b = true then ok true else valid_from right arr i2)) := by
    rw [Aegis.IsValidSequence.valid_from.eq_def]
    rfl

  /-- Unfolding equation for `valid_from` on a concrete `Tree.Node`, with the
    outer match already resolved. -/
  theorem valid_from_node_eq (v : I64) (left right : Tree) (arr : Slice Std.I64)
      (idx : Std.Usize) :
      valid_from (Tree.Node v left right) arr idx =
        (if (idx : Nat) ≥ arr.val.length then ok false
         else
            (do let i1 ← arr.index_usize idx
                if (v != i1) = true then ok false
                else
                  let i2 ← idx + 1#usize
                  if i2 = (Slice.len arr : Std.Usize)
                  then (match left with
                        | Tree.Null => (match right with
                            | Tree.Null => ok true
                            | Tree.Node _ _ _ => ok false)
                        | Tree.Node _ _ _ => ok false)
                  else
                    let b ← valid_from left arr i2
                    if b = true then ok true else valid_from right arr i2)) := by
    conv_lhs => rw [valid_from_eq]

  /-- Auxiliary: if `valid_from node arr idx` returns `true`, there is a root-to-leaf
    path starting at `node` whose length is `len(arr) - idx.toNat`. -/
  theorem valid_from_true_exists_path (arr : Slice Std.I64) :
      ∀ (fuel : Nat) (idx : Std.Usize) (node : Tree),
        (idx : Nat) ≤ arr.val.length → arr.val.length - (idx : Nat) = fuel →
        valid_from node arr idx = ok true →
        ∃ ns : List Tree, IsRootLeafPath node ns ∧ ns.length = arr.val.length - (idx : Nat) := by
    intro fuel
    induction fuel with
    | zero =>
      intro idx node hle hfuel hval
      -- idx.toNat = len here, so valid_from returns false; contradiction
      rw [valid_from_eq] at hval
      have hge : (idx : Nat) ≥ arr.val.length := by omega
      simp only [hge, if_true] at hval
      simp at hval
    | succ fuel ih =>
      intro idx node hle hfuel hval
      by_cases hge : (idx : Nat) ≥ arr.val.length
      · rw [valid_from_eq] at hval
        simp only [hge, if_true] at hval
        simp at hval
      · cases node with
        | Null =>
          rw [valid_from_eq] at hval
          simp only [hge, if_false] at hval
          simp at hval
        | Node v left right =>
          rw [valid_from_node_eq] at hval
          simp only [hge, if_false] at hval
          generalize hx : arr.index_usize idx = x at hval
          cases x with
          | ret i1 =>
            rw [stdbind_ok] at hval
            by_cases hvi : (v != i1) = true
            · rw [if_pos hvi] at hval; simp at hval
            · rw [if_neg hvi] at hval
              generalize hx2 : (idx + 1#usize : Result Std.Usize) = y at hval
              cases y with
              | ret m =>
                rw [stdbind_ok] at hval
                by_cases hm : (m = (Slice.len arr : Std.Usize))
                · rw [if_pos hm] at hval
                  cases left with
                  | Null =>
                    cases right with
                    | Null =>
                      refine ⟨[Tree.Node v Tree.Null Tree.Null], ⟨rfl, ⟨v, rfl⟩⟩, ?_⟩
                      have hmval : (m : Nat) = arr.val.length := by
                        have := congrArg (fun u : Std.Usize => (u : Nat)) hm
                        simpa using this
                      have hmcast : (m : Nat) = (idx : Nat) + 1 := probe_add idx m hx2
                      simp only [List.length_cons, List.length_nil]
                      omega
                    | Node _ _ _ => simp at hval
                  | Node _ _ _ => simp at hval
                · rw [if_neg hm] at hval
                  generalize hx3 : valid_from left arr m = z at hval
                  cases z with
                  | ret b =>
                    rw [stdbind_ok] at hval
                    by_cases hb : b = true
                    · have hvalL : valid_from left arr m = ok true := by
                        rw [hx3, hb]
                      have hmcast : (m : Nat) = (idx : Nat) + 1 := probe_add idx m hx2
                      have hmle : (m : Nat) ≤ arr.val.length := by omega
                      have hlen : arr.val.length - (m : Nat) = fuel := by omega
                      obtain ⟨ns', hpath, hlen'⟩ := ih m left hmle hlen hvalL
                      refine ⟨Tree.Node v left right :: ns',
                        isRootLeafPath_cons ⟨v, left, right, rfl, Or.inl rfl⟩ hpath, ?_⟩
                      simp only [List.length_cons]; omega
                    · rw [if_neg hb] at hval
                      -- hval : valid_from right arr m = ok true
                      have hmcast : (m : Nat) = (idx : Nat) + 1 := probe_add idx m hx2
                      have hmle : (m : Nat) ≤ arr.val.length := by omega
                      have hlen : arr.val.length - (m : Nat) = fuel := by omega
                      obtain ⟨ns', hpath, hlen'⟩ := ih m right hmle hlen hval
                      refine ⟨Tree.Node v left right :: ns',
                        isRootLeafPath_cons ⟨v, left, right, rfl, Or.inr rfl⟩ hpath, ?_⟩
                      simp only [List.length_cons]; omega
                  | div => simp at hval
                  | vis i k => simp at hval
              | div => simp at hval
              | vis i k => simp at hval
          | div =>
            rw [stdbind_div] at hval; simp at hval
          | vis i k =>
            rw [stdbind_vis] at hval; simp at hval

  /-- `valid_from` always terminates: it returns some `ok` value (it never divges
    or fails) when the index is bounded by the length of the array. -/
  theorem valid_from_terminates (arr : Slice Std.I64)
      (hlen_max : arr.val.length ≤ 5000) :
      ∀ (fuel : Nat) (idx : Std.Usize) (node : Tree),
        (idx : Nat) ≤ arr.val.length → arr.val.length - (idx : Nat) = fuel →
        ∃ a, valid_from node arr idx = ok a := by
    intro fuel
    induction fuel with
    | zero =>
      intro idx node hle hfuel
      refine ⟨false, ?_⟩
      rw [valid_from_eq]
      have hge : (idx : Nat) ≥ arr.val.length := by omega
      simp only [hge, if_true]
    | succ fuel ih =>
      intro idx node hle hfuel
      by_cases hge : (idx : Nat) ≥ arr.val.length
      · refine ⟨false, ?_⟩
        rw [valid_from_eq]
        simp only [hge, if_true]
      · cases node with
        | Null =>
          refine ⟨false, ?_⟩
          rw [valid_from_eq]
          simp only [hge, if_false]
        | Node v left right =>
          rw [valid_from_eq]
          simp only [hge, if_false]
          -- index_usize succeeds since idx < len
          have hidx : (idx : Nat) < arr.val.length := by omega
          obtain ⟨i1, hi1⟩ := slice_index_usize_ok arr idx hidx
          rw [hi1, stdbind_ok]
          by_cases hvi : (v != i1) = true
          · exact ⟨false, by rw [if_pos hvi]⟩
          · rw [if_neg hvi]
            -- idx + 1 does not overflow because len ≤ 5000 < 2^64
            have hbounds : Aeneas.Std.UScalar.check_bounds Std.UScalarTy.Usize
                (idx.val + ((1#usize : Std.Usize)).val) = true := by
              have hval1 : ((1#usize : Std.Usize)).val = 1 := by rfl
              rw [hval1]
              unfold Aeneas.Std.UScalar.check_bounds
              simp only [decide_eq_true_eq]
              have hle2 : idx.val + 1 ≤ arr.val.length := by omega
              have hmax : arr.val.length ≤ 5000 := hlen_max
              have hbig : (5000 : Nat) < 2 ^ Std.UScalarTy.Usize.numBits :=
                two_pow_numBits_gt
              omega
            obtain ⟨m, hm, hmval⟩ := probe_add_ok idx hbounds
            rw [hm, stdbind_ok]
            by_cases hmle : (m = (Slice.len arr : Std.Usize))
            · -- leaf case: result is ok true or ok false depending on children
              rw [if_pos hmle]
              cases left with
              | Null =>
                cases right with
                | Null => exact ⟨true, rfl⟩
                | Node _ _ _ => exact ⟨false, rfl⟩
              | Node _ _ _ => exact ⟨false, rfl⟩
            · rw [if_neg hmle]
              -- recursive calls on left/right at index m, with fuel
              have hmcast : (m : Nat) = (idx : Nat) + 1 := hmval
              have hmle' : (m : Nat) ≤ arr.val.length := by omega
              have hlen : arr.val.length - (m : Nat) = fuel := by omega
              -- left call terminates
              obtain ⟨aL, haL⟩ := ih m left hmle' hlen
              by_cases hb : aL = true
              · refine ⟨true, ?_⟩
                rw [haL, stdbind_ok, if_pos hb]
              · rw [haL, stdbind_ok, if_neg hb]
                -- right call terminates
                obtain ⟨aR, haR⟩ := ih m right hmle' hlen
                exact ⟨aR, haR⟩

  /-- If there is no root-to-leaf path in `root` of length exactly `len(arr)`, then `is_valid_sequence(root, arr)` returns `false`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_11 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root)
      (hnone : ¬ ∃ ns : List Tree, IsRootLeafPath root ns ∧ ns.length = arr.val.length) :
      is_valid_sequence root arr = ok false := by
    -- `Slice.len arr = arr.val.length` and `0#usize` coerces to `0`.
    have hlen_eq : (Slice.len arr : Nat) = arr.val.length := rfl
    -- The length is positive, so the initial `if` guard is false.
    have hne : (Slice.len arr : Std.Usize) ≠ 0#usize := by
      intro h
      have : (Slice.len arr : Nat) = 0 := by
        have := congrArg (fun u : Std.Usize => (u : Nat)) h
        simpa using this
      omega
    -- Unfold `is_valid_sequence`.
    show (if (Slice.len arr : Std.Usize) = 0#usize then ok false
          else valid_from root arr 0#usize) = ok false
    rw [if_neg hne]
    -- `valid_from` terminates with some value `a`.
    obtain ⟨a, ha⟩ := valid_from_terminates arr hlen_max arr.val.length 0#usize root
      (by simp) (by simp)
    -- `0#usize` coerces to `0`, so length minus zero is the full length.
    cases a with
    | false => exact ha
    | true =>
      exfalso
      have hle : ((0#usize : Std.Usize) : Nat) ≤ arr.val.length := by simp
      have hfuel : arr.val.length - ((0#usize : Std.Usize) : Nat) = arr.val.length := by simp
      obtain ⟨ns, hpath, hlen'⟩ :=
        valid_from_true_exists_path arr arr.val.length 0#usize root hle hfuel ha
      exact hnone ⟨ns, hpath, by simpa using hlen'⟩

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
