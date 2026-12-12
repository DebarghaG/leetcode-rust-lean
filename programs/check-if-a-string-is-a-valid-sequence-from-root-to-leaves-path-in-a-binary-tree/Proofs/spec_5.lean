import Aegis.IsValidSequence.Code.Funs

/-
Proof of `spec_5` (check-if-a-string-is-a-valid-sequence-from-root-to-leaves-path-in-a-binary-tree).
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

  /-- Binding on `ok` (pure) in the Aeneas Result monad reduces to applying the
      continuation. -/
  theorem bind_ok_eq {α β : Type} (x : α) (f : α → Result β) :
      (do let y ← ok x; f y) = f x :=
    Std.pure_bind x fun y => f y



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
  theorem index_usize_eq_ok {α : Type} (v : Slice α) (i : Usize)
      (h : (i : Nat) < v.val.length) :
      v.index_usize i = ok (v.val[(i : Nat)]) := by
    unfold Aeneas.Std.Slice.index_usize
    cases ho : v.val[(i : Nat)]? with
    | none =>
      have hge := List.getElem?_eq_getElem (l := v.val) (i := (i : Nat)) h
      rw [ho] at hge
      exact absurd hge (by simp)
    | some x =>
      have hge := List.getElem?_eq_getElem (l := v.val) (i := (i : Nat)) h
      rw [ho] at hge
      simp only [Option.some.injEq] at hge
      subst hge
      rfl

 /-- The value of `Usize.ofNatCore x h` is `x`. -/
  theorem ofNatCore_val (x : Nat) (h : x < 2 ^ UScalarTy.Usize.numBits) :
      (Usize.ofNatCore x h : Usize).val = x :=
    Aeneas.Std.UScalar.ofNatCore_val_eq h

  theorem zero_val : (0#usize : Usize).val = 0 :=
    Aeneas.Std.UScalar.ofNatCore_val_eq (by norm_num : (0:Nat) < 2 ^ UScalarTy.Usize.numBits)



  theorem numBits_eq : UScalarTy.Usize.numBits = System.Platform.numBits := rfl

  theorem one_lt_numBits : (1:Nat) < 2 ^ UScalarTy.Usize.numBits := by
    have h : 0 < UScalarTy.Usize.numBits := by
      rw [numBits_eq]; exact System.Platform.numBits_pos
    calc (1:Nat) < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h

  theorem cond0_false (h : (1:Nat) < 2 ^ UScalarTy.Usize.numBits) :
      ¬ (Usize.ofNatCore 1 h = (0#usize : Usize)) := by
    rw [UScalar.val_eq_imp_iff, ofNatCore_val, zero_val]
    omega

  theorem cond1_false (h : (1:Nat) < 2 ^ UScalarTy.Usize.numBits) :
      ¬ ((0#usize : Usize) ≥ Usize.ofNatCore 1 h) := by
    rw [ge_iff_le, UScalar.le_equiv, ofNatCore_val, zero_val]
    omega

  /-- The leaf-check reduction performed at the end of a length-1 path. -/
  def leafCheck (l rr : Tree) : Result Bool :=
    match l with
    | Tree.Null =>
      match rr with
      | Tree.Null => ok true
      | Tree.Node _ _ _ => ok false
    | Tree.Node _ _ _ => ok false

  /-- One-step reduction of `valid_from` at a `Node` when the index lookup
      succeeds. -/
  theorem valid_from_node_step (arr : Slice Std.I64) (v : Std.I64) (l rr : Tree)
      (iv : Usize) (i3 : Usize) (hi : iv.val < arr.val.length)
      (hidx : arr.index_usize iv = ok (arr.val[iv.val])) (hi3 : Slice.len arr = i3) :
      valid_from (Tree.Node v l rr) arr iv =
        (do let i1 ← ok (arr.val[iv.val]);
            if (v != i1) = true then (ok false : Result Bool)
            else do
              let i2 ← iv + 1#usize
              if i2 = i3 then leafCheck l rr
              else do
                let b ← valid_from l arr i2
                if b = true then ok true else valid_from rr arr i2) := by
    conv_lhs =>
      unfold valid_from
      simp only [hidx, hi3]
      rw [if_neg (by
        simp only [ge_iff_le, UScalar.le_equiv]
        have hlv : (Slice.len arr).val = arr.val.length := rfl
        rw [hi3] at hlv
        omega)]
    rfl

  /-- The index-arithmetic source `0#usize + 1#usize` in the Result monad equals
      `ok (ofNatCore 1 h)` for any valid bound proof `h`. -/
  theorem arith_01_eq (h : (1:Nat) < 2 ^ UScalarTy.Usize.numBits) :
      (0#usize + 1#usize : Result (UScalar UScalarTy.Usize))
        = ok (Usize.ofNatCore 1 h) := by
    show UScalar.add (0#usize : UScalar UScalarTy.Usize) (1#usize)
        = ok (Usize.ofNatCore 1 h)
    show UScalar.tryMk UScalarTy.Usize
        ((0#usize : UScalar UScalarTy.Usize).val + (1#usize : UScalar UScalarTy.Usize).val)
        = ok (Usize.ofNatCore 1 h)
    have hval : ((0#usize : UScalar UScalarTy.Usize).val + (1#usize : UScalar UScalarTy.Usize).val)
        = 1 := by
      rw [zero_val]
      rfl
    rw [hval]
    unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
      Aeneas.Std.UScalar.check_bounds
    norm_num
    have hnb : ¬ (System.Platform.numBits = 0) := by
      have : 0 < System.Platform.numBits := System.Platform.numBits_pos
      omega
    rw [dif_neg hnb]
    rfl

  /-- The continuation after computing the next index. -/
  def innerCont (arr : Slice Std.I64) (l rr : Tree) (i2 : UScalar UScalarTy.Usize) :
      Result Bool :=
    if i2 = Usize.ofNatCore 1 one_lt_numBits then leafCheck l rr
    else do
      let b ← valid_from l arr i2
      if b = true then ok true else valid_from rr arr i2

  /-- The inner index-arithmetic bind reduces to the leaf check. -/
  theorem inner_arith_reduce (arr : Slice Std.I64) (l rr : Tree) :
      (do let i2 ← (0#usize + 1#usize : Result (UScalar UScalarTy.Usize));
          if i2 = Usize.ofNatCore 1 one_lt_numBits then leafCheck l rr
          else do
            let b ← valid_from l arr i2
            if b = true then ok true else valid_from rr arr i2)
        = leafCheck l rr := by
    rw [arith_01_eq one_lt_numBits, bind_ok_eq, if_pos rfl]

  theorem spec_5 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (hlen_one : arr.val.length = 1) (htree : AllDigits root) :
      ∀ r, is_valid_sequence root arr = ok r →
        (r = true ↔ root = Tree.Node (arr.val[0]'(by omega)) Tree.Null Tree.Null) := by
    intro r hr
    have hlen1 : arr.val.length = 1 := hlen_one
    unfold is_valid_sequence at hr
    simp only [Aeneas.Std.Slice.len, hlen1] at hr
    have hge : (0#usize : Usize) < arr.val.length := by
      have : ((0#usize : Usize) : Nat) = 0 := rfl
      omega
    have hidx : arr.index_usize (0#usize) = ok (arr.val[(0#usize : Nat)]) :=
      index_usize_eq_ok arr (0#usize) hge
    -- the index element agrees with arr.val[0]
    have hgelem : (arr.val[(0#usize : Nat)]) = (arr.val[0]'(by omega)) := by
      congr 1
    rcases root with _ | ⟨v, l, rr⟩
    · -- root = Null: outer if gives ok false
      rw [if_neg (cond0_false _)] at hr
      have hval : valid_from Tree.Null arr (0#usize) = ok false := by
        unfold valid_from
        rw [if_neg (by
          simp only [ge_iff_le, UScalar.le_equiv]
          have hlv : (Slice.len arr).val = arr.val.length := rfl
          rw [hlen1] at hlv; omega)]
      rw [hval] at hr
      have : r = false := by simpa using hr.symm
      subst this
      simp
    · -- root = Tree.Node v l rr
      rw [if_neg (cond0_false _)] at hr
      -- hr : valid_from (Tree.Node v l rr) arr 0#usize = ok r
      have hi3 : Slice.len arr = Usize.ofNatCore 1 one_lt_numBits := by
        simp only [Aeneas.Std.Slice.len, hlen1]
      rw [valid_from_node_step arr v l rr (0#usize)
          (Usize.ofNatCore 1 one_lt_numBits)
          hge hidx hi3] at hr
      -- hr : (do let i1 ← ok (arr.val[0#usize]); if v != i1 ...) = ok r
      rw [bind_ok_eq] at hr
      -- hr : (if v != (arr.val[0#usize]) ... ) = ok r
      by_cases hv : (v.val = (arr.val[0]'(by omega)).val)
      · -- values match: need v != i1 to be false
        have hveq : v = (arr.val[(0#usize : Nat)]) :=
          IScalar.val_eq_imp _ _ hv
        have hne : ¬ ((v != (arr.val[(0#usize : Nat)])) = true) := by
          rw [hveq]
          simp
        rw [if_neg hne] at hr
        -- reduce the inner pure bind `let i2 ← 0#usize + 1#usize`
        -- the bound value 0#usize + 1#usize is defeq to ok (scalar sum), and the
        -- scalar sum equals ofNatCore 1, so the inner if reduces to leafCheck
        rw [inner_arith_reduce arr l rr] at hr
        -- now hr : leafCheck l rr = ok r
        rcases l with _ | ⟨w1, ll, lr⟩
        · rcases rr with _ | ⟨w2, rl2, rr2⟩
          · -- both Null: result ok true
            simp only [leafCheck] at hr
            have htrue : r = true := by simpa using hr.symm
            subst htrue
            have hv0 : v = (arr.val[0]'(by omega)) := by rw [hveq, hgelem]
            simp [hv0]
          · -- rr is Node: result ok false
            simp only [leafCheck] at hr
            have hfalse : r = false := by simpa using hr.symm
            subst hfalse
            constructor
            · intro h; exact absurd h (by decide)
            · intro h
              rw [Tree.Node.injEq] at h
              exact absurd h.2.2 (by simp)
        · -- l is Node: result ok false
          simp only [leafCheck] at hr
          have hfalse : r = false := by simpa using hr.symm
          subst hfalse
          constructor
          · intro h; exact absurd h (by decide)
          · intro h
            rw [Tree.Node.injEq] at h
            exact absurd h.2.1 (by simp)
      · -- values differ: result is ok false
        have hvne : v ≠ (arr.val[(0#usize : Nat)]) := by
          intro h
          apply hv
          rw [h, hgelem]
        have hne : ((v != (arr.val[(0#usize : Nat)])) = true) := by
          simpa using hvne
        rw [if_pos hne] at hr
        have hrfalse : r = false := by simpa using hr.symm
        subst hrfalse
        constructor
        · intro h; exact absurd h (by decide)
        · intro h
          rw [Tree.Node.injEq] at h
          exact absurd (congrArg (fun x => x.val) h.1) hv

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
