import Aegis.IsValidSequence.Code.Funs

/-
Proof of `spec_9` (check-if-a-string-is-a-valid-sequence-from-root-to-leaves-path-in-a-binary-tree).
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

  namespace ValidFromAux

 /-- The element of `arr` at index `idx` equals the value retrieved by `index_usize`. -/
  theorem index_usize_eq_ok (arr : Slice Std.I64) (idx : Usize) (hidx : (idx : Nat) < arr.val.length)
      (i1 : Std.I64) (h : Slice.index_usize arr idx = ok i1) :
      i1 = arr.val[(idx : Nat)]'hidx := by
    have key : arr[idx]? = some (arr.val[(idx:Nat)]'hidx) := by simp
    unfold Slice.index_usize at h
    rw [key] at h
    simp only [Result.ok.injEq] at h
    exact h.symm

 /-- The Result addition `idx + 1#usize` reduces to a `tryMk` of the underlying Nat sum. -/
  theorem usize_add_one_eq (idx : Usize) :
      (idx + 1#usize : Result Usize)
        = UScalar.tryMk UScalarTy.Usize ((idx : Nat) + ((1#usize : Usize) : Nat)) := by
    rfl

 /-- Any bound up to `5000` holds strictly below `2 ^ numBits`. -/
  theorem bound_le_5000 (c : ℕ) (hc : c ≤ 5000) :
      c < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
    have h : UScalarTy.numBits UScalarTy.Usize = System.Platform.numBits := by
      simp [UScalarTy.numBits]
    rw [h]
    rcases System.Platform.numBits_eq with h32 | h64
    · rw [h32]; omega
    · rw [h64]; omega

 /-- When the Nat value is within bounds, `tryMk` produces `ok` of the scalar. -/
  theorem tryMk_eq_ok (n : ℕ) (h : n < 2 ^ UScalarTy.numBits UScalarTy.Usize) :
      UScalar.tryMk UScalarTy.Usize n
        = ok (UScalar.ofNatCore n (by
            simpa [UScalar.check_bounds] using h)) := by
    unfold UScalar.tryMk UScalar.tryMkOpt
    rw [dif_pos]
    · rfl
    · simp only [UScalar.check_bounds]
      exact of_decide_eq_true (by simpa using h)

 /-- Case analysis on a `Result Bool` whose bind-with-a-function evaluates to `ok true`.
  Since the coinductive `Result` admits no destructor, we observe it one step via `cases`. -/
  theorem result_bool_bind_true {L : Result Bool} {f : Bool → Result Bool}
      (h : (do let b ← L; f b) = ok true) :
        (L = ok true ∧ f true = ok true) ∨
          (L = ok false ∧ f false = ok true) := by
    cases L
    case ret bval =>
      have e : (do let b ← ok bval; f b) = f bval := bind_tc_ok bval f
      rw [e] at h
      cases bval
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl ⟨rfl, h⟩
    case div =>
      exact absurd h (by simp)
    case vis i k =>
      exact absurd h (by simp)

 /-- The body function appearing inside `valid_from` after the value check and index
  successor have been computed. -/
  def vfbody (left right : Tree) (arr : Slice Std.I64) (i2 : Usize) : Result Bool :=
    if i2 = Slice.len arr then
      match left with
      | Tree.Null => match right with
          | Tree.Null => ok true
          | Tree.Node _ _ _ => ok false
      | Tree.Node _ _ _ => ok false
    else
      do let b ← valid_from left arr i2; if b = true then ok true else valid_from right arr i2

 /-- Semantic characterization of `valid_from`: if it returns `true`, then there is a
  root-to-leaf path starting at `node` whose value list is the suffix of `arr` beginning
  at `idx`. -/
  theorem valid_from_true (node : Tree) (arr : Slice Std.I64) (idx : Usize)
      (hidx : (idx : Nat) < arr.val.length)
      (hlen5000 : arr.val.length ≤ 5000)
      (h : valid_from node arr idx = ok true) :
      ∃ ns : List Tree,
        IsRootLeafPath node ns ∧ ns.length = arr.val.length - (idx : Nat) ∧
          NodeVals ns = (arr.val.map (fun x => x.val)).drop (idx : Nat) := by
    generalize hn : arr.val.length - (idx : Nat) = n
    induction n using Nat.strong_induction_on generalizing node idx with
    | _ n ih =>
      unfold valid_from at h
      have hlen : (Slice.len arr : Nat) = arr.val.length := rfl
      have hidx_lt : idx < Slice.len arr := by
        have : (idx : Nat) < (Slice.len arr : Nat) := by rw [hlen]; exact hidx
        exact_mod_cast this
      simp only [show ¬ (idx ≥ Slice.len arr) from not_le.mpr hidx_lt, if_false] at h
      cases node with
      | Null => simp at h
      | Node v left right =>
        have hidx_eq : Slice.index_usize arr idx
            = ok (arr.val[(idx : Nat)]'hidx) := by
          have key : arr[idx]? = some (arr.val[(idx : Nat)]'hidx) := by simp
          unfold Slice.index_usize
          rw [key]
        rw [hidx_eq] at h
        dsimp only at h
        set i1 : Std.I64 := arr.val[(idx : Nat)]'hidx with hi1
        have h2 := (bind_tc_ok i1 _).symm.trans h
        replace h := h2
        by_cases hvi : (v != i1) = true
        · rw [if_pos hvi] at h; exact absurd h (by simp)
        · rw [if_neg hvi] at h
          have hone : ((1#usize : Usize) : Nat) = 1 := by
            exact UScalar.ofNatCore_val_eq
              (UScalar.bound_suffices UScalarTy.Usize 1 (by decide))
          have hbound : (idx : Nat) + ((1#usize : Usize) : Nat)
              < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
            rw [hone]; exact bound_le_5000 _ (by omega)
          rw [usize_add_one_eq, tryMk_eq_ok _ hbound] at h
          set i2 : Usize := UScalar.ofNatCore ((idx : Nat) + 1)
            (by rw [hone] at hbound; exact hbound) with hi2
          have hi2val : (i2 : Nat) = (idx : Nat) + 1 := by
            rw [hi2]; exact UScalar.ofNatCore_val_eq _
          have hkey : (do let i2 ← ok i2; vfbody left right arr i2)
              = vfbody left right arr i2 := bind_tc_ok i2 (vfbody left right arr)
          have h : vfbody left right arr i2 = ok true := hkey.symm.trans h
          by_cases hlast : i2 = Slice.len arr
          · unfold vfbody at h
            rw [if_pos hlast] at h
            cases left with
            | Null =>
              cases right with
              | Null =>
                refine ⟨[Tree.Node v Tree.Null Tree.Null], ⟨rfl, ⟨v, rfl⟩⟩, ?_, ?_⟩
                · show ([Tree.Node v Tree.Null Tree.Null] : List Tree).length = n
                  have hn1 : n = 1 := by
                    have hlen_eq : (i2 : Nat) = (Slice.len arr : Nat) := by rw [hlast]
                    omega
                  simp [hn1]
                · have hveq : v = i1 := by
                    by_contra hc; apply hvi; simp [hc]
                  show v.val :: [] = (arr.val.map (fun x => x.val)).drop (idx : Nat)
                  have hidx' : (idx : Nat) < (arr.val.map (fun x => x.val)).length := by
                    simpa using hidx
                  have hlen_eq : (idx : Nat) + 1 = (arr.val.map (fun x => x.val)).length := by
                    have h1 : (i2 : Nat) = (Slice.len arr : Nat) := by rw [hlast]
                    simp only [List.length_map, hlen] at *
                    omega
                  rw [List.drop_eq_getElem_cons hidx']
                  have htail : (arr.val.map (fun x => x.val)).drop ((idx : Nat) + 1) = [] := by
                    apply List.drop_eq_nil_of_le; omega
                  rw [htail]
                  congr 1
                  simp only [List.getElem_map]
                  rw [hveq, hi1]
              | Node node0 node1 node2 => exact absurd h (by simp)
            | Node node0 node1 node2 => exact absurd h (by simp)
          · have hbody : (do let b ← valid_from left arr i2; if b = true then ok true else valid_from right arr i2) = ok true := by
              have hFeq : vfbody left right arr i2
                  = (do let b ← valid_from left arr i2; if b = true then ok true else valid_from right arr i2) := by
                unfold vfbody; rw [if_neg hlast]
              rw [← hFeq]; exact h
            have hi2_lt : (i2 : Nat) < arr.val.length := by
              rw [hi2val]
              have : (idx : Nat) + 1 ≤ arr.val.length := by omega
              rcases Nat.lt_or_ge (idx + 1) arr.val.length with hlt | hge
              · exact hlt
              · exfalso; apply hlast
                have : i2 = Slice.len arr := by
                  refine UScalar.val_eq_imp_iff.mpr ?_
                  simp only [hi2val, hlen]
                  omega
                exact this
            rcases result_bool_bind_true
                (f := fun b => if b then ok true else valid_from right arr i2) hbody with
              ⟨hL, _⟩ | ⟨hL, hrf⟩
            · have hlt_n : arr.val.length - (i2 : Nat) < n := by
                omega
              obtain ⟨ns_left, hpath_left, hlen_left, hvals_left⟩ :=
                ih (arr.val.length - (i2 : Nat)) hlt_n left i2 hi2_lt hL rfl
              refine ⟨Tree.Node v left right :: ns_left, ?_, ?_, ?_⟩
              · rcases ns_left with _ | ⟨m, rest⟩
                · simp at hlen_left; omega
                · have hm : m = left := by
                    rcases rest with _ | ⟨m', rest'⟩
                    · exact hpath_left.1
                    · exact hpath_left.1
                  rw [hm] at hpath_left ⊢
                  exact ⟨rfl, ⟨v, left, right, rfl, Or.inl rfl⟩, hpath_left⟩
              · simp only [List.length_cons]
                omega
              · have hveq : v = i1 := by
                  by_contra hc; apply hvi; simp [hc]
                simp only [NodeVals]
                rw [hvals_left]
                have hidx' : (idx : Nat) < (arr.val.map (fun x => x.val)).length := by
                  simpa using hidx
                conv_rhs => rw [List.drop_eq_getElem_cons hidx']
                rw [hi2val]
                congr 1
                rw [hveq, hi1]
                simp
            · have hright : valid_from right arr i2 = ok true := by
                have := hrf
                simpa using this
              have hlt_n : arr.val.length - (i2 : Nat) < n := by
                have h1 := hi2val; have h2 := hn; have h3 := hidx_lt; omega
              obtain ⟨ns_right, hpath_right, hlen_right, hvals_right⟩ :=
                ih (arr.val.length - (i2 : Nat)) hlt_n right i2 hi2_lt hright rfl
              refine ⟨Tree.Node v left right :: ns_right, ?_, ?_, ?_⟩
              · rcases ns_right with _ | ⟨m, rest⟩
                · simp at hlen_right; omega
                · have hm : m = right := by
                    rcases rest with _ | ⟨m', rest'⟩
                    · exact hpath_right.1
                    · exact hpath_right.1
                  rw [hm] at hpath_right ⊢
                  exact ⟨rfl, ⟨v, left, right, rfl, Or.inr rfl⟩, hpath_right⟩
              · simp only [List.length_cons]
                omega
              · have hveq : v = i1 := by
                  by_contra hc; apply hvi; simp [hc]
                simp only [NodeVals]
                rw [hvals_right]
                have hidx' : (idx : Nat) < (arr.val.map (fun x => x.val)).length := by
                  simpa using hidx
                conv_rhs => rw [List.drop_eq_getElem_cons hidx']
                rw [hi2val]
                congr 1
                rw [hveq, hi1]
                simp

  end ValidFromAux

  /-- If `is_valid_sequence(root, arr)` returns `true`, then there exists a root-to-leaf path in `root` whose sequence of node values equals `arr`. That is, there exists a sequence of nodes `n_0, n_1, ..., n_{k-1}` such that `k = len(arr)`, `n_0 = root`, `n_{k-1}` is a leaf, for each `i` with `0 <= i < k-1`, `n_{i+1}` is a child of `n_i`, and for each `i` with `0 <= i < k`, the value of `n_i` equals `arr[i]`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_9 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root)
      (hok : is_valid_sequence root arr = ok true) :
      ∃ ns : List Tree,
        IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
          NodeVals ns = arr.val.map (fun x => x.val) := by
    have hlen0 : ¬ (Slice.len arr = 0#usize) := by
      intro hc
      have h0 : (Slice.len arr : Nat) = ((0#usize : Usize) : Nat) := by rw [hc]
      have hlen_eq : (Slice.len arr : Nat) = arr.val.length := rfl
      have hz : ((0#usize : Usize) : Nat) = 0 := rfl
      omega
    have hok' : valid_from root arr 0#usize = ok true := by
      have := hok
      unfold is_valid_sequence at this
      rw [if_neg hlen0] at this
      exact this
    have hidx : ((0#usize : Usize) : Nat) < arr.val.length := by
      have : ((0#usize : Usize) : Nat) = 0 := rfl
      omega
    obtain ⟨ns, hpath, hlen_eq, hvals⟩ :=
      ValidFromAux.valid_from_true root arr 0#usize hidx hlen_max hok'
    refine ⟨ns, hpath, ?_, ?_⟩
    · simpa using hlen_eq
    · simpa using hvals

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
