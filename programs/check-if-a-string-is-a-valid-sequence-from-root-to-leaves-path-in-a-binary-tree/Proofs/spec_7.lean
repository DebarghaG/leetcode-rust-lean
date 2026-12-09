import Aegis.IsValidSequence.Code.Funs

/-
Proof of `spec_7` (check-if-a-string-is-a-valid-sequence-from-root-to-leaves-path-in-a-binary-tree).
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

 /-- For an in-bounds index, `index_usize` returns the element. -/
  theorem index_usize_eq (arr : Slice Std.I64) (idx : Std.Usize)
      (h : (idx : Nat) < arr.val.length) :
      Slice.index_usize arr idx = ok (arr.val[(idx : Nat)]'h) := by
    unfold Slice.index_usize
    have : arr[(idx : Nat)]? = some (arr.val[(idx : Nat)]'h) := by simp
    rw [show arr[idx]? = arr[(idx : Nat)]? from rfl, this]

 /-- `MinDepth` of a node is at most `1 + MinDepth` of its left child when the
    left child is non-null. -/
  theorem MinDepth_node_le_left (v : Std.I64) (l r : Tree) (hl : l ≠ Tree.Null) :
      MinDepth (Tree.Node v l r) ≤ 1 + MinDepth l := by
    rcases r with _ | r'
    · -- r = Null
      cases l with
      | Null => exact absurd rfl hl
      | Node w ll lr => simp [MinDepth]
    · -- r = Node
      cases l with
      | Null => exact absurd rfl hl
      | Node w ll lr => simp only [MinDepth]; omega

 /-- `MinDepth` of a node is at most `1 + MinDepth` of its right child when the
    right child is non-null. -/
  theorem MinDepth_node_le_right (v : Std.I64) (l r : Tree) (hr : r ≠ Tree.Null) :
      MinDepth (Tree.Node v l r) ≤ 1 + MinDepth r := by
    rcases l with _ | l'
    · -- l = Null
      cases r with
      | Null => exact absurd rfl hr
      | Node w ll lr => simp [MinDepth]
    · -- l = Node
      cases r with
      | Null => exact absurd rfl hr
      | Node w ll lr => simp only [MinDepth]; omega

/-- The effectful `idx + 1#usize` addition resolves to `ok` of the value
    `idx + 1` whenever that does not overflow the platform word size. -/
  theorem add_one_usize_eq_ok (idx : Std.Usize)
      (hlt : (idx : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
      (idx + 1#usize : Result (UScalar UScalarTy.Usize)) =
        ok (UScalar.ofNatCore ((idx : Nat) + 1) hlt) := by
    show UScalar.tryMk UScalarTy.Usize ((idx : UScalar UScalarTy.Usize) + 1) = _
    unfold UScalar.tryMk UScalar.tryMkOpt
    have hcheck : UScalar.check_bounds UScalarTy.Usize ((idx : UScalar UScalarTy.Usize) + 1) = true := by
      show decide (((idx : UScalar UScalarTy.Usize) + 1 : ℕ) < 2 ^ UScalarTy.Usize.numBits) = true
      simp only [decide_eq_true_eq]
      exact hlt
    rw [dif_pos hcheck]
    rfl

/-- `UScalar UScalarTy.Usize` coerced to a natural number recovers the value. -/
  theorem ofNatCore_toNat {ty : UScalarTy} (x : ℕ) (h : x < 2 ^ ty.numBits) :
      ((UScalar.ofNatCore x h : UScalar ty) : ℕ) = x := rfl

 /-- A `Result Bool` is one of the three effect-monad constructors. -/
  theorem res_cases_res (L : Result Bool) :
      (∃ b, L = ok b) ∨ (L = div) ∨ (∃ e k, L = vis e k) := by
    cases L with
    | ret b => left; exact ⟨b, rfl⟩
    | div => right; left; rfl
    | vis e k => right; right; exact ⟨e, k, rfl⟩

/-- Decompose a successful bind of a `Result Bool` through a function
    `f : Bool → Result β`: if `Std.bind L f = ok x`, then `L = ok true` and
    `f true = ok x`, or `L = ok false` and `f false = ok x`. -/
  theorem res_bind_cases {β : Type} (L : Result Bool) (f : Bool → Result β) (x : β)
      (h : Std.bind L f = ok x) :
      (L = ok true ∧ f true = ok x) ∨ (L = ok false ∧ f false = ok x) := by
    rcases res_cases_res L with ⟨b, hb⟩ | hd | ⟨e, k, hk⟩
    · subst hb
      rw [bind_ok] at h
      cases b with
      | true => left; exact ⟨rfl, h⟩
      | false => right; exact ⟨rfl, h⟩
    · subst hd
      rw [bind_div] at h
      exact absurd h div_not_ok
    · subst hk
      rw [bind_vis] at h
      exact absurd h vis_not_ok

/-- The core bound relating `valid_from` and `MinDepth`: if `valid_from node arr idx`
    returns `true`, then the minimum depth of `node` is at most the number of
    remaining elements `arr.val.length - idx`. -/
  theorem valid_from_minDepth (node : Tree) (arr : Slice Std.I64)
      (hlen_max : arr.val.length ≤ 5000) :
      ∀ (idx : Std.Usize), (idx : Nat) < arr.val.length →
        valid_from node arr idx = ok true → MinDepth node ≤ arr.val.length - (idx : Nat) := by
    induction node with
    | Null => intro idx _ h; simp [valid_from] at h
    | Node v left right ihl ihr =>
      intro idx hidx h
      unfold valid_from at h
      rw [if_neg] at h
      · -- reduce the match on the Node constructor and the index bind
        rw [index_usize_eq arr idx hidx] at h
        simp only [bind_ok] at h
        by_cases hv : v = arr.val[(idx : Nat)]'hidx
        · -- values match: the outer `v != arr[idx]` is false, proceed to recursion
          rw [if_neg (by simp [hv])] at h
          -- resolve the effectful `idx + 1#usize` bind to its value `idx + 1`
          have hbits : (idx : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
            have h16 : 16 ≤ UScalarTy.Usize.numBits := by
              have h := System.Platform.le_numBits
              rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl]
              omega
            have : (2 : Nat) ^ 16 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h16
            have hle5000 : (idx : Nat) + 1 ≤ arr.val.length := by omega
            have : (idx : Nat) + 1 < 65536 := by omega
            omega
          rw [add_one_usize_eq_ok idx hbits] at h
          simp only [bind_ok] at h
          -- the condition is now `ofNatCore (idx+1) _ = arr.len`
          have hlen : ((arr.len : Std.Usize) : Nat) = arr.val.length := Slice.len_val arr
          by_cases hlastN : (idx : Nat) + 1 = arr.val.length
          · -- last element: the condition holds
            have hlast : (UScalar.ofNatCore ((idx : Nat) + 1) hbits = arr.len) := by
              apply UScalar.val_eq_imp_iff.mpr
              show ((UScalar.ofNatCore ((idx : Nat) + 1) hbits : UScalar UScalarTy.Usize) : Nat)
                = ((arr.len : Std.Usize) : Nat)
              rw [ofNatCore_toNat, hlen]; exact hlastN
            rw [if_pos hlast] at h
            rcases left with _ | left' <;> rcases right with _ | right'
            · -- left Null, right Null: genuine leaf
              show (1 : Nat) ≤ _
              omega
            · -- left Null, right Node: contradiction
              simp at h
            · -- left Node: contradiction
              simp at h
            · -- both Node: contradiction
              simp at h
          · -- not last: the condition fails
            have hlast : ¬ (UScalar.ofNatCore ((idx : Nat) + 1) hbits = arr.len) := by
              intro hc
              apply hlastN
              have : ((UScalar.ofNatCore ((idx : Nat) + 1) hbits : UScalar UScalarTy.Usize) : Nat)
                = ((arr.len : Std.Usize) : Nat) := by rw [hc]
              rw [ofNatCore_toNat, hlen] at this; exact this
            rw [if_neg hlast] at h
            -- case on the value of the left recursion (it is an Aeneas `Result`)
            have hL := res_bind_cases
              (valid_from left arr (UScalar.ofNatCore ((idx : Nat) + 1) hbits))
              (fun b => if b = true then ok true
                else valid_from right arr (UScalar.ofNatCore ((idx : Nat) + 1) hbits))
              true h
            rcases hL with ⟨hLeq, hreq⟩ | ⟨hLeq, hreq⟩
            · -- left recursion returned true: bound comes from the left child
              have hleft : valid_from left arr (UScalar.ofNatCore ((idx : Nat) + 1) hbits) = ok true :=
                hLeq
              -- left child must be non-null, otherwise valid_from left = false
              have hlne : left ≠ Tree.Null := by
                rintro rfl; simp [valid_from] at hleft
              have hbound := ihl _ (by
                show (UScalar.ofNatCore ((idx : Nat) + 1) hbits : Nat) < arr.val.length
                rw [ofNatCore_toNat]; omega) hleft
              have hmin := MinDepth_node_le_left v left right hlne
              have hbitn : (UScalar.ofNatCore ((idx : Nat) + 1) hbits : Nat) = (idx : Nat) + 1 :=
                ofNatCore_toNat _ _
              rw [hbitn] at hbound
              omega
            · -- left recursion returned false; recurse into the right child
              have hright : valid_from right arr (UScalar.ofNatCore ((idx : Nat) + 1) hbits) = ok true := by
                simpa using hreq
              have hrne : right ≠ Tree.Null := by
                rintro rfl; simp [valid_from] at hright
              have hbound := ihr _ (by
                show (UScalar.ofNatCore ((idx : Nat) + 1) hbits : Nat) < arr.val.length
                rw [ofNatCore_toNat]; omega) hright
              have hmin := MinDepth_node_le_right v left right hrne
              have hbitn : (UScalar.ofNatCore ((idx : Nat) + 1) hbits : Nat) = (idx : Nat) + 1 :=
                ofNatCore_toNat _ _
              rw [hbitn] at hbound
              omega
        · -- values mismatch: the `if v != i1` branch yields false
          have hc : (v != arr.val[(idx : Nat)]'hidx) = true := by simp [hv]
          rw [if_pos hc] at h
          exact absurd h (by simp)
      · intro hge
        have h1 : (idx : Nat) ≥ ((arr.len : Std.Usize) : Nat) := by exact_mod_cast hge
        have h2 : ((arr.len : Std.Usize) : Nat) = arr.val.length := Slice.len_val arr
        omega

/-- Every computation of `valid_from` on an in-bounds index returns `ok` of some
    boolean: the function never diverges or suspends, because all of its binds are
    over `ok`-values (the index lookup and the `idx + 1` addition succeed on an
    in-bounds index) and it recurses on structurally smaller subtrees. -/
  theorem valid_from_always_ok (node : Tree) (arr : Slice Std.I64)
      (hlen_max : arr.val.length ≤ 5000) :
      ∀ (idx : Std.Usize), (idx : Nat) < arr.val.length →
        ∃ b, valid_from node arr idx = ok b := by
    induction node with
    | Null => intro idx _; exact ⟨false, by rw [valid_from.eq_def]; simp⟩
    | Node v left right ihl ihr =>
      intro idx hidx
      rw [valid_from.eq_def]
      have hi1 : Slice.index_usize arr idx = ok (arr.val[(idx : Nat)]'hidx) :=
        index_usize_eq arr idx hidx
      rw [hi1]
      rw [if_neg (by simpa using hidx)]
      simp only [bind_ok]
      by_cases hv : v = arr.val[(idx : Nat)]'hidx
      · rw [if_neg]
        · -- resolve idx + 1
          have hbits : (idx : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
            have h16 : 16 ≤ UScalarTy.Usize.numBits := by
              have h := System.Platform.le_numBits
              rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl]
              omega
            have hle : (2 : Nat) ^ 16 ≤ 2 ^ UScalarTy.Usize.numBits :=
              Nat.pow_le_pow_right (by norm_num) h16
            have h1 : (idx : Nat) + 1 ≤ arr.val.length := by omega
            have h2 : (idx : Nat) + 1 < 65536 := by omega
            omega
          rw [add_one_usize_eq_ok idx hbits]
          simp only [bind_ok]
          have hlen : ((arr.len : Std.Usize) : Nat) = arr.val.length := Slice.len_val arr
          by_cases hlastN : (idx : Nat) + 1 = arr.val.length
          · -- last element: leaf must be Null/Null
            have hlast : (UScalar.ofNatCore ((idx : Nat) + 1) hbits = arr.len) := by
              apply UScalar.val_eq_imp_iff.mpr
              show ((UScalar.ofNatCore ((idx : Nat) + 1) hbits : UScalar UScalarTy.Usize) : Nat)
                = ((arr.len : Std.Usize) : Nat)
              rw [ofNatCore_toNat, hlen]; exact hlastN
            rw [if_pos hlast]
            rcases left with _ | left' <;> rcases right with _ | right'
            · exact ⟨true, rfl⟩
            · exact ⟨false, rfl⟩
            · exact ⟨false, rfl⟩
            · exact ⟨false, rfl⟩
          · -- not last: recurse
            have hlast : ¬ (UScalar.ofNatCore ((idx : Nat) + 1) hbits = arr.len) := by
              intro hc
              apply hlastN
              have : ((UScalar.ofNatCore ((idx : Nat) + 1) hbits : UScalar UScalarTy.Usize) : Nat)
                = ((arr.len : Std.Usize) : Nat) := by rw [hc]
              rw [ofNatCore_toNat, hlen] at this; exact this
            rw [if_neg hlast]
            have hidx2 : (UScalar.ofNatCore ((idx : Nat) + 1) hbits : Nat) < arr.val.length := by
              rw [ofNatCore_toNat]; omega
            obtain ⟨b, hb⟩ := ihl _ hidx2
            rw [hb, bind_ok]
            cases b with
            | true => exact ⟨true, rfl⟩
            | false =>
              obtain ⟨b2, hb2⟩ := ihr _ hidx2
              rw [hb2]
              cases b2 with
              | true => exact ⟨true, rfl⟩
              | false => exact ⟨false, rfl⟩
        · show ¬ ((v != arr.val[(idx : Nat)]'hidx) = true)
          simp [hv]
      · have hc : (v != arr.val[(idx : Nat)]'hidx) = true := by simp [hv]
        rw [if_pos hc]; exact ⟨false, rfl⟩

  /-- Let `min_depth(root)` be defined for a non-null tree as follows: if `root = Tree.Node(v, Tree.Null, Tree.Null)`, then `min_depth(root) = 1`; if exactly one child is non-null (say `Tree.Node(v, child, Tree.Null)` or `Tree.Node(v, Tree.Null, child)`), then `min_depth(root) = 1 + min_depth(child)`; if both children are non-null, then `min_depth(root) = 1 + min(min_depth(left), min_depth(right))`. If `len(arr) < min_depth(root)`, then `is_valid_sequence(root, arr)` returns `false`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; `root` is not `Tree.Null`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_7 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (hne : root ≠ Tree.Null) (htree : AllDigits root)
      (hlt : arr.val.length < MinDepth root) :
      is_valid_sequence root arr = ok false := by
    unfold is_valid_sequence
    -- the slice is nonempty, so `Slice.len arr ≠ 0`
    have hlen0 : ¬ (Slice.len arr = (0#usize : Std.Usize)) := by
      intro hc
      have hz : ((Slice.len arr : Std.Usize) : Nat) = 0 := by rw [hc]; rfl
      have hzeq : arr.val.length = 0 := by
        have := hz
        rw [Slice.len_val] at this
        exact this
      omega
    rw [if_neg hlen0]
    -- `valid_from` always returns `ok` of some boolean (synchronous computation)
    obtain ⟨b, hb⟩ := valid_from_always_ok root arr hlen_max (0#usize)
      (by show ((0#usize : Std.Usize) : Nat) < arr.val.length; rw [show ((0#usize : Std.Usize) : Nat) = 0 from rfl]; exact hlen)
    cases b with
    | false =>
      -- b = false
      show valid_from root arr (0#usize) = ok false
      simpa using hb
    | true =>
      -- b = true: contradiction with the depth bound
      exfalso
      have hzero : ((0#usize : Std.Usize) : Nat) = 0 := rfl
      have h0 := valid_from_minDepth root arr hlen_max (0#usize)
        (by rw [hzero]; exact hlen) (by simpa using hb)
      rw [show ((0#usize : Std.Usize) : Nat) = 0 from rfl, Nat.sub_zero] at h0
      have : MinDepth root ≤ arr.val.length := h0
      exact absurd hlt (by intro hcon; omega)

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
