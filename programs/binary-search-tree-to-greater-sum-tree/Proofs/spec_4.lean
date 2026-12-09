import Aegis.BstToGst.Code.Funs

/-
Proof of `spec_4` (binary-search-tree-to-greater-sum-tree).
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

/-! ### Value lemmas for the Aeneas scalar `Result` monad used by `build` -/

namespace Aegis.BstToGst.Value

/-- The scalar addition in the `Std.I64` `Result` monad unfolds to a `tryMk`. -/
lemma add_eq_tryMk (a1 v : Std.I64) :
    (a1 + v : Result (IScalar IScalarTy.I64)) =
      IScalar.tryMk IScalarTy.I64 (a1.val + v.val) := rfl

/-- When the sum of two `I64` values is in range, the scalar addition returns
`ok` of the integer `a1.val + v.val`. -/
lemma add_eq_ok (a1 v : Std.I64)
    (hlo : -2 ^ (64 - 1) ≤ a1.val + v.val) (hhi : a1.val + v.val < 2 ^ (64 - 1)) :
    (a1 + v : Result (IScalar IScalarTy.I64)) =
      ok (IScalar.ofIntCore (ty := IScalarTy.I64) (a1.val + v.val)
        ⟨by norm_num [show IScalarTy.I64.numBits = 64 from rfl]; exact hlo,
        by norm_num [show IScalarTy.I64.numBits = 64 from rfl]; exact hhi⟩) := by
  rw [add_eq_tryMk]
  have hbound : IScalar.check_bounds IScalarTy.I64 (a1.val + v.val) = true := by
    simp only [IScalar.check_bounds, decide_eq_true_eq, show IScalarTy.I64.numBits = 64 from rfl]
    exact ⟨hlo, hhi⟩
  unfold IScalar.tryMk IScalar.tryMkOpt
  simp only [hbound, dif_pos]
  rfl

/-- The integer value of `ofIntCore x` for an in-range `x` is `x`. -/
lemma val_ofIntCore (x : ℤ) (hlo : -2 ^ (64 - 1) ≤ x) (hhi : x < 2 ^ (64 - 1)) :
    (IScalar.ofIntCore (ty := IScalarTy.I64) x
        ⟨by norm_num [show IScalarTy.I64.numBits = 64 from rfl]; exact hlo,
        by norm_num [show IScalarTy.I64.numBits = 64 from rfl]; exact hhi⟩).val = x := by
  unfold IScalar.ofIntCore IScalar.val
  simp only [show IScalarTy.I64.numBits = 64 from rfl]
  have htn : (⟨(x % 2 ^ 64).toNat, by omega⟩ : BitVec 64).toNat = (x % 2 ^ 64).toNat := rfl
  have h1 : 0 ≤ x % 2 ^ 64 := Int.emod_nonneg x (by positivity)
  have h2 : x % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos x (by positivity)
  have hcast : ((x % 2 ^ 64).toNat : ℤ) = x % 2 ^ 64 := Int.toNat_of_nonneg h1
  rw [BitVec.toInt_eq_toNat_cond, htn]
  simp only [show IScalarTy.I64.numBits = 64 from rfl]
  split_ifs with h
  · omega
  · omega

end Aegis.BstToGst.Value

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

/-! ### Helper lemmas about `build` -/

/-- The list of keys greater than `v` in `t`, matching `sumGreater`'s filter. -/
def greatList (t : Tree) (v : Int) : List Int :=
  (nodeKeys t).filter (fun w => decide (v < w))

lemma greatList_eq_filter (t : Tree) (v : Int) :
    greatList t v = (nodeKeys t).filter (fun w => decide (v < w)) := rfl

lemma sumGreat_def (t : Tree) (v : Int) :
    sumGreater t v = ((nodeKeys t).filter (fun w => decide (v < w))).sum := rfl

/-- Every key of a reachable descendant is a key of the ancestor. -/
lemma mem_nodeKeys_getAt (t : Tree) (p : List Move) {u : Int}
    (hu : u ∈ nodeKeys (getAt t p)) : u ∈ nodeKeys t := by
  induction p generalizing t with
  | nil => simpa only [getAt] using hu
  | cons hd q ih =>
    match t with
    | Tree.Null => simp [getAt, nodeKeys] at hu
    | Tree.Node v l r =>
      rcases hd with _ | _
      · simp only [getAt] at hu
        rw [nodeKeys, List.mem_append]; left; exact ih l hu
      · simp only [getAt] at hu
        rw [nodeKeys, List.mem_append]
        exact Or.inr (List.mem_cons_of_mem _ (ih r hu))

/-- For a reachable subtree `t = getAt root p` of a BST `root`, any key `w` of `root`
  that does **not** belong to `t` is either strictly greater than every key of `t`
  (it lives in some right subtree along the path) or strictly smaller than every key
  of `t` (it lives in some left subtree along the path). -/
lemma keys_outside_bound (root : Tree) (hbst : IsBST root) :
    ∀ (p : List Move) (w : Int), w ∈ nodeKeys root →
      w ∉ nodeKeys (getAt root p) →
      (∀ u ∈ nodeKeys (getAt root p), u < w) ∨ (∀ u ∈ nodeKeys (getAt root p), w < u) := by
  intro p
  induction p generalizing root with
  | nil => intro w hw hnot; exact absurd hw (by simpa only [getAt] using hnot)
  | cons hd q ih =>
    intro w hw hnot
    rcases hd with _ | _
    · -- head = left: target inside left subtree `l`
      match root, hbst with
      | Tree.Null, _ => simp [nodeKeys] at hw
      | Tree.Node v l r, hbst =>
        have hl : ∀ u ∈ nodeKeys l, u < v.val := hbst.1
        have hr : ∀ u ∈ nodeKeys r, v.val < u := hbst.2.1
        simp only [getAt] at hnot ⊢
        -- membership of w in the full key list
        have hmem : w ∈ nodeKeys l ∨ w = v.val ∨ w ∈ nodeKeys r := by
          have h := hw
          rw [nodeKeys, List.mem_append, List.mem_cons] at h
          tauto
        rcases hmem with h | h | h
        · -- w ∈ keys l: recurse on the left subtree
          exact ih l hbst.2.2.1 w h hnot
        · -- w = v.val: every key of the target is in `l`, hence `< v = w`
          left
          intro u hu
          rw [h]; exact hl u (mem_nodeKeys_getAt _ _ hu)
        · -- w ∈ keys r: every key of the target is in `l`, hence `< v < w`
          left
          intro u hu
          exact lt_trans (hl u (mem_nodeKeys_getAt _ _ hu)) (hr w h)
    · -- head = right: target inside right subtree `r`
      match root, hbst with
      | Tree.Null, _ => simp [nodeKeys] at hw
      | Tree.Node v l r, hbst =>
        have hl : ∀ u ∈ nodeKeys l, u < v.val := hbst.1
        have hr : ∀ u ∈ nodeKeys r, v.val < u := hbst.2.1
        simp only [getAt] at hnot ⊢
        have hmem : w ∈ nodeKeys l ∨ w = v.val ∨ w ∈ nodeKeys r := by
          have h := hw
          rw [nodeKeys, List.mem_append, List.mem_cons] at h
          tauto
        rcases hmem with h | h | h
        · -- w ∈ keys l: all keys of the target are in `r`, hence `> v > w`
          right
          intro u hu
          exact lt_trans (hl w h) (hr u (mem_nodeKeys_getAt _ _ hu))
        · -- w = v.val: all keys of the target are in `r`, hence `> v = w`
          right
          intro u hu
          rw [h]
          exact hr u (mem_nodeKeys_getAt _ _ hu)
        · -- w ∈ keys r: recurse on the right subtree
          exact ih r hbst.2.2.2 w h hnot

/-! ### Decomposition lemmas for `sumGreater` -/

/-- `sumGreater` of a node splits into the contributions of its left subtree,
  its own key (present iff `W` is strictly less than the key), and its right subtree. -/
lemma sumGreater_node (v : Std.I64) (l r : Tree) (W : Int) :
    sumGreater (Tree.Node v l r) W =
      sumGreater l W + (if W < v.val then v.val else 0) + sumGreater r W := by
  simp only [sumGreat_def, nodeKeys, List.filter_append, List.filter_cons,
    List.sum_append]
  by_cases h : W < v.val <;> simp [h] <;> ring

/-- For a key `W` strictly less than the key of a node, the greater-sum over the
  whole node picks up the node's own key as well. -/
lemma sumGreater_node_of_lt {v : Std.I64} {l r : Tree} {W : Int} (hW : W < v.val) :
    sumGreater (Tree.Node v l r) W =
      sumGreater l W + v.val + sumGreater r W := by
  rw [sumGreater_node]
  simp [hW]

/-- If every key of `t` is strictly greater than `W`, then `sumGreater t W` is the
  sum of all keys of `t`. -/
lemma sumGreater_eq_sum_of_all_gt (t : Tree) (W : Int) (h : ∀ w ∈ nodeKeys t, W < w) :
    sumGreater t W = (nodeKeys t).sum := by
  simp only [sumGreat_def, nodeKeys]
  have hfe : (nodeKeys t).filter (fun w => decide (W < w)) = nodeKeys t := by
    rw [List.filter_eq_self]
    intro a ha
    simp [h a ha]
  rw [hfe]

/-- If no key of `t` is strictly greater than `W`, then `sumGreater t W` is zero. -/
lemma sumGreater_eq_zero_of_none_gt (t : Tree) (W : Int)
    (h : ∀ w ∈ nodeKeys t, ¬ W < w) : sumGreater t W = 0 := by
  simp only [sumGreat_def]
  have hfe : (nodeKeys t).filter (fun w => decide (W < w)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp [h a ha]
  rw [hfe]; simp

/-- For a key `W` strictly greater than the key of a node, the greater-sum over
  the whole node ignores the left subtree and the node itself. -/
lemma sumGreater_node_of_gt {v : Std.I64} {l r : Tree} {W : Int}
    (hbst : IsBST (Tree.Node v l r)) (hW : v.val < W) :
    sumGreater (Tree.Node v l r) W = sumGreater r W := by
  rw [sumGreater_node]
  have hl_zero : sumGreater l W = 0 := by
    apply sumGreater_eq_zero_of_none_gt
    intro u hu
    have : u < (v.val : Int) := hbst.1 u hu
    omega
  simp [hl_zero, not_lt.mpr (le_of_lt hW)]

/-- If every key of `t` is at most `100`, then the sum of all keys of `t` is at
  most `100` times the number of non-null nodes. -/
lemma sum_keys_le (t : Tree) (h : ∀ k ∈ nodeKeys t, k ≤ 100) :
    (nodeKeys t).sum ≤ 100 * (nodeCount t : Int) := by
  induction t with
  | Null => simp [nodeKeys, nodeCount]
  | Node v l r ihl ihr =>
    simp only [nodeKeys, nodeCount, List.sum_append, List.sum_cons]
    have hl := ihl (fun k hk => h k (by
      simp only [nodeKeys, List.mem_append, List.mem_cons] at hk ⊢; tauto))
    have hr := ihr (fun k hk => h k (by
      simp only [nodeKeys, List.mem_append, List.mem_cons] at hk ⊢; tauto))
    have hv : (v.val : Int) ≤ 100 := h v.val (by
      simp only [nodeKeys, List.mem_append, List.mem_cons]; tauto)
    push_cast
    nlinarith [hl, hr, hv]

/-- Reduction of a pair-destructured `bind` on `ok`. -/
lemma pair_bind_ok (r' : Tree) (a1 : Std.I64)
    (f : Tree × Std.I64 → Result (Tree × Std.I64)) :
    (do let __x ← ok (r', a1); match __x with | (new_right, acc1) => f (new_right, acc1))
      = f (r', a1) :=
  bind_tc_ok (r', a1) (fun p => f p)

/-- Reduction of a pair-destructured `bind` on `ok`, arbitrary result type. -/
lemma pair_bind_ok' {β : Type} (r' : Tree) (a1 : Std.I64)
    (f : Tree × Std.I64 → Result β) :
    (do let __x ← ok (r', a1); match __x with | (new_right, acc1) => f (new_right, acc1))
      = f (r', a1) :=
  bind_tc_ok (r', a1) (fun p => f p)

/-- Reduction of a single-variable `bind` on `ok`. -/
lemma scalar_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (do let y ← ok x; f y) = f x := bind_tc_ok x f

/-- Inner body of `build.eq_2` for a node, as a named continuation. -/
def innerBodyNode (v : Std.I64) (l : Tree) : Tree × Std.I64 → Result (Tree × Std.I64) :=
  fun q =>
    match q with
    | ⟨new_right, acc1⟩ =>
      (do let acc2 ← acc1 + v
          let (new_left, acc3) ← build l acc2
          ok (Tree.Node acc2 new_left new_right, acc3))

/-- If a path `p` lands on a non-null node of `t` with key `u`, then `u` is a key of `t`. -/
lemma mem_nodeKeys_of_keyAt (t : Tree) (p : List Move) {u : Int}
    (hu : keyAt t p = some u) : u ∈ nodeKeys t := by
  induction p generalizing t with
  | nil =>
    unfold keyAt getAt at hu
    cases t with
    | Null => simp [getAt] at hu
    | Node w a b =>
      have hwu : w.val = u := Option.some.inj hu
      subst hwu
      simp [nodeKeys]
  | cons hd q ih =>
    cases t with
    | Null => simp [getAt, keyAt] at hu
    | Node v l r =>
      rcases hd with _ | _
      · simp only [getAt, keyAt] at hu
        rw [nodeKeys, List.mem_append]; left; exact ih l hu
      · simp only [getAt, keyAt] at hu
        rw [nodeKeys, List.mem_append]; exact Or.inr (List.mem_cons_of_mem _ (ih r hu))

/-- Shape, value and accumulator transformation guaranteed by `build`. -/
lemma build_shape (s : Tree) (hbst : IsBST s) :
    ∀ (acc : Std.I64),
      0 ≤ (acc : Int) → (∀ k ∈ nodeKeys s, 0 ≤ k ∧ k ≤ 100) →
      (acc : Int) + (nodeKeys s).sum < 2 ^ 63 →
      ∃ (r : Tree) (a : Std.I64), build s acc = ok (r, a) ∧
        (∀ p, getAt s p = Tree.Null ↔ getAt r p = Tree.Null) ∧
        (∀ (p : List Move) (v : Int), keyAt s p = some v →
          keyAt r p = some (v + sumGreater s v + acc)) ∧
        (a : Int) = (acc : Int) + (nodeKeys s).sum := by
  induction s with
  | Null =>
    intro acc _ _ _
    refine ⟨Tree.Null, acc, build.eq_1 acc, ?_, ?_, ?_⟩
    · intro p; simp [getAt]
    · intro p v hp
      cases p <;> simp [keyAt, getAt] at hp
    · simp [nodeKeys]
  | Node v l r ihl ihr =>
    intro acc hacc hkey hsum_bound
    have hkey_l : ∀ k ∈ nodeKeys l, 0 ≤ k ∧ k ≤ 100 :=
      fun k hk => hkey k (by
        simp only [nodeKeys, List.mem_append, List.mem_cons] at hk ⊢; tauto)
    have hkey_r : ∀ k ∈ nodeKeys r, 0 ≤ k ∧ k ≤ 100 :=
      fun k hk => hkey k (by
        simp only [nodeKeys, List.mem_append, List.mem_cons] at hk ⊢; tauto)
    -- key range of the node key itself
    have hv_mem : (v.val : Int) ∈ nodeKeys (Tree.Node v l r) := by
      simp only [nodeKeys, List.mem_append, List.mem_cons]; tauto
    have hv_range : 0 ≤ (v.val : Int) ∧ (v.val : Int) ≤ 100 := hkey _ hv_mem
    -- sum nonnegativity of subtrees
    have hsum_l_nonneg : 0 ≤ (nodeKeys l).sum := by
      apply List.sum_nonneg
      intro x hx; exact (hkey_l x hx).1
    have hsum_r_nonneg : 0 ≤ (nodeKeys r).sum := by
      apply List.sum_nonneg
      intro x hx; exact (hkey_r x hx).1
    -- bounds for the right subtree recursion
    have hsum_s : (nodeKeys l).sum + (v.val : Int) + (nodeKeys r).sum
        = (nodeKeys (Tree.Node v l r)).sum := by
      simp only [nodeKeys, List.sum_append, List.sum_cons]; ring
    have hacc_r : 0 ≤ (acc : Int) := hacc
    have hsum_r_lt : (acc : Int) + (nodeKeys r).sum < 2 ^ 63 := by
      have hle : (nodeKeys r).sum ≤ (nodeKeys (Tree.Node v l r)).sum := by
        rw [← hsum_s]; nlinarith [hsum_l_nonneg, hv_range.1]
      linarith
    obtain ⟨r', a1, hr, hshape_r, hval_r, hsum_r⟩ := ihr hbst.2.2.2 acc hacc_r hkey_r hsum_r_lt
    -- integer value of a1
    have ha1_int : (a1 : Int) = (acc : Int) + (nodeKeys r).sum := hsum_r
    have ha1_nonneg : 0 ≤ (a1 : Int) := by rw [ha1_int]; linarith
    -- bounds for the scalar add a1 + v
    have hpos : (0:ℤ) < 2 ^ (64 - 1) := by positivity
    have hbound_eq : (2:ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
    have hadd_lo : -2 ^ (64 - 1) ≤ (a1 : Int) + (v.val : Int) := by
      have h0 : (0:ℤ) ≤ (a1 : Int) + (v.val : Int) := by linarith [hv_range.1]
      linarith
    have hadd_hi : (a1 : Int) + (v.val : Int) < 2 ^ (64 - 1) := by
      -- a1 + v = acc + sum_r + v ≤ acc + sum_s < 2^63
      have hle : (a1 : Int) + (v.val : Int) ≤ (acc : Int) + (nodeKeys (Tree.Node v l r)).sum := by
        rw [← hsum_s, ha1_int]; linarith
      have : (acc : Int) + (nodeKeys (Tree.Node v l r)).sum < 2 ^ (64 - 1) := by
        rw [hbound_eq]; exact hsum_bound
      linarith
    -- the add computation produces a well-defined value
    set c : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) ((a1 : Int) + (v.val : Int))
      ⟨by norm_num [show IScalarTy.I64.numBits = 64 from rfl]; exact hadd_lo,
       by norm_num [show IScalarTy.I64.numBits = 64 from rfl]; exact hadd_hi⟩ with hc_def
    have hadd_eq : (a1 + v : Result (IScalar IScalarTy.I64)) = ok c :=
      AegisSpec.BstToGst.Aegis.BstToGst.Value.add_eq_ok a1 v hadd_lo hadd_hi
    have hc_val : (c : Int) = (a1 : Int) + (v.val : Int) := by
      rw [hc_def]; exact AegisSpec.BstToGst.Aegis.BstToGst.Value.val_ofIntCore _ hadd_lo hadd_hi
    -- bounds for the left subtree recursion (accumulator = c)
    have hacc_l : 0 ≤ (c : Int) := by rw [hc_val]; linarith
    have hsum_l_lt : (c : Int) + (nodeKeys l).sum < 2 ^ 63 := by
      have heq : (c : Int) + (nodeKeys l).sum = (acc : Int) + (nodeKeys (Tree.Node v l r)).sum := by
        rw [hc_val, ha1_int, ← hsum_s]; ring
      linarith
    obtain ⟨l', a3, hl, hshape_l, hval_l, hsum_l⟩ := ihl hbst.2.2.1 c hacc_l hkey_l hsum_l_lt
    -- the full build equation
    have hbuild_eq : build (Tree.Node v l r) acc = ok (Tree.Node c l' r', a3) := by
      have h2 : innerBodyNode v l (r', a1) = ok (Tree.Node c l' r', a3) := by
        unfold innerBodyNode
        show (do let acc2 ← a1 + v; let (new_left, acc3) ← build l acc2; ok (Tree.Node acc2 new_left r', acc3)) = ok (Tree.Node c l' r', a3)
        rw [hadd_eq, scalar_bind_ok, hl]
        exact pair_bind_ok l' a3 (fun q => match q with | ⟨new_left, acc3⟩ => ok (Tree.Node c new_left r', acc3))
      rw [build.eq_2 acc v l r]
      show (do let (new_right, acc1) ← build r acc; let acc2 ← acc1 + v; let (new_left, acc3) ← build l acc2; ok (Tree.Node acc2 new_left new_right, acc3)) = ok (Tree.Node c l' r', a3)
      rw [hr]
      exact (pair_bind_ok r' a1 (innerBodyNode v l)).trans h2
    refine ⟨Tree.Node c l' r', a3, hbuild_eq, ?_, ?_, ?_⟩
    · -- shape preservation
      intro p
      cases p with
      | nil => simp [getAt]
      | cons hd q =>
        rcases hd with _ | _
        · simp only [getAt]; exact hshape_l q
        · simp only [getAt]; exact hshape_r q
    · -- value transformation
      intro p w hw
      cases p with
      | nil =>
        -- nil path: root key
        simp only [keyAt, getAt] at hw ⊢
        obtain rfl := Option.some.inj hw
        have hgr : sumGreater r (v.val : Int) = (nodeKeys r).sum := by
          apply sumGreater_eq_sum_of_all_gt
          intro u hu
          exact hbst.2.1 u hu
        have hhead : sumGreater (Tree.Node v l r) (v.val : Int) = sumGreater r (v.val : Int) := by
          rw [sumGreater_node]
          have h1 : ¬ ((v.val : Int) < (v.val : Int)) := lt_irrefl _
          have h2 : sumGreater l (v.val : Int) = 0 := by
            apply sumGreater_eq_zero_of_none_gt
            intro u hu
            push_neg
            have hwlt : u < (v.val : Int) := hbst.1 u hu
            omega
          rw [h2]; simp [h1, hgr]
        have hgoal : (c : Int) = (v.val : Int) + sumGreater (Tree.Node v l r) (v.val : Int) + acc := by
          rw [hc_val, hhead, hgr, ha1_int]; ring
        rw [hgoal]
      | cons hd q =>
        rcases hd with _ | _
        · -- left path
          have hlval := hval_l q w hw
          have hu_lt : w < (v.val : Int) :=
            hbst.1 w (mem_nodeKeys_of_keyAt l q hw)
          have hr_big : ∀ x ∈ nodeKeys r, w < x := fun x hx =>
            lt_trans hu_lt (hbst.2.1 x hx)
          have hgr : sumGreater r w = (nodeKeys r).sum :=
            sumGreater_eq_sum_of_all_gt r w hr_big
          have hsplit : sumGreater (Tree.Node v l r) w =
              sumGreater l w + v.val + sumGreater r w :=
            sumGreater_node_of_lt hu_lt
          -- goal: keyAt l' q = some (w + sumGreater (Node v l r) w + acc)
          show keyAt l' q = some (w + sumGreater (Tree.Node v l r) w + acc)
          rw [hlval, hsplit, hgr, hc_val, ha1_int]
          congr 1
          ring
        · -- right path
          have hrval := hval_r q w hw
          have hw_gt : (v.val : Int) < w := hbst.2.1 w (mem_nodeKeys_of_keyAt r q hw)
          have hsplit : sumGreater (Tree.Node v l r) w = sumGreater r w :=
            sumGreater_node_of_gt hbst hw_gt
          show keyAt r' q = some (w + sumGreater (Tree.Node v l r) w + acc)
          rw [hrval, hsplit]
    · -- accumulator sum
      have hgoal : (a3 : Int) = (acc : Int) + (nodeKeys (Tree.Node v l r)).sum := by
        have h1 : (a3 : Int) = (c : Int) + (nodeKeys l).sum := hsum_l
        rw [h1, hc_val, ha1_int, ← hsum_s]; ring
      exact hgoal

/-- The function returns a result r such that for every non-null node u of root, if v is the key of u and u' is the node of r at the same path, then the key of u' is v + sum{ w | w is a key of some node of root and w > v } (the sum is 0 if no key is greater than v).
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_4 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        keyAt r p = some (v + sumGreater root v) := by
  have hsum_lt : ((0#i64 : Std.I64) : Int) + (nodeKeys root).sum < 2 ^ 63 := by
    have hb : (nodeKeys root).sum ≤ 100 * (nodeCount root : Int) :=
      sum_keys_le root (fun k hk => (hkey_range k hk).2)
    have : (nodeCount root : Int) ≤ 100 := by exact_mod_cast hsize_hi
    have : (nodeKeys root).sum ≤ 10000 := by nlinarith
    norm_num
    omega
  obtain ⟨r, a, hbuild, _, hval, _⟩ := build_shape root hbst (0#i64) (by norm_num) hkey_range hsum_lt
  refine ⟨r, ?_, ?_⟩
  · show bst_to_gst root = ok r
    unfold bst_to_gst
    rw [hbuild]
    exact pair_bind_ok' (β := Tree) r a (fun p => match p with | ⟨t, _⟩ => ok t)
  · intro p v hp
    have := hval p v hp
    simpa using this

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
