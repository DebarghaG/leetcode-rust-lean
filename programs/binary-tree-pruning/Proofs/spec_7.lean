import Aegis.PruneTree.Code.Funs

/-
Proof of `spec_7` (binary-tree-pruning).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.PruneTree.prune_tree`

LeetCode problem `binary-tree-pruning`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.PruneTree

  open Aegis.PruneTree

  inductive Dir where
    | L : Dir
    | R : Dir
  deriving DecidableEq, Repr

  def nodeAt : Tree → List Dir → Option Tree
    | Tree.Null, _ => none
    | t, [] => some t
    | Tree.Node _ l _, Dir.L :: p => nodeAt l p
    | Tree.Node _ _ r, Dir.R :: p => nodeAt r p

  def hasNode (t : Tree) (p : List Dir) : Prop := (nodeAt t p).isSome

  def valAt (t : Tree) (p : List Dir) : Option Int :=
    match nodeAt t p with
    | some (Tree.Node v _ _) => some v.val
    | _ => none

  def Values01 : Tree → Prop
    | Tree.Null => True
    | Tree.Node v l r => (v.val = 0 ∨ v.val = 1) ∧ Values01 l ∧ Values01 r

  def nodeCount : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => 1 + nodeCount l + nodeCount r

  def ContainsOne : Tree → Prop
    | Tree.Null => False
    | Tree.Node v l r => v.val = 1 ∨ ContainsOne l ∨ ContainsOne r

  instance instDecidableContainsOne : (t : Tree) → Decidable (ContainsOne t)
    | Tree.Null => isFalse (fun h => h)
    | Tree.Node v l r =>
      haveI : Decidable (ContainsOne l) := instDecidableContainsOne l
      haveI : Decidable (ContainsOne r) := instDecidableContainsOne r
      inferInstanceAs (Decidable (v.val = 1 ∨ ContainsOne l ∨ ContainsOne r))

  def SubtreeHasOne (t : Tree) (p : List Dir) : Prop :=
    ∃ s, nodeAt t p = some s ∧ ContainsOne s

  def keptCount : Tree → Nat
    | Tree.Null => 0
    | Tree.Node v l r =>
      (if ContainsOne (Tree.Node v l r) then 1 else 0) + keptCount l + keptCount r

  /-- Whenever prune_tree root returns Ok r, then for every finite path p (a sequence of L and R steps from the root, with the empty path denoting the root), r has a node at path p if and only if root has a node at path p and the subtree of root rooted at that node contains at least one node with value 1. Moreover, for every such path p, the value of the node of r at p equals the value of the node of root at p. (A tree has a node at path p only when all prefixes of p exist; the subtree rooted at a node is that node together with all its descendants.)
    Preconditions: root is a finite binary tree (Null or Node(v,l,r)) with every node value equal to 0 or 1, and the number of nodes in root is between 1 and 200 inclusive. -/
  theorem spec_1 (root r : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) :
      (∀ p : List Dir, hasNode r p ↔ hasNode root p ∧ SubtreeHasOne root p)
        ∧ (∀ p : List Dir, hasNode r p → valAt r p = valAt root p) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (root r : Tree)
        (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
        (hres : prune_tree root = ok r), (∀ p : List Dir, hasNode r p ↔ hasNode root p ∧ SubtreeHasOne root p)
          ∧ (∀ p : List Dir, hasNode r p → valAt r p = valAt root p)) := by
    sorry

  /-- prune_tree root returns Ok r for some tree r; in particular it does not fail by panic, overflow, or out-of-bounds access.
    Preconditions: root is a finite binary tree with every node value equal to 0 or 1, and the number of nodes in root is between 1 and 200 inclusive. -/
  theorem spec_2 (root : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200) :
      ∃ r : Tree, prune_tree root = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (root : Tree)
        (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200), ∃ r : Tree, prune_tree root = ok r) := by
    sorry

  /-- Whenever prune_tree root returns Ok r, the tree r contains a node with value 1 if and only if root contains a node with value 1. (A tree contains a 1 when some node in it has value 1.)
    Preconditions: root is a finite binary tree with every node value equal to 0 or 1, and the number of nodes in root is between 1 and 200 inclusive. -/
  theorem spec_3 (root r : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) :
      ContainsOne r ↔ ContainsOne root := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (root r : Tree)
        (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
        (hres : prune_tree root = ok r), ContainsOne r ↔ ContainsOne root) := by
    sorry

  /-- Whenever prune_tree root returns Ok r, for every node x of r, the subtree of r rooted at x contains at least one node with value 1. If r = Null this condition is vacuous. (The subtree rooted at x is x together with all descendants of x.)
    Preconditions: root is a finite binary tree with every node value equal to 0 or 1, and the number of nodes in root is between 1 and 200 inclusive. -/
  theorem spec_4 (root r : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) :
      ∀ p : List Dir, hasNode r p → SubtreeHasOne r p := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (root r : Tree)
        (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
        (hres : prune_tree root = ok r), ∀ p : List Dir, hasNode r p → SubtreeHasOne r p) := by
    sorry

  /-- Whenever prune_tree root returns Ok r, for every finite path p (a sequence of L and R steps from the root, empty path = root), if root has a node at path p with value 1, then r has a node at path p with value 1.
    Preconditions: root is a finite binary tree with every node value equal to 0 or 1, and the number of nodes in root is between 1 and 200 inclusive. -/
  theorem spec_5 (root r : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) :
      ∀ p : List Dir, valAt root p = some (1 : Int) → valAt r p = some (1 : Int) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (root r : Tree)
        (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
        (hres : prune_tree root = ok r), ∀ p : List Dir, valAt root p = some (1 : Int) → valAt r p = some (1 : Int)) := by
    sorry

  /-- Whenever prune_tree root returns Ok r, for every finite path p, if r has a node at path p, then root has a node at path p and the value of the node of r at p equals the value of the node of root at p.
    Preconditions: root is a finite binary tree with every node value equal to 0 or 1, and the number of nodes in root is between 1 and 200 inclusive. -/
  theorem spec_6 (root r : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) :
      ∀ p : List Dir, hasNode r p → hasNode root p ∧ valAt r p = valAt root p := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (root r : Tree)
        (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
        (hres : prune_tree root = ok r), ∀ p : List Dir, hasNode r p → hasNode root p ∧ valAt r p = valAt root p) := by
    sorry

  -- Monotonicity of `ContainsOne` up the tree.
  private theorem containsOne_mono :
      ∀ (t : Tree) (q : List Dir) (s : Tree),
        nodeAt t q = some s → ContainsOne s → ContainsOne t := by
    intro t q
    induction q generalizing t with
    | nil =>
      intro s h hs
      match t with
      | Tree.Null => simp [nodeAt] at h
      | Tree.Node v l r =>
        have hts : Tree.Node v l r = s := Option.some_inj.mp h
        subst hts; exact hs
    | cons d q ih =>
      intro s h hs
      match t with
      | Tree.Null => simp [nodeAt] at h
      | Tree.Node v l r =>
        cases d with
        | L =>
          rw [nodeAt] at h
          exact Or.inr (Or.inl (ih l s h hs))
        | R =>
          rw [nodeAt] at h
          exact Or.inr (Or.inr (ih r s h hs))

  -- `v = 1#i64` iff `v.val = 1`.
  private theorem i64_eq_one_iff (v : Std.I64) :
      (v = (1#i64 : Std.I64)) ↔ (v.val = (1 : Int)) := by
    constructor
    · intro h; rw [h]; rfl
    · intro h
      have hvv : (1#i64 : Std.I64).val = (1 : Int) := rfl
      have h2 : v.val = (1#i64 : Std.I64).val := by rw [hvv, h]
      exact IScalar.val_eq_imp _ _ h2

  -- `has_one` returns either `ok true` or `ok false`.
  private theorem has_one_cases :
      ∀ (t : Tree), has_one t = ok true ∨ has_one t = ok false := by
    intro t
    induction t with
    | Null => right; simp only [has_one]
    | Node v l r ihl ihr =>
      by_cases hv : v = (1#i64 : Std.I64)
      · left; simp only [has_one, hv, if_true]
      · have hvval : ¬ (v.val = (1 : Int)) :=
          fun hc => hv ((i64_eq_one_iff v).mpr hc)
        simp only [has_one, hv, if_false]
        rcases ihl with hl | hl
        · -- has_one l = ok true → bind gives ok true
          left; rw [hl]; simp
        · -- has_one l = ok false → bind gives has_one r
          show (has_one l >>= fun b => if b then ok true else has_one r) = ok true
              ∨ (has_one l >>= fun b => if b then ok true else has_one r) = ok false
          rw [hl]
          simp
          exact ihr

  -- `has_one t` returns `true` iff the subtree of `t` contains a node with value 1.
  private theorem has_one_eq_true :
      ∀ (t : Tree), has_one t = ok true ↔ ContainsOne t := by
    intro t
    match t with
    | Tree.Null => simp [has_one, ContainsOne]
    | Tree.Node v l r =>
      simp only [has_one, ContainsOne]
      by_cases hv : v = (1#i64 : Std.I64)
      · have hvval : v.val = (1 : Int) := (i64_eq_one_iff v).mp hv
        rw [if_pos hv]
        constructor
        · intro _; exact Or.inl hvval
        · intro _; trivial
      · have hvval : ¬ (v.val = (1 : Int)) := fun hc => hv ((i64_eq_one_iff v).mpr hc)
        rw [if_neg hv]
        -- the do-block: bind of has_one l with the inner function
        have hblock : (do let b ← has_one l; if b = true then (ok true : Result Bool) else has_one r)
            = ok true ↔ (has_one l = ok true ∨ has_one r = ok true) := by
          rcases has_one_cases l with hl | hl
          · rw [hl]; simp
          · rw [hl]; simp
        rw [hblock]
        rw [← has_one_eq_true l, ← has_one_eq_true r]
        constructor
        · intro h
          rcases h with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · intro h
          rcases h with h | h | h
          · exact absurd h hvval
          · exact Or.inl h
          · exact Or.inr h

  -- Unfolding of `prune_impl` on a `Node`.
  private theorem prune_impl_Node (v : Std.I64) (l r : Tree) :
      prune_impl (Tree.Node v l r) =
        (has_one (Tree.Node v l r) >>= fun keep =>
          (prune_impl l >>= fun nl =>
            (prune_impl r >>= fun nr =>
              if keep then ok (Tree.Node v nl nr) else ok Tree.Null))) := by
    simp only [prune_impl]
    rfl

  -- `prune_impl` never errors.
  private theorem prune_impl_ok :
      ∀ (t : Tree), ∃ s : Tree, prune_impl t = ok s := by
    intro t
    induction t with
    | Null => exact ⟨Tree.Null, by simp only [prune_impl]⟩
    | Node v l r ihl ihr =>
      obtain ⟨nl, hnl⟩ := ihl
      obtain ⟨nr, hnr⟩ := ihr
      rw [prune_impl_Node, hnl, hnr]
      rcases has_one_cases (Tree.Node v l r) with hk | hk
      · exact ⟨Tree.Node v nl nr, by rw [hk]; simp⟩
      · exact ⟨Tree.Null, by rw [hk]; simp⟩

  -- Main property, by structural induction on the tree.
  private theorem prune_impl_spec :
      ∀ (t : Tree),
        ∀ p : List Dir,
          (hasNode t p ∧ SubtreeHasOne t p) →
            ∃ s : Tree, prune_impl t = ok s ∧ hasNode s p ∧
              valAt s p = valAt t p := by
    intro t
    induction t with
    | Null => intro p hp; simp only [hasNode, nodeAt, Option.isSome_none, eq_iff_iff,
        iff_false, not_and] at hp; exact absurd hp.1 (by simp)
    | Node v l r ihl ihr =>
      intro p hp
      match p with
      | [] =>
        -- SubtreeHasOne means ContainsOne (Node v l r), so keep = true.
        obtain ⟨_, s, hs, hcont⟩ := hp
        simp only [nodeAt] at hs
        cases s with
        | Null => exact absurd hs (by simp)
        | Node v' l' r' =>
          have heq : Tree.Node v l r = Tree.Node v' l' r' := Option.some_inj.mp hs
          have hveq : v = v' := by injection heq
          have hl : l = l' := by injection heq
          have hr : r = r' := by injection heq
          subst hveq hl hr
          have hkeep : has_one (Tree.Node v l r) = ok true :=
            (has_one_eq_true _).mpr hcont
          obtain ⟨sl, hsl⟩ := prune_impl_ok l
          obtain ⟨sr, hsr⟩ := prune_impl_ok r
          refine ⟨Tree.Node v sl sr, ?_, ?_, ?_⟩
          · rw [prune_impl_Node]
            simp only [hkeep, hsl, hsr]
            simp
          · simp only [hasNode, nodeAt, Option.isSome_some]
          · simp only [valAt, nodeAt]
      | Dir.L :: q =>
        obtain ⟨hlnode, hsub⟩ := hp
        have hln : hasNode l q := hlnode
        have hsubl : SubtreeHasOne l q := hsub
        obtain ⟨sl, hsl, hsl_node, hsl_val⟩ := ihl q ⟨hln, hsubl⟩
        have hcont_l : ContainsOne l := by
          obtain ⟨s', hs', hcont'⟩ := hsubl
          exact containsOne_mono l q s' hs' hcont'
        have hkeep : has_one (Tree.Node v l r) = ok true := by
          rw [has_one_eq_true]; exact Or.inr (Or.inl hcont_l)
        obtain ⟨nr, hnr⟩ := prune_impl_ok r
        refine ⟨Tree.Node v sl nr, ?_, ?_, ?_⟩
        · rw [prune_impl_Node]
          simp only [hkeep, hsl, hnr]
          simp
        · simp only [hasNode, nodeAt]; exact hsl_node
        · simp only [valAt, nodeAt]; exact hsl_val
      | Dir.R :: q =>
        obtain ⟨hrnode, hsub⟩ := hp
        have hrn : hasNode r q := hrnode
        have hsubr : SubtreeHasOne r q := hsub
        obtain ⟨sr, hsr, hsr_node, hsr_val⟩ := ihr q ⟨hrn, hsubr⟩
        have hcont_r : ContainsOne r := by
          obtain ⟨s', hs', hcont'⟩ := hsubr
          exact containsOne_mono r q s' hs' hcont'
        have hkeep : has_one (Tree.Node v l r) = ok true := by
          rw [has_one_eq_true]; exact Or.inr (Or.inr hcont_r)
        obtain ⟨nl, hnl⟩ := prune_impl_ok l
        refine ⟨Tree.Node v nl sr, ?_, ?_, ?_⟩
        · rw [prune_impl_Node]
          simp only [hkeep, hnl, hsr]
          simp
        · simp only [hasNode, nodeAt]; exact hsr_node
        · simp only [valAt, nodeAt]; exact hsr_val

  private theorem result_ok_injective {α : Type} :
      ∀ {a b : α}, (ok a : Result α) = ok b → a = b := by
    intro a b h
    unfold Aeneas.Std.Result Data.Coinductive.ITree at h
    have h2 := congrArg (Data.Coinductive.CoInd.unfold _) h
    have h3 : Data.Coinductive.ITreeF.ret (ITree := Data.Coinductive.ITree RustEffect α) a
        = Data.Coinductive.ITreeF.ret (ITree := Data.Coinductive.ITree RustEffect α) b := h2
    cases h3
    rfl

  /-- Whenever prune_tree root returns Ok r, for every finite path p, if root has a node at path p and the subtree of root rooted at that node contains at least one node with value 1, then r has a node at path p with the same value.
    Preconditions: root is a finite binary tree with every node value equal to 0 or 1, and the number of nodes in root is between 1 and 200 inclusive. -/
  theorem spec_7 (root r : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) :
      ∀ p : List Dir, hasNode root p → SubtreeHasOne root p →
        hasNode r p ∧ valAt r p = valAt root p := by
    intro p hp1 hp2
    obtain ⟨s, hs, hs_node, hs_val⟩ := prune_impl_spec root p ⟨hp1, hp2⟩
    rw [prune_tree] at hres
    rw [hres] at hs
    -- hs : ok r = ok s, so r = s
    have hrs : r = s := by
      exact?
    subst hrs
    exact ⟨hs_node, hs_val⟩

  theorem spec_7_neg :
      ¬ (∀ (root r : Tree)
        (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
        (hres : prune_tree root = ok r), ∀ p : List Dir, hasNode root p → SubtreeHasOne root p →
          hasNode r p ∧ valAt r p = valAt root p) := by
    sorry

  /-- Whenever prune_tree root returns Ok r, for every finite path p, if root has a node at path p and the subtree of root rooted at that node contains no node with value 1, then r has no node at path p.
    Preconditions: root is a finite binary tree with every node value equal to 0 or 1, and the number of nodes in root is between 1 and 200 inclusive. -/
  theorem spec_8 (root r : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) :
      ∀ p : List Dir, hasNode root p → ¬ SubtreeHasOne root p → ¬ hasNode r p := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (root r : Tree)
        (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
        (hres : prune_tree root = ok r), ∀ p : List Dir, hasNode root p → ¬ SubtreeHasOne root p → ¬ hasNode r p) := by
    sorry

  /-- Whenever prune_tree root returns Ok r, the number of nodes in r equals the number of nodes x of root such that the subtree of root rooted at x contains at least one node with value 1.
    Preconditions: root is a finite binary tree with every node value equal to 0 or 1, and the number of nodes in root is between 1 and 200 inclusive. -/
  theorem spec_9 (root r : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) :
      nodeCount r = keptCount root := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (root r : Tree)
        (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
        (hres : prune_tree root = ok r), nodeCount r = keptCount root) := by
    sorry

  /-- Whenever prune_tree root returns Ok r, for every node x of r, if x has value 0 then x has at least one non-null child in r. Equivalently, every leaf of r has value 1 (unless r = Null).
    Preconditions: root is a finite binary tree with every node value equal to 0 or 1, and the number of nodes in root is between 1 and 200 inclusive. -/
  theorem spec_10 (root r : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) :
      ∀ (p : List Dir) (v : Aeneas.Std.I64) (l rr : Tree),
        nodeAt r p = some (Tree.Node v l rr) → v.val = 0 →
          l ≠ Tree.Null ∨ rr ≠ Tree.Null := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (root r : Tree)
        (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
        (hres : prune_tree root = ok r), ∀ (p : List Dir) (v : Aeneas.Std.I64) (l rr : Tree),
          nodeAt r p = some (Tree.Node v l rr) → v.val = 0 →
            l ≠ Tree.Null ∨ rr ≠ Tree.Null) := by
    sorry

  /-- Whenever prune_tree root returns Ok r and prune_tree r returns Ok r', then r' = r.
    Preconditions: root is a finite binary tree with every node value equal to 0 or 1, and the number of nodes in root is between 1 and 200 inclusive. -/
  theorem spec_11 (root r r' : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) (hres' : prune_tree r = ok r') :
      r' = r := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (root r r' : Tree)
        (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
        (hres : prune_tree root = ok r) (hres' : prune_tree r = ok r'), r' = r) := by
    sorry

  end AegisSpec.PruneTree
