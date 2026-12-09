import Aegis.PruneTree.Code.Funs

/-
Proof of `spec_9` (binary-tree-pruning).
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

  /-- Whenever prune_tree root returns Ok r, for every finite path p, if root has a node at path p and the subtree of root rooted at that node contains at least one node with value 1, then r has a node at path p with the same value.
    Preconditions: root is a finite binary tree with every node value equal to 0 or 1, and the number of nodes in root is between 1 and 200 inclusive. -/
  theorem spec_7 (root r : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) :
      ∀ p : List Dir, hasNode root p → SubtreeHasOne root p →
        hasNode r p ∧ valAt r p = valAt root p := by
    sorry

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

  private theorem i64_one_eq_iff (v : Std.I64) : (v = 1#i64) ↔ (v.val = 1) := by
    constructor <;> intro h
    · subst h; rfl
    · have h' : (↑v : Int) = ↑(1#i64 : Std.I64) := by simpa using h
      exact Aeneas.Std.IScalar.val_eq_imp (x := v) (y := 1#i64) h'

  /-- `has_one` computes to `ok` of the decidability of `ContainsOne`. -/
  private theorem has_one_eq_decide (t : Tree) : has_one t = ok (decide (ContainsOne t)) := by
    cases t with
    | Null => simp only [has_one, ContainsOne]; rfl
    | Node v l r =>
      have hl := @has_one_eq_decide l
      have hr := @has_one_eq_decide r
      show has_one (Tree.Node v l r) = ok (decide (v.val = 1 ∨ ContainsOne l ∨ ContainsOne r))
      by_cases hv : v = 1#i64
      · have hvv : v.val = 1 := (i64_one_eq_iff v).mp hv
        have hP : decide (v.val = 1 ∨ ContainsOne l ∨ ContainsOne r) = true :=
          decide_eq_true_eq.mpr (Or.inl hvv)
        have hbody : has_one (Tree.Node v l r) = ok true := by
          simp only [has_one, if_pos hv]
        rw [hbody, hP]
      · have hvv : ¬ (v.val = 1) := fun h => hv ((i64_one_eq_iff v).mpr h)
        have hbody : has_one (Tree.Node v l r) =
            (ok (decide (ContainsOne l)) : Result Bool) >>= (fun b => if b then ok true else has_one r) := by
          simp only [has_one, if_neg hv, hl]
          rfl
        rw [hbody]
        by_cases hc : ContainsOne l
        · have hP : decide (v.val = 1 ∨ ContainsOne l ∨ ContainsOne r) = true :=
            decide_eq_true_eq.mpr (Or.inr (Or.inl hc))
          have hbl : decide (ContainsOne l) = true := decide_eq_true_eq.mpr hc
          rw [hP, hbl]
          simp
        · have hbl : decide (ContainsOne l) = false := decide_eq_false_iff_not.mpr hc
          have hP : decide (v.val = 1 ∨ ContainsOne l ∨ ContainsOne r) =
              decide (ContainsOne r) := by
            have hiff : (v.val = 1 ∨ ContainsOne l ∨ ContainsOne r) ↔ ContainsOne r := by
              constructor
              · rintro (h | h | h)
                · exact absurd h hvv
                · exact absurd h hc
                · exact h
              · intro h; exact Or.inr (Or.inr h)
            exact decide_eq_decide.mpr hiff
          rw [hP, hbl]
          show (ok (false : Bool) >>= (fun b => if b then ok true else has_one r)) =
            ok (decide (ContainsOne r))
          simp
          exact hr

  /-- If a tree contains no node with value 1, then `keptCount` is zero. -/
  private theorem keptCount_eq_zero_of_not_containsOne :
      ∀ t : Tree, ¬ ContainsOne t → keptCount t = 0 := by
    intro t
    induction t with
    | Null => intro _; rfl
    | Node v l r ihl ihr =>
      intro hnot
      have hl : ¬ ContainsOne l := fun h => hnot (Or.inr (Or.inl h))
      have hr : ¬ ContainsOne r := fun h => hnot (Or.inr (Or.inr h))
      show (if ContainsOne (Tree.Node v l r) then 1 else 0) + keptCount l + keptCount r = 0
      rw [if_neg hnot, ihl hl, ihr hr]

  /-- `prune_impl` always succeeds, returning `ok s` for some tree `s`. -/
  private theorem prune_impl_exists : ∀ t : Tree, ∃ s : Tree, prune_impl t = ok s := by
    intro t
    induction t with
    | Null => exact ⟨Tree.Null, by simp [prune_impl]⟩
    | Node v l r ihl ihr =>
      obtain ⟨nl, hnl⟩ := ihl
      obtain ⟨nr, hnr⟩ := ihr
      refine ⟨if (decide (ContainsOne (Tree.Node v l r))) = true then Tree.Node v nl nr else Tree.Null, ?_⟩
      show prune_impl (Tree.Node v l r) = _
      simp only [prune_impl, has_one_eq_decide, hnl, hnr]
      by_cases hco : ContainsOne (Tree.Node v l r)
      · rw [decide_eq_true_eq.mpr hco]; simp
      · rw [decide_eq_false_iff_not.mpr hco]; simp
  /-- Whenever prune_tree root returns Ok r, the number of nodes in r equals the number of nodes x of root such that the subtree of root rooted at x contains at least one node with value 1.
    Preconditions: root is a finite binary tree with every node value equal to 0 or 1, and the number of nodes in root is between 1 and 200 inclusive. -/
  private theorem nodeCount_prune_tree (root : Tree) :
      ∀ r : Tree, prune_tree root = ok r → nodeCount r = keptCount root := by
    induction root with
    | Null =>
      intro r hres
      have hr : r = Tree.Null := by
        have h := hres
        simp only [prune_tree, prune_impl] at h
        exact (Result.ok_injective h).symm
      subst hr
      rfl
    | Node v l r ihl ihr =>
      intro s hres
      -- unfold prune_tree/prune_impl and has_one on Node
      simp only [prune_tree, prune_impl, has_one_eq_decide] at hres
      by_cases hco : ContainsOne (Tree.Node v l r)
      · -- keep = true : r = Node v nl nr with nl, nr pruned subtrees
        have hb : decide (ContainsOne (Tree.Node v l r)) = true :=
          decide_eq_true_eq.mpr hco
        rw [hb] at hres
        obtain ⟨nl, hnl⟩ := prune_impl_exists l
        obtain ⟨nr, hnr⟩ := prune_impl_exists r
        rw [hnl, hnr] at hres
        simp at hres
        subst hres
        -- nodeCount (Node v nl nr) = 1 + nodeCount nl + nodeCount nr
        --IH: nodeCount nl = keptCount l, nodeCount nr = keptCount r
        have hcl := ihl nl hnl
        have hcr := ihr nr hnr
        show 1 + nodeCount nl + nodeCount nr = keptCount (Tree.Node v l r)
        show 1 + nodeCount nl + nodeCount nr =
          (if ContainsOne (Tree.Node v l r) then 1 else 0) + keptCount l + keptCount r
        rw [if_pos hco, hcl, hcr]
      · -- keep = false : r = Null
        have hb : decide (ContainsOne (Tree.Node v l r)) = false :=
          decide_eq_false_iff_not.mpr hco
        rw [hb] at hres
        obtain ⟨nl, hnl⟩ := prune_impl_exists l
        obtain ⟨nr, hnr⟩ := prune_impl_exists r
        rw [hnl, hnr] at hres
        simp at hres
        subst hres
        -- nodeCount Null = 0; keptCount (Node v l r) = 0 + keptCount l + keptCount r
        -- and ¬ContainsOne l, ¬ContainsOne r ⇒ both keptCounts are 0
        have hl : ¬ ContainsOne l := fun h => hco (Or.inr (Or.inl h))
        have hr : ¬ ContainsOne r := fun h => hco (Or.inr (Or.inr h))
        show 0 = keptCount (Tree.Node v l r)
        show 0 = (if ContainsOne (Tree.Node v l r) then 1 else 0) + keptCount l + keptCount r
        rw [if_neg hco, keptCount_eq_zero_of_not_containsOne l hl,
          keptCount_eq_zero_of_not_containsOne r hr]

  theorem spec_9 (root r : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) :
      nodeCount r = keptCount root := by
    exact nodeCount_prune_tree root r hres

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
