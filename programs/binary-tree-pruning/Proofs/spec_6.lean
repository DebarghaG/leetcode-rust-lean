import Aegis.PruneTree.Code.Funs

/-
Proof of `spec_6` (binary-tree-pruning).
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
  private theorem prune_impl_node (v : Std.I64) (l r : Tree) :
      prune_impl (Tree.Node v l r) =
        (do
          let keep ← has_one (Tree.Node v l r)
          let nl ← prune_impl l
          let nr ← prune_impl r
          if keep then ok (Tree.Node v nl nr) else ok Tree.Null) := by
    rw [prune_impl]

  /-- `has_one t` always succeeds, returning `ok b` for some boolean `b`. -/
  theorem has_one_succeeds : ∀ t : Tree, ∃ b : Bool, has_one t = ok b := by
    intro t
    induction t with
    | Null => exact ⟨false, by rw [has_one]⟩
    | Node v l r ihl ihr =>
      obtain ⟨b, hb⟩ := ihl
      obtain ⟨b', hb'⟩ := ihr
      rw [has_one, hb, hb']
      by_cases hv : v = 1#i64
      · rw [hv]; exact ⟨true, by simp [bind_ok]⟩
      · by_cases hbb : b = true
        · rw [hbb]; exact ⟨true, by simp [bind_ok, hv]⟩
        · have hbfalse : b = false := by
            cases b <;> simp_all
          rw [hbfalse]
          by_cases hbb' : b' = true
          · rw [hbb']; exact ⟨true, by simp [bind_ok, hv]⟩
          · have hb'false : b' = false := by
              cases b' <;> simp_all
            rw [hb'false]; exact ⟨false, by simp [bind_ok, hv]⟩

  /-- `prune_impl t` always succeeds, returning `ok s` for some tree `s`. -/
  theorem prune_impl_succeeds : ∀ t : Tree, ∃ s : Tree, prune_impl t = ok s := by
    intro t
    induction t with
    | Null => exact ⟨Tree.Null, by rw [prune_impl]⟩
    | Node v l r ihl ihr =>
      obtain ⟨nl, hnl⟩ := ihl
      obtain ⟨nr, hnr⟩ := ihr
      rw [prune_impl_node, hnl, hnr]
      by_cases hk : (has_one (Tree.Node v l r)) = ok true
      · rw [hk]; simp only [bind_ok, if_pos]; exact ⟨Tree.Node v nl nr, rfl⟩
      · have hkfalse : (has_one (Tree.Node v l r)) = ok false := by
          obtain ⟨b, hb⟩ := has_one_succeeds (Tree.Node v l r)
          have hbfalse : b = false := by
            cases b with
            | true => exact absurd (by rw [hb]) hk
            | false => rfl
          rw [hb, hbfalse]
        rw [hkfalse]; simp only [bind_ok, if_neg]; exact ⟨Tree.Null, rfl⟩

  private theorem prune_hasNode :
      ∀ t : Tree, ∀ s : Tree, prune_impl t = ok s → ∀ p : List Dir,
        hasNode s p → hasNode t p ∧ valAt s p = valAt t p := by
    intro t
    induction t with
    | Null =>
      intro s hs p hp
      -- prune_impl Null = ok Null, so s = Null and hasNode Null p is false
      have hsnull : s = Tree.Null := by
        have h0 : prune_impl Tree.Null = ok Tree.Null := by rw [prune_impl]
        rw [h0] at hs
        exact Result.ok_injective hs.symm
      subst hsnull
      exact absurd hp (by simp [hasNode, nodeAt])
    | Node v l r ihl ihr =>
      intro s hs p hp
      rw [prune_impl_node] at hs
      -- Generalize over the results of pruning the subtrees
      obtain ⟨nl, hnl⟩ := prune_impl_succeeds l
      obtain ⟨nr, hnr⟩ := prune_impl_succeeds r
      rw [hnl, hnr] at hs
      -- Evaluate the do-block: keep = has_one (Node v l r)
      -- Split on the boolean value of keep
      by_cases hk : (has_one (Tree.Node v l r)) = (ok true)
      · -- keep = true: result = ok (Node v nl nr), so s = Node v nl nr
        have hsnode : s = Tree.Node v nl nr := by
          rw [hk] at hs
          simp only [bind_ok, if_pos] at hs
          exact Result.ok_injective hs.symm
        subst hsnode
        simp only [hasNode] at hp
        match p with
        | [] =>
          refine ⟨?_, ?_⟩
          · simp [hasNode, nodeAt]
          · simp [valAt, nodeAt]
        | Dir.L :: q =>
          have hpl : hasNode nl q := by
            simpa [nodeAt, hasNode] using hp
          obtain ⟨hln, hval⟩ := ihl nl hnl q hpl
          refine ⟨?_, ?_⟩
          · simpa [nodeAt, hasNode] using hln
          · show valAt nl q = valAt l q
            exact hval
        | Dir.R :: q =>
          have hpr : hasNode nr q := by
            simpa [nodeAt, hasNode] using hp
          obtain ⟨hrn, hval⟩ := ihr nr hnr q hpr
          refine ⟨?_, ?_⟩
          · simpa [nodeAt, hasNode] using hrn
          · show valAt nr q = valAt r q
            exact hval
      · -- keep ≠ true: result = ok Null, so s = Null and hasNode Null p is false
        have hkfalse : (has_one (Tree.Node v l r)) = ok false := by
          obtain ⟨b, hb⟩ := has_one_succeeds (Tree.Node v l r)
          have hbfalse : b = false := by
            cases b with
            | true => exact absurd (by rw [hb]) hk
            | false => rfl
          rw [hb, hbfalse]
        have hsnull : s = Tree.Null := by
          rw [hkfalse] at hs
          simp only [bind_ok, if_neg] at hs
          exact Result.ok_injective hs.symm
        subst hsnull
        exact absurd hp (by simp [hasNode, nodeAt])

  theorem spec_6 (root r : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) :
      ∀ p : List Dir, hasNode r p → hasNode root p ∧ valAt r p = valAt root p := by
    intro p hp
    have hr : prune_impl root = ok r := by rw [← prune_tree]; exact hres
    exact prune_hasNode root r hr p hp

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
