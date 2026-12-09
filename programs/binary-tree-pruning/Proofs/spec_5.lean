import Aegis.PruneTree.Code.Funs

/-
Proof of `spec_5` (binary-tree-pruning).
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
  -- helper: has_one returns ok (decide (ContainsOne t))
  theorem has_one_eq_decide : ∀ t : Tree, has_one t = ok (decide (ContainsOne t)) := by
    intro t
    induction t with
    | Null => simp only [has_one, ContainsOne]; rfl
    | @Node v l r ihl ihr =>
      have hl : has_one l = ok (decide (ContainsOne l)) := ihl
      have hr : has_one r = ok (decide (ContainsOne r)) := ihr
      simp only [has_one]
      by_cases hv : (v : Int) = 1
      · have hcond : (v = (1#i64 : Std.I64)) := IScalar.val_eq_imp v 1#i64 hv
        rw [if_pos hcond]
        have hc : ContainsOne (Tree.Node v l r) := by
          left; exact hv
        simp [ContainsOne, hv]
      · have hcond : ¬ (v = (1#i64 : Std.I64)) := by
          intro h; apply hv
          have := congrArg (fun x : Std.I64 => (x : Int)) h
          simpa using this
        rw [if_neg hcond]
        show (do let b ← has_one l; if b = true then ok true else has_one r) = _
        rw [hl, hr]
        by_cases hc : ContainsOne l
        · have : ContainsOne (Tree.Node v l r) := Or.inr (Or.inl hc)
          simp [hc, this]
        · by_cases hr1 : ContainsOne r
          · have : ContainsOne (Tree.Node v l r) := Or.inr (Or.inr hr1)
            simp [hc, hr1, this]
          · have : ¬ ContainsOne (Tree.Node v l r) := by
              simp only [ContainsOne, not_or]; exact ⟨hv, hc, hr1⟩
            simp [hc, hr1, this]

  -- helper: ContainsOne implies has_one returns true
  theorem containsOne_has_one : ∀ t : Tree, ContainsOne t → has_one t = ok true := by
    intro t h
    rw [has_one_eq_decide]; simp [h]

  theorem containsOne_node_left : ∀ (v : Std.I64) (l r : Tree),
      ContainsOne l → ContainsOne (Tree.Node v l r) := by
    intro v l r h; exact Or.inr (Or.inl h)

  theorem containsOne_node_right : ∀ (v : Std.I64) (l r : Tree),
      ContainsOne r → ContainsOne (Tree.Node v l r) := by
    intro v l r h; exact Or.inr (Or.inr h)

  theorem containsOne_of_nodeAt : ∀ (t : Tree) (q : List Dir) (s : Tree),
      nodeAt t q = some s → ContainsOne s → ContainsOne t := by
    intro t
    induction t with
    | Null => intro q s h _; exact absurd h (by cases q <;> simp_all [nodeAt])
    | @Node v₀ l₀ r₀ ihl ihr =>
      intro q s h hco
      match q with
      | [] =>
        have heq : Tree.Node v₀ l₀ r₀ = s := Option.some.inj h
        exact heq ▸ hco
      | Dir.L :: qq =>
        have hql : nodeAt l₀ qq = some s := h
        exact containsOne_node_left v₀ l₀ r₀ (ihl qq s hql hco)
      | Dir.R :: qq =>
        have hqr : nodeAt r₀ qq = some s := h
        exact containsOne_node_right v₀ l₀ r₀ (ihr qq s hqr hco)

  theorem prune_impl_null : prune_impl Tree.Null = ok Tree.Null := by
    simp [prune_impl]

  theorem prune_impl_node (v : Std.I64) (l r : Tree) :
      prune_impl (Tree.Node v l r) =
        (do
          let keep ← has_one (Tree.Node v l r)
          let nl ← prune_impl l
          let nr ← prune_impl r
          if keep then ok (Tree.Node v nl nr) else ok Tree.Null) := by
    simp [prune_impl]

  theorem prune_impl_ok : ∀ t : Tree, ∃ s : Tree, prune_impl t = ok s := by
    intro t
    induction t with
    | Null => exact ⟨Tree.Null, prune_impl_null⟩
    | @Node v l r ihl ihr =>
      obtain ⟨nl, hnl⟩ := ihl
      obtain ⟨nr, hnr⟩ := ihr
      rw [prune_impl_node, hnl, hnr, has_one_eq_decide]
      by_cases hc : ContainsOne (Tree.Node v l r)
      · exact ⟨Tree.Node v nl nr, by simp [hc]⟩
      · exact ⟨Tree.Null, by simp [hc]⟩

  theorem prune_nodeAt : ∀ (t : Tree) (p : List Dir) (v : Std.I64) (l r : Tree),
      nodeAt t p = some (Tree.Node v l r) → ContainsOne (Tree.Node v l r) →
      ∃ s : Tree, prune_impl t = ok s ∧
        ∃ l' r', nodeAt s p = some (Tree.Node v l' r') := by
    intro t
    induction t with
    | Null =>
      intro p v l r h _
      cases p <;> simp_all [nodeAt]
    | @Node v₀ l₀ r₀ ihl ihr =>
      intro p v l r h hco
      match p with
      | [] =>
        -- nodeAt (Node v₀ l₀ r₀) [] = some (Node v₀ l₀ r₀)
        have heq : Tree.Node v₀ l₀ r₀ = Tree.Node v l r := by
          have : some (Tree.Node v₀ l₀ r₀) = some (Tree.Node v l r) := h
          exact Option.some.inj this
        obtain ⟨rfl, rfl, rfl⟩ := Tree.Node.inj heq
        have hkeep : has_one (Tree.Node v₀ l₀ r₀) = ok true :=
          containsOne_has_one _ hco
        obtain ⟨tl, htl⟩ := prune_impl_ok l₀
        obtain ⟨tr, htr⟩ := prune_impl_ok r₀
        refine ⟨Tree.Node v₀ tl tr, ?_, tl, tr, ?_⟩
        · rw [prune_impl_node, htl, htr, hkeep]; simp
        · rfl
      | Dir.L :: q =>
        have hql : nodeAt l₀ q = some (Tree.Node v l r) := h
        obtain ⟨s', hs', l', r', hs'p⟩ := ihl q v l r hql hco
        obtain ⟨tr, htr⟩ := prune_impl_ok r₀
        have hco_root : ContainsOne (Tree.Node v₀ l₀ r₀) :=
          containsOne_of_nodeAt (Tree.Node v₀ l₀ r₀) (Dir.L :: q) (Tree.Node v l r) h hco
        refine ⟨Tree.Node v₀ s' tr, ?_, l', r', ?_⟩
        · rw [prune_impl_node, hs', htr, containsOne_has_one _ hco_root]; simp
        · show nodeAt (Tree.Node v₀ s' tr) (Dir.L :: q) = _
          exact hs'p
      | Dir.R :: q =>
        have hqr : nodeAt r₀ q = some (Tree.Node v l r) := h
        obtain ⟨s', hs', l', r', hs'p⟩ := ihr q v l r hqr hco
        obtain ⟨tl, htl⟩ := prune_impl_ok l₀
        have hco_root : ContainsOne (Tree.Node v₀ l₀ r₀) :=
          containsOne_of_nodeAt (Tree.Node v₀ l₀ r₀) (Dir.R :: q) (Tree.Node v l r) h hco
        refine ⟨Tree.Node v₀ tl s', ?_, l', r', ?_⟩
        · rw [prune_impl_node, htl, hs', containsOne_has_one _ hco_root]; simp
        · show nodeAt (Tree.Node v₀ tl s') (Dir.R :: q) = _
          exact hs'p

  theorem spec_5 (root r : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) :
      ∀ p : List Dir, valAt root p = some (1 : Int) → valAt r p = some (1 : Int) := by
    intro p hp
    -- extract the node at path p in root
    cases hpnp : nodeAt root p with
    | none =>
      have hv : valAt root p = none := by simp [valAt, hpnp]
      rw [hv] at hp; exact absurd hp (by simp)
    | @some t =>
      cases t with
      | Null =>
        have hv : valAt root p = none := by simp [valAt, hpnp]
        rw [hv] at hp; exact absurd hp (by simp)
      | @Node v lc rc =>
        have hv : (v : Int) = 1 := by
          have hvp : valAt root p = some (v : Int) := by
            simp [valAt, hpnp]
          rw [hvp] at hp
          exact Option.some.inj hp
        have hco : ContainsOne (Tree.Node v lc rc) := by
          left; exact hv
        obtain ⟨s, hps, l', r', hsp⟩ := prune_nodeAt root p v lc rc hpnp hco
        have hpr : prune_tree root = ok s := by
          rw [prune_tree, hps]
        have hrs : r = s := by
          have key : (ok r : Result Tree) = ok s := hres.symm.trans hpr
          simpa using key
        rw [hrs]
        have hval : valAt s p = some (v : Int) := by
          simp [valAt, hsp]
        rw [hval, hv]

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
