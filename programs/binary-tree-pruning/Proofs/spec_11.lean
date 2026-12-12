import Aegis.PruneTree.Code.Funs

/-
Proof of `spec_11` (binary-tree-pruning).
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

  -- Monotonicity of `nodeAt`/`hasNode` along path extensions.
  theorem nodeAt_cons_L (v : Std.I64) (l r : Tree) (p : List Dir) :
      nodeAt (Tree.Node v l r) (Dir.L :: p) = nodeAt l p := rfl

  theorem nodeAt_cons_R (v : Std.I64) (l r : Tree) (p : List Dir) :
      nodeAt (Tree.Node v l r) (Dir.R :: p) = nodeAt r p := rfl

  theorem nodeAt_nil_Node (v : Std.I64) (l r : Tree) :
      nodeAt (Tree.Node v l r) [] = some (Tree.Node v l r) := rfl

  theorem hasNode_cons_L (v : Std.I64) (l r : Tree) (p : List Dir) :
      hasNode (Tree.Node v l r) (Dir.L :: p) ↔ hasNode l p := Iff.rfl

  theorem hasNode_cons_R (v : Std.I64) (l r : Tree) (p : List Dir) :
      hasNode (Tree.Node v l r) (Dir.R :: p) ↔ hasNode r p := Iff.rfl

  theorem hasNode_nil_Node (v : Std.I64) (l r : Tree) :
      hasNode (Tree.Node v l r) [] := by
    unfold hasNode
    rw [nodeAt_nil_Node]
    simp

  -- The I64 literal for one.
  notation "ONE" => (1#i64 : Std.I64)



  -- `has_one` always succeeds (returns `ok`).
  theorem has_one_total : ∀ t : Tree, ∃ b : Bool, has_one t = ok b := by
    intro t
    induction t with
    | Null => exact ⟨false, by rw [has_one]⟩
    | Node v l r ihl ihr =>
      obtain ⟨bl, hbl⟩ := ihl
      obtain ⟨br, hbr⟩ := ihr
      refine ⟨if v = ONE then true else bl ∨ br, ?_⟩
      rw [has_one]
      rcases eq_or_ne v ONE with hv | hv
      · simp [hv]
      · simp only [hv, if_false, hbl, hbr]
        cases bl with
        | true => simp
        | false => cases br with
          | true => simp
          | false => simp

  -- `has_one` returns `true` whenever the tree contains a `1`.
  theorem has_one_eq_true_of_containsOne :
      ∀ t : Tree, ContainsOne t → has_one t = ok true := by
    intro t
    induction t with
    | Null => intro h; exact absurd h (by simp [ContainsOne])
    | Node v l r ihl ihr =>
      intro h
      rcases h with hv | hl | hr
      · -- v.val = 1, so v = ONE
        have hv1 : v = ONE := by
          apply IScalar.val_eq_imp
          simpa using hv
        rw [has_one, if_pos hv1]
      · have hl' := ihl hl
        rcases eq_or_ne v ONE with hv | hv
        · rw [has_one, if_pos hv]
        · rw [has_one, if_neg hv, hl']
          exact bind_tc_ok true (fun b => if b = true then ok true else has_one r)
      · have hr' := ihr hr
        rcases eq_or_ne v ONE with hv | hv
        · rw [has_one, if_pos hv]
        · rw [has_one, if_neg hv]
          obtain ⟨b, hb⟩ := has_one_total l
          rw [hb]
          cases b with
          | true => exact bind_tc_ok true (fun b => if b = true then ok true else has_one r)
          | false =>
            have h2 := bind_tc_ok false (fun b => if b = true then ok true else has_one r)
            exact h2.trans (by simpa using hr')

  -- `has_one t = ok true` if and only if `t` contains a `1`.
  theorem has_one_eq_true_iff_containsOne :
      ∀ t : Tree, has_one t = ok true ↔ ContainsOne t := by
    intro t
    induction t with
    | Null =>
      constructor
      · intro h
        rw [has_one] at h
        exact absurd (ok_injective h) (by decide)
      · intro h; exact absurd h (by simp [ContainsOne])
    | Node v l r ihl ihr =>
      constructor
      · intro h
        rcases eq_or_ne v ONE with hv | hv
        · refine Or.inl ?_
          rw [hv]; decide
        · -- v ≠ ONE: has_one reduces to the recursive bind
          have hred : has_one (Tree.Node v l r)
              = (do let b ← has_one l; if b = true then ok true else has_one r) := by
            rw [has_one, if_neg hv]
          rw [hred] at h
          obtain ⟨b, hb⟩ := has_one_total l
          rcases eq_or_ne b true with hb1 | hb1
          · -- b = true, so has_one l = ok true
            have hlt : has_one l = ok true := hb.trans (by rw [hb1])
            exact Or.inr (Or.inl (ihl.mp hlt))
          · -- b ≠ true, so b = false, has_one l = ok false
            have hbfalse : b = false := by
              cases b with
              | true => exact absurd rfl hb1
              | false => rfl
            have hlf : has_one l = ok false := by rw [hb, hbfalse]
            have h3 : has_one r = ok true := by
              have h2 := bind_tc_ok false (fun b => if b = true then (ok true : Aeneas.Std.Result Bool) else has_one r)
              rw [hlf] at h
              have hcat := h2.symm.trans h
              simpa using hcat
            exact Or.inr (Or.inr (ihr.mp h3))
      · exact fun hc => has_one_eq_true_of_containsOne _ hc
  -- If every node of `t` is the root of a subtree containing a `1`, then pruning `t`
  -- leaves it unchanged.
  theorem prune_impl_eq_self :
      ∀ t : Tree, (∀ p : List Dir, hasNode t p →
          ∃ s, nodeAt t p = some s ∧ ContainsOne s) → prune_impl t = ok t := by
    intro t
    induction t with
    | Null => intro _; rw [prune_impl]
    | Node v l r ihl ihr =>
      intro h
      -- hypotheses for subtrees
      have hl : ∀ p : List Dir, hasNode l p →
          ∃ s, nodeAt l p = some s ∧ ContainsOne s := by
        intro p hp
        exact h (Dir.L :: p) (hasNode_cons_L v l r p |>.mpr hp)
      have hr : ∀ p : List Dir, hasNode r p →
          ∃ s, nodeAt r p = some s ∧ ContainsOne s := by
        intro p hp
        exact h (Dir.R :: p) (hasNode_cons_R v l r p |>.mpr hp)
      -- root contains a 1
      have hroot : ∃ s, nodeAt (Tree.Node v l r) [] = some s ∧ ContainsOne s :=
        h [] (hasNode_nil_Node v l r)
      obtain ⟨s, hs, hcon⟩ := hroot
      rw [nodeAt_nil_Node] at hs
      simp only [Option.some.injEq] at hs
      subst hs
      have hkeep : has_one (Tree.Node v l r) = ok true :=
        has_one_eq_true_of_containsOne _ hcon
      rw [prune_impl, hkeep, ihl hl, ihr hr]
      simp [bind_tc_ok]

  -- `prune_impl` always succeeds.
  theorem prune_impl_total : ∀ t : Tree, ∃ s : Tree, prune_impl t = ok s := by
    intro t
    induction t with
    | Null => exact ⟨Tree.Null, by rw [prune_impl]⟩
    | Node v l r ihl ihr =>
      obtain ⟨nl, hnl⟩ := ihl
      obtain ⟨nr, hnr⟩ := ihr
      -- The value of `has_one (Node v l r)` determines the result.
      obtain ⟨bk, hbk⟩ := has_one_total (Tree.Node v l r)
      -- Unfold the fixpoint equation for the Node constructor and reduce all binds.
      rw [prune_impl, hbk, hnl, hnr]
      cases bk with
      | true =>
        exact ⟨Tree.Node v nl nr, by simp [bind_tc_ok]⟩
      | false =>
        exact ⟨Tree.Null, by simp [bind_tc_ok]⟩

  -- Pruning a tree that contains a `1` yields a tree that still contains a `1`.
  theorem prune_impl_preserves_containsOne :
      ∀ (t s : Tree), ContainsOne t → prune_impl t = ok s → ContainsOne s := by
    intro t
    induction t with
    | Null =>
      intro s hcon hsub
      exact absurd hcon (by simp [ContainsOne])
    | Node v l r ihl ihr =>
      intro s hcon hsub
      -- Determine `keep`'s value.
      obtain ⟨bk, hbk⟩ := has_one_total (Tree.Node v l r)
      obtain ⟨nl, hnl⟩ := prune_impl_total l
      obtain ⟨nr, hnr⟩ := prune_impl_total r
      rcases eq_or_ne bk true with hbk1 | hbk1
      · -- keep = true: result is Node v nl nr
        have hkeep : has_one (Tree.Node v l r) = ok true := by rw [hbk, hbk1]
        have hconl : ContainsOne (Tree.Node v l r) := (has_one_eq_true_iff_containsOne _).mp hkeep
        -- Compute prune_impl (Node v l r)
        have hval : prune_impl (Tree.Node v l r)
            = ok (Tree.Node v nl nr) := by
          rw [prune_impl, hbk, hnl, hnr]
          cases bk with
          | true => simp [bind_tc_ok]
          | false => exact absurd hbk1 (by simp)
        rw [hval] at hsub
        have hs : s = Tree.Node v nl nr := ok_injective hsub.symm
        subst hs
        rcases hconl with hv | hl | hr
        · exact Or.inl hv
        · exact Or.inr (Or.inl (ihl nl hl hnl))
        · exact Or.inr (Or.inr (ihr nr hr hnr))
      · -- keep = false: result is Null, contradiction with ContainsOne
        have hbkfalse : bk = false := by cases bk with | true => exact absurd rfl hbk1 | false => rfl
        have hkeep : has_one (Tree.Node v l r) = ok false := by rw [hbk, hbkfalse]
        have hncon : ¬ ContainsOne (Tree.Node v l r) := by
          intro hc
          have := (has_one_eq_true_iff_containsOne _).mpr hc
          rw [hkeep] at this
          exact absurd (ok_injective this) (by decide)
        exact absurd hcon hncon

  -- General form of spec_4, by structural induction on the input tree.
  theorem general_spec4 :
      ∀ (t s : Tree), prune_impl t = ok s →
        ∀ p : List Dir, hasNode s p → SubtreeHasOne s p := by
    intro t
    induction t with
    | Null =>
      intro s hsub p hp
      rw [prune_impl] at hsub
      have hs : s = Tree.Null := ok_injective hsub.symm
      subst hs
      simp only [hasNode, nodeAt] at hp
      exact absurd hp (by simp)
    | Node v l r ihl ihr =>
      intro s hsub p hp
      obtain ⟨bk, hbk⟩ := has_one_total (Tree.Node v l r)
      rcases eq_or_ne bk true with hbk1 | hbk1
      · -- keep = true: s = Node v nl nr
        obtain ⟨nl, hnl⟩ := prune_impl_total l
        obtain ⟨nr, hnr⟩ := prune_impl_total r
        have hkeep : has_one (Tree.Node v l r) = ok true := by rw [hbk, hbk1]
        have hcon : ContainsOne (Tree.Node v l r) :=
          (has_one_eq_true_iff_containsOne _).mp hkeep
        have hval : prune_impl (Tree.Node v l r)
            = ok (Tree.Node v nl nr) := by
          rw [prune_impl, hbk, hnl, hnr]
          cases bk with
          | true => simp [bind_tc_ok]
          | false => exact absurd hbk1 (by simp)
        have hs : s = Tree.Node v nl nr :=
          ok_injective (hsub.symm.trans hval)
        subst hs
        rcases p with _ | ⟨d, p'⟩
        · refine ⟨Tree.Node v nl nr, ?_, ?_⟩
          · rw [nodeAt_nil_Node]
          · exact prune_impl_preserves_containsOne _ _ hcon hval
        · cases d with
          | L =>
            obtain ⟨s', hs', hc'⟩ := ihl nl hnl p' (hasNode_cons_L v nl nr p' |>.mpr hp)
            exact ⟨s', by rw [nodeAt_cons_L]; exact hs', hc'⟩
          | R =>
            obtain ⟨s', hs', hc'⟩ := ihr nr hnr p' (hasNode_cons_R v nl nr p' |>.mpr hp)
            exact ⟨s', by rw [nodeAt_cons_R]; exact hs', hc'⟩
      · -- keep = false: s = Null, but then hasNode Null p is false
        have hbkfalse : bk = false := by cases bk with | true => exact absurd rfl hbk1 | false => rfl
        have hkeep : has_one (Tree.Node v l r) = ok false := by rw [hbk, hbkfalse]
        have hncon : ¬ ContainsOne (Tree.Node v l r) := by
          intro hc
          have := (has_one_eq_true_iff_containsOne _).mpr hc
          rw [hkeep] at this
          exact absurd (ok_injective this) (by decide)
        have hval : prune_impl (Tree.Node v l r) = ok Tree.Null := by
          obtain ⟨nl, hnl⟩ := prune_impl_total l
          obtain ⟨nr, hnr⟩ := prune_impl_total r
          rw [prune_impl, hbk, hnl, hnr]
          cases bk with
          | true => exact absurd rfl hbk1
          | false => simp [bind_tc_ok]
        have hs : s = Tree.Null :=
          ok_injective (hsub.symm.trans hval)
        subst hs
        simp only [hasNode, nodeAt] at hp
        exact absurd hp (by simp)

  theorem spec_4 (root r : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) :
      ∀ p : List Dir, hasNode r p → SubtreeHasOne r p := by
    intro p hp
    have hsub : prune_impl root = ok r := by
      have heq : prune_tree root = prune_impl root := rfl
      rw [heq] at hres
      exact hres
    exact general_spec4 root r hsub p hp

  theorem spec_11 (root r r' : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) (hres' : prune_tree r = ok r') :
      r' = r := by
    -- Every node of `r` is the root of a subtree containing a `1` (by spec_4 applied to `r`).
    have hspec4 := spec_4 root r h01 hlo hhi hres
    have hidem : prune_impl r = ok r :=
      prune_impl_eq_self r (fun p hp => hspec4 p hp)
    have : prune_tree r = ok r := by
      unfold prune_tree; exact hidem
    rw [this] at hres'
    exact (ok_injective hres').symm

  theorem spec_11_neg :
      ¬ (∀ (root r r' : Tree)
        (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
        (hres : prune_tree root = ok r) (hres' : prune_tree r = ok r'), r' = r) := by
    sorry

  end AegisSpec.PruneTree
