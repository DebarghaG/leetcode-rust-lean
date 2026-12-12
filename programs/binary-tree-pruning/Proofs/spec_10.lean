import Aegis.PruneTree.Code.Funs

/-
Proof of `spec_10` (binary-tree-pruning).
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

  namespace SpecDev

  -- has_one on Null
  theorem has_one_Null : has_one Tree.Null = ok false := by
    simp [has_one]

  theorem has_one_Node (v : Std.I64) (l r : Tree) :
      has_one (Tree.Node v l r) =
        (if v = (1#i64 : Std.I64) then ok true
         else (do let b ← has_one l; if b = true then ok true else has_one r)) := by
    rw [has_one]

  theorem has_one_ok (t : Tree) : ∃ b : Bool, has_one t = ok b := by
    induction t with
    | Null => exact ⟨false, has_one_Null⟩
    | Node v l r ihl ihr =>
      obtain ⟨bl, hbl⟩ := ihl
      obtain ⟨br, hbr⟩ := ihr
      rw [has_one_Node]
      by_cases hv : v = (1#i64 : Std.I64)
      · simp only [hv, if_true]; exact ⟨true, rfl⟩
      · simp only [hv, if_false]
        rw [hbl]
        cases bl with
        | true => exact ⟨true, by simp⟩
        | false => exact ⟨br, by simp [hbr]⟩

  theorem has_one_iff (t : Tree) : has_one t = ok true ↔ ContainsOne t := by
    induction t with
    | Null => simp [has_one_Null, ContainsOne]
    | Node v l r ihl ihr =>
      rw [has_one_Node]
      by_cases hv : v = (1#i64 : Std.I64)
      · simp only [hv, if_true]
        constructor
        · intro _; left; rfl
        · intro _; trivial
      · simp only [hv, if_false]
        have hcl : ContainsOne (Tree.Node v l r) = (v.val = 1 ∨ ContainsOne l ∨ ContainsOne r) := rfl
        rw [hcl]
        by_cases hl : ContainsOne l
        · have h1 : has_one l = ok true := ihl.mpr hl
          rw [h1]
          simp only [bind_ok, if_true]
          constructor
          · intro _; right; left; exact hl
          · intro _; trivial
        · by_cases hr : ContainsOne r
          · have hr1 : has_one r = ok true := ihr.mpr hr
            obtain ⟨bl, hbl⟩ := has_one_ok l
            cases bl with
            | true => exact absurd (ihl.mp hbl) hl
            | false =>
              rw [hbl]
              simp only [bind_ok]
              constructor
              · intro h
                simp only [Bool.false_eq_true, if_false] at h
                exact Or.inr (Or.inr (ihr.mp h))
              · intro h
                rcases h with h | h | h
                · exact absurd (IScalar.val_eq_imp v 1#i64 h) hv
                · exact absurd h hl
                · rw [hr1]; simp
          · have hr0 : has_one r = ok false := by
              obtain ⟨br, hbr⟩ := has_one_ok r
              cases br with
              | true => exact absurd (ihr.mp (by rw [hbr])) hr
              | false => exact hbr
            obtain ⟨bl, hbl⟩ := has_one_ok l
            cases bl with
            | true => exact absurd (ihl.mp hbl) hl
            | false =>
              rw [hbl, hr0]
              simp only [bind_ok]
              constructor
              · intro h
                simp only [Bool.false_eq_true, if_false] at h
                exact absurd (Option.some.injEq .. ▸ h) (by simp)
              · intro h
                rcases h with h | h | h
                · exact absurd (IScalar.val_eq_imp v 1#i64 h) hv
                · exact absurd h hl
                · exact absurd h hr

  theorem prune_impl_null : prune_impl Tree.Null = ok Tree.Null := by
    rw [prune_impl.eq_def]

  theorem prune_impl_ok (t : Tree) : ∃ t' : Tree, prune_impl t = ok t' := by
    induction t with
    | Null => exact ⟨Tree.Null, prune_impl_null⟩
    | Node v l r ihl ihr =>
      obtain ⟨nl, hnl⟩ := ihl
      obtain ⟨nr, hnr⟩ := ihr
      have heq : prune_impl (Tree.Node v l r) =
          (do let keep ← has_one (Tree.Node v l r);
              let nl ← prune_impl l;
              let nr ← prune_impl r;
              if keep = true then ok (Tree.Node v nl nr) else ok Tree.Null) := by
        rw [prune_impl.eq_def]
      rw [heq, hnl, hnr]
      obtain ⟨bk, hbk⟩ := has_one_ok (Tree.Node v l r)
      cases bk with
      | true =>
        have hk : has_one (Tree.Node v l r) = ok true := hbk
        simp only [hk, bind_ok, if_true]; exact ⟨Tree.Node v nl nr, rfl⟩
      | false =>
        have hk : has_one (Tree.Node v l r) = ok false := hbk
        simp only [hk, bind_ok, if_false]; exact ⟨Tree.Null, rfl⟩

  theorem nodeAt_Node_self (v : Std.I64) (l r : Tree) :
      nodeAt (Tree.Node v l r) [] = some (Tree.Node v l r) := rfl

  theorem nodeAt_Node_L (v : Std.I64) (l r : Tree) (p : List Dir) :
      nodeAt (Tree.Node v l r) (Dir.L :: p) = nodeAt l p := rfl

  theorem nodeAt_Node_R (v : Std.I64) (l r : Tree) (p : List Dir) :
      nodeAt (Tree.Node v l r) (Dir.R :: p) = nodeAt r p := rfl

  theorem valAt_Node_self (v : Std.I64) (l r : Tree) :
    valAt (Tree.Node v l r) [] = some v.val := by
    simp [valAt, nodeAt]

  theorem valAt_Node_L (v : Std.I64) (l r : Tree) (p : List Dir) :
    valAt (Tree.Node v l r) (Dir.L :: p) = valAt l p := by
    simp [valAt, nodeAt]

  theorem valAt_Node_R (v : Std.I64) (l r : Tree) (p : List Dir) :
    valAt (Tree.Node v l r) (Dir.R :: p) = valAt r p := by
    simp [valAt, nodeAt]

  theorem hasNode_Null (p : List Dir) : ¬ hasNode Tree.Null p := by
    simp [hasNode, nodeAt]

  theorem hasNode_Node_self (v : Std.I64) (l r : Tree) :
      hasNode (Tree.Node v l r) [] := by
    simp [hasNode, nodeAt]

  theorem SubtreeHasOne_Node_self (v : Std.I64) (l r : Tree) :
      SubtreeHasOne (Tree.Node v l r) [] ↔ ContainsOne (Tree.Node v l r) := by
    constructor
    · rintro ⟨s, hs, hc⟩
      rw [nodeAt_Node_self] at hs
      exact (Option.some.injEq _ _ ▸ hs) ▸ hc
    · intro hc
      exact ⟨Tree.Node v l r, nodeAt_Node_self v l r, hc⟩

  theorem SubtreeHasOne_Node_L (v : Std.I64) (l r : Tree) (p : List Dir) :
      SubtreeHasOne (Tree.Node v l r) (Dir.L :: p) ↔ SubtreeHasOne l p := Iff.rfl

  theorem SubtreeHasOne_Node_R (v : Std.I64) (l r : Tree) (p : List Dir) :
      SubtreeHasOne (Tree.Node v l r) (Dir.R :: p) ↔ SubtreeHasOne r p := Iff.rfl

  theorem ContainsOne_of_SubtreeHasOne (t : Tree) (p : List Dir)
      (h : SubtreeHasOne t p) : ContainsOne t := by
    induction t generalizing p with
    | Null =>
      obtain ⟨s, hs, _⟩ := h
      exact absurd hs (by simp [nodeAt])
    | Node v l r ihl ihr =>
      match p with
      | [] =>
        rw [SubtreeHasOne_Node_self] at h; exact h
      | Dir.L :: p =>
        rw [SubtreeHasOne_Node_L] at h
        exact Or.inr (Or.inl (ihl p h))
      | Dir.R :: p =>
        rw [SubtreeHasOne_Node_R] at h
        exact Or.inr (Or.inr (ihr p h))

  theorem prune_impl_char (root r : Tree) (h01 : Values01 root)
      (hres : prune_impl root = ok r) :
      (∀ p : List Dir, hasNode r p ↔ hasNode root p ∧ SubtreeHasOne root p)
        ∧ (∀ p : List Dir, hasNode r p → valAt r p = valAt root p) := by
    induction root generalizing r with
    | Null =>
      have hr : r = Tree.Null := by
        have h : ok r = ok Tree.Null := by rw [← hres, prune_impl_null]
        simpa using h
      subst hr
      constructor
      · intro p
        exact ⟨fun h => absurd h (hasNode_Null p), fun h => absurd h.1 (hasNode_Null p)⟩
      · intro p h; exact absurd h (hasNode_Null p)
    | Node v l rC ihl ihr =>
      rw [prune_impl.eq_def] at hres
      dsimp only at hres
      obtain ⟨keep, hkeep⟩ := has_one_ok (Tree.Node v l rC)
      rw [hkeep] at hres
      cases keep with
      | true =>
        simp only [bind_ok, if_true] at hres
        obtain ⟨nl, hnl⟩ := prune_impl_ok l
        obtain ⟨nr, hnr⟩ := prune_impl_ok rC
        rw [hnl, hnr] at hres
        simp only [bind_ok, if_true] at hres
        have hr : r = Tree.Node v nl nr := by
          simpa using hres.symm
        subst hr
        obtain ⟨ihl', ihr'⟩ := ihl nl h01.2.1 hnl, ihr nr h01.2.2 hnr
        have hcont : ContainsOne (Tree.Node v l rC) := by
          rw [← has_one_iff]; rw [hkeep]
        refine ⟨?_, ?_⟩
        · intro p
          match p with
          | [] =>
            constructor
            · intro _; exact ⟨hasNode_Node_self v l rC, by
                rw [SubtreeHasOne_Node_self]; exact hcont⟩
            · intro _; exact hasNode_Node_self v nl nr
          | Dir.L :: p =>
            rw [show hasNode (Tree.Node v nl nr) (Dir.L :: p) = hasNode nl p from rfl,
                show hasNode (Tree.Node v l rC) (Dir.L :: p) = hasNode l p from rfl,
                show SubtreeHasOne (Tree.Node v l rC) (Dir.L :: p)
                    = SubtreeHasOne l p from rfl]
            exact ihl'.1 p
          | Dir.R :: p =>
            rw [show hasNode (Tree.Node v nl nr) (Dir.R :: p) = hasNode nr p from rfl,
                show hasNode (Tree.Node v l rC) (Dir.R :: p) = hasNode rC p from rfl,
                show SubtreeHasOne (Tree.Node v l rC) (Dir.R :: p)
                    = SubtreeHasOne rC p from rfl]
            exact ihr'.1 p
        · intro p
          match p with
          | [] => intro _; rfl
          | Dir.L :: p =>
            intro _
            rw [valAt_Node_L, valAt_Node_L]
            exact ihl'.2 p ‹hasNode (Tree.Node v nl nr) (Dir.L :: p)›
          | Dir.R :: p =>
            intro _
            rw [valAt_Node_R, valAt_Node_R]
            exact ihr'.2 p ‹hasNode (Tree.Node v nl nr) (Dir.R :: p)›
      | false =>
        simp only [bind_ok, if_false] at hres
        obtain ⟨nl, hnl⟩ := prune_impl_ok l
        obtain ⟨nr, hnr⟩ := prune_impl_ok rC
        rw [hnl, hnr] at hres
        simp only [bind_ok, if_false] at hres
        have hr : r = Tree.Null := by
          simpa using hres.symm
        subst hr
        have hnot : ¬ ContainsOne (Tree.Node v l rC) := by
          rw [← has_one_iff, hkeep]
          intro heq; exact absurd heq (by simp)
        refine ⟨?_, ?_⟩
        · intro p
          constructor
          · intro h; exact absurd h (hasNode_Null p)
          · rintro ⟨_, hsub⟩
            exact absurd (ContainsOne_of_SubtreeHasOne (Tree.Node v l rC) p hsub) hnot
        · intro p h; exact absurd h (hasNode_Null p)

  theorem containsOne_of_prune (l nl : Tree) (h01 : Values01 l)
      (hres : prune_impl l = ok nl) (hc : ContainsOne l) : ContainsOne nl := by
    induction l generalizing nl with
    | Null => exact absurd hc (by simp [ContainsOne])
    | Node v lC rC ihl ihr =>
      rw [prune_impl.eq_def] at hres
      dsimp only at hres
      obtain ⟨keep, hkeep⟩ := has_one_ok (Tree.Node v lC rC)
      rw [hkeep] at hres
      cases keep with
      | true =>
        simp only [bind_ok, if_true] at hres
        obtain ⟨nlC, hnlC⟩ := prune_impl_ok lC
        obtain ⟨nrC, hnrC⟩ := prune_impl_ok rC
        rw [hnlC, hnrC] at hres
        simp only [bind_ok, if_true] at hres
        have hr : nl = Tree.Node v nlC nrC := by simpa using hres.symm
        subst hr
        rcases hc with hv | hl | hr1
        · exact Or.inl hv
        · exact Or.inr (Or.inl (ihl nlC h01.2.1 hnlC hl))
        · exact Or.inr (Or.inr (ihr nrC h01.2.2 hnrC hr1))
      | false =>
        simp only [bind_ok, if_false] at hres
        obtain ⟨nlC, hnlC⟩ := prune_impl_ok lC
        obtain ⟨nrC, hnrC⟩ := prune_impl_ok rC
        rw [hnlC, hnrC] at hres
        simp only [bind_ok, if_false] at hres
        have hr : nl = Tree.Null := by simpa using hres.symm
        subst hr
        exfalso
        have hno : ¬ ContainsOne (Tree.Node v lC rC) := by
          rw [← has_one_iff, hkeep]; intro heq; exact absurd heq (by simp)
        exact hno hc

  theorem subtreeHasOne_nodeAt_imp (root r : Tree) (h01 : Values01 root)
      (hres : prune_impl root = ok r) :
      ∀ p : List Dir, hasNode r p → ∀ s : Tree, nodeAt root p = some s →
        ContainsOne s → SubtreeHasOne r p := by
    induction root generalizing r with
    | Null =>
      intro p h s hs hcont
      have hr : r = Tree.Null := by
        have h : ok r = ok Tree.Null := by rw [← hres, prune_impl_null]
        simpa using h
      subst hr
      exact absurd h (hasNode_Null p)
    | Node v l rC ihl ihr =>
      rw [prune_impl.eq_def] at hres
      dsimp only at hres
      obtain ⟨keep, hkeep⟩ := has_one_ok (Tree.Node v l rC)
      rw [hkeep] at hres
      cases keep with
      | true =>
        simp only [bind_ok, if_true] at hres
        obtain ⟨nl, hnl⟩ := prune_impl_ok l
        obtain ⟨nr, hnr⟩ := prune_impl_ok rC
        rw [hnl, hnr] at hres
        simp only [bind_ok, if_true] at hres
        have hr : r = Tree.Node v nl nr := by
          simpa using hres.symm
        subst hr
        intro p h s hs hcont
        match p with
        | [] =>
          have hsval : s = Tree.Node v l rC := by
            simpa [nodeAt] using hs.symm
          subst hsval
          refine ⟨Tree.Node v nl nr, rfl, ?_⟩
          rcases hcont with hv | hinl | hinr
          · exact Or.inl hv
          · exact Or.inr (Or.inl (containsOne_of_prune l nl h01.2.1 hnl hinl))
          · exact Or.inr (Or.inr (containsOne_of_prune rC nr h01.2.2 hnr hinr))
        | Dir.L :: q =>
          exact ihl nl h01.2.1 hnl q h s hs hcont
        | Dir.R :: q =>
          exact ihr nr h01.2.2 hnr q h s hs hcont
      | false =>
        simp only [bind_ok, if_false] at hres
        obtain ⟨nl, hnl⟩ := prune_impl_ok l
        obtain ⟨nr, hnr⟩ := prune_impl_ok rC
        rw [hnl, hnr] at hres
        simp only [bind_ok, if_false] at hres
        have hr : r = Tree.Null := by
          simpa using hres.symm
        subst hr
        intro p h s hs hcont
        exact absurd h (hasNode_Null p)

  theorem subtreeHasOne_of_prune (root r : Tree) (h01 : Values01 root)
      (hres : prune_impl root = ok r) :
      ∀ p : List Dir, hasNode r p → SubtreeHasOne r p := by
    intro p h
    obtain ⟨hiff, _⟩ := prune_impl_char root r h01 hres
    obtain ⟨_, hsub⟩ := (hiff p).mp h
    obtain ⟨s, hs, hsone⟩ := hsub
    exact subtreeHasOne_nodeAt_imp root r h01 hres p h s hs hsone

  end SpecDev

  /-- Whenever prune_tree root returns Ok r, for every node x of r, if x has value 0 then x has at least one non-null child in r. Equivalently, every leaf of r has value 1 (unless r = Null).
    Preconditions: root is a finite binary tree with every node value equal to 0 or 1, and the number of nodes in root is between 1 and 200 inclusive. -/
  theorem spec_10 (root r : Tree)
      (h01 : Values01 root) (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 200)
      (hres : prune_tree root = ok r) :
      ∀ (p : List Dir) (v : Aeneas.Std.I64) (l rr : Tree),
        nodeAt r p = some (Tree.Node v l rr) → v.val = 0 →
          l ≠ Tree.Null ∨ rr ≠ Tree.Null := by
    intro p v l rr hnode hv0
    by_contra hcon
    push_neg at hcon
    obtain ⟨hl, hr⟩ := hcon
    subst hl
    subst hr
    -- now nodeAt r p = some (Tree.Node v Null Null)
    have hpn : hasNode r p := by
      show (nodeAt r p).isSome
      rw [hnode]; rfl
    -- the pruned tree inherits the subtree-has-one property
    have hres' : prune_impl root = ok r := hres
    obtain ⟨s, hs, hsone⟩ := SpecDev.subtreeHasOne_of_prune root r h01 hres' p hpn
    -- s must be the node at p, i.e. Tree.Node v Null Null
    have hseq : s = Tree.Node v Tree.Null Tree.Null := by
      have := hs.symm.trans hnode
      exact Option.some.injEq .. ▸ this
    subst hseq
    -- ContainsOne (Node v Null Null) = v.val = 1 ∨ False ∨ False
    rcases hsone with hv | hfalse | hfalse
    · -- v.val = 1 contradicts v.val = 0
      exact absurd hv0 (by rw [hv]; decide)
    · exact hfalse
    · exact hfalse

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
