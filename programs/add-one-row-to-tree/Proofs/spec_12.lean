import Aegis.AddOneRow.Code.Funs

/-
Proof of `spec_12` (add-one-row-to-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.AddOneRow.add_one_row`

LeetCode problem `add-one-row-to-tree`. Each `spec_<n>` theorem states one property of the function.
-/

set_option linter.deprecated false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
  open Aegis.AddOneRow

  namespace AegisSpec.AddOneRow

  inductive Dir where

  | left : Dir

  | right : Dir
  deriving DecidableEq, Repr

  def getPath : Tree → List Dir → Option Tree
    | t, [] => some t
    | Tree.Null, _ :: _ => none
    | Tree.Node _ l _, Dir.left :: rest => getPath l rest
    | Tree.Node _ _ r, Dir.right :: rest => getPath r rest

  def height : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => 1 + max (height l) (height r)

  def size : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => 1 + size l + size r

  def valueOf : Tree → Option Std.I64
    | Tree.Null => none
    | Tree.Node v _ _ => some v

  def valuesOf : Tree → List ℤ
    | Tree.Null => []
    | Tree.Node v l r => v.val :: (valuesOf l ++ valuesOf r)

  def levelBelow : Tree → Nat → List Tree
    | Tree.Null, _ => []
    | Tree.Node v l r, 0 => [Tree.Node v l r]
    | Tree.Node _ l r, k + 1 => levelBelow l k ++ levelBelow r k

  def level (t : Tree) (k : Nat) : List Tree :=
    match k with
    | 0 => []
    | k + 1 => levelBelow t k

  def numAt (t : Tree) (k : Nat) : Nat := (level t k).length

  def nodeCount (t : Tree) (v : ℤ) : Nat := (valuesOf t).count v

  def ValuesInRange (lo hi : ℤ) : Tree → Prop
    | Tree.Null => True
    | Tree.Node v l r =>
        lo ≤ v.val ∧ v.val ≤ hi ∧ ValuesInRange lo hi l ∧ ValuesInRange lo hi r

  def insertRowAux : Tree → Std.I64 → Nat → Tree
    | Tree.Null, _, _ => Tree.Null
    | Tree.Node v l r, val, 0 =>
        Tree.Node v (Tree.Node val l Tree.Null) (Tree.Node val Tree.Null r)
    | Tree.Node v l r, val, k + 1 =>
        Tree.Node v (insertRowAux l val k) (insertRowAux r val k)

  def transform (root : Tree) (val : Std.I64) : Nat → Tree
    | 0 => root
    | 1 => Tree.Node val root Tree.Null
    | k + 2 => insertRowAux root val k

  /-- Basic facts about `levelBelow` and `numAt`. -/

  theorem levelBelow_Null_Null (j : Nat) : levelBelow Tree.Null j = [] := by
    rfl

  theorem levelBelow_Node_zero (v : Std.I64) (l r : Tree) :
      levelBelow (Tree.Node v l r) 0 = [Tree.Node v l r] := by
    rfl

  theorem levelBelow_Node_succ (v : Std.I64) (l r : Tree) (j : Nat) :
      levelBelow (Tree.Node v l r) (j + 1) =
        levelBelow l j ++ levelBelow r j := by
    rfl

  theorem numAt_Null (j : Nat) : numAt Tree.Null j = 0 := by
    show (level Tree.Null j).length = 0
    cases j <;> rfl

  theorem numAt_zero (t : Tree) : numAt t 0 = 0 := by
    simp [numAt, level]

  theorem numAt_Node_zero (v : Std.I64) (l r : Tree) :
      numAt (Tree.Node v l r) 0 = 0 := by
    simp [numAt_zero]

  theorem numAt_Node_one (v : Std.I64) (a b : Tree) :
      numAt (Tree.Node v a b) 1 = 1 := by
    show (levelBelow (Tree.Node v a b) 0).length = _
    rw [levelBelow_Node_zero]; simp

  -- The nodes at depth `d+2` of a tree rooted at `Node w a b` are the depth-`d+1` nodes of `a` and `b`.
  theorem numAt_Node_twoPlus (v : Std.I64) (a b : Tree) (d : Nat) :
      numAt (Tree.Node v a b) (d + 2) = numAt a (d + 1) + numAt b (d + 1) := by
    show (levelBelow (Tree.Node v a b) (d + 1)).length = _
    rw [levelBelow_Node_succ, List.length_append]
    rfl

  -- Helper: numAt of a Node at index `d+1` decomposes without an `if`.
  private theorem numAt_Node_succ' (v : Std.I64) (a b : Tree) (d : Nat) :
      numAt (Tree.Node v a b) (d + 1) =
        (if d = 0 then 1 else numAt a d + numAt b d) := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; rw [if_pos rfl, numAt_Node_one]
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      rw [if_neg (by simp : ¬ d'.succ = 0), show d'.succ + 1 = d' + 2 from rfl,
        numAt_Node_twoPlus]

  -- The number of nodes at depth `j` in `insertRowAux (Node v l r) val k`.
  -- New row sits at depth `k+2`; depths `≤ k+1` are unchanged, depths `> k+2` shift down by one.
  theorem numAt_insertRowAux_Node (val : Std.I64) :
      ∀ (k : Nat) (v : Std.I64) (l r : Tree) (j : Nat),
        numAt (insertRowAux (Tree.Node v l r) val k) j =
          (if j ≤ k + 1 then numAt (Tree.Node v l r) j
           else if j = k + 2 then 2 * numAt (Tree.Node v l r) (k + 1)
           else numAt (Tree.Node v l r) (j - 1)) := by
    intro k
    induction k with
    | zero =>
      intro v l r j
      match j with
      | 0 =>
        show numAt _ 0 = _
        rw [numAt_zero, if_pos (by omega : (0 : Nat) ≤ 0 + 1), numAt_zero]
      | 1 =>
        show numAt (Tree.Node v (Tree.Node val l Tree.Null) (Tree.Node val Tree.Null r)) 1 = _
        rw [numAt_Node_one, if_pos (by omega : (1 : Nat) ≤ 0 + 1), numAt_Node_one]
      | (m + 2) =>
        -- depth `m+2` of the result = depth `m+1` of each new-row child.
        show numAt (Tree.Node v (Tree.Node val l Tree.Null) (Tree.Node val Tree.Null r)) (m + 2) = _
        rw [numAt_Node_twoPlus, numAt_Node_succ', numAt_Node_succ']
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm
          simp [numAt_Node_one]
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          simp only [if_neg (by omega : ¬ m'.succ = 0)]
          rw [if_neg (by omega : ¬ m'.succ + 2 ≤ 0 + 1),
            if_neg (by omega : ¬ m'.succ + 2 = 0 + 2),
            show m'.succ + 2 - 1 = m'.succ + 1 from rfl]
          rw [show m'.succ + 1 = m' + 2 from rfl, numAt_Node_twoPlus]
          simp [numAt_Null]
    | succ k ih =>
      intro v l r j
      match j with
      | 0 =>
        show numAt _ 0 = _
        rw [numAt_zero, if_pos (by omega : (0 : Nat) ≤ k + 1 + 1), numAt_zero]
      | 1 =>
        show numAt (Tree.Node v (insertRowAux l val k) (insertRowAux r val k)) 1 = _
        rw [numAt_Node_one, if_pos (by omega : (1 : Nat) ≤ k + 1 + 1), numAt_Node_one]
      | (m + 2) =>
        -- depth `m+2` of the result = depth `m+1` of each subtree `insertRowAux _ val k`.
        show numAt (Tree.Node v (insertRowAux l val k) (insertRowAux r val k)) (m + 2) = _
        rw [numAt_Node_twoPlus]
        -- formula for a subtree at index `m+1`
        have hsub : ∀ s : Tree, numAt (insertRowAux s val k) (m + 1) =
            (if m + 1 ≤ k + 1 then numAt s (m + 1)
             else if m + 1 = k + 2 then 2 * numAt s (k + 1)
             else numAt s m) := by
          intro s
          cases s with
          | Null =>
            show numAt Tree.Null (m + 1) = _
            simp [numAt_Null]
          | Node vs ls rs =>
            rw [ih vs ls rs (m + 1), show m + 1 - 1 = m from rfl]
        rw [hsub l, hsub r]
        -- three regimes for the parent index `m+2`
        rcases lt_trichotomy (m + 2) (k + 3) with hlt | heq | hgt
        · -- m + 2 ≤ k + 2 : unchanged region for both parent and subtrees
          rw [if_pos (by omega : m + 2 ≤ k + 1 + 1), if_pos (by omega : m + 1 ≤ k + 1),
            if_pos (by omega : m + 1 ≤ k + 1)]
          -- goal: numAt l (m+1) + numAt r (m+1) = numAt (Node v l r) (m+2)
          rw [numAt_Node_twoPlus]
        · -- m + 2 = k + 3 : the new row
          rw [if_neg (by omega : ¬ m + 2 ≤ k + 1 + 1), if_pos (by omega : m + 2 = k + 3),
            if_neg (by omega : ¬ m + 1 ≤ k + 1), if_pos (by omega : m + 1 = k + 2),
            if_neg (by omega : ¬ m + 1 ≤ k + 1), if_pos (by omega : m + 1 = k + 2)]
          -- goal: 2 * numAt l (k+1) + 2 * numAt r (k+1) = 2 * numAt (Node v l r) (k+1+1)
          rw [show k + 1 + 1 = k + 2 from rfl, numAt_Node_twoPlus, mul_add]
        · -- m + 2 > k + 3 : deep region, shift down by one
          rw [if_neg (by omega : ¬ m + 2 ≤ k + 1 + 1), if_neg (by omega : ¬ m + 2 = k + 3),
            if_neg (by omega : ¬ m + 1 ≤ k + 1), if_neg (by omega : ¬ m + 1 = k + 2),
            if_neg (by omega : ¬ m + 1 ≤ k + 1), if_neg (by omega : ¬ m + 1 = k + 2),
            show m + 2 - 1 = m + 1 from rfl]
          -- goal: numAt l m + numAt r m = numAt (Node v l r) (m+1)
          rcases Nat.eq_zero_or_pos m with hm0 | hm0
          · subst hm0
            exact absurd hgt (by omega)
          · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
            rw [show m' + 1 + 1 = m' + 2 from rfl, numAt_Node_twoPlus]

  /-- Lifting the monad-lifted addition `cd + 1#i64` in the Result monad: it is `ok`
of the I64 value `cd.val + 1`, provided that value is in range. -/
  theorem add_one_spec (cd : Std.I64)
      (h : cd.val + 1 ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64) :
      ∃ v : Std.I64, (cd + 1#i64 : Result Std.I64) = Result.ok v ∧ v.val = cd.val + 1 := by
    have hb := cd.hBounds
    have hnum : IScalarTy.I64.numBits = 64 := by simp [IScalarTy.numBits]
    rw [hnum] at hb
    have h2 : (2:ℤ)^(64-1) = 9223372036854775808 := by norm_num
    have hlo : (-9223372036854775808 : ℤ) ≤ cd.val := by
      rw [h2] at hb; omega
    have hhi : cd.val + 1 ≤ 9223372036854775807 := by
      rw [Aeneas.Std.IScalar.cMax_I64_eq] at h; exact h
    refine ⟨Std.I64.ofIntCore (cd.val + 1) ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hnum, h2]; omega
    · rw [hnum, h2]; omega
    · have hval1 : ((1#i64 : Std.I64)).val = 1 := by
        exact IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 1 (by decide))
      have hadd : (↑cd + ↑(1#i64) : ℤ) = cd.val + 1 := by rw [hval1]
      show (IScalar.tryMk IScalarTy.I64 (↑cd + ↑(1#i64))) = Result.ok _
      rw [show (↑cd + ↑(1#i64) : ℤ) = cd.val + 1 from hadd]
      have hbnd : IScalar.check_bounds IScalarTy.I64 (cd.val + 1) = true := by
        rw [IScalar.check_bounds, decide_eq_true_eq, hnum, h2]
        constructor <;> omega
      simp only [IScalar.tryMk, IScalar.tryMkOpt, hbnd, dite_eq_left, Result.ofOption]
      rfl
    · exact I64.ofInt_val_eq _

  /-- Cloning a tree is the identity on the underlying tree. -/
  theorem clone_tree_eq (t : Tree) : clone_tree t = Result.ok t := by
    induction t with
    | Null => simp [clone_tree]
    | Node v l r ihl ihr => simp [clone_tree, ihl, ihr]

  /-- The recursive helper `add_helper` computes `insertRowAux` with the right depth offset. -/
  theorem add_helper_eq (val : Std.I64) (D : Std.I64) :
      ∀ (n : Nat) (cd : Std.I64) (t : Tree), (cd.val : ℤ) + 1 ≤ D.val →
        D.val - cd.val - 1 = (n : ℤ) →
        add_helper t val D cd = Result.ok (insertRowAux t val n) := by
    intro n
    induction n with
    | zero =>
      intro cd t hD hdist
      cases t with
      | Null => simp [add_helper, insertRowAux]
      | Node v l r =>
        have hcd : cd.val + 1 = D.val := by omega
        have hDmax : D.val ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 := by
          have hD := D.hBounds
          have hnum : IScalarTy.I64.numBits = 64 := by simp [IScalarTy.numBits]
          rw [hnum] at hD
          have h2 : (2:ℤ)^(64-1) = 9223372036854775808 := by norm_num
          rw [h2] at hD
          rw [Aeneas.Std.IScalar.cMax_I64_eq]; omega
        have hcmax : cd.val + 1 ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 := by omega
        obtain ⟨i0, hi0, hi0val⟩ := add_one_spec cd hcmax
        simp only [add_helper]
        rw [hi0]
        have hiD : i0 = D := by
          apply IScalar.val_eq_imp; rw [hi0val]; omega
        simp only [bind_ok]
        rw [if_pos hiD]
        simp only [bind_ok, clone_tree_eq]
        simp [insertRowAux]
    | succ n ih =>
      intro cd t hD hdist
      have hcmax : cd.val + 1 ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 := by
        have hD := D.hBounds
        have hnum : IScalarTy.I64.numBits = 64 := by simp [IScalarTy.numBits]
        rw [hnum] at hD
        have h2 : (2:ℤ)^(64-1) = 9223372036854775808 := by norm_num
        rw [h2] at hD
        have hDmax : D.val ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 := by
          rw [Aeneas.Std.IScalar.cMax_I64_eq]; omega
        omega
      obtain ⟨i0, hi0, hi0val⟩ := add_one_spec cd hcmax
      cases t with
      | Null =>
        simp only [add_helper]
        simp [insertRowAux]
      | Node v l r =>
        simp only [add_helper]
        rw [hi0]
        have hiD : ¬ (i0 = D) := by
          intro heq
          have hv : i0.val = D.val := by rw [heq]
          rw [hi0val] at hv
          omega
        simp only [bind_ok]
        rw [if_neg hiD]
        have hi0max : i0.val + 1 ≤ D.val := by rw [hi0val]; omega
        have hi0dist : D.val - i0.val - 1 = (n : ℤ) := by rw [hi0val]; omega
        rw [ih i0 l hi0max hi0dist, ih i0 r hi0max hi0dist]
        simp [insertRowAux]

  /-- Every node at the new-row depth `k+2` of `insertRowAux t val k` has value `val`. -/
  theorem valueOf_levelBelow_insertRowAux (val : Std.I64) :
      ∀ (k : Nat) (t : Tree) (u : Tree),
        u ∈ levelBelow (insertRowAux t val k) (k + 1) → valueOf u = some val := by
    intro k
    induction k with
    | zero =>
      intro t u hu
      cases t with
      | Null => simp [insertRowAux, levelBelow] at hu
      | Node v l r =>
        -- insertRowAux (Node v l r) val 0 = Node v (Node val l Null) (Node val Null r)
        -- at depth 2 (level index 1) we get exactly the two new children, both with value val
        have hset : levelBelow (insertRowAux (Tree.Node v l r) val 0) (0 + 1) =
            [Tree.Node val l Tree.Null, Tree.Node val Tree.Null r] := by
          show levelBelow (Tree.Node v (Tree.Node val l Tree.Null) (Tree.Node val Tree.Null r)) 1 = _
          rw [show (1 : Nat) = 0 + 1 from rfl, levelBelow_Node_succ,
            levelBelow_Node_zero, levelBelow_Node_zero]
          rfl
        rw [hset] at hu
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
        rcases hu with hu | hu <;> (subst hu; rfl)
    | succ k ih =>
      intro t u hu
      cases t with
      | Null => simp [insertRowAux, levelBelow] at hu
      | Node v l r =>
        simp only [insertRowAux, levelBelow_Node_succ, List.mem_append] at hu
        rcases hu with hu | hu
        · exact ih l u hu
        · exact ih r u hu

  /-- Whenever the function returns a result r, r is the tree obtained from root by the following unique transformation. If depth = 1, then r = Node(val, root, Null). If depth > 1, let S be the set of nodes of root at depth depth-1 (root depth 1; S is empty when depth-1 > height(root), where height(Null)=0 and height(Node(_,l,r))=1+max(height(l),height(r))). For every cur in S, let L and R be cur's left and right children in root. The transformation leaves every node not in S and every edge not incident from a node in S unchanged, and replaces cur's left child by Node(val, L, Null) and cur's right child by Node(val, Null, R). Thus each cur in S keeps its value and original depth, gets two new children of value val, the new left child has right child Null and left subtree L, and the new right child has left child Null and right subtree R. If S is empty, r = root.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. (No upper bound on depth is assumed; depth may exceed height(root)+1.) -/
  theorem spec_1 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r) :
      r = transform root val depth.val.toNat := by
    rcases eq_or_lt_of_le hdepth with h1 | h1
    · -- depth.val = 1, so depth = 1#i64
      have hdepth1 : depth.val = 1 := h1.symm
      have hdeq : depth = 1#i64 := by
        apply IScalar.val_eq_imp
        show depth.val = (1#i64).val
        rw [hdepth1]
        exact IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 1 (by decide))
      rw [add_one_row, if_pos hdeq] at hr
      simp only [bind_ok, clone_tree_eq] at hr
      -- hr : ok (Node val root Null) = ok r
      have hr_eq : r = Tree.Node val root Tree.Null :=
        (Result.ok_injective hr).symm
      rw [hr_eq]
      have hdn : depth.val.toNat = 1 := by omega
      rw [hdn]
      rfl
    · -- depth.val > 1
      have hdepth2 : 2 ≤ depth.val := h1
      have hdeq : ¬ (depth = 1#i64) := by
        intro heq
        have hv : depth.val = (1#i64 : Std.I64).val := congrArg (fun t => t.val) heq
        rw [show ((1#i64 : Std.I64)).val = 1 from
          IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 1 (by decide))] at hv
        omega
      rw [add_one_row, if_neg hdeq] at hr
      -- add_helper root val depth 1#i64
      have hcmax : (1#i64 : Std.I64).val + 1 ≤ depth.val := by
        rw [show ((1#i64 : Std.I64)).val = 1 from
          IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 1 (by decide))]
        omega
      have hdist : depth.val - (1#i64 : Std.I64).val - 1 = (depth.val.toNat - 2 : ℕ) := by
        rw [show ((1#i64 : Std.I64)).val = 1 from
          IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 1 (by decide))]
        have : (2 : ℤ) ≤ depth.val := hdepth2
        push_cast [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ depth.val)]
        omega
      have hah := add_helper_eq val depth (depth.val.toNat - 2) (1#i64) root hcmax hdist
      rw [hah] at hr
      -- now hr : ok (insertRowAux root val (depth.val.toNat - 2)) = ok r
      have hr_eq : r = insertRowAux root val (depth.val.toNat - 2) :=
        (Result.ok_injective hr).symm
      rw [hr_eq]
      -- transform root val depth.val.toNat = insertRowAux root val (depth.val.toNat - 2)
      have hk : depth.val.toNat = (depth.val.toNat - 2) + 2 := by omega
      rw [hk]
      show insertRowAux root val (depth.val.toNat - 2) = transform root val ((depth.val.toNat - 2) + 2)
      rfl

  theorem spec_1_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r), r = transform root val depth.val.toNat) := by
    sorry

  /-- For every root, val and depth satisfying the preconditions, the function returns a result r; it does not fail, panic, or overflow.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_2 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val) :
      ∃ r : Tree, add_one_row root val depth = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val), ∃ r : Tree, add_one_row root val depth = ok r) := by
    sorry

  /-- Whenever the function returns a result r, let size(t) be the number of Node constructors in t (size(Null)=0 and size(Node(_,l,r))=1+size(l)+size(r)). If depth = 1 then size(r) = size(root)+1. If depth > 1 then size(r) = size(root) + 2*c, where c is the number of nodes of root at depth depth-1 (c=0 if depth-1 > height(root)).
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_3 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r) :
      (depth.val = 1 → size r = size root + 1) ∧
        (1 < depth.val → size r = size root + 2 * numAt root (depth.val.toNat - 1)) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r), (depth.val = 1 → size r = size root + 1) ∧
          (1 < depth.val → size r = size root + 2 * numAt root (depth.val.toNat - 1))) := by
    sorry

  /-- Whenever the function returns a result r, let H = height(root), where height(Null)=0 and height(Node(_,l,r))=1+max(height(l),height(r)). If depth = 1 or (depth > 1 and depth <= H+1), then height(r) = H+1. If depth > H+1, then height(r) = H.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_4 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r) :
      ((depth.val = 1 ∨ (1 < depth.val ∧ depth.val ≤ (height root : ℤ) + 1)) →
          height r = height root + 1) ∧
        ((height root : ℤ) + 1 < depth.val → height r = height root) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r), ((depth.val = 1 ∨ (1 < depth.val ∧ depth.val ≤ (height root : ℤ) + 1)) →
            height r = height root + 1) ∧
          ((height root : ℤ) + 1 < depth.val → height r = height root)) := by
    sorry

  /-- Whenever the function returns a result r, for a tree t let N_t(k) be the number of nodes of t at depth k (root depth 1; N_t(k)=0 for k<1 or k>height(t)). If depth = 1, then N_r(1)=1 and N_r(k)=N_root(k-1) for every integer k >= 2. If depth > 1, then N_r(k)=N_root(k) for every 1 <= k < depth, N_r(depth)=2*N_root(depth-1), and N_r(k)=N_root(k-1) for every k > depth.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_5 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r) :
      ((depth.val = 1 →
          numAt r 1 = 1 ∧ (∀ k : Nat, 2 ≤ k → numAt r k = numAt root (k - 1))) ∧
        (1 < depth.val →
          (∀ k : Nat, 1 ≤ k → k < depth.val.toNat → numAt r k = numAt root k) ∧
            numAt r depth.val.toNat = 2 * numAt root (depth.val.toNat - 1) ∧
              (∀ k : Nat, depth.val.toNat < k → numAt r k = numAt root (k - 1)))) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r), ((depth.val = 1 →
            numAt r 1 = 1 ∧ (∀ k : Nat, 2 ≤ k → numAt r k = numAt root (k - 1))) ∧
          (1 < depth.val →
            (∀ k : Nat, 1 ≤ k → k < depth.val.toNat → numAt r k = numAt root k) ∧
              numAt r depth.val.toNat = 2 * numAt root (depth.val.toNat - 1) ∧
                (∀ k : Nat, depth.val.toNat < k → numAt r k = numAt root (k - 1))))) := by
    sorry

  /-- Whenever the function returns a result r, the following holds. If depth = 1, the root of r has value val. If depth > 1, every node of r at depth depth (root depth 1) has value val; if there are no such nodes this is vacuous.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_6 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r) :
      (depth.val = 1 → valueOf r = some val) ∧
        (1 < depth.val →
          ∀ t : Tree, t ∈ level r depth.val.toNat → valueOf t = some val) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r), (depth.val = 1 → valueOf r = some val) ∧
          (1 < depth.val →
            ∀ t : Tree, t ∈ level r depth.val.toNat → valueOf t = some val)) := by
    sorry

  /-- Whenever the function returns a result r and depth > 1, for every node cur of root at depth depth-1, let L be cur's left child in root (L may be Null). Let cur' be the node of r reached from the root by the same sequence of left/right child steps as cur. Then cur' exists, has the same value as cur, and cur' has left child Node(val, L, Null). Equivalently, the new left child has value val, its left subtree is exactly L, and its right child is Null.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_7 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r)
      (hdep : 1 < depth.val)
      (p : List Dir) (v : Std.I64) (L R : Tree)
      (hp : getPath root p = some (Tree.Node v L R))
      (hlen : p.length + 1 = depth.val.toNat - 1) :
      ∃ R' : Tree, getPath r p = some (Tree.Node v (Tree.Node val L Tree.Null) R') := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r)
        (hdep : 1 < depth.val)
        (p : List Dir) (v : Std.I64) (L R : Tree)
        (hp : getPath root p = some (Tree.Node v L R))
        (hlen : p.length + 1 = depth.val.toNat - 1), ∃ R' : Tree, getPath r p = some (Tree.Node v (Tree.Node val L Tree.Null) R')) := by
    sorry

  /-- Whenever the function returns a result r and depth > 1, for every node cur of root at depth depth-1, let R be cur's right child in root (R may be Null). Let cur' be the node of r reached from the root by the same sequence of left/right child steps as cur. Then cur' exists, has the same value as cur, and cur' has right child Node(val, Null, R). Equivalently, the new right child has value val, its left child is Null, and its right subtree is exactly R.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_8 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r)
      (hdep : 1 < depth.val)
      (p : List Dir) (v : Std.I64) (L R : Tree)
      (hp : getPath root p = some (Tree.Node v L R))
      (hlen : p.length + 1 = depth.val.toNat - 1) :
      ∃ L' : Tree, getPath r p = some (Tree.Node v L' (Tree.Node val Tree.Null R)) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r)
        (hdep : 1 < depth.val)
        (p : List Dir) (v : Std.I64) (L R : Tree)
        (hp : getPath root p = some (Tree.Node v L R))
        (hlen : p.length + 1 = depth.val.toNat - 1), ∃ L' : Tree, getPath r p = some (Tree.Node v L' (Tree.Node val Tree.Null R))) := by
    sorry

  /-- Whenever the function returns a result r and depth > 2, for every node cur of root at depth k with 1 <= k <= depth-2, let cur' be the node of r reached from the root by the same sequence of left/right child steps as cur. Then cur' exists and has the same value as cur. Also, if cur has a left child cL in root, then the left child of cur' in r is the node reached by the same step sequence as cL; if cur has no left child, neither does cur'. The same holds for the right child.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_9 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r)
      (hdep : 2 < depth.val)
      (p : List Dir) (v : Std.I64) (L R : Tree)
      (hp : getPath root p = some (Tree.Node v L R))
      (hlen : p.length + 1 ≤ depth.val.toNat - 2) :
      (∃ L' R' : Tree, getPath r p = some (Tree.Node v L' R')) ∧
        getPath r (p ++ [Dir.left]) = getPath root (p ++ [Dir.left]) ∧
          getPath r (p ++ [Dir.right]) = getPath root (p ++ [Dir.right]) := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r)
        (hdep : 2 < depth.val)
        (p : List Dir) (v : Std.I64) (L R : Tree)
        (hp : getPath root p = some (Tree.Node v L R))
        (hlen : p.length + 1 ≤ depth.val.toNat - 2), (∃ L' R' : Tree, getPath r p = some (Tree.Node v L' R')) ∧
          getPath r (p ++ [Dir.left]) = getPath root (p ++ [Dir.left]) ∧
            getPath r (p ++ [Dir.right]) = getPath root (p ++ [Dir.right])) := by
    sorry

  /-- Whenever the function returns a result r, for every integer v, let count(t,v) be the number of nodes of t with stored value v. If depth = 1 then count(r,v) = count(root,v) + (1 if v = val else 0). If depth > 1 and c is the number of nodes of root at depth depth-1, then count(r,v) = count(root,v) + (2*c if v = val else 0).
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_10 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r) :
      ((depth.val = 1 →
          ∀ v : ℤ, nodeCount r v = nodeCount root v + (if v = val.val then 1 else 0)) ∧
        (1 < depth.val →
          ∀ v : ℤ,
            nodeCount r v =
              nodeCount root v +
                (if v = val.val then 2 * numAt root (depth.val.toNat - 1) else 0))) := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r), ((depth.val = 1 →
            ∀ v : ℤ, nodeCount r v = nodeCount root v + (if v = val.val then 1 else 0)) ∧
          (1 < depth.val →
            ∀ v : ℤ,
              nodeCount r v =
                nodeCount root v +
                  (if v = val.val then 2 * numAt root (depth.val.toNat - 1) else 0)))) := by
    sorry

  /-- Whenever the function returns a result r and depth > 1, for every node x of root at depth k >= depth, x appears in r at depth k+1 with the same value. More precisely, let cur be the ancestor of x at depth depth-1, and write the path from cur to x as s0,s1,...,s_{k-depth}, where each s_i is L or R. Then the path from cur to x in r is s0,s0,s1,...,s_{k-depth}: the first step goes to the new val child, the second step goes back to the original child subtree, and the remaining steps are unchanged. All parent-child links inside the original subtrees below the new row are unchanged.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_11 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r)
      (hdep : 1 < depth.val)
      (pref : List Dir) (s0 : Dir) (rest : List Dir) (x : Tree)
      (hlen : pref.length = depth.val.toNat - 2)
      (hx : getPath root (pref ++ [s0] ++ rest) = some x) :
      getPath r (pref ++ [s0, s0] ++ rest) = some x := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r)
        (hdep : 1 < depth.val)
        (pref : List Dir) (s0 : Dir) (rest : List Dir) (x : Tree)
        (hlen : pref.length = depth.val.toNat - 2)
        (hx : getPath root (pref ++ [s0] ++ rest) = some x), getPath r (pref ++ [s0, s0] ++ rest) = some x) := by
    sorry

  /-- Whenever the function returns a result r and depth > 1, let c be the number of nodes of root at depth depth-1. If c > 0, then r has exactly 2*c nodes at depth depth, all of value val; in particular r contains at least two distinct nodes with value val at depth depth.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_12 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r)
      (hdep : 1 < depth.val)
      (hpos : 0 < numAt root (depth.val.toNat - 1)) :
      numAt r depth.val.toNat = 2 * numAt root (depth.val.toNat - 1) ∧
        (∀ t : Tree, t ∈ level r depth.val.toNat → valueOf t = some val) ∧
          2 ≤ numAt r depth.val.toNat := by
    -- the result tree equals the explicit transformation
    have htr := spec_1 root val depth hroot hrange hval_lo hval_hi hdepth r hr
    -- depth.val.toNat = k + 2 with k = depth.val.toNat - 2
    set k := depth.val.toNat - 2 with hkdef
    have hk : depth.val.toNat = k + 2 := by omega
    -- root is not Null, so it is a Node
    rcases root with _ | ⟨v, l, rr⟩
    · exact absurd rfl hroot
    -- result tree r expressed via the transformation
    rw [htr, hk]
    -- now r = transform (Node v l rr) val (k+2) = insertRowAux (Node v l rr) val k
    have hrw : transform (Tree.Node v l rr) val (k + 2) =
        insertRowAux (Tree.Node v l rr) val k := rfl
    rw [hrw]
    have hfirst : numAt (insertRowAux (Tree.Node v l rr) val k) (k + 2) =
        2 * numAt (Tree.Node v l rr) (k + 1) := by
      rw [numAt_insertRowAux_Node]
      rw [if_neg (by omega : ¬ k + 2 ≤ k + 1), if_pos (by omega : k + 2 = k + 2)]
    have hsecond : ∀ t : Tree, t ∈
        level (insertRowAux (Tree.Node v l rr) val k) (k + 2) → valueOf t = some val := by
      intro t ht
      exact valueOf_levelBelow_insertRowAux val k (Tree.Node v l rr) t ht
    have hk21 : k + 2 - 1 = k + 1 := rfl
    rw [hk, hk21] at hpos
    refine ⟨?_, hsecond, ?_⟩
    · rw [hfirst, hk21]
    · rw [hfirst]; omega

  theorem spec_12_neg :
      ¬ (∀ (root : Tree) (val depth : Std.I64)
        (hroot : root ≠ Tree.Null)
        (hrange : ValuesInRange (-100) 100 root)
        (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
        (hdepth : 1 ≤ depth.val)
        (r : Tree) (hr : add_one_row root val depth = ok r)
        (hdep : 1 < depth.val)
        (hpos : 0 < numAt root (depth.val.toNat - 1)), numAt r depth.val.toNat = 2 * numAt root (depth.val.toNat - 1) ∧
          (∀ t : Tree, t ∈ level r depth.val.toNat → valueOf t = some val) ∧
            2 ≤ numAt r depth.val.toNat) := by
    sorry

  end AegisSpec.AddOneRow
