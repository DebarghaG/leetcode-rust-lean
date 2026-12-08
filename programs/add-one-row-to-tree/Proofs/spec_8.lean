import Aegis.AddOneRow.Code.Funs

/-
Proof of `spec_8` (add-one-row-to-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.AddOneRow.add_one_row`

LeetCode problem `add-one-row-to-tree`. Each `spec_<n>` theorem states one property of the function.
-/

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

  /-- Whenever the function returns a result r, r is the tree obtained from root by the following unique transformation. If depth = 1, then r = Node(val, root, Null). If depth > 1, let S be the set of nodes of root at depth depth-1 (root depth 1; S is empty when depth-1 > height(root), where height(Null)=0 and height(Node(_,l,r))=1+max(height(l),height(r))). For every cur in S, let L and R be cur's left and right children in root. The transformation leaves every node not in S and every edge not incident from a node in S unchanged, and replaces cur's left child by Node(val, L, Null) and cur's right child by Node(val, Null, R). Thus each cur in S keeps its value and original depth, gets two new children of value val, the new left child has right child Null and left subtree L, and the new right child has left child Null and right subtree R. If S is empty, r = root.
    Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. (No upper bound on depth is assumed; depth may exceed height(root)+1.) -/
  theorem spec_1 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r) :
      r = transform root val depth.val.toNat := by
    sorry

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

  theorem i64_ofIntCore_val (x : ℤ)
      (h : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
      (Aeneas.Std.IScalar.ofIntCore x h).val = x := by
    have h1 : (-9223372036854775808 : ℤ) ≤ x := by
      have hnum1 : Aeneas.Std.IScalarTy.I64.numBits - 1 = 63 := rfl
      have := h.1; rw [hnum1] at this; norm_num at this; linarith
    have h2 : x < (9223372036854775808 : ℤ) := by
      have hnum1 : Aeneas.Std.IScalarTy.I64.numBits - 1 = 63 := rfl
      have := h.2; rw [hnum1] at this; norm_num at this; linarith
    unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val BitVec.toInt
    show (if 2 * ((x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat) < 2 ^ Aeneas.Std.IScalarTy.I64.numBits
        then ((x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat : ℤ)
        else ((x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat : ℤ) - 2 ^ Aeneas.Std.IScalarTy.I64.numBits) = x
    have hnum : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
    rw [hnum] at *
    have hlo : (0 : ℤ) ≤ x % 2 ^ 64 := by apply Int.emod_nonneg; norm_num
    have hhi : x % 2 ^ 64 < 2 ^ 64 := by apply Int.emod_lt_of_pos; norm_num
    have hcast : ((x % 2 ^ 64).toNat : ℤ) = x % 2 ^ 64 := by rw [Int.toNat_of_nonneg hlo]
    set k : ℕ := (x % 2 ^ 64).toNat with hk
    have hkint : (k : ℤ) = x % 2 ^ 64 := hcast
    split_ifs with hc
    · omega
    · omega

  theorem i64_add_one (d : Std.I64) (hd : d.val + 1 ≤ 9223372036854775807) :
      ∃ s : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64,
        (d + 1#i64 : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) = ok s ∧
          s.val = d.val + 1 := by
    have hb := Aeneas.Std.IScalar.hBounds d
    have hnum1 : Aeneas.Std.IScalarTy.I64.numBits - 1 = 63 := rfl
    have hlo : (-2 : ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ d.val + 1 := by
      have := hb.1; rw [hnum1] at this; norm_num at this ⊢; linarith
    have hhi : d.val + 1 < (2 : ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) := by
      have := hb.2; rw [hnum1] at this; norm_num at this ⊢; linarith
    refine ⟨Aeneas.Std.IScalar.ofIntCore (d.val + 1) ⟨hlo, hhi⟩, ?_, ?_⟩
    · have hbound : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (↑d + ↑(1#i64)) = true := by
        unfold Aeneas.Std.IScalar.check_bounds
        have hval1 : ((1#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)).val = 1 := by decide
        have hvald : ((↑d : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)).val = d.val := rfl
        simp only [hval1, decide_eq_true_eq]
        have := hb; rw [hnum1] at this; norm_num at this ⊢
        constructor <;> linarith
      show Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 _ = ok _
      unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
      rw [dif_pos hbound]
      rfl
    · exact i64_ofIntCore_val _ ⟨hlo, hhi⟩

  theorem clone_tree_eq (t : Tree) : clone_tree t = ok t := by
    induction t with
    | Null => show clone_tree Tree.Null = ok Tree.Null; unfold clone_tree; rfl
    | Node v l r ihl ihr =>
      show clone_tree (Tree.Node v l r) = ok (Tree.Node v l r)
      unfold clone_tree
      rw [ihl, ihr]
      simp only [bind_ok]

  theorem i64_le_max (d : Std.I64) : d.val ≤ 9223372036854775807 := by
    have hb := Aeneas.Std.IScalar.hBounds d
    have hnum1 : Aeneas.Std.IScalarTy.I64.numBits - 1 = 63 := rfl
    have h2 := hb.2; rw [hnum1] at h2; norm_num at h2
    omega

  theorem i64_val_inj (a b : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)
      (h : a.val = b.val) : a = b := by
    unfold Aeneas.Std.IScalar.val at h
    rw [BitVec.toInt_inj] at h
    cases a; cases b; simp_all

  /-- A two-step bind that terminates as `ok` must have both subcomputations terminate. -/
  theorem bind_two_ok {α β : Type} (c1 : Result α) (c2 : Result β)
      (f : α → β → Tree) (t' : Tree)
      (h : (do let a ← c1; let b ← c2; ok (f a b)) = ok t') :
      ∃ a : α, ∃ b : β, c1 = ok a ∧ c2 = ok b := by
    cases c1 with
    | ret a => cases c2 with
      | ret b => exact ⟨a, b, rfl, rfl⟩
      | vis x => simp_all
      | div => simp_all
    | vis x => simp_all
    | div => simp_all

  theorem main_lemma (t : Tree) (val depth d : Std.I64)
      (p : List Dir) (v : Std.I64) (L R : Tree)
      (hp : getPath t p = some (Tree.Node v L R))
      (hinv : d.val + p.length = depth.val - 1)
      (hdp : 1 ≤ depth.val) :
      ∀ t' : Tree, add_helper t val depth d = ok t' →
        ∃ L' : Tree, getPath t' p = some (Tree.Node v L' (Tree.Node val Tree.Null R)) := by
    induction p generalizing t d with
    | nil =>
      intro t' ht'
      simp only [getPath] at hp
      obtain rfl : t = Tree.Node v L R := Option.some.injEq _ _ ▸ hp
      simp only [List.length_nil, Nat.cast_zero, add_zero] at hinv
      have hd_le : d.val + 1 ≤ 9223372036854775807 := by
        have := i64_le_max depth
        omega
      obtain ⟨s, hs_eq, hs_val⟩ := i64_add_one d hd_le
      -- condition: s = depth
      have hcond : s = depth := by
        apply i64_val_inj
        rw [hs_val]; omega
      -- unfold add_helper on Node v L R
      rw [add_helper.eq_def] at ht'
      dsimp only at ht'
      rw [show (d + 1#i64 : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) = ok s from hs_eq] at ht'
      simp only [bind_ok] at ht'
      rw [if_pos hcond] at ht'
      simp only [clone_tree_eq, bind_ok] at ht'
      -- ht' : ok (Node v (Node val L Null) (Node val Null R)) = ok t'
      refine ⟨Tree.Node val L Tree.Null, ?_⟩
      have ht'eq : t' = Tree.Node v (Tree.Node val L Tree.Null) (Tree.Node val Tree.Null R) := by
        have h := ht'.symm
        rw [Result.ok.injEq] at h
        exact h
      rw [ht'eq]
      simp only [getPath]
    | cons dir rest ih =>
      intro t' ht'
      -- t must be a Node
      cases t with
      | Null => simp only [getPath] at hp; exact absurd hp (by simp)
      | Node v0 l0 r0 =>
        rw [add_helper.eq_def] at ht'
        dsimp only at ht'
        have hd_le : d.val + 1 ≤ 9223372036854775807 := by
          have := i64_le_max depth
          simp only [List.length_cons] at hinv
          omega
        obtain ⟨s, hs_eq, hs_val⟩ := i64_add_one d hd_le
        rw [show (d + 1#i64 : Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) = ok s from hs_eq] at ht'
        simp only [bind_ok] at ht'
        -- s.val = d.val + 1 < depth.val (since s ≠ depth)
        have hdepth_pos : 1 ≤ depth.val := by omega
        -- invariant for children: s.val + rest.length = depth.val - 1
        have hinv_s : s.val + rest.length = depth.val - 1 := by
          simp only [List.length_cons] at hinv
          rw [hs_val]; omega
        -- determine which child we recurse into
        have hpath : getPath (Tree.Node v0 l0 r0) (dir :: rest) = some (Tree.Node v L R) := hp
        cases dir with
        | left =>
          have hchild : getPath l0 rest = some (Tree.Node v L R) := by
            simpa [getPath] using hpath
          have hs_ne : s ≠ depth := by
            intro heq
            have hv : s.val = depth.val := by rw [heq]
            have hb1 := i64_le_max s
            have hb2 := i64_le_max depth
            -- s.val + rest.length = depth.val - 1, s.val = depth.val
            omega
          rw [if_neg hs_ne] at ht'
          -- the else block: do let t1 ← add_helper l0 val depth s; ...
          obtain ⟨t1, t2, hL, hR⟩ :=
            bind_two_ok (add_helper l0 val depth s) (add_helper r0 val depth s)
              (fun a b => Tree.Node v0 a b) t' ht'
          rw [hL, hR] at ht'
          simp only [bind_ok] at ht'
          -- ht' : ok (Node v0 t1 t2) = ok t'
          have ht'eq : t' = Tree.Node v0 t1 t2 := by
            have h := ht'.symm
            rw [Result.ok.injEq] at h
            exact h
          obtain ⟨L', hL'⟩ := ih l0 s hchild hinv_s t1 hL
          refine ⟨L', ?_⟩
          rw [show t' = Tree.Node v0 t1 t2 from ht'eq]
          show getPath (Tree.Node v0 t1 t2) (Dir.left :: rest) = _
          simp only [getPath]
          exact hL'
        | right =>
          have hchild : getPath r0 rest = some (Tree.Node v L R) := by
            simpa [getPath] using hpath
          have hs_ne : s ≠ depth := by
            intro heq
            have hv : s.val = depth.val := by rw [heq]
            have hb1 := i64_le_max s
            have hb2 := i64_le_max depth
            omega
          rw [if_neg hs_ne] at ht'
          obtain ⟨t1, t2, hL, hR⟩ :=
            bind_two_ok (add_helper l0 val depth s) (add_helper r0 val depth s)
              (fun a b => Tree.Node v0 a b) t' ht'
          rw [hL, hR] at ht'
          simp only [bind_ok] at ht'
          have ht'eq : t' = Tree.Node v0 t1 t2 := by
            have h := ht'.symm
            rw [Result.ok.injEq] at h
            exact h
          obtain ⟨L', hL'⟩ := ih r0 s hchild hinv_s t2 hR
          refine ⟨L', ?_⟩
          rw [show t' = Tree.Node v0 t1 t2 from ht'eq]
          show getPath (Tree.Node v0 t1 t2) (Dir.right :: rest) = _
          simp only [getPath]
          exact hL'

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
    unfold add_one_row at hr
    split_ifs at hr with h1
    · exact absurd h1 (by intro h; rw [h] at hdep; norm_num at hdep)
    · -- hr : add_helper root val depth 1#i64 = ok r
      have hinv : (1#i64).val + p.length = depth.val - 1 := by
        have hv1 : (1#i64).val = 1 := by decide
        have hlen' : (p.length : ℤ) + 1 = (depth.val.toNat : ℤ) - 1 := by
          have := hlen
          omega
        rw [hv1]; omega
      exact main_lemma root val depth 1#i64 p v L R hp hinv hdepth r hr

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
    sorry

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
