import Aegis.AddOneRow.Code.Funs

/-
Proof of `spec_3` (add-one-row-to-tree).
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

  namespace Aegis.AddOneRow.Aux

  theorem cMin_I64 : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2^63 := rfl

  theorem cMax_I64 : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2^63 - 1 := rfl

  theorem numBits_I64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl

  theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
    unfold Result at h
    exact Data.Coinductive.ret_inj.mp h

  theorem val_add_one (d : Std.I64) (hhi : d.val + 1 < (2:Int)^63) :
      ∃ d' : Std.I64, d + 1#i64 = ok d' ∧ d'.val = d.val + 1 := by
    have hlo : (-2:Int)^63 ≤ d.val := by
      have h := Aeneas.Std.IScalar.hBounds d
      have h1 := h.1
      rw [numBits_I64] at h1
      simpa using h1
    refine ⟨IScalar.ofInt (d.val + 1) ?_, ?_, ?_⟩
    · rw [cMin_I64, cMax_I64]
      exact ⟨by linarith, by linarith⟩
    · show d.add (1#i64) = _
      show Aeneas.Std.IScalar.tryMk _ (↑d + ↑(1#i64)) = _
      have hone : (↑(1#i64) : ℤ) = 1 := by rfl
      rw [hone]
      unfold Aeneas.Std.IScalar.tryMk
      rw [Aeneas.Std.Result.ofOption.eq_def]
      have hcb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (↑d + 1) = true := by
        unfold Aeneas.Std.IScalar.check_bounds
        rw [numBits_I64, decide_eq_true_eq]
        show (-2:ℤ)^(64-1) ≤ d.val + 1 ∧ d.val + 1 < 2^63
        norm_num
        exact ⟨by linarith, hhi⟩
      unfold Aeneas.Std.IScalar.tryMkOpt
      rw [dif_pos hcb]
    · exact Aeneas.Std.IScalar.ofInt_val_eq
        (by rw [numBits_I64]; refine ⟨?_, hhi⟩; show (-2:ℤ)^(64-1) ≤ d.val + 1; norm_num; linarith)

  end Aegis.AddOneRow.Aux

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

  -- Helper lemmas for spec_3

  theorem size_Null : size Tree.Null = 0 := rfl

  theorem size_Node (v : Std.I64) (l r : Tree) :
      size (Tree.Node v l r) = 1 + size l + size r := rfl

  theorem numAt_Null (k : Nat) : numAt Tree.Null k = 0 := by
    rcases k with _ | k <;> simp [numAt, level, levelBelow]

  theorem numAt_Node_succ (v : Std.I64) (l r : Tree) (k : Nat) :
      numAt (Tree.Node v l r) (k + 1 + 1) = numAt l (k + 1) + numAt r (k + 1) := by
    simp only [numAt, level, levelBelow, List.length_append]

theorem numAt_Node_ge_two (v : Std.I64) (l r : Tree) (D K : Nat) (h : 2 ≤ K - D) :
    numAt (Tree.Node v l r) (K - D) =
      numAt l (K - (D + 1)) + numAt r (K - (D + 1)) := by
  obtain ⟨k, hk⟩ : ∃ k, K - D = k + 1 + 1 := ⟨K - D - 2, by omega⟩
  rw [hk, numAt_Node_succ]
  congr 2 <;> omega

  theorem numAt_Node_one (v : Std.I64) (l r : Tree) :
      numAt (Tree.Node v l r) 1 = 1 := by
    simp [numAt, level, levelBelow]

  theorem clone_tree_exists (t : Tree) :
      ∃ t', clone_tree t = ok t' ∧ size t' = size t := by
    induction t with
    | Null => exact ⟨Tree.Null, by simp [clone_tree], rfl⟩
    | Node v l r ihl ihr =>
      obtain ⟨l1, hl1, hl1s⟩ := ihl
      obtain ⟨r1, hr1, hr1s⟩ := ihr
      refine ⟨Tree.Node v l1 r1, ?_, ?_⟩
      · simp [clone_tree, hl1, hr1]
      · simp only [size_Node, hl1s, hr1s]

  theorem add_helper_exists (t : Tree) (val : Std.I64) (depth : Std.I64)
      (d : Std.I64) (hd : 0 ≤ d.val ∧ d.val + 1 ≤ depth.val) :
      ∃ t', add_helper t val depth d = ok t' ∧
        size t' = size t + 2 * numAt t (depth.toNat - d.toNat) := by
    induction t generalizing d with
    | Null =>
      refine ⟨Tree.Null, ?_, ?_⟩
      · simp [add_helper]
      · simp [size_Null, numAt_Null]
    | Node v l r ihl ihr =>
      obtain ⟨i, hi, hiv⟩ := Aegis.AddOneRow.Aux.val_add_one d (by
        have hdle : depth.val ≤ (2:Int)^63 - 1 := by
          have h := Aeneas.Std.IScalar.hBounds depth
          have h1 := h.2
          rw [Aux.numBits_I64] at h1
          have hb : (2:Int)^(64-1) = 2^63 := by norm_num
          rw [hb] at h1
          omega
        omega)
      have hd1 : 0 ≤ i.val := by omega
      have hle : i.val ≤ depth.val := hiv ▸ hd.2
      rw [add_helper.eq_2, hi]
      simp only [Std.pure_bind]
      by_cases hcase : i = depth
      · -- HIT branch
        obtain ⟨cl1, hcl1, hcl1s⟩ := clone_tree_exists l
        obtain ⟨cl2, hcl2, hcl2s⟩ := clone_tree_exists r
        refine ⟨Tree.Node v (Tree.Node val cl1 Tree.Null) (Tree.Node val Tree.Null cl2), ?_, ?_⟩
        · simp only [Std.pure_bind, if_pos hcase]
          rw [hcl1, hcl2]
          simp only [Std.pure_bind]
        · -- size computation
          simp only [size_Node, size_Null, hcl1s, hcl2s]
          -- depth.toNat - d.toNat = 1 since i = depth, i.val = d.val + 1
          have hit_i : i.val = depth.val := by rw [hcase]
          have hdepth_eq : depth.val = d.val + 1 := by omega
          have hdtoNat : ((d.toNat : ℤ)) = d.val := Int.toNat_of_nonneg (by omega)
          have hdptNat : ((depth.toNat : ℤ)) = depth.val := Int.toNat_of_nonneg (by omega)
          have htoNat : depth.toNat - d.toNat = 1 := by omega
          rw [htoNat, numAt_Node_one]
          omega
      · -- RECURSE branch
        have hne : i.val ≠ depth.val := fun h => hcase (IScalar.val_eq_imp i depth h)
        have hd2 : i.val + 1 ≤ depth.val := by omega
        obtain ⟨cl1, hcl1, hcl1s⟩ := ihl i ⟨hd1, hd2⟩
        obtain ⟨cl2, hcl2, hcl2s⟩ := ihr i ⟨hd1, hd2⟩
        refine ⟨Tree.Node v cl1 cl2, ?_, ?_⟩
        · simp only [if_neg hcase, Std.pure_bind]
          rw [hcl1, hcl2]
          simp only [Std.pure_bind]
        · simp only [size_Node, hcl1s, hcl2s]
          set K := depth.toNat with hK
          set D := d.toNat with hD
          set m := K - (i.toNat) with hm
          have hivtoNat : i.toNat = D + 1 := by
            have : ((i.toNat : ℤ)) = i.val := Int.toNat_of_nonneg (by omega)
            have hdtoNat : ((D : ℤ)) = d.val := by rw [hD]; exact Int.toNat_of_nonneg (by omega)
            omega
          -- numAt l m + numAt r m where m = K - (D+1)
          have key : numAt (Tree.Node v l r) (K - D) = numAt l m + numAt r m := by
            rcases Nat.lt_or_ge K (D + 1) with hlt | hge
            · -- K - D = 0, m = 0
              have h0 : K - D = 0 := by omega
              have hm0 : m = 0 := by omega
              rw [h0, hm0]
              simp [numAt, level, levelBelow]
            · -- K - D ≥ 2
              have hKne : K ≠ D + 1 := by
                intro hK1
                apply hcase
                apply IScalar.val_eq_imp i depth
                have hivc : ((i.toNat : ℤ)) = i.val := Int.toNat_of_nonneg (by omega)
                have hdpc : ((depth.toNat : ℤ)) = depth.val := Int.toNat_of_nonneg (by omega)
                have hivn : i.toNat = D + 1 := hivtoNat
                have hKpn : depth.toNat = D + 1 := by rw [← hK]; exact hK1
                have : i.val = depth.val := by
                  have h1 : (i.toNat : ℤ) = (depth.toNat : ℤ) := by rw [hivn, hKpn]
                  rw [hivc, hdpc] at h1; exact h1
                exact this
              have hge2 : 2 ≤ K - D := by omega
              have hmK : m = K - (D + 1) := by omega
              rw [hmK]
              exact numAt_Node_ge_two v l r D K hge2
          rw [key]
          have hgoal : 1 + (size l + 2 * numAt l m) + (size r + 2 * numAt r m)
              = 1 + size l + size r + 2 * (numAt l m + numAt r m) := by ring
          linarith [hgoal]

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
    have hone : (1#i64).val = 1 := rfl
    have honeN : (1#i64).toNat = 1 := rfl
    constructor
    · intro hdep1
      -- depth = 1#i64
      have hdepth_eq : depth = 1#i64 := by
        apply IScalar.val_eq_imp
        rw [hone, hdep1]
      rw [add_one_row] at hr
      simp only [hdepth_eq, if_true] at hr
      obtain ⟨t', ht', hts⟩ := clone_tree_exists root
      rw [ht'] at hr
      -- hr : (do let t ← ok t'; ok (Node val t Null)) = ok r
      have hred : (ok (Tree.Node val t' Tree.Null) : Result Tree) = ok r := by
        rw [show (do let t ← ok t'; ok (Tree.Node val t Tree.Null))
              = ok (Tree.Node val t' Tree.Null) from Std.pure_bind _ _] at hr
        exact hr
      have hr_eq : r = Tree.Node val t' Tree.Null := by
        exact (Aegis.AddOneRow.Aux.ok_inj hred).symm
      rw [hr_eq]
      simp only [size_Node, size_Null, hts]
      omega
    · intro hdep2
      -- depth > 1, so depth ≠ 1#i64
      have hdepth_ne : depth ≠ 1#i64 := by
        intro h
        rw [h] at hdep2
        rw [hone] at hdep2
        omega
      have hge : (1:ℤ) ≤ depth.val := by omega
      rw [add_one_row] at hr
      rw [if_neg hdepth_ne] at hr
      -- add_helper root val depth 1#i64 = ok t'' with size formula
      obtain ⟨t'', htt, httsize⟩ := add_helper_exists root val depth (1#i64)
        ⟨by rw [hone]; norm_num, by rw [hone]; omega⟩
      -- htt : add_helper root val depth 1#i64 = ok t''
      rw [htt] at hr
      have hr_eq : r = t'' := by
        exact (Aegis.AddOneRow.Aux.ok_inj hr).symm
      rw [hr_eq, httsize]
      congr 2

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
