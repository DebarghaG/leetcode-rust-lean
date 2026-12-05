import Aegis.AddOneRow.Code.Funs

/-
Proof of `spec_4` (add-one-row-to-tree).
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

  /-- Round-trip value of `ofIntCore`: for an integer in the I64 range, the
    constructed scalar recovers the integer. -/
  theorem val_ofIntCore (x : ℤ) (h1 : -2^63 ≤ x) (h2 : x < 2^63) :
      (IScalar.ofIntCore (ty := IScalarTy.I64) x ⟨by simpa using h1, by simpa using h2⟩).val = x := by
    unfold IScalar.ofIntCore
    simp only [IScalar.val]
    have hnum : IScalarTy.I64.numBits = 64 := rfl
    simp only [hnum]
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat, hnum]
    by_cases hx : 0 ≤ x
    · have hmod : x % 2^64 = x := by
        have : (0:ℤ) ≤ x % 2^64 := Int.emod_nonneg x (by positivity)
        omega
      rw [hmod]
      have htn : ((x.toNat) : ℤ) = x := Int.toNat_of_nonneg hx
      rw [if_pos]
      · omega
      · nlinarith [htn]
    · have hmod : x % 2^64 = x + 2^64 := by
        have hnn : (0:ℤ) ≤ x % 2^64 := Int.emod_nonneg x (by positivity)
        have hlt : x % 2^64 < 2^64 := Int.emod_lt_of_pos x (by positivity)
        omega
      have hcast : ((x % 2^64).toNat : ℤ) = x + 2^64 := by
        rw [hmod]; exact Int.toNat_of_nonneg (by linarith)
      rw [if_neg]
      · omega
      · nlinarith [hcast]

  /-- `tryMk` on I64 with an in-bounds value produces `ok (ofIntCore ...)`. -/
  theorem tryMk_eq_ok (x : ℤ) (h1 : -2^63 ≤ x) (h2 : x < 2^63) :
      IScalar.tryMk (ty := IScalarTy.I64) x =
        ok (IScalar.ofIntCore (ty := IScalarTy.I64) x ⟨by simpa using h1, by simpa using h2⟩) := by
    unfold IScalar.tryMk IScalar.tryMkOpt
    have hb : IScalar.check_bounds IScalarTy.I64 x = true := by
      unfold IScalar.check_bounds
      simp only [show IScalarTy.I64.numBits - 1 = 63 from rfl]
      rw [decide_eq_true_eq]
      exact ⟨by simpa using h1, by simpa using h2⟩
    rw [dif_pos hb]
    rfl

  /-- The successor of an in-bounds I64 has value one more, as an integer, provided
    the result stays below `2^63`. -/
  theorem succ_val (d : Std.I64) (h1 : -2^63 ≤ d.val) (h2 : d.val + 1 < 2^63) :
      ∃ s, (d + 1#i64) = ok s ∧ s.val = d.val + 1 := by
    refine ⟨IScalar.ofIntCore (ty := IScalarTy.I64) (d.val + 1)
      ⟨by simpa using (by linarith : (-2:ℤ)^63 ≤ d.val + 1), by simpa using (by linarith : d.val + 1 < 2^63)⟩, ?_, ?_⟩
    · show IScalar.tryMk (ty := IScalarTy.I64) (↑d + ↑(1#i64)) = _
      rw [show (↑d + ↑(1#i64) : ℤ) = d.val + 1 from by
        have : (1#i64 : Std.I64).val = 1 := by decide
        simp only [IScalar.val]
        show d.val + (1#i64 : Std.I64).val = d.val + 1
        rw [this]]
      exact tryMk_eq_ok (d.val + 1) (by linarith) (by linarith)
    · exact val_ofIntCore (d.val + 1) (by linarith) (by linarith)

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

  /-- `height` is preserved under `clone_tree`. -/
  theorem height_clone_tree (t : Tree) :
      ∃ s : Tree, clone_tree t = ok s ∧ height s = height t := by
    induction t with
    | Null => exact ⟨Tree.Null, by simp only [clone_tree], rfl⟩
    | Node v l r ihl ihr =>
        obtain ⟨sl, hsl, hslh⟩ := ihl
        obtain ⟨sr, hsr, hsrh⟩ := ihr
        refine ⟨Tree.Node v sl sr, ?_, ?_⟩
        · simp [clone_tree, hsl, hsr]
        · simp only [height, hslh, hsrh]

  /-- Height behaviour of `add_helper`.  For a node at current depth `cur_depth`
    (with `1 ≤ cur_depth < depth`), if the insertion depth `depth` satisfies
    `cur_depth + 1 ≤ depth ≤ cur_depth + height t`, the row is inserted inside the
    subtree and its height grows by one; otherwise the subtree is untouched. -/
  theorem add_helper_height (val : Std.I64) (depth : Std.I64) :
      ∀ (t : Tree) (cur_depth : Std.I64),
        (1 : ℤ) ≤ cur_depth.val → cur_depth.val < depth.val →
        ∃ s : Tree, add_helper t val depth cur_depth = ok s ∧
          height s =
            if (cur_depth.val + 1 ≤ depth.val ∧ depth.val ≤ cur_depth.val + (height t))
            then height t + 1 else height t := by
    intro t
    induction t with
    | Null =>
        intro cur_depth hpos _
        refine ⟨Tree.Null, by simp only [add_helper], ?_⟩
        have hc : ¬ (cur_depth.val + 1 ≤ depth.val ∧ depth.val ≤ cur_depth.val + (height Tree.Null : ℤ)) := by
          simp only [height]; omega
        rw [if_neg hc]
    | Node v l r ihl ihr =>
        intro cur_depth hcur hlt
        have hge : (1 : ℤ) ≤ (height (Tree.Node v l r) : ℤ) := by
          simp only [height]; omega
        have htn : (height (Tree.Node v l r) : ℤ) = 1 + max (height l) (height r) := by
          simp only [height]; push_cast; ring
        have hdb : depth.val < 2^63 := by
          show depth.bv.toInt < 2^63
          have h := BitVec.toInt_lt (x := depth.bv)
          simpa using h
        -- successor value
        have hsucc := succ_val cur_depth (by linarith) (by omega)
        obtain ⟨s1, hs1, hs1v⟩ := hsucc
        have h1s : (1 : ℤ) ≤ s1.val := by rw [hs1v]; linarith
        by_cases hbase : s1 = depth
        · -- insertion happens at this node; fresh clone trees as children
          obtain ⟨cl, hcl, hclh⟩ := height_clone_tree l
          obtain ⟨cr, hcr, hcrh⟩ := height_clone_tree r
          refine ⟨Tree.Node v (Tree.Node val cl Tree.Null) (Tree.Node val Tree.Null cr), ?_, ?_⟩
          · show add_helper (Tree.Node v l r) val depth cur_depth = _
            rw [add_helper]
            simp only [hs1, hbase, bind_ok, if_pos]
            simp [hcl, hcr]
          · have hdv : depth.val = cur_depth.val + 1 := by
              rw [← hbase]; exact hs1v
            have hcond : (cur_depth.val + 1 ≤ depth.val ∧ depth.val ≤ cur_depth.val + (height (Tree.Node v l r) : ℤ)) := by
              have hh : (1 : ℤ) ≤ (height (Tree.Node v l r) : ℤ) := by simp only [height]; omega
              refine ⟨by omega, by omega⟩
            rw [if_pos hcond]
            have e1 : height (Tree.Node val cl Tree.Null) = height cl + 1 := by
              simp only [height]; omega
            have e2 : height (Tree.Node val Tree.Null cr) = height cr + 1 := by
              simp only [height]; omega
            show 1 + max (height (Tree.Node val cl Tree.Null)) (height (Tree.Node val Tree.Null cr))
              = height (Tree.Node v l r) + 1
            rw [e1, e2, hclh, hcrh, height]
            omega
        · -- recurse deeper
          have hs1ne : s1.val ≠ depth.val := fun h => hbase (IScalar.val_eq_imp s1 depth h)
          have hs1lt : s1.val < depth.val := by
            rw [hs1v]; omega
          obtain ⟨sl, hsl, hslh⟩ := ihl s1 h1s hs1lt
          obtain ⟨sr, hsr, hsrh⟩ := ihr s1 h1s hs1lt
          refine ⟨Tree.Node v sl sr, ?_, ?_⟩
          · show add_helper (Tree.Node v l r) val depth cur_depth = _
            rw [add_helper]
            simp only [hs1, hbase, bind_ok, if_neg, if_false]
            rw [hsl, hsr]; simp only [bind_ok]
          · rw [hs1v] at hslh hsrh
            show 1 + max (height sl) (height sr) = _
            rw [hslh, hsrh]
            -- child-growth conditions (as they appear in hslh/hsrh)
            by_cases hCl : (cur_depth.val + 1 + 1 ≤ depth.val ∧ depth.val ≤ cur_depth.val + 1 + (height l : ℤ))
            · rw [if_pos hCl]
              by_cases hCr : (cur_depth.val + 1 + 1 ≤ depth.val ∧ depth.val ≤ cur_depth.val + 1 + (height r : ℤ))
              · rw [if_pos hCr]
                -- both grow
                show 1 + max (height l + 1) (height r + 1) = _
                by_cases hnode : (cur_depth.val + 1 ≤ depth.val ∧ depth.val ≤ cur_depth.val + (height (Tree.Node v l r) : ℤ))
                · rw [if_pos hnode]; simp only [height]; omega
                · rw [if_neg hnode]; simp only [height]; omega
              · rw [if_neg hCr]
                -- only left grows: depth > cur_depth+1+hr ⇒ hr < hl
                have hlr : (height r : ℤ) < height l := by
                  have := hCl.2; have := hCr
                  push_cast at *
                  omega
                show 1 + max (height l + 1) (height r) = _
                by_cases hnode : (cur_depth.val + 1 ≤ depth.val ∧ depth.val ≤ cur_depth.val + (height (Tree.Node v l r) : ℤ))
                · rw [if_pos hnode]; simp only [height]; omega
                · rw [if_neg hnode]; simp only [height]; omega
            · rw [if_neg hCl]
              by_cases hCr : (cur_depth.val + 1 + 1 ≤ depth.val ∧ depth.val ≤ cur_depth.val + 1 + (height r : ℤ))
              · rw [if_pos hCr]
                -- only right grows
                have hrl : (height l : ℤ) < height r := by
                  push_cast at *
                  omega
                show 1 + max (height l) (height r + 1) = _
                by_cases hnode : (cur_depth.val + 1 ≤ depth.val ∧ depth.val ≤ cur_depth.val + (height (Tree.Node v l r) : ℤ))
                · rw [if_pos hnode]; simp only [height]; omega
                · rw [if_neg hnode]; simp only [height]; omega
              · rw [if_neg hCr]
                -- neither grows: node cannot grow either
                have hnode : ¬ (cur_depth.val + 1 ≤ depth.val ∧ depth.val ≤ cur_depth.val + (height (Tree.Node v l r) : ℤ)) := by
                  intro ⟨_, hd⟩
                  have hdepth_ne : depth.val ≠ cur_depth.val + 1 := by
                    intro h
                    apply hbase
                    have hval : depth.val = s1.val := by rw [hs1v]; exact h
                    exact IScalar.val_eq_imp s1 depth hval.symm
                  push_cast [htn] at hd
                  push_cast at hCl hCr
                  omega
                rw [if_neg hnode]
                show 1 + max (height l) (height r) = height (Tree.Node v l r)
                simp only [height]


  theorem result_ok_inj {α : Type u} {a b : α}
      (h : (ok a : Result α) = ok b) : a = b := by
    unfold Result Result.ok at h
    exact Data.Coinductive.ret_inj.mp h

  /-- Whenever the function returns a result r, let H = height(root), where height(Null)=0 and height(Node(_,l,r))=1+max(height(l),height(r)). If depth = 1 or (depth > 1 and depth <= H+1), then height(r) = H+1. If depth > H+1, then height(r) = H. Preconditions: root is not Null; every stored value of a node in root is in [-100,100]; -100000 <= val <= 100000; 1 <= depth. -/
  theorem spec_4 (root : Tree) (val depth : Std.I64)
      (hroot : root ≠ Tree.Null)
      (hrange : ValuesInRange (-100) 100 root)
      (hval_lo : -100000 ≤ val.val) (hval_hi : val.val ≤ 100000)
      (hdepth : 1 ≤ depth.val)
      (r : Tree) (hr : add_one_row root val depth = ok r) :
      ((depth.val = 1 ∨ (1 < depth.val ∧ depth.val ≤ (height root : ℤ) + 1)) →
          height r = height root + 1) ∧
        ((height root : ℤ) + 1 < depth.val → height r = height root) := by
    have hone : (1#i64 : Std.I64).val = 1 := by decide
    by_cases hd1 : depth.val = 1
    · -- depth = 1: root row insertion
      have hdepth_eq : depth = (1#i64 : Std.I64) := by
        apply IScalar.val_eq_imp depth (1#i64)
        rw [hone, hd1]
      set cl := Classical.choose (height_clone_tree root) with hcldef
      have hcl : clone_tree root = ok cl ∧ height cl = height root :=
        Classical.choose_spec (height_clone_tree root)
      have hrw : add_one_row root val depth
          = ok (Tree.Node val cl Tree.Null) := by
        unfold add_one_row
        rw [if_pos hdepth_eq, hcl.1]
        simp only [bind_ok]
      have hrval : r = Tree.Node val cl Tree.Null :=
        result_ok_inj (by rw [← hr, hrw])
      refine ⟨?_, ?_⟩
      · intro _
        rw [hrval]
        simp only [height]
        omega
      · intro hcon
        rw [hd1] at hcon
        have hnn : (0 : ℤ) ≤ (height root : ℤ) := by positivity
        omega
    · -- depth > 1: recurse via add_helper
      have hd2 : 1 < depth.val := by omega
      have hdepth_ne : depth ≠ (1#i64 : Std.I64) := by
        intro h; apply hd1; rw [h, hone]
      have hrw : add_one_row root val depth
          = add_helper root val depth (1#i64) := by
        unfold add_one_row
        rw [if_neg hdepth_ne]
      have hpos : (1 : ℤ) ≤ (1#i64 : Std.I64).val := by rw [hone]
      have hlt : (1#i64 : Std.I64).val < depth.val := by rw [hone]; omega
      obtain ⟨s, hs, hsh⟩ := add_helper_height val depth root (1#i64) hpos hlt
      rw [hrw, hs] at hr
      have hrval : r = s := result_ok_inj hr.symm
      refine ⟨?_, ?_⟩
      · intro hpre
        have hC : ((1#i64 : Std.I64).val + 1 ≤ depth.val ∧
            depth.val ≤ (1#i64).val + (height root : ℤ)) := by
          rcases hpre with h | h
          · exact absurd h hd1
          · rw [hone]; exact ⟨by omega, by omega⟩
        rw [hrval, hsh, if_pos hC]
      · intro hcon
        have hnotC : ¬ ((1#i64 : Std.I64).val + 1 ≤ depth.val ∧
            depth.val ≤ (1#i64).val + (height root : ℤ)) := by
          rw [hone]; rintro ⟨_, h2⟩; omega
        rw [hrval, hsh, if_neg hnotC]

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
