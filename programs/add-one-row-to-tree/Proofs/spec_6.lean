import Aegis.AddOneRow.Code.Funs

/-
Proof of `spec_6` (add-one-row-to-tree).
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

  -- Scalar reduction: `cd + 1#i64` reduces to `ok i₀` with value `cd.val + 1`,
  -- provided the result stays in the I64 range.
  theorem scalar_add_reduces (cd : Std.I64)
      (hlo : -2 ^ (64 - 1) ≤ (cd.val : ℤ) + 1)
      (hhi : (cd.val : ℤ) + 1 < 2 ^ (64 - 1)) :
      ∃ i₀ : IScalar IScalarTy.I64,
        (cd + 1#i64 : Result (IScalar IScalarTy.I64)) = ok i₀ ∧ (i₀.val : ℤ) = cd.val + 1 := by
    refine ⟨IScalar.ofIntCore ((cd.val : ℤ) + 1) ⟨hlo, hhi⟩, ?_, ?_⟩
    · show IScalar.tryMk IScalarTy.I64 ((cd.val : ℤ) + (1:ℤ)) = _
      unfold IScalar.tryMk IScalar.tryMkOpt
      have hb : IScalar.check_bounds IScalarTy.I64 ((cd.val : ℤ) + 1) = true := by
        simp only [IScalar.check_bounds]
        norm_num [IScalarTy.I64]
        exact ⟨hlo, hhi⟩
      simp only [hb, dif_pos, ofOption]
    · exact IScalar.ofInt_val_eq ⟨hlo, hhi⟩

  -- `clone_tree` always succeeds.
  theorem clone_tree_total (t : Tree) : ∃ s, clone_tree t = ok s := by
    induction t with
    | Null => exact ⟨Tree.Null, by simp [clone_tree]⟩
    | Node v l r ihl ihr =>
        obtain ⟨t1, hl⟩ := ihl
        obtain ⟨t2, hr⟩ := ihr
        refine ⟨Tree.Node v t1 t2, ?_⟩
        simp only [clone_tree, hl, hr, Std.pure_bind]

  /-- `valueOf` is unchanged by cloning. -/
  theorem valueOf_clone_tree_eq (t : Tree) (s : Tree) (hs : clone_tree t = ok s) :
      valueOf s = valueOf t := by
    induction t generalizing s with
    | Null =>
        have hsN : Tree.Null = s := by
          have h0 : (ok Tree.Null : Result Tree) = ok s := by
            simpa only [clone_tree] using hs
          exact ok.injEq.mp h0
        subst hsN; rfl
    | Node v l r ihl ihr =>
        obtain ⟨t1, hl⟩ := clone_tree_total l
        obtain ⟨t2, hr⟩ := clone_tree_total r
        have hsval : s = Tree.Node v t1 t2 := by
          have hcl : clone_tree (Tree.Node v l r) = ok (Tree.Node v t1 t2) := by
            simp only [clone_tree, hl, hr, Std.pure_bind]
          rw [hcl] at hs
          exact (ok.injEq.mp hs).symm
        subst hsval
        rfl

  -- `add_helper` always succeeds when the measure is nonnegative and the depth bound holds.
  theorem add_helper_total (val depth : Std.I64) (hdepth : 1 ≤ depth.val) :
      ∀ (n : Nat) (cd : Std.I64) (t : Tree),
        0 ≤ cd.val → cd.val.toNat < depth.val.toNat →
        depth.val.toNat - cd.val.toNat = n →
        ∃ s, add_helper t val depth cd = ok s := by
    intro n
    induction n with
    | zero =>
        intro cd t hpos hlt hmeas
        omega
    | succ k ih =>
        intro cd t hpos hlt hmeas
        have hdlt : (depth.val : ℤ) < 2 ^ 63 := BitVec.toInt_lt (x := depth.bv)
        cases t with
        | Null => exact ⟨Tree.Null, by simp [add_helper]⟩
        | Node v l r =>
            have hcdltZ : (cd.val : ℤ) < 2 ^ 63 := BitVec.toInt_lt (x := cd.bv)
            have hle_cd : (-2 : ℤ) ^ 63 ≤ cd.val := BitVec.le_toInt cd.bv
            have hdepthlt : (depth.val : ℤ) < 2 ^ 63 := BitVec.toInt_lt (x := depth.bv)
            have h63 : (2 : ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
            have hdepthlt' : (depth.val : ℤ) < 9223372036854775808 := by
              rw [← h63]; exact hdepthlt
            have hcdlt_depth : (cd.val : ℤ) + 1 ≤ depth.val := by
              have h1 : (cd.val : ℤ) = (cd.val.toNat : ℤ) := (Int.toNat_of_nonneg hpos).symm
              have h2 : (depth.val : ℤ) = (depth.val.toNat : ℤ) :=
                (Int.toNat_of_nonneg (by omega)).symm
              rw [h1, h2]; exact_mod_cast hlt
            have hlo : -2 ^ (64 - 1) ≤ (cd.val : ℤ) + 1 := by
              rw [h63]; norm_num; linarith
            have hhi : (cd.val : ℤ) + 1 < 2 ^ (64 - 1) := by
              rw [h63]; norm_num; linarith
            obtain ⟨i₀, hi₀, hi₀val⟩ := scalar_add_reduces cd hlo hhi
            by_cases hcase : i₀ = depth
            · have hcd_eq : cd.val + 1 = depth.val := by
                have : (i₀.val : ℤ) = depth.val := by rw [hcase]
                omega
              obtain ⟨tl, htl⟩ := clone_tree_total l
              obtain ⟨tr, htr⟩ := clone_tree_total r
              refine ⟨Tree.Node v (Tree.Node val tl Tree.Null) (Tree.Node val Tree.Null tr), ?_⟩
              simp only [add_helper]
              rw [hi₀]
              simp only [Std.pure_bind, if_pos hcase, htl, htr]
            · have hi₀nn : 0 ≤ i₀.val := by omega
              have hi₀toNat : i₀.val.toNat = cd.val.toNat + 1 := by
                have key : (i₀.val.toNat : ℤ) = (cd.val.toNat : ℤ) + 1 := by
                  have h1 : (i₀.val : ℤ) = cd.val + 1 := hi₀val
                  have h2 : (0 : ℤ) ≤ cd.val := hpos
                  have h3 : (0 : ℤ) ≤ i₀.val := hi₀nn
                  push_cast [Int.toNat_of_nonneg h3, Int.toNat_of_nonneg h2]
                  linarith
                omega
              have hi₀ne : i₀.val.toNat ≠ depth.val.toNat := by
                intro heq
                apply hcase
                have hdpos : (0 : ℤ) ≤ depth.val := by
                  have : (1 : ℤ) ≤ depth.val := hdepth
                  omega
                have hi₀eq : i₀.val = depth.val := by
                  have h1 : (i₀.val : ℤ) = (i₀.val.toNat : ℤ) :=
                    (Int.toNat_of_nonneg hi₀nn).symm
                  have h2 : (depth.val : ℤ) = (depth.val.toNat : ℤ) :=
                    (Int.toNat_of_nonneg hdpos).symm
                  rw [h1, h2, heq]
                exact IScalar.val_eq_imp i₀ depth hi₀eq
              have hi₀le : i₀.val.toNat ≤ depth.val.toNat := by
                rw [hi₀toNat]; omega
              have hi₀lt : i₀.val.toNat < depth.val.toNat := lt_of_le_of_ne hi₀le hi₀ne
              have hmeasure : depth.val.toNat - i₀.val.toNat = k := by omega
              obtain ⟨sl, hsl⟩ := ih i₀ l hi₀nn hi₀lt hmeasure
              obtain ⟨sr, hsr⟩ := ih i₀ r hi₀nn hi₀lt hmeasure
              refine ⟨Tree.Node v sl sr, ?_⟩
              simp only [add_helper]
              rw [hi₀]
              simp only [Std.pure_bind, if_neg hcase, hsl, hsr]

  /-- Core invariant for `add_helper`: every node at the inserted row's depth has value `val`.
    Here `cd` is the absolute depth of `t`'s root (as a `Std.I64` value), and `d` is the target
    row depth (as a natural number).  The row is added at absolute depth `d`, which sits at
    relative depth `d - cd + 1` inside the transformed subtree.  The measure `m = d - cd`
    decreases through the recursion. -/
  theorem add_helper_row_val (val depth : Std.I64) (d : Nat) (hd : (depth.val.toNat) = d)
      (hdepth : 1 ≤ depth.val) :
      ∀ (m : Nat) (cd : Std.I64) (t : Tree) (s : Tree),
        add_helper t val depth cd = ok s → 1 ≤ cd.val → cd.val.toNat + m = d → cd.val.toNat < d →
        ∀ x : Tree, x ∈ level s (d - cd.val.toNat + 1) →
          valueOf x = some val := by
    intro m
    induction m with
    | zero =>
        intro cd t s hsum hpos hlt x hx
        omega
    | succ k ih =>
        intro cd t s hsum hpos hlt hcdlt x hx
        have htot : ∃ s', add_helper t val depth cd = ok s' :=
          add_helper_total val depth hdepth (depth.val.toNat - cd.val.toNat) cd t
            (by omega) (by omega) (by omega)
        obtain ⟨s', hs'⟩ := htot
        have hsval : s = s' := ok.injEq.mp (hsum.symm.trans hs')
        subst hsval
        cases t with
        | Null =>
            simp only [add_helper] at hsum
            have hsN : s = Tree.Null := (ok.injEq.mp hsum).symm
            subst hsN
            have hnil : level Tree.Null (d - cd.val.toNat + 1) = [] := by
              cases d - cd.val.toNat + 1 with
              | zero => rfl
              | succ n => rfl
            rw [hnil] at hx
            exact absurd hx (List.not_mem_nil)
        | Node v l r =>
            have hcdltZ : (cd.val : ℤ) < 2 ^ 63 := BitVec.toInt_lt (x := cd.bv)
            have hle_cd : (-2 : ℤ) ^ 63 ≤ cd.val := BitVec.le_toInt cd.bv
            have h63 : (2 : ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
            have hcd_lt_depth : cd.val < depth.val := by
              have hc : (0 : ℤ) ≤ cd.val := by omega
              have hdpos : (0 : ℤ) ≤ depth.val := by omega
              have h1 : (cd.val : ℤ) = (cd.val.toNat : ℤ) := (Int.toNat_of_nonneg hc).symm
              have h2 : (depth.val : ℤ) = (depth.val.toNat : ℤ) := (Int.toNat_of_nonneg hdpos).symm
              have hlt2 : cd.val.toNat < depth.val.toNat := by
                rw [hd]; exact hcdlt
              rw [h1, h2]; exact_mod_cast hlt2
            have hdepth_lt : depth.val < 9223372036854775808 := by
              have hd63 : (depth.val : ℤ) < 2 ^ (64 - 1) := BitVec.toInt_lt (x := depth.bv)
              rw [h63] at hd63; exact hd63
            have hhi_cd : (cd.val : ℤ) < 2 ^ 63 := BitVec.toInt_lt (x := cd.bv)
            have hlo : -2 ^ (64 - 1) ≤ (cd.val : ℤ) + 1 := by
              rw [h63]; norm_num; linarith
            have hhi : (cd.val : ℤ) + 1 < 2 ^ (64 - 1) := by
              rw [h63]; norm_num; linarith
            obtain ⟨i₀, hi₀, hi₀val⟩ := scalar_add_reduces cd hlo hhi
            by_cases hcase : i₀ = depth
            · have hcd_eq : cd.val + 1 = depth.val := by
                have : (i₀.val : ℤ) = depth.val := by rw [hcase]
                omega
              have hcdt : cd.val.toNat + 1 = depth.val.toNat := by
                have hc : (0 : ℤ) ≤ cd.val := by omega
                have hdpos : (0 : ℤ) ≤ depth.val := by omega
                have h1 : (cd.val : ℤ) = (cd.val.toNat : ℤ) := (Int.toNat_of_nonneg hc).symm
                have h2 : (depth.val : ℤ) = (depth.val.toNat : ℤ) := (Int.toNat_of_nonneg hdpos).symm
                have : (cd.val.toNat : ℤ) + 1 = (depth.val.toNat : ℤ) := by rw [← h1, ← h2, hcd_eq]
                exact_mod_cast this
              have hoff : d - cd.val.toNat + 1 = 2 := by
                have h1 := hcdt
                have h2 := hlt
                have h3 : cd.val.toNat ≤ d := by omega
                omega
              obtain ⟨tl, htl⟩ := clone_tree_total l
              obtain ⟨tr, htr⟩ := clone_tree_total r
              have hsval2 : s = Tree.Node v (Tree.Node val tl Tree.Null) (Tree.Node val Tree.Null tr) := by
                simp only [add_helper] at hsum
                rw [hi₀] at hsum
                simp only [Std.pure_bind, if_pos hcase, htl, htr] at hsum
                exact ok.injEq.mp hsum.symm
              subst hsval2
              have hmem : x ∈ ([Tree.Node val tl Tree.Null, Tree.Node val Tree.Null tr] :
                  List Tree) := by
                have hle : level (Tree.Node v (Tree.Node val tl Tree.Null) (Tree.Node val Tree.Null tr)) 2
                    = [Tree.Node val tl Tree.Null, Tree.Node val Tree.Null tr] := by
                  rfl
                rw [hoff] at hx
                rwa [hle] at hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with hx | hx <;> rw [hx] <;> rfl
            · have hi₀nn : 0 ≤ i₀.val := by omega
              have hi₀toNat : i₀.val.toNat = cd.val.toNat + 1 := by
                have key : (i₀.val.toNat : ℤ) = (cd.val.toNat : ℤ) + 1 := by
                  have h1 : (i₀.val : ℤ) = cd.val + 1 := hi₀val
                  have h2 : (0 : ℤ) ≤ cd.val := by omega
                  have h3 : (0 : ℤ) ≤ i₀.val := hi₀nn
                  push_cast [Int.toNat_of_nonneg h3, Int.toNat_of_nonneg h2]
                  linarith
                omega
              have hi₀ne : i₀.val.toNat ≠ depth.val.toNat := by
                intro heq
                apply hcase
                have hdpos : (0 : ℤ) ≤ depth.val := by omega
                have hi₀eq : i₀.val = depth.val := by
                  have h1 : (i₀.val : ℤ) = (i₀.val.toNat : ℤ) := (Int.toNat_of_nonneg hi₀nn).symm
                  have h2 : (depth.val : ℤ) = (depth.val.toNat : ℤ) := (Int.toNat_of_nonneg hdpos).symm
                  rw [h1, h2, heq]
                exact IScalar.val_eq_imp i₀ depth hi₀eq
              have hi₀le : i₀.val.toNat ≤ depth.val.toNat := by rw [hi₀toNat]; omega
              have hi₀lt : i₀.val.toNat < depth.val.toNat := lt_of_le_of_ne hi₀le hi₀ne
              have hmeasure : depth.val.toNat - i₀.val.toNat = k := by omega
              obtain ⟨sl, hsl⟩ := add_helper_total val depth hdepth k i₀ l hi₀nn hi₀lt hmeasure
              obtain ⟨sr, hsr⟩ := add_helper_total val depth hdepth k i₀ r hi₀nn hi₀lt hmeasure
              have hsval3 : s = Tree.Node v sl sr := by
                simp only [add_helper] at hsum
                rw [hi₀] at hsum
                simp only [Std.pure_bind, if_neg hcase, hsl, hsr] at hsum
                exact ok.injEq.mp hsum.symm
              subst hsval3
              have hoff : d - cd.val.toNat + 1 = (d - i₀.val.toNat + 1) + 1 := by
                have h1 := hi₀toNat
                have h2 := hlt
                have h3 : cd.val.toNat ≤ d := by omega
                have h4 : i₀.val.toNat ≤ d := by omega
                omega
              rw [hoff] at hx
              have hle : level (Tree.Node v sl sr) ((d - i₀.val.toNat + 1) + 1)
                  = levelBelow sl (d - i₀.val.toNat) ++ levelBelow sr (d - i₀.val.toNat) := by
                rfl
              rw [hle, List.mem_append] at hx
              rcases hx with hx | hx
              · exact ih i₀ l sl hsl (by omega) (by omega) (by omega) x hx
              · exact ih i₀ r sr hsr (by omega) (by omega) (by omega) x hx

  theorem I64_val_inj {a b : Std.I64} (h : a.val = b.val) : a = b :=
    IScalar.val_eq_imp a b h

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
    constructor
    · -- depth = 1
      intro hd1
      have hdeep : depth = 1#i64 := by
        have hv : depth.val = (1#i64).val := by rw [hd1]; rfl
        exact I64_val_inj hv
      rw [add_one_row, if_pos hdeep] at hr
      obtain ⟨t, ht⟩ := clone_tree_total root
      rw [ht] at hr
      simp only [Std.pure_bind] at hr
      have hr_eq : r = Tree.Node val t Tree.Null := (ok.injEq.mp hr).symm
      subst hr_eq
      rfl
    · -- depth > 1
      intro hdgt
      have hd1 : depth ≠ 1#i64 := by
        intro hc
        rw [hc] at hdgt
        exact absurd hdgt (by decide)
      have hrow : add_helper root val depth 1#i64 = ok r := by
        rw [add_one_row, if_neg hd1] at hr
        exact hr
      have hval_lo' : (1#i64).val = 1 := rfl
      have hval_hi' : (1#i64).val.toNat = 1 := rfl
      have hd1' : 1 ≤ depth.val.toNat := by omega
      have hlt2 : 1 < depth.val.toNat := by omega
      have hmeq : (1#i64).val.toNat + (depth.val.toNat - 1) = depth.val.toNat := by omega
      have hcdlt2 : (1#i64).val.toNat < depth.val.toNat := by omega
      have H := add_helper_row_val val depth depth.val.toNat rfl hdepth
        (depth.val.toNat - 1) (1#i64) root r hrow (by simp)
        hmeq hcdlt2
      have hidx : depth.val.toNat - (1#i64).val.toNat + 1 = depth.val.toNat := by omega
      rw [hidx] at H
      exact H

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
