import Aegis.AddOneRow.Code.Funs

/-
Proof of `spec_7` (add-one-row-to-tree).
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

  /-- `clone_tree` preserves the tree structure. -/
  theorem clone_tree_eq (t : Tree) : clone_tree t = ok t := by
    induction t with
    | Null => simp [clone_tree]
    | Node v l r ihl ihr =>
        unfold clone_tree
        simp [ihl, ihr]

  /-- The integer value recovered from `ofIntCore` is the input itself when it
    lies in the `I64` range. -/
  theorem val_ofIntCore_I64 (x : ℤ)
      (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) :
      (IScalar.ofIntCore x h).val = x := by
    obtain ⟨hlo, hhi⟩ := h
    have key : (IScalar.ofIntCore x ⟨hlo, hhi⟩).val =
        (if 2 * ((x % 2 ^ 64).toNat) < 2 ^ 64 then ((x % 2 ^ 64).toNat : ℤ)
          else ((x % 2 ^ 64).toNat : ℤ) - (2 ^ 64 : ℤ)) := by
      unfold IScalar.ofIntCore IScalar.val BitVec.toInt
      simp only [show IScalarTy.I64.numBits = 64 from rfl]
      rfl
    rw [key]
    set m := (x % 2 ^ 64).toNat with hm
    have hxnn : (0:ℤ) ≤ x % 2^64 := Int.emod_nonneg _ (by positivity)
    have hxlt : x % 2^64 < 2^64 := Int.emod_lt_of_pos _ (by positivity)
    have hmval : (m : ℤ) = x % 2^64 := by rw [hm]; exact Int.toNat_of_nonneg hxnn
    have hlo' : -2 ^ 63 ≤ x := by
      have e : -(2:ℤ) ^ (IScalarTy.I64.numBits - 1) = -(2 ^ 63) := by
        rw [show IScalarTy.I64.numBits = 64 from rfl]
      rw [e] at hlo; exact hlo
    have hhi' : x < 2 ^ 63 := by
      have e : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 := by
        rw [show IScalarTy.I64.numBits = 64 from rfl]
      rw [e] at hhi; exact hhi
    by_cases hc : 2 * m < 2 ^ 64
    · rw [if_pos hc]
      have : (m : ℤ) = x := by rw [hmval]; omega
      rw [this]
    · rw [if_neg hc]
      have hmge : 2^63 ≤ m := by omega
      have : (m : ℤ) = x + 2^64 := by rw [hmval]; omega
      rw [this]; push_cast; ring

  /-- Adding one to a `Std.I64` whose successor stays below `2^63` succeeds
    and yields the value `c + 1`. -/
  theorem std_i64_add_one (c : Std.I64) (hc : c.val + 1 < 2 ^ 63) :
      ∃ v : IScalar IScalarTy.I64, (c + 1#i64) = ok v ∧ v.val = c.val + 1 := by
    refine ⟨IScalar.ofIntCore (c.val + 1) ⟨?_, hc⟩, ?_, ?_⟩
    · have h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ c.val := c.bv.le_toInt
      rw [show IScalarTy.I64.numBits = 64 from rfl] at h ⊢
      have h2 : -(2 ^ 63 : ℤ) ≤ c.val := by simpa using h
      omega
    · show IScalar.tryMk IScalarTy.I64 ((↑c : ℤ) + (↑(1#i64) : ℤ)) = _
      have h1 : ((↑(1#i64) : ℤ)) = 1 := rfl
      rw [h1]
      unfold IScalar.tryMk IScalar.tryMkOpt
      have hcond : IScalar.check_bounds IScalarTy.I64 ((↑c : ℤ) + 1) = true := by
        unfold IScalar.check_bounds
        show decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ (↑c : ℤ) + 1 ∧
          (↑c : ℤ) + 1 < 2 ^ (IScalarTy.I64.numBits - 1)) = true
        rw [show IScalarTy.I64.numBits = 64 from rfl, decide_eq_true_eq]
        refine ⟨?_, hc⟩
        have h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (↑c : ℤ) := c.bv.le_toInt
        rw [show IScalarTy.I64.numBits = 64 from rfl] at h
        have h2 : -(2 ^ 63 : ℤ) ≤ (↑c : ℤ) := by simpa using h
        omega
      rw [dif_pos hcond]
      rfl
    · exact val_ofIntCore_I64 (c.val + 1) ⟨by
        have h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ c.val := c.bv.le_toInt
        rw [show IScalarTy.I64.numBits = 64 from rfl] at h ⊢
        have h2 : -(2 ^ 63 : ℤ) ≤ c.val := by simpa using h
        omega, hc⟩

  /-- `add_helper` always succeeds, provided the incrementing depth counter
    never reaches the overflow boundary. -/
  theorem add_helper_ok (t : Tree) (val : Std.I64) (depth : Std.I64)
      (cur_depth : Std.I64) (hdb : depth.val < 2 ^ 63)
      (hlt : cur_depth.val < depth.val) :
      ∃ T' : Tree, add_helper t val depth cur_depth = ok T' := by
    induction t generalizing cur_depth with
    | Null => exact ⟨Tree.Null, by simp [add_helper]⟩
    | Node v l r ihl ihr =>
        obtain ⟨iv, hiv, hivval⟩ := std_i64_add_one cur_depth (by omega)
        by_cases h : iv = depth
        · obtain ⟨T1, hT1⟩ : ∃ T, clone_tree l = ok T := ⟨_, clone_tree_eq l⟩
          obtain ⟨T2, hT2⟩ : ∃ T, clone_tree r = ok T := ⟨_, clone_tree_eq r⟩
          refine ⟨Tree.Node v (Tree.Node val T1 Tree.Null)
            (Tree.Node val Tree.Null T2), ?_⟩
          show add_helper (Tree.Node v l r) val depth cur_depth
            = ok (Tree.Node v (Tree.Node val T1 Tree.Null)
                (Tree.Node val Tree.Null T2))
          unfold add_helper
          rw [hiv]
          simp only [bind_ok]
          rw [if_pos h]
          simp only [bind_ok, hT1, hT2]
        · have hvne : iv.val ≠ depth.val := fun heq => h (IScalar.val_eq_imp iv depth heq)
          have hltl : iv.val < depth.val := by rw [hivval]; omega
          have hltr : iv.val < depth.val := by rw [hivval]; omega
          obtain ⟨T1, hT1⟩ := ihl iv hltl
          obtain ⟨T2, hT2⟩ := ihr iv hltr
          refine ⟨Tree.Node v T1 T2, ?_⟩
          unfold add_helper
          rw [hiv]
          simp only [bind_ok]
          rw [if_neg h]
          simp only [bind_ok, hT1, hT2]

  /-- Key behaviour of `add_helper` along a path: if the path `p` reaches the
    node `Node v L R` in `t`, and that node sits at depth `depth - 1` (so
    `cur_depth + p.length + 1 = depth`), then following `p` in the transformed
    tree leads to a node with the same value `v`, whose left child is
    `Node val L Null` (and some right child). -/
  theorem add_helper_getPath
      (val : Std.I64) (depth : Std.I64) (hdb : depth.val < 2 ^ 63)
      (p : List Dir) (v : Std.I64) (L R : Tree)
      (t : Tree) (hp : getPath t p = some (Tree.Node v L R))
      (cur_depth : Std.I64)
      (hbd : cur_depth.val + 1 < 2 ^ 63)
      (hdepth : cur_depth.val + (p.length : ℤ) + 1 = depth.val) :
      ∃ T' : Tree, add_helper t val depth cur_depth = ok T' ∧
        ∃ R' : Tree, getPath T' p
          = some (Tree.Node v (Tree.Node val L Tree.Null) R') := by
    induction p generalizing t cur_depth with
    | nil =>
        simp only [getPath] at hp
        rw [Option.some.injEq] at hp
        subst hp
        obtain ⟨iv, hiv, hivval⟩ := std_i64_add_one cur_depth hbd
        have hcur : iv = depth := by
          have h0 : iv.val = depth.val := by
            rw [hivval]
            simp only [List.length_nil, Nat.cast_zero] at hdepth
            omega
          exact IScalar.val_eq_imp iv depth h0
        obtain ⟨TL, hTL⟩ : ∃ T, clone_tree L = ok T := ⟨_, clone_tree_eq L⟩
        obtain ⟨TR, hTR⟩ : ∃ T, clone_tree R = ok T := ⟨_, clone_tree_eq R⟩
        have hTLv : TL = L := by
          have h : (ok TL : Result Tree) = ok L := hTL.symm.trans (clone_tree_eq L)
          exact Result.ok.injEq.mp h
        have hTRv : TR = R := by
          have h : (ok TR : Result Tree) = ok R := hTR.symm.trans (clone_tree_eq R)
          exact Result.ok.injEq.mp h
        subst hTLv hTRv
        refine ⟨Tree.Node v (Tree.Node val TL Tree.Null)
          (Tree.Node val Tree.Null TR), ?_,
          Tree.Node val Tree.Null TR, ?_⟩
        · show add_helper (Tree.Node v TL TR) val depth cur_depth
            = ok (Tree.Node v (Tree.Node val TL Tree.Null)
                (Tree.Node val Tree.Null TR))
          unfold add_helper
          rw [hiv]
          simp only [bind_ok]
          rw [if_pos hcur]
          simp only [bind_ok, clone_tree_eq]
        · show getPath (Tree.Node v (Tree.Node val TL Tree.Null)
              (Tree.Node val Tree.Null TR)) [] = _
          simp only [getPath]
    | cons head rest ih =>
        match head with
        | Dir.left =>
            match t with
            | Tree.Null =>
                simp only [getPath] at hp
                exact absurd hp (by simp)
            | Tree.Node w a b =>
                simp only [getPath] at hp
                obtain ⟨iv, hiv, hivval⟩ := std_i64_add_one cur_depth hbd
                have hdepth' : iv.val + ((rest.length : ℤ) + 1) = depth.val := by
                  rw [hivval]; push_cast
                  simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hdepth
                  omega
                have hlt : iv.val < depth.val := by omega
                have hne : iv ≠ depth := fun heq => by
                  apply absurd (congrArg IScalar.val heq); omega
                have hbd' : iv.val + 1 < 2 ^ 63 := by omega
                obtain ⟨T', hT', R', hpath⟩ :=
                  ih a hp iv hbd' (by rw [hivval]; push_cast; omega)
                obtain ⟨T2, hT2⟩ := add_helper_ok b val depth iv hdb hlt
                refine ⟨Tree.Node w T' T2, ?_, R', ?_⟩
                · show add_helper (Tree.Node w a b) val depth cur_depth
                    = ok (Tree.Node w T' T2)
                  unfold add_helper
                  rw [hiv]
                  simp only [bind_ok]
                  rw [if_neg hne, hT', hT2]
                  simp only [bind_ok]
                · show getPath T' rest = _
                  exact hpath
        | Dir.right =>
            match t with
            | Tree.Null =>
                simp only [getPath] at hp
                exact absurd hp (by simp)
            | Tree.Node w a b =>
                simp only [getPath] at hp
                obtain ⟨iv, hiv, hivval⟩ := std_i64_add_one cur_depth hbd
                have hdepth' : iv.val + ((rest.length : ℤ) + 1) = depth.val := by
                  rw [hivval]; push_cast
                  simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hdepth
                  omega
                have hlt : iv.val < depth.val := by omega
                have hne : iv ≠ depth := fun heq => by
                  apply absurd (congrArg IScalar.val heq); omega
                have hbd' : iv.val + 1 < 2 ^ 63 := by omega
                obtain ⟨T', hT', R', hpath⟩ :=
                  ih b hp iv hbd' (by rw [hivval]; push_cast; omega)
                obtain ⟨T2, hT2⟩ := add_helper_ok a val depth iv hdb hlt
                refine ⟨Tree.Node w T2 T', ?_, R', ?_⟩
                · show add_helper (Tree.Node w a b) val depth cur_depth
                    = ok (Tree.Node w T2 T')
                  unfold add_helper
                  rw [hiv]
                  simp only [bind_ok]
                  rw [if_neg hne, hT2, hT']
                  simp only [bind_ok]
                · show getPath T' rest = _
                  exact hpath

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
    -- Upper and lower bounds on the signed `I64` value of `depth`.
    have hdb : depth.val < 2 ^ 63 := by
      have h : BitVec.toInt depth.bv < 2 ^ (64 - 1) := BitVec.toInt_lt
      show depth.val < 2 ^ 63
      rw [show depth.val = depth.bv.toInt from rfl]
      simpa using h
    -- `depth ≠ 1#i64` because `depth.val ≥ 2`.
    have hne1 : depth ≠ 1#i64 := by
      intro heq
      have : depth.val = (1#i64).val := by rw [heq]
      simp only [show (1#i64).val = (1 : ℤ) from rfl] at this
      omega
    -- Reduce `add_one_row` to `add_helper` since `depth ≠ 1`.
    have hrow : add_one_row root val depth = add_helper root val depth 1#i64 := by
      unfold add_one_row
      rw [if_neg hne1]
    rw [hrow] at hr
    -- Bound for the initial counter.
    have hbd : (1#i64).val + 1 < 2 ^ 63 := by
      simp only [show (1#i64).val = (1 : ℤ) from rfl]; norm_num
    -- Depth relation from the length hypothesis.
    have hdepthEq : (1#i64).val + (p.length : ℤ) + 1 = depth.val := by
      have hpos : (0 : ℤ) ≤ depth.val := by omega
      have htn : (depth.val.toNat : ℤ) = depth.val := Int.toNat_of_nonneg hpos
      have hlen' : ((p.length : ℤ) + 1) = (depth.val.toNat : ℤ) - 1 := by
        have : ((p.length + 1 : ℕ) : ℤ) = ((depth.val.toNat - 1 : ℕ) : ℤ) := by
          exact_mod_cast hlen
        push_cast [Nat.cast_sub (by omega : 1 ≤ depth.val.toNat)] at this ⊢
        linarith
      simp only [show (1#i64).val = (1 : ℤ) from rfl]
      omega
    -- Apply the key behaviour lemma.
    obtain ⟨T', hT', R', hpath⟩ :=
      add_helper_getPath val depth hdb p v L R root hp 1#i64 hbd hdepthEq
    have hTr : T' = r := Result.ok.injEq.mp (hT'.symm.trans hr)
    rw [hTr] at hpath
    exact ⟨R', hpath⟩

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
