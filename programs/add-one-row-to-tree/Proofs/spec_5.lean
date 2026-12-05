import Aegis.AddOneRow.Code.Funs

/-
Proof of `spec_5` (add-one-row-to-tree).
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

  /-! ## Structural lemmas for `add_one_row` -/

  namespace AddOneRowLemmas

  /-- The I64 value `1`. -/
  def iOne : Std.I64 := ⟨1⟩

  /-- The coercion of an `Std.I64` to `ℤ` is the two's-complement value of its
  bit-vector. -/
  theorem coe_eq_toInt (cur : Std.I64) :
      (↑↑cur : ℤ) = BitVec.toInt cur.bv := rfl

  /-- Every `Std.I64` value is at least the minimum 64-bit value. -/
  theorem cMin_le (cur : Std.I64) : (-2 : ℤ) ^ 63 ≤ (↑↑cur : ℤ) := by
    rw [coe_eq_toInt]
    have := BitVec.le_toInt cur.bv
    simpa using this

  /-- Lower bound on `cur.val.toNat` as an integer. -/
  theorem cMin_le_toNat (cur : Std.I64) :
      (-2 : ℤ) ^ 63 ≤ (cur.val.toNat : ℤ) := by
    have hpow : (-2:ℤ)^63 ≤ 0 := by norm_num
    have hnn : (0:ℤ) ≤ ((cur.val.toNat : ℕ) : ℤ) := Nat.cast_nonneg _
    omega

  /-- The I64 value `1` coerced to `ℤ`. -/
  theorem coe_one : (↑(iOne) : ℤ) = 1 := by
    unfold iOne; decide

  /-- Number of nodes of `t` at depth `k`, with root at depth `1`. -/
  def countDepth : Tree → Nat → Nat
    | Tree.Null, _ => 0
    | Tree.Node _ l r, 0 => 0
    | Tree.Node _ l r, k + 1 =>
        (if k = 0 then 1 else 0) + countDepth l k + countDepth r k

  @[simp] theorem countDepth_zero (t : Tree) : countDepth t 0 = 0 := by
    cases t <;> rfl

  @[simp] theorem countDepth_null (j : Nat) : countDepth Tree.Null j = 0 := rfl

  theorem countDepth_node_succ (a : Std.I64) (b c : Tree) (k : Nat) :
      countDepth (Tree.Node a b c) (k + 1)
        = (if k = 0 then 1 else 0) + countDepth b k + countDepth c k := rfl

  theorem cMax_eq : (Aeneas.Std.IScalar.cMax IScalarTy.I64 : ℤ) = 2 ^ 63 - 1 := by
    unfold Aeneas.Std.IScalar.cMax
    norm_num [IScalarTy.I64]
    show Aeneas.Std.IScalar.rMax IScalarTy.I64 = 9223372036854775807
    show Aeneas.Std.I64.rMax = 9223372036854775808 - 1
    rfl

  theorem cMin_eq : (Aeneas.Std.IScalar.cMin IScalarTy.I64 : ℤ) = -(2 ^ 63) := by
    unfold Aeneas.Std.IScalar.cMin
    norm_num [IScalarTy.I64]
    show Aeneas.Std.IScalar.rMin IScalarTy.I64 = -9223372036854775808
    show Aeneas.Std.I64.rMin = -9223372036854775808
    rfl

  /-- Adding one to an `Std.I64` with no overflow produces a known value. -/
  theorem add_one_eq_ok (cur : Std.I64)
      (h : (↑↑cur : ℤ) + 1 ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64) :
      cur + 1#i64 = ok ((↑↑cur + 1 : ℤ) #iscalar) := by
    show Aeneas.Std.IScalar.add cur (1#i64) = ok _
    unfold Aeneas.Std.IScalar.add
    show Aeneas.Std.IScalar.tryMk _ _ = ok _
    unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    have hcond : IScalar.check_bounds IScalarTy.I64 (↑cur + ↑1#i64) = true := by
      unfold IScalar.check_bounds
      rw [decide_eq_true_eq]
      have hb : IScalarTy.I64.numBits = 64 := rfl
      rw [hb]
      have hone : (↑(1#i64) : ℤ) = 1 := by decide
      have hpow : (2:ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
      have hlo : (-2:ℤ)^63 ≤ (↑↑cur : ℤ) + 1 := by
        have := cMin_le cur
        have hpow0 : (-2:ℤ)^63 ≤ 0 := by norm_num
        have hnn : (0:ℤ) ≤ ((cur.val.toNat : ℕ) : ℤ) := Nat.cast_nonneg _
        have heq : (↑↑cur : ℤ) = (cur.val : ℤ) := rfl
        omega
      have hhi : (↑↑cur : ℤ) + 1 ≤ (2:ℤ) ^ (64 - 1) := by
        have hc : (Aeneas.Std.IScalar.cMax IScalarTy.I64 : ℤ) = 2 ^ 63 - 1 := cMax_eq
        have hle : (↑↑cur : ℤ) + 1 ≤ (2:ℤ)^63 - 1 := by rw [← hc]; exact h
        rw [hpow]
        have h63 : (2:ℤ)^63 = 9223372036854775808 := by norm_num
        omega
      have hcmax : (Aeneas.Std.IScalar.cMax IScalarTy.I64 : ℤ) = 2 ^ 63 - 1 := cMax_eq
      have hcmin : (Aeneas.Std.IScalar.cMin IScalarTy.I64 : ℤ) = -(2 ^ 63) := cMin_eq
      have h63 : (2:ℤ)^63 = 9223372036854775808 := by norm_num
      constructor
      · omega
      · omega
    rw [dif_pos hcond]
    rfl

  /-- For a nonnegative 64-bit value `n` at most `2^63-1`, the `val` of the
  corresponding `I64` is `n` itself. -/
  theorem val_of_int (n : ℤ) (h0 : (0 : ℤ) ≤ n) (h2 : n ≤ 2 ^ 63 - 1) :
      (((n : ℤ) #iscalar : Std.I64)).val = n := by
    have hb : IScalarTy.I64.numBits = 64 := rfl
    show BitVec.toInt (((n : ℤ) #iscalar : Std.I64).bv) = n
    have hbv : (((n : ℤ) #iscalar : Std.I64).bv).toNat = (n % 2 ^ 64).toNat := by
      show BitVec.toNat ({ toFin := ⟨(n % 2 ^ IScalarTy.I64.numBits).toNat, _⟩ } : BitVec IScalarTy.I64.numBits)
        = (n % 2 ^ 64).toNat
      rw [show ({ toFin := ⟨(n % 2 ^ IScalarTy.I64.numBits).toNat, _⟩ } : BitVec IScalarTy.I64.numBits)
          = BitVec.ofFin ⟨(n % 2 ^ IScalarTy.I64.numBits).toNat, _⟩ from rfl,
        BitVec.toNat_ofFin, hb]
    have hmod : n % 2 ^ 64 = n := by
      apply Int.emod_eq_of_lt
      · linarith
      · norm_num; linarith
    have hlt : 2 * (((n : ℤ) #iscalar : Std.I64).bv).toNat < 2 ^ IScalarTy.I64.numBits := by
      rw [hbv, hb, hmod]; norm_num; omega
    rw [BitVec.toInt_eq_toNat_of_lt hlt, hbv, hmod]
    omega

  /-- The value of the result of `add_one_eq_ok` measured in `toNat`. -/
  theorem add_one_toNat (cur : Std.I64)
      (h0 : (0 : ℤ) ≤ (↑↑cur : ℤ))
      (h : (↑↑cur : ℤ) + 1 ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64) :
      (((↑↑cur + 1 : ℤ) #iscalar : Std.I64)).val.toNat = cur.val.toNat + 1 := by
    have hb : IScalarTy.I64.numBits = 64 := rfl
    set n : ℤ := (↑↑cur : ℤ) + 1 with hn
    have hn0 : (0 : ℤ) ≤ n := by rw [hn]; linarith
    have hn2 : n ≤ 2 ^ 63 - 1 := by
      rw [cMax_eq] at h; rw [hn]; linarith
    show (BitVec.toInt (((n : ℤ) #iscalar : Std.I64).bv)).toNat = cur.val.toNat + 1
    have hbv : (((n : ℤ) #iscalar : Std.I64).bv).toNat = (n % 2 ^ 64).toNat := by
      show BitVec.toNat ({ toFin := ⟨(n % 2 ^ IScalarTy.I64.numBits).toNat, _⟩ } : BitVec IScalarTy.I64.numBits)
        = (n % 2 ^ 64).toNat
      rw [show ({ toFin := ⟨(n % 2 ^ IScalarTy.I64.numBits).toNat, _⟩ } : BitVec IScalarTy.I64.numBits)
          = BitVec.ofFin ⟨(n % 2 ^ IScalarTy.I64.numBits).toNat, _⟩ from rfl,
            BitVec.toNat_ofFin, hb]
    have hmod : n % 2 ^ 64 = n := by
      apply Int.emod_eq_of_lt
      · linarith
      · norm_num; linarith
    have hlt : 2 * (((n : ℤ) #iscalar : Std.I64).bv).toNat < 2 ^ IScalarTy.I64.numBits := by
      rw [hbv, hb, hmod]; norm_num; omega
    rw [BitVec.toInt_eq_toNat_of_lt hlt, hbv, hmod]
    have hcv : cur.val.toNat = (↑↑cur : ℤ).toNat := rfl
    rw [hcv, hn]
    omega

  /-- Every `Std.I64` value is at most the maximum 64-bit value. -/
  theorem le_cMax (cur : Std.I64) :
      (↑↑cur : ℤ) ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 := by
    rw [cMax_eq]
    have hdef : (↑↑cur : ℤ) = BitVec.toInt cur.bv := rfl
    have hle := BitVec.toInt_le (x := cur.bv)
    have h63 : (2:ℤ)^(64-1) = 2^63 := by norm_num
    rw [h63] at hle
    have h63' : (2:ℤ)^63 = 9223372036854775808 := by norm_num
    omega

  theorem clone_tree_eq (t : Tree) : clone_tree t = ok t := by
    induction t with
    | Null => simp [clone_tree]
    | Node v l r ihl ihr =>
      simp only [clone_tree]
      rw [ihl, ihr]
      simp only [bind_ok]

  theorem helper_eq (val depth : Std.I64) :
      ∀ (t : Tree) (cur : Std.I64), (⟨1⟩ : Std.I64) ≤ cur → cur < depth →
        add_helper t val depth cur =
          ok (insertRowAux t val (depth.val.toNat - cur.val.toNat - 1)) := by
    intro t
    induction t with
    | Null =>
      intro cur _ _
      simp only [add_helper, insertRowAux]
    | Node v l r ihl ihr =>
      intro cur h1 h2
      have h0 : (0 : ℤ) ≤ (↑↑cur : ℤ) := by
        have h1' : (1 : ℤ) ≤ (↑↑cur : ℤ) := by
          have hle : ((iOne : Std.I64) : ℤ) ≤ (↑↑cur : ℤ) := by
            have : (iOne : Std.I64) ≤ cur := h1
            exact_mod_cast this
          rwa [coe_one] at hle
        linarith
      have hcur1 : (↑↑cur : ℤ) + 1 ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 := by
        have hcd : (↑↑depth : ℤ) ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 := le_cMax depth
        have hlt : (↑↑cur : ℤ) + 1 ≤ (↑↑depth : ℤ) := by
          have : (↑↑cur : ℤ) < (↑↑depth : ℤ) := by exact_mod_cast h2
          omega
        omega
      have hadd := add_one_eq_ok cur hcur1
      set w : Std.I64 := ((↑↑cur + 1 : ℤ) #iscalar) with hw
      unfold add_helper
      rw [hadd]
      simp only [bind_ok]
      by_cases hwd : w = depth
      · rw [if_pos hwd]
        have hwnat : w.val.toNat = cur.val.toNat + 1 := by
          rw [hw]; exact add_one_toNat cur h0 hcur1
        have hdept : depth.val.toNat = w.val.toNat := by rw [hwd]
        have harg : depth.val.toNat - cur.val.toNat - 1 = 0 := by omega
        rw [harg]
        simp only [insertRowAux, bind_ok, clone_tree_eq]
      · have hwval : w.val = cur.val + 1 := by
          rw [hw]
          have hdef : (((↑↑cur + 1 : ℤ) #iscalar : Std.I64)).val = (↑↑cur : ℤ) + 1 :=
            val_of_int ((↑↑cur : ℤ) + 1) (by linarith) (by rw [cMax_eq] at hcur1; linarith)
          rw [hdef]
        have hwlo : (⟨1⟩ : Std.I64) ≤ w := by
          have : (1 : ℤ) ≤ w.val := by rw [hwval]; omega
          exact_mod_cast this
        have hwlt : w < depth := by
          apply Aeneas.Std.IScalar.lt_imp
          have hcur_lt : (↑↑cur : ℤ) < (↑↑depth : ℤ) := by exact_mod_cast h2
          have hd : depth.val = (↑↑depth : ℤ) := rfl
          have hcv : cur.val = (↑↑cur : ℤ) := rfl
          have hne : w.val ≠ depth.val := by
            intro hcontra
            exact hwd (IScalar.val_eq_imp w depth hcontra)
          omega
        have hwl := ihl w hwlo hwlt
        have hwr := ihr w hwlo hwlt
        have hwnat : w.val.toNat = cur.val.toNat + 1 := by
          have hcv : (cur.val : ℤ) = (↑↑cur : ℤ) := rfl
          omega
        have hstrict : depth.val.toNat ≥ cur.val.toNat + 2 := by
          have hlt2 : (↑↑cur : ℤ) + 1 ≤ (↑↑depth : ℤ) := by
            have : (↑↑cur : ℤ) < (↑↑depth : ℤ) := by exact_mod_cast h2
            omega
          have hne2 : (↑↑cur : ℤ) + 1 < (↑↑depth : ℤ) := by
            rcases lt_or_eq_of_le hlt2 with h | h
            · exact h
            · exfalso
              apply hwd
              apply IScalar.val_eq_imp
              show w.val = depth.val
              rw [hwval]
              have hcv : (cur.val : ℤ) = (↑↑cur : ℤ) := rfl
              have hdv : (depth.val : ℤ) = (↑↑depth : ℤ) := rfl
              rw [hcv, hdv]; omega
          have hcv : ((cur.val.toNat : ℕ) : ℤ) = (↑↑cur : ℤ) :=
            Int.toNat_of_nonneg h0
          have hdv : ((depth.val.toNat : ℕ) : ℤ) = (↑↑depth : ℤ) :=
            Int.toNat_of_nonneg (by linarith)
          have hle : ((cur.val.toNat : ℕ) : ℤ) + 2 ≤ ((depth.val.toNat : ℕ) : ℤ) := by
            rw [hcv, hdv]; omega
          exact_mod_cast hle
        have harg : depth.val.toNat - cur.val.toNat - 1 =
            (depth.val.toNat - w.val.toNat - 1) + 1 := by
          rw [hwnat]; omega
        rw [if_neg hwd, hwl, hwr, bind_ok, bind_ok, harg, insertRowAux]

  /-- `countDepth` agrees with the specification's `numAt`. -/
  theorem numAt_eq_countDepth (t : Tree) (k : Nat) : numAt t k = countDepth t k := by
    induction k generalizing t with
    | zero =>
      cases t <;> rfl
    | succ k ih =>
      cases t with
      | Null => rfl
      | Node v l r =>
        show (levelBelow (Tree.Node v l r) k).length = countDepth (Tree.Node v l r) (k + 1)
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk
          show ([Tree.Node v l r]).length = countDepth (Tree.Node v l r) (0 + 1)
          rw [countDepth_node_succ]
          simp
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
          show (levelBelow l j ++ levelBelow r j).length
            = countDepth (Tree.Node v l r) (j + 1 + 1)
          rw [List.length_append, countDepth_node_succ]
          rw [show (levelBelow l j).length = countDepth l (j + 1) from ih l,
            show (levelBelow r j).length = countDepth r (j + 1) from ih r]
          simp

  /-- The general counting formula for `insertRowAux`. -/
  theorem countDepth_insertRowAux (val : Std.I64) :
      ∀ (m : Nat) (t : Tree) (k : Nat),
        countDepth (insertRowAux t val m) k =
          (if k ≤ m + 1 then countDepth t k
           else if k = m + 2 then 2 * countDepth t (m + 1)
           else countDepth t (k - 1)) := by
    intro m
    induction m with
    | zero =>
      intro t k
      cases t with
      | Null => simp [insertRowAux, countDepth]
      | Node v l r =>
        show countDepth (Tree.Node v (Tree.Node val l Tree.Null) (Tree.Node val Tree.Null r)) k
          = (if k ≤ 1 then countDepth (Tree.Node v l r) k
             else if k = 2 then 2 * countDepth (Tree.Node v l r) 1
             else countDepth (Tree.Node v l r) (k - 1))
        rcases k with _ | _ | j
        · rw [countDepth_zero, if_pos (by norm_num : (0:Nat) ≤ 1), countDepth_zero]
        · show countDepth (Tree.Node v (Tree.Node val l Tree.Null) (Tree.Node val Tree.Null r)) (0 + 1)
            = countDepth (Tree.Node v l r) 1
          rw [countDepth_node_succ, countDepth_node_succ]
          simp
        · -- k = j + 2
          have h1 : ¬ (j + 2 ≤ 1) := by omega
          rw [if_neg h1]
          rcases Nat.eq_zero_or_pos j with hj | hj
          · subst hj
            rw [if_pos rfl, countDepth_node_succ, countDepth_node_succ, countDepth_node_succ,
                countDepth_node_succ]
            simp
          · have h2' : j + 2 ≠ 2 := by omega
            rw [if_neg h2', show j + 2 - 1 = j + 1 from rfl]
            rw [countDepth_node_succ (a := v) (b := Tree.Node val l Tree.Null) (c := Tree.Node val Tree.Null r) (k := j + 1),
                countDepth_node_succ (a := val) (b := l) (c := Tree.Null) (k := j),
                countDepth_node_succ (a := val) (b := Tree.Null) (c := r) (k := j),
                countDepth_node_succ (a := v) (b := l) (c := r) (k := j)]
            simp only [Nat.succ_ne_zero, if_false, if_neg (show ¬ j = 0 by omega)]
            simp only [countDepth_null]
            omega
    | succ m ih =>
      intro t k
      cases t with
      | Null => simp [insertRowAux, countDepth]
      | Node v l r =>
        show countDepth (Tree.Node v (insertRowAux l val m) (insertRowAux r val m)) k
          = (if k ≤ m + 1 + 1 then countDepth (Tree.Node v l r) k
             else if k = m + 1 + 2 then 2 * countDepth (Tree.Node v l r) (m + 1 + 1)
             else countDepth (Tree.Node v l r) (k - 1))
        rcases k with _ | k
        · -- k = 0
          simp [countDepth]
        · -- k = k + 1, subtree index k
          show (if k = 0 then 1 else 0)
              + countDepth (insertRowAux l val m) k
              + countDepth (insertRowAux r val m) k
            = (if k + 1 ≤ m + 1 + 1 then countDepth (Tree.Node v l r) (k + 1)
               else if k + 1 = m + 1 + 2 then 2 * countDepth (Tree.Node v l r) (m + 1 + 1)
               else countDepth (Tree.Node v l r) (k + 1 - 1))
          rw [ih l k, ih r k]
          rcases lt_trichotomy k (m + 1) with hlt | heq | hgt
          · -- k ≤ m : all conditions resolve to the base countDepth t k, and the
            -- master node expands via countDepth_node_succ to the same expression.
            rw [if_pos (by omega : k ≤ m + 1), if_pos (by omega : k + 1 ≤ m + 1 + 1),
                if_pos (by omega : k ≤ m + 1),
                countDepth_node_succ (a := v) (b := l) (c := r) (k := k)]
          · -- k = m + 1 : master index k+1 = m+2 ≤ m+2, base countDepth t (m+1).
            subst heq
            rw [if_pos (by omega : m + 1 ≤ m + 1), if_pos (by omega : m + 1 ≤ m + 1),
                if_pos (by omega : m + 1 + 1 ≤ m + 1 + 1),
                countDepth_node_succ (a := v) (b := l) (c := r) (k := m + 1)]
          · -- k ≥ m + 2
            rcases Nat.lt_or_ge k (m + 3) with hksmall | hkbig
            · -- k = m + 2 : doubling branch.
              have hkeq : k = m + 2 := by omega
              subst hkeq
              rw [if_neg (by omega : ¬ m + 2 ≤ m + 1), if_neg (by omega : ¬ m + 2 ≤ m + 1),
                  if_pos (by omega : m + 2 = m + 2), if_pos (by omega : m + 2 = m + 2),
                  if_neg (by omega : ¬ m + 2 + 1 ≤ m + 1 + 1),
                  if_pos (by omega : m + 2 + 1 = m + 1 + 2),
                  countDepth_node_succ (a := v) (b := l) (c := r) (k := m + 1)]
              simp only [Nat.succ_ne_zero, if_false]
              ring
            · -- k ≥ m + 3 : shift branch.
              obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
              rw [if_neg (by omega : ¬ k' + 1 ≤ m + 1), if_neg (by omega : ¬ k' + 1 ≤ m + 1),
                  if_neg (by omega : ¬ k' + 1 = m + 2), if_neg (by omega : ¬ k' + 1 = m + 2),
                  if_neg (by omega : ¬ k' + 1 + 1 ≤ m + 1 + 1),
                  if_neg (by omega : ¬ k' + 1 + 1 = m + 1 + 2),
                  show k' + 1 + 1 - 1 = k' + 1 from rfl,
                  countDepth_node_succ (a := v) (b := l) (c := r) (k := k')]
              rw [if_neg (by omega : ¬ k' = 0)]
              simp only [Nat.succ_sub_one, Nat.succ_ne_zero, if_false]

  end AddOneRowLemmas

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
    by_cases hd1 : depth.val = 1
    · -- depth = 1 : result is `Node val root Null`.
      have hdepth1 : depth = (1#i64) := by
        have hval : depth.val = ((1#i64).val) := by rw [hd1]; rfl
        exact_mod_cast (IScalar.val_eq_imp depth (1#i64) hval)
      have hrw : add_one_row root val depth = ok (Tree.Node val root Tree.Null) := by
        unfold add_one_row
        rw [if_pos hdepth1, AddOneRowLemmas.clone_tree_eq, bind_ok]
      rw [hrw] at hr
      simp only [ok.injEq] at hr
      subst hr
      refine ⟨?_, ?_⟩
      · intro _
        simp only [AddOneRowLemmas.numAt_eq_countDepth]
        show AddOneRowLemmas.countDepth (Tree.Node val root Tree.Null) 1 = 1 ∧ _
        constructor
        · rw [AddOneRowLemmas.countDepth_node_succ]; simp
        · intro k hk
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
          rw [AddOneRowLemmas.countDepth_node_succ]
          rcases Nat.eq_zero_or_pos j with hj | hj
          · subst hj; simp at hk
          · rw [if_neg (by omega : ¬ j = 0)]
            simp only [AddOneRowLemmas.countDepth_null, Nat.add_zero]
            rw [show j + 1 - 1 = j from rfl]
            omega
      · intro hlt
        exact absurd hlt (by omega)
    · -- 1 < depth.val
      have hlt : 1 < depth.val := by omega
      have hd2 : 2 ≤ depth.val := by omega
      have hge2 : 2 ≤ depth.val.toNat := by
        have h0 : (0 : ℤ) ≤ depth.val := by omega
        omega
      have h1i64 : (1#i64 : Std.I64) = (⟨1⟩ : Std.I64) := by decide
      have hne : depth ≠ (1#i64) := by
        intro hcontra
        apply hd1
        have : depth.val = ((1#i64 : Std.I64)).val := by rw [hcontra]
        rw [this]; rfl
      have h1toNat : ((⟨1⟩ : Std.I64)).val.toNat = 1 := by decide
      have hrw : add_one_row root val depth =
          ok (insertRowAux root val (depth.val.toNat - 1 - 1)) := by
        unfold add_one_row
        rw [if_neg hne, h1i64]
        rw [AddOneRowLemmas.helper_eq val depth root (⟨1⟩ : Std.I64)
              (le_refl _) (by
                have hclt : ((⟨1⟩ : Std.I64) : ℤ) < (↑↑depth : ℤ) := by
                  have h1 : ((⟨1⟩ : Std.I64) : ℤ) = 1 := by decide
                  rw [h1]; exact_mod_cast hlt
                exact_mod_cast hclt)]
        congr 1
      rw [hrw] at hr
      simp only [ok.injEq] at hr
      subst hr
      set d := depth.val.toNat with hd
      refine ⟨?_, ?_⟩
      · -- depth.val = 1 is impossible here
        intro hcontra
        exact absurd hcontra hd1
      · intro _
        refine ⟨?_, ?_, ?_⟩
        · -- k < d  ⇒  numAt r k = numAt root k
          intro k hk1 hkd
          rw [AddOneRowLemmas.numAt_eq_countDepth, AddOneRowLemmas.numAt_eq_countDepth,
              AddOneRowLemmas.countDepth_insertRowAux]
          rw [if_pos (by omega : k ≤ (d - 1 - 1) + 1)]
        · -- k = d  ⇒  numAt r d = 2 * numAt root (d-1)
          rw [AddOneRowLemmas.numAt_eq_countDepth, AddOneRowLemmas.numAt_eq_countDepth,
              AddOneRowLemmas.countDepth_insertRowAux]
          rw [if_neg (by omega : ¬ d ≤ (d - 1 - 1) + 1),
              if_pos (by omega : d = (d - 1 - 1) + 2)]
          rw [show (d - 1 - 1) + 1 = d - 1 by omega]
        · -- k > d  ⇒  numAt r k = numAt root (k-1)
          intro k hkd
          rw [AddOneRowLemmas.numAt_eq_countDepth, AddOneRowLemmas.numAt_eq_countDepth,
              AddOneRowLemmas.countDepth_insertRowAux]
          rw [if_neg (by omega : ¬ k ≤ (d - 1 - 1) + 1),
              if_neg (by omega : ¬ k = (d - 1 - 1) + 2)]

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
