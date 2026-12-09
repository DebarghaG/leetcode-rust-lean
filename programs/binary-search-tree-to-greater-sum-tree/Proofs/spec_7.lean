import Aegis.BstToGst.Code.Funs

/-
Proof of `spec_7` (binary-search-tree-to-greater-sum-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.BstToGst.bst_to_gst`

LeetCode problem `binary-search-tree-to-greater-sum-tree`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.BstToGst

open Aegis.BstToGst

inductive Move where

  | left : Move

  | right : Move
  deriving DecidableEq, Repr

def getAt : Tree → List Move → Tree
  | t, [] => t
  | Tree.Null, _ :: _ => Tree.Null
  | Tree.Node _ l _, Move.left :: p => getAt l p
  | Tree.Node _ _ r, Move.right :: p => getAt r p

def keyAt (t : Tree) (p : List Move) : Option Int :=
  match getAt t p with
  | Tree.Null => none
  | Tree.Node v _ _ => some v.val

def nodeKeys : Tree → List Int
  | Tree.Null => []
  | Tree.Node v l r => nodeKeys l ++ v.val :: nodeKeys r

def nodeCount : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => nodeCount l + 1 + nodeCount r

def IsBST : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r =>
    (∀ w ∈ nodeKeys l, w < v.val) ∧
      (∀ w ∈ nodeKeys r, v.val < w) ∧
        IsBST l ∧ IsBST r

def Occurs (t : Tree) (v : Int) : Prop := v ∈ nodeKeys t

def IsMaxKey (t : Tree) (v : Int) : Prop := ∀ w ∈ nodeKeys t, w ≤ v

def totalSum (t : Tree) : Int := (nodeKeys t).sum

end AegisSpec.BstToGst

section -- inlined from Aegis.BstToGst.Code.BstBuild

/-!
# Equational reasoning about `build`

We define a pure counterpart `pt` to `build` (using pure integer arithmetic) and prove
`build t acc = ok (pt t ...)` under no-overflow hypotheses, then relate the key values.
-/

open Aeneas Aeneas.Std Result Aegis.BstToGst

namespace Aegis.BstToGst

/-- Sum of all keys of a tree, as an integer. -/
def zSum : Tree → Int
  | Tree.Null => 0
  | Tree.Node v l r => zSum l + v.val + zSum r

/-- Total integer value of a tree (sum of keys). -/
def totalVal : Tree → Int
  | Tree.Null => 0
  | Tree.Node v l r => totalVal l + v.val + totalVal r

/-- Coerce an integer to `I64`, wrapping on overflow. -/
def toInt64 (x : Int) : Aeneas.Std.I64 :=
  ⟨(x % 2 ^ (IScalarTy.I64.numBits)).toNat, by
    have hpos : (0:ℤ) < 2 ^ (IScalarTy.I64.numBits) := by positivity
    have h1 : (0:ℤ) ≤ x % 2 ^ (IScalarTy.I64.numBits) := Int.emod_nonneg _ (by positivity)
    have h2 : x % 2 ^ (IScalarTy.I64.numBits) < 2 ^ (IScalarTy.I64.numBits) :=
      Int.emod_lt_of_pos _ hpos
    have : ((x % 2 ^ (IScalarTy.I64.numBits)).toNat : ℤ) < 2 ^ (IScalarTy.I64.numBits) := by
      rw [Int.toNat_of_nonneg h1]; exact h2
    exact_mod_cast this⟩

theorem toInt64_val (x : Int) (h0 : 0 ≤ x)
    (hr : x < 2 ^ (IScalarTy.I64.numBits - 1)) : (toInt64 x).val = x := by
  unfold toInt64
  have hnum : (IScalarTy.I64.numBits : ℤ) = 64 := by decide
  have hpos : (0:ℤ) < 2 ^ (IScalarTy.I64.numBits) := by positivity
  have h1 : (0:ℤ) ≤ x % 2 ^ (IScalarTy.I64.numBits) := Int.emod_nonneg _ (by positivity)
  have h2 : x % 2 ^ (IScalarTy.I64.numBits) < 2 ^ (IScalarTy.I64.numBits) :=
    Int.emod_lt_of_pos _ hpos
  -- since 0 ≤ x < 2^63 < 2^numBits, x % 2^numBits = x
  have hxlt : x < 2 ^ (IScalarTy.I64.numBits) := by
    have : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) ≤ 2 ^ (IScalarTy.I64.numBits) := by
      apply pow_le_pow_right₀ (by norm_num)
      omega
    omega
  have hmod : x % 2 ^ (IScalarTy.I64.numBits) = x := Int.emod_eq_of_lt h0 hxlt
  show ((toInt64 x).bv.toInt) = x
  unfold toInt64
  set m := (x % 2 ^ (IScalarTy.I64.numBits)).toNat with hm
  have hmval : m = x.toNat := by rw [hm, hmod]
  have hnum64 : (IScalarTy.I64.numBits : ℕ) = 64 := by decide
  have hm2 : m < 2 ^ 63 := by
    rw [hmval]
    have hx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h0
    have : (x.toNat : ℤ) < 2 ^ 63 := by rw [hx]; exact hr
    exact_mod_cast this
  have hcond : 2 * m < 2 ^ (IScalarTy.I64.numBits) := by
    have heq : (2:ℕ) ^ (IScalarTy.I64.numBits) = 2 ^ 64 := by rw [hnum64]
    rw [heq]; omega
  show ((⟨m, _⟩ : BitVec (IScalarTy.I64.numBits))).toInt = x
  rw [BitVec.toInt]
  simp only [BitVec.toNat]
  rw [if_pos hcond]
  show (m : ℤ) = x
  rw [hmval, Int.toNat_of_nonneg h0]

/-- The coroutine `+` on `I64` computes `ok` of the value when the sum is in range. -/
theorem i64_add_ok (a b : Aeneas.Std.I64)
    (hl : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (a.val + b.val : ℤ))
    (hr : (a.val + b.val : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (a + b : Aeneas.Std.Result Aeneas.Std.I64) = ok (toInt64 (a.val + b.val)) := by
  show IScalar.add a b = ok (toInt64 (↑a + ↑b))
  unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos (by simp only [decide_eq_true_eq]; exact ⟨hl, hr⟩)]
  congr 1

/-- For a genuine `I64` value in range, coercing back recovers it exactly. -/
theorem toInt64_val_eq (a : Aeneas.Std.I64) (h0 : (0:ℤ) ≤ a.val)
    (hr : a.val < 2 ^ (IScalarTy.I64.numBits - 1)) : toInt64 a.val = a := by
  have hnum64 : (IScalarTy.I64.numBits : ℕ) = 64 := by decide
  -- a.val as a Nat sits below 2^63, hence below 2^numBits and the mod is a no-op.
  have hvnat : (a.val.toNat : ℤ) = a.val := Int.toNat_of_nonneg h0
  have hvlt : a.val.toNat < 2 ^ 63 := by
    have : (a.val.toNat : ℤ) < 2 ^ 63 := by rw [hvnat]; exact hr
    exact_mod_cast this
  have hmod : a.val % 2 ^ (IScalarTy.I64.numBits) = a.val :=
    Int.emod_eq_of_lt h0 (by
      have : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) ≤ 2 ^ (IScalarTy.I64.numBits) := by
        apply pow_le_pow_right₀ (by norm_num); omega
      omega)
  have hvaldef : a.val = a.bv.toInt := rfl
  have hlt64 : a.bv.toNat < 2 ^ 64 := a.bv.isLt
  -- the condition 2 * toNat < 2^64 holds, since otherwise toInt would be negative
  have hcond : 2 * a.bv.toNat < 2 ^ (IScalarTy.I64.numBits) := by
    have hcond64 : 2 * a.bv.toNat < 2 ^ 64 := by
      rcases lt_or_ge (2 * a.bv.toNat) (2 ^ 64) with h | h
      · exact h
      · exfalso
        have : a.bv.toInt = (a.bv.toNat : ℤ) - (2 ^ 64 : Nat) := by
          rw [BitVec.toInt_eq_toNat_cond]
          rw [if_neg (by omega)]
        rw [hvaldef] at hr
        omega
    rw [hnum64]; exact hcond64
  -- reduce to equality of underlying bit vectors
  apply Aeneas.Std.I64.bv_eq_imp_eq_iff.mpr
  apply BitVec.toNat_inj.mp
  -- both sides should equal a.val.toNat
  have hLHS0 : (toInt64 a.val).bv.toNat = (a.val % 2 ^ (IScalarTy.I64.numBits)).toNat := rfl
  have hLHS : (toInt64 a.val).bv.toNat = a.val.toNat := by
    rw [hLHS0, hmod]
  have hRHS : a.bv.toNat = a.val.toNat := by
    have heq : a.bv.toInt = (a.bv.toNat : ℤ) := BitVec.toInt_eq_toNat_of_lt hcond
    rw [hvaldef, heq, Int.toNat_natCast]
  rw [hLHS, hRHS]

/-- Pure structural counterpart of `build`, using pure integer arithmetic. -/
def pt : Tree → Int → Tree
  | Tree.Null, _ => Tree.Null
  | Tree.Node v l r, e =>
    Tree.Node (toInt64 (e + zSum r + v.val))
      (pt l (e + zSum r + v.val)) (pt r e)

end Aegis.BstToGst

end -- Aegis.BstToGst.Code.BstBuild

namespace AegisSpec.BstToGst
open Aegis.BstToGst

/-- Sum of keys strictly greater than `v`. -/
def sgVal (t : Tree) (v : Int) : Int :=
  ((nodeKeys t).filter (fun w => decide (v < w))).sum

def sumBetween (t : Tree) (lo hi : Int) : Int :=
  ((nodeKeys t).filter (fun w => decide (lo ≤ w ∧ w < hi))).sum

/-- The function returns a result r (it does not fail). For every finite path p of left/right moves from the root (the empty path denotes the root), the node at p in r is Null if and only if the node at p in root is Null. Moreover, for every non-null node u of root, if v is the key of u and p is the path of u, then the node at p in r is non-null and has key v + G(v), where G(v) is the sum of all keys w occurring in root with w > v (and G(v) = 0 if no such key exists).
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_1 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      (∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null) ∧
        (∀ (p : List Move) (v : Int), keyAt root p = some v →
          keyAt r p = some (v + sgVal root v)) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      (∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null) ∧
        (∀ (p : List Move) (v : Int), keyAt root p = some v →
          keyAt r p = some (v + sgVal root v))) := by
  sorry

/-- For every input satisfying the preconditions, the function returns a result r (an Ok value, not a failure); in particular there is no panic, out-of-bounds access, or 64-bit overflow.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_2 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r) := by
  sorry

/-- The function returns a result r such that for every finite path p of left/right moves from the root, the node at p in r is Null exactly when the node at p in root is Null (so r has the same pattern of present and absent children as root).
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_3 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null) := by
  sorry

/-- The function returns a result r such that for every non-null node u of root, if v is the key of u and u' is the node of r at the same path, then the key of u' is v + sum{ w | w is a key of some node of root and w > v } (the sum is 0 if no key is greater than v).
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_4 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        keyAt r p = some (v + sgVal root v) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        keyAt r p = some (v + sgVal root v)) := by
  sorry

/-- Let S be the sum of all keys of non-null nodes of root. The function returns a result r such that every key y of a non-null node of r satisfies 0 <= y <= S.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_5 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ y ∈ nodeKeys r, 0 ≤ y ∧ y ≤ totalSum root := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ y ∈ nodeKeys r, 0 ≤ y ∧ y ≤ totalSum root) := by
  sorry

/-- The function returns a result r such that for every non-null node u of root with key v, the key of the node at the same path in r is at least v.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_6 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        ∃ y : Int, keyAt r p = some y ∧ v ≤ y := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        ∃ y : Int, keyAt r p = some y ∧ v ≤ y) := by
  sorry

/-! ## Reasoning about `build`

We establish an equational characterization of the `build` coroutine via a pure
counterpart `pt`, and derive the key-value specification needed for `spec_7`. -/

/-- `zSum` is nonnegative when all keys are nonnegative. -/
theorem zSum_nonneg (t : Tree) (hnn : ∀ k ∈ nodeKeys t, (0:ℤ) ≤ k) :
    0 ≤ zSum t := by
  induction t with
  | Null => simp [zSum]
  | Node v l r ihl ihr =>
    have h1 : 0 ≤ zSum l := ihl (fun k hk => hnn k (by simp [nodeKeys, hk]))
    have h2 : 0 ≤ zSum r := ihr (fun k hk => hnn k (by simp [nodeKeys, hk]))
    have hv : (0:ℤ) ≤ v.val := by
      have : v.val ∈ nodeKeys (Tree.Node v l r) := by simp [nodeKeys]
      exact hnn _ this
    simp only [zSum]; omega

/-- `zSum` of a tree equals the sum of its list of keys. -/
theorem zSum_eq_sum_nodeKeys (t : Tree) : zSum t = (nodeKeys t).sum := by
  induction t with
  | Null => simp [zSum, nodeKeys]
  | Node v l r ihl ihr =>
    simp only [zSum, nodeKeys, List.sum_append, List.sum_cons, ihl, ihr]
    ring

/-- The no-overflow hypothesis needed to run `build` on a tree. -/
def BuildBounds (t : Tree) (acc : Aeneas.Std.I64) : Prop :=
    (0:ℤ) ≤ (acc.val : ℤ) ∧
    -2 ^ (IScalarTy.I64.numBits - 1) ≤ (acc.val : ℤ) ∧
      (acc.val : ℤ) + zSum t < 2 ^ (IScalarTy.I64.numBits - 1) ∧
        ∀ k ∈ nodeKeys t, (0:ℤ) ≤ k

/-- The core equational lemma: `build t acc` produces the pure tree `pt t acc` with
final accumulator `acc + zSum t`, provided the accumulator stays in range. -/
theorem build_eq (t : Tree) (acc : Aeneas.Std.I64)
    (hb : BuildBounds t acc) :
    build t acc = ok (pt t (acc.val), toInt64 (acc.val + zSum t)) := by
  induction t using Tree.rec generalizing acc with
  | Null =>
    obtain ⟨hnn0, hl, hr, hnn⟩ := hb
    rw [build.eq_1]
    simp only [pt, zSum]
    have hnn64 : (0:ℤ) ≤ acc.val := hnn0
    have hval : acc.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
      have h64 : (IScalarTy.I64.numBits : ℕ) = 64 := by decide
      have hlt : acc.val < 2 ^ (64 - 1) := by
        show acc.bv.toInt < 2 ^ (64 - 1)
        rw [show (64 - 1) = (IScalarTy.I64.numBits - 1) by rw [h64]]
        exact BitVec.toInt_lt
      have hge : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 := by norm_num [h64]
      rw [hge]; exact hlt
    have htv : toInt64 (acc.val + 0) = acc := by
      simp only [add_zero]; exact toInt64_val_eq acc hnn64 hval
    rw [htv]
  | Node v l r ihl ihr =>
    obtain ⟨hnn0, hl, hr, hnn⟩ := hb
    have hnum64 : (IScalarTy.I64.numBits : ℤ) = 64 := by decide
    have hge63 : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 := by norm_num [hnum64]
    -- helper: 0 ≤ zSum of any subtree with nonneg keys
    have hzl : 0 ≤ zSum l :=
      zSum_nonneg l (fun k hk => hnn k (by simp [nodeKeys, hk]))
    have hzr : 0 ≤ zSum r :=
      zSum_nonneg r (fun k hk => hnn k (by simp [nodeKeys, hk]))
    have hv : (0:ℤ) ≤ v.val := by
      have : v.val ∈ nodeKeys (Tree.Node v l r) := by simp [nodeKeys]
      exact hnn _ this
    have hzsN : zSum (Tree.Node v l r) = zSum l + v.val + zSum r := by simp [zSum]
    -- right subtree, acc unchanged
    have hbr : BuildBounds r acc := by
      refine ⟨hnn0, hl, ?_, fun k hk => hnn k (by simp [nodeKeys, hk])⟩
      rw [hge63]; omega
    have e1 := ihr acc hbr
    obtain ⟨_, _, hr_r, hnn_r⟩ := hbr
    -- new acc after processing right subtree and node v
    set acc1 : Aeneas.Std.I64 := toInt64 (acc.val + zSum r) with hacc1
    set acc2 : Aeneas.Std.I64 := toInt64 (acc1.val + v.val) with hacc2
    -- value of acc1
    have hacc1val : acc1.val = acc.val + zSum r := by
      rw [hacc1]
      apply toInt64_val
      · omega
      · omega
    have hacc2val : acc2.val = acc1.val + v.val := by
      rw [hacc2]
      apply toInt64_val
      · omega
      · omega
    -- bounds for acc1.val + v.val
    have hb1 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (acc1.val + v.val : ℤ) := by
      rw [hacc1val, hge63]; omega
    have hb2 : (acc1.val + v.val : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rw [hacc1val, hge63]; omega
    -- build left with acc2
    have hbl : BuildBounds l acc2 := by
      refine ⟨?_, ?_, ?_, fun k hk => hnn k (by simp [nodeKeys, hk])⟩
      · rw [hacc2val]; omega
      · rw [hacc2val, hge63]; omega
      · rw [hacc2val, hge63]; omega
    have e2 := ihl acc2 hbl
    -- the final accumulator value matches
    have hfinal : acc2.val + zSum l = acc.val + zSum (Tree.Node v l r) := by
      rw [hacc2val, hacc1val, hzsN]; ring_nf
    -- now combine: build (Node v l r) acc
    rw [build.eq_2, e1]
    simp only [bind_ok, uncurry_apply_pair, i64_add_ok acc1 v hb1 hb2]
    rw [e2]
    simp only [bind_ok, pt]
    have hk : toInt64 (↑acc1 + ↑v) = toInt64 (↑acc + zSum r + ↑v) := by
      rw [← hacc1val]
    have hl : (pt l acc2.val : Tree) = pt l (↑acc + zSum r + ↑v) := by
      rw [hacc2val, ← hacc1val]
    show ok (Tree.Node (toInt64 (↑acc1 + ↑v)) (pt l acc2.val) (pt r ↑acc),
            toInt64 (acc2.val + zSum l)) = _
    rw [hk, hl, hfinal]

/-! ## Relating `pt` to keys along a path -/

/-- For a node whose left subtree keys are all smaller and right subtree keys all larger,
the keys greater than `v` are exactly the keys of the right subtree. -/
theorem sgVal_node_self (v : Std.I64) (l r : Tree)
    (hl : ∀ w ∈ nodeKeys l, w < v.val) (hr : ∀ w ∈ nodeKeys r, v.val < w) :
    sgVal (Tree.Node v l r) v.val = zSum r := by
  have hnk : nodeKeys (Tree.Node v l r) = nodeKeys l ++ v.val :: nodeKeys r := by
    simp [nodeKeys]
  have hltn : ((nodeKeys l).filter (fun w => decide (v.val < w))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro w hw; have := hl w hw; simp; omega
  have hrself : ((nodeKeys r).filter (fun w => decide (v.val < w))) = nodeKeys r := by
    rw [List.filter_eq_self]
    intro w hw; simp only [decide_eq_true_eq]; exact hr w hw
  have hmid : decide (v.val < v.val) = false := by simp
  simp only [sgVal, hnk, List.filter_append, List.filter_cons, hltn, hrself, hmid,
    Bool.false_eq_true, ite_false, List.sum_append, List.sum_nil, zero_add]
  rw [zSum_eq_sum_nodeKeys]

/-- For a key `w` of the left subtree, the keys of the node greater than `w`
are those of `l`, plus `v`, plus all keys of `r`. -/
theorem sgVal_node_left (v : Std.I64) (l r : Tree) (w : Int)
    (hl : ∀ x ∈ nodeKeys l, x < v.val) (hr : ∀ x ∈ nodeKeys r, v.val < x)
    (hw : w ∈ nodeKeys l) :
    sgVal (Tree.Node v l r) w = sgVal l w + v.val + zSum r := by
  have hnk : nodeKeys (Tree.Node v l r) = nodeKeys l ++ v.val :: nodeKeys r := by
    simp [nodeKeys]
  have hwlv : w < v.val := hl w hw
  have hright : ((nodeKeys r).filter (fun x => decide (w < x))) = nodeKeys r := by
    rw [List.filter_eq_self]
    intro x hx; have := hr x hx; simp only [decide_eq_true_eq]; omega
  simp only [sgVal, hnk, List.filter_append, List.filter_cons]
  have hmid : decide (w < v.val) = true := by simp only [decide_eq_true_eq]; exact hwlv
  rw [hmid]
  simp only [hright, ite_true, List.sum_append, List.sum_cons]
  rw [zSum_eq_sum_nodeKeys]; ring

/-- For a key `w` of the right subtree, the keys of the node greater than `w`
are the same as those of `r`. -/
theorem sgVal_node_right (v : Std.I64) (l r : Tree) (w : Int)
    (hl : ∀ x ∈ nodeKeys l, x < v.val) (hr : ∀ x ∈ nodeKeys r, v.val < x)
    (hw : w ∈ nodeKeys r) :
    sgVal (Tree.Node v l r) w = sgVal r w := by
  have hnk : nodeKeys (Tree.Node v l r) = nodeKeys l ++ v.val :: nodeKeys r := by
    simp [nodeKeys]
  have hwgt : v.val < w := hr w hw
  -- left part: every key x of l satisfies x < v < w, so NOT (w < x), dropped
  have hleft : ((nodeKeys l).filter (fun x => decide (w < x))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have hxv := hl x hx
    simp only [decide_eq_true_eq, not_lt]
    omega
  have hmid : decide (w < v.val) = false := by
    simp only [decide_eq_false_iff_not, not_lt]; omega
  simp only [sgVal, hnk, List.filter_append, List.filter_cons, hleft, hmid,
    Bool.false_eq_true, ite_false, List.sum_append, List.sum_nil, zero_add]

/-- If the key at path `p` in `t` is `v`, then `v` is a key of `t`. -/
theorem keyAt_mem (t : Tree) :
    ∀ (p : List Move) (v : Int), keyAt t p = some v → v ∈ nodeKeys t := by
  induction t with
  | Null =>
    intro p v h
    cases p with
    | nil => exact absurd h (by simp [keyAt, getAt])
    | cons q pq => exact absurd h (by simp [keyAt, getAt])
  | Node vk l r ihl ihr =>
    intro p v h
    cases p with
    | nil =>
      have hk0 : keyAt (Tree.Node vk l r) [] = some vk.val := by simp [keyAt, getAt]
      rw [hk0] at h
      have : vk.val = v := (Option.some.injEq _ _ ▸ h)
      subst this
      simp [nodeKeys]
    | cons q pq =>
      cases q with
      | left =>
        have hk1 : keyAt (Tree.Node vk l r) (Move.left :: pq) = keyAt l pq := rfl
        rw [hk1] at h
        have := ihl pq v h
        simp only [nodeKeys, List.mem_append]; exact Or.inl this
      | right =>
        have hk1 : keyAt (Tree.Node vk l r) (Move.right :: pq) = keyAt r pq := rfl
        rw [hk1] at h
        have := ihr pq v h
        simp only [nodeKeys, List.mem_append, List.mem_cons]; exact Or.inr (Or.inr this)

/-- The key at path `p` in `pt t e` equals `e + v + (sum of keys of `t` greater than `v`)`,
where `v` is the key at path `p` in `t`, provided the accumulator stays in range. -/
theorem keyAt_pt (t : Tree) (acc : Aeneas.Std.I64) (p : List Move) (v : Int)
    (hb : BuildBounds t acc) (hbst : IsBST t) (h : keyAt t p = some v) :
    keyAt (pt t acc.val) p = some (acc.val + v + sgVal t v) := by
  induction t using Tree.rec generalizing acc p with
  | Null =>
    -- keyAt Null p = none ≠ some v, contradiction
    cases p with
    | nil => exact absurd h (by simp [keyAt, getAt])
    | cons q pq =>
      cases q with
      | left => exact absurd h (by simp [keyAt, getAt])
      | right => exact absurd h (by simp [keyAt, getAt])
  | Node vk l r ihl ihr =>
    obtain ⟨he0, hlo, hhi, hnn⟩ := hb
    have hl : ∀ w ∈ nodeKeys l, w < vk.val := hbst.1
    have hr : ∀ w ∈ nodeKeys r, vk.val < w := hbst.2.1
    have hzsN : zSum (Tree.Node vk l r) = zSum l + vk.val + zSum r := by simp [zSum]
    have hzr : (0:ℤ) ≤ zSum r := zSum_nonneg r (fun k hk => hnn k (by simp [nodeKeys, hk]))
    have hzl : (0:ℤ) ≤ zSum l := zSum_nonneg l (fun k hk => hnn k (by simp [nodeKeys, hk]))
    have hvnn : (0:ℤ) ≤ vk.val := by
      have : vk.val ∈ nodeKeys (Tree.Node vk l r) := by simp [nodeKeys]
      exact hnn _ this
    have hnum64 : (IScalarTy.I64.numBits : ℤ) = 64 := by decide
    have hge63 : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 := by norm_num [hnum64]
    -- keyAt (Node vk l r) p = some v means p = [] and vk.val = v
    cases p with
    | nil =>
      have hvval : vk.val = v := by
        have hk0 : keyAt (Tree.Node vk l r) [] = some vk.val := by
          simp [keyAt, getAt]
        rw [hk0] at h
        exact (Option.some.injEq _ _ ▸ h)
      subst hvval
      -- value stored: toInt64 (acc.val + zSum r + vk.val), in range
      have hrange_lo : (0:ℤ) ≤ acc.val + zSum r + vk.val := by omega
      have hrange_hi : acc.val + zSum r + vk.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
        have := hhi
        rw [hzsN] at this; omega
      have htv : (toInt64 (acc.val + zSum r + vk.val)).val = acc.val + zSum r + vk.val :=
        toInt64_val _ hrange_lo hrange_hi
      simp only [keyAt, getAt, pt]
      rw [sgVal_node_self vk l r hl hr]
      congr 1
      rw [htv]; ring
    | cons q pq =>
      cases q with
      | left =>
        have hk : keyAt l pq = some v := by
          have hk1 : keyAt (Tree.Node vk l r) (Move.left :: pq) = keyAt l pq := rfl
          rw [hk1] at h
          exact h
        -- bounds for left subtree
        have hval1 : (toInt64 (acc.val + zSum r + vk.val)).val = acc.val + zSum r + vk.val :=
          toInt64_val _ (by omega) (by have := hhi; rw [hzsN] at this; omega)
        have hbl : BuildBounds l (toInt64 (acc.val + zSum r + vk.val)) := by
          refine ⟨by rw [hval1]; omega, ?_, ?_, fun k hk => hnn k (by simp [nodeKeys, hk])⟩
          · rw [hval1, hge63]; omega
          · rw [hval1]; have := hhi; rw [hzsN] at this; omega
        have hred : keyAt (pt (Tree.Node vk l r) acc.val) (Move.left :: pq)
            = keyAt (pt l (acc.val + zSum r + vk.val)) pq := rfl
        have hih := ihl (toInt64 (acc.val + zSum r + vk.val)) pq hbl (hbst.2.2.1) hk
        rw [hval1] at hih
        have hvl : v ∈ nodeKeys l := keyAt_mem l pq v hk
        rw [hred, hih, sgVal_node_left vk l r v hl hr hvl]
        congr 1; ring
      | right =>
        have hk : keyAt r pq = some v := by
          have hk1 : keyAt (Tree.Node vk l r) (Move.right :: pq) = keyAt r pq := rfl
          rw [hk1] at h
          exact h
        have hbr : BuildBounds r acc := by
          refine ⟨he0, hlo, ?_, fun k hk => hnn k (by simp [nodeKeys, hk])⟩
          rw [hge63]; omega
        have hred : keyAt (pt (Tree.Node vk l r) acc.val) (Move.right :: pq)
            = keyAt (pt r acc.val) pq := rfl
        have := ihr acc pq hbr (hbst.2.2.2) hk
        have hvmem : v ∈ nodeKeys r := keyAt_mem r pq v hk
        rw [hred, this, sgVal_node_right vk l r v hl hr hvmem]

/-- The length of the key list equals the node count. -/
theorem nodeKeys_length (t : Tree) : (nodeKeys t).length = nodeCount t := by
  induction t with
  | Null => simp [nodeKeys, nodeCount]
  | Node vk l r ihl ihr => simp [nodeKeys, nodeCount, ihl, ihr]; omega

/-- A list of integers, each at most `100`, has sum at most `length * 100`. -/
theorem list_sum_le_hundred (l : List Int) (h : ∀ a ∈ l, a ≤ (100:ℤ)) :
    l.sum ≤ (l.length : ℤ) * 100 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a ≤ (100:ℤ) := h a (List.mem_cons_self)
    have ht : ∀ b ∈ t, b ≤ (100:ℤ) := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have := ih ht
    simp only [List.sum_cons, List.length_cons]
    push_cast
    nlinarith [this, ha]

/-- The function returns a result r such that for every non-null node u of root whose key v is not the maximum key among all keys in root, the key of the node at the same path in r is strictly greater than v.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_7 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v → ¬ IsMaxKey root v →
        ∃ y : Int, keyAt r p = some y ∧ v < y := by
  -- build root 0 produces pt root 0
  have hnn : ∀ k ∈ nodeKeys root, (0:ℤ) ≤ k := fun k hk => (hkey_range k hk).1
  -- the I64 zero used as the initial accumulator
  set z0 : Aeneas.Std.I64 := (0#i64) with hz0def
  have hz0val : z0.val = 0 := by rw [hz0def]; rfl
  -- bounds for acc = 0
  have hbsmall : zSum root < 2 ^ (IScalarTy.I64.numBits - 1) := by
    have h64 : (IScalarTy.I64.numBits : ℤ) = 64 := by decide
    have hge63 : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 := by norm_num [h64]
    -- every key ≤ 100, ≤ 100 nodes, so zSum ≤ 100 * 100 = 10000
    have hzle : zSum root ≤ (nodeCount root : ℤ) * 100 := by
      rw [zSum_eq_sum_nodeKeys, ← nodeKeys_length root]
      exact list_sum_le_hundred (nodeKeys root) (fun a ha => (hkey_range a ha).2)
    rw [hge63]; omega
  have hb0 : BuildBounds root z0 := by
    refine ⟨by rw [hz0val], ?_, ?_, hnn⟩
    · show -2 ^ (IScalarTy.I64.numBits - 1) ≤ (z0.val : ℤ)
      rw [hz0val]
      have : (0:ℤ) ≤ 2 ^ (IScalarTy.I64.numBits - 1) := by positivity
      omega
    · show (z0.val : ℤ) + zSum root < 2 ^ (IScalarTy.I64.numBits - 1)
      rw [hz0val]; simpa using hbsmall
  have ht : build root z0 = ok (pt root z0.val, toInt64 (z0.val + zSum root)) :=
    build_eq root z0 hb0
  -- bst_to_gst root = ok (pt root z0.val)
  have hres : bst_to_gst root = ok (pt root z0.val) := by
    have hstep : bst_to_gst root = build root z0 >>= (fun x => ok x.1) := by
      unfold bst_to_gst; rfl
    rw [hstep, ht]
    simp
  refine ⟨pt root z0.val, hres, ?_⟩
  intro p v hpv hnotmax
  -- keyAt (pt root 0) p = some (0 + v + sgVal root v)
  have hkey := keyAt_pt root z0 p v hb0 hbst hpv
  refine ⟨z0.val + v + sgVal root v, ?_, ?_⟩
  · exact hkey
  · -- z0.val + v + sgVal root v > v, since sgVal root v > 0
    have hpos : 0 < sgVal root v := by
      -- v is a key of root
      have hv_mem : v ∈ nodeKeys root := keyAt_mem root p v hpv
      have hv_nonneg : (0:ℤ) ≤ v := hnn v hv_mem
      -- not max means some key w with v < w
      have : ∃ w ∈ nodeKeys root, ¬ w ≤ v := by
        by_contra hcon
        push_neg at hcon
        exact hnotmax (fun w hw => hcon w hw)
      obtain ⟨w, hw_mem, hw_not⟩ := this
      have hvlw : v < w := by
        by_contra hcon
        exact hw_not (not_lt.mp hcon)
      -- w is in the filtered list
      have hw_filt : w ∈ (nodeKeys root).filter (fun x => decide (v < x)) := by
        rw [List.mem_filter]
        exact ⟨hw_mem, by simp only [decide_eq_true_eq]; exact hvlw⟩
      -- all filtered entries are nonnegative
      have hnnfilt : ∀ x ∈ (nodeKeys root).filter (fun x => decide (v < x)), (0:ℤ) ≤ x := by
        intro x hx
        rw [List.mem_filter] at hx
        exact hnn x hx.1
      -- single_le_sum : w ≤ sum
      have hle := List.single_le_sum hnnfilt w hw_filt
      have hw_pos : (0:ℤ) < w := lt_of_le_of_lt hv_nonneg hvlw
      show (0:ℤ) < ((nodeKeys root).filter (fun x => decide (v < x))).sum
      omega
    omega

theorem spec_7_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v → ¬ IsMaxKey root v →
        ∃ y : Int, keyAt r p = some y ∧ v < y) := by
  sorry

/-- Let k_0, k_1, ..., k_{n-1} be the keys of the non-null nodes of root in in-order (left subtree, then node, then right subtree). Let y_0, y_1, ..., y_{n-1} be the keys of the non-null nodes of r in the same in-order. Then for every i with 0 <= i < n-1, y_i >= y_{i+1}.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_8 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (i : Nat) (a b : Int), (nodeKeys r)[i]? = some a →
        (nodeKeys r)[i + 1]? = some b → a ≥ b := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (i : Nat) (a b : Int), (nodeKeys r)[i]? = some a →
        (nodeKeys r)[i + 1]? = some b → a ≥ b) := by
  sorry

/-- The function returns a result r such that for any two non-null nodes u and u' of root with keys a < b, if y and y' are the keys of the nodes at their same paths in r, then y - y' = sum{ w | w is a key of some node of root and a <= w < b }.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_9 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p p' : List Move) (a b y y' : Int), keyAt root p = some a →
        keyAt root p' = some b → a < b → keyAt r p = some y → keyAt r p' = some y' →
          y - y' = sumBetween root a b := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p p' : List Move) (a b y y' : Int), keyAt root p = some a →
        keyAt root p' = some b → a < b → keyAt r p = some y → keyAt r p' = some y' →
          y - y' = sumBetween root a b) := by
  sorry

/-- The function returns results r1 and r2 for root1 and root2. For every key v in the common key set, and for any node u1 of root1 and u2 of root2 both having key v, the key at the same path as u1 in r1 equals the key at the same path as u2 in r2.
  Preconditions: root1 and root2 are binary search trees, each with between 1 and 100 non-null nodes; every key in root1 or root2 is an integer with 0 <= key <= 100; all keys in root1 are pairwise distinct and all keys in root2 are pairwise distinct; and the set of keys of root1 is equal to the set of keys of root2. -/
theorem spec_10 (root1 root2 : Tree) (hbst1 : IsBST root1) (hbst2 : IsBST root2)
    (hsize1_lo : 1 ≤ nodeCount root1) (hsize1_hi : nodeCount root1 ≤ 100)
    (hsize2_lo : 1 ≤ nodeCount root2) (hsize2_hi : nodeCount root2 ≤ 100)
    (hkey_range : ∀ k, (k ∈ nodeKeys root1 ∨ k ∈ nodeKeys root2) → 0 ≤ k ∧ k ≤ 100)
    (hkey_nd1 : (nodeKeys root1).Nodup) (hkey_nd2 : (nodeKeys root2).Nodup)
    (hkey_set : ∀ v : Int, Occurs root1 v ↔ Occurs root2 v) :
    ∃ r1 r2 : Tree, bst_to_gst root1 = ok r1 ∧ bst_to_gst root2 = ok r2 ∧
      ∀ (p1 p2 : List Move) (v y1 y2 : Int), keyAt root1 p1 = some v →
        keyAt root2 p2 = some v → keyAt r1 p1 = some y1 → keyAt r2 p2 = some y2 →
          y1 = y2 := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (root1 root2 : Tree) (hbst1 : IsBST root1) (hbst2 : IsBST root2)
    (hsize1_lo : 1 ≤ nodeCount root1) (hsize1_hi : nodeCount root1 ≤ 100)
    (hsize2_lo : 1 ≤ nodeCount root2) (hsize2_hi : nodeCount root2 ≤ 100)
    (hkey_range : ∀ k, (k ∈ nodeKeys root1 ∨ k ∈ nodeKeys root2) → 0 ≤ k ∧ k ≤ 100)
    (hkey_nd1 : (nodeKeys root1).Nodup) (hkey_nd2 : (nodeKeys root2).Nodup)
    (hkey_set : ∀ v : Int, Occurs root1 v ↔ Occurs root2 v), ∃ r1 r2 : Tree, bst_to_gst root1 = ok r1 ∧ bst_to_gst root2 = ok r2 ∧
      ∀ (p1 p2 : List Move) (v y1 y2 : Int), keyAt root1 p1 = some v →
        keyAt root2 p2 = some v → keyAt r1 p1 = some y1 → keyAt r2 p2 = some y2 →
          y1 = y2) := by
  sorry

/-- Let S be the sum of all keys of non-null nodes of root. The function returns a result r such that there exists a non-null node of r whose key is S.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_11 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∃ p : List Move, keyAt r p = some (totalSum root) := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∃ p : List Move, keyAt r p = some (totalSum root)) := by
  sorry

end AegisSpec.BstToGst
