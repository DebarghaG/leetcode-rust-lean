import Aegis.BstToGst.Code.Funs

/-
Proof of `spec_3` (binary-search-tree-to-greater-sum-tree).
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

def keySum : Tree → Int
  | Tree.Null => 0
  | Tree.Node v l r => keySum l + v.val + keySum r

def IsBST : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r =>
    (∀ w ∈ nodeKeys l, w < v.val) ∧
      (∀ w ∈ nodeKeys r, v.val < w) ∧
        IsBST l ∧ IsBST r

/-- If every key of `t` lies in `[0,100]`, then `keySum t` is between `0` and
    `100 * nodeCount t`. -/
theorem keySum_bounds : ∀ t : Tree, (∀ k ∈ nodeKeys t, 0 ≤ k ∧ k ≤ 100) →
    0 ≤ keySum t ∧ keySum t ≤ 100 * (nodeCount t : Int) := by
  intro t
  induction t with
  | Null => intro _; simp [keySum, nodeCount]
  | Node v l r ihl ihr =>
    intro h
    have hl := ihl (fun k hk => h k (by simp [nodeKeys, hk]))
    have hr := ihr (fun k hk => h k (by simp [nodeKeys, hk]))
    have hv : 0 ≤ v.val ∧ v.val ≤ 100 := h v.val (by simp [nodeKeys])
    simp only [keySum, nodeCount]
    refine ⟨?_, ?_⟩
    · have : (0 : Int) ≤ keySum l := hl.1
      have : (0 : Int) ≤ keySum r := hr.1
      nlinarith [hv.1]
    · push_cast
      nlinarith [hl.2, hr.2, hv.2]

def Occurs (t : Tree) (v : Int) : Prop := v ∈ nodeKeys t

def IsMaxKey (t : Tree) (v : Int) : Prop := ∀ w ∈ nodeKeys t, w ≤ v

def totalSum (t : Tree) : Int := (nodeKeys t).sum

def sumGreater (t : Tree) (v : Int) : Int :=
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
          keyAt r p = some (v + sumGreater root v)) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      (∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null) ∧
        (∀ (p : List Move) (v : Int), keyAt root p = some v →
          keyAt r p = some (v + sumGreater root v))) := by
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

open Aeneas.Std in
/-- If binding a computation with a continuation yields `ok`, then the computation
    must itself have succeeded with some value, and the continuation applied to it
    yields `ok`. -/
theorem result_bind_eq_ok {α β : Type} (x : Aeneas.Std.Result α) (f : α → Aeneas.Std.Result β)
    (y : β) (h : (x >>= f : Aeneas.Std.Result β) = ok y) :
    ∃ x', x = ok x' ∧ f x' = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa only [bind_tc_ok] using h⟩
  | vis e k =>
    have h' : Std.bind (vis e k) f = ok y := h
    rw [bind_vis] at h'
    simp at h'
  | div =>
    have h' : Std.bind div f = ok y := h
    rw [bind_div] at h'
    simp at h'

open Aegis.BstToGst in
/-- The shape (null-pattern) of the tree produced by `build` matches that of the input. -/
theorem build_shape : ∀ (t : Tree) (acc : Std.I64) (t' : Tree) (acc' : Std.I64),
    build t acc = ok (t', acc') →
    ∀ p : List Move, getAt t' p = Tree.Null ↔ getAt t p = Tree.Null := by
  intro t
  induction t with
  | Null =>
    intro acc t' acc' h p
    -- build Null acc = ok (Null, acc); so t' = Null
    rw [build] at h
    have ht' : t' = Tree.Null := by
      have h1 : ((Tree.Null, acc) : Tree × Std.I64) = (t', acc') := by
        exact Result.ok_injective h
      exact ((Prod.ext_iff.1 h1).1).symm
    subst ht'
    simp [getAt]
  | Node v l r ihl ihr =>
    intro acc t' acc' h p
    simp only [build] at h
    -- extract build r acc = ok (nr, acc1)
    obtain ⟨⟨nr, acc1⟩, hnr, h1⟩ := result_bind_eq_ok (build r acc) _ (t', acc') h
    -- extract acc1 + v = ok w
    obtain ⟨w, hw, h2⟩ := result_bind_eq_ok (acc1 + v) _ (t', acc') h1
    -- extract build l w = ok (nl, acc3)
    obtain ⟨⟨nl, acc3⟩, hLeq, h3⟩ := result_bind_eq_ok (build l w) _ (t', acc') h2
    -- now h3 : ok (Tree.Node w nl nr, acc3) = ok (t', acc')
    have heq : (Tree.Node w nl nr, acc3) = (t', acc') := Result.ok_injective h3
    have ht' : t' = Tree.Node w nl nr := ((Prod.ext_iff.1 heq).1).symm
    subst ht'
    -- shape preservation for left and right children
    have hL := ihl w nl acc3 hLeq
    have hR := ihr acc nr acc1 hnr
    -- now split on the path
    cases p with
    | nil => simp [getAt]
    | cons m q =>
      cases m with
      | left => simp only [getAt]; exact hL q
      | right => simp only [getAt]; exact hR q

open Aeneas.Std in
/-- The integer value of `ofIntCore x h` recovers `x` when `x` is in range. -/
theorem ofIntCore_val_I64 (x : ℤ)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (IScalar.ofIntCore x h : ℤ) = x := by
  unfold IScalar.ofIntCore
  simp only []
  rw [BitVec.ofFin_eq_ofNat]
  -- coercion of `BitVec.ofNat n b #iscalar` to ℤ is `(BitVec.ofNat n b).toInt`
  have hcoe : ((BitVec.ofNat IScalarTy.I64.numBits (x % 2 ^ IScalarTy.I64.numBits).toNat
      #iscalar : Aeneas.Std.IScalar IScalarTy.I64) : ℤ) =
      ((BitVec.ofNat IScalarTy.I64.numBits (x % 2 ^ IScalarTy.I64.numBits).toNat :
        BitVec IScalarTy.I64.numBits).toInt) := rfl
  rw [hcoe]
  have hnb : IScalarTy.I64.numBits = 64 := rfl
  rw [hnb]
  rw [hnb] at h
  have e1 : (2 : ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
  rw [e1] at h
  -- let b be the natural value of `x mod 2^64`, which lies in `[0, 2^64)`
  set b : Nat := (x % 2 ^ 64).toNat with hb_def
  have hmod_nonneg : (0 : ℤ) ≤ x % 2 ^ 64 := Int.emod_nonneg x (by positivity)
  have hmod_lt : x % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos x (by positivity)
  have hb_lt_nat : b < 2 ^ 64 := by
    have : ((b : ℤ)) < 2 ^ 64 := by
      rw [hb_def, Int.toNat_of_nonneg hmod_nonneg]; exact hmod_lt
    exact_mod_cast this
  -- `b` as an integer equals `x mod 2^64`
  have hb_int : (b : ℤ) = x % 2 ^ 64 := by
    rw [hb_def, Int.toNat_of_nonneg hmod_nonneg]
  -- toNat of the BitVec recovers `b`
  have htoNat : (BitVec.ofNat 64 b).toNat = b := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb_lt_nat
  -- the integer value of the BitVec equals `x`
  have hrange_lo : -(9223372036854775808 : ℤ) ≤ x := h.1
  have hrange_hi : x < 9223372036854775808 := h.2
  -- `b` as integer: equals x if x ≥ 0, else x + 2^64
  have hbval : (b : ℤ) = x ∨ (b : ℤ) = x + 2 ^ 64 := by
    rcases le_or_gt 0 x with hx0 | hx0
    · left
      rw [hb_int]
      have : x % 2 ^ 64 = x := Int.emod_eq_of_lt hx0 (by nlinarith)
      exact this
    · right
      rw [hb_int]
      -- x ∈ [-2^63, 0): x % 2^64 = x + 2^64
      omega
  -- now compute toInt via the conditional formula
  rw [BitVec.toInt_eq_toNat_cond, htoNat]
  rcases hbval with hbv | hbv
  · -- b < 2^63, positive branch
    rw [if_pos (by
      have hlt : (b : ℤ) < 2 ^ 63 := by rw [hbv]; nlinarith
      have hlt2 : (2 * b : Nat) < 2 ^ 64 := by
        have : ((2 * b : Nat) : ℤ) < ((2 ^ 64 : Nat) : ℤ) := by push_cast; nlinarith
        exact_mod_cast this
      exact hlt2)]
    rw [hbv]
  · -- b ≥ 2^63, negative branch
    rw [if_neg (by
      -- 2 * b ≥ 2^64 since b ≥ 2^63
      have hge : (2 : ℤ) ^ 63 ≤ (b : ℤ) := by rw [hbv]; nlinarith
      have hge2 : (2 ^ 63 : Nat) ≤ b := by exact_mod_cast hge
      omega)]
    push_cast
    rw [hbv]; ring

/-- Scalar addition in the `Std.Result` monad succeeds when the integer sum is
    within the `I64` range. -/
theorem scalar_add_ok (a v : Std.I64)
    (hb : -2 ^ (64 - 1) ≤ (↑a : ℤ) + ↑v ∧ (↑a : ℤ) + ↑v < 2 ^ (64 - 1)) :
    ∃ w : IScalar IScalarTy.I64, (a + v : Aeneas.Std.Result Std.I64) = ok w ∧
      (↑w : ℤ) = (↑a : ℤ) + ↑v := by
  refine ⟨IScalar.ofIntCore (↑a + ↑v) hb, ?_, ?_⟩
  · show Aeneas.Std.IScalar.add (↑a) (↑v) = ok _
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    have hc : (Aeneas.Std.IScalar.check_bounds IScalarTy.I64 ((↑a : ℤ) + ↑v)) = true := by
      show decide (-2 ^ (64 - 1) ≤ (↑a : ℤ) + ↑v ∧ (↑a : ℤ) + ↑v < 2 ^ (64 - 1)) = true
      exact decide_eq_true_eq.mpr hb
    rw [dif_pos hc]
    rfl
  · exact ofIntCore_val_I64 _ hb

open Aegis.BstToGst in
/-- If the accumulator is nonnegative and, together with the sum of all keys of
    `t`, stays below `2^63`, then `build t acc` succeeds, returning an accumulator
    whose integer value is `↑acc + keySum t`. -/
theorem build_inv : ∀ (t : Tree) (acc : Std.I64),
    (∀ k ∈ nodeKeys t, 0 ≤ k ∧ k ≤ 100) →
    0 ≤ (↑acc : ℤ) ∧ (↑acc : ℤ) + keySum t < 2 ^ 63 →
    ∃ (r : Tree) (acc' : Std.I64), build t acc = ok (r, acc') ∧
      (↑acc' : ℤ) = (↑acc : ℤ) + keySum t := by
  intro t
  induction t with
  | Null =>
    intro acc _ _
    exact ⟨Tree.Null, acc, by rw [build], by simp [keySum]⟩
  | Node v l r ihl ihr =>
    intro acc hkey hacc
    have hkl : 0 ≤ keySum l := (keySum_bounds l (fun k hk => hkey k (by simp [nodeKeys, hk]))).1
    have hkr : 0 ≤ keySum r := (keySum_bounds r (fun k hk => hkey k (by simp [nodeKeys, hk]))).1
    have hv : 0 ≤ v.val ∧ v.val ≤ 100 := hkey v.val (by simp [nodeKeys])
    have hkln : 0 ≤ keySum l := hkl
    have hkrn : 0 ≤ keySum r := hkr
    have hnode : keySum (Tree.Node v l r) = keySum l + v.val + keySum r := rfl
    have hacc2 : (↑acc : ℤ) + keySum (Tree.Node v l r) < 2 ^ 63 := hacc.2
    have e1 : (2 : ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
    have e2 : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
    -- right child: same accumulator `acc`
    obtain ⟨nr, acc1, hnr, hv1⟩ := ihr acc
      (fun k hk => hkey k (by simp [nodeKeys, hk])) ⟨hacc.1, by
        rw [hnode] at hacc2; rw [e2] at hacc2; nlinarith [hacc2, hkl, hv.1]⟩
    -- scalar add acc1 + v : need the integer sum in range
    -- ↑acc1 = ↑acc + keySum r
    have hac1 : (↑acc1 : ℤ) = (↑acc : ℤ) + keySum r := hv1
    have hsum_lo : -2 ^ (64 - 1) ≤ (↑acc1 : ℤ) + ↑v := by
      rw [hac1, e1]; nlinarith [hacc.1, hkr, hv.1]
    have hsum_hi : (↑acc1 : ℤ) + ↑v < 2 ^ (64 - 1) := by
      rw [hac1, e1]; rw [hnode, e2] at hacc2; nlinarith [hacc2, hkl, hv.1]
    obtain ⟨w, hw, hwv⟩ := scalar_add_ok acc1 v ⟨hsum_lo, hsum_hi⟩
    -- ↑w = ↑acc1 + ↑v
    have hwval : (↑w : ℤ) = (↑acc1 : ℤ) + ↑v := hwv
    -- left child: accumulator `w`
    obtain ⟨nl, acc3, hLeq, hv3⟩ := ihl w
      (fun k hk => hkey k (by simp [nodeKeys, hk])) ⟨by
        rw [hwval]; nlinarith [hacc.1, hkr, hv.1], by
        rw [hwval, hac1, e1]; rw [hnode, e2] at hacc2; nlinarith [hacc2, hkl, hv.1]⟩
    refine ⟨Tree.Node w nl nr, acc3, ?_, ?_⟩
    · simp only [build]
      show ((build r acc) >>= fun x =>
          ((x.2 + v) >>= fun acc2 =>
            (build l acc2) >>= fun z => ok (Tree.Node acc2 z.1 x.1, z.2))) = _
      rw [show (build r acc : Aeneas.Std.Result (Tree × Std.I64)) = ok (nr, acc1) from hnr]
      simp only [bind_tc_ok]
      rw [show ((acc1 + v) : Aeneas.Std.Result Std.I64) = ok w from hw]
      simp only [bind_tc_ok]
      rw [show (build l w : Aeneas.Std.Result (Tree × Std.I64)) = ok (nl, acc3) from hLeq]
      simp only [bind_tc_ok]
    · -- ↑acc3 = ↑acc + keySum node
      rw [hv3, hwval, hac1, hnode]; ring

/-- The function returns a result r such that for every finite path p of left/right moves from the root, the node at p in r is Null exactly when the node at p in root is Null (so r has the same pattern of present and absent children as root).
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_3 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null := by
  have hkey : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100 := hkey_range
  have hbound : 0 ≤ (↑(0#i64) : ℤ) ∧ (↑(0#i64) : ℤ) + keySum root < 2 ^ 63 := by
    refine ⟨by simp, ?_⟩
    have hb := keySum_bounds root hkey
    have hnc : (nodeCount root : Int) ≤ 100 := by exact_mod_cast hsize_hi
    have hsum : keySum root ≤ 100 * (nodeCount root : Int) := hb.2
    have h0 : (0 : ℤ) ≤ keySum root := hb.1
    have e2 : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
    rw [e2]
    have hz : (↑(0#i64) : ℤ) = 0 := by simp
    rw [hz, zero_add]
    nlinarith [h0, hsum, hnc]
  obtain ⟨r, acc', hr, _⟩ := build_inv root (0#i64) hkey hbound
  refine ⟨r, ?_, ?_⟩
  · -- bst_to_gst root = ok r
    rw [bst_to_gst, hr, bind_ok]
    rfl
  · intro p
    exact build_shape root (0#i64) r acc' hr p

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
        keyAt r p = some (v + sumGreater root v) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        keyAt r p = some (v + sumGreater root v)) := by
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

/-- The function returns a result r such that for every non-null node u of root whose key v is not the maximum key among all keys in root, the key of the node at the same path in r is strictly greater than v.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_7 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v → ¬ IsMaxKey root v →
        ∃ y : Int, keyAt r p = some y ∧ v < y := by
  sorry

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
