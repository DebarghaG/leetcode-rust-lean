import Aegis.IsCompleteTree.Code.Funs

/-
Proof of `spec_8` (check-completeness-of-a-binary-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsCompleteTree.is_complete_tree`

LeetCode problem `check-completeness-of-a-binary-tree`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.IsCompleteTree

  open Aegis.IsCompleteTree

  def nodeCount : Tree → Nat
    | .Null => 0
    | .Node _ l r => nodeCount l + nodeCount r + 1

  def valuesBounded : Tree → Prop
    | .Null => True
    | .Node v l r =>
        1 ≤ v.val ∧ v.val ≤ 1000 ∧ valuesBounded l ∧ valuesBounded r

  def ValidTree (t : Tree) : Prop :=
    1 ≤ nodeCount t ∧ nodeCount t ≤ 100 ∧ valuesBounded t

  def heapIndicesAux : Tree → Nat → List Nat
    | .Null, _ => []
    | .Node _ l r, i =>
        i :: (heapIndicesAux l (2 * i) ++ heapIndicesAux r (2 * i + 1))

  def heapIndices (t : Tree) : List Nat :=
    heapIndicesAux t 1

  def nodesAtDepth : Tree → Nat → List Tree
    | .Null, _ => []
    | .Node v l r, 0 => [.Node v l r]
    | .Node _ l r, d + 1 => nodesAtDepth l d ++ nodesAtDepth r d

  def slotsAtDepth : Tree → Nat → List Tree
    | .Null, 0 => [.Null]
    | .Null, _ + 1 => []
    | .Node v l r, 0 => [.Node v l r]
    | .Node _ l r, d + 1 => slotsAtDepth l d ++ slotsAtDepth r d

  def levels : Tree → Nat
    | .Null => 0
    | .Node _ l r => max (levels l) (levels r) + 1

  def height (t : Tree) : Nat := levels t - 1

  def bfsSlots (t : Tree) : List Tree :=
    (List.range (levels t + 1)).flatMap (slotsAtDepth t)

  def NoNodeAfterNull : List Tree → Prop
    | [] => True
    | .Null :: rest => ∀ s ∈ rest, s = .Null
    | .Node _ _ _ :: rest => NoNodeAfterNull rest

  def occupiedPositions : Tree → Nat → List Nat
    | .Null, _ => []
    | .Node _ _ _, 0 => [0]
    | .Node _ l r, d + 1 =>
        (occupiedPositions l d).map (fun p => 2 * p) ++
          (occupiedPositions r d).map (fun p => 2 * p + 1)

  def ShapeComplete (t : Tree) : Prop :=
    ∃ h : Nat,
      (∀ d : Nat, h < d → nodesAtDepth t d = []) ∧
      (∀ d : Nat, d < h → ∀ p : Nat, p < 2 ^ d → p ∈ occupiedPositions t d) ∧
      ∃ m : Nat,
        1 ≤ m ∧ m ≤ 2 ^ h ∧
          ∀ p : Nat, p ∈ occupiedPositions t h ↔ p < m

  def SameShape : Tree → Tree → Prop
    | .Null, .Null => True
    | .Node _ l r, .Node _ l' r' => SameShape l l' ∧ SameShape r r'
    | _, _ => False

  def HasLeftNullRightNode : Tree → Prop
    | .Null => False
    | .Node _ l r =>
        (l = .Null ∧ ∃ v l' r', r = .Node v l' r') ∨
          HasLeftNullRightNode l ∨ HasLeftNullRightNode r

  /-- The function returns a result r : Bool, and r = true if and only if root is a complete binary tree. Equivalently, assign heap indices by giving the root index 1, the left child of a node with index i index 2*i, and the right child index 2*i+1; let I(root) be the set of indices of all nodes. Then r = true iff I(root) = {1, 2, ..., n}.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_1 (root : Tree) (hroot : ValidTree root) :
      ∃ r : Bool,
        is_complete_tree root = Result.ok r ∧
          (r = true ↔
            ∀ i : Nat, i ∈ heapIndices root ↔ 1 ≤ i ∧ i ≤ nodeCount root) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root), ∃ r : Bool,
          is_complete_tree root = Result.ok r ∧
            (r = true ↔
              ∀ i : Nat, i ∈ heapIndices root ↔ 1 ≤ i ∧ i ≤ nodeCount root)) := by
    sorry

  /-- For every such root, is_complete_tree(root) returns a result (an Ok Bool); it does not panic, overflow, or otherwise fail.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_2 (root : Tree) (hroot : ValidTree root) :
      ∃ r : Bool, is_complete_tree root = Result.ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root), ∃ r : Bool, is_complete_tree root = Result.ok r) := by
    sorry

  /-- The function returns r : Bool, and r = true if and only if there exists an integer h >= 0 such that: (i) no node has depth greater than h; (ii) for every depth d with 0 <= d < h, all 2^d positions at depth d are occupied (positions at a depth are numbered left-to-right starting at 0); and (iii) at depth h the occupied positions are exactly 0, 1, ..., m-1 for some integer m with 1 <= m <= 2^h.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_3 (root : Tree) (hroot : ValidTree root) :
      ∃ r : Bool,
        is_complete_tree root = Result.ok r ∧
          (r = true ↔ ShapeComplete root) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root), ∃ r : Bool,
          is_complete_tree root = Result.ok r ∧
            (r = true ↔ ShapeComplete root)) := by
    sorry

  /-- The function returns r : Bool, and r = true if and only if the following holds in the breadth-first listing of node slots. Start with the root. Whenever a Node is listed, append its left child slot and right child slot at the end of the listing (each slot is either a Node or Null). Whenever a Null slot is listed, append nothing. Then no Node slot occurs after the first Null slot in this listing.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_4 (root : Tree) (hroot : ValidTree root) :
      ∃ r : Bool,
        is_complete_tree root = Result.ok r ∧
          (r = true ↔ NoNodeAfterNull (bfsSlots root)) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root), ∃ r : Bool,
          is_complete_tree root = Result.ok r ∧
            (r = true ↔ NoNodeAfterNull (bfsSlots root))) := by
    sorry

  /-- The function returns r : Bool, and r = false.
    Preconditions: root is a finite Tree satisfying the problem constraints: it has n nodes with 1 <= n <= 100 and all node values in [1,1000]. Additionally, root contains at least one node x whose left child is Null and whose right child is a Node. -/
  theorem spec_5 (root : Tree) (hroot : ValidTree root)
      (hbad : HasLeftNullRightNode root) :
      ∃ r : Bool, is_complete_tree root = Result.ok r ∧ r = false := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root)
        (hbad : HasLeftNullRightNode root), ∃ r : Bool, is_complete_tree root = Result.ok r ∧ r = false) := by
    sorry

  /-- Let r = is_complete_tree(root) and r2 = is_complete_tree(root2). Both calls return results, and r = r2.
    Preconditions: root and root2 are finite Trees that have the same shape and both satisfy the problem constraints: each has n nodes with 1 <= n <= 100 and all node values in [1,1000]. Here same shape means root2 is obtained from root by replacing each node value by some value in [1,1000] while keeping the Null/Node structure and the left/right child positions unchanged. -/
  theorem spec_6 (root root2 : Tree) (hroot : ValidTree root)
      (hroot2 : ValidTree root2) (hsame : SameShape root root2) :
      ∃ r r2 : Bool,
        is_complete_tree root = Result.ok r ∧
          is_complete_tree root2 = Result.ok r2 ∧ r = r2 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (root root2 : Tree) (hroot : ValidTree root)
        (hroot2 : ValidTree root2) (hsame : SameShape root root2), ∃ r r2 : Bool,
          is_complete_tree root = Result.ok r ∧
            is_complete_tree root2 = Result.ok r2 ∧ r = r2) := by
    sorry

  /-- Whenever is_complete_tree(root) returns r = true, every node of root has a heap index i (root index 1, left child of index i has index 2*i, right child has index 2*i+1) satisfying 1 <= i <= n. Equivalently, no node has heap index greater than n.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_7 (root : Tree) (hroot : ValidTree root) :
      is_complete_tree root = Result.ok true →
        ∀ i : Nat, i ∈ heapIndices root → 1 ≤ i ∧ i ≤ nodeCount root := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root), is_complete_tree root = Result.ok true →
          ∀ i : Nat, i ∈ heapIndices root → 1 ≤ i ∧ i ≤ nodeCount root) := by
    sorry

  open Aeneas Aeneas.Std in
/-- Monadic multiplication of two bounded `I64` values succeeds. -/
  theorem mul_ok_bounded (a c : Std.I64)
      (h : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ a.val * c.val ∧
           a.val * c.val ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64) :
      a * c = Result.ok (Std.I64.ofInt (a.val * c.val) h) := by
    have hbound : -2 ^ 63 ≤ a.val * c.val ∧ a.val * c.val < 2 ^ 63 := by
      have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := rfl
      have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
      rw [hmin, hmax] at h; omega
    have hcb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val * c.val) = true := by
      unfold Aeneas.Std.IScalar.check_bounds
      have hb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
      rw [hb]; simp only [decide_eq_true_eq]; exact hbound
    unfold Aeneas.Std.instHMulIScalarResult Aeneas.Std.IScalar.mul
      Aeneas.Std.IScalar.tryMk Aeneas.Std.I64.ofInt
    simp only [Aeneas.Std.IScalar.tryMkOpt, hcb, _root_.dite_true]
    rfl

  open Aeneas Aeneas.Std in
/-- Monadic addition of two bounded `I64` values succeeds. -/
  theorem add_ok_bounded (a c : Std.I64)
      (h : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ a.val + c.val ∧
           a.val + c.val ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64) :
      a + c = Result.ok (Std.I64.ofInt (a.val + c.val) h) := by
    have hbound : -2 ^ 63 ≤ a.val + c.val ∧ a.val + c.val < 2 ^ 63 := by
      have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := rfl
      have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
      rw [hmin, hmax] at h; omega
    have hcb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val + c.val) = true := by
      unfold Aeneas.Std.IScalar.check_bounds
      have hb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
      rw [hb]; simp only [decide_eq_true_eq]; exact hbound
    unfold Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalar.add
      Aeneas.Std.IScalar.tryMk Aeneas.Std.I64.ofInt
    simp only [Aeneas.Std.IScalar.tryMkOpt, hcb, _root_.dite_true]
    rfl

  open Aeneas Aeneas.Std in
 /-- The underlying value of `ofInt` is the integer. -/
  theorem ofInt_val_eq (x : ℤ)
      (h : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ x ∧
           x ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64) :
      (Std.I64.ofInt x h).val = x :=
    IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 x h)

  open Aeneas Aeneas.Std in
 /-- For a nonnegative `I64`, its `toNat` cast back to `ℤ` is itself. -/
  theorem toNat_cast_eq (a : Std.I64) (ha : (0 : ℤ) ≤ a.val) :
      ((a.toNat : ℤ)) = a.val := by
    simp only [Std.I64.toNat]; omega

  open Aeneas Aeneas.Std in
/-- Bound check for doubling an index value. -/
  theorem dbl_bnd (a : Std.I64) (ha0 : (0:ℤ) ≤ a.val) (hb : a.val ≤ 2^62 - 1) :
    Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ (a.val * (2#i64 : Std.I64).val) ∧
      a.val * (2#i64 : Std.I64).val ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 := by
    have hv : (2#i64 : Std.I64).val = 2 := rfl
    have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := rfl
    have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
    rw [hv, hmin, hmax]
    refine ⟨by omega, by omega⟩

  open Aeneas Aeneas.Std in
/-- Bound check for incrementing a doubled index value. -/
  theorem add1_bnd (a : Std.I64) (ha0 : (0:ℤ) ≤ a.val) (hb : a.val ≤ 2^63 - 2) :
    Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ (a.val + (1#i64 : Std.I64).val) ∧
      a.val + (1#i64 : Std.I64).val ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 := by
    have hv : (1#i64 : Std.I64).val = 1 := rfl
    have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := rfl
    have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
    rw [hv, hmin, hmax]
    refine ⟨by omega, by omega⟩

  open Aeneas Aeneas.Std Aegis.IsCompleteTree in
/-- Dichotomy: under the bounds, `check_complete` returns either `ok true` or `ok false`. -/
  theorem check_complete_dichotomy (t : Tree) (i total : Std.I64)
      (hi : (0 : ℤ) ≤ i.val) (ht0 : (0 : ℤ) ≤ total.val)
      (htb : total.val ≤ 2 ^ 62 - 1)
      (H : ∀ j ∈ heapIndicesAux t i.toNat, j ≤ total.toNat) :
      check_complete t i total = Result.ok true ∨ check_complete t i total = Result.ok false := by
    induction t generalizing i total with
    | Null => left; simp [check_complete]
    | Node v l r ihl ihr =>
      rw [check_complete.eq_2]
      have hiH : i.toNat ≤ total.toNat := by
        have hmem : i.toNat ∈ heapIndicesAux (Tree.Node v l r) i.toNat := List.mem_cons_self
        exact H i.toNat hmem
      have hiv : i.val ≤ total.val := by
        have e1 : ((i.toNat : ℤ)) = i.val := toNat_cast_eq i hi
        have e2 : ((total.toNat : ℤ)) = total.val := toNat_cast_eq total ht0
        omega
      have hnot : ¬ (i > total) := by
        intro hgt
        exact absurd hgt (not_lt.mpr ((Aeneas.Std.IScalar.le_equiv i total).mpr hiv))
      simp only [hnot, ite_false]
      have hiv' : i.val ≤ 2 ^ 62 - 1 := le_trans hiv htb
      have hb2 := dbl_bnd i hi hiv'
      set i2 : Std.I64 := Std.I64.ofInt (i.val * (2#i64 : Std.I64).val) hb2 with hi2def
      have hi2val : i2.val = i.val * 2 := by rw [hi2def]; exact ofInt_val_eq _ hb2
      have hi2nn : (0 : ℤ) ≤ i2.val := by rw [hi2val]; omega
      have hi2tov : i2.toNat = 2 * i.toNat := by
        have e0 : ((i.toNat : ℤ)) = i.val := toNat_cast_eq i hi
        have e1 : ((i2.toNat : ℤ)) = i2.val := by simp only [Std.I64.toNat]; omega
        omega
      have key_mul : i * (2#i64) = Result.ok i2 := by
        rw [hi2def]; exact mul_ok_bounded i (2#i64) hb2
      rw [key_mul]
      simp only [Std.pure_bind]
      have Hl : ∀ j ∈ heapIndicesAux l i2.toNat, j ≤ total.toNat := by
        intro j hj
        have heq : heapIndicesAux (Tree.Node v l r) i.toNat =
            i.toNat :: (heapIndicesAux l (2 * i.toNat) ++ heapIndicesAux r (2 * i.toNat + 1)) := rfl
        have hmem : j ∈ heapIndicesAux (Tree.Node v l r) i.toNat := by
          rw [heq]; simp only [List.mem_append, List.mem_cons]; right; left
          rw [hi2tov] at hj; exact hj
        exact H j hmem
      rcases ihl i2 total hi2nn ht0 htb Hl with hL | hL
      · rw [hL]
        have hiv2' : i2.val ≤ 2 ^ 63 - 2 := by rw [hi2val]; omega
        have hb2add := add1_bnd i2 hi2nn hiv2'
        set i3 : Std.I64 := Std.I64.ofInt (i2.val + (1#i64 : Std.I64).val) hb2add with hi3def
        have hi3val : i3.val = i2.val + 1 := by rw [hi3def]; exact ofInt_val_eq _ hb2add
        have hi3nn : (0 : ℤ) ≤ i3.val := by rw [hi3val]; omega
        have hi3tov : i3.toNat = 2 * i.toNat + 1 := by
          have e0 : ((i.toNat : ℤ)) = i.val := toNat_cast_eq i hi
          have e1 : ((i3.toNat : ℤ)) = i3.val := by simp only [Std.I64.toNat]; omega
          omega
        have key_add : i2 + (1#i64) = Result.ok i3 := by
          rw [hi3def]; exact add_ok_bounded i2 (1#i64) hb2add
        rw [key_add]
        simp only [Std.pure_bind]
        have Hr : ∀ j ∈ heapIndicesAux r i3.toNat, j ≤ total.toNat := by
          intro j hj
          have heq : heapIndicesAux (Tree.Node v l r) i.toNat =
              i.toNat :: (heapIndicesAux l (2 * i.toNat) ++ heapIndicesAux r (2 * i.toNat + 1)) := rfl
          have hmem : j ∈ heapIndicesAux (Tree.Node v l r) i.toNat := by
            rw [heq]; simp only [List.mem_append, List.mem_cons]; right; right
            rw [hi3tov] at hj; exact hj
          exact H j hmem
        rcases ihr i3 total hi3nn ht0 htb Hr with hR | hR
        · left; rw [hR]; simp
        · right; rw [hR]; simp
      · rw [hL]
        right; simp

  open Aegis.IsCompleteTree in
/-- Forward direction: if every heap index of `t` (root index `i`) is at most `total`,
      then `check_complete` reports `ok true`.  Indices are assumed to fit in `I64`. -/
  theorem check_complete_fwd (t : Tree) (total : Std.I64) :
      ∀ i : Std.I64, (0#i64) ≤ i → (0#i64) ≤ total → total.val ≤ 2 ^ 62 - 1 →
        (∀ j ∈ heapIndicesAux t i.toNat, j ≤ total.toNat) →
        check_complete t i total = Result.ok true := by
    induction t with
    | Null => intro i hi ht htb hidx; simp [check_complete, heapIndicesAux]
    | Node v l r ihl ihr =>
      intro i hi ht htb hidx
      -- val-level facts
      have hiV : (0 : ℤ) ≤ i.val := by
        have := (Aeneas.Std.IScalar.le_equiv (0#i64) i).mp hi; simpa using this
      have htV : (0 : ℤ) ≤ total.val := by
        have := (Aeneas.Std.IScalar.le_equiv (0#i64) total).mp ht; simpa using this
      have hiival : ((i.toNat : ℤ)) = i.val := toNat_cast_eq i hiV
      have htval : ((total.toNat : ℤ)) = total.val := toNat_cast_eq total htV
      -- head index bound in the list
      have hhead : i.toNat ≤ total.toNat := hidx i.toNat List.mem_cons_self
      have hiv : i.val ≤ total.val := by
        have hle : (i.toNat : ℤ) ≤ (total.toNat : ℤ) := by exact_mod_cast hhead
        omega
      have htbV : total.val ≤ 2 ^ 62 - 1 := htb
      -- the `if index > total` branch is the false branch
      have hnot : ¬ (i > total) := by
        intro hgt
        have hle : i ≤ total := (Aeneas.Std.IScalar.le_equiv i total).mpr hiv
        exact absurd hgt (not_lt.mpr hle)
      simp only [check_complete, heapIndicesAux, _root_.ite_false, hnot]
      -- bounds for left child index value  i * 2
      have hb2 : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ (i.val * (2#i64 : Std.I64).val) ∧
          i.val * (2#i64 : Std.I64).val ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 := by
        have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := rfl
        have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
        have htwo : (2#i64 : Std.I64).val = 2 := rfl
        rw [htwo, hmin, hmax]; refine ⟨by omega, by omega⟩
      set i2 : Std.I64 := Std.I64.ofInt (i.val * (2#i64 : Std.I64).val) hb2 with hi2def
      have hi2val : i2.val = i.val * 2 := by rw [hi2def]; exact ofInt_val_eq _ hb2
      have hi2nn : (0 : ℤ) ≤ i2.val := by rw [hi2val]; omega
      have hi2tov : i2.toNat = 2 * i.toNat := by
        have := toNat_cast_eq i2 hi2nn
        omega
      have hlidx : ∀ j ∈ heapIndicesAux l i2.toNat, j ≤ total.toNat := by
        intro j hj
        have heq : heapIndicesAux (Tree.Node v l r) i.toNat =
            i.toNat :: (heapIndicesAux l (2 * i.toNat) ++ heapIndicesAux r (2 * i.toNat + 1)) := rfl
        have hmem : j ∈ heapIndicesAux (Tree.Node v l r) i.toNat := by
          rw [heq]
          simp only [List.mem_append, List.mem_cons]
          right; left
          rw [hi2tov] at hj; exact hj
        exact hidx j hmem
      have hl0 : (0#i64) ≤ i2 := by
        apply (Aeneas.Std.IScalar.le_equiv _ _).mpr
        show (0#i64 : Std.I64).val ≤ i2.val
        have h0 : (0#i64 : Std.I64).val = 0 := rfl
        rw [h0]; exact hi2nn
      have hb2add : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ (i2.val + (1#i64 : Std.I64).val) ∧
          i2.val + (1#i64 : Std.I64).val ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 := by
        have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := rfl
        have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
        have hone : (1#i64 : Std.I64).val = 1 := rfl
        rw [hone, hmin, hmax, hi2val]; refine ⟨by omega, by omega⟩
      set i3 : Std.I64 := Std.I64.ofInt (i2.val + (1#i64 : Std.I64).val) hb2add with hi3def
      have hi3val : i3.val = i2.val + 1 := by rw [hi3def]; exact ofInt_val_eq _ hb2add
      have hi3nn : (0 : ℤ) ≤ i3.val := by rw [hi3val]; omega
      have hi3tov : i3.toNat = 2 * i.toNat + 1 := by
        have := toNat_cast_eq i3 hi3nn
        omega
      have hridx : ∀ j ∈ heapIndicesAux r i3.toNat, j ≤ total.toNat := by
        intro j hj
        have heq : heapIndicesAux (Tree.Node v l r) i.toNat =
            i.toNat :: (heapIndicesAux l (2 * i.toNat) ++ heapIndicesAux r (2 * i.toNat + 1)) := rfl
        have hmem : j ∈ heapIndicesAux (Tree.Node v l r) i.toNat := by
          rw [heq]
          simp only [List.mem_append, List.mem_cons]
          right; right
          rw [hi3tov] at hj; exact hj
        exact hidx j hmem
      have hr0 : (0#i64) ≤ i3 := by
        apply (Aeneas.Std.IScalar.le_equiv _ _).mpr
        show (0#i64 : Std.I64).val ≤ i3.val
        have h0 : (0#i64 : Std.I64).val = 0 := rfl
        rw [h0]; exact hi3nn
      have key_mul : i * (2#i64 : Std.I64) = Result.ok i2 := by
        rw [hi2def]; exact mul_ok_bounded i (2#i64) hb2
      have key_add : i2 + (1#i64 : Std.I64) = Result.ok i3 := by
        rw [hi3def]; exact add_ok_bounded i2 (1#i64) hb2add
      rw [key_mul]
      simp only [Std.pure_bind]
      have hL : check_complete l i2 total = Result.ok true :=
        ihl i2 hl0 htV htbV hlidx
      rw [hL]
      simp only [Std.pure_bind, if_true]
      have hR : check_complete r i3 total = Result.ok true :=
        ihr i3 hr0 htV htbV hridx
      rw [key_add]
      simp only [Std.pure_bind]
      rw [hR]

  open Aegis.IsCompleteTree in
  theorem length_heapIndicesAux (t : Tree) (i : Nat) :
      (heapIndicesAux t i).length = nodeCount t := by
    cases t with
    | Null => rfl
    | Node v l r =>
      simp only [heapIndicesAux, List.length_cons, List.length_append, nodeCount,
        length_heapIndicesAux]

  open Aegis.IsCompleteTree in
  theorem one_le_heapIndicesAux (t : Tree) (i : Nat) (hi : 1 ≤ i) :
      ∀ j ∈ heapIndicesAux t i, 1 ≤ j := by
    cases t with
    | Null => intro j hj; simp only [heapIndicesAux, List.mem_nil_iff] at hj
    | Node v l r =>
      intro j hj
      simp only [heapIndicesAux, List.mem_cons, List.mem_append] at hj
      rcases hj with rfl | hj | hj
      · exact hi
      · exact one_le_heapIndicesAux l (2 * i) (by omega) j hj
      · exact one_le_heapIndicesAux r (2 * i + 1) (by omega) j hj

  open Aeneas Aeneas.Std Aegis.IsCompleteTree in
  theorem count_nodes_eq (t : Tree) (hbound : nodeCount t ≤ 2 ^ 62 - 1) :
      count_nodes t = Result.ok (Std.I64.ofInt (nodeCount t : ℤ)
        (by have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := rfl
            have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
            rw [hmin, hmax]; exact ⟨by omega, by have := hbound; omega⟩)) := by
    cases t with
    | Null => simp only [count_nodes, nodeCount]; rfl
    | Node v l r =>
      have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := rfl
      have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
      have hone : (1#i64 : Std.I64).val = 1 := rfl
      have hbl : nodeCount l ≤ 2 ^ 62 - 1 := by simp only [nodeCount] at hbound; omega
      have hbr : nodeCount r ≤ 2 ^ 62 - 1 := by simp only [nodeCount] at hbound; omega
      have hblb : -2 ^ 63 ≤ (nodeCount l : ℤ) ∧ (nodeCount l : ℤ) ≤ 2 ^ 63 - 1 := by
        constructor <;> omega
      have hbrb : -2 ^ 63 ≤ (nodeCount r : ℤ) ∧ (nodeCount r : ℤ) ≤ 2 ^ 63 - 1 := by
        constructor <;> omega
      have hln : ((Std.I64.ofInt (nodeCount l : ℤ)
          (by rw [hmin, hmax]; exact hblb)).val) = (nodeCount l : ℤ) :=
        ofInt_val_eq _ _
      have hrn : ((Std.I64.ofInt (nodeCount r : ℤ)
          (by rw [hmin, hmax]; exact hbrb)).val) = (nodeCount r : ℤ) :=
        ofInt_val_eq _ _
      have hl := count_nodes_eq l (by simp only [nodeCount] at hbound ⊢; omega)
      have hr := count_nodes_eq r (by simp only [nodeCount] at hbound ⊢; omega)
      set vl : Std.I64 := Std.I64.ofInt (nodeCount l : ℤ)
        (by rw [hmin, hmax]; exact hblb) with hvndef
      set vr : Std.I64 := Std.I64.ofInt (nodeCount r : ℤ)
        (by rw [hmin, hmax]; exact hbrb) with hvrdef
      -- bound for 1 + vl
      have hbnd1 : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤
            ((1#i64 : Std.I64).val + vl.val) ∧
          ((1#i64 : Std.I64).val + vl.val) ≤
            Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 := by
        simp only [hmin, hmax, hone, hln]
        refine ⟨by omega, by have := hbl; omega⟩
      have key1 : (1#i64 : Std.I64) + vl = Result.ok (Std.I64.ofInt ((1#i64 : Std.I64).val + vl.val) hbnd1) :=
        add_ok_bounded (1#i64) vl hbnd1
      -- bound for (1 + vl) + vr
      have hbnd2 : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤
            ((Std.I64.ofInt _ hbnd1).val + vr.val) ∧
          ((Std.I64.ofInt _ hbnd1).val + vr.val) ≤
            Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 := by
        simp only [hmin, hmax]
        have hv1 := ofInt_val_eq _ hbnd1
        have hvln : vl.val = (nodeCount l : ℤ) := by rw [hvndef]; exact hln
        refine ⟨by rw [hv1, hvln, hone]; omega, by rw [hv1, hvln, hone]; have := hbound; simp only [nodeCount] at this; omega⟩
      have key2 : (Std.I64.ofInt _ hbnd1) + vr =
          Result.ok (Std.I64.ofInt ((Std.I64.ofInt _ hbnd1).val + vr.val) hbnd2) :=
        add_ok_bounded (Std.I64.ofInt _ hbnd1) vr hbnd2
      rw [count_nodes]
      simp only [hl, hr, Std.pure_bind]
      rw [key1]
      simp only [Std.pure_bind]
      rw [key2]
      congr 1
      have hv2 := ofInt_val_eq _ hbnd2
      apply IScalar.val_eq_imp
      simp only [hv2, hln, hrn, hone, ofInt_val_eq]
      simp only [nodeCount]
      omega

  /-- Whenever is_complete_tree(root) returns r = false, there exist heap indices j and k (defined by root index 1, left child 2*i, right child 2*i+1) such that 1 <= j < k, j is not the index of any node of root, and k is the index of some node of root.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_8 (root : Tree) (hroot : ValidTree root) :
      is_complete_tree root = Result.ok false →
        ∃ j k : Nat,
          1 ≤ j ∧ j < k ∧ j ∉ heapIndices root ∧ k ∈ heapIndices root := by
    intro hcomp
    obtain ⟨hn1, hn100, _⟩ := hroot
    -- nodeCount bound
    have hbound : nodeCount root ≤ 2 ^ 62 - 1 := by omega
    -- total value from count_nodes_eq
    have hcn := count_nodes_eq root hbound
    -- unfold is_complete_tree
    have hkey : check_complete root (1#i64)
        (Std.I64.ofInt (nodeCount root : ℤ)
          (by have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := rfl
              have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
              rw [hmin, hmax]; exact ⟨by omega, by omega⟩)) = Result.ok false := by
      have hunfold : is_complete_tree root =
          (do let total ← count_nodes root; check_complete root 1#i64 total) := rfl
      rw [hunfold, hcn] at hcomp
      simp only [Std.pure_bind] at hcomp
      exact hcomp
    -- bounds for check_complete_fwd
    have ht0 : (0 : ℤ) ≤ (Std.I64.ofInt (nodeCount root : ℤ)
        (by have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := rfl
            have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
            rw [hmin, hmax]; exact ⟨by omega, by omega⟩)).val := by
      have := ofInt_val_eq (nodeCount root : ℤ)
        (by have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := rfl
            have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
            rw [hmin, hmax]; exact ⟨by omega, by omega⟩)
      omega
    have htb : (Std.I64.ofInt (nodeCount root : ℤ)
        (by have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := rfl
            have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
            rw [hmin, hmax]; exact ⟨by omega, by omega⟩)).val ≤ 2 ^ 62 - 1 := by
      have := ofInt_val_eq (nodeCount root : ℤ)
        (by have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := rfl
            have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
            rw [hmin, hmax]; exact ⟨by omega, by omega⟩)
      omega
    set total : Std.I64 := Std.I64.ofInt (nodeCount root : ℤ)
        (by have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := rfl
            have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
            rw [hmin, hmax]; exact ⟨by omega, by omega⟩) with htotaldef
    have htotval : total.val = (nodeCount root : ℤ) := ofInt_val_eq _ _
    have htottot : total.toNat = nodeCount root := by
      have := toNat_cast_eq total ht0
      omega
    -- contrapositive of check_complete_fwd: not all indices bounded
    have hex : ∃ k ∈ heapIndices root, total.toNat < k := by
      by_contra hcon
      push_neg at hcon
      have hfwd : check_complete root (1#i64) total = Result.ok true := by
        apply check_complete_fwd root total (1#i64)
        · show (0#i64 : Std.I64).val ≤ (1#i64 : Std.I64).val
          have h0 : (0#i64 : Std.I64).val = 0 := rfl
          have h1 : (1#i64 : Std.I64).val = 1 := rfl
          omega
        · exact ht0
        · exact htb
        · intro j hj
          have hj1 : j ∈ heapIndices root := hj
          have := hcon j hj1
          omega
      rw [hkey] at hfwd
      simp at hfwd
    obtain ⟨k, hk_mem, hk_gt⟩ := hex
    -- pigeonhole: find j in Icc 1 k not in heapIndices
    set S := (heapIndices root).toFinset with hSdef
    have hcard_S : S.card ≤ (heapIndices root).length :=
      List.toFinset_card_le (heapIndices root)
    have hlen : (heapIndices root).length = nodeCount root := length_heapIndicesAux root 1
    have hcard_S' : S.card ≤ nodeCount root := by rw [hlen] at hcard_S; exact hcard_S
    have hk1 : 1 ≤ k := lt_of_le_of_lt (Nat.zero_le _) hk_gt
    have hk_le : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk1, le_refl k⟩
    have hnot_sub : ¬ (Finset.Icc 1 k ⊆ S) := by
      intro hsub
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨j, hj_mem, hj_notS⟩ := hnot_sub
    rw [Finset.mem_Icc] at hj_mem
    refine ⟨j, k, hj_mem.1, ?_, ?_, ?_⟩
    · -- j < k
      rcases lt_or_eq_of_le hj_mem.2 with hlt | heq
      · exact hlt
      · exfalso; subst heq; exact hj_notS (by rw [hSdef]; simp [hk_mem])
    · -- j ∉ heapIndices root
      intro hjh
      exact hj_notS (by rw [hSdef]; simp [hjh])
    · exact hk_mem

  theorem spec_8_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root), is_complete_tree root = Result.ok false →
          ∃ j k : Nat,
            1 ≤ j ∧ j < k ∧ j ∉ heapIndices root ∧ k ∈ heapIndices root) := by
    sorry

  /-- Whenever is_complete_tree(root) returns r = true, let h be the maximum depth of a node in root (the root has depth 0). Then h = floor(log2(n)), where n is the number of nodes. For every depth d with 0 <= d < h, the number of nodes at depth d is exactly 2^d. The number of nodes at depth h is n - (2^h - 1), and it satisfies 1 <= n - (2^h - 1) <= 2^h.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_9 (root : Tree) (hroot : ValidTree root) :
      is_complete_tree root = Result.ok true →
        let n := nodeCount root
        let h := height root
        h = Nat.log2 n ∧
          (∀ d : Nat, d < h → (nodesAtDepth root d).length = 2 ^ d) ∧
          (nodesAtDepth root h).length = n - (2 ^ h - 1) ∧
          1 ≤ n - (2 ^ h - 1) ∧ n - (2 ^ h - 1) ≤ 2 ^ h := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root), is_complete_tree root = Result.ok true →
          let n := nodeCount root
          let h := height root
          h = Nat.log2 n ∧
            (∀ d : Nat, d < h → (nodesAtDepth root d).length = 2 ^ d) ∧
            (nodesAtDepth root h).length = n - (2 ^ h - 1) ∧
            1 ≤ n - (2 ^ h - 1) ∧ n - (2 ^ h - 1) ≤ 2 ^ h) := by
    sorry

  end AegisSpec.IsCompleteTree
