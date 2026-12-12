import Aegis.IsCompleteTree.Code.Funs

/-
Proof of `spec_6` (check-completeness-of-a-binary-tree).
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

  -- key facts about IScalar arithmetic in the Result monad
  -- x + y reduces to tryMk of the sum of underlying ints
  theorem add_eq_tryMk (x y : Std.I64) :
      x + y = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val + y.val) := rfl

  -- tryMk of an in-bounds value is ok
  theorem tryMk_eq_ok (w : Int) (h : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 w = true) :
      ∃ m : Std.I64, Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 w = Result.ok m := by
    unfold Aeneas.Std.IScalar.tryMk
    rw [Aeneas.Std.IScalar.tryMkOpt]
    rw [dif_pos h]
    exact ⟨_, rfl⟩

  -- check_bounds for I64 holds for values in the obvious range
  theorem check_bounds_I64_eq_true (w : Int) (h1 : -2 ^ 63 ≤ w) (h2 : w < 2 ^ 63) :
      Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 w = true := by
    show decide (_ : _) = true
    rw [decide_eq_true_eq]
    constructor
    · simpa using h1
    · simpa using h2



  -- the value of a literal coerced into I64
  theorem cMin_I64 : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := by
    rfl
  theorem cMax_I64 : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by
    rfl

  theorem val_ofInt_lit (k : Int) (h1 : -2 ^ 63 ≤ k) (h2 : k < 2 ^ 63) :
      ((k#i64 : Std.I64)).val = k :=
    IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 k
      ⟨by rw [cMin_I64]; exact h1, by rw [cMax_I64]; omega⟩)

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
  theorem count_nodes_shape {t1 t2 : Tree} (hsame : SameShape t1 t2) :
      count_nodes t1 = count_nodes t2 := by
    match t1, t2, hsame with
    | .Null, .Null, _ => rfl
    | .Node _ l r, .Node _ l' r', ⟨hl, hr⟩ =>
      simp only [count_nodes]
      rw [count_nodes_shape hl, count_nodes_shape hr]

  theorem check_complete_shape {t1 t2 : Tree} (hsame : SameShape t1 t2)
      (index total : Std.I64) :
      check_complete t1 index total = check_complete t2 index total := by
    match t1, t2, hsame with
    | .Null, .Null, _ => rfl
    | .Node _ l r, .Node _ l' r', ⟨hl, hr⟩ =>
      simp only [check_complete]
      congr 1
      congr 1
      funext i
      congr 1
      · exact check_complete_shape hl i total
      · funext left_ok
        congr 1
        · congr 1
          funext i1
          exact check_complete_shape hr i1 total

  -- count_nodes computes the node count, for trees small enough to avoid overflow
  -- binding a tryMk value (in bounds) into the monad reduces to applying the continuation
  theorem tryMk_bind_ok (w : Int) (h : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 w = true)
      (v : Std.I64) (hv : v.val = w) (g : Std.I64 → Result Std.I64) :
      (do let i ← Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 w; g i) = g v := by
    unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos h]
    simp
    congr 1
    have hval : (Aeneas.Std.IScalar.ofIntCore w (IScalar.check_bounds_imp_inBounds h)).val = w :=
      IScalar.ofInt_val_eq (IScalar.check_bounds_imp_inBounds h)
    exact IScalar.val_eq_imp _ v (by rw [hval, hv])


  -- binding a value produced by `ok` applies the continuation
  theorem bind_ok_val {α β : Type*} (v : α) (g : α → Result β) :
      (do let y ← Result.ok v; g y) = g v := by
    simp

  -- tryMk of an in-bounds value equals ok of the corresponding I64
  theorem tryMk_eq_ok_val (w : Int) (h : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 w = true)
      (v : Std.I64) (hv : v.val = w) :
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 w = Result.ok v := by
    unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos h]
    show Result.ok (Aeneas.Std.IScalar.ofIntCore w (IScalar.check_bounds_imp_inBounds h)) = Result.ok v
    congr 1
    have hval : (Aeneas.Std.IScalar.ofIntCore w (IScalar.check_bounds_imp_inBounds h)).val = w :=
      IScalar.ofInt_val_eq (IScalar.check_bounds_imp_inBounds h)
    exact IScalar.val_eq_imp _ v (by rw [hval, hv])

  theorem count_nodes_eq_aux (t : Tree) :
      ∀ (hb : (nodeCount t : Int) < 2 ^ 63),
        count_nodes t = Result.ok ((nodeCount t : Int)#i64) := by
    induction t with
    | Null =>
      intro hb
      simp only [count_nodes, nodeCount]
      norm_num
    | Node v l r ihl ihr =>
      intro hb
      have hbl : (nodeCount l : Int) < 2 ^ 63 := by
        have : nodeCount l ≤ nodeCount (Tree.Node v l r) := by
          simp only [nodeCount]; omega
        omega
      have hbr : (nodeCount r : Int) < 2 ^ 63 := by
        have : nodeCount r ≤ nodeCount (Tree.Node v l r) := by
          simp only [nodeCount]; omega
        omega
      have hlb : -2 ^ 63 ≤ (nodeCount l : Int) ∧ (nodeCount l : Int) < 2 ^ 63 := by
        constructor
        · have : (0:Int) ≤ (nodeCount l : Int) := by positivity
          omega
        · have : nodeCount l ≤ nodeCount (Tree.Node v l r) := by
            simp only [nodeCount]; omega
          omega
      have hrb : -2 ^ 63 ≤ (nodeCount r : Int) ∧ (nodeCount r : Int) < 2 ^ 63 := by
        constructor
        · have : (0:Int) ≤ (nodeCount r : Int) := by positivity
          omega
        · have : nodeCount r ≤ nodeCount (Tree.Node v l r) := by
            simp only [nodeCount]; omega
          omega
      have hvl : ((nodeCount l : Int)#i64 : Std.I64).val = (nodeCount l : Int) :=
        val_ofInt_lit _ hlb.1 hlb.2
      have hvr : ((nodeCount r : Int)#i64 : Std.I64).val = (nodeCount r : Int) :=
        val_ofInt_lit _ hrb.1 hrb.2
      simp only [count_nodes]
      rw [ihl hbl, ihr hbr]
      -- reduce the binds over ok
      simp
      -- goal: (do let i1 ← 1#i64 + (nodeCount l)#i64; i1 + (nodeCount r)#i64) = ok (nodeCount Node)
      -- the defining identity for the node count
      have hN : (nodeCount (Tree.Node v l r) : Int)
          = (nodeCount l : Int) + (nodeCount r : Int) + 1 := by
        simp only [nodeCount]; push_cast; omega
      have hl0 : (0:Int) ≤ (nodeCount l : Int) := by positivity
      have hr0 : (0:Int) ≤ (nodeCount r : Int) := by positivity
      -- the value 1 + nodeCount l (as (1#i64).val + nodeCount l) is in bounds
      have hval1 : (1#i64 : Std.I64).val = 1 := by norm_num
      have hsum_bounds : -2 ^ 63 ≤ ((1 : Int) + (nodeCount l : Int))
          ∧ ((1 : Int) + (nodeCount l : Int)) < 2 ^ 63 := by
        constructor
        · omega
        · omega
      -- rewrite the first sum as a tryMk, then reduce the bind
      rw [add_eq_tryMk, hval1, hvl]
      set a : Std.I64 := (((1 : Int) + (nodeCount l : Int)) : Int)#i64 with ha_def
      have ha_val : a.val = (1 : Int) + (nodeCount l : Int) :=
        val_ofInt_lit _ (by omega) (by omega)
      rw [tryMk_eq_ok_val _ (check_bounds_I64_eq_true _ hsum_bounds.1 hsum_bounds.2) a ha_val]
      rw [bind_ok_val]
      -- goal: a + ((nodeCount r)#i64) = ok ((nodeCount Node)#i64)
      have hsum2_bounds : -2 ^ 63 ≤ (a.val + (nodeCount r : Int))
          ∧ (a.val + (nodeCount r : Int)) < 2 ^ 63 := by
        rw [ha_val]
        constructor
        · omega
        · omega
      rw [add_eq_tryMk, hvr]
      rw [tryMk_eq_ok_val _ (check_bounds_I64_eq_true _ hsum2_bounds.1 hsum2_bounds.2)
        (((nodeCount (Tree.Node v l r)) : Int)#i64)
        (by rw [ha_val, val_ofInt_lit _ (by omega) (by omega)]; omega)]

  theorem count_nodes_eq (t : Tree) (hb : (nodeCount t : Int) < 2 ^ 63) :
      count_nodes t = Result.ok ((nodeCount t : Int)#i64) :=
    count_nodes_eq_aux t hb

  theorem check_complete_exists (t : Tree) :
      ∀ (index total : Std.I64), (0:Int) ≤ index.val → total.val < 2 ^ 62 →
        ∃ b : Bool, check_complete t index total = Result.ok b := by
    induction t with
    | Null =>
      intro index total hlb htotal
      refine ⟨true, ?_⟩
      simp only [check_complete]
    | Node v l r ihl ihr =>
      intro index total hlb htotal
      by_cases hgt : index > total
      · refine ⟨false, ?_⟩
        simp only [check_complete]
        rw [if_pos hgt]
      · simp only [check_complete]
        rw [if_neg hgt]
        -- index ≤ total, so index.val < 2^62, arithmetic in bounds
        have hle : index ≤ total := by
          by_contra hc
          exact hgt (not_le.mp hc)
        have hidx : index.val ≤ total.val := hle
        have hidxlt : index.val < 2 ^ 62 := lt_of_le_of_lt hidx htotal
        -- the doubled index value, as a literal, is in bounds
        have hdbl_bounds : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (index.val * 2) = true := by
          apply check_bounds_I64_eq_true
          · nlinarith
          · nlinarith
        -- the literal value v = index*2
        set v : Std.I64 := ((index.val * 2 : Int)#i64) with hv_def
        have hvval : v.val = index.val * 2 :=
          val_ofInt_lit _ (by nlinarith) (by nlinarith)
        -- rewrite the first bind: tryMk (index*2) = ok v, then reduce bind on ok
        rw [show (index * 2#i64) = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (index.val * 2) from rfl,
            tryMk_eq_ok_val (index.val * 2) hdbl_bounds v hvval]
        rw [bind_ok_val]
        -- now goal: ∃ b, (let left_ok ← check_complete l v total; ...) = ok b
        have hvnn : (0:Int) ≤ v.val := by rw [hvval]; nlinarith
        obtain ⟨bl, hbl⟩ := ihl v total hvnn htotal
        rw [hbl, bind_ok_val]
        -- goal: ∃ b, (if bl then (do let i1 ← v + 1#i64; ...) else ok false) = ok b
        by_cases hbl' : bl = true
        · -- left ok; recurse right with v+1
          rw [if_pos hbl']
          -- goal: ∃ b, (do let i1 ← v + 1#i64; check_complete r i1 total) = ok b
          have hv1_bounds : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (v.val + 1) = true := by
            apply check_bounds_I64_eq_true
            · have hvnn : (0:Int) ≤ v.val := by rw [hvval]; nlinarith
              omega
            · omega
          set w : Std.I64 := ((v.val + 1 : Int)#i64) with hw_def
          have hvnn2 : (0:Int) ≤ v.val := by rw [hvval]; nlinarith
          have hwval : w.val = v.val + 1 :=
            val_ofInt_lit _ (by omega) (by omega)
          rw [show (v + 1#i64) = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (v.val + 1) from rfl,
              tryMk_eq_ok_val (v.val + 1) hv1_bounds w hwval]
          have hwnn : (0:Int) ≤ w.val := by rw [hwval]; omega
          obtain ⟨br, hbr⟩ := ihr w total hwnn htotal
          rw [bind_ok_val]
          exact ⟨br, hbr⟩
        · -- left not ok
          rw [if_neg hbl']
          exact ⟨false, rfl⟩

  theorem is_complete_tree_exists (t : Tree) (hroot : ValidTree t) :
      ∃ r : Bool, is_complete_tree t = Result.ok r := by
    have hcount : nodeCount t ≤ 100 := hroot.2.1
    have hb : (nodeCount t : Int) < 2 ^ 63 := by
      have : (0:Int) ≤ (nodeCount t : Int) := by positivity
      omega
    have hn : count_nodes t = Result.ok ((nodeCount t : Int)#i64) := count_nodes_eq t hb
    have hlb : (0:Int) ≤ ((1#i64 : Std.I64).val) := by norm_num
    have htotal : (((nodeCount t : Int)#i64)).val < 2 ^ 62 := by
      have hval : (((nodeCount t : Int)#i64)).val = (nodeCount t : Int) :=
        val_ofInt_lit _ (by have : (0:Int) ≤ (nodeCount t : Int) := Int.natCast_nonneg _; omega)
          (by omega)
      rw [hval]
      have : (nodeCount t : Int) ≤ 100 := by exact_mod_cast hcount
      have : (0:Int) ≤ (nodeCount t : Int) := Int.natCast_nonneg _
      omega
    obtain ⟨b, hb2⟩ := check_complete_exists t 1#i64 ((nodeCount t : Int)#i64) hlb htotal
    refine ⟨b, ?_⟩
    simp only [is_complete_tree]
    rw [hn]
    simp
    exact hb2

  theorem is_complete_tree_shape {t1 t2 : Tree} (hsame : SameShape t1 t2) :
      is_complete_tree t1 = is_complete_tree t2 := by
    simp only [is_complete_tree]
    rw [count_nodes_shape hsame]
    congr 1
    funext total
    exact check_complete_shape hsame 1#i64 total



  theorem spec_6 (root root2 : Tree) (hroot : ValidTree root)
      (hroot2 : ValidTree root2) (hsame : SameShape root root2) :
      ∃ r r2 : Bool,
        is_complete_tree root = Result.ok r ∧
          is_complete_tree root2 = Result.ok r2 ∧ r = r2 := by
    obtain ⟨b, hb⟩ := is_complete_tree_exists root hroot
    refine ⟨b, b, hb, ?_, rfl⟩
    rw [← is_complete_tree_shape hsame]; exact hb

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

  /-- Whenever is_complete_tree(root) returns r = false, there exist heap indices j and k (defined by root index 1, left child 2*i, right child 2*i+1) such that 1 <= j < k, j is not the index of any node of root, and k is the index of some node of root.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_8 (root : Tree) (hroot : ValidTree root) :
      is_complete_tree root = Result.ok false →
        ∃ j k : Nat,
          1 ≤ j ∧ j < k ∧ j ∉ heapIndices root ∧ k ∈ heapIndices root := by
    sorry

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
