import Aegis.IsCompleteTree.Code.Funs

/-
Proof of `spec_7` (check-completeness-of-a-binary-tree).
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

  set_option maxRecDepth 100000 in
  open Aeneas.Std in
  theorem i64_add (n m : Nat) (hn : n ≤ 9223372036854775807) (hm : m ≤ 9223372036854775807)
      (hnm : n + m ≤ 9223372036854775807) :
      ((n#i64 + m#i64 : Result Std.I64)) = Result.ok ((n + m : Nat)#i64) := by
    have hmin : (-9223372036854775808 : Int) ≤ (n : Int) + (m : Int) := by omega
    have hmax : ((n : Int) + (m : Int)) < 9223372036854775808 := by omega
    have hb : IScalar.check_bounds IScalarTy.I64 ((n : Int) + (m : Int)) = true := by
      simp only [IScalar.check_bounds, decide_eq_true_eq]
      constructor
      · simpa using hmin
      · simpa using hmax
    have key : IScalar.tryMk IScalarTy.I64 ((n : Int) + (m : Int)) =
        Result.ok (Aeneas.Std.IScalar.ofIntCore ((n : Int) + (m : Int))
          ⟨by simpa using hmin, by simpa using hmax⟩) := by
      rw [show IScalar.tryMk IScalarTy.I64 ((n : Int) + (m : Int)) =
            Result.ofOption (IScalar.tryMkOpt IScalarTy.I64 ((n : Int) + (m : Int)))
              Error.integerOverflow from rfl]
      rw [show IScalar.tryMkOpt IScalarTy.I64 ((n : Int) + (m : Int)) =
            Option.some (Aeneas.Std.IScalar.ofIntCore ((n : Int) + (m : Int))
              ⟨by simpa using hmin, by simpa using hmax⟩) from by
            simp only [IScalar.tryMkOpt, hb, dite_eq_left]]
      rfl
    have hboundn : (-9223372036854775808 : Int) ≤ (n : Int) ∧ (n : Int) < 9223372036854775808 :=
      ⟨by omega, by omega⟩
    have hboundm : (-9223372036854775808 : Int) ≤ (m : Int) ∧ (m : Int) < 9223372036854775808 :=
      ⟨by omega, by omega⟩
    have hvaln : (n#i64 : Std.I64).val = (n : Int) := by
      apply IScalar.ofInt_val_eq
    have hvalm : (m#i64 : Std.I64).val = (m : Int) := by
      apply IScalar.ofInt_val_eq
    show ((n#i64 : Std.I64).add (m#i64)) = Result.ok ((n + m : Nat)#i64)
    rw [show ((n#i64 : Std.I64).add (m#i64)) =
          IScalar.tryMk IScalarTy.I64 ((n#i64 : Std.I64).val + (m#i64 : Std.I64).val) from rfl]
    rw [hvaln, hvalm, key]
    rfl
  set_option maxRecDepth 100000 in
  open Aeneas.Std in
  theorem i64_one_add (m : Nat) (hm : m ≤ 9223372036854775807)
      (h1m : 1 + m ≤ 9223372036854775807) :
      ((1#i64 + m#i64 : Result Std.I64) = Result.ok ((1 + m : Nat)#i64)) := by
    have := i64_add 1 m (by norm_num) hm (by omega)
    convert this using 2
  theorem i64_ofNat_eq (n m : Nat) (hn : n ≤ 9223372036854775807) (h : n = m) :
      (n#i64 : Std.I64) = (m#i64 : Std.I64) := by
    subst h; rfl
  open Aegis.IsCompleteTree in
  theorem count_nodes_eq (t : Tree) (B : Nat) (hB : nodeCount t ≤ B) (hBbound : B ≤ 9223372036854775807) :
      count_nodes t = Result.ok ((nodeCount t : Nat)#i64) := by
    have hmax : IScalar.cMax IScalarTy.I64 = 9223372036854775807 := rfl
    have hmin : IScalar.cMin IScalarTy.I64 = -9223372036854775808 := rfl
    cases t with
    | Null =>
        show count_nodes Tree.Null = _
        simp only [count_nodes, nodeCount]
        rfl
    | Node v l r =>
        have hl : nodeCount l ≤ B := le_trans (by simp only [nodeCount]; omega) hB
        have hr : nodeCount r ≤ B := le_trans (by simp only [nodeCount]; omega) hB
        have hstruct : nodeCount (Tree.Node v l r) = nodeCount l + nodeCount r + 1 := rfl
        rw [count_nodes, count_nodes_eq l B hl (by omega), count_nodes_eq r B hr (by omega)]
        simp only [bind_ok]
        rw [i64_one_add (nodeCount l) (by omega) (by omega)]
        simp only [bind_ok]
        rw [i64_add (1 + nodeCount l) (nodeCount r) (by omega) (by omega) (by omega)]
        show Result.ok ((1 + nodeCount l + nodeCount r : Nat)#i64) =
            Result.ok ((nodeCount l + nodeCount r + 1 : Nat)#i64)
        exact congrArg Result.ok (i64_ofNat_eq (1 + nodeCount l + nodeCount r)
          (nodeCount l + nodeCount r + 1) (by omega) (by omega))

  set_option maxRecDepth 100000 in
  open Aeneas.Std in
  theorem i64_val_inj {x y : Std.I64} (h : x.val = y.val) : x = y := by
    cases x with
    | mk xv => cases y with
      | mk yv =>
        exact IScalar.val_eq_imp _ _ h
  set_option maxRecDepth 100000 in
  open Aeneas.Std in
  theorem i64_mul_ok (n : Nat) (hn : n ≤ 9223372036854775807) (h2n : 2 * n ≤ 9223372036854775807) :
      ((n#i64 * 2#i64 : Result (IScalar IScalarTy.I64)) = Result.ok ((2 * n : Nat)#i64)) := by
    have hmax : IScalar.cMax IScalarTy.I64 = 9223372036854775807 := rfl
    have hmin : IScalar.cMin IScalarTy.I64 = -9223372036854775808 := rfl
    have hvaln : (n#i64 : Std.I64).val = (n : Int) := by apply IScalar.ofInt_val_eq
    have hval2 : (2#i64 : Std.I64).val = (2 : Int) := by apply IScalar.ofInt_val_eq
    show ((n#i64 : Std.I64).mul (2#i64)) = Result.ok ((2 * n : Nat)#i64)
    rw [show ((n#i64 : Std.I64).mul (2#i64)) =
        IScalar.tryMk IScalarTy.I64 ((n#i64 : Std.I64).val * (2#i64 : Std.I64).val) from rfl]
    rw [hvaln, hval2]
    have hmin' : (-9223372036854775808 : Int) ≤ (n : Int) * 2 := by omega
    have hmax' : ((n : Int) * 2) < 9223372036854775808 := by omega
    have hb : IScalar.check_bounds IScalarTy.I64 ((n : Int) * 2) = true := by
      simp only [IScalar.check_bounds, decide_eq_true_eq]
      constructor
      · simpa using hmin'
      · simpa using hmax'
    have key : IScalar.tryMk IScalarTy.I64 ((n : Int) * 2) =
        Result.ok (Aeneas.Std.IScalar.ofIntCore ((n : Int) * 2)
          ⟨by simpa using hmin', by simpa using hmax'⟩) := by
      rw [show IScalar.tryMk IScalarTy.I64 ((n : Int) * 2) =
            Result.ofOption (IScalar.tryMkOpt IScalarTy.I64 ((n : Int) * 2))
              Error.integerOverflow from rfl]
      rw [show IScalar.tryMkOpt IScalarTy.I64 ((n : Int) * 2) =
            Option.some (Aeneas.Std.IScalar.ofIntCore ((n : Int) * 2)
              ⟨by simpa using hmin', by simpa using hmax'⟩) from by
            simp only [IScalar.tryMkOpt, hb, dite_eq_left]]
      rfl
    rw [key]
    apply congrArg
    apply i64_val_inj
    rw [show ((2 * n : Nat)#i64 : Std.I64) =
        Aeneas.Std.IScalar.ofIntCore ((2 * n : Nat) : Int)
          ⟨by simp; omega, by simp; omega⟩ from rfl]
    rw [IScalar.ofInt_val_eq, IScalar.ofInt_val_eq]
    push_cast
    ring

  open Aegis.IsCompleteTree in
  theorem check_complete_indices (t : Tree) (i total : Nat)
      (hi : 1 ≤ i) (hi_b : i ≤ 9223372036854775807) (htotal_b : total ≤ 9223372036854775807)
      (hdbl : 2 * total + 1 ≤ 9223372036854775807)
      (h : check_complete t (i#i64) (total#i64) = Result.ok true) :
      ∀ j ∈ heapIndicesAux t i, 1 ≤ j ∧ j ≤ total := by
    cases t with
    | Null => simp [heapIndicesAux] at *
    | Node v l r =>
        rw [check_complete] at h
        split at h
        · simp at h
        · -- else branch: do-block reducing indices
          rename_i hcond
          have hI : (i#i64 : Std.I64) ≤ (total#i64 : Std.I64) := not_lt.mp hcond
          have hit : i ≤ total := by
            have hle : (i : Int) ≤ (total : Int) := by
              have h2 := hI
              unfold Aeneas.Std.instLEIScalar at h2
              simpa using h2
            omega
          rw [i64_mul_ok i hi_b (by omega)] at h
          simp only [bind_ok] at h
          -- extract left result must be ok true
          have hl : check_complete l ((2 * i : Nat)#i64) (total#i64) = Result.ok true := by
            cases hc : check_complete l ((2 * i : Nat)#i64) (total#i64) with
            | ret lo =>
              cases lo with
              | true => rfl
              | false => exact absurd h (by simp_all)
            | div => exact absurd h (by simp_all)
            | vis e => exact absurd h (by simp_all)
          -- now the right result
          have hr : check_complete r ((2 * i + 1 : Nat)#i64) (total#i64) = Result.ok true := by
            rw [hl] at h
            have hadd : (((2 * i : Nat)#i64 + 1#i64 : Result Std.I64))
                = Result.ok (((2 * i + 1 : Nat)#i64)) := by
              have := i64_add (2 * i) 1 (by omega) (by norm_num) (by omega)
              simpa using this
            rw [hadd] at h
            simp only [bind_ok] at h
            cases hc2 : check_complete r ((2 * i + 1 : Nat)#i64) (total#i64) with
            | ret bo =>
              cases bo with
              | true => rfl
              | false => exact absurd h (by simp_all)
            | div => exact absurd h (by simp_all)
            | vis ee => exact absurd h (by simp_all)
          -- now assemble membership
          intro j hj
          simp only [heapIndicesAux, List.mem_cons, List.mem_append] at hj
          rcases hj with rfl | hjl | hjr
          · exact ⟨hi, hit⟩
          · exact check_complete_indices l (2 * i) total (by omega) (by omega) htotal_b (by omega) hl j hjl
          · exact check_complete_indices r (2 * i + 1) total (by omega) (by omega) htotal_b (by omega) hr j hjr

  /-- Whenever is_complete_tree(root) returns r = true, every node of root has a heap index i (root index 1, left child of index i has index 2*i, right child has index 2*i+1) satisfying 1 <= i <= n. Equivalently, no node has heap index greater than n.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_7 (root : Tree) (hroot : ValidTree root) :
      is_complete_tree root = Result.ok true →
        ∀ i : Nat, i ∈ heapIndices root → 1 ≤ i ∧ i ≤ nodeCount root := by
    intro hcomp i hi
    rw [is_complete_tree, count_nodes_eq root 100 hroot.2.1 (by norm_num)] at hcomp
    simp only [bind_ok] at hcomp
    have hcb : nodeCount root ≤ 9223372036854775807 := le_trans hroot.2.1 (by norm_num)
    have hdbl : 2 * nodeCount root + 1 ≤ 9223372036854775807 := by
      have := hroot.2.1
      omega
    have hi' := check_complete_indices root 1 (nodeCount root) (by norm_num)
      (by omega) hcb hdbl hcomp
    have := hi' i hi
    exact this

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
