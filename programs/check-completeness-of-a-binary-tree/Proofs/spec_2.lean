import Aegis.IsCompleteTree.Code.Funs

/-
Proof of `spec_2` (check-completeness-of-a-binary-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsCompleteTree.is_complete_tree`

LeetCode problem `check-completeness-of-a-binary-tree`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

/-! ### Helper lemmas for the Aeneas `Result`-based computations -/


/-- Recovering the integer value of `ofIntCore n` for a nonnegative `n` in range. -/
private theorem val_ofIntCore_nonneg (n : ℤ) (hn : (0 : ℤ) ≤ n) (h : n < (2 : ℤ) ^ 63) :
    (Aeneas.Std.IScalar.val (ty := IScalarTy.I64)
      (Aeneas.Std.IScalar.ofIntCore n ⟨by
        have h64 : IScalarTy.I64.numBits = 64 := rfl
        rw [h64]; omega, by
        have h64 : IScalarTy.I64.numBits = 64 := rfl
        rw [h64]; omega⟩) : ℤ) = n := by
  unfold Aeneas.Std.IScalar.val Aeneas.Std.IScalar.ofIntCore
  show BitVec.toInt ⟨(n % 2 ^ IScalarTy.I64.numBits).toNat, _⟩ = n
  have h64 : IScalarTy.I64.numBits = 64 := rfl
  simp only [h64]
  have he : n % 2 ^ 64 = n := Int.emod_eq_of_lt hn (by omega)
  have hpos : (0 : ℤ) < 2 ^ 64 := by norm_num
  have hnatlt : (n % 2 ^ 64).toNat < 2 ^ 64 := by
    have := Int.emod_lt_of_pos n (show (0:ℤ) < 2^64 by norm_num)
    have hge := Int.emod_nonneg n (show (2:ℤ)^64 ≠ 0 by norm_num)
    omega
  have hmeq : (((⟨(n % 2 ^ 64).toNat, hnatlt⟩ : BitVec 64)).toNat : ℤ) = n := by
    show ((n % 2 ^ 64).toNat : ℤ) = n
    rw [he, Int.toNat_of_nonneg hn]
  have hlt : 2 * (((⟨(n % 2 ^ 64).toNat, hnatlt⟩ : BitVec 64)).toNat) < 2 ^ 64 := by
    have : (((⟨(n % 2 ^ 64).toNat, hnatlt⟩ : BitVec 64)).toNat : ℤ) = n := hmeq
    omega
  rw [BitVec.toInt_eq_toNat_of_lt hlt]
  omega

/-- Scalar addition returns `ok z` with `z` whose value is the sum, when in range and nonneg. -/
private theorem scalar_add_val_ok (x y : Std.I64)
    (h0 : (0 : ℤ) ≤ ((x : ℤ) + (y : ℤ)))
    (h : ((x : ℤ) + (y : ℤ)) < (2 ^ 63 : ℤ)) :
    ∃ z, (x + y : Result (IScalar IScalarTy.I64)) = Result.ok z
      ∧ ((z : ℤ) = (x : ℤ) + (y : ℤ)) := by
  show ∃ z, (x.add y : Result (IScalar IScalarTy.I64)) = Result.ok z ∧ _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 ((x : ℤ) + (y : ℤ)) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    have h64 : IScalarTy.I64.numBits = 64 := rfl
    rw [h64, decide_eq_true_eq]
    constructor <;> omega
  rw [dif_pos hb]
  refine ⟨_, rfl, ?_⟩
  exact val_ofIntCore_nonneg ((x : ℤ) + (y : ℤ)) h0 (by omega)

/-- Scalar multiplication returns `ok z` with `z` whose value is the product, when in range and nonneg. -/
private theorem scalar_mul_val_ok (x y : Std.I64)
    (h0 : (0 : ℤ) ≤ ((x : ℤ) * (y : ℤ)))
    (h : ((x : ℤ) * (y : ℤ)) < (2 ^ 63 : ℤ)) :
    ∃ z, (x * y : Result (IScalar IScalarTy.I64)) = Result.ok z
      ∧ ((z : ℤ) = (x : ℤ) * (y : ℤ)) := by
  show ∃ z, (x.mul y : Result (IScalar IScalarTy.I64)) = Result.ok z ∧ _
  unfold Aeneas.Std.IScalar.mul Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 ((x : ℤ) * (y : ℤ)) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    have h64 : IScalarTy.I64.numBits = 64 := rfl
    rw [h64, decide_eq_true_eq]
    constructor <;> omega
  rw [dif_pos hb]
  refine ⟨_, rfl, ?_⟩
  exact val_ofIntCore_nonneg ((x : ℤ) * (y : ℤ)) h0 (by omega)

/-- `bind` over a `Result.ok` reduces to the body. -/
private theorem bind_ok_reduces {α : Type} {β : Type} (a : α) (f : α → Result β) :
    (Aeneas.Std.Result.ok a >>= f) = f a := by
  simpa using Std.pure_bind a f

/-- Order on `Std.I64` is preserved by the coercion to `ℤ`. -/
private theorem int64_le_toInt {a b : Std.I64} (h : a ≤ b) :
    ((a : ℤ)) ≤ ((b : ℤ)) :=
  (IScalar.le_equiv a b).mp h

/-- Bind over `ok` in the Aeneas `Result` monad reduces to the body. -/
private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Aeneas.Std.Result.ok a) >>= f) = f a := by
  simp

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
    -- A "good" tree is one whose node count is bounded and whose values are bounded.
    have hc : ∀ (t : Tree), nodeCount t ≤ 100 → valuesBounded t →
        ∃ b : Std.I64, count_nodes t = Result.ok b ∧ (b : ℤ) = ((nodeCount t : Nat) : ℤ) := by
      intro t
      induction t with
      | Null =>
        intro _ _
        refine ⟨0#i64, ?_, ?_⟩
        · show count_nodes Tree.Null = Result.ok _; simp [count_nodes]
        · show ((0#i64 : Std.I64) : ℤ) = ((nodeCount Tree.Null : Nat) : ℤ)
          simp only [nodeCount]; norm_num
      | Node v l r ihl ihr =>
        intro hcount hval
        have hvl : nodeCount l ≤ 100 := by
          simp only [nodeCount] at hcount ⊢; omega
        have hvr : nodeCount r ≤ 100 := by
          simp only [nodeCount] at hcount ⊢; omega
        obtain ⟨bl, hbl, hblval⟩ := ihl hvl hval.2.2.1
        obtain ⟨br, hbr, hbrval⟩ := ihr hvr hval.2.2.2
        have h1 : ((1#i64 : IScalar IScalarTy.I64) : ℤ) = 1 := by decide
        simp only [count_nodes]
        rw [hbl, hbr]
        obtain ⟨z1, hz1eq, hz1val⟩ := scalar_add_val_ok (1#i64) bl (by rw [h1]; omega) (by rw [h1]; omega)
        obtain ⟨z2, hz2eq, hz2val⟩ := scalar_add_val_ok z1 br (by omega) (by omega)
        refine ⟨z2, ?_, ?_⟩
        · simp [hz1eq, hz2eq]
        · -- value equals nodeCount
          rw [hz2val, hz1val, h1, hblval, hbrval]
          have hnc : ((nodeCount (Tree.Node v l r) : Nat) : ℤ)
              = (nodeCount l : ℤ) + (nodeCount r : ℤ) + 1 := by
            simp only [nodeCount]; push_cast; ring
          rw [hnc]
          push_cast
          omega
    have hcc : ∀ (t : Tree) (idx total : Std.I64),
        nodeCount t ≤ 100 → valuesBounded t →
        (1#i64 : Std.I64) ≤ idx → idx ≤ total → total ≤ 100#i64 →
        ∃ b : Bool, check_complete t idx total = Result.ok b := by
      intro t
      induction t with
      | Null =>
        intro idx total _ _ _ _ _
        exact ⟨true, show check_complete Tree.Null idx total = Result.ok _ by simp [check_complete]⟩
      | Node v l r ihl ihr =>
        intro idx total hcount hval hidx1 hidxtotal htotal100
        have h2 : ((2#i64 : IScalar IScalarTy.I64) : ℤ) = 2 := by decide
        have h1z : ((1#i64 : IScalar IScalarTy.I64) : ℤ) = 1 := by decide
        have h2z : ((2#i64 : IScalar IScalarTy.I64) : ℤ) = 2 := by decide
        have h100z : (((100#i64 : Std.I64)) : ℤ) = 100 := by decide
        have hidx1z : (1:ℤ) ≤ (idx:ℤ) := by
          have := int64_le_toInt hidx1; rwa [h1z] at this
        have hidtz : (idx:ℤ) ≤ (total:ℤ) := int64_le_toInt hidxtotal
        have htotz : (total:ℤ) ≤ 100 := by
          have := int64_le_toInt htotal100; rwa [h100z] at this
        -- range facts for the children indices (no overflow since total ≤ 100)
        have hidx2_nonneg : (0:ℤ) ≤ (idx:ℤ) * 2 := by positivity
        have hidx2_lt : (idx:ℤ) * 2 < (2 ^ 63 : ℤ) := by nlinarith [hidtz, htotz]
        have hidx2p_nonneg : (0:ℤ) ≤ (idx:ℤ) * 2 + 1 := by positivity
        have hidx2p_lt : (idx:ℤ) * 2 + 1 < (2 ^ 63 : ℤ) := by nlinarith [hidtz, htotz]
        simp only [check_complete]
        by_cases hcond : idx > total
        · refine ⟨false, ?_⟩
          rw [if_pos hcond]
        · rw [if_neg hcond]
          -- reduce first bind: idx * 2#i64 = ok z1, with z1 = idx * 2
          obtain ⟨z1, hz1eq, hz1val⟩ := scalar_mul_val_ok idx (2#i64) hidx2_nonneg hidx2_lt
          have hz1val' : (z1:ℤ) = (idx:ℤ) * 2 := by rw [hz1val, h2z]
          have hz1ge : (1:ℤ) ≤ (z1:ℤ) := by rw [hz1val']; omega
          rw [hz1eq]
          simp only [bind_ok]
          -- now: ∃ b, (do let lo ← check_complete l z1 total; ...) = ok b
          by_cases hz1tot : z1 ≤ total
          · -- left child is in range; recurse on it
            obtain ⟨bl, hblb⟩ := ihl z1 total (by
              simp only [nodeCount] at hcount ⊢; omega) hval.2.2.1
              ((IScalar.le_equiv (1#i64) z1).mpr (by rw [h1z]; exact hz1ge))
              ((IScalar.le_equiv z1 total).mpr hz1tot) htotal100
            rw [hblb]
            simp only [bind_ok]
            by_cases hblt : bl = true
            · -- left complete: recurse on right child with z2 = idx*2+1
              rw [if_pos hblt]
              obtain ⟨z2, hz2eq, hz2val⟩ := scalar_add_val_ok z1 (1#i64)
                (by rw [hz1val']; omega) (by rw [hz1val']; nlinarith [hidtz, htotz])
              rw [hz2eq]
              simp only [bind_ok]
              -- now: ∃ b, check_complete r z2 total = ok b
              have hz2val' : (z2:ℤ) = (idx:ℤ) * 2 + 1 := by rw [hz2val, h1z, hz1val']
              have hz2ge : (1:ℤ) ≤ (z2:ℤ) := by rw [hz2val']; omega
              by_cases hz2tot : z2 ≤ total
              · obtain ⟨br, hbrb⟩ := ihr z2 total (by
                  simp only [nodeCount] at hcount ⊢; omega) hval.2.2.2
                  ((IScalar.le_equiv (1#i64) z2).mpr (by rw [h1z]; exact hz2ge))
                  ((IScalar.le_equiv z2 total).mpr hz2tot) htotal100
                exact ⟨br, hbrb⟩
              · -- right child index too big: result depends on whether r is Null
                have hr_gt : total < z2 := not_le.mp hz2tot
                cases r with
                | Null => exact ⟨true, by simp [check_complete]⟩
                | Node v' l' r' =>
                    exact ⟨false, by simp only [check_complete, if_pos hr_gt]⟩
            · -- left not complete
              rw [if_neg hblt]
              exact ⟨false, rfl⟩
          · -- left child index too big: result depends on whether l is Null
            have hlt : total < z1 := not_le.mp hz1tot
            cases l with
            | Null =>
              -- left returns true; proceed to right child with z2 = z1 + 1
              simp only [check_complete, bind_ok, if_pos]
              -- now: ∃ b, check_complete r (z1 + 1#i64) total = ok b
              obtain ⟨z2, hz2eq, hz2val⟩ := scalar_add_val_ok z1 (1#i64)
                (by rw [hz1val']; omega) (by rw [hz1val']; nlinarith [hidtz, htotz])
              rw [hz2eq]
              simp only [bind_ok]
              have hz2val' : (z2:ℤ) = (idx:ℤ) * 2 + 1 := by rw [hz2val, h1z, hz1val']
              have hz2ge : (1:ℤ) ≤ (z2:ℤ) := by rw [hz2val']; omega
              by_cases hz2tot : z2 ≤ total
              · obtain ⟨br, hbrb⟩ := ihr z2 total (by
                  simp only [nodeCount] at hcount ⊢; omega) hval.2.2.2
                  ((IScalar.le_equiv (1#i64) z2).mpr (by rw [h1z]; exact hz2ge))
                  ((IScalar.le_equiv z2 total).mpr hz2tot) htotal100
                exact ⟨br, hbrb⟩
              · have hr_gt : total < z2 := not_le.mp hz2tot
                cases r with
                | Null => exact ⟨true, by simp [check_complete]⟩
                | Node v'' l'' r'' =>
                    exact ⟨false, by simp only [check_complete, if_pos hr_gt]⟩
            | Node v' l' r' =>
              simp only [check_complete, if_pos hlt]
              simp only [bind_ok]
              exact ⟨false, rfl⟩
    -- Extract the total count from `hc`.
    set total : Std.I64 := (hc root hroot.2.1 hroot.2.2).choose with htotaldef
    have htotal : count_nodes root = Result.ok total :=
      (hc root hroot.2.1 hroot.2.2).choose_spec.1
    -- total ≤ 100 in Std.I64
    have htotal100 : total ≤ (100#i64 : Std.I64) := by
      have hbvval : ((total : Std.I64) : ℤ) = ((nodeCount root : Nat) : ℤ) :=
        (hc root hroot.2.1 hroot.2.2).choose_spec.2
      have h100z : (((100#i64 : Std.I64)) : ℤ) = 100 := by decide
      have htotlt : (total : ℤ) ≤ ((100#i64 : Std.I64) : ℤ) := by
        rw [hbvval]
        have hle : (nodeCount root : ℤ) ≤ 100 := by
          have : (nodeCount root : ℤ) ≤ ((100 : Nat) : ℤ) := by exact_mod_cast hroot.2.1
          simpa using this
        rw [h100z]; omega
      exact (IScalar.le_equiv total (100#i64)).mpr htotlt
    have hbvval : ((total : Std.I64) : ℤ) = ((nodeCount root : Nat) : ℤ) :=
      (hc root hroot.2.1 hroot.2.2).choose_spec.2
    have htotal_pos : (1:ℤ) ≤ (total : ℤ) := by
      rw [hbvval]
      have : (1:ℤ) ≤ ((nodeCount root : Nat) : ℤ) := by exact_mod_cast hroot.1
      simpa using this
    obtain ⟨b, hb⟩ := hcc root 1#i64 total hroot.2.1 hroot.2.2 (by decide) (by
      have h1z : ((1#i64 : IScalar IScalarTy.I64) : ℤ) = 1 := by decide
      exact (IScalar.le_equiv (1#i64) total).mpr (by rw [h1z]; exact htotal_pos)) htotal100
    refine ⟨b, ?_⟩
    show is_complete_tree root = _
    unfold is_complete_tree
    rw [htotal]
    simpa using hb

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
