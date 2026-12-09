import Aegis.MaxPathSum.Code.Funs

/-
Proof of `spec_16` (binary-tree-maximum-path-sum).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.MaxPathSum.max_path_sum`

LeetCode problem `binary-tree-maximum-path-sum`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.MaxPathSum

open Aegis.MaxPathSum

def nodeVal : Tree → Int
  | .Null => 0
  | .Node v _ _ => v.val

def nodeVals : Tree → List Int
  | .Null => []
  | .Node v l r => v.val :: (nodeVals l ++ nodeVals r)

def nodeCount : Tree → Nat
  | .Null => 0
  | .Node _ l r => nodeCount l + nodeCount r + 1

def SizeOk (t : Tree) : Prop := 1 ≤ nodeCount t ∧ nodeCount t ≤ 30000

def ValsInRange (t : Tree) : Prop := ∀ x ∈ nodeVals t, -1000 ≤ x ∧ x ≤ 1000

def ValsNonneg (t : Tree) : Prop := ∀ x ∈ nodeVals t, 0 ≤ x

def ValsNonpos (t : Tree) : Prop := ∀ x ∈ nodeVals t, x ≤ 0

def ValsEq (t : Tree) (c : Int) : Prop := ∀ x ∈ nodeVals t, x = c

def sumVals (t : Tree) : Int := (nodeVals t).sum

def sumPosVals (t : Tree) : Int := ((nodeVals t).filter (fun x => decide (0 < x))).sum

def listMax : List Int → Int
  | [] => 0
  | x :: xs => xs.foldl max x

def maxNodeVal (t : Tree) : Int := listMax (nodeVals t)

def mirror : Tree → Tree
  | .Null => .Null
  | .Node v l r => .Node v (mirror r) (mirror l)

def IsChain : Tree → Prop
  | .Null => True
  | .Node _ l r => (l = .Null ∨ r = .Null) ∧ IsChain l ∧ IsChain r

def chainVals : Tree → List Int
  | .Null => []
  | .Node v .Null r => v.val :: chainVals r
  | .Node v l _ => v.val :: chainVals l

inductive DownChain : Tree → List Tree → Prop where
  | null : DownChain .Null []
  | left {v : I64} {l r : Tree} {rest : List Tree} :
      DownChain l rest → DownChain (.Node v l r) (.Node v l r :: rest)
  | right {v : I64} {l r : Tree} {rest : List Tree} :
      DownChain r rest → DownChain (.Node v l r) (.Node v l r :: rest)

inductive IsSimplePath : Tree → List Tree → Prop where
  | left {v : I64} {l r : Tree} {p : List Tree} :
      IsSimplePath l p → IsSimplePath (.Node v l r) p
  | right {v : I64} {l r : Tree} {p : List Tree} :
      IsSimplePath r p → IsSimplePath (.Node v l r) p
  | through {v : I64} {l r : Tree} {L R : List Tree} :
      DownChain l L → DownChain r R →
      IsSimplePath (.Node v l r) (L.reverse ++ .Node v l r :: R)

def pathSum (p : List Tree) : Int := (p.map nodeVal).sum

def IsMaxPathSum (t : Tree) (s : Int) : Prop :=
  (∃ p, IsSimplePath t p ∧ pathSum p = s) ∧ ∀ p, IsSimplePath t p → pathSum p ≤ s

def nodeAt : Tree → List Bool → Option Tree
  | .Null, _ => none
  | .Node v l r, [] => some (.Node v l r)
  | .Node _ l _, false :: rest => nodeAt l rest
  | .Node _ _ r, true :: rest => nodeAt r rest

def swapAt : Tree → List Bool → Tree
  | .Null, _ => .Null
  | .Node v l r, [] => .Node v r l
  | .Node v l r, false :: rest => .Node v (swapAt l rest) r
  | .Node v l r, true :: rest => .Node v l (swapAt r rest)

def IsSwapOf (root root' : Tree) : Prop :=
  ∃ pos : List Bool, (∃ u : Tree, nodeAt root pos = some u) ∧ swapAt root pos = root'

def SameShape : Tree → Tree → Prop
  | .Null, .Null => True
  | .Node _ l r, .Node _ l' r' => SameShape l l' ∧ SameShape r r'
  | _, _ => False

def PointwiseLE : Tree → Tree → Prop
  | .Null, .Null => True
  | .Node v l r, .Node v' l' r' => v.val ≤ v'.val ∧ PointwiseLE l l' ∧ PointwiseLE r r'
  | _, _ => False

def height : Tree → Nat
  | .Null => 0
  | .Node _ l r => max (height l) (height r) + 1

def maxPathLen : Tree → Nat
  | .Null => 0
  | .Node _ l r => max (max (maxPathLen l) (maxPathLen r)) (height l + height r + 1)

def segSums (l : List Int) : List Int :=
  (List.range l.length).flatMap fun i =>
    (List.range (l.length - i)).map fun k => ((l.drop i).take (k + 1)).sum

def maxSegSum (l : List Int) : Int := listMax (segSums l)

def T1 (v : Int) (t : Tree) : Prop :=
  ∃ w : I64, w.val = v ∧ t = .Node w .Null .Null

def T2a (a b : Int) (t : Tree) : Prop :=
  ∃ wa wb : I64, wa.val = a ∧ wb.val = b ∧ t = .Node wa (.Node wb .Null .Null) .Null

def T2b (a b : Int) (t : Tree) : Prop :=
  ∃ wa wb : I64, wa.val = a ∧ wb.val = b ∧ t = .Node wa .Null (.Node wb .Null .Null)

def T3 (a b c : Int) (t : Tree) : Prop :=
  ∃ wa wb wc : I64,
    wa.val = a ∧ wb.val = b ∧ wc.val = c ∧
      t = .Node wa (.Node wb .Null .Null) (.Node wc .Null .Null)

/-- The function returns a result r (it does not fail), and r is the maximum path sum of root. The maximum path sum is defined as follows: a non-empty simple path is a finite sequence p_0,...,p_k with k >= 0 of pairwise distinct nodes of root such that for every i with 0 <= i < k, p_i and p_{i+1} are a parent and a child in root in either order; its sum is val(p_0)+...+val(p_k), where val(n) is the integer stored at node n. The maximum is taken over all such non-empty simple paths in root. Single-node paths are allowed, paths need not pass through the designated root, and empty paths are not allowed.
  Preconditions: root is a finite binary tree (Tree) with at least one node and at most 30000 nodes, and every node value is an integer in [-1000, 1000]. -/
theorem spec_1 (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root) :
    ∃ r : I64, max_path_sum root = ok r ∧ IsMaxPathSum root r.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root), ∃ r : I64, max_path_sum root = ok r ∧ IsMaxPathSum root r.val) := by
  sorry

/-- For every such root, the function returns a result (a successful Result carrying an i64); it never fails by overflow, by panic, by an out-of-bounds access, or by returning an error.
  Preconditions: root is a finite binary tree with at least one node and at most 30000 nodes, and every node value is an integer in [-1000, 1000]. -/
theorem spec_2 (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root) :
    ∃ r : I64, max_path_sum root = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root), ∃ r : I64, max_path_sum root = ok r) := by
  sorry

/-- Whenever the function returns a result r, there exists a non-empty simple path P in root whose node-value sum is r. Here a simple path is a finite sequence p_0,...,p_k with k >= 0 of pairwise distinct nodes of root such that for every i with 0 <= i < k, p_i and p_{i+1} are a parent and a child in root in either order; its node-value sum is val(p_0)+...+val(p_k).
  Preconditions: root is a finite binary tree with at least one node and at most 30000 nodes, and every node value is an integer in [-1000, 1000]. -/
theorem spec_3 (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root) :
    ∀ r : I64, max_path_sum root = ok r → ∃ p : List Tree, IsSimplePath root p ∧ pathSum p = r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root), ∀ r : I64, max_path_sum root = ok r → ∃ p : List Tree, IsSimplePath root p ∧ pathSum p = r.val) := by
  sorry

/-- Whenever the function returns a result r, for every non-empty simple path P in root, the sum of val(n) over all nodes n on P is at most r. Here a simple path is a finite sequence p_0,...,p_k with k >= 0 of pairwise distinct nodes of root such that for every i with 0 <= i < k, p_i and p_{i+1} are a parent and a child in root in either order.
  Preconditions: root is a finite binary tree with at least one node and at most 30000 nodes, and every node value is an integer in [-1000, 1000]. -/
theorem spec_4 (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root) :
    ∀ r : I64, max_path_sum root = ok r → ∀ p : List Tree, IsSimplePath root p → pathSum p ≤ r.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root), ∀ r : I64, max_path_sum root = ok r → ∀ p : List Tree, IsSimplePath root p → pathSum p ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, r is at most the sum of val(n) over all nodes n of root whose value is positive (this sum is 0 if root has no positive-valued node).
  Preconditions: root is a finite binary tree with at least one node and at most 30000 nodes, and every node value is an integer in [-1000, 1000]. -/
theorem spec_5 (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root) :
    ∀ r : I64, max_path_sum root = ok r → r.val ≤ sumPosVals root := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root), ∀ r : I64, max_path_sum root = ok r → r.val ≤ sumPosVals root) := by
  sorry

/-- The function returns a result r and r = v.
  Preconditions: root is exactly Node(v, Null, Null) for some integer v with -1000 <= v <= 1000. -/
theorem spec_6 (root : Tree) (v : Int) (hvlo : -1000 ≤ v) (hvhi : v ≤ 1000)
    (hroot : T1 v root) :
    ∃ r : I64, max_path_sum root = ok r ∧ r.val = v := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (root : Tree) (v : Int) (hvlo : -1000 ≤ v) (hvhi : v ≤ 1000)
    (hroot : T1 v root), ∃ r : I64, max_path_sum root = ok r ∧ r.val = v) := by
  sorry

/-- Whenever the function returns a result r, r = max(a, b, a+b), where max is the maximum of the three mathematical integers.
  Preconditions: root is either Node(a, Node(b, Null, Null), Null) or Node(a, Null, Node(b, Null, Null)), where -1000 <= a <= 1000 and -1000 <= b <= 1000. -/
theorem spec_7 (root : Tree) (a b : Int)
    (halo : -1000 ≤ a) (hahi : a ≤ 1000) (hblo : -1000 ≤ b) (hbhi : b ≤ 1000)
    (hroot : T2a a b root ∨ T2b a b root) :
    ∀ r : I64, max_path_sum root = ok r → r.val = max a (max b (a + b)) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (root : Tree) (a b : Int)
    (halo : -1000 ≤ a) (hahi : a ≤ 1000) (hblo : -1000 ≤ b) (hbhi : b ≤ 1000)
    (hroot : T2a a b root ∨ T2b a b root), ∀ r : I64, max_path_sum root = ok r → r.val = max a (max b (a + b))) := by
  sorry

/-- Whenever the function returns a result r, r = max(a, b, c, a+b, a+c, a+b+c), where max is over the six listed mathematical integers.
  Preconditions: root is exactly Node(a, Node(b, Null, Null), Node(c, Null, Null)) for integers a,b,c in [-1000, 1000]. -/
theorem spec_8 (root : Tree) (a b c : Int)
    (halo : -1000 ≤ a) (hahi : a ≤ 1000) (hblo : -1000 ≤ b) (hbhi : b ≤ 1000)
    (hclo : -1000 ≤ c) (hchi : c ≤ 1000) (hroot : T3 a b c root) :
    ∀ r : I64, max_path_sum root = ok r →
      r.val = max a (max b (max c (max (a + b) (max (a + c) (a + b + c))))) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (root : Tree) (a b c : Int)
    (halo : -1000 ≤ a) (hahi : a ≤ 1000) (hblo : -1000 ≤ b) (hbhi : b ≤ 1000)
    (hclo : -1000 ≤ c) (hchi : c ≤ 1000) (hroot : T3 a b c root), ∀ r : I64, max_path_sum root = ok r →
      r.val = max a (max b (max c (max (a + b) (max (a + c) (a + b + c)))))) := by
  sorry

/-- Whenever the function returns a result r, r equals the maximum of val(n) over all nodes n of root.
  Preconditions: root is a finite binary tree with at least one node and at most 30000 nodes, every node value is in [-1000, 1000], and every node value is at most 0. -/
theorem spec_9 (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root)
    (hnonpos : ValsNonpos root) :
    ∀ r : I64, max_path_sum root = ok r → r.val = maxNodeVal root := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root)
    (hnonpos : ValsNonpos root), ∀ r : I64, max_path_sum root = ok r → r.val = maxNodeVal root) := by
  sorry

/-- The function returns a result r and r equals the sum of val(n) over all nodes n of root.
  Preconditions: root is a finite binary tree with at least one node and at most 30000 nodes, every node value is in [-1000, 1000], every node value is at least 0, and root is a chain: every node has at most one non-Null child. -/
theorem spec_10 (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root)
    (hnonneg : ValsNonneg root) (hchain : IsChain root) :
    ∃ r : I64, max_path_sum root = ok r ∧ r.val = sumVals root := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root)
    (hnonneg : ValsNonneg root) (hchain : IsChain root), ∃ r : I64, max_path_sum root = ok r ∧ r.val = sumVals root) := by
  sorry

/-- Whenever max_path_sum(root) returns a result r and max_path_sum(mirror(root)) returns a result r', we have r = r'.
  Preconditions: root is a finite binary tree with at least one node and at most 30000 nodes, and every node value is an integer in [-1000, 1000]. Define mirror(root) recursively by mirror(Null) = Null and mirror(Node(v,l,r)) = Node(v,mirror(r),mirror(l)). -/
theorem spec_11 (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root) :
    ∀ r r' : I64, max_path_sum root = ok r → max_path_sum (mirror root) = ok r' →
      r.val = r'.val := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root), ∀ r r' : I64, max_path_sum root = ok r → max_path_sum (mirror root) = ok r' →
      r.val = r'.val) := by
  sorry

/-- Whenever max_path_sum(root) returns a result r and max_path_sum(root') returns a result r', we have r = r'.
  Preconditions: root is a finite binary tree with at least one node and at most 30000 nodes, every node value is in [-1000, 1000], and root' is any tree obtained from root by choosing one node u of root and swapping its left and right subtrees, with all other nodes and edges unchanged. -/
theorem spec_12 (root root' : Tree) (hsize : SizeOk root) (hvals : ValsInRange root)
    (hswap : IsSwapOf root root') :
    ∀ r r' : I64, max_path_sum root = ok r → max_path_sum root' = ok r' →
      r.val = r'.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (root root' : Tree) (hsize : SizeOk root) (hvals : ValsInRange root)
    (hswap : IsSwapOf root root'), ∀ r r' : I64, max_path_sum root = ok r → max_path_sum root' = ok r' →
      r.val = r'.val) := by
  sorry

/-- Whenever the function returns a result r, r = max(a, b, c, a+b, b+c, a+b+c), where max is over the six listed mathematical integers.
  Preconditions: root is a chain with exactly three nodes, and a,b,c are its node values in top-to-bottom order, with -1000 <= a <= 1000, -1000 <= b <= 1000, and -1000 <= c <= 1000. -/
theorem spec_13 (root : Tree) (a b c : Int)
    (halo : -1000 ≤ a) (hahi : a ≤ 1000) (hblo : -1000 ≤ b) (hbhi : b ≤ 1000)
    (hclo : -1000 ≤ c) (hchi : c ≤ 1000)
    (hchain : IsChain root) (hcount : nodeCount root = 3)
    (hvals : chainVals root = [a, b, c]) :
    ∀ r : I64, max_path_sum root = ok r →
      r.val = max a (max b (max c (max (a + b) (max (b + c) (a + b + c))))) := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (root : Tree) (a b c : Int)
    (halo : -1000 ≤ a) (hahi : a ≤ 1000) (hblo : -1000 ≤ b) (hbhi : b ≤ 1000)
    (hclo : -1000 ≤ c) (hchi : c ≤ 1000)
    (hchain : IsChain root) (hcount : nodeCount root = 3)
    (hvals : chainVals root = [a, b, c]), ∀ r : I64, max_path_sum root = ok r →
      r.val = max a (max b (max c (max (a + b) (max (b + c) (a + b + c)))))) := by
  sorry

/-- Whenever the function returns a result r, r = c * L, where L is the maximum number of nodes in a non-empty simple path in root. Here a simple path is a finite sequence p_0,...,p_k with k >= 0 of pairwise distinct nodes of root such that consecutive nodes are parent and child in either order.
  Preconditions: root is a finite binary tree with at least one node and at most 30000 nodes, and there is an integer c with 1 <= c <= 1000 such that every node value equals c. -/
theorem spec_14 (root : Tree) (c : Int) (hsize : SizeOk root) (hvals : ValsInRange root)
    (hc1 : 1 ≤ c) (hc2 : c ≤ 1000) (hconst : ValsEq root c) :
    ∀ r : I64, max_path_sum root = ok r → r.val = c * (maxPathLen root : Int) := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (root : Tree) (c : Int) (hsize : SizeOk root) (hvals : ValsInRange root)
    (hc1 : 1 ≤ c) (hc2 : c ≤ 1000) (hconst : ValsEq root c), ∀ r : I64, max_path_sum root = ok r → r.val = c * (maxPathLen root : Int)) := by
  sorry

/-- Whenever the function returns a result r, r = max_{1 <= i <= j <= n} (a_i + ... + a_j), the maximum over all non-empty contiguous segments of the chain, computed as mathematical integers.
  Preconditions: root is a finite binary tree with at least one node and at most 30000 nodes, every node value is in [-1000, 1000], and root is a chain. Let a_1,...,a_n be the node values in top-to-bottom order (n >= 1). -/
theorem spec_15 (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root)
    (hchain : IsChain root) :
    ∀ r : I64, max_path_sum root = ok r → r.val = maxSegSum (chainVals root) := by
  sorry

theorem spec_15_neg :
    ¬ (∀ (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root)
    (hchain : IsChain root), ∀ r : I64, max_path_sum root = ok r → r.val = maxSegSum (chainVals root)) := by
  sorry

end AegisSpec.MaxPathSum

section -- inlined from Aegis.MaxPathSum.Code.Helpers

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.MaxPathSum

/-! ### Reduction of monadic I64 arithmetic -/

theorem tryMk_in_range (x : Int) (h1 : -(2:Int)^63 ≤ x) (h2 : x < 2^63) :
    ∃ z : Std.I64, Aeneas.Std.IScalar.tryMk IScalarTy.I64 x = ok z ∧ z.val = x := by
  have hcb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 x = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    norm_num [Int.lt_iff_add_one_le]
    omega
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) x ⟨h1,h2⟩, ?_, ?_⟩
  · unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    simp only [hcb, dif_pos]
    rfl
  · simp only [IScalar.ofInt_val_eq]

/-- Monadic addition of two I64s whose Int sum is in range equals `ok` of that sum. -/
theorem add_eq_ok (a b : Std.I64)
    (h1 : -(2:Int)^63 < a.val + b.val) (h2 : a.val + b.val < 2^63) :
    ∃ z : Std.I64, (a + b : Result Std.I64) = ok z ∧ z.val = a.val + b.val := by
  have heq : (a + b : Result Std.I64)
      = Aeneas.Std.IScalar.tryMk IScalarTy.I64 (a.val + b.val) := by
    unfold instHAddIScalarResult IScalar.add; rfl
  obtain ⟨z, hz, hzv⟩ := tryMk_in_range (a.val + b.val) (by omega) (by omega)
  exact ⟨z, by rw [heq]; exact hz, hzv⟩

/-! ### Int-valued characterizations of `gain` and `best` -/

/-- Int-valued gain, matching the monadic computation. -/
def gVal : Tree → Int
  | .Null => 0
  | .Node v l r => v.val + max (max (gVal l) (gVal r)) 0

/-- Int-valued best, matching the monadic computation. -/
def bVal : Tree → Int
  | .Null => -1000000000000
  | .Node v l r =>
      max ((v.val + max (gVal l) 0) + (max (gVal r) 0)) (max (bVal l) (bVal r))

/-- Number of nodes. -/
def tSize : Tree → Nat
  | .Null => 0
  | .Node _ l r => tSize l + tSize r + 1

/-- Every node value has absolute value at most 1000. -/
def AllValsBound : Tree → Prop
  | .Null => True
  | .Node v l r => (|v.val| ≤ 1000) ∧ AllValsBound l ∧ AllValsBound r

theorem gVal_abs_bound (t : Tree) (h : AllValsBound t) : |gVal t| ≤ 1000 * tSize t := by
  induction t with
  | Null => simp [gVal, tSize]
  | Node v l r ihl ihr =>
    simp only [gVal]
    obtain ⟨hv, hl, hr⟩ := h
    have hl' : |gVal l| ≤ 1000 * tSize l := ihl hl
    have hr' : |gVal r| ≤ 1000 * tSize r := ihr hr
    rw [abs_le] at hl' hr' ⊢
    set M := max (max (gVal l) (gVal r)) 0 with hM
    have hMlb : (0:Int) ≤ M := le_max_right _ _
    have hMub : M ≤ 1000 * tSize l + 1000 * tSize r := by
      rw [hM]
      apply max_le
      · apply max_le <;> omega
      · positivity
    simp only [tSize]
    push_cast
    rw [abs_le] at hv
    omega

theorem bVal_abs_bound (t : Tree) (h : AllValsBound t) :
    |bVal t| ≤ 1000 * tSize t + 1000000000000 := by
  induction t with
  | Null => simp [bVal, tSize]
  | Node v l r ihl ihr =>
    simp only [bVal]
    obtain ⟨hv, hl, hr⟩ := h
    have hl' : |gVal l| ≤ 1000 * tSize l := gVal_abs_bound l hl
    have hr' : |gVal r| ≤ 1000 * tSize r := gVal_abs_bound r hr
    have hbl : |bVal l| ≤ 1000 * tSize l + 1000000000000 := ihl hl
    have hbr : |bVal r| ≤ 1000 * tSize r + 1000000000000 := ihr hr
    rw [abs_le] at hl' hr' hbl hbr ⊢
    have hgl0 : (0:Int) ≤ max (gVal l) 0 := le_max_right _ _
    have hgr0 : (0:Int) ≤ max (gVal r) 0 := le_max_right _ _
    have hglb : max (gVal l) 0 ≤ 1000 * tSize l := by have := hl'.2; omega
    have hgrb : max (gVal r) 0 ≤ 1000 * tSize r := by have := hr'.2; omega
    simp only [tSize]
    push_cast
    rw [abs_le] at hv
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ (le_max_left _ _)
      omega
    · apply max_le <;> omega

/-! ### Characterization of `gain` and `best` -/

theorem gain_eq (t : Tree) (h : AllValsBound t)
    (hsize : (1000 * tSize t : Int) < 2^63) :
    ∃ z : Std.I64, gain t = ok z ∧ z.val = gVal t ∧
      -(1000 * tSize t : Int) ≤ z.val ∧ z.val ≤ (1000 * tSize t : Int) := by
  induction t with
  | Null =>
    refine ⟨0#i64, by simp [gain], ?_, ?_, ?_⟩ <;> simp [gVal, tSize]
  | Node v l r ihl ihr =>
    obtain ⟨hv, hlr⟩ := h
    rw [abs_le] at hv
    have hts : (tSize (Tree.Node v l r) : Int) = (tSize l : Int) + (tSize r : Int) + 1 := by
      simp only [tSize]; push_cast; ring
    have hsl : (1000 * tSize l : Int) < 2^63 := by omega
    have hsr : (1000 * tSize r : Int) < 2^63 := by omega
    obtain ⟨gl, hgl, hglv, hgl1, hgl2⟩ := ihl hlr.1 hsl
    obtain ⟨gr, hgr, hgrv, hgr1, hgr2⟩ := ihr hlr.2 hsr
    simp only [gain, hgl, hgr]
    simp only [bind_ok]
    unfold max_i64 positive
    rcases lt_or_ge gl gr with hlt | hge
    · -- gl < gr ⇒ best_child = gr
      have hltv : gl.val < gr.val := (IScalar.lt_equiv gl gr).mp hlt
      rw [if_neg (by simpa using hlt)]
      simp only [bind_ok]
      rcases lt_or_ge (0#i64) gr with hpos | hnonpos
      · -- gr > 0, i = gr
        have hgr0pos : (0:Int) < gr.val := (IScalar.lt_equiv (0#i64) gr).mp hpos
        rw [if_pos hpos]
        simp only [bind_ok]
        obtain ⟨z, hzeq, hzv⟩ := add_eq_ok v gr (by omega) (by omega)
        refine ⟨z, ?_, ?_, ?_, ?_⟩
        · exact hzeq
        · rw [hzv]; simp only [gVal]
          have hle1 : gVal l ≤ gVal r := by rw [← hglv, ← hgrv]; omega
          have hgr0 : (0:Int) ≤ gVal r := by rw [← hgrv]; exact le_of_lt hgr0pos
          have heqmax : max (max (gVal l) (gVal r)) 0 = gr.val := by
            rw [max_eq_right hle1, max_eq_left hgr0, ← hgrv]
          rw [heqmax]
        · simp only [tSize]; push_cast; omega
        · simp only [tSize]; push_cast; omega
      · -- gr ≤ 0, i = 0
        have hgrn : gr.val ≤ 0 := (IScalar.le_equiv gr (0#i64)).mp hnonpos
        rw [if_neg (by simpa using hnonpos)]
        simp only [bind_ok]
        have h0 : (0#i64).val = 0 := rfl
        obtain ⟨z, hzeq, hzv⟩ := add_eq_ok v (0#i64) (by omega) (by omega)
        refine ⟨z, ?_, ?_, ?_, ?_⟩
        · exact hzeq
        · rw [hzv]; simp only [gVal]
          have hle1 : gVal l ≤ gVal r := by rw [← hglv, ← hgrv]; omega
          have hle2 : gVal r ≤ 0 := by rw [← hgrv]; exact hgrn
          have heqmax : max (max (gVal l) (gVal r)) 0 = 0 := by
            rw [max_eq_right hle1, max_eq_right hle2]
          rw [heqmax]; simp
        · simp only [tSize]; push_cast; rw [hzv, h0]; omega
        · simp only [tSize]; push_cast; rw [hzv, h0]; omega
    · -- gl ≥ gr ⇒ best_child = gl
      have hgev : gr.val ≤ gl.val := (IScalar.le_equiv gr gl).mp hge
      rw [if_pos hge]
      simp only [bind_ok]
      rcases lt_or_ge (0#i64) gl with hpos | hnonpos
      · -- gl > 0, i = gl
        have hgl0pos : (0:Int) < gl.val := (IScalar.lt_equiv (0#i64) gl).mp hpos
        rw [if_pos hpos]
        simp only [bind_ok]
        obtain ⟨z, hzeq, hzv⟩ := add_eq_ok v gl (by omega) (by omega)
        refine ⟨z, ?_, ?_, ?_, ?_⟩
        · exact hzeq
        · rw [hzv]; simp only [gVal]
          have hle1 : gVal r ≤ gVal l := by rw [← hglv, ← hgrv]; omega
          have hgl0 : (0:Int) ≤ gVal l := by rw [← hglv]; exact le_of_lt hgl0pos
          have heqmax : max (max (gVal l) (gVal r)) 0 = gl.val := by
            rw [max_eq_left hle1, max_eq_left hgl0, ← hglv]
          rw [heqmax]
        · simp only [tSize]; push_cast; omega
        · simp only [tSize]; push_cast; omega
      · -- gl ≤ 0, i = 0
        have hgln : gl.val ≤ 0 := (IScalar.le_equiv gl (0#i64)).mp hnonpos
        rw [if_neg (by simpa using hnonpos)]
        simp only [bind_ok]
        have h0 : (0#i64).val = 0 := rfl
        obtain ⟨z, hzeq, hzv⟩ := add_eq_ok v (0#i64) (by omega) (by omega)
        refine ⟨z, ?_, ?_, ?_, ?_⟩
        · exact hzeq
        · rw [hzv]; simp only [gVal]
          have hle1 : gVal r ≤ gVal l := by rw [← hglv, ← hgrv]; omega
          have hle2 : gVal l ≤ 0 := by rw [← hglv]; exact hgln
          have heqmax : max (max (gVal l) (gVal r)) 0 = 0 := by
            rw [max_eq_left hle1, max_eq_right hle2]
          rw [heqmax]; simp
        · simp only [tSize]; push_cast; rw [hzv, h0]; omega
        · simp only [tSize]; push_cast; rw [hzv, h0]; omega

/-! ### Reductions of `positive` and `max_i64` -/

theorem positive_eq (x : Std.I64) :
    ∃ z : Std.I64, positive x = ok z ∧ z.val = max x.val 0 := by
  unfold positive
  rcases lt_or_ge (0#i64) x with hpos | hnonpos
  · have hx0 : (0:Int) < x.val := (IScalar.lt_equiv (0#i64) x).mp hpos
    rw [if_pos hpos]
    exact ⟨x, rfl, by rw [max_eq_left (le_of_lt hx0)]⟩
  · have hx0 : x.val ≤ 0 := (IScalar.le_equiv x (0#i64)).mp hnonpos
    rw [if_neg (by simpa using hnonpos)]
    exact ⟨0#i64, rfl, by rw [max_eq_right hx0]; rfl⟩

theorem max_i64_eq (a b : Std.I64) :
    ∃ z : Std.I64, max_i64 a b = ok z ∧ z.val = max a.val b.val := by
  unfold max_i64
  rcases lt_or_ge a b with hlt | hge
  · have hval : a.val < b.val := (IScalar.lt_equiv a b).mp hlt
    rw [if_neg (by simpa using hlt)]
    exact ⟨b, rfl, by rw [max_eq_right (le_of_lt hval)]⟩
  · have hval : b.val ≤ a.val := (IScalar.le_equiv b a).mp hge
    rw [if_pos hge]
    exact ⟨a, rfl, by rw [max_eq_left hval]⟩

/-! ### Characterization of `best` -/

theorem best_eq (t : Tree) (h : AllValsBound t)
    (hsize : (1000 * tSize t : Int) < 2^63) :
    ∃ z : Std.I64, best t = ok z ∧ z.val = bVal t := by
  induction t with
  | Null =>
    refine ⟨NEG, by simp [best], ?_⟩
    show (NEG).val = bVal Tree.Null
    simp only [bVal]
    norm_num [NEG]
  | Node v l r ihl ihr =>
    obtain ⟨hv, hlr⟩ := h
    rw [abs_le] at hv
    have hts : (tSize (Tree.Node v l r) : Int) = (tSize l : Int) + (tSize r : Int) + 1 := by
      simp only [tSize]; push_cast; ring
    have hsl : (1000 * tSize l : Int) < 2^63 := by omega
    have hsr : (1000 * tSize r : Int) < 2^63 := by omega
    obtain ⟨gl, hgl, hglv, _, _⟩ := gain_eq l hlr.1 hsl
    obtain ⟨gr, hgr, hgrv, _, _⟩ := gain_eq r hlr.2 hsr
    obtain ⟨bl, hbl, hblv⟩ := ihl hlr.1 hsl
    obtain ⟨br, hbr, hbrv⟩ := ihr hlr.2 hsr
    simp only [best, hgl, hgr, hbl, hbr, bind_ok]
    -- reduce positive gl, positive gr
    obtain ⟨pl, hpl, hplv⟩ := positive_eq gl
    obtain ⟨pr, hpr, hprv⟩ := positive_eq gr
    rw [hpl, hpr]
    simp only [bind_ok]
    -- bounds on pl, pr
    have hpl_lo : (0:Int) ≤ pl.val := by rw [hplv]; exact le_max_right _ _
    have hpl_hi : pl.val ≤ 1000 * tSize l := by
      rw [hplv]; apply max_le <;> omega
    have hpr_lo : (0:Int) ≤ pr.val := by rw [hprv]; exact le_max_right _ _
    have hpr_hi : pr.val ≤ 1000 * tSize r := by
      rw [hprv]; apply max_le <;> omega
    have hvlo : (-1000:Int) ≤ v.val := hv.1
    have hvhi : v.val ≤ 1000 := hv.2
    -- step 1: v + pl
    obtain ⟨w1, hw1, hw1v⟩ := add_eq_ok v pl (by omega) (by omega)
    simp only [bind_ok, hw1]
    -- step 2: w1 + pr
    obtain ⟨w2, hw2, hw2v⟩ := add_eq_ok w1 pr (by omega) (by omega)
    simp only [bind_ok, hw2]
    -- step 3: max_i64 bl br
    obtain ⟨w3, hw3, hw3v⟩ := max_i64_eq bl br
    simp only [bind_ok, hw3]
    -- step 4: max_i64 w2 w3
    obtain ⟨w4, hw4, hw4v⟩ := max_i64_eq w2 w3
    refine ⟨w4, hw4, ?_⟩
    rw [hw4v, hw2v, hw3v]
    simp only [bVal]
    rw [hw1v, hplv, hprv, ← hglv, ← hgrv, ← hblv, ← hbrv]

/-! ### Monotonicity of `gVal` and `bVal` -/

/-- Shape compatibility (copy of `SameShape`). -/
inductive SS : Tree → Tree → Prop
  | null : SS Tree.Null Tree.Null
  | node {v v' : I64} {l r l' r' : Tree} (hl : SS l l') (hr : SS r r') :
      SS (Tree.Node v l r) (Tree.Node v' l' r')

/-- Pointwise value domination (copy of `PointwiseLE`). -/
inductive PL : Tree → Tree → Prop
  | null : PL Tree.Null Tree.Null
  | node {v v' : I64} {l r l' r' : Tree} (hv : v.val ≤ v'.val)
      (hl : PL l l') (hr : PL r r') : PL (Tree.Node v l r) (Tree.Node v' l' r')

theorem gVal_mono : ∀ (t t' : Tree), SS t t' → PL t t' → gVal t ≤ gVal t' := by
  intro t t' h
  induction h with
  | null => intro _; simp [gVal]
  | node hl hr ihl ihr =>
    intro hv
    rename_i v v' l r l' r'
    cases hv with
    | node hvle hpl hpr =>
      simp only [gVal]
      have hcl : gVal l ≤ gVal l' := ihl hpl
      have hcr : gVal r ≤ gVal r' := ihr hpr
      have h1 : max (gVal l) (gVal r) ≤ max (gVal l') (gVal r') := max_le_max hcl hcr
      omega

theorem bVal_mono : ∀ (t t' : Tree), SS t t' → PL t t' → bVal t ≤ bVal t' := by
  intro t t' h
  induction h with
  | null => intro _; simp [bVal]
  | node hl hr ihl ihr =>
    intro hv
    rename_i v v' l r l' r'
    cases hv with
    | node hvle hpl hpr =>
      simp only [bVal]
      have hgl : gVal l ≤ gVal l' := gVal_mono l l' hl hpl
      have hgr : gVal r ≤ gVal r' := gVal_mono r r' hr hpr
      have hcl : bVal l ≤ bVal l' := ihl hpl
      have hcr : bVal r ≤ bVal r' := ihr hpr
      have h1 : max (gVal l) 0 ≤ max (gVal l') 0 := max_le_max hgl (le_refl 0)
      have h2 : max (gVal r) 0 ≤ max (gVal r') 0 := max_le_max hgr (le_refl 0)
      apply max_le_max
      · omega
      · exact max_le_max hcl hcr

end Aegis.MaxPathSum

end -- Aegis.MaxPathSum.Code.Helpers

namespace AegisSpec.MaxPathSum
open Aegis.MaxPathSum

/-- `SameShape` implies shape compatibility in `Dev`. -/
theorem SS_of_SameShape (t t' : Tree) (h : SameShape t t') : Aegis.MaxPathSum.SS t t' := by
  match t, t', h with
  | .Null, .Null, _ => exact Aegis.MaxPathSum.SS.null
  | .Node _ l r, .Node _ l' r', ⟨hl, hr⟩ =>
    exact Aegis.MaxPathSum.SS.node (SS_of_SameShape l l' hl) (SS_of_SameShape r r' hr)

/-- `PointwiseLE` implies pointwise domination in `Dev`. -/
theorem PL_of_PointwiseLE (t t' : Tree) (h : PointwiseLE t t') : Aegis.MaxPathSum.PL t t' := by
  match t, t', h with
  | .Null, .Null, _ => exact Aegis.MaxPathSum.PL.null
  | .Node v l r, .Node v' l' r', ⟨hv, hl, hr⟩ =>
    exact Aegis.MaxPathSum.PL.node hv (PL_of_PointwiseLE l l' hl) (PL_of_PointwiseLE r r' hr)

/-- `tSize` agrees with `nodeCount`. -/
theorem tSize_eq_nodeCount (t : Tree) : Aegis.MaxPathSum.tSize t = nodeCount t := by
  induction t with
  | Null => rfl
  | Node v l r => simp only [Aegis.MaxPathSum.tSize, nodeCount]; omega

/-- `ValsInRange` implies all node values are bounded in `Dev`'s sense. -/
theorem allValsBound_ofValsInRange : ∀ (t : Tree), ValsInRange t → Aegis.MaxPathSum.AllValsBound t := by
  intro t
  induction t with
  | Null => intro _; trivial
  | Node v l r ihl ihr =>
    intro h
    have hvmem : v.val ∈ nodeVals (Tree.Node v l r) := by simp [nodeVals]
    have hv := h v.val hvmem
    have hcl : |v.val| ≤ 1000 := by rw [abs_le]; omega
    refine ⟨hcl, ?_, ?_⟩
    · exact ihl (fun x hx => h x (by simp [nodeVals]; exact Or.inr (Or.inl hx)))
    · exact ihr (fun x hx => h x (by simp [nodeVals]; exact Or.inr (Or.inr hx)))

/-- Whenever max_path_sum(root) returns a result r and max_path_sum(root') returns a result r', we have r <= r'.
  Preconditions: root and root' are finite binary trees with the same shape (the same Null/Node structure), each has at least one node and at most 30000 nodes, every node value in both trees is in [-1000, 1000], and for every node n of root with corresponding node n' of root', val(n) <= val(n'). -/
theorem spec_16 (root root' : Tree)
    (hsize : SizeOk root) (hvals : ValsInRange root)
    (hsize' : SizeOk root') (hvals' : ValsInRange root')
    (hshape : SameShape root root') (hle : PointwiseLE root root') :
    ∀ r r' : I64, max_path_sum root = ok r → max_path_sum root' = ok r' →
      r.val ≤ r'.val := by
  intro r r' hr hr'
  -- size bounds
  have hb1 : Aegis.MaxPathSum.AllValsBound root := allValsBound_ofValsInRange root hvals
  have hb2 : Aegis.MaxPathSum.AllValsBound root' := allValsBound_ofValsInRange root' hvals'
  have htsz : (Aegis.MaxPathSum.tSize root : Int) ≤ 30000 := by
    have : Aegis.MaxPathSum.tSize root = nodeCount root := tSize_eq_nodeCount root
    rw [this]; exact_mod_cast hsize.2
  have htsz' : (Aegis.MaxPathSum.tSize root' : Int) ≤ 30000 := by
    have : Aegis.MaxPathSum.tSize root' = nodeCount root' := tSize_eq_nodeCount root'
    rw [this]; exact_mod_cast hsize'.2
  have hsz : (1000 * Aegis.MaxPathSum.tSize root : Int) < 2^63 := by
    have : (1000 * Aegis.MaxPathSum.tSize root : Int) ≤ 1000 * 30000 := by nlinarith [htsz]
    norm_num at this ⊢; omega
  have hsz' : (1000 * Aegis.MaxPathSum.tSize root' : Int) < 2^63 := by
    have : (1000 * Aegis.MaxPathSum.tSize root' : Int) ≤ 1000 * 30000 := by nlinarith [htsz']
    norm_num at this ⊢; omega
  -- characterize best
  obtain ⟨zr, hzr, hzrv⟩ := Aegis.MaxPathSum.best_eq root hb1 hsz
  obtain ⟨zr', hzr', hzrv'⟩ := Aegis.MaxPathSum.best_eq root' hb2 hsz'
  -- max_path_sum = best
  have hmaxr : max_path_sum root = best root := rfl
  have hmaxr' : max_path_sum root' = best root' := rfl
  -- r = zr, r' = zr'
  have hreq : r = zr := by
    have h2 : max_path_sum root = ok zr := by rw [hmaxr]; exact hzr
    rw [hr] at h2
    exact (Result.ok_injective h2)
  have hreq' : r' = zr' := by
    have h2 : max_path_sum root' = ok zr' := by rw [hmaxr']; exact hzr'
    rw [hr'] at h2
    exact (Result.ok_injective h2)
  -- value equalities
  have hv1 : r.val = bVal root := by rw [hreq, hzrv]
  have hv2 : r'.val = bVal root' := by rw [hreq', hzrv']
  -- monotonicity
  have hmono : bVal root ≤ bVal root' :=
    Aegis.MaxPathSum.bVal_mono root root' (SS_of_SameShape root root' hshape)
      (PL_of_PointwiseLE root root' hle)
  rw [hv1, hv2]
  exact hmono

theorem spec_16_neg :
    ¬ (∀ (root root' : Tree)
    (hsize : SizeOk root) (hvals : ValsInRange root)
    (hsize' : SizeOk root') (hvals' : ValsInRange root')
    (hshape : SameShape root root') (hle : PointwiseLE root root'), ∀ r r' : I64, max_path_sum root = ok r → max_path_sum root' = ok r' →
      r.val ≤ r'.val) := by
  sorry

end AegisSpec.MaxPathSum
