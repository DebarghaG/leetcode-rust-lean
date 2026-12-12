import Aegis.MaxPathSum.Code.Funs

/-
Proof of `spec_14` (binary-tree-maximum-path-sum).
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


/-- For integers in the I64 range, `tryMk` returns `ok` carrying that integer. -/
theorem tryMk_eq_ok_of_bounds (n : ℤ)
    (hn : -2 ^ (64 - 1) ≤ n ∧ n < 2 ^ (64 - 1)) :
    (Aeneas.Std.IScalar.tryMk IScalarTy.I64 n)
      = ok (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) n hn) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.IScalar.check_bounds
  have hb : decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ n ∧ n < 2 ^ (IScalarTy.I64.numBits - 1))
      = true := by
    show decide (-2 ^ (64 - 1) ≤ n ∧ n < 2 ^ (64 - 1)) = true
    simpa using hn
  rw [dif_pos hb]
  rfl

/-- Addition on `Std.I64` carried in a `Result`: when the sum is in range, the result
    is `ok` carrying a value whose `.val` is the integer sum. -/
theorem add_eq_ok_of_bounds (a b : Std.I64) (n : ℤ) (hn : n = a.val + b.val)
    (hr : -2 ^ (64 - 1) ≤ n ∧ n < 2 ^ (64 - 1)) :
    ∃ w : Std.I64, (a + b : Result Std.I64) = ok w ∧ w.val = n := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) n hr, ?_, ?_⟩
  · show Aeneas.Std.IScalar.add a b = _
    unfold Aeneas.Std.IScalar.add
    rw [← hn]
    exact tryMk_eq_ok_of_bounds n hr
  · exact Aeneas.Std.IScalar.ofInt_val_eq hr

/-- The height of a tree is at most its node count. -/
theorem height_le_nodeCount : ∀ t : Tree, height t ≤ nodeCount t := by
  intro t
  induction t with
  | Null => simp [height, nodeCount]
  | Node v l r ihl ihr =>
    simp only [height, nodeCount]
    omega

open Aegis.MaxPathSum in
theorem max_i64_eq (a b : Std.I64) :
    max_i64 a b = if a ≥ b then ok a else ok b := rfl

open Aegis.MaxPathSum in
theorem positive_eq (x : Std.I64) :
    positive x = if x > 0#i64 then ok x else ok 0#i64 := rfl

open Aegis.MaxPathSum in
/-- With every node value equal to `c` (with `0 ≤ c ≤ 1000`), `gain t` returns a value
    whose `.val` is `c.val * height t`. -/
theorem gain_eq (c : Std.I64) (hc : 0 ≤ c.val) (hc2 : c.val ≤ 1000) : ∀ t : Tree,
    (∀ x ∈ nodeVals t, x = c.val) → nodeCount t ≤ 30000 →
    ∃ v : Std.I64, gain t = ok v ∧ v.val = c.val * (height t : Int) := by
  intro t
  induction t with
  | Null => intro _ _; exact ⟨0#i64, by simp [gain], by simp [height]⟩
  | Node v l r ihl ihr =>
    intro hconst hnc
    have hvc : v.val = c.val := hconst v.val (by simp [nodeVals])
    have hvl' : ∀ x ∈ nodeVals l, x = c.val := fun x hx => hconst x (by simp [nodeVals, hx])
    have hvr' : ∀ x ∈ nodeVals r, x = c.val := fun x hx => hconst x (by simp [nodeVals, hx])
    have hnl : nodeCount l ≤ 30000 := by have := hnc; simp only [nodeCount] at this; omega
    have hnr : nodeCount r ≤ 30000 := by have := hnc; simp only [nodeCount] at this; omega
    obtain ⟨vl, hvl, hvvl⟩ := ihl hvl' hnl
    obtain ⟨vr, hvr, hvvr⟩ := ihr hvr' hnr
    have hg : gain (Tree.Node v l r) =
        (do let gl ← gain l
            let gr ← gain r
            let bc ← max_i64 gl gr
            let i ← positive bc
            v + i) := by
      simp only [gain]
    -- bounds on heights
    have hhl : height l ≤ 30000 := le_trans (height_le_nodeCount l) hnl
    have hhr : height r ≤ 30000 := le_trans (height_le_nodeCount r) hnr
    -- value identities
    have hvvl' : vl.val = c.val * (height l : Int) := hvvl
    have hvvr' : vr.val = c.val * (height r : Int) := hvvr
    have hheight : height (Tree.Node v l r) = max (height l) (height r) + 1 := rfl
    have hvval : v.val = c.val := hvc
    -- the reduction of the do-block, split on the two conditionals
    rw [hvl, hvr] at hg
    simp only [bind_ok] at hg
    -- helper to bound the sums in I64 range
    have hbound_sum : ∀ k : ℕ, k ≤ 30000 →
        -2 ^ (64 - 1) ≤ (c.val : Int) + c.val * (k : Int) ∧
        (c.val : Int) + c.val * (k : Int) < 2 ^ (64 - 1) := by
      intro k hk
      have hk' : (k : Int) ≤ 30000 := by exact_mod_cast hk
      have hknn : (0 : Int) ≤ (k : Int) := Nat.cast_nonneg k
      have hpos : (0 : Int) ≤ c.val + c.val * (k : Int) := by nlinarith [hc, hknn]
      constructor
      · have h2 : (0 : Int) ≤ 2 ^ (64 - 1) := by positivity
        linarith
      · have hbig : (2 : Int) ^ (64 - 1) > 30000000 := by
          norm_num
        have hprod : c.val * (k : Int) ≤ 1000 * 30000 := by
          nlinarith [hc, hc2, hk', hknn]
        have hbig' : (30001000 : Int) < 2 ^ (64 - 1) := by norm_num
        linarith [hc, hprod, hbig']
    by_cases hge : vr ≤ vl
    · -- vl ≥ vr, so max_i64 picks vl
      have hm : max_i64 vl vr = ok vl := by
        show (if vl ≥ vr then ok vl else ok vr) = _
        rw [if_pos hge]
      rw [hm, bind_ok] at hg
      rcases lt_or_ge (0#i64) vl with hpos | hnonpos
      · -- vl > 0, positive picks vl ; result = v + vl
        have hp : positive vl = ok vl := by
          show (if vl > 0#i64 then ok vl else ok 0#i64) = _
          rw [if_pos hpos]
        rw [hp, bind_ok] at hg
        -- vl > 0 means c > 0 and hl > 0, and vr ≤ vl forces hr ≤ hl
        have hclpos : (0 : Int) < c.val * (height l : Int) := by rw [← hvvl']; exact hpos
        have hcpos : (0 : Int) < c.val := by nlinarith [hc, hclpos]
        have hlhrr : height l ≥ height r := by
          have : c.val * (height r : Int) ≤ c.val * (height l : Int) := by
            rw [← hvvr', ← hvvl']; exact hge
          have hr_le : (height r : Int) ≤ (height l : Int) :=
            le_of_mul_le_mul_left this hcpos
          exact_mod_cast hr_le
        have hsum : c.val + c.val * (height l : Int) = v.val + vl.val := by
          rw [hvval, hvvl']
        have htarget : c.val + c.val * (height l : Int) = c.val * (height (Tree.Node v l r) : Int) := by
          rw [hheight, max_eq_left hlhrr]; push_cast; ring
        obtain ⟨w, hw, hwv⟩ := add_eq_ok_of_bounds v vl _ hsum (hbound_sum (height l) hhl)
        refine ⟨w, by rw [hg, hw], ?_⟩
        rw [hwv, htarget]
      · -- vl ≤ 0 ; since vl.val = c*hl ≥ 0, we get vl.val = 0, so c*hl = 0
        have hp : positive vl = ok 0#i64 := by
          show (if vl > 0#i64 then ok vl else ok 0#i64) = _
          rw [if_neg (not_lt.mpr hnonpos)]
        rw [hp, bind_ok] at hg
        have hvz : vl.val = 0 := le_antisymm hnonpos (by
          rw [hvvl']; positivity)
        have hcl0 : c.val * (height l : Int) = 0 := by rw [← hvvl']; exact hvz
        have hcr0 : c.val * (height r : Int) = 0 := by
          have hvz2 : vr.val = 0 := le_antisymm
            (le_trans ((IScalar.le_equiv vr vl).mp hge) (by rw [hvz]))
            (by rw [hvvr']; positivity)
          rw [← hvvr']; exact hvz2
        have hm : c.val * (max (height l) (height r) : Int) = 0 := by
          rcases le_total ((height l : Int)) ((height r : Int)) with hle | hle
          · rw [max_eq_right hle]; exact hcr0
          · rw [max_eq_left hle]; exact hcl0
        have hsum : c.val + c.val * ((0 : ℕ) : Int) = v.val + (0#i64).val := by
          rw [hvval]; norm_num
        have htarget : c.val + c.val * ((0 : ℕ) : Int) = c.val * (height (Tree.Node v l r) : Int) := by
          rw [hheight]; push_cast; nlinarith [hm]
        obtain ⟨w, hw, hwv⟩ := add_eq_ok_of_bounds v (0#i64) _ hsum (hbound_sum 0 (by norm_num))
        refine ⟨w, by rw [hg, hw], ?_⟩
        rw [hwv, htarget]
    · -- vr > vl, so max_i64 picks vr
      have hlt : vl < vr := not_le.mp hge
      have hm : max_i64 vl vr = ok vr := by
        show (if vl ≥ vr then ok vl else ok vr) = _
        rw [if_neg (not_le.mpr hlt)]
      rw [hm, bind_ok] at hg
      rcases lt_or_ge (0#i64) vr with hpos | hnonpos
      · -- vr > 0, positive picks vr ; result = v + vr
        have hp : positive vr = ok vr := by
          show (if vr > 0#i64 then ok vr else ok 0#i64) = _
          rw [if_pos hpos]
        rw [hp, bind_ok] at hg
        have hcrpos : (0 : Int) < c.val * (height r : Int) := by rw [← hvvr']; exact hpos
        have hcpos : (0 : Int) < c.val := by nlinarith [hc, hcrpos]
        have hrlhr : height r ≥ height l := by
          have : c.val * (height l : Int) ≤ c.val * (height r : Int) := by
            rw [← hvvl', ← hvvr']; exact le_of_lt hlt
          have hr_le : (height l : Int) ≤ (height r : Int) :=
            le_of_mul_le_mul_left this hcpos
          exact_mod_cast hr_le
        have hsum : c.val + c.val * (height r : Int) = v.val + vr.val := by
          rw [hvval, hvvr']
        have htarget : c.val + c.val * (height r : Int) = c.val * (height (Tree.Node v l r) : Int) := by
          rw [hheight, max_eq_right hrlhr]; push_cast; ring
        obtain ⟨w, hw, hwv⟩ := add_eq_ok_of_bounds v vr _ hsum (hbound_sum (height r) hhr)
        refine ⟨w, by rw [hg, hw], ?_⟩
        rw [hwv, htarget]
      · -- vr ≤ 0 ; vr.val = c*hr ≥ 0 so vr.val = 0, c*hr = 0
        have hp : positive vr = ok 0#i64 := by
          show (if vr > 0#i64 then ok vr else ok 0#i64) = _
          rw [if_neg (not_lt.mpr hnonpos)]
        rw [hp, bind_ok] at hg
        have hvz : vr.val = 0 := le_antisymm hnonpos (by
          rw [hvvr']; positivity)
        have hcr0 : c.val * (height r : Int) = 0 := by rw [← hvvr']; exact hvz
        have hcl0 : c.val * (height l : Int) = 0 := by
          have hvz2 : vl.val = 0 := le_antisymm
            (le_trans ((IScalar.le_equiv vl vr).mp (le_of_lt hlt)) (by rw [hvz]))
            (by rw [hvvl']; positivity)
          rw [← hvvl']; exact hvz2
        have hm : c.val * (max (height l) (height r) : Int) = 0 := by
          rcases le_total ((height l : Int)) ((height r : Int)) with hle | hle
          · rw [max_eq_right hle]; exact hcr0
          · rw [max_eq_left hle]; exact hcl0
        have hsum : c.val + c.val * ((0 : ℕ) : Int) = v.val + (0#i64).val := by
          rw [hvval]; norm_num
        have htarget : c.val + c.val * ((0 : ℕ) : Int) = c.val * (height (Tree.Node v l r) : Int) := by
          rw [hheight]; push_cast; nlinarith [hm]
        obtain ⟨w, hw, hwv⟩ := add_eq_ok_of_bounds v (0#i64) _ hsum (hbound_sum 0 (by norm_num))
        refine ⟨w, by rw [hg, hw], ?_⟩
        rw [hwv, htarget]

open Aegis.MaxPathSum in
/-- `max_i64 a b` returns `ok` carrying `max a.val b.val`. -/
theorem max_i64_val (a b : Std.I64) : ∃ w : Std.I64, max_i64 a b = ok w ∧ w.val = max a.val b.val := by
  rcases lt_or_ge a b with h | h
  · refine ⟨b, ?_, ?_⟩
    · show (if a ≥ b then ok a else ok b) = _
      rw [if_neg (not_le.mpr h)]
    · show b.val = max a.val b.val
      exact (max_eq_right ((IScalar.le_equiv a b).mp (le_of_lt h))).symm
  · refine ⟨a, ?_, ?_⟩
    · show (if a ≥ b then ok a else ok b) = _
      rw [if_pos h]
    · show a.val = max a.val b.val
      exact (max_eq_left ((IScalar.le_equiv b a).mp h)).symm

open Aegis.MaxPathSum in
/-- For a nonnegative `x`, `positive x` returns `ok` carrying `x.val`. -/
theorem positive_eq_val (x : Std.I64) (hx : 0 ≤ x.val) :
    ∃ w : Std.I64, positive x = ok w ∧ w.val = x.val := by
  rcases lt_or_ge (0#i64) x with h | h
  · exact ⟨x, by show (if x > 0#i64 then ok x else ok 0#i64) = _; rw [if_pos h], rfl⟩
  · refine ⟨0#i64, by
      show (if x > 0#i64 then ok x else ok 0#i64) = _
      rw [if_neg (not_lt.mpr h)], ?_⟩
    have hxz : x.val = 0 := le_antisymm h hx
    show (0#i64).val = x.val; rw [hxz]; rfl

/-- The value of the sentinel `NEG` is `-10^12`. -/
theorem NEG_val : (NEG : Std.I64).val = -1000000000000 := by
  unfold NEG; decide

open Aegis.MaxPathSum in
open scoped Classical in
set_option maxHeartbeats 1000000 in
/-- With every node value equal to `c` (with `0 ≤ c ≤ 1000`), for non-null `t`, `best t`
    returns a value whose `.val` is `c.val * maxPathLen t`. -/
theorem best_eq (c : Std.I64) (hc : 0 ≤ c.val) (hc2 : c.val ≤ 1000) : ∀ t : Tree,
    nodeCount t ≤ 30000 → t ≠ .Null → (∀ x ∈ nodeVals t, x = c.val) →
    ∃ v : Std.I64, best t = ok v ∧ v.val = c.val * (maxPathLen t : Int) := by
  intro t
  induction t with
  | Null => intro _ h; exact absurd rfl h
  | Node v l r ihl ihr =>
    intro hnc hne hconst
    have hvc : v.val = c.val := hconst v.val (by simp [nodeVals])
    have hnl : nodeCount l ≤ 30000 := by simp only [nodeCount] at hnc; omega
    have hnr : nodeCount r ≤ 30000 := by simp only [nodeCount] at hnc; omega
    have hhl : height l ≤ 30000 := le_trans (height_le_nodeCount l) hnl
    have hhr : height r ≤ 30000 := le_trans (height_le_nodeCount r) hnr
    have hvlc : ∀ x ∈ nodeVals l, x = c.val := fun x hx => hconst x (by simp [nodeVals, hx])
    have hvrcl : ∀ x ∈ nodeVals r, x = c.val := fun x hx => hconst x (by simp [nodeVals, hx])
    -- best facts for the two children (handle Null children separately)
    have hbestl : ∃ w : Std.I64, best l = ok w ∧
        w.val = if l = .Null then (NEG : Std.I64).val else c.val * (maxPathLen l : Int) := by
      by_cases hl : l = .Null
      · subst hl; exact ⟨NEG, by simp [best], by simp⟩
      · obtain ⟨w, hws, hwv⟩ := ihl hnl hl hvlc
        exact ⟨w, hws, by rw [hwv]; simp [hl]⟩
    have hbestr : ∃ w : Std.I64, best r = ok w ∧
        w.val = if r = .Null then (NEG : Std.I64).val else c.val * (maxPathLen r : Int) := by
      by_cases hr : r = .Null
      · subst hr; exact ⟨NEG, by simp [best], by simp⟩
      · obtain ⟨w, hws, hwv⟩ := ihr hnr hr hvrcl
        exact ⟨w, hws, by rw [hwv]; simp [hr]⟩
    obtain ⟨vl, hvls, hvvl⟩ := hbestl
    obtain ⟨vr, hvrs, hvvr⟩ := hbestr
    -- gain facts for the two children
    obtain ⟨gl, hgls, hgvl⟩ := gain_eq c hc hc2 l hvlc hnl
    obtain ⟨gr, hgrs, hgrv⟩ := gain_eq c hc hc2 r hvrcl hnr
    -- reduction of the do-block of best
    have hg : best (Tree.Node v l r) =
        (do let gl ← gain l
            let gr ← gain r
            let i ← positive gl
            let i1 ← v + i
            let i2 ← positive gr
            let through ← i1 + i2
            let bl ← best l
            let br ← best r
            let child_best ← max_i64 bl br
            max_i64 through child_best) := by
      simp only [best]
    rw [hgls, hgrs] at hg
    simp only [bind_ok] at hg
    -- positive gl / gr give values gl.val / gr.val (nonnegative)
    obtain ⟨igl, higl, higlval⟩ := positive_eq_val gl (by rw [hgvl]; positivity)
    obtain ⟨igr, higr, higrval⟩ := positive_eq_val gr (by rw [hgrv]; positivity)
    rw [higl, higr] at hg
    simp only [bind_ok] at hg
    -- now v + igl : value = v.val + igl.val
    have hvle : v.val ≤ 1000 := by rw [hvc]; exact hc2
    have hv_igl : ∃ w, (v + igl : Result Std.I64) = ok w ∧ w.val = v.val + igl.val := by
      refine add_eq_ok_of_bounds v igl (v.val + igl.val) rfl ?_
      constructor
      · have h2 : (0 : Int) ≤ 2 ^ (64 - 1) := by positivity
        have hnn : (0 : Int) ≤ (height l : Int) := by positivity
        have : (0 : Int) ≤ v.val + igl.val := by
          rw [hvc, higlval, hgvl]; nlinarith [hc, hnn]
        linarith
      · have hbig : (2 : Int) ^ (64 - 1) > 100000000 := by norm_num
        have hhl' : (height l : Int) ≤ 30000 := by exact_mod_cast hhl
        have hile : igl.val ≤ 1000 * 30000 := by rw [higlval, hgvl]; nlinarith [hc, hc2, hhl']
        linarith
    obtain ⟨i1, hi1s, hi1val⟩ := hv_igl
    rw [hi1s] at hg
    simp only [bind_ok] at hg
    -- through = i1 + igr
    have hthrough : ∃ w, (i1 + igr : Result Std.I64) = ok w ∧ w.val = i1.val + igr.val := by
      refine add_eq_ok_of_bounds i1 igr (i1.val + igr.val) rfl ?_
      constructor
      · have h2 : (0 : Int) ≤ 2 ^ (64 - 1) := by positivity
        have hhl' : (0 : Int) ≤ (height l : Int) := by positivity
        have hhr' : (0 : Int) ≤ (height r : Int) := by positivity
        have : (0 : Int) ≤ i1.val + igr.val := by
          rw [hi1val, hvc, higlval, hgvl, higrval, hgrv]; nlinarith [hc, hhl', hhr']
        linarith
      · have hbig : (2 : Int) ^ (64 - 1) > 100000000 := by norm_num
        have hhl' : (height l : Int) ≤ 30000 := by exact_mod_cast hhl
        have hhr' : (height r : Int) ≤ 30000 := by exact_mod_cast hhr
        have hi1le : i1.val ≤ 1000 + 1000 * 30000 := by
          rw [hi1val, hvc, higlval, hgvl]; nlinarith [hc, hc2, hhl']
        have igrle : igr.val ≤ 1000 * 30000 := by rw [higrval, hgrv]; nlinarith [hc, hc2, hhr']
        linarith
    obtain ⟨through, hthroughs, hthroughval⟩ := hthrough
    rw [hthroughs, bind_ok] at hg
    -- child_best = max_i64 vl vr  (after reducing best l, best r)
    rw [hvls, hvrs] at hg
    simp only [bind_ok] at hg
    -- now hg : best (Node v l r) = do child_best ← max_i64 vl vr; max_i64 through child_best
    obtain ⟨cb, hcb, hcbval⟩ := max_i64_val vl vr
    rw [hcb, bind_ok] at hg
    -- hg : best (Node v l r) = max_i64 through cb
    obtain ⟨final, hfinal, hfinalval⟩ := max_i64_val through cb
    refine ⟨final, by rw [hg, hfinal], ?_⟩
    -- compute values
    set hl := height l with hld
    set hr := height r with hrd
    -- through.val = c * (hl + hr + 1)
    have hthrough_v : through.val = c.val * ((hl + hr + 1 : ℕ) : Int) := by
      rw [hthroughval, hi1val, hvc, higlval, hgvl, higrval, hgrv]; push_cast; ring
    -- cb.val = max vl.val vr.val
    -- vl.val, vr.val : nonneg when child is Node, NEG when Null
    have hNEG : (NEG : Std.I64).val < 0 := by rw [NEG_val]; norm_num
    -- final.val = max through.val cb.val
    -- goal : final.val = c * maxPathLen (Node v l r)
    rw [hfinalval, hcbval]
    -- abbreviations
    set M := max (maxPathLen l : Int) (maxPathLen r : Int) with hM
    -- maxPathLen (Node v l r) casts
    have hPL : (maxPathLen (Tree.Node v l r) : Int) = max M ((hl + hr + 1 : ℕ) : Int) := by
      show (((max (max (maxPathLen l) (maxPathLen r)) (hl + hr + 1)) : ℕ) : Int) = _
      push_cast; rfl
    rw [hPL, hthrough_v]
    -- goal: max (c*(hl+hr+1)) (max vl.val vr.val) = c * max M (hl+hr+1)
    set A := c.val * ((hl + hr + 1 : ℕ) : Int) with hA
    -- value descriptions for the two children
    have hvldesc : l = .Null ∨ vl.val = c.val * (maxPathLen l : Int) := by
      by_cases hl : l = .Null
      · exact Or.inl hl
      · exact Or.inr (by rw [hvvl]; simp [hl])
    have hvrdesc : r = .Null ∨ vr.val = c.val * (maxPathLen r : Int) := by
      by_cases hr : r = .Null
      · exact Or.inl hr
      · exact Or.inr (by rw [hvvr]; simp [hr])
    have hNEG : (NEG : Std.I64).val < 0 := by rw [NEG_val]; norm_num
    have hcn : (0 : Int) ≤ c.val := hc
    -- B := max vl.val vr.val.  Claim: B ≤ c * M.
    have hMnn : (0 : Int) ≤ M := by
      rw [hM]; positivity
    have hB_le : max vl.val vr.val ≤ c.val * M := by
      have hvlM : vl.val ≤ c.val * M := by
        rcases hvldesc with hl | hl
        · -- l Null : vl.val = NEG.val < 0 ≤ c.val * M
          rw [hvvl, hl]; simp only [if_true, maxPathLen]
          nlinarith [hc, hMnn, hNEG]
        · -- l Node : vl.val = c.val * maxPathLen l ≤ c.val * M
          rw [hl]
          apply mul_le_mul_of_nonneg_left _ hc
          rw [hM]; exact le_max_left _ _
      have hvrM : vr.val ≤ c.val * M := by
        rcases hvrdesc with hr | hr
        · rw [hvvr, hr]; simp only [if_true, maxPathLen]
          nlinarith [hc, hMnn, hNEG]
        · rw [hr]
          apply mul_le_mul_of_nonneg_left _ hc
          rw [hM]; exact le_max_right _ _
      exact max_le hvlM hvrM
    -- other direction: c * M ≤ max A (max vl.val vr.val)
    have hM_le : c.val * M ≤ max A (max vl.val vr.val) := by
      by_cases hAM : c.val * M ≤ A
      · exact le_trans hAM (le_max_left _ _)
      · -- then M > hl+hr+1, so the max child is a Node and contributes c*M
        -- M = max (mpl l) (mpl r). Since M > hl+hr+1 ≥ 0, M > 0.
        have hMpos : (0 : Int) < M := by
          have : A < c.val * M := not_le.mp hAM
          rw [hA] at this
          -- c*(hl+hr+1) < c*M  ⟹ hl+hr+1 < M (if c>0); if c=0 then A=0 and c*M=0, contradiction
          by_cases hc0 : c.val = 0
          · rw [hc0] at this; simp at this
          · have h1 : ((hl + hr + 1 : ℕ) : Int) < M := by
              have := this
              nlinarith [this, hc]
            omega
        -- whichever child achieves M is a Node (mpl>0 ⟹ not Null)
        rcases le_total ((maxPathLen l : Int)) ((maxPathLen r : Int)) with h | h
        · -- M = mpl r
          have hMr : M = (maxPathLen r : Int) := by rw [hM, max_eq_right h]
          -- mpl r = M > 0 so r is Node
          have hrNode : r ≠ .Null := by
            intro hrN
            rw [hrN, show maxPathLen (.Null : Tree) = 0 from rfl] at hMr
            exact absurd hMr (ne_of_gt hMpos)
          have hvrt : vr.val = c.val * (maxPathLen r : Int) := by
            rcases hvrdesc with hr' | hr'
            · exact absurd hr' hrNode
            · exact hr'
          rw [hMr, ← hvrt]
          exact le_trans (le_max_right vl.val vr.val) (le_max_right A (max vl.val vr.val))
        · -- M = mpl l
          have hMl : M = (maxPathLen l : Int) := by rw [hM, max_eq_left h]
          have hlNode : l ≠ .Null := by
            intro hlN
            rw [hlN, show maxPathLen (.Null : Tree) = 0 from rfl] at hMl
            exact absurd hMl (ne_of_gt hMpos)
          have hvlnt : vl.val = c.val * (maxPathLen l : Int) := by
            rcases hvldesc with hl' | hl'
            · exact absurd hl' hlNode
            · exact hl'
          rw [hMl, ← hvlnt]
          exact le_trans (le_max_left vl.val vr.val) (le_max_right A (max vl.val vr.val))
    -- combine
    -- goal: max A (max vl.val vr.val) = c * max M (hl+hr+1)
    -- c * max M (hl+hr+1) = max (c*M) (c*(hl+hr+1)) = max (c*M) A
    have hdist : c.val * max M ((hl + hr + 1 : ℕ) : Int) = max (c.val * M) A := by
      rw [mul_max_of_nonneg _ _ hc, ← hA]
    rw [hdist]
    apply le_antisymm
    · -- max A B ≤ max (c*M) A : B ≤ c*M (hB_le), so max A B ≤ max A (c*M) = max (c*M) A
      rw [max_comm (c.val * M) A]
      exact max_le_max (le_refl A) hB_le
    · -- max (c*M) A ≤ max A B : c*M ≤ max A B (hM_le) and A ≤ max A B
      apply max_le hM_le (le_max_left A _)

/-- Whenever the function returns a result r, r = c * L, where L is the maximum number of nodes in a non-empty simple path in root. Here a simple path is a finite sequence p_0,...,p_k with k >= 0 of pairwise distinct nodes of root such that consecutive nodes are parent and child in either order.
  Preconditions: root is a finite binary tree with at least one node and at most 30000 nodes, and there is an integer c with 1 <= c <= 1000 such that every node value equals c. -/
theorem spec_14 (root : Tree) (c : Int) (hsize : SizeOk root) (hvals : ValsInRange root)
    (hc1 : 1 ≤ c) (hc2 : c ≤ 1000) (hconst : ValsEq root c) :
    ∀ r : I64, max_path_sum root = ok r → r.val = c * (maxPathLen root : Int) := by
  -- build a Std.I64 carrying c
  have hcb : -2 ^ (64 - 1) ≤ c ∧ c < 2 ^ (64 - 1) := by
    constructor
    · have h2 : (0 : Int) ≤ 2 ^ (64 - 1) := by positivity
      linarith
    · have hbig : (2 : Int) ^ (64 - 1) > 1000 := by norm_num
      linarith
  set cs : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) c hcb with hcs
  have hcsval : cs.val = c := Aeneas.Std.IScalar.ofInt_val_eq hcb
  have hcnn : (0 : Int) ≤ cs.val := by rw [hcsval]; linarith
  have hc1000 : cs.val ≤ 1000 := by rw [hcsval]; exact hc2
  -- root ≠ Null since nodeCount ≥ 1
  have hne : root ≠ .Null := by
    intro hN
    rw [hN] at hsize
    have := hsize.1
    simp only [nodeCount] at this
    omega
  obtain ⟨v, hvs, hvv⟩ := best_eq cs hcnn hc1000 root hsize.2 hne
    (fun x hx => by rw [hcsval]; exact hconst x hx)
  intro r hr
  -- max_path_sum root = best root
  have hr' : best root = ok r := hr
  have hev : ok r = ok v := by rw [← hr', hvs]
  have hrv : r = v := by
    rw [Result.ok.injEq] at hev
    exact hev
  subst hrv
  rw [hcsval] at hvv
  exact hvv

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

/-- Whenever max_path_sum(root) returns a result r and max_path_sum(root') returns a result r', we have r <= r'.
  Preconditions: root and root' are finite binary trees with the same shape (the same Null/Node structure), each has at least one node and at most 30000 nodes, every node value in both trees is in [-1000, 1000], and for every node n of root with corresponding node n' of root', val(n) <= val(n'). -/
theorem spec_16 (root root' : Tree)
    (hsize : SizeOk root) (hvals : ValsInRange root)
    (hsize' : SizeOk root') (hvals' : ValsInRange root')
    (hshape : SameShape root root') (hle : PointwiseLE root root') :
    ∀ r r' : I64, max_path_sum root = ok r → max_path_sum root' = ok r' →
      r.val ≤ r'.val := by
  sorry

theorem spec_16_neg :
    ¬ (∀ (root root' : Tree)
    (hsize : SizeOk root) (hvals : ValsInRange root)
    (hsize' : SizeOk root') (hvals' : ValsInRange root')
    (hshape : SameShape root root') (hle : PointwiseLE root root'), ∀ r r' : I64, max_path_sum root = ok r → max_path_sum root' = ok r' →
      r.val ≤ r'.val) := by
  sorry

end AegisSpec.MaxPathSum
