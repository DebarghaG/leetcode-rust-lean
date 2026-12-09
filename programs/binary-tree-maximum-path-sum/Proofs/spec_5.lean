import Aegis.MaxPathSum.Code.Funs

/-
Proof of `spec_5` (binary-tree-maximum-path-sum).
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

open Aegis.MaxPathSum in
theorem sumPosVals_Node (v : I64) (l r : Tree) :
    sumPosVals (.Node v l r) = max v.val 0 + (sumPosVals l + sumPosVals r) := by
  show ((nodeVals (.Node v l r)).filter (fun x => decide (0 < x))).sum
      = max v.val 0 + (((nodeVals l).filter (fun x => decide (0 < x))).sum
          + ((nodeVals r).filter (fun x => decide (0 < x))).sum)
  rw [show nodeVals (.Node v l r) = v.val :: (nodeVals l ++ nodeVals r) from rfl]
  rw [List.filter_cons]
  by_cases h : 0 < v.val
  · rw [if_pos (by simpa using h), List.sum_cons, List.filter_append, List.sum_append,
      max_eq_left h.le]
  · rw [if_neg (by simpa using h), List.filter_append, List.sum_append]
    have hm : max v.val 0 = 0 := max_eq_right (by omega)
    rw [hm]; ring

open Aegis.MaxPathSum in
theorem sumPosVals_nonneg (t : Tree) : (0:Int) ≤ sumPosVals t := by
  unfold sumPosVals
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_filter] at hx
  exact le_of_lt (by simpa using hx.2)

open Aegis.MaxPathSum in
/-- Each positive node value is at most 1000, so the positive-value sum is bounded by
`nodeCount t * 1000`. -/
theorem sumPosVals_le_count (t : Tree) (hvals : ValsInRange t) :
    sumPosVals t ≤ (nodeCount t : Int) * 1000 := by
  induction t with
  | Null => simp [sumPosVals, nodeVals, nodeCount]
  | Node v l r ihl ihr =>
    rw [sumPosVals_Node]
    have hv : v.val ≤ 1000 := (hvals v.val (by simp [nodeVals])).2
    have hl := ihl (fun x hx => hvals x (by simp [nodeVals, hx]))
    have hr := ihr (fun x hx => hvals x (by simp [nodeVals, hx]))
    have hvl : (0:Int) ≤ sumPosVals l := sumPosVals_nonneg l
    have hvr : (0:Int) ≤ sumPosVals r := sumPosVals_nonneg r
    have hmax : max v.val 0 ≤ 1000 := by
      rcases le_or_gt 0 v.val with h | h
      · rw [max_eq_left h]; exact hv
      · rw [max_eq_right h.le]; norm_num
    have hcc : ((nodeCount l : Int) + nodeCount r + 1) = (nodeCount (Tree.Node v l r) : Int) := by
      push_cast [nodeCount]; ring
    have hl' : sumPosVals l ≤ (nodeCount l : Int) * 1000 := hl
    have hr' : sumPosVals r ≤ (nodeCount r : Int) * 1000 := hr
    nlinarith [hmax, hl', hr', hvl, hvr]

open Aegis.MaxPathSum in
/-- Under the size and value bounds, the positive-value sum is well below `2^63`. -/
theorem sumPosVals_lt (t : Tree) (hsize : SizeOk t) (hvals : ValsInRange t) :
    sumPosVals t < 2 ^ 63 := by
  have h := sumPosVals_le_count t hvals
  have hc : (nodeCount t : Int) ≤ 30000 := by exact_mod_cast hsize.2
  have hnn : (0:Int) ≤ (nodeCount t : Int) := by positivity
  calc sumPosVals t ≤ (nodeCount t : Int) * 1000 := h
    _ ≤ 30000 * 1000 := by nlinarith
    _ < 2 ^ 63 := by norm_num

open Aegis.MaxPathSum in
theorem max_i64_spec (a b : I64) :
    ∃ w : I64, max_i64 a b = ok w ∧ ((w = a ∧ a ≥ b) ∨ (w = b ∧ ¬ a ≥ b)) := by
  rw [max_i64]; split_ifs with h
  · exact ⟨a, rfl, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨b, rfl, Or.inr ⟨rfl, h⟩⟩

open Aegis.MaxPathSum in
theorem positive_spec (x : I64) :
    ∃ w : I64, positive x = ok w ∧ ((w = x ∧ 0 < x.val) ∨ (w.val = 0 ∧ ¬ 0 < x.val)) := by
  rw [positive]; split_ifs with h
  · exact ⟨x, rfl, Or.inl ⟨rfl, by simpa using h⟩⟩
  · refine ⟨_, rfl, Or.inr ⟨rfl, ?_⟩⟩; simpa using h

open Aegis.MaxPathSum in
theorem gain_Node_eq (v : I64) (l r : Tree) :
    gain (Tree.Node v l r) =
      (do
        let gl ← gain l
        let gr ← gain r
        let best_child ← max_i64 gl gr
        let i ← positive best_child
        v + i : Result I64) := by
  rw [gain.eq_def]

open Aegis.MaxPathSum in
theorem best_Node_eq (v : I64) (l r : Tree) :
    best (Tree.Node v l r) =
      (do
        let gl ← gain l
        let gr ← gain r
        let i ← positive gl
        let i1 ← v + i
        let i2 ← positive gr
        let through ← i1 + i2
        let bl ← best l
        let br ← best r
        let child_best ← max_i64 bl br
        max_i64 through child_best : Result I64) := by
  rw [best.eq_def]

/-- Balanced modulus recovers an integer in the valid I64 range. -/
theorem bmod_recovers (x : Int) (hlo : -2 ^ 63 ≤ x) (hhi : x < 2 ^ 63) :
    Int.bmod ((x % ((2 ^ 64 : Nat) : ℤ)).toNat) (2 ^ 64 : Nat) = x := by
  have hMpos : (0:ℤ) < ((2 ^ 64 : Nat) : ℤ) := by positivity
  have hnonneg : (0:ℤ) ≤ x % ((2 ^ 64 : Nat) : ℤ) := Int.emod_nonneg _ hMpos.ne'
  have htn : ((x % ((2 ^ 64 : Nat) : ℤ)).toNat : Int) = x % ((2 ^ 64 : Nat) : ℤ) :=
    Int.toNat_of_nonneg hnonneg
  rw [htn, Int.emod_bmod]
  apply Int.bmod_eq_of_le
  · show -(((2 ^ 64 : Nat) : ℤ) / 2) ≤ x
    have : (((2 ^ 64 : Nat) : ℤ)) / 2 = 2 ^ 63 := by norm_num
    rw [this]; exact hlo
  · show x < (((2 ^ 64 : Nat) : ℤ) + 1) / 2
    have : (((2 ^ 64 : Nat) : ℤ) + 1) / 2 = 2 ^ 63 := by norm_num
    rw [this]; exact hhi

/-- Monadic addition of two `I64` scalars: if the integer sum is in range, the operation
succeeds and the result's value is the integer sum. -/
theorem add_val (a b : Std.I64)
    (hlo : -2 ^ 63 ≤ a.val + b.val) (hhi : a.val + b.val < 2 ^ 63) :
    ∃ s : Std.I64, a + b = ok s ∧ s.val = a.val + b.val := by
  have hbnd : -2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val + b.val ∧
      a.val + b.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    show -2 ^ (64 - 1) ≤ a.val + b.val ∧ a.val + b.val < 2 ^ (64 - 1)
    exact ⟨hlo, hhi⟩
  have hprop : -2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val + b.val ∧
      a.val + b.val < 2 ^ (IScalarTy.I64.numBits - 1) := hbnd
  have hcb : IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true := by
    show decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val + b.val ∧
        a.val + b.val < 2 ^ (IScalarTy.I64.numBits - 1)) = true
    rw [decide_eq_true_eq]; exact hprop
  refine ⟨IScalar.ofIntCore (a.val + b.val) hbnd, ?_, ?_⟩
  · show a + b = ok _
    show IScalar.add a b = ok _
    show IScalar.tryMk IScalarTy.I64 (a.val + b.val) = ok _
    show Result.ofOption (IScalar.tryMkOpt IScalarTy.I64 (a.val + b.val)) Error.integerOverflow = ok _
    unfold IScalar.tryMkOpt
    rw [dif_pos hcb]
    rfl
  · show (IScalar.ofIntCore (a.val + b.val) hbnd).val = a.val + b.val
    unfold IScalar.ofIntCore IScalar.val
    rw [BitVec.toInt_eq_toNat_bmod]
    exact bmod_recovers (a.val + b.val) hlo hhi

open Aegis.MaxPathSum in
theorem gain_le (t : Tree) (hvals : ValsInRange t) (hcount : nodeCount t ≤ 30000) :
    ∃ w : I64, gain t = ok w ∧ w.val ≤ sumPosVals t := by
  suffices H : ∀ (s : Tree), ValsInRange s → nodeCount s ≤ 30000 →
      ∃ w : I64, gain s = ok w ∧ w.val ≤ sumPosVals s by
    exact H t hvals hcount
  intro s
  induction s with
  | Null =>
    intro _ _
    rw [gain]
    exact ⟨_, rfl, by simp [sumPosVals, nodeVals]⟩
  | Node v l r ihl ihr =>
    intro hvals' hcount
    have hvlr' : ValsInRange (Tree.Node v l r) := hvals'
    have hvlo : -1000 ≤ v.val := (hvlr' _ (by simp [nodeVals])).1
    have hvhi : v.val ≤ 1000 := (hvlr' _ (by simp [nodeVals])).2
    have hcl : nodeCount l ≤ 30000 := by
      have heq : nodeCount (Tree.Node v l r) = nodeCount l + nodeCount r + 1 := rfl
      omega
    have hcr : nodeCount r ≤ 30000 := by
      have heq : nodeCount (Tree.Node v l r) = nodeCount l + nodeCount r + 1 := rfl
      omega
    have hvl' : ValsInRange l := fun x hx => hvlr' x (by simp [nodeVals, hx])
    have hvr' : ValsInRange r := fun x hx => hvlr' x (by simp [nodeVals, hx])
    obtain ⟨gl, hgl, hgle⟩ := ihl hvl' hcl
    obtain ⟨gr, hgr, hgrle⟩ := ihr hvr' hcr
    -- Reduce the do-block to a single ok.
    obtain ⟨w1, hw1, hw1c⟩ := max_i64_spec gl gr
    obtain ⟨w2, hw2, hw2c⟩ := positive_spec w1
    -- value bound for w2
    have hw2le : w2.val ≤ max w1.val 0 := by
      rcases hw2c with ⟨he, hpos⟩ | ⟨he, _⟩
      · rw [he]; exact le_max_left _ _
      · rw [he]; omega
    have hw1gl : w1.val = gl.val ∨ w1.val = gr.val := by
      rcases hw1c with ⟨he, _⟩ | ⟨he, _⟩
      · left; rw [he]
      · right; rw [he]
    have hw2nn : 0 ≤ w2.val := by
      rcases hw2c with ⟨he, hpos⟩ | ⟨he, _⟩
      · rw [he]; omega
      · rw [he]
    have hgl0 : (0:Int) ≤ sumPosVals l := sumPosVals_nonneg l
    have hgr0 : (0:Int) ≤ sumPosVals r := sumPosVals_nonneg r
    have h1 : w2.val ≤ sumPosVals l + sumPosVals r := by
      have hw1le : w1.val ≤ sumPosVals l + sumPosVals r := by
        rcases hw1gl with h | h
        · rw [h]; linarith
        · rw [h]; linarith
      have hw2le' : w2.val ≤ w1.val ∨ w2.val ≤ 0 := by
        rcases le_or_gt 0 w1.val with hle | hlt
        · left; calc w2.val ≤ max w1.val 0 := hw2le
            _ = w1.val := max_eq_left hle
        · right; calc w2.val ≤ max w1.val 0 := hw2le
            _ = 0 := max_eq_right hlt.le
      rcases hw2le' with h | h
      · linarith
      · linarith
    -- absolute bound on the positive sums via node counts
    have hbl : sumPosVals l ≤ (nodeCount l : Int) * 1000 :=
      sumPosVals_le_count l hvl'
    have hbr : sumPosVals r ≤ (nodeCount r : Int) * 1000 :=
      sumPosVals_le_count r hvr'
    have hcl' : (nodeCount l : Int) ≤ 30000 := by exact_mod_cast hcl
    have hcr' : (nodeCount r : Int) ≤ 30000 := by exact_mod_cast hcr
    have hcl0 : (0:Int) ≤ (nodeCount l : Int) := by positivity
    have hcr0 : (0:Int) ≤ (nodeCount r : Int) := by positivity
    -- the value of v + w2 via add_val
    have hbnd : -2 ^ 63 ≤ v.val + w2.val ∧ v.val + w2.val < 2 ^ 63 := by
      have hw2nn0 : 0 ≤ w2.val := hw2nn
      have hw2b : w2.val ≤ 60000 * 1000 := by
        calc w2.val ≤ sumPosVals l + sumPosVals r := h1
          _ ≤ (nodeCount l : Int) * 1000 + (nodeCount r : Int) * 1000 := by linarith
          _ ≤ 60000 * 1000 := by
              have h1 : (nodeCount l : Int) * 1000 ≤ 30000 * 1000 := by nlinarith
              have h2 : (nodeCount r : Int) * 1000 ≤ 30000 * 1000 := by nlinarith
              linarith
      have hlow : -2 ^ 63 ≤ v.val + w2.val := by
        have : (0:ℤ) ≤ 2 ^ 63 := by positivity
        nlinarith
      have hhigh : v.val + w2.val < 2 ^ 63 := by
        nlinarith
      exact ⟨hlow, hhigh⟩
    obtain ⟨s, hadd, hval⟩ := add_val v w2 hbnd.1 hbnd.2
    have hred : gain (Tree.Node v l r) = ok s := by
      have heq : gain (Tree.Node v l r) =
          (do
            let gl ← gain l
            let gr ← gain r
            let best_child ← max_i64 gl gr
            let i ← positive best_child
            v + i : Result I64) := gain_Node_eq v l r
      rw [heq, hgl, hgr]
      simp only [bind_ok]
      rw [hw1]
      simp only [bind_ok]
      rw [hw2]
      simp only [bind_ok]
      show (v + w2 : Result I64) = ok s
      exact hadd
    refine ⟨s, hred, ?_⟩
    have key : s.val = v.val + w2.val := hval
    -- goal: s.val ≤ sumPosVals (Node v l r)
    rw [sumPosVals_Node, key]
    have hvl : v.val ≤ max v.val 0 := le_max_left _ _
    omega

open Aegis.MaxPathSum in
/-- The value produced by `positive x` is nonnegative and at most `max x.val 0`. -/
theorem positive_val_nn (x : I64) : ∃ w : I64, positive x = ok w ∧ 0 ≤ w.val ∧ w.val ≤ max x.val 0 := by
  obtain ⟨w, hw, hwc⟩ := positive_spec x
  refine ⟨w, hw, ?_, ?_⟩
  · rcases hwc with ⟨he, hpos⟩ | ⟨he, _⟩
    · rw [he]; omega
    · rw [he]
  · rcases hwc with ⟨he, hpos⟩ | ⟨he, _⟩
    · rw [he]; rw [max_eq_left hpos.le]
    · rw [he]; exact le_max_right _ _

open Aegis.MaxPathSum in
/-- The value produced by `max_i64 a b` is one of the two arguments. -/
theorem max_i64_val (a b : I64) :
    ∃ w : I64, max_i64 a b = ok w ∧ (w.val = a.val ∨ w.val = b.val) := by
  obtain ⟨w, hw, hwc⟩ := max_i64_spec a b
  refine ⟨w, hw, ?_⟩
  rcases hwc with ⟨he, _⟩ | ⟨he, _⟩
  · left; rw [he]
  · right; rw [he]

open Aegis.MaxPathSum in
theorem best_le (t : Tree) (hsize : SizeOk t) (hvals : ValsInRange t) :
    ∃ v : I64, best t = ok v ∧ v.val ≤ sumPosVals t := by
  suffices H : ∀ (s : Tree), ValsInRange s → nodeCount s ≤ 30000 →
      ∃ v : I64, best s = ok v ∧ v.val ≤ sumPosVals s by
    exact H t hvals hsize.2
  intro s
  induction s with
  | Null =>
    intro _ _
    rw [best]
    refine ⟨_, rfl, ?_⟩
    show NEG.val ≤ sumPosVals Tree.Null
    have hz : sumPosVals Tree.Null = 0 := by simp [sumPosVals, nodeVals]
    rw [hz]
    show (NEG.val : Int) ≤ 0
    have hneg : (NEG.val : Int) = -1000000000000 := by unfold NEG; rfl
    rw [hneg]; norm_num
  | Node v l r ihl ihr =>
    intro hvals' hcount
    have hvlo : -1000 ≤ v.val := (hvals' _ (by simp [nodeVals])).1
    have hvhi : v.val ≤ 1000 := (hvals' _ (by simp [nodeVals])).2
    have hcl : nodeCount l ≤ 30000 := by
      have heq : nodeCount (Tree.Node v l r) = nodeCount l + nodeCount r + 1 := rfl
      omega
    have hcr : nodeCount r ≤ 30000 := by
      have heq : nodeCount (Tree.Node v l r) = nodeCount l + nodeCount r + 1 := rfl
      omega
    have hvl' : ValsInRange l := fun x hx => hvals' x (by simp [nodeVals, hx])
    have hvr' : ValsInRange r := fun x hx => hvals' x (by simp [nodeVals, hx])
    -- gain bounds for the two subtrees
    obtain ⟨gl, hgl, hgle⟩ := gain_le l hvl' hcl
    obtain ⟨gr, hgr, hgrle⟩ := gain_le r hvr' hcr
    -- best bounds for the two subtrees
    obtain ⟨bl, hbl_eq, hbl_le⟩ := ihl hvl' hcl
    obtain ⟨br, hbr_eq, hbr_le⟩ := ihr hvr' hcr
    have hbl0 : (0:Int) ≤ sumPosVals l := sumPosVals_nonneg l
    have hgr0 : (0:Int) ≤ sumPosVals r := sumPosVals_nonneg r
    -- positive gl -> i, with value bound
    obtain ⟨i, hi_eq, hi_nn, hi_le⟩ := positive_val_nn gl
    obtain ⟨i2, hi2_eq, hi2_nn, hi2_le⟩ := positive_val_nn gr
    -- i1 = v + i ; need range
    have hi_ub : i.val ≤ sumPosVals l := by
      have := hi_le
      have hmax_le : max gl.val 0 ≤ sumPosVals l := by
        rcases le_or_gt 0 gl.val with h | h
        · rw [max_eq_left h]; exact hgle
        · rw [max_eq_right h.le]; exact hbl0
      omega
    have hi2_ub : i2.val ≤ sumPosVals r := by
      have := hi2_le
      have hmax_le : max gr.val 0 ≤ sumPosVals r := by
        rcases le_or_gt 0 gr.val with h | h
        · rw [max_eq_left h]; exact hgrle
        · rw [max_eq_right h.le]; exact hgr0
      omega
    -- numeric bounds on the positive sums
    have hcl' : (nodeCount l : Int) ≤ 30000 := by exact_mod_cast hcl
    have hcr' : (nodeCount r : Int) ≤ 30000 := by exact_mod_cast hcr
    have hub_l : sumPosVals l ≤ 30000 * 1000 := by
      calc sumPosVals l ≤ (nodeCount l : Int) * 1000 := sumPosVals_le_count l hvl'
        _ ≤ 30000 * 1000 := by nlinarith
    have hub_r : sumPosVals r ≤ 30000 * 1000 := by
      calc sumPosVals r ≤ (nodeCount r : Int) * 1000 := sumPosVals_le_count r hvr'
        _ ≤ 30000 * 1000 := by nlinarith
    have hi_b : i.val ≤ 30000 * 1000 := le_trans hi_ub hub_l
    have hi2_b : i2.val ≤ 30000 * 1000 := le_trans hi2_ub hub_r
    -- i1 = v + i via add_val
    have hbnd1 : -2 ^ 63 ≤ v.val + i.val ∧ v.val + i.val < 2 ^ 63 := by
      constructor
      · nlinarith [hi_nn, hvlo, hvhi, hi_nn, hi_b]
      · nlinarith [hi_nn, hvlo, hvhi, hi_b]
    obtain ⟨i1, hi1_eq, hi1_val⟩ := add_val v i hbnd1.1 hbnd1.2
    -- through = i1 + i2 via add_val
    have hi1_lb : -1000 ≤ i1.val := by rw [hi1_val]; nlinarith [hvlo, hi_nn]
    have hbnd2 : -2 ^ 63 ≤ i1.val + i2.val ∧ i1.val + i2.val < 2 ^ 63 := by
      constructor
      · nlinarith [hi1_lb, hi2_nn, hi2_b]
      · nlinarith [hi1_val, hi_nn, hi2_nn, hvhi, hi_b, hi2_b]
    obtain ⟨through, hthrough_eq, hthrough_val⟩ := add_val i1 i2 hbnd2.1 hbnd2.2
    -- child_best = max bl br
    obtain ⟨cb, hcb_eq, hcb_val⟩ := max_i64_val bl br
    -- final = max through cb
    obtain ⟨res, hres_eq, hres_val⟩ := max_i64_val through cb
    refine ⟨res, ?_, ?_⟩
    · -- best (Node v l r) = ok res
      rw [best_Node_eq]
      simp only [hgl, hgr, hi_eq, hi1_eq, hi2_eq, hthrough_eq, hbl_eq, hbr_eq, hcb_eq, hres_eq,
        bind_ok]
    · -- res.val ≤ sumPosVals (Node v l r)
      rw [sumPosVals_Node]
      -- bounds on through and cb
      have hthrough_le : through.val ≤ sumPosVals l + sumPosVals r + max v.val 0 := by
        rw [hthrough_val, hi1_val]
        have hi_le' : i.val ≤ sumPosVals l := hi_ub
        have hi2_le' : i2.val ≤ sumPosVals r := hi2_ub
        have hv_le : v.val ≤ max v.val 0 := le_max_left _ _
        omega
      have hcb_le : cb.val ≤ sumPosVals l + sumPosVals r := by
        rcases hcb_val with h | h
        · rw [h]; nlinarith [hbl_le, hgr0]
        · rw [h]; nlinarith [hbr_le, hbl0]
      rcases hres_val with h | h
      · rw [h]; omega
      · rw [h]; omega

/-- Whenever the function returns a result r, r is at most the sum of val(n) over all nodes n of root whose value is positive (this sum is 0 if root has no positive-valued node).
  Preconditions: root is a finite binary tree with at least one node and at most 30000 nodes, and every node value is an integer in [-1000, 1000]. -/
theorem spec_5 (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root) :
    ∀ r : I64, max_path_sum root = ok r → r.val ≤ sumPosVals root := by
  intro r hr
  obtain ⟨v, hv, hle⟩ := best_le root hsize hvals
  rw [max_path_sum] at hr
  -- hr : best root = ok r, hv : best root = ok v
  have hrv : ok r = ok v := hr.symm.trans hv
  have hrw : r = v := Aeneas.Std.Result.ok_injective hrv
  rw [hrw]; exact hle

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
