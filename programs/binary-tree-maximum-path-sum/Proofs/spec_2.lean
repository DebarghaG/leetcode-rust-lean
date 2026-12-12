import Aegis.MaxPathSum.Code.Funs

/-
Proof of `spec_2` (binary-tree-maximum-path-sum).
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

theorem max_i64_total (a b : Std.I64) : ∃ c : Std.I64, Aegis.MaxPathSum.max_i64 a b = ok c := by
  unfold Aegis.MaxPathSum.max_i64
  by_cases h : a ≥ b
  · exact ⟨a, by simp [h]⟩
  · exact ⟨b, by simp [h]⟩

theorem positive_total (x : Std.I64) : ∃ y : Std.I64, Aegis.MaxPathSum.positive x = ok y := by
  unfold Aegis.MaxPathSum.positive
  by_cases h : x > 0#i64
  · exact ⟨x, by simp [h]⟩
  · exact ⟨0#i64, by simp [h]⟩

theorem i64_add_ok (a b : Std.I64)
    (hsum1 : -9223372036854775808 ≤ a.val + b.val) (hsum2 : a.val + b.val ≤ 9223372036854775806) :
    ∃ c : Std.I64, (a + b : Result Std.I64) = ok c ∧ c.val = a.val + b.val := by
  have hbits : Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 := rfl
  have hP : (-2 : Int) ^ (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 - 1) ≤ a.val + b.val ∧
      a.val + b.val < 2 ^ (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 - 1) := by
    rw [hbits]
    refine ⟨?_, ?_⟩ <;> norm_num <;> omega
  have hcb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val + b.val) = true := by
    rw [Aeneas.Std.IScalar.check_bounds, decide_eq_true_eq]
    exact hP
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val + b.val) hP, ?_⟩
  refine ⟨?_, ?_⟩
  · -- a + b = ok c
    show @Aeneas.Std.IScalar.add Aeneas.Std.IScalarTy.I64 a b = _
    rw [Aeneas.Std.IScalar.add, Aeneas.Std.IScalar.tryMk, Aeneas.Std.IScalar.tryMkOpt]
    rw [dif_pos hcb]
    rfl
  · -- c.val = a.val + b.val
    show @BitVec.toInt 64 _ = a.val + b.val
    have hrange1 : (-2:ℤ) ^ (64 - 1) ≤ a.val + b.val := by
      have h1 := hP.1; rw [hbits] at h1; norm_num at h1 ⊢; omega
    have hrange2 : a.val + b.val < (2:ℤ) ^ (64 - 1) := by
      have h2 := hP.2; rw [hbits] at h2; norm_num at h2 ⊢; omega
    show (BitVec.ofInt 64 (a.val + b.val)).toInt = a.val + b.val
    exact BitVec.toInt_ofInt_eq_self (by norm_num) hrange1 hrange2

/-- When `positive x = ok y`, the result is nonnegative and equals either `x` or `0`. -/
theorem positive_value (x : Std.I64) (y : Std.I64) (h : Aegis.MaxPathSum.positive x = ok y) :
    0 ≤ y.val ∧ (y.val = x.val ∨ y.val = 0) := by
  unfold Aegis.MaxPathSum.positive at h
  by_cases hx : x > 0#i64
  · have hy : y = x := by simpa [hx] using h.symm
    rw [hy]
    refine ⟨?_, Or.inl rfl⟩
    have hlt : (0#i64 : Std.I64) < x := hx
    exact Int.le_of_lt hlt
  · have hy : y = 0#i64 := by simpa [hx] using h.symm
    subst hy
    exact ⟨by norm_num, Or.inr rfl⟩

/-- When `max_i64 a b = ok c`, `c` equals one of the inputs. -/
theorem max_i64_value (a b : Std.I64) (c : Std.I64) (h : Aegis.MaxPathSum.max_i64 a b = ok c) :
    c = a ∨ c = b := by
  unfold Aegis.MaxPathSum.max_i64 at h
  by_cases hab : a ≥ b
  · have : c = a := by simpa [hab] using h.symm
    exact Or.inl this
  · have : c = b := by simpa [hab] using h.symm
    exact Or.inr this

/-- Bounded version of `gain`: for a tree with values in [-1000,1000], `gain` returns `ok g`
  with `|g.val| ≤ 1000 * nodeCount`. -/
theorem gain_bounded (t : Tree) (hupper : nodeCount t ≤ 30000) (hvals : ValsInRange t) :
    ∃ g : Std.I64, Aegis.MaxPathSum.gain t = ok g ∧
      -(1000 * (nodeCount t : Int)) ≤ g.val ∧ g.val ≤ 1000 * (nodeCount t : Int) := by
  induction t with
  | Null => exact ⟨0#i64, by simp only [Aegis.MaxPathSum.gain], by norm_num, by norm_num⟩
  | Node v l r ihl ihr =>
    have hvl : ValsInRange l := fun x hx => hvals x (by simp [nodeVals]; exact Or.inr (Or.inl hx))
    have hvr : ValsInRange r := fun x hx => hvals x (by simp [nodeVals]; exact Or.inr (Or.inr hx))
    have hul : nodeCount l ≤ 30000 := by simp only [nodeCount] at hupper ⊢; omega
    have hur : nodeCount r ≤ 30000 := by simp only [nodeCount] at hupper ⊢; omega
    have hv : -1000 ≤ v.val ∧ v.val ≤ 1000 := by
      have := hvals v.val (by simp [nodeVals])
      exact this
    obtain ⟨gl, hgl, hgl1, hgl2⟩ := ihl hul hvl
    obtain ⟨gr, hgr, hgr1, hgr2⟩ := ihr hur hvr
    -- bc = max of gl, gr
    obtain ⟨bc, hbc⟩ := max_i64_total gl gr
    obtain hbcval := max_i64_value gl gr bc hbc
    obtain ⟨i, hi⟩ := positive_total bc
    obtain ⟨hi0, hival⟩ := positive_value bc i hi
    -- bc.val is gl.val or gr.val
    have hbc_bound : -(1000 * (nodeCount l : Int)) ≤ bc.val ∧ bc.val ≤ 1000 * (nodeCount l : Int) ∨
        -(1000 * (nodeCount r : Int)) ≤ bc.val ∧ bc.val ≤ 1000 * (nodeCount r : Int) := by
      rcases hbcval with h | h
      · subst h; exact Or.inl ⟨hgl1, hgl2⟩
      · subst h; exact Or.inr ⟨hgr1, hgr2⟩
    -- bounds on i: 0 ≤ i.val ≤ 1000 * (count l + count r)
    have hi_ub : i.val ≤ 1000 * ((nodeCount l + nodeCount r : Nat) : Int) := by
      rcases hbc_bound with ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega
    -- the gain computation: v + i
    have hcount : (nodeCount l : Int) + (nodeCount r : Int) ≤ 29999 := by
      simp only [nodeCount] at hupper; omega
    have hadd : -9223372036854775808 ≤ v.val + i.val ∧ v.val + i.val ≤ 9223372036854775806 := by
      constructor <;> omega
    obtain ⟨c, hc, hcval⟩ := i64_add_ok v i hadd.1 hadd.2
    refine ⟨c, ?_, ?_, ?_⟩
    · -- gain (Node v l r) = ok c
      show Aegis.MaxPathSum.gain (Tree.Node v l r) = ok c
      simp only [Aegis.MaxPathSum.gain, hgl, hgr, Std.pure_bind, hbc, hi, hc]
    · -- lower bound
      simp only [nodeCount]
      push_cast
      omega
    · simp only [nodeCount]
      push_cast
      omega

/-- Bounded version of `best`: for a tree with values in [-1000,1000] and at most 30000 nodes,
    `best` returns `ok b` with `-(10^12 + 1000*nodeCount) ≤ b.val ≤ 1000*nodeCount + 1000`. -/
theorem best_bounded (t : Tree) (hupper : nodeCount t ≤ 30000) (hvals : ValsInRange t) :
    ∃ b : Std.I64, Aegis.MaxPathSum.best t = ok b ∧
      -(1000000000000 + 1000 * (nodeCount t : Int)) ≤ b.val ∧
      b.val ≤ 1000 * (nodeCount t : Int) + 1000 := by
  induction t with
  | Null =>
    have hNEGval : (NEG : Std.I64).val = -1000000000000 := by
      unfold Aegis.MaxPathSum.NEG
      rfl
    refine ⟨NEG, by simp only [Aegis.MaxPathSum.best], ?_, ?_⟩
    · show -(1000000000000 + 1000 * (nodeCount Tree.Null : Int)) ≤ (NEG : Std.I64).val
      rw [hNEGval, nodeCount]; norm_num
    · show (NEG : Std.I64).val ≤ 1000 * (nodeCount Tree.Null : Int) + 1000
      rw [hNEGval, nodeCount]; norm_num
  | Node v l r ihl ihr =>
    have hvl : ValsInRange l := fun x hx => hvals x (by simp [nodeVals]; exact Or.inr (Or.inl hx))
    have hvr : ValsInRange r := fun x hx => hvals x (by simp [nodeVals]; exact Or.inr (Or.inr hx))
    have hul : nodeCount l ≤ 30000 := by simp only [nodeCount] at hupper ⊢; omega
    have hur : nodeCount r ≤ 30000 := by simp only [nodeCount] at hupper ⊢; omega
    have hv : -1000 ≤ v.val ∧ v.val ≤ 1000 := by
      have := hvals v.val (by simp [nodeVals]); exact this
    -- gain facts
    obtain ⟨gl, hgl, hgl1, hgl2⟩ := gain_bounded l hul hvl
    obtain ⟨gr, hgr, hgr1, hgr2⟩ := gain_bounded r hur hvr
    -- positive gl, gr
    obtain ⟨i, hi⟩ := positive_total gl
    obtain ⟨ig, hig⟩ := positive_total gr
    obtain ⟨hi0, hiv⟩ := positive_value gl i hi
    obtain ⟨hi20, hi2v⟩ := positive_value gr ig hig
    -- iv = v + i
    have hbi1 : -9223372036854775808 ≤ v.val + i.val ∧ v.val + i.val ≤ 9223372036854775806 := by
      constructor <;> omega
    obtain ⟨iv, hiv_eq⟩ := i64_add_ok v i hbi1.1 hbi1.2
    have hiv_ub : i.val ≤ 1000 * (nodeCount l : Int) := by
      rcases hiv with h | h <;> omega
    have hi2_ub : ig.val ≤ 1000 * (nodeCount r : Int) := by
      rcases hi2v with h | h <;> omega
    have hbi2 : -9223372036854775808 ≤ iv.val + ig.val ∧ iv.val + ig.val ≤ 9223372036854775806 := by
      constructor <;> omega
    obtain ⟨thr, hthr, hthr_eq⟩ := i64_add_ok iv ig hbi2.1 hbi2.2
    -- child bests
    obtain ⟨bl, hbl, hbl1, hbl2⟩ := ihl hul hvl
    obtain ⟨br, hbr, hbr1, hbr2⟩ := ihr hur hvr
    -- max of through, child_best
    obtain ⟨cb, hcb⟩ := max_i64_total bl br
    obtain hcbval := max_i64_value bl br cb hcb
    -- best = max thr cb
    obtain ⟨bfinal, hbfinal⟩ := max_i64_total thr cb
    obtain hbfinalval := max_i64_value thr cb bfinal hbfinal
    refine ⟨bfinal, ?_, ?_, ?_⟩
    · -- best (Node v l r) = ok bfinal
      show Aegis.MaxPathSum.best (Tree.Node v l r) = ok bfinal
      simp only [Aegis.MaxPathSum.best, hgl, hgr, Std.pure_bind, hi, hig, hiv_eq, hthr,
        hbl, hbr, hcb, hbfinal]
    · -- lower bound
      have hthr_lo : -1000 * ((nodeCount l : Int) + (nodeCount r : Int) + 2) ≤ thr.val := by
        rw [hthr_eq]; omega
      have hthr_hi : thr.val ≤ 1000 * ((nodeCount l : Int) + (nodeCount r : Int) + 2) := by
        rw [hthr_eq]; omega
      simp only [nodeCount]
      push_cast
      rcases hcbval with rfl | rfl <;> rcases hbfinalval with rfl | rfl <;> omega
    · simp only [nodeCount]
      push_cast
      rcases hcbval with rfl | rfl <;> rcases hbfinalval with rfl | rfl <;> omega

theorem spec_2 (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root) :
    ∃ r : I64, max_path_sum root = ok r := by
  obtain ⟨b, hb, _, _⟩ := best_bounded root hsize.2 hvals
  exact ⟨b, by show Aegis.MaxPathSum.max_path_sum root = ok b; simp only [Aegis.MaxPathSum.max_path_sum, hb]⟩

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
