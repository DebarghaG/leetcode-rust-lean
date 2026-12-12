import Aegis.MaxPathSum.Code.Funs

/-
Proof of `spec_4` (binary-tree-maximum-path-sum).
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

end AegisSpec.MaxPathSum

section -- inlined from Aegis.MaxPathSum.Code.Helpers

namespace Aegis.MaxPathSum

open Aeneas Aeneas.Std Result ControlFlow Error

/-! ## Mirror integer-valued functions -/

def ncount : Tree → ℤ
  | .Null => 0
  | .Node _ l r => ncount l + ncount r + 1

def treeVals : Tree → List Std.I64
  | .Null => []
  | .Node v l r => v :: (treeVals l ++ treeVals r)

/-- node-value bound predicate -/
def ValBound (t : Tree) : Prop :=
  ∀ v ∈ treeVals t, -1000 ≤ v.val ∧ v.val ≤ 1000

def gVal : Tree → ℤ
  | .Null => 0
  | .Node v l r => v.val + max 0 (max (gVal l) (gVal r))

def bVal : Tree → ℤ
  | .Null => -1000000000000
  | .Node v l r =>
      max ((v.val + max 0 (gVal l)) + max 0 (gVal r)) (max (bVal l) (bVal r))

/-! ## Result arithmetic lemmas -/

theorem max_i64_eq (a b : Std.I64) : max_i64 a b = ok (max a b) := by
  unfold max_i64
  split
  · exact congrArg ok (max_eq_left ‹a ≥ b›).symm
  · exact congrArg ok (max_eq_right (le_of_not_ge ‹¬ a ≥ b›)).symm

theorem positive_eq (x : Std.I64) : positive x = ok (max 0#i64 x) := by
  unfold positive
  split
  · exact congrArg ok (max_eq_right (le_of_lt ‹x > 0#i64›)).symm
  · exact congrArg ok (max_eq_left (le_of_not_gt ‹¬ x > 0#i64›)).symm

theorem add_eq_ok_of_range (a b : Std.I64)
    (h1 : -2^(64-1) ≤ a.val + b.val) (h2 : a.val + b.val < 2^(64-1)) :
    (a + b : Result Std.I64) = ok (IScalar.ofInt (a.val + b.val)
      ⟨by show (-2^(64-1) : ℤ) ≤ a.val + b.val; exact h1,
        by show a.val + b.val ≤ (2^(64-1) - 1 : ℤ); omega⟩) := by
  show (a.add b : Result Std.I64) = ok (IScalar.ofInt (a.val + b.val) _)
  unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt
  have hcb : IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true := by
    unfold IScalar.check_bounds
    rw [decide_eq_true_eq]
    constructor
    · simpa using h1
    · simpa using h2
  rw [dif_pos hcb]
  rfl

theorem ofInt_val (x : ℤ) (h : (-2^(64-1) : ℤ) ≤ x ∧ x ≤ (2^(64-1) - 1 : ℤ)) :
    (IScalar.ofInt x ⟨by show (-2^(64-1) : ℤ) ≤ x; exact h.1,
        by show x ≤ (2^(64-1) - 1 : ℤ); exact h.2⟩ : Std.I64).val = x := by
  have hb : IScalar.cMin IScalarTy.I64 ≤ x ∧ x ≤ IScalar.cMax IScalarTy.I64 := by
    constructor
    · show IScalar.cMin IScalarTy.I64 ≤ x
      rw [show IScalar.cMin IScalarTy.I64 = -2^(64-1) from by decide]
      exact h.1
    · show x ≤ IScalar.cMax IScalarTy.I64
      rw [show IScalar.cMax IScalarTy.I64 = (2^(64-1) - 1 : ℤ) from by decide]
      exact h.2
  exact IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 x hb)

theorem ncount_nonneg (t : Tree) : 0 ≤ ncount t := by
  induction t with
  | Null => simp [ncount]
  | Node _ l r ihl ihr => simp only [ncount]; linarith

/-! ## Bounds on the mirror functions -/

theorem gVal_bound (t : Tree) (h : ValBound t) :
    -(1000 * (ncount t)) ≤ gVal t ∧ gVal t ≤ 1000 * (ncount t) := by
  induction t with
  | Null => simp [gVal, ncount]
  | Node v l r ihl ihr =>
    have hl := ihl (fun w hw => h w (by simp [treeVals, hw]))
    have hr := ihr (fun w hw => h w (by simp [treeVals, hw]))
    simp only [gVal, ncount]
    constructor
    · have hmax : -(1000 * (ncount l + ncount r)) ≤ max (gVal l) (gVal r) := by
        rcases le_total (gVal l) (gVal r) with hle | hle
        · rw [max_eq_right hle]; nlinarith [hl.1]
        · rw [max_eq_left hle]; nlinarith [hr.1]
      have hge : max (gVal l) (gVal r) ≤ max 0 (max (gVal l) (gVal r)) :=
        le_max_right _ _
      have hv : (-1000 : ℤ) ≤ v.val := (h v (by simp [treeVals])).1
      nlinarith [hmax, hge, hv]
    · have hmax : max (gVal l) (gVal r) ≤ 1000 * (ncount l + ncount r) := by
        rcases le_total (gVal l) (gVal r) with hle | hle
        · rw [max_eq_right hle]; nlinarith [hl.2]
        · rw [max_eq_left hle]; nlinarith [hr.2]
      have hnc : (0:ℤ) ≤ ncount l + ncount r := by
        have := ncount_nonneg l; have := ncount_nonneg r; linarith
      have hge : max 0 (max (gVal l) (gVal r)) ≤ 1000 * (ncount l + ncount r) := by
        rcases le_total (0:ℤ) (max (gVal l) (gVal r)) with hle | hle
        · rw [max_eq_right hle]; exact hmax
        · rw [max_eq_left hle]; nlinarith [hnc]
      have hv : v.val ≤ 1000 := (h v (by simp [treeVals])).2
      nlinarith [hge, hv]

theorem bVal_bound (t : Tree) (h : ValBound t) :
    bVal t ≤ 1000 * (ncount t) := by
  induction t with
  | Null => simp [bVal, ncount]
  | Node v l r ihl ihr =>
    have hl := ihl (fun w hw => h w (by simp [treeVals, hw]))
    have hr := ihr (fun w hw => h w (by simp [treeVals, hw]))
    have hgl := gVal_bound l (fun w hw => h w (by simp [treeVals, hw]))
    have hgr := gVal_bound r (fun w hw => h w (by simp [treeVals, hw]))
    simp only [bVal, ncount]
    set gl := gVal l
    set gr := gVal r
    have hv : v.val ≤ 1000 := (h v (by simp [treeVals])).2
    have hthrough : (v.val + max 0 gl) + max 0 gr ≤ 1000 * (ncount l + ncount r + 1) := by
      have hglmax : max 0 gl ≤ 1000 * ncount l := by
        rcases le_total (0:ℤ) gl with hle | hle
        · rw [max_eq_right hle]; exact hgl.2
        · rw [max_eq_left hle]; nlinarith [hgl.2]
      have hgrmax : max 0 gr ≤ 1000 * ncount r := by
        rcases le_total (0:ℤ) gr with hle | hle
        · rw [max_eq_right hle]; exact hgr.2
        · rw [max_eq_left hle]; nlinarith [hgr.2]
      nlinarith [hglmax, hgrmax, hv]
    have hnl := ncount_nonneg l
    rcases le_total (bVal l) (bVal r) with hbl | hbr
    · rw [max_eq_right hbl]
      have hbr1 : bVal r ≤ 1000 * (ncount l + ncount r + 1) := by nlinarith [hr, hnl]
      exact max_le hthrough hbr1
    · rw [max_eq_left hbr]
      have hbl1 : bVal l ≤ 1000 * (ncount l + ncount r + 1) := by nlinarith [hl, hnl]
      exact max_le hthrough hbl1

theorem gVal_lower_bound (t : Tree) (h : ValBound t) :
    -(1000 * (ncount t)) ≤ gVal t := by
  induction t with
  | Null => simp [gVal, ncount]
  | Node v l r ihl ihr =>
    have hl := ihl (fun w hw => h w (by simp [treeVals, hw]))
    have hr := ihr (fun w hw => h w (by simp [treeVals, hw]))
    simp only [gVal, ncount]
    have hv : (-1000 : ℤ) ≤ v.val := (h v (by simp [treeVals])).1
    have hzero : (0:ℤ) ≤ max 0 (max (gVal l) (gVal r)) := le_max_left _ _
    have hnl := ncount_nonneg l
    have hnr := ncount_nonneg r
    have hmaxgr : -(1000 * (ncount l + ncount r)) ≤ max (gVal l) (gVal r) := by
      rcases le_total (gVal l) (gVal r) with hle | hle
      · rw [max_eq_right hle]; nlinarith [hr, hnl]
      · rw [max_eq_left hle]; nlinarith [hl, hnr]
    nlinarith [hv, hzero, hmaxgr, hnl, hnr]

theorem bVal_lower_bound (t : Tree) (h : ValBound t) :
    -(1000000000000 : ℤ) ≤ bVal t := by
  induction t with
  | Null => simp [bVal]
  | Node v l r ihl ihr =>
    simp only [bVal]
    have hl := gVal_bound l (fun w hw => h w (by simp [treeVals, hw]))
    have hr := gVal_bound r (fun w hw => h w (by simp [treeVals, hw]))
    have hvlo : (-1000 : ℤ) ≤ v.val := (h v (by simp [treeVals])).1
    have hthrough : (-1000 : ℤ) ≤ (v.val + max 0 (gVal l)) + max 0 (gVal r) := by
      have h1 : (0:ℤ) ≤ max 0 (gVal l) := le_max_left _ _
      have h2 : (0:ℤ) ≤ max 0 (gVal r) := le_max_left _ _
      nlinarith [h1, h2]
    have hlb : max (bVal l) (bVal r) ≥ -(1000000000000 : ℤ) := by
      rcases le_total (bVal l) (bVal r) with hle | hle
      · rw [max_eq_right hle]; exact ihr (fun w hw => h w (by simp [treeVals, hw]))
      · rw [max_eq_left hle]; exact ihl (fun w hw => h w (by simp [treeVals, hw]))
    have hmax : (-1000 : ℤ) ≤ max ((v.val + max 0 (gVal l)) + max 0 (gVal r)) (max (bVal l) (bVal r)) :=
      le_trans hthrough (le_max_left _ _)
    linarith [hmax, hlb]

/-- monotonicity of `bVal` in the left/right subtrees -/
theorem bVal_le_node_l (v : Std.I64) (l r : Tree) :
    bVal l ≤ bVal (.Node v l r) := by
  simp only [bVal]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

theorem bVal_le_node_r (v : Std.I64) (l r : Tree) :
    bVal r ≤ bVal (.Node v l r) := by
  simp only [bVal]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-! ## Evaluation of `gain` and `best` -/

theorem gain_eq (t : Tree) (h : ValBound t) (hsize : ncount t ≤ 30000) :
    ∃ c : Std.I64, gain t = ok c ∧ c.val = gVal t := by
  induction t with
  | Null => exact ⟨0#i64, by simp [gain], by simp [gVal]⟩
  | Node v l r ihl ihr =>
    have hszn : ncount (Tree.Node v l r) = ncount l + ncount r + 1 := rfl
    have hnl := ncount_nonneg l
    have hnr := ncount_nonneg r
    have hszl : ncount l ≤ 30000 := by omega
    have hszr : ncount r ≤ 30000 := by omega
    obtain ⟨cl, hcl, hclv⟩ := ihl (fun w hw => h w (by simp [treeVals, hw])) hszl
    obtain ⟨cr, hcr, hcrv⟩ := ihr (fun w hw => h w (by simp [treeVals, hw])) hszr
    have hgb := gVal_bound l (fun w hw => h w (by simp [treeVals, hw]))
    have hgrb := gVal_bound r (fun w hw => h w (by simp [treeVals, hw]))
    rw [gain, hcl, hcr]
    simp only [max_i64_eq, positive_eq, bind_ok]
    set m : Std.I64 := max 0#i64 (max cl cr) with hm
    have hmval : m.val = max 0 (max (gVal l) (gVal r)) := by
      simp [hm, hclv, hcrv]
    have hmnonneg : (0:ℤ) ≤ m.val := by rw [hmval]; exact le_max_left _ _
    have hsz : ncount l + ncount r ≤ 29999 := by
      have : ncount l + ncount r + 1 ≤ 30000 := hsize
      omega
    have hmhi : m.val ≤ 1000 * (ncount l + ncount r) := by
      rw [hmval]
      have h1 : gVal l ≤ 1000 * ncount l := hgb.2
      have h2 : gVal r ≤ 1000 * ncount r := hgrb.2
      have hnl := ncount_nonneg l
      have hnr := ncount_nonneg r
      rcases le_total (0:ℤ) (max (gVal l) (gVal r)) with hle | hle
      · rw [max_eq_right hle]
        rcases le_total (gVal l) (gVal r) with hle2 | hle2
        · rw [max_eq_right hle2]; nlinarith [h1, h2, hnl, hnr]
        · rw [max_eq_left hle2]; nlinarith [h1, h2, hnl, hnr]
      · rw [max_eq_left hle]; nlinarith [hnl]
    have hvlo : (-1000 : ℤ) ≤ v.val := (h v (by simp [treeVals])).1
    have hvhi : v.val ≤ 1000 := (h v (by simp [treeVals])).2
    have hmhi' : m.val ≤ 30000000 := by nlinarith [hmhi, hsz]
    have hpow : (2:ℤ)^(64-1) = 9223372036854775808 := by norm_num
    set c : Std.I64 := IScalar.ofInt (v.val + m.val)
      ⟨by show (-2^(64-1) : ℤ) ≤ v.val + m.val; omega,
        by show v.val + m.val ≤ (2^(64-1) - 1 : ℤ); omega⟩ with hcdef
    have hc : (v + m : Result Std.I64) = ok c :=
      add_eq_ok_of_range v m
        (by show (-2^(64-1) : ℤ) ≤ v.val + m.val; omega)
        (by show v.val + m.val < (2^(64-1) : ℤ); omega)
    refine ⟨c, hc, ?_⟩
    have hcv : c.val = v.val + m.val := by
      exact ofInt_val (v.val + m.val)
        ⟨by show (-2^(64-1) : ℤ) ≤ v.val + m.val; omega,
          by show v.val + m.val ≤ (2^(64-1) - 1 : ℤ); omega⟩
    rw [gVal, ← hmval]
    omega

theorem neg_val : (NEG : Std.I64).val = -1000000000000 := by
  unfold NEG; decide

theorem max_val_eq (a b : Std.I64) : (max a b).val = max a.val b.val := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, max_eq_right ((IScalar.le_equiv a b).mp hab)]
  · rw [max_eq_left hab, max_eq_left ((IScalar.le_equiv b a).mp hab)]

theorem best_eq (t : Tree) (h : ValBound t) (hsize : ncount t ≤ 30000) :
    ∃ c : Std.I64, best t = ok c ∧ c.val = bVal t := by
  induction t with
  | Null => exact ⟨NEG, by simp [best], by simp [bVal]; exact neg_val⟩
  | Node v l r ihl ihr =>
    have hszn : ncount (Tree.Node v l r) = ncount l + ncount r + 1 := rfl
    have hnl := ncount_nonneg l
    have hnr := ncount_nonneg r
    have hszl : ncount l ≤ 30000 := by omega
    have hszr : ncount r ≤ 30000 := by omega
    obtain ⟨gl, hgl, hglv⟩ := gain_eq l (fun w hw => h w (by simp [treeVals, hw])) hszl
    obtain ⟨gr, hgr, hgrv⟩ := gain_eq r (fun w hw => h w (by simp [treeVals, hw])) hszr
    obtain ⟨bl, hbl, hblv⟩ := ihl (fun w hw => h w (by simp [treeVals, hw])) hszl
    obtain ⟨br, hbr, hbrv⟩ := ihr (fun w hw => h w (by simp [treeVals, hw])) hszr
    have hglb := gVal_bound l (fun w hw => h w (by simp [treeVals, hw]))
    have hgrb := gVal_bound r (fun w hw => h w (by simp [treeVals, hw]))
    have hblb := bVal_lower_bound l (fun w hw => h w (by simp [treeVals, hw]))
    have hbrb := bVal_lower_bound r (fun w hw => h w (by simp [treeVals, hw]))
    have hbllb := bVal_bound l (fun w hw => h w (by simp [treeVals, hw]))
    have hbrlb := bVal_bound r (fun w hw => h w (by simp [treeVals, hw]))
    rw [best, hgl, hgr, hbl, hbr]
    simp only [max_i64_eq, positive_eq, bind_ok]
    -- ii = max 0 gl, ii2 = max 0 gr
    set ii : Std.I64 := max 0#i64 gl with hii
    set ii2 : Std.I64 := max 0#i64 gr with hii2
    have hii_val : ii.val = max 0 (gVal l) := by simp [hii, hglv]
    have hii2_val : ii2.val = max 0 (gVal r) := by simp [hii2, hgrv]
    -- bounds on ii, ii2
    have hii_lo : (0:ℤ) ≤ ii.val := by rw [hii_val]; exact le_max_left _ _
    have hii_hi : ii.val ≤ 1000 * ncount l := by
      rw [hii_val]
      rcases le_total (0:ℤ) (gVal l) with hle | hle
      · rw [max_eq_right hle]; exact hglb.2
      · rw [max_eq_left hle]; nlinarith [hglb.2]
    have hii2_lo : (0:ℤ) ≤ ii2.val := by rw [hii2_val]; exact le_max_left _ _
    have hii2_hi : ii2.val ≤ 1000 * ncount r := by
      rw [hii2_val]
      rcases le_total (0:ℤ) (gVal r) with hle | hle
      · rw [max_eq_right hle]; exact hgrb.2
      · rw [max_eq_left hle]; nlinarith [hgrb.2]
    have hvlo : (-1000 : ℤ) ≤ v.val := (h v (by simp [treeVals])).1
    have hvhi : v.val ≤ 1000 := (h v (by simp [treeVals])).2
    have hpow : (2:ℤ)^(64-1) = 9223372036854775808 := by norm_num
    -- witness: through value and child value as I64
    -- c1 = v + ii, c2 = c1 + ii2
    set c1 : Std.I64 := IScalar.ofInt (v.val + ii.val)
      ⟨by show (-2^(64-1) : ℤ) ≤ v.val + ii.val; omega,
        by show v.val + ii.val ≤ (2^(64-1) - 1 : ℤ); omega⟩ with hc1def
    have hc1val : c1.val = v.val + ii.val := ofInt_val (v.val + ii.val)
      ⟨by show (-2^(64-1) : ℤ) ≤ v.val + ii.val; omega,
        by show v.val + ii.val ≤ (2^(64-1) - 1 : ℤ); omega⟩
    have hpow63 : (2:ℤ)^(64-1) = 9223372036854775808 := by norm_num
    set c2 : Std.I64 := IScalar.ofInt (c1.val + ii2.val)
      ⟨by show (-2^(64-1) : ℤ) ≤ c1.val + ii2.val; omega,
        by show c1.val + ii2.val ≤ (2^(64-1) - 1 : ℤ); omega⟩ with hc2def
    have hc2val : c2.val = c1.val + ii2.val := ofInt_val (c1.val + ii2.val)
      ⟨by show (-2^(64-1) : ℤ) ≤ c1.val + ii2.val; omega,
        by show c1.val + ii2.val ≤ (2^(64-1) - 1 : ℤ); omega⟩
    have hvi : (v + ii : Result Std.I64) = ok c1 :=
      add_eq_ok_of_range v ii
        (by show (-2^(64-1) : ℤ) ≤ v.val + ii.val; omega)
        (by show v.val + ii.val < (2^(64-1) : ℤ); omega)
    have hvi2 : (c1 + ii2 : Result Std.I64) = ok c2 :=
      add_eq_ok_of_range c1 ii2
        (by show (-2^(64-1) : ℤ) ≤ c1.val + ii2.val; omega)
        (by show c1.val + ii2.val < (2^(64-1) : ℤ); omega)
    refine ⟨max c2 (max bl br), ?_, ?_⟩
    · rw [hvi]
      simp only [bind_ok]
      rw [hvi2]
      simp only [bind_ok]
    · -- value equation
      rw [max_val_eq, max_val_eq, hc2val, hc1val, hii_val, hii2_val, hblv, hbrv]
      simp only [bVal]

/-- Injectivity of the `ok` constructor on Aeneas `Result`. -/
theorem ok_inj {α : Type*} {r s : α} (h : (ok r : Result α) = ok s) : r = s := by
  unfold Result.ok Result at h
  exact Data.Coinductive.ret_inj.mp h

/-- `max_path_sum` evaluates to `ok (bVal root)` under the value and size bounds. -/
theorem max_path_sum_eq (root : Tree) (h : ValBound root) (hsize : ncount root ≤ 30000) :
    ∃ c : Std.I64, max_path_sum root = ok c ∧ c.val = bVal root := by
  obtain ⟨c, hc, hcv⟩ := best_eq root h hsize
  exact ⟨c, by rw [max_path_sum, hc], hcv⟩

end Aegis.MaxPathSum

end -- Aegis.MaxPathSum.Code.Helpers

namespace AegisSpec.MaxPathSum
open Aegis.MaxPathSum

/-- The sum of node values along a downward chain `L` in `l` is bounded by `gVal l`. -/
theorem downChain_sum_le : ∀ {l : Tree} {L : List Tree}, DownChain l L →
    (L.map nodeVal).sum ≤ gVal l := by
  intro l L h
  induction h with
  | null => simp [gVal]
  | @left v l r rest hrest ih =>
    simp only [List.map_cons, List.sum_cons, nodeVal]
    have hg : gVal l ≤ max 0 (max (gVal l) (gVal r)) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    simp only [gVal]
    have h0 : (0:ℤ) ≤ max 0 (max (gVal l) (gVal r)) := le_max_left _ _
    nlinarith [ih, hg, h0]
  | @right v l r rest hrest ih =>
    simp only [List.map_cons, List.sum_cons, nodeVal]
    have hg : gVal r ≤ max 0 (max (gVal l) (gVal r)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    simp only [gVal]
    have h0 : (0:ℤ) ≤ max 0 (max (gVal l) (gVal r)) := le_max_left _ _
    nlinarith [ih, hg, h0]

/-- Every simple path in `root` has node-value sum at most `bVal root`. -/
theorem pathSum_le_bVal : ∀ {root : Tree} {p : List Tree}, IsSimplePath root p →
    pathSum p ≤ bVal root := by
  intro root p h
  induction h with
  | @left v l r p ih hbound =>
    exact le_trans hbound (bVal_le_node_l _ _ _)
  | @right v l r p ih hbound =>
    exact le_trans hbound (bVal_le_node_r _ _ _)
  | @through v l r L R hL hR =>
    -- path = L.reverse ++ Node v l r :: R
    have hLsum := downChain_sum_le hL
    have hRsum := downChain_sum_le hR
    have hval : nodeVal (.Node v l r) = v.val := rfl
    have hsplit : pathSum (L.reverse ++ (.Node v l r :: R)) =
        (L.map nodeVal).sum + v.val + (R.map nodeVal).sum := by
      simp only [pathSum, List.map_append, List.sum_append, List.map_reverse,
        List.sum_reverse, List.map_cons, List.sum_cons, hval]
      ring
    rw [hsplit]
    -- bVal (Node v l r) ≥ v.val + gVal l + gVal r
    have hgl : gVal l ≤ max 0 (gVal l) := le_max_right _ _
    have hgr : gVal r ≤ max 0 (gVal r) := le_max_right _ _
    have hthrough : v.val + gVal l + gVal r ≤
        (v.val + max 0 (gVal l)) + max 0 (gVal r) := by nlinarith [hgl, hgr]
    have hbig : (v.val + max 0 (gVal l)) + max 0 (gVal r) ≤ bVal (.Node v l r) :=
      le_max_left _ _
    linarith [hLsum, hRsum, hthrough, hbig]

theorem nodeVals_eq_map (t : Tree) : nodeVals t = (treeVals t).map (fun x => x.val) := by
  induction t with
  | Null => simp [nodeVals, treeVals]
  | Node v l r ihl ihr => simp [nodeVals, treeVals, ihl, ihr]

/-- Whenever the function returns a result r, for every non-empty simple path P in root, the sum of val(n) over all nodes n on P is at most r. Here a simple path is a finite sequence p_0,...,p_k with k >= 0 of pairwise distinct nodes of root such that for every i with 0 <= i < k, p_i and p_{i+1} are a parent and a child in root in either order.
  Preconditions: root is a finite binary tree with at least one node and at most 30000 nodes, and every node value is an integer in [-1000, 1000]. -/
theorem spec_4 (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root) :
    ∀ r : I64, max_path_sum root = ok r → ∀ p : List Tree, IsSimplePath root p → pathSum p ≤ r.val := by
  intro r hr p hp
  -- ValBound root from ValsInRange
  have hvalbound : ValBound root := by
    intro w hw
    have hwv : w.val ∈ nodeVals root := by
      rw [nodeVals_eq_map]
      exact List.mem_map_of_mem hw
    exact hvals w.val hwv
  -- ncount root ≤ 30000 from SizeOk
  have hsizeok : ncount root ≤ 30000 := by
    have key : ∀ t : Tree, (nodeCount t : ℤ) = ncount t := by
      intro t
      induction t with
      | Null => simp [nodeCount, ncount]
      | Node v l r ihl ihr => simp only [nodeCount, ncount]; push_cast; rw [ihl, ihr]
    have := key root
    rw [← this]; exact_mod_cast hsize.2
  obtain ⟨c, hc, hcv⟩ := max_path_sum_eq root hvalbound hsizeok
  -- max_path_sum root = ok c, and hr says = ok r, so r.val = c.val
  have hrc : r.val = c.val := by
    have h2 : (ok r : Result Std.I64) = ok c := by rw [← hr, hc]
    have : r = c := ok_inj h2
    rw [this]
  rw [hrc]
  calc pathSum p ≤ bVal root := pathSum_le_bVal hp
    _ = c.val := hcv.symm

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
