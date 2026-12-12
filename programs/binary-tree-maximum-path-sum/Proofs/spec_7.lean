import Aegis.MaxPathSum.Code.Funs

/-
Proof of `spec_7` (binary-tree-maximum-path-sum).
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

/-- Helper: `gain` of a null node is zero. -/
theorem gain_null : gain .Null = ok 0#i64 := by
  simp only [gain]

/-- Helper: `best` of a null node is NEG. -/
theorem best_null : best .Null = ok NEG := by
  simp only [best]

theorem tryMk_val_eq (v : Std.I64) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (v.val) = ok v := by
  have hbnd : (-2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ (v.val)) ∧ ((v.val) < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) := by
    rw [IScalarTy.I64_numBits_eq]
    have hval : v.val = v.bv.toInt := rfl
    constructor
    · have h := BitVec.toInt_intMin_of_pos (v := 64) (by norm_num)
      have hle := BitVec.toInt_intMin_le (w := 64) (x := v.bv)
      rw [hval]
      rw [show (64 : Nat) - 1 = 63 from rfl] at *
      rw [h] at hle
      simpa using hle
    · have h := BitVec.toInt_lt (w := 64) (x := v.bv)
      rw [hval]
      simpa using h
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (v.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [decide_eq_true_eq]
    exact hbnd
  have hrt : Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (v.val) hbnd = v := by
    cases v with
    | mk bv =>
      have hnum : Aeneas.Std.IScalarTy.I64.numBits = 64 := IScalarTy.I64_numBits_eq
      unfold Aeneas.Std.IScalar.ofIntCore
      simp only [hnum]
      congr 1
      rw [← BitVec.toNat_inj]
      show (bv.toInt % 2 ^ 64).toNat = bv.toNat
      have hlt : bv.toNat < 2 ^ 64 := bv.isLt
      have h2 : (2 : ℤ) ^ 64 = 18446744073709551616 := by norm_num
      have h2n : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
      rw [h2] at *
      rw [h2n] at hlt
      rcases lt_or_ge (2 * bv.toNat) (18446744073709551616 : Nat) with hcase | hcase
      · have h := BitVec.toInt_eq_toNat_of_lt (x := bv) hcase
        rw [h]
        have hge : (0 : ℤ) ≤ (bv.toNat : ℤ) := by positivity
        omega
      · have h := BitVec.toInt_eq_toNat_cond bv
        have hpow : (2 : Nat) ^ IScalarTy.I64.numBits = 18446744073709551616 := by
          rw [hnum]; norm_num
        rw [hpow, if_neg (by omega)] at h
        omega
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos hb]
  show ok (Aeneas.Std.IScalar.ofIntCore (v.val) _) = ok v
  rw [hrt]

/-- Key: adding two `Std.I64` values in the monad gives `tryMk` of their sum. -/
theorem i64_add_eq (x y : Std.I64) :
    (@HAdd.hAdd Std.I64 Std.I64 (Result Std.I64) Aeneas.Std.instHAddIScalarResult x y)
      = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 ((x : ℤ) + (y : ℤ)) := by
  rfl

/-- `gain` of a single node with two null children returns the node value. -/
theorem gain_node_single (wb : Std.I64) : gain (.Node wb .Null .Null) = ok wb := by
  simp only [gain, max_i64, positive, gain_null, Std.pure_bind, le_refl,
    gt_iff_lt, lt_irrefl, ite_true, ite_false]
  rw [i64_add_eq]
  have hv : ((wb : ℤ) + ((0#i64 : Std.I64) : ℤ)) = wb.val := by norm_num
  rw [hv, tryMk_val_eq]

/-- `best` of a single node with two null children. -/
theorem best_node_single (wb : Std.I64) :
    best (.Node wb .Null .Null) = max_i64 wb NEG := by
  have htk : Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 ((wb : ℤ) + ((0#i64 : Std.I64) : ℤ)) = ok wb := by
    have hv : ((wb : ℤ) + ((0#i64 : Std.I64) : ℤ)) = wb.val := by norm_num
    rw [hv, tryMk_val_eq]
  simp only [best, gain_null, positive, max_i64, Std.pure_bind, le_refl,
    gt_iff_lt, lt_irrefl, ite_true, ite_false, i64_add_eq, htk]

/-- `max_i64` always succeeds and its value is the maximum of the two values. -/
theorem max_i64_eq_ok (x y : Std.I64) :
    max_i64 x y = ok (if x.val ≥ y.val then x else y) := by
  unfold max_i64
  by_cases h : x.val ≥ y.val
  · rw [if_pos (by omega : x ≥ y), if_pos h]
  · rw [if_neg (by omega : ¬ x ≥ y), if_neg h]

theorem max_i64_val (x y : Std.I64) (v : Std.I64) (hv : max_i64 x y = ok v) :
    v.val = max x.val y.val := by
  rw [max_i64_eq_ok] at hv
  have hve : (if x.val ≥ y.val then x else y) = v := by
    simpa using hv
  by_cases h : x.val ≥ y.val
  · rw [if_pos h] at hve
    subst hve; simp only [max_eq_left h]
  · rw [if_neg h] at hve
    subst hve; simp only [max_eq_right (le_of_not_ge h)]

/-- The monadic sum of two `I64` values whose integer sum is in range succeeds. -/
theorem i64_add_ok (x y : Std.I64)
    (h : (-2 ^ 63 ≤ x.val + y.val ∧ x.val + y.val < 2 ^ 63)) :
    ∃ z : Std.I64, (@HAdd.hAdd Std.I64 Std.I64 (Result Std.I64)
        Aeneas.Std.instHAddIScalarResult x y) = ok z ∧ z.val = x.val + y.val := by
  have hbnd : (-2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ (x.val + y.val)) ∧
      ((x.val + y.val) < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) := by
    rw [IScalarTy.I64_numBits_eq]; exact h
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (x.val + y.val) hbnd,
    ?_, IScalar.ofInt_val_eq _⟩
  rw [i64_add_eq]
  have key := tryMk_val_eq (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
    (x.val + y.val) hbnd)
  rw [IScalar.ofInt_val_eq] at key
  exact key

/-- The node `best` body, with the two `positive` calls resolved to `ok GL` and
    `ok GR`, returns the stated maximum (when the intermediate sums are in range). -/
theorem best_node_block {v GL GR bl br : Std.I64} {r' : Std.I64}
    (hv1 : -2 ^ 63 ≤ v.val + GL.val ∧ v.val + GL.val < 2 ^ 63)
    (hv2 : -2 ^ 63 ≤ (v.val + GL.val) + GR.val ∧ (v.val + GL.val) + GR.val < 2 ^ 63)
    (hkey :
      (do let i ← ok GL
          let i1 ← v + i
          let i2 ← ok GR
          let through ← i1 + i2
          let child_best ← max_i64 bl br
          max_i64 through child_best) = ok r') :
    r'.val = max (v.val + GL.val + GR.val) (max bl.val br.val) := by
  obtain ⟨z1, he1, hz1⟩ := i64_add_ok v GL hv1
  obtain ⟨z2, he2, hz2⟩ := i64_add_ok z1 GR (by rw [hz1]; exact hv2)
  simp only [Std.pure_bind, he1, he2, max_i64_eq_ok] at hkey
  have hreq : r' = (if z2.val ≥ (if bl.val ≥ br.val then bl else br).val
      then z2 else if bl.val ≥ br.val then bl else br) := by
    simpa using hkey.symm
  rw [hreq, hz2, hz1]
  by_cases h : bl.val ≥ br.val
  · rw [if_pos h]
    by_cases hc : (v.val + GL.val + GR.val) ≥ bl.val
    · rw [if_pos hc]; omega
    · rw [if_neg hc]; omega
  · rw [if_neg h]
    by_cases hc : (v.val + GL.val + GR.val) ≥ br.val
    · rw [if_pos hc]; omega
    · rw [if_neg hc]; omega

/-- Evaluation of `best` on a node in terms of its children's `gain`/`best`
    values, as an integer identity for the returned result. -/
theorem best_node_val {v : Std.I64} {l r : Tree} {r' : Std.I64}
    (gl gr : Std.I64) (hgl : gain l = ok gl) (hgr : gain r = ok gr)
    (bl br : Std.I64) (hbl : best l = ok bl) (hbr : best r = ok br)
    (hv : -1000 ≤ v.val ∧ v.val ≤ 1000)
    (hglb : -1000 ≤ gl.val ∧ gl.val ≤ 1000)
    (hgrb : -1000 ≤ gr.val ∧ gr.val ≤ 1000)
    (hkey : best (.Node v l r) = ok r') :
    r'.val =
      max (v.val + max gl.val 0 + max gr.val 0) (max bl.val br.val) := by
  have h0val : (0#i64 : Std.I64).val = 0 := rfl
  have hkey' : (best (.Node v l r)) = ok r' := hkey
  -- unfold the definition of best, then substitute the children's values.
  simp only [best] at hkey'
  rw [hgl, hgr] at hkey'
  rw [hbl, hbr] at hkey'
  simp only [Std.pure_bind] at hkey'
  -- Now positive gl, positive gr, etc. Resolve them by cases on signs.
  -- positive gl
  rcases lt_or_ge 0 gl.val with hglpos | hgneg
  · have hg1 : positive gl = ok gl := by
      show (if gl > 0#i64 then ok gl else ok 0#i64) = ok gl
      rw [if_pos]; show gl.val > (0#i64 : Std.I64).val; rw [h0val]; omega
    rw [hg1] at hkey'
    rcases lt_or_ge 0 gr.val with hgrpos | hgneg
    · have hg2 : positive gr = ok gr := by
        show (if gr > 0#i64 then ok gr else ok 0#i64) = ok gr
        rw [if_pos]; show gr.val > (0#i64 : Std.I64).val; rw [h0val]; omega
      rw [hg2] at hkey'
      have h := best_node_block (v := v) (GL := gl) (GR := gr)
        (by omega) (by omega) hkey'
      rw [h]
      have e1 : max gl.val 0 = gl.val := max_eq_left (le_of_lt hglpos)
      have e2 : max gr.val 0 = gr.val := max_eq_left (le_of_lt hgrpos)
      simp only [e1, e2]
    · have hg2 : positive gr = ok 0#i64 := by
        show (if gr > 0#i64 then ok gr else ok 0#i64) = ok 0#i64
        rw [if_neg]; show ¬ (gr.val > (0#i64 : Std.I64).val); rw [h0val]; omega
      rw [hg2] at hkey'
      have h := best_node_block (v := v) (GL := gl) (GR := (0#i64 : Std.I64))
        (by omega) (by omega) hkey'
      rw [h]
      have e1 : max gl.val 0 = gl.val := max_eq_left (le_of_lt hglpos)
      have e2 : max gr.val 0 = 0 := max_eq_right hgneg
      simp only [e1, e2, h0val]
  · -- gl.val ≤ 0 : positive gl resolves to ok (0#i64)
    have hg1 : positive gl = ok 0#i64 := by
      show (if gl > 0#i64 then ok gl else ok 0#i64) = ok 0#i64
      rw [if_neg]; show ¬ (gl.val > (0#i64 : Std.I64).val); rw [h0val]; omega
    rw [hg1] at hkey'
    have hglneg : gl.val ≤ 0 := hgneg
    rcases lt_or_ge 0 gr.val with hgrpos | hgneg
    · have hg2 : positive gr = ok gr := by
        show (if gr > 0#i64 then ok gr else ok 0#i64) = ok gr
        rw [if_pos]; show gr.val > (0#i64 : Std.I64).val; rw [h0val]; omega
      rw [hg2] at hkey'
      have h := best_node_block (v := v) (GL := (0#i64 : Std.I64)) (GR := gr)
        (by omega) (by omega) hkey'
      rw [h]
      have e1 : max gl.val 0 = 0 := max_eq_right hglneg
      have e2 : max gr.val 0 = gr.val := max_eq_left (le_of_lt hgrpos)
      simp only [e1, e2, h0val]
    · have hg2 : positive gr = ok 0#i64 := by
        show (if gr > 0#i64 then ok gr else ok 0#i64) = ok 0#i64
        rw [if_neg]; show ¬ (gr.val > (0#i64 : Std.I64).val); rw [h0val]; omega
      rw [hg2] at hkey'
      have h := best_node_block (v := v) (GL := (0#i64 : Std.I64)) (GR := (0#i64 : Std.I64))
        (by omega) (by omega) hkey'
      rw [h]
      have e1 : max gl.val 0 = 0 := max_eq_right hglneg
      have e2 : max gr.val 0 = 0 := max_eq_right hgneg
      simp only [e1, e2, h0val]

/-- `best` of a single nonnegative-valued node returns the value itself. -/
theorem best_node_single_ok (w : Std.I64) (hwN : w ≥ NEG) :
    best (.Node w .Null .Null) = ok w := by
  rw [best_node_single, max_i64_eq_ok, if_pos]
  show w.val ≥ NEG.val; exact hwN

/-- Value of `best` on `Node v (Node w Null Null) Null` (left-heavy path). -/
theorem best_node_left_path (v w : Std.I64) (r : Std.I64)
    (hwN : w ≥ NEG) (hv : -1000 ≤ v.val ∧ v.val ≤ 1000) (hw : -1000 ≤ w.val ∧ w.val ≤ 1000)
    (hkey : max_path_sum (.Node v (.Node w .Null .Null) .Null) = ok r) :
    r.val = max (v.val + max w.val 0) w.val := by
  have hNEG : NEG.val = (-1000000000000 : Int) := by
    show (NEG.bv).toInt = (-1000000000000 : Int); unfold NEG; decide
  have hkey' : best (.Node v (.Node w .Null .Null) .Null) = ok r := hkey
  have h := best_node_val (gl := w) (gr := 0#i64) (bl := w) (br := NEG)
    (hgl := gain_node_single w) (hgr := gain_null)
    (hbl := best_node_single_ok w hwN) (hbr := best_null)
    (hv := hv) (hglb := hw) (hgrb := ⟨by simp only [show ((0#i64 : Std.I64).val) = 0 from rfl]; omega, by simp only [show ((0#i64 : Std.I64).val) = 0 from rfl]; omega⟩) hkey'
  rw [h]
  rw [show ((0#i64 : Std.I64)).val = 0 from rfl]
  rw [max_eq_left (by omega : NEG.val ≤ w.val), max_self]
  omega

/-- Value of `best` on `Node v Null (Node w Null Null)` (right-heavy path). -/
theorem best_node_right_path (v w : Std.I64) (r : Std.I64)
    (hwN : w ≥ NEG) (hv : -1000 ≤ v.val ∧ v.val ≤ 1000) (hw : -1000 ≤ w.val ∧ w.val ≤ 1000)
    (hkey : max_path_sum (.Node v .Null (.Node w .Null .Null)) = ok r) :
    r.val = max (v.val + max w.val 0) w.val := by
  have hNEG : NEG.val = (-1000000000000 : Int) := by
    show (NEG.bv).toInt = (-1000000000000 : Int); unfold NEG; decide
  have hkey' : best (.Node v .Null (.Node w .Null .Null)) = ok r := hkey
  -- l = Null, r = Node w; gl = gain Null = 0, gr = gain(Node w) = w;
  -- bl = best Null = NEG, br = best(Node w) = w.
  have h := best_node_val (gl := 0#i64) (gr := w) (bl := NEG) (br := w)
    (hgl := gain_null) (hgr := gain_node_single w)
    (hbl := best_null) (hbr := best_node_single_ok w hwN)
    (hv := hv) (hglb := ⟨by simp only [show ((0#i64 : Std.I64).val) = 0 from rfl]; omega, by simp only [show ((0#i64 : Std.I64).val) = 0 from rfl]; omega⟩) (hgrb := hw) hkey'
  rw [h]
  rw [show ((0#i64 : Std.I64)).val = 0 from rfl]
  rw [max_eq_right (by omega : NEG.val ≤ w.val), max_self]
  omega

/-- Integer identity used by `spec_7`. -/
theorem max_path_identity (a b : Int) :
    max (a + max b 0) b = max a (max b (a + b)) := by
  rcases le_or_gt 0 b with hb | hb <;>
    rcases le_or_gt 0 a with ha | ha <;>
    rcases le_or_gt 0 (a + b) with hab | hab <;>
    simp only [max_eq_left, max_eq_right, max_def] <;>
    split_ifs <;> omega

/-- Whenever the function returns a result r, r = max(a, b, a+b), where max is the maximum of the three mathematical integers.
  Preconditions: root is either Node(a, Node(b, Null, Null), Null) or Node(a, Null, Node(b, Null, Null)), where -1000 <= a <= 1000 and -1000 <= b <= 1000. -/

theorem spec_7 (root : Tree) (a b : Int)
    (halo : -1000 ≤ a) (hahi : a ≤ 1000) (hblo : -1000 ≤ b) (hbhi : b ≤ 1000)
    (hroot : T2a a b root ∨ T2b a b root) :
    ∀ r : I64, max_path_sum root = ok r → r.val = max a (max b (a + b)) := by
  intro r hr
  rcases hroot with ⟨wa, wb, hwa, hwb, rfl⟩ | ⟨wa, wb, hwa, hwb, rfl⟩
  · -- T2a: root = Node wa (Node wb Null Null) Null
    have hwbN : wb ≥ NEG := by
      show wb.val ≥ NEG.val
      rw [hwb]
      have hNEG : NEG.val = (-1000000000000 : Int) := by
        show (NEG.bv).toInt = (-1000000000000 : Int)
        unfold NEG; decide
      rw [hNEG]; omega
    have hval := best_node_left_path wa wb r hwbN
      ⟨by rw [hwa]; exact halo, by rw [hwa]; exact hahi⟩
      ⟨by rw [hwb]; exact hblo, by rw [hwb]; exact hbhi⟩ hr
    rw [hwa, hwb] at hval
    rw [hval]
    exact max_path_identity a b
  · -- T2b: root = Node wa Null (Node wb Null Null)
    have hwbN : wb ≥ NEG := by
      show wb.val ≥ NEG.val
      rw [hwb]
      have hNEG : NEG.val = (-1000000000000 : Int) := by
        show (NEG.bv).toInt = (-1000000000000 : Int)
        unfold NEG; decide
      rw [hNEG]; omega
    have hval := best_node_right_path wa wb r hwbN
      ⟨by rw [hwa]; exact halo, by rw [hwa]; exact hahi⟩
      ⟨by rw [hwb]; exact hblo, by rw [hwb]; exact hbhi⟩ hr
    rw [hwa, hwb] at hval
    rw [hval]
    exact max_path_identity a b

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
