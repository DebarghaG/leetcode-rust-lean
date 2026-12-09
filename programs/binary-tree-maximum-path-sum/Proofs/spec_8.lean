import Aegis.MaxPathSum.Code.Funs

/-
Proof of `spec_8` (binary-tree-maximum-path-sum).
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

/-- Helper: the 64-bit range predicate. -/
def InRange64 (n : ℤ) : Prop := -2^(64-1) ≤ n ∧ n < 2^(64-1)

/-- `check_bounds I64 n = true` when `n` is in range. -/
theorem cb_eq_true {n : ℤ} (h : InRange64 n) :
    Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 n = true := by
  unfold Aeneas.Std.IScalar.check_bounds
  have hb : (-2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ n ∧
      n < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) := h
  rw [decide_eq_true_eq]
  exact hb

/-- `tryMk I64 n = ok (ofIntCore n h)` when `n` is in range. -/
theorem tryMk_eq_ok {n : ℤ} (h : InRange64 n) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 n
      = ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) n h) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos (cb_eq_true h)]
  rfl

/-- The `.val` of a core integer is the integer itself. -/
theorem ofIntCore_val {n : ℤ} (h : InRange64 n) :
    (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) n h).val = n := by
  have hb : (-2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ n ∧
      n < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) := h
  exact Aeneas.Std.IScalar.ofInt_val_eq hb

/-- Witness for a successful I64 addition. -/
def addW (a b : Std.I64) (h : InRange64 (a.val + b.val)) : Std.I64 :=
  Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val + b.val) h

theorem addW_val (a b : Std.I64) (h : InRange64 (a.val + b.val)) :
    (addW a b h).val = a.val + b.val := ofIntCore_val h

theorem add_eq_ok (a b : Std.I64) (h : InRange64 (a.val + b.val)) :
    a + b = ok (addW a b h) := by
  show Aeneas.Std.IScalar.add a b = _
  unfold Aeneas.Std.IScalar.add
  exact tryMk_eq_ok h

/-- Witness for a successful `max_i64`. -/
def maxW (a b : Std.I64) : Std.I64 := if a ≥ b then a else b

theorem ge_iff_val (a b : Std.I64) : a ≥ b ↔ a.val ≥ b.val := IScalar.le_equiv b a

theorem zero_val : (0#i64 : Std.I64).val = 0 := rfl

theorem maxW_val (a b : Std.I64) : (maxW a b).val = max a.val b.val := by
  unfold maxW
  by_cases h : a ≥ b
  · rw [if_pos h]
    have : b.val ≤ a.val := (ge_iff_val a b).mp h
    exact (max_eq_left this).symm
  · rw [if_neg h]
    have hlt : a.val < b.val := by
      have := (ge_iff_val a b).not.mp h
      omega
    exact (max_eq_right hlt.le).symm

theorem max_i64_eq_ok (a b : Std.I64) :
    max_i64 a b = ok (maxW a b) := by
  unfold max_i64
  show _ = ok (maxW a b)
  unfold maxW
  split <;> rfl

/-- Witness for a successful `positive`. -/
def posW (x : Std.I64) : Std.I64 := if x > 0#i64 then x else 0#i64

theorem posW_val (x : Std.I64) : (posW x).val = max x.val 0 := by
  unfold posW
  by_cases h : x > 0#i64
  · rw [if_pos h]
    have hx : (0:ℤ) ≤ x.val := by
      have := h.le
      simpa using this
    exact (max_eq_left hx).symm
  · rw [if_neg h]
    have hx : x.val ≤ 0 := by
      have := not_lt.mp h
      simpa using this
    rw [zero_val, max_eq_right hx]

theorem positive_eq_ok (x : Std.I64) :
    positive x = ok (posW x) := by
  unfold positive
  show _ = ok (posW x)
  unfold posW
  split <;> rfl

/-- Any value with small absolute value is in the 64-bit range. -/
theorem inRange_of_small {n : ℤ} (h1 : -2^62 ≤ n) (h2 : n ≤ 2^62) : InRange64 n := by
  show -2^(64-1) ≤ n ∧ n < 2^(64-1)
  norm_num
  constructor <;> omega

theorem i64_inRange (v : Std.I64) : InRange64 v.val := by
  show -2^(64-1) ≤ v.val ∧ v.val < 2^(64-1)
  have hev : v.val = v.bv.toInt := rfl
  have hlo : -2 ^ (64 - 1) ≤ v.val := by rw [hev]; exact BitVec.le_toInt v.bv
  have hhi : v.val < 2 ^ (64 - 1) := by
    rw [hev]; have := BitVec.toInt_le (x := v.bv); omega
  exact ⟨hlo, hhi⟩

theorem add_zero_ok (v : Std.I64) (hv : InRange64 v.val) :
    v + 0#i64 = ok v := by
  have h : InRange64 (v.val + (0#i64 : Std.I64).val) := by
    simp only [zero_val, add_zero]; exact hv
  rw [add_eq_ok v (0#i64) h]
  have hev : (addW v (0#i64) h).val = v.val := by rw [addW_val, zero_val]; omega
  exact congrArg ok (IScalar.val_eq_imp (addW v (0#i64) h) v hev)

theorem add_zero_ok' (v : Std.I64) : v + 0#i64 = ok v :=
  add_zero_ok v (i64_inRange v)

/-- `gain` of a single node returns its value. -/
theorem gain_single (v : Std.I64) :
    gain (Tree.Node v Tree.Null Tree.Null) = ok v := by
  unfold gain
  simp only [gain, max_i64, positive, Std.pure_bind, lt_irrefl, le_refl, if_true,
    if_false]
  rw [add_zero_ok v (i64_inRange v)]

theorem best_null : best Tree.Null = ok NEG := by simp only [best]

/-- `gain Null` returns zero. -/
theorem gain_null : gain Tree.Null = ok 0#i64 := by simp only [gain]

/-- `best` of a single node whose value is at least `NEG` returns that value. -/
theorem best_single (v : Std.I64) (hv : NEG.val ≤ v.val) :
    best (Tree.Node v Tree.Null Tree.Null) = ok v := by
  unfold best
  simp only [gain_null, max_i64, positive, Std.pure_bind, lt_irrefl, le_refl,
    if_true, if_false, add_zero_ok', best_null]
  rw [if_pos ((ge_iff_val v NEG).mpr hv)]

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

/-- The `.val` of a sum of two small-range I64 values. -/
theorem add_val_of_small (x y : Std.I64)
    (hx : -5000 ≤ x.val ∧ x.val ≤ 5000) (hy : -5000 ≤ y.val ∧ y.val ≤ 5000) :
    ∃ z : Std.I64, x + y = ok z ∧ z.val = x.val + y.val := by
  have h : InRange64 (x.val + y.val) := by
    show -2^(64-1) ≤ x.val + y.val ∧ x.val + y.val < 2^(64-1)
    constructor <;> [skip; skip] <;> omega
  exact ⟨addW x y h, add_eq_ok x y h, addW_val x y h⟩

/-- `best` of the three-node tree, as a successful result with known value. -/
theorem best_three (wa wb wc : Std.I64) (hw : NEG.val ≤ wb.val) (hw' : NEG.val ≤ wc.val)
    (hwa : -1000 ≤ wa.val ∧ wa.val ≤ 1000)
    (hwb : -1000 ≤ wb.val ∧ wb.val ≤ 1000)
    (hwc : -1000 ≤ wc.val ∧ wc.val ≤ 1000) :
    ∃ z : Std.I64, best (Tree.Node wa (Tree.Node wb Tree.Null Tree.Null) (Tree.Node wc Tree.Null Tree.Null))
      = ok z ∧ z.val = max (wa.val + max wb.val 0 + max wc.val 0) (max wb.val wc.val) := by
  obtain ⟨z1, hz1, hz1v⟩ := add_val_of_small wa (posW wb)
    ⟨by have := hwa; omega, by have := hwa; omega⟩
    ⟨by have := posW_val wb; omega, by have := posW_val wb; omega⟩
  have hz1lo : -5000 ≤ z1.val := by have := hz1v; have := posW_val wb; omega
  have hz1hi : z1.val ≤ 5000 := by have := hz1v; have := posW_val wb; omega
  obtain ⟨z2, hz2, hz2v⟩ := add_val_of_small z1 (posW wc) ⟨hz1lo, hz1hi⟩
    ⟨by have := posW_val wc; omega, by have := posW_val wc; omega⟩
  refine ⟨maxW z2 (maxW wb wc), ?_, ?_⟩
  · unfold best
    simp only [gain_single, max_i64_eq_ok, positive_eq_ok, best_single wb hw,
      best_single wc hw', Std.pure_bind]
    rw [hz1]
    simp only [Std.pure_bind]
    rw [hz2]
    simp only [Std.pure_bind]
  · have hev : (maxW z2 (maxW wb wc)).val
        = max (z2.val) ((maxW wb wc).val) := maxW_val _ _
    have h1 : z2.val = wa.val + max wb.val 0 + max wc.val 0 := by
      rw [hz2v, hz1v, posW_val, posW_val]
    have h2 : (maxW wb wc).val = max wb.val wc.val := maxW_val wb wc
    rw [hev, h1, h2]

/-- Whenever the function returns a result r, r = max(a, b, c, a+b, a+c, a+b+c), where max is over the six listed mathematical integers.
  Preconditions: root is exactly Node(a, Node(b, Null, Null), Node(c, Null, Null)) for integers a,b,c in [-1000, 1000]. -/
theorem spec_8 (root : Tree) (a b c : Int)
    (halo : -1000 ≤ a) (hahi : a ≤ 1000) (hblo : -1000 ≤ b) (hbhi : b ≤ 1000)
    (hclo : -1000 ≤ c) (hchi : c ≤ 1000) (hroot : T3 a b c root) :
    ∀ r : I64, max_path_sum root = ok r →
      r.val = max a (max b (max c (max (a + b) (max (a + c) (a + b + c))))) := by
  obtain ⟨wa, wb, wc, hva, hvb, hvc, heq⟩ := hroot
  subst heq
  intro r hr
  have hNEG : NEG.val ≤ -1000 := by
    unfold NEG
    decide
  have hwN : NEG.val ≤ wb.val := by
    have : wb ≥ NEG := by rw [ge_iff_val]; have := hvb; omega
    have := (ge_iff_val wb NEG).mp this; omega
  have hwN' : NEG.val ≤ wc.val := by
    have : wc ≥ NEG := by rw [ge_iff_val]; have := hvc; omega
    have := (ge_iff_val wc NEG).mp this; omega
  obtain ⟨z, hz, hzv⟩ := best_three wa wb wc hwN hwN'
    ⟨by have := hva; omega, by have := hva; omega⟩
    ⟨by have := hvb; omega, by have := hvb; omega⟩
    ⟨by have := hvc; omega, by have := hvc; omega⟩
  have hsum : max_path_sum (Tree.Node wa (Tree.Node wb Tree.Null Tree.Null)
      (Tree.Node wc Tree.Null Tree.Null)) = ok z := by
    rw [max_path_sum]; exact hz
  rw [hsum] at hr
  have hrz : r = z := by
    have := hr.symm
    rw [Result.ok.injEq] at this
    exact this
  rw [hrz, hzv, hva, hvb, hvc]
  omega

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
