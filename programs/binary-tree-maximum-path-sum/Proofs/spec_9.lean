import Aegis.MaxPathSum.Code.Funs

/-
Proof of `spec_9` (binary-tree-maximum-path-sum).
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

/-! ### Helper lemmas for spec_9 (nonpositive node values) -/

private theorem result_ok_inj {α : Type} {a b : α}
    (h : (ok a : Aeneas.Std.Result α) = ok b) : a = b := by
  unfold Aeneas.Std.Result at h
  exact Data.Coinductive.ret_inj.mp h

open Aegis.MaxPathSum in
private theorem max_i64_eq (a b : Std.I64) : max_i64 a b = ok (max a b) := by
  unfold max_i64
  by_cases h : a ≥ b
  · rw [if_pos h, max_eq_left h]
  · rw [if_neg h, max_eq_right (le_of_lt (not_le.mp h))]

open Aegis.MaxPathSum in
/-- The zero value of `Std.I64`, matching the `0#i64` literal used in the source. -/
private def stdZero : Std.I64 := Aeneas.Std.I64.ofInt 0 (by constructor <;> decide)

private theorem stdZero_val : stdZero.val = 0 := rfl

open Aegis.MaxPathSum in
/-- `bval t` is the integer value of the maximum path sum of a tree, computed as the
  maximum of the root value and the best of the two subtrees (with `NEG` for `Null`). -/
def bval : Tree → ℤ
  | Tree.Null => NEG
  | Tree.Node v l r => max v.val (max (bval l) (bval r))

/-- The `Std.I64` value returned by `gain`. -/
def gstd : Tree → Std.I64
  | Tree.Null => stdZero
  | Tree.Node v _ _ => v

/-- For a nonpositive tree, every value of `gstd t` is `≤ 0`. -/
private theorem gstd_val_nonpos (t : Tree) (hnp : ValsNonpos t) : (gstd t).val ≤ 0 := by
  rcases t with _ | ⟨v, l, r⟩
  · show stdZero.val ≤ 0
    rw [stdZero_val]
  · show v.val ≤ 0
    exact hnp v.val (by simp [nodeVals])

/-- For any `Std.I64` value that is `≤ 0`, `positive x = ok stdZero`. -/
private theorem positive_of_nonpos_val (x : Std.I64) (h : x.val ≤ 0) :
    positive x = ok stdZero := by
  unfold positive
  have hgt : ¬ (x > (0#i64 : Std.I64)) := by
    intro hgt
    have hle : ((0#i64 : Std.I64).val) < x.val := (IScalar.lt_equiv (0#i64 : Std.I64) x).mp hgt
    have hz : ((0#i64 : Std.I64)).val = 0 := rfl
    rw [hz] at hle
    exact absurd hle (not_lt.mpr h)
  rw [if_neg hgt]
  rfl

/-- `ofIntCore` of the integer value of an `I64` recovers that value. -/
private theorem ofIntCore_coe (x : Std.I64)
    (h : -2 ^ (64 - 1) ≤ (x.val : ℤ) ∧ (x.val : ℤ) < 2 ^ (64 - 1)) :
    Aeneas.Std.IScalar.ofIntCore (x.val : ℤ) h = x := by
  obtain ⟨bv, rfl⟩ : ∃ bv, x = Aeneas.Std.IScalar.mk bv := ⟨x.bv, rfl⟩
  unfold Aeneas.Std.IScalar.ofIntCore
  simp only [Aeneas.Std.IScalar.mk.injEq]
  apply BitVec.eq_of_toNat_eq
  have hc : (↑(Aeneas.Std.IScalar.mk bv) : ℤ) = bv.toInt := rfl
  have key : ((↑(Aeneas.Std.IScalar.mk bv) : ℤ) % 2 ^ IScalarTy.I64.numBits).toNat = bv.toNat := by
    rw [hc, BitVec.toInt_emod_two_pow]
    exact Int.toNat_natCast bv.toNat
  exact key

/-- The integer value of an `I64` lies in the signed 64-bit range. -/
private theorem val_bounds (x : Std.I64) :
    -9223372036854775808 ≤ (x.val : ℤ) ∧ (x.val : ℤ) < 9223372036854775808 := by
  have h1 := BitVec.le_toInt (w := 64) (x := x.bv)
  have h2 := BitVec.toInt_lt (w := 64) (x := x.bv)
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- `tryMk` of the integer value of an `I64` recovers that value. -/
private theorem tryMk_coe (x : Std.I64) :
    Aeneas.Std.IScalar.tryMk IScalarTy.I64 (x.val : ℤ) = ok x := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb := val_bounds x
  simp only [ofOption, IScalar.check_bounds, IScalarTy.I64_numBits_eq, Nat.add_one_sub_one,
    Int.reducePow, Int.reduceNeg, decide_eq_true_eq, hb, true_and]
  exact congrArg ok (ofIntCore_coe x hb)

open Aegis.MaxPathSum in
/-- `gain t = ok (gstd t)` for a nonpositive tree. -/
private theorem gain_eq_gval (t : Tree) (hnp : ValsNonpos t) : gain t = ok (gstd t) := by
  induction t with
  | Null =>
    simp only [gain, gstd]; rfl
  | Node v l r ihl ihr =>
    have hl : ValsNonpos l := fun x hx => hnp x (by simp [nodeVals, hx])
    have hr : ValsNonpos r := fun x hx => hnp x (by simp [nodeVals, hx])
    have hgl : gain l = ok (gstd l) := ihl hl
    have ihr_val : gain r = ok (gstd r) := ihr hr
    have expand : gain (Tree.Node v l r) = (do let gl ← gain l; let gr ← gain r; let best_child ← max_i64 gl gr; let i ← positive best_child; v + i) := by
      simp only [gain]
    rw [expand, hgl, ihr_val]
    simp only [bind_ok, max_i64_eq]
    rw [positive_of_nonpos_val (max (gstd l) (gstd r)) (by
        have hmax : (max (gstd l) (gstd r)).val = max (gstd l).val (gstd r).val :=
          IScalar.coe_max (gstd l) (gstd r)
        rw [hmax]
        exact max_le (gstd_val_nonpos l hl) (gstd_val_nonpos r hr))]
    simp only [bind_ok]
    show Aeneas.Std.IScalar.add v stdZero = ok v
    have hadd : (↑v + ↑stdZero : ℤ) = (↑v : ℤ) := by
      rw [show ((stdZero : Std.I64).val : ℤ) = 0 from rfl, add_zero]
    show Aeneas.Std.IScalar.tryMk IScalarTy.I64 (↑v + ↑stdZero) = ok v
    rw [hadd]
    exact tryMk_coe v

/-- Adding `stdZero` to a value in the `Std.I64` monad add gives that value. -/
private theorem add_stdZero_eq (v : Std.I64) :
    Aeneas.Std.IScalar.add v stdZero = ok v := by
  show Aeneas.Std.IScalar.tryMk IScalarTy.I64 (↑v + ↑stdZero) = ok v
  rw [show (↑v + ↑stdZero : ℤ) = (↑v : ℤ) from by
        rw [show ((stdZero : Std.I64).val : ℤ) = 0 from rfl, add_zero]]
  exact tryMk_coe v

open Aegis.MaxPathSum in
/-- `best t = ok y` where `y.val = bval t`, for a nonpositive tree. -/
private theorem best_eq (t : Tree) (hnp : ValsNonpos t) :
    ∃ y : Std.I64, best t = ok y ∧ y.val = bval t := by
  induction t with
  | Null =>
    refine ⟨NEG, ?_, ?_⟩
    · show best Tree.Null = ok NEG
      simp only [best]
    · show NEG.val = bval Tree.Null
      rfl
  | Node v l r ihl ihr =>
    have hl : ValsNonpos l := fun x hx => hnp x (by simp [nodeVals, hx])
    have hr : ValsNonpos r := fun x hx => hnp x (by simp [nodeVals, hx])
    obtain ⟨yl, hyl, hylv⟩ := ihl hl
    obtain ⟨yr, hyr, hyrv⟩ := ihr hr
    have expand : best (Tree.Node v l r) =
        (do let gl ← gain l; let gr ← gain r;
            let i ← positive gl;
            let i1 ← v + i;
            let i2 ← positive gr;
            let through ← i1 + i2;
            let bl ← best l;
            let br ← best r;
            let child_best ← max_i64 bl br;
            max_i64 through child_best) := by
      simp only [best]
    rw [expand, gain_eq_gval l hl, gain_eq_gval r hr]
    simp only [bind_ok]
    rw [positive_of_nonpos_val (gstd l) (gstd_val_nonpos l hl),
        positive_of_nonpos_val (gstd r) (gstd_val_nonpos r hr)]
    simp only [bind_ok]
    rw [show (v + stdZero : Result Std.I64) = Aeneas.Std.IScalar.add v stdZero from rfl,
        add_stdZero_eq]
    simp only [bind_ok]
    rw [show (v + stdZero : Result Std.I64) = Aeneas.Std.IScalar.add v stdZero from rfl,
        add_stdZero_eq]
    rw [hyl, hyr]
    simp only [bind_ok, max_i64_eq]
    refine ⟨max v (max yl yr), rfl, ?_⟩
    have h1 : (max v (max yl yr)).val = max v.val (max yl.val yr.val) := by
      rw [IScalar.coe_max v (max yl yr), IScalar.coe_max yl yr]
    show (max v (max yl yr)).val = bval (Tree.Node v l r)
    rw [h1, hylv, hyrv]
    rfl

/-- `listMax` of a nonempty list equals `foldl max` of its first element over the rest. -/
private theorem listMax_cons (x : Int) (xs : List Int) :
    listMax (x :: xs) = xs.foldl max x := rfl

/-- `foldl max NEG L ≥ NEG` always. -/
private theorem neg_le_foldl_max_neg (L : List Int) :
    (-1000000000000 : Int) ≤ L.foldl max (-1000000000000 : Int) := by
  have key : ∀ M : List Int,
      (-1000000000000 : Int) ≤ M.foldl max (-1000000000000 : Int) := by
    intro M
    rw [List.foldl_max]
    exact le_max_left _ _
  exact key L

/-- `foldl max s L = max s (foldl max NEG L)` for data with all elements in `[-10^12, 0]`,
    and `NEG ≤ s`. -/
private theorem foldl_max_seed_aux (xs : List Int) :
    ∀ (s : Int), (-1000000000000 : Int) ≤ s →
      (∀ y ∈ xs, (-1000000000000 : Int) ≤ y ∧ y ≤ 0) →
      xs.foldl max s = max s (xs.foldl max (-1000000000000 : Int)) := by
  induction xs with
  | nil => intro s hs _; simp only [List.foldl]; exact (max_eq_left hs).symm
  | cons a xs ih =>
    intro s hs hL
    have ha_ge : (-1000000000000 : Int) ≤ a := (hL a (by simp)).1
    have ha_le : a ≤ 0 := (hL a (by simp)).2
    have hxs : ∀ y ∈ xs, (-1000000000000 : Int) ≤ y ∧ y ≤ 0 := fun y hy => hL y (by simp [hy])
    have hsa : (-1000000000000 : Int) ≤ max s a := le_trans hs (le_max_left _ _)
    have hmaxna : max (-1000000000000 : Int) a = a := max_eq_right ha_ge
    rw [List.foldl_cons, List.foldl_cons, hmaxna,
        ih (max s a) hsa hxs, ih a ha_ge hxs]
    rw [max_assoc]

private theorem foldl_max_seed (L : List Int) (s : Int)
    (hs : (-1000000000000 : Int) ≤ s)
    (hL : ∀ y ∈ L, (-1000000000000 : Int) ≤ y ∧ y ≤ 0) :
    L.foldl max s = max s (L.foldl max (-1000000000000 : Int)) :=
  foldl_max_seed_aux L s hs hL

/-- `foldl max NEG` distributes over concatenation. -/
private theorem foldl_max_neg_append (L1 L2 : List Int)
    (h2 : ∀ y ∈ L2, (-1000000000000 : Int) ≤ y ∧ y ≤ 0) :
    (L1 ++ L2).foldl max (-1000000000000 : Int)
      = max (L1.foldl max (-1000000000000 : Int)) (L2.foldl max (-1000000000000 : Int)) := by
  have hge := neg_le_foldl_max_neg L1
  rw [List.foldl_append]
  exact foldl_max_seed L2 _ hge h2

/-- `bval t = foldl max NEG (nodeVals t)`. -/
private theorem bval_eq_foldl (t : Tree) (hnp : ValsNonpos t) (hrange : ValsInRange t) :
    bval t = (nodeVals t).foldl max (-1000000000000 : Int) := by
  induction t with
  | Null =>
    show NEG.val = List.foldl max (-1000000000000 : Int) []
    rw [List.foldl_nil]
    norm_num [NEG]
  | Node v l r ihl ihr =>
    have hl : ValsNonpos l := fun x hx => hnp x (by simp [nodeVals, hx])
    have hr : ValsNonpos r := fun x hx => hnp x (by simp [nodeVals, hx])
    have hrange_l : ValsInRange l := fun x hx => hrange x (by simp [nodeVals, hx])
    have hrange_r : ValsInRange r := fun x hx => hrange x (by simp [nodeVals, hx])
    have hvals_l : ∀ y ∈ nodeVals l, (-1000000000000 : Int) ≤ y ∧ y ≤ 0 := by
      intro y hy
      obtain ⟨hlo, hhi⟩ := hrange_l y hy
      exact ⟨by linarith, hl y hy⟩
    have hvals_r : ∀ y ∈ nodeVals r, (-1000000000000 : Int) ≤ y ∧ y ≤ 0 := by
      intro y hy
      obtain ⟨hlo, hhi⟩ := hrange_r y hy
      exact ⟨by linarith, hr y hy⟩
    have hvlo : (-1000000000000 : Int) ≤ v.val := by
      obtain ⟨hlo, _⟩ := hrange v (by simp [nodeVals])
      linarith
    have hmaxnegv : max (-1000000000000 : Int) v.val = v.val := max_eq_right hvlo
    simp only [bval, nodeVals]
    rw [ihl hl hrange_l, ihr hr hrange_r]
    show max v.val (max (List.foldl max (-1000000000000 : Int) (nodeVals l))
        (List.foldl max (-1000000000000 : Int) (nodeVals r)))
      = List.foldl max (-1000000000000 : Int) (v.val :: (nodeVals l ++ nodeVals r))
    have hseed_nonpos : ∀ y ∈ nodeVals l ++ nodeVals r,
        (-1000000000000 : Int) ≤ y ∧ y ≤ 0 := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨hlo, hhi⟩ := hrange_l y hy
        exact ⟨by linarith, hl y hy⟩
      · obtain ⟨hlo, hhi⟩ := hrange_r y hy
        exact ⟨by linarith, hr y hy⟩
    rw [List.foldl_cons, hmaxnegv,
        foldl_max_seed (nodeVals l ++ nodeVals r) v.val hvlo hseed_nonpos,
        foldl_max_neg_append (nodeVals l) (nodeVals r) hvals_r]

/-- For a nonempty nonpositive tree, `bval t = maxNodeVal t`. -/
private theorem bval_eq_maxNodeVal (t : Tree) (hnp : ValsNonpos t) (hrange : ValsInRange t)
    (hne : t ≠ Tree.Null) : bval t = maxNodeVal t := by
  rcases t with _ | ⟨v, l, r⟩
  · exact absurd rfl hne
  · have hl : ValsNonpos l := fun x hx => hnp x (by simp [nodeVals, hx])
    have hr : ValsNonpos r := fun x hx => hnp x (by simp [nodeVals, hx])
    have hrange_l : ValsInRange l := fun x hx => hrange x (by simp [nodeVals, hx])
    have hrange_r : ValsInRange r := fun x hx => hrange x (by simp [nodeVals, hx])
    have hbval_l : bval l = (nodeVals l).foldl max (-1000000000000 : Int) :=
      bval_eq_foldl l hl hrange_l
    have hbval_r : bval r = (nodeVals r).foldl max (-1000000000000 : Int) :=
      bval_eq_foldl r hr hrange_r
    have hvals_r : ∀ y ∈ nodeVals r, (-1000000000000 : Int) ≤ y ∧ y ≤ 0 := by
      intro y hy
      obtain ⟨hlo, hhi⟩ := hrange_r y hy
      exact ⟨by linarith, hr y hy⟩
    have hvlo : (-1000000000000 : Int) ≤ v.val := by
      obtain ⟨hlo, _⟩ := hrange v (by simp [nodeVals])
      linarith
    have hmaxnegv : max (-1000000000000 : Int) v.val = v.val := max_eq_right hvlo
    have hseed_nonpos : ∀ y ∈ nodeVals l ++ nodeVals r,
        (-1000000000000 : Int) ≤ y ∧ y ≤ 0 := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨hlo, hhi⟩ := hrange_l y hy
        exact ⟨by linarith, hl y hy⟩
      · obtain ⟨hlo, hhi⟩ := hrange_r y hy
        exact ⟨by linarith, hr y hy⟩
    show max v.val (max (bval l) (bval r)) = listMax (v.val :: (nodeVals l ++ nodeVals r))
    rw [listMax_cons, foldl_max_seed (nodeVals l ++ nodeVals r) v.val hvlo hseed_nonpos,
        foldl_max_neg_append (nodeVals l) (nodeVals r) hvals_r, hbval_l, hbval_r]

/-- Whenever the function returns a result r, r equals the maximum of val(n) over all nodes n of root.
  Preconditions: root is a finite binary tree with at least one node and at most 30000 nodes, every node value is in [-1000, 1000], and every node value is at most 0. -/
theorem spec_9 (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root)
    (hnonpos : ValsNonpos root) :
    ∀ r : I64, max_path_sum root = ok r → r.val = maxNodeVal root := by
  intro r hr
  -- root is nonempty since nodeCount ≥ 1
  have hne : root ≠ Tree.Null := by
    intro hnull
    have h0 : nodeCount root = 0 := by rw [hnull]; rfl
    have h1 := hsize.1
    rw [h0] at h1
    omega
  obtain ⟨y, hy, hyv⟩ := best_eq root hnonpos
  -- max_path_sum root = best root (defeq)
  have hmp : max_path_sum root = best root := rfl
  rw [hmp] at hr
  rw [hy] at hr
  have hry : r = y := by
    have h := hr.symm
    exact result_ok_inj h
  rw [hry, hyv]
  exact bval_eq_maxNodeVal root hnonpos hvals hne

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
