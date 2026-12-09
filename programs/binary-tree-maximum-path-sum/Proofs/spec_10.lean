import Aegis.MaxPathSum.Code.Funs

/-
Proof of `spec_10` (binary-tree-maximum-path-sum).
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

#print Aeneas.Std.IScalar.check_bounds
example (x : Int) (h : Aeneas.Std.IScalar.inBounds IScalarTy.I64 x) :
    (Aeneas.Std.IScalar.tryMk IScalarTy.I64 x) = ok (Aeneas.Std.IScalar.ofIntCore x h) := by
  sorry

def HasVal (r : Result Std.I64) (v : Int) : Prop := ∃ x : Std.I64, r = ok x ∧ x.val = v

-- in range predicate for I64
def InRange64 (x : Int) : Prop := -2^63 ≤ x ∧ x < 2^63

-- tryMk
theorem tryMk_eq_ok (x : Int) (h : Aeneas.Std.IScalar.inBounds IScalarTy.I64 x) :
    (Aeneas.Std.IScalar.tryMk IScalarTy.I64 x) = ok (Aeneas.Std.IScalar.ofIntCore x h) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  simp only [IScalar.inBounds] at h
  have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 x = true := by
    simp only [IScalar.check_bounds]; rw [decide_eq_true_eq]; exact h
  rw [dif_pos hb]; rfl

theorem val_ofIntCore (x : Int) (h : Aeneas.Std.IScalar.inBounds IScalarTy.I64 x) :
    (Aeneas.Std.IScalar.ofIntCore x h).val = x :=
  IScalar.ofInt_val_eq h

-- add
theorem add_eq (a b : I64) :
    (a + b) = Aeneas.Std.IScalar.tryMk IScalarTy.I64 (a.val + b.val) := by
  show Aeneas.Std.IScalar.add a b = _
  unfold Aeneas.Std.IScalar.add; rfl

theorem le_equiv {a b : I64} : (a ≤ b) ↔ (a.val ≤ b.val) := IScalar.le_equiv a b
theorem lt_equiv {a b : I64} : (a < b) ↔ (a.val < b.val) := IScalar.lt_equiv a b

-- max_i64 val as HasVal
theorem hasVal_max_i64 (a b : I64) :
    HasVal (Aegis.MaxPathSum.max_i64 a b) (max a.val b.val) := by
  unfold Aegis.MaxPathSum.max_i64
  by_cases hab : a ≥ b
  · simp only [hab, ite_true]
    refine ⟨a, rfl, ?_⟩
    rw [max_eq_left ((le_equiv).mp hab)]
  · simp only [hab, ite_false]
    refine ⟨b, rfl, ?_⟩
    have : a < b := lt_of_not_ge hab
    rw [max_eq_right (le_of_lt ((lt_equiv).mp this))]

theorem gt_zero_equiv {x : I64} : (x > (0#i64 : Std.I64)) ↔ (0 < x.val) := by
  have h := lt_equiv (a := (0#i64 : Std.I64)) (b := x)
  have hz : ((0#i64 : Std.I64).val : Int) = 0 :=
    val_ofIntCore 0 (IScalar.bound_suffices IScalarTy.I64 0 (by decide))
  rw [hz] at h
  exact h

theorem zero_val : ((0#i64 : Std.I64).val : Int) = 0 :=
  val_ofIntCore 0 (IScalar.bound_suffices IScalarTy.I64 0 (by decide))

-- inBounds characterization
theorem inBounds_iff (x : Int) :
    Aeneas.Std.IScalar.inBounds IScalarTy.I64 x ↔ InRange64 x := by
  show (-2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) ↔ InRange64 x
  norm_num [IScalarTy, InRange64]

-- add val as HasVal
theorem hasVal_add (a b : I64) (hr : InRange64 (a.val + b.val)) :
    HasVal (a + b) (a.val + b.val) := by
  have hr' := (inBounds_iff (a.val + b.val)).mpr hr
  rw [add_eq, tryMk_eq_ok _ hr']
  exact ⟨_, rfl, val_ofIntCore _ _⟩

-- positive val as HasVal
theorem hasVal_positive (x : I64) :
    HasVal (Aegis.MaxPathSum.positive x) (max x.val 0) := by
  unfold Aegis.MaxPathSum.positive
  by_cases hx : x > (0#i64 : Std.I64)
  · simp only [hx, ite_true]
    refine ⟨x, rfl, ?_⟩
    rw [max_eq_left]
    exact le_of_lt ((gt_zero_equiv).mp hx)
  · simp only [hx, ite_false]
    refine ⟨0#i64, rfl, ?_⟩
    rw [zero_val, max_eq_right]
    have : ¬ (0 < x.val) := not_lt.mpr (le_of_not_gt hx)
    omega

-- HasVal for bind with concrete first result
theorem hasVal_bind_ok {f : Result Std.I64} {x : Std.I64} {g : Std.I64 → Result Std.I64}
    (hf : HasVal f x.val) (hfx : f = ok x) {b : Std.I64 → Int}
    (hg : ∀ y : Std.I64, HasVal (g y) (b y)) :
    HasVal (f >>= g) (b x) := by
  subst hfx
  rw [bind_tc_ok]
  exact hg x

theorem nodeCount_r_le {v : Std.I64} {l r : Aegis.MaxPathSum.Tree} :
    nodeCount r ≤ nodeCount (Aegis.MaxPathSum.Tree.Node v l r) := by
  simp only [nodeCount]; omega

theorem nodeCount_l_le {v : Std.I64} {l r : Aegis.MaxPathSum.Tree} :
    nodeCount l ≤ nodeCount (Aegis.MaxPathSum.Tree.Node v l r) := by
  simp only [nodeCount]; omega

theorem nodeVals_sub_l {v : Std.I64} {l r : Aegis.MaxPathSum.Tree} :
    ∀ x ∈ nodeVals l, x ∈ nodeVals (Aegis.MaxPathSum.Tree.Node v l r) := by
  intro x hx
  simp only [nodeVals] at hx ⊢
  exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)

theorem nodeVals_sub_r {v : Std.I64} {l r : Aegis.MaxPathSum.Tree} :
    ∀ x ∈ nodeVals r, x ∈ nodeVals (Aegis.MaxPathSum.Tree.Node v l r) := by
  intro x hx
  simp only [nodeVals] at hx ⊢
  exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)

-- nodeCount bound helper
theorem sumVals_nonneg {t : Aegis.MaxPathSum.Tree} (h : ValsNonneg t) : 0 ≤ sumVals t := by
  unfold sumVals
  apply List.sum_nonneg
  intro x hx
  exact h x hx

theorem nodeVals_length (t : Aegis.MaxPathSum.Tree) : (nodeVals t).length = nodeCount t := by
  induction t with
  | Null => rfl
  | Node v l r ihl ihr => simp [nodeVals, nodeCount, ihl, ihr]

theorem sumVals_le_count {t : Aegis.MaxPathSum.Tree} (hvals : ValsInRange t) :
    sumVals t ≤ (nodeCount t : Int) * 1000 := by
  unfold sumVals
  rw [← nodeVals_length t]
  apply List.sum_le_length_nsmul
  intro x hx
  exact (hvals x hx).2

theorem range_sumVals_of_count {t : Aegis.MaxPathSum.Tree} (hvals : ValsInRange t)
    (hnonneg : ValsNonneg t) (hcount : nodeCount t ≤ 30000) : InRange64 (sumVals t) := by
  have hnn : 0 ≤ sumVals t := sumVals_nonneg hnonneg
  have hbound : sumVals t ≤ (nodeCount t : Int) * 1000 := sumVals_le_count hvals
  have hle : (nodeCount t : Int) * 1000 ≤ 30000 * 1000 := by
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    exact_mod_cast hcount
  constructor
  · nlinarith
  · nlinarith

-- composition: max of two results
theorem hasVal_max_i64_bind {f g : Result Std.I64} {a b : Int}
    (hf : HasVal f a) (hg : HasVal g b) :
    HasVal (f >>= fun x => g >>= fun y => Aegis.MaxPathSum.max_i64 x y) (max a b) := by
  obtain ⟨x, hfx, hxv⟩ := hf
  obtain ⟨y, hgy, hyv⟩ := hg
  subst hfx; subst hgy
  rw [← hxv, ← hyv]
  rw [bind_tc_ok, bind_tc_ok]
  exact hasVal_max_i64 x y

-- composition matching the exact nesting of `best`'s body
theorem hasVal_max_i64_bind3 {f g : Result Std.I64} {a b : Int}
    (hf : HasVal f a) (hg : HasVal g b) :
    HasVal ((f >>= fun through => g >>= fun child_best =>
        Aegis.MaxPathSum.max_i64 through child_best)) (max a b) := by
  obtain ⟨xt, hxt, hxvt⟩ := hf
  obtain ⟨xc, hxc, hxvc⟩ := hg
  subst hxt; subst hxc
  rw [bind_tc_ok, bind_tc_ok, ← hxvt, ← hxvc]
  exact hasVal_max_i64 xt xc

-- positive of a result
theorem hasVal_pos_bind {f : Result Std.I64} {a : Int}
    (hf : HasVal f a) :
    HasVal (f >>= fun x => Aegis.MaxPathSum.positive x) (max a 0) := by
  obtain ⟨x, hfx, hxv⟩ := hf
  subst hfx
  rw [← hxv]
  rw [bind_tc_ok]
  exact hasVal_positive x

-- add v to a result
theorem hasVal_add_bind {f : Result Std.I64} {a : Int} (v : Std.I64)
    (hf : HasVal f a) (hr : InRange64 (v.val + a)) :
    HasVal (f >>= fun x => v + x) (v.val + a) := by
  obtain ⟨x, hfx, hxv⟩ := hf
  subst hfx
  rw [bind_tc_ok, ← hxv]
  exact hasVal_add v x (by rw [hxv]; exact hr)

-- add two results
theorem hasVal_add_bind2 {f g : Result Std.I64} {a b : Int}
    (hf : HasVal f a) (hg : HasVal g b) (hr : InRange64 (a + b)) :
    HasVal (f >>= fun x => g >>= fun y => x + y) (a + b) := by
  obtain ⟨x, hfx, hxv⟩ := hf
  obtain ⟨y, hgy, hyv⟩ := hg
  subst hfx; subst hgy
  rw [bind_tc_ok, bind_tc_ok, ← hxv, ← hyv]
  rw [← hxv, ← hyv] at hr
  exact hasVal_add x y hr

-- range bound for v.val + sumVals
theorem InRange64_val_add_sum (v : Int) (s : Int) (hv1 : -1000 ≤ v) (hv2 : v ≤ 1000)
    (hs1 : 0 ≤ s) (hs2 : s ≤ 30000000) : InRange64 (v + s) := by
  constructor
  · nlinarith
  · nlinarith

-- value of NEG
theorem neg_val : (Aegis.MaxPathSum.NEG).val = (-1000000000000 : Int) := by
  simp [Aegis.MaxPathSum.NEG]

theorem hasVal_best_null :
    HasVal (Aegis.MaxPathSum.best Aegis.MaxPathSum.Tree.Null) (-1000000000000) := by
  unfold Aegis.MaxPathSum.best
  exact ⟨Aegis.MaxPathSum.NEG, rfl, neg_val⟩

-- gain computes sumVals on chains
theorem hasVal_gain : ∀ t : Aegis.MaxPathSum.Tree, ValsInRange t → ValsNonneg t →
    IsChain t → nodeCount t ≤ 30000 → HasVal (Aegis.MaxPathSum.gain t) (sumVals t) := by
  intro t
  induction t with
  | Null => intro _ _ _ _; unfold Aegis.MaxPathSum.gain; exact ⟨0#i64, rfl, zero_val⟩
  | Node v l r ihl ihr =>
    intro hvals hnonneg hchain hcount
    obtain ⟨hlr, hcl, hcr⟩ := hchain
    have hnl : ValsNonneg l := fun x hx => hnonneg x (nodeVals_sub_l x hx)
    have hnr : ValsNonneg r := fun x hx => hnonneg x (nodeVals_sub_r x hx)
    -- counts for children
    have hr_count : nodeCount r ≤ 30000 := by
      have h1 := nodeCount_r_le (v := v) (l := l) (r := r); omega
    have hl_count : nodeCount l ≤ 30000 := by
      have h1 := nodeCount_l_le (v := v) (l := l) (r := r); omega
    have hrvals : ValsInRange r := fun x hx => hvals x (nodeVals_sub_r x hx)
    have hlvals : ValsInRange l := fun x hx => hvals x (nodeVals_sub_l x hx)
    have hgl := ihl hlvals hnl hcl hl_count
    have hgr := ihr hrvals hnr hcr hr_count
    have hr_range : InRange64 (sumVals r) := range_sumVals_of_count hrvals hnr hr_count
    have hl_range : InRange64 (sumVals l) := range_sumVals_of_count hlvals hnl hl_count
    -- max of gl,gr has val max(sumVals l, sumVals r); positive keeps it; etc.
    rcases hlr with hl | hr
    · -- l = Null
      subst hl
      have hsum : sumVals (Aegis.MaxPathSum.Tree.Node v Aegis.MaxPathSum.Tree.Null r)
          = v.val + sumVals r := by simp [sumVals, nodeVals]
      have hNull : HasVal (Aegis.MaxPathSum.gain Aegis.MaxPathSum.Tree.Null) 0 := by
        unfold Aegis.MaxPathSum.gain; exact ⟨0#i64, rfl, zero_val⟩
      rw [hsum]
      -- build bottom-up
      have hmax : HasVal (Aegis.MaxPathSum.gain Aegis.MaxPathSum.Tree.Null >>=
          fun x => Aegis.MaxPathSum.gain r >>= fun y =>
            Aegis.MaxPathSum.max_i64 x y) (max 0 (sumVals r)) :=
        hasVal_max_i64_bind hNull hgr
      have hpos : HasVal ((Aegis.MaxPathSum.gain Aegis.MaxPathSum.Tree.Null >>=
          fun x => Aegis.MaxPathSum.gain r >>= fun y =>
            Aegis.MaxPathSum.max_i64 x y) >>= fun x =>
            Aegis.MaxPathSum.positive x) (max (max 0 (sumVals r)) 0) :=
        hasVal_pos_bind hmax
      have hsumb : sumVals r ≤ 30000000 := by
        have h1 := sumVals_le_count hrvals
        have h2 : (nodeCount r : Int) * 1000 ≤ 30000 * 1000 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num); exact_mod_cast hr_count
        omega
      have hv : -1000 ≤ v.val ∧ v.val ≤ 1000 := by
        have := hvals v.val (by simp [nodeVals])
        exact this
      have hnn := sumVals_nonneg hnr
      have heq : max (max 0 (sumVals r)) 0 = sumVals r := by omega
      have hrange : InRange64 (v.val + max (max 0 (sumVals r)) 0) := by
        rw [heq]; exact InRange64_val_add_sum v.val (sumVals r) hv.1 hv.2 hnn hsumb
      have hadd := hasVal_add_bind v hpos hrange
      rw [heq] at hadd
      -- the goal expression: gain Null >>= fun gl => gain r >>= ...
      unfold Aegis.MaxPathSum.gain
      convert hadd using 3
      simp only [bind_assoc]
      rfl
    · -- r = Null
      subst hr
      have hsum : sumVals (Aegis.MaxPathSum.Tree.Node v l Aegis.MaxPathSum.Tree.Null)
          = v.val + sumVals l := by simp [sumVals, nodeVals]
      have hNull : HasVal (Aegis.MaxPathSum.gain Aegis.MaxPathSum.Tree.Null) 0 := by
        unfold Aegis.MaxPathSum.gain; exact ⟨0#i64, rfl, zero_val⟩
      rw [hsum]
      have hmax : HasVal (Aegis.MaxPathSum.gain l >>= fun x =>
            Aegis.MaxPathSum.gain Aegis.MaxPathSum.Tree.Null >>= fun y =>
            Aegis.MaxPathSum.max_i64 x y) (max (sumVals l) 0) :=
        hasVal_max_i64_bind hgl hNull
      have hpos : HasVal ((Aegis.MaxPathSum.gain l >>= fun x =>
            Aegis.MaxPathSum.gain Aegis.MaxPathSum.Tree.Null >>= fun y =>
            Aegis.MaxPathSum.max_i64 x y) >>= fun x =>
            Aegis.MaxPathSum.positive x) (max (max (sumVals l) 0) 0) :=
        hasVal_pos_bind hmax
      have hsumb : sumVals l ≤ 30000000 := by
        have h1 := sumVals_le_count hlvals
        have h2 : (nodeCount l : Int) * 1000 ≤ 30000 * 1000 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num); exact_mod_cast hl_count
        omega
      have hv : -1000 ≤ v.val ∧ v.val ≤ 1000 := by
        have := hvals v.val (by simp [nodeVals])
        exact this
      have hnn := sumVals_nonneg hnl
      have heq : max (max (sumVals l) 0) 0 = sumVals l := by omega
      have hrange : InRange64 (v.val + max (max (sumVals l) 0) 0) := by
        rw [heq]; exact InRange64_val_add_sum v.val (sumVals l) hv.1 hv.2 hnn hsumb
      have hadd := hasVal_add_bind v hpos hrange
      rw [heq] at hadd
      unfold Aegis.MaxPathSum.gain
      convert hadd using 3
      simp only [bind_assoc]
      rfl

-- helper: InRange64 of a single node value
theorem InRange64_val (v : Int) (hv1 : -1000 ≤ v) (hv2 : v ≤ 1000) : InRange64 v := by
  constructor
  · nlinarith
  · nlinarith

-- generic peeling lemma: f >>= g where f has value a and g y has value depending on y.val
theorem hasVal_bind_val {f : Result Std.I64} {a : Int} (hf : HasVal f a)
    {g : Std.I64 → Result Std.I64} {b : Int → Int}
    (hg : ∀ y : Std.I64, HasVal (g y) (b y.val)) :
    HasVal (f >>= g) (b a) := by
  obtain ⟨x, hfx, hxv⟩ := hf
  subst hfx
  rw [bind_tc_ok]
  have := hg x
  rwa [hxv] at this

theorem positive_eq_ok (gr : Std.I64) :
    Aegis.MaxPathSum.positive gr =
      ok (if gr > (0#i64 : Std.I64) then gr else 0#i64) := by
  unfold Aegis.MaxPathSum.positive
  split
  · rfl
  · rfl

theorem positive_witness_val (x : Std.I64) :
    (if x > (0#i64 : Std.I64) then x else 0#i64).val = max x.val 0 := by
  split
  · rw [max_eq_left]; exact le_of_lt ((gt_zero_equiv).mp (by assumption))
  · rename_i hc; rw [zero_val, max_eq_right]; exact le_of_not_gt hc

-- the "through" subterm of best, with exact bind nesting matching `best`
theorem hasVal_through (v : Std.I64) (l r : Aegis.MaxPathSum.Tree)
    (hgl : HasVal (Aegis.MaxPathSum.gain l) (sumVals l))
    (hgr : HasVal (Aegis.MaxPathSum.gain r) (sumVals r))
    (hv : -1000 ≤ v.val ∧ v.val ≤ 1000)
    (hnn_l : 0 ≤ sumVals l) (hsumb_l : sumVals l ≤ 30000000)
    (hnn_r : 0 ≤ sumVals r) (hsumb_r : sumVals r ≤ 30000000) :
    HasVal ((Aegis.MaxPathSum.gain l >>= fun gl =>
        Aegis.MaxPathSum.gain r >>= fun gr =>
          Aegis.MaxPathSum.positive gl >>= fun i =>
            (v + i) >>= fun i1 =>
              Aegis.MaxPathSum.positive gr >>= fun i2 =>
                i1 + i2))
      (v.val + max (sumVals l) 0 + max (sumVals r) 0) := by
  -- inner subterm: inner(gl,gr) = positive gl >>= fun i => (v+i) >>= fun i1 => positive gr >>= fun i2 => i1+i2
  have h_inner : ∀ (pgl pgr : Std.I64),
      (0 ≤ pgl.val ∧ pgl.val ≤ 30000000) → (0 ≤ pgr.val ∧ pgr.val ≤ 30000000) →
      HasVal ((Aegis.MaxPathSum.positive pgl >>= fun i =>
            (v + i) >>= fun i1 =>
              Aegis.MaxPathSum.positive pgr >>= fun i2 =>
                i1 + i2))
        (v.val + pgl.val + pgr.val) := by
    intro pgl pgr hbl hbr
    -- positive pgl = ok pgl since pgl.val ≥ 0
    have hposgl : Aegis.MaxPathSum.positive pgl = ok pgl := by
      rw [positive_eq_ok]
      rcases lt_or_ge (0#i64) pgl with h | h
      · rw [if_pos h]
      · rw [if_neg (not_lt.mpr h)]
        have hle : pgl.val ≤ 0 := le_of_not_gt (by simpa using h)
        have heq0 : pgl = (0#i64) := le_antisymm ((le_equiv).mpr hle) ((le_equiv).mpr hbl.1)
        rw [heq0]
    have hposgr : Aegis.MaxPathSum.positive pgr = ok pgr := by
      rw [positive_eq_ok]
      rcases lt_or_ge (0#i64) pgr with h | h
      · rw [if_pos h]
      · rw [if_neg (not_lt.mpr h)]
        have hle : pgr.val ≤ 0 := le_of_not_gt (by simpa using h)
        have heq0 : pgr = (0#i64) := le_antisymm ((le_equiv).mpr hle) ((le_equiv).mpr hbr.1)
        rw [heq0]
    rw [hposgl, hposgr]
    simp only [bind_tc_ok]
    -- now: (v + pgl) >>= fun i1 => i1 + pgr
    have hrange_vpgl : InRange64 (v.val + pgl.val) := by
      constructor <;> [nlinarith [hbl.1, hbl.2]; nlinarith [hbl.1, hbl.2]]
    -- collapse v + pgl to a concrete ok witness w
    obtain ⟨w, hw_eq, hwv⟩ := hasVal_add v pgl hrange_vpgl
    rw [hw_eq, bind_tc_ok]
    -- goal: HasVal (w + pgr) (v.val + pgl.val + pgr.val)
    have hrange_wpgr : InRange64 (w.val + pgr.val) := by
      rw [hwv]
      constructor <;> [nlinarith [hbr.1, hbr.2]; nlinarith [hbr.1, hbr.2]]
    have hres := hasVal_add w pgr hrange_wpgr
    have hvaleq : w.val + pgr.val = v.val + pgl.val + pgr.val := by rw [hwv]
    rw [hvaleq] at hres
    exact hres
  -- peel gain l then gain r to concrete witnesses
  obtain ⟨xl, hxl_eq, hxl_val⟩ := hgl
  obtain ⟨xr, hxr_eq, hxr_val⟩ := hgr
  simp only [hxl_eq, hxr_eq, bind_tc_ok]
  -- now goal: HasVal (positive xl >>= fun i => (v+i) >>= fun i1 => positive xr >>= fun i2 => i1+i2)
  --           (v.val + max (sumVals l) 0 + max (sumVals r) 0)
  have hxl_b : 0 ≤ xl.val ∧ xl.val ≤ 30000000 := by
    rw [hxl_val]; exact ⟨hnn_l, hsumb_l⟩
  have hxr_b : 0 ≤ xr.val ∧ xr.val ≤ 30000000 := by
    rw [hxr_val]; exact ⟨hnn_r, hsumb_r⟩
  have key := h_inner xl xr hxl_b hxr_b
  -- key value: v.val + xl.val + xr.val
  have hval : v.val + xl.val + xr.val
      = v.val + max (sumVals l) 0 + max (sumVals r) 0 := by
    rw [hxl_val, hxr_val, max_eq_left hnn_l, max_eq_left hnn_r]
  rw [hval] at key
  exact key

-- best computes sumVals on non-null chains
theorem hasVal_best : ∀ t : Aegis.MaxPathSum.Tree, ValsInRange t → ValsNonneg t →
    IsChain t → nodeCount t ≤ 30000 → t ≠ Aegis.MaxPathSum.Tree.Null →
    HasVal (Aegis.MaxPathSum.best t) (sumVals t) := by
  intro t
  induction t with
  | Null => intro _ _ _ _ h; exact absurd rfl h
  | Node v l r ihl ihr =>
    intro hvals hnonneg hchain hcount _
    obtain ⟨hlr, hcl, hcr⟩ := hchain
    have hnl : ValsNonneg l := fun x hx => hnonneg x (nodeVals_sub_l x hx)
    have hnr : ValsNonneg r := fun x hx => hnonneg x (nodeVals_sub_r x hx)
    have hr_count : nodeCount r ≤ 30000 := by
      have h1 := nodeCount_r_le (v := v) (l := l) (r := r); omega
    have hl_count : nodeCount l ≤ 30000 := by
      have h1 := nodeCount_l_le (v := v) (l := l) (r := r); omega
    have hrvals : ValsInRange r := fun x hx => hvals x (nodeVals_sub_r x hx)
    have hlvals : ValsInRange l := fun x hx => hvals x (nodeVals_sub_l x hx)
    have hgl := hasVal_gain l hlvals hnl hcl hl_count
    have hgr := hasVal_gain r hrvals hnr hcr hr_count
    have hvnn : 0 ≤ v.val := hnonneg v.val (by simp [nodeVals])
    have hv : -1000 ≤ v.val ∧ v.val ≤ 1000 := by
      have := hvals v.val (by simp [nodeVals]); exact this
    have hr_range : InRange64 (sumVals r) := range_sumVals_of_count hrvals hnr hr_count
    have hl_range : InRange64 (sumVals l) := range_sumVals_of_count hlvals hnl hl_count
    have hNull : HasVal (Aegis.MaxPathSum.gain Aegis.MaxPathSum.Tree.Null) 0 := by
      unfold Aegis.MaxPathSum.gain; exact ⟨0#i64, rfl, zero_val⟩
    have hsn : sumVals Aegis.MaxPathSum.Tree.Null = (0 : Int) := by simp [sumVals, nodeVals]
    have hm00 : max (0:Int) 0 = 0 := by omega
    rcases hlr with hl | hr
    · -- l = Null
      subst hl
      have hsum : sumVals (Aegis.MaxPathSum.Tree.Node v Aegis.MaxPathSum.Tree.Null r)
          = v.val + sumVals r := by simp [sumVals, nodeVals]
      rw [hsum]
      have h_posgl : HasVal ((Aegis.MaxPathSum.gain Aegis.MaxPathSum.Tree.Null >>=
          fun x => Aegis.MaxPathSum.positive x)) (max 0 0) := hasVal_pos_bind hNull
      have hrange0 : InRange64 (v.val + max 0 0) := by
        rw [hm00, add_zero]; exact InRange64_val v.val hv.1 hv.2
      have h_i1 : HasVal (((Aegis.MaxPathSum.gain Aegis.MaxPathSum.Tree.Null >>=
          fun x => Aegis.MaxPathSum.positive x) >>= fun i => v + i)) (v.val + max 0 0) :=
        hasVal_add_bind v h_posgl hrange0
      have h_posgr : HasVal (Aegis.MaxPathSum.gain r >>= fun x => Aegis.MaxPathSum.positive x)
          (max (sumVals r) 0) := hasVal_pos_bind hgr
      have hnn_r := sumVals_nonneg hnr
      have hsumb_r : sumVals r ≤ 30000000 := by
        have h1 := sumVals_le_count hrvals
        have h2 : (nodeCount r : Int) * 1000 ≤ 30000 * 1000 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num); exact_mod_cast hr_count
        omega
      have hnn_l : 0 ≤ sumVals Aegis.MaxPathSum.Tree.Null := sumVals_nonneg hnl
      have hsumb_l : sumVals Aegis.MaxPathSum.Tree.Null ≤ 30000000 := by
        rw [hsn]; omega
      have h_through := hasVal_through v Aegis.MaxPathSum.Tree.Null r hgl hgr hv
        hnn_l hsumb_l hnn_r hsumb_r
      -- child_best = max (best Null) (best r)
      rcases eq_or_ne r Aegis.MaxPathSum.Tree.Null with hrN | hrN
      · -- r = Null (leaf)
        subst hrN
        have h_cb := hasVal_max_i64_bind hasVal_best_null hasVal_best_null
        have h_final := hasVal_max_i64_bind3 h_through h_cb
        have hval : max (v.val + max (sumVals Aegis.MaxPathSum.Tree.Null) 0 + max (sumVals Aegis.MaxPathSum.Tree.Null) 0)
            (max (-1000000000000 : Int) (-1000000000000))
            = v.val + sumVals Aegis.MaxPathSum.Tree.Null := by
          rw [hsn]; omega
        rw [hval] at h_final
        unfold Aegis.MaxPathSum.best
        convert h_final using 2 <;> simp only [bind_assoc] <;> rfl
      · -- r ≠ Null
        have h_br := ihr hrvals hnr hcr hr_count hrN
        have h_cb := hasVal_max_i64_bind hasVal_best_null h_br
        have h_final := hasVal_max_i64_bind3 h_through h_cb
        have heqr : max (sumVals r) 0 = sumVals r := by omega
        have hval : max (v.val + max (sumVals Aegis.MaxPathSum.Tree.Null) 0 + max (sumVals r) 0)
            (max (-1000000000000 : Int) (sumVals r))
            = v.val + sumVals r := by
          rw [heqr]; omega
        rw [hval] at h_final
        unfold Aegis.MaxPathSum.best
        convert h_final using 2 <;> simp only [bind_assoc] <;> rfl
    · -- r = Null
      subst hr
      have hsum : sumVals (Aegis.MaxPathSum.Tree.Node v l Aegis.MaxPathSum.Tree.Null)
          = v.val + sumVals l := by simp [sumVals, nodeVals]
      rw [hsum]
      have h_posgl : HasVal ((Aegis.MaxPathSum.gain l >>= fun x => Aegis.MaxPathSum.positive x))
          (max (sumVals l) 0) := hasVal_pos_bind hgl
      have hnn_l := sumVals_nonneg hnl
      have hsumb_l : sumVals l ≤ 30000000 := by
        have h1 := sumVals_le_count hlvals
        have h2 : (nodeCount l : Int) * 1000 ≤ 30000 * 1000 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num); exact_mod_cast hl_count
        omega
      have h_through := hasVal_through v l Aegis.MaxPathSum.Tree.Null hgl hgr hv
        hnn_l hsumb_l (sumVals_nonneg hnr) (by rw [hsn]; omega)
      rcases eq_or_ne l Aegis.MaxPathSum.Tree.Null with hlN | hlN
      · -- l = Null (leaf)
        subst hlN
        have h_cb := hasVal_max_i64_bind hasVal_best_null hasVal_best_null
        have h_final := hasVal_max_i64_bind3 h_through h_cb
        have hval : max (v.val + max (sumVals Aegis.MaxPathSum.Tree.Null) 0 + max (sumVals Aegis.MaxPathSum.Tree.Null) 0)
            (max (-1000000000000 : Int) (-1000000000000))
            = v.val + sumVals Aegis.MaxPathSum.Tree.Null := by
          rw [hsn]; omega
        rw [hval] at h_final
        unfold Aegis.MaxPathSum.best
        convert h_final using 2 <;> simp only [bind_assoc] <;> rfl
      · -- l ≠ Null
        have h_bl := ihl hlvals hnl hcl hl_count hlN
        have h_cb := hasVal_max_i64_bind h_bl hasVal_best_null
        have h_final := hasVal_max_i64_bind3 h_through h_cb
        have heql : max (sumVals l) 0 = sumVals l := by omega
        have hval : max (v.val + max (sumVals l) 0 + max (sumVals Aegis.MaxPathSum.Tree.Null) 0)
            (max (sumVals l) (-1000000000000 : Int))
            = v.val + sumVals l := by
          rw [heql]; omega
        rw [hval] at h_final
        unfold Aegis.MaxPathSum.best
        convert h_final using 2 <;> simp only [bind_assoc] <;> rfl

/-- The function returns a result r and r equals the sum of val(n) over all nodes n of root.
  Preconditions: root is a finite binary tree with at least one node and at most 30000 nodes, every node value is in [-1000, 1000], every node value is at least 0, and root is a chain: every node has at most one non-Null child. -/
theorem spec_10 (root : Tree) (hsize : SizeOk root) (hvals : ValsInRange root)
    (hnonneg : ValsNonneg root) (hchain : IsChain root) :
    ∃ r : I64, max_path_sum root = ok r ∧ r.val = sumVals root := by
  have hroot_ne : root ≠ Aegis.MaxPathSum.Tree.Null := by
    intro h
    subst h
    have := hsize.1
    simp only [nodeCount] at this
    omega
  obtain ⟨r, heq, hrval⟩ := hasVal_best root hvals hnonneg hchain hsize.2 hroot_ne
  exact ⟨r, heq, hrval⟩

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
