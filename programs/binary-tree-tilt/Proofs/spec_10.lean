import Aegis.FindTilt.Code.Funs

/-
Proof of `spec_10` (binary-tree-tilt).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.FindTilt.find_tilt`

LeetCode problem `binary-tree-tilt`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.FindTilt

  open _root_.Aegis.FindTilt

  def subtree_sum : Tree → Int
    | Tree.Null => 0
    | Tree.Node v l r => v.val + subtree_sum l + subtree_sum r

  def node_count : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => 1 + node_count l + node_count r

  def tilt : Tree → Int
    | Tree.Null => 0
    | Tree.Node _ l r => |subtree_sum l - subtree_sum r|

  def total_tilt : Tree → Int
    | Tree.Null => 0
    | Tree.Node v l r => tilt (Tree.Node v l r) + total_tilt l + total_tilt r

  def ForallNodes (p : Int → Prop) : Tree → Prop
    | Tree.Null => True
    | Tree.Node v l r => p v.val ∧ ForallNodes p l ∧ ForallNodes p r

  def values_bounded (t : Tree) : Prop := ForallNodes (fun x => -1000 ≤ x ∧ x ≤ 1000) t

  def values_nonneg (t : Tree) : Prop := ForallNodes (fun x => 0 ≤ x) t

  def values_zero (t : Tree) : Prop := ForallNodes (fun x => x = 0) t

  def at_most_one_child : Tree → Prop
    | Tree.Null => True
    | Tree.Node _ l r =>
      (l = Tree.Null ∨ r = Tree.Null) ∧ at_most_one_child l ∧ at_most_one_child r

  def depth : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => 1 + max (depth l) (depth r)

  def value_depth_sum_from (d : Int) : Tree → Int
    | Tree.Null => 0
    | Tree.Node v l r =>
      v.val * d + value_depth_sum_from (d + 1) l + value_depth_sum_from (d + 1) r

  def value_depth_sum (t : Tree) : Int := value_depth_sum_from 0 t

  def mirror : Tree → Tree
    | Tree.Null => Tree.Null
    | Tree.Node v l r => Tree.Node v (mirror r) (mirror l)

  def negI64 (v : Std.I64) : Std.I64 := IScalar.mk (-v.bv)

  def negate : Tree → Tree
    | Tree.Null => Tree.Null
    | Tree.Node v l r => Tree.Node (negI64 v) (negate l) (negate r)

  /-- Define subtree_sum(t) by subtree_sum(Null) = 0 and subtree_sum(Node(v,l,r)) = v + subtree_sum(l) + subtree_sum(r). Define tilt(t) by tilt(Null) = 0 and tilt(Node(v,l,r)) = |subtree_sum(l) - subtree_sum(r)|. Define total_tilt(t) by total_tilt(Null) = 0 and total_tilt(Node(v,l,r)) = tilt(Node(v,l,r)) + total_tilt(l) + total_tilt(r); equivalently, total_tilt(t) is the sum of tilt(u) over all nodes u of t. Then find_tilt(root) returns a result ans and ans = total_tilt(root).
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_1 (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000) :
      ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = total_tilt root := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000), ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = total_tilt root) := by
    sorry

  /-- There exists an i64 ans such that find_tilt(root) returns ans; the call does not fail by arithmetic overflow, out-of-bounds access, or panic.
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_2 (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000) :
      ∃ ans : Std.I64, find_tilt root = ok ans := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000), ∃ ans : Std.I64, find_tilt root = ok ans) := by
    sorry

  /-- Whenever find_tilt(root) returns an i64 ans, 0 <= ans.
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_3 (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000) :
      ∀ ans : Std.I64, find_tilt root = ok ans → 0 ≤ ans.val := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000), ∀ ans : Std.I64, find_tilt root = ok ans → 0 ≤ ans.val) := by
    sorry

  /-- Let n be the number of nodes in root. Whenever find_tilt(root) returns an i64 ans, ans <= 2000 * n * n.
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_4 (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000) :
      ∀ ans : Std.I64, find_tilt root = ok ans →
        ans.val ≤ 2000 * (node_count root : Int) * (node_count root : Int) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000), ∀ ans : Std.I64, find_tilt root = ok ans →
          ans.val ≤ 2000 * (node_count root : Int) * (node_count root : Int)) := by
    sorry

  /-- If root = Null, then find_tilt(root) returns 0.
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_5 (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000)
      (hroot : root = Tree.Null) :
      ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = 0 := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000)
        (hroot : root = Tree.Null), ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = 0) := by
    sorry

  /-- If root = Node(v, Null, Null) and -1000 <= v <= 1000, then find_tilt(root) returns 0.
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_6 (root : Tree) (v : Std.I64) (hb : values_bounded root)
      (hn : node_count root ≤ 10000) (hroot : root = Tree.Node v Tree.Null Tree.Null)
      (hv : -1000 ≤ v.val ∧ v.val ≤ 1000) :
      ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = 0 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (root : Tree) (v : Std.I64) (hb : values_bounded root)
        (hn : node_count root ≤ 10000) (hroot : root = Tree.Node v Tree.Null Tree.Null)
        (hv : -1000 ≤ v.val ∧ v.val ≤ 1000), ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = 0) := by
    sorry

  /-- If root = Node(v, Node(c, Null, Null), Null) or root = Node(v, Null, Node(c, Null, Null)), then find_tilt(root) returns |c|.
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_7 (root : Tree) (v c : Std.I64) (hb : values_bounded root)
      (hn : node_count root ≤ 10000)
      (hroot : root = Tree.Node v (Tree.Node c Tree.Null Tree.Null) Tree.Null ∨
        root = Tree.Node v Tree.Null (Tree.Node c Tree.Null Tree.Null)) :
      ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = |c.val| := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (root : Tree) (v c : Std.I64) (hb : values_bounded root)
        (hn : node_count root ≤ 10000)
        (hroot : root = Tree.Node v (Tree.Node c Tree.Null Tree.Null) Tree.Null ∨
          root = Tree.Node v Tree.Null (Tree.Node c Tree.Null Tree.Null)), ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = |c.val|) := by
    sorry

  /-- For every root of the form Node(v,l,r), whenever find_tilt(root) returns an i64 ans, ans >= |subtree_sum(l) - subtree_sum(r)|, where subtree_sum(l) is the sum of all node values in l (with subtree_sum(Null)=0).
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_8 (root : Tree) (v : Std.I64) (l r : Tree) (hb : values_bounded root)
      (hn : node_count root ≤ 10000) (hroot : root = Tree.Node v l r) :
      ∀ ans : Std.I64, find_tilt root = ok ans →
        |subtree_sum l - subtree_sum r| ≤ ans.val := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (root : Tree) (v : Std.I64) (l r : Tree) (hb : values_bounded root)
        (hn : node_count root ≤ 10000) (hroot : root = Tree.Node v l r), ∀ ans : Std.I64, find_tilt root = ok ans →
          |subtree_sum l - subtree_sum r| ≤ ans.val) := by
    sorry

  /-- For every root of the form Node(v,l,r), whenever find_tilt(root) returns an i64 ans, ans = |subtree_sum(l) - subtree_sum(r)| + total_tilt(l) + total_tilt(r), where subtree_sum(Null)=0 and subtree_sum(Node(x,a,b))=x+subtree_sum(a)+subtree_sum(b), and total_tilt is the sum of tilts over all nodes as defined in spec_1.
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_9 (root : Tree) (v : Std.I64) (l r : Tree) (hb : values_bounded root)
      (hn : node_count root ≤ 10000) (hroot : root = Tree.Node v l r) :
      ∀ ans : Std.I64, find_tilt root = ok ans →
        ans.val = |subtree_sum l - subtree_sum r| + total_tilt l + total_tilt r := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (root : Tree) (v : Std.I64) (l r : Tree) (hb : values_bounded root)
        (hn : node_count root ≤ 10000) (hroot : root = Tree.Node v l r), ∀ ans : Std.I64, find_tilt root = ok ans →
          ans.val = |subtree_sum l - subtree_sum r| + total_tilt l + total_tilt r) := by
    sorry

end AegisSpec.FindTilt

section -- inlined from Aegis.FindTilt.Code.Semantics

/-!
# Semantic lemmas for `Aegis.FindTilt.dfs` / `find_tilt`
-/

open Aeneas Aeneas.Std Result
open _root_.Aegis.FindTilt

namespace Aegis.FindTiltSemantics

example (x : Std.I64) (h : x < 0#i64) : x.val < 0 := by
  rw [IScalar.lt_equiv] at h
  simpa using h

/-- Subtree sum (mirrors `AegisSpec.FindTilt.subtree_sum`). -/
def subtreeSum : Tree → Int
  | Tree.Null => 0
  | Tree.Node v l r => v.val + subtreeSum l + subtreeSum r

/-- Total tilt (mirrors `AegisSpec.FindTilt.total_tilt`). -/
def totalTilt : Tree → Int
  | Tree.Null => 0
  | Tree.Node v l r =>
      (|subtreeSum l - subtreeSum r| : Int) + totalTilt l + totalTilt r

/-- Node count. -/
def nodeCount : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + nodeCount l + nodeCount r

/-- Every node value in range. -/
def InBounds (t : Tree) : Prop :=
  match t with
  | Tree.Null => True
  | Tree.Node v l r => (-1000 ≤ v.val ∧ v.val ≤ 1000) ∧ InBounds l ∧ InBounds r

/-- Bound on subtree sum. -/
lemma subtreeSum_abs (t : Tree) (hb : InBounds t) :
    |subtreeSum t| ≤ 1000 * (nodeCount t : Int) := by
  induction t with
  | Null => simp [subtreeSum, nodeCount]
  | Node v l r ihl ihr =>
    obtain ⟨⟨hv1, hv2⟩, hbl, hbr⟩ := hb
    have hv : |v.val| ≤ 1000 := by rw [abs_le]; exact ⟨hv1, hv2⟩
    have h1 := ihl hbl
    have h2 := ihr hbr
    simp only [subtreeSum, nodeCount]
    have htri : |v.val + subtreeSum l + subtreeSum r|
        ≤ |v.val| + |subtreeSum l| + |subtreeSum r| := abs_add_three _ _ _
    have hcast : ((1 + nodeCount l + nodeCount r : Nat) : Int)
        = 1 + (nodeCount l : Int) + (nodeCount r : Int) := by push_cast; ring
    rw [hcast]
    omega

/-- Bound on total tilt (quadratic, since a node contributes at most
`1000 * (size of left) + 1000 * (size of right)`). -/
lemma totalTilt_bounds (t : Tree) (hb : InBounds t) :
    0 ≤ totalTilt t ∧ totalTilt t ≤ 1000 * (nodeCount t : Int) * (nodeCount t : Int) := by
  induction t with
  | Null => simp [totalTilt, nodeCount]
  | Node v l r ihl ihr =>
    obtain ⟨⟨hv1, hv2⟩, hbl, hbr⟩ := hb
    obtain ⟨hl0, hlU⟩ := ihl hbl
    obtain ⟨hr0, hrU⟩ := ihr hbr
    have hsl := subtreeSum_abs l hbl
    have hsr := subtreeSum_abs r hbr
    have hslb := abs_le.mp hsl
    have hsrb := abs_le.mp hsr
    simp only [totalTilt, nodeCount]
    have hcast : ((1 + nodeCount l + nodeCount r : Nat) : Int)
        = 1 + (nodeCount l : Int) + (nodeCount r : Int) := by push_cast; ring
    rw [hcast]
    have hdiff : |(subtreeSum l - subtreeSum r : Int)|
        ≤ 1000 * (nodeCount l : Int) + 1000 * (nodeCount r : Int) := by
      rw [abs_le]; omega
    have hnn : (0 : Int) ≤ totalTilt l := hl0
    have hnn2 : (0 : Int) ≤ totalTilt r := hr0
    have hcL : (0 : Int) ≤ (nodeCount l : Int) := Int.ofNat_nonneg _
    have hcR : (0 : Int) ≤ (nodeCount r : Int) := Int.ofNat_nonneg _
    constructor
    · have : (0 : Int) ≤ |subtreeSum l - subtreeSum r| := abs_nonneg _
      omega
    · -- quadratic bound: T(n) ≤ 1000 n^2 since n + n_L^2 + n_R^2 ≤ n^2.
      nlinarith [hdiff, hlU, hrU, hnn, hnn2, hcL, hcR,
        mul_nonneg hcL hcR]

/-- Every I64 value is in the two's-complement range. -/
lemma i64_val_bounds (x : Std.I64) :
    -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := by
  have hlow : -2 ^ ((64 : ℕ) - 1) ≤ x.bv.toInt := BitVec.le_toInt x.bv
  have hhigh : x.bv.toInt ≤ 2 ^ ((64 : ℕ) - 1) - 1 := BitVec.toInt_le
  simp only [IScalar.val]
  constructor <;> norm_num at hlow hhigh ⊢ <;> omega

/-- The integer value of `ofIntCore n h` is `n` when `n` is in range. -/
lemma val_ofIntCore (n : ℤ) (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ n ∧ n < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (IScalar.ofIntCore n h).val = n := by
  unfold IScalar.ofIntCore
  show BitVec.toInt { toFin := ⟨((n % 2 ^ IScalarTy.I64.numBits).toNat), _⟩ } = n
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat]
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  rw [hnum]
  set m := (n % 2 ^ 64).toNat with hm
  have hmnonneg : 0 ≤ n % 2 ^ 64 := Int.emod_nonneg n (by norm_num)
  have hmcast : (m : ℤ) = n % 2 ^ 64 := by rw [hm, Int.toNat_of_nonneg hmnonneg]
  have hm_lt : m < 2 ^ 64 := by
    have : (m : ℤ) < 2 ^ 64 := by rw [hmcast]; exact Int.emod_lt_of_pos n (by norm_num)
    exact_mod_cast this
  -- bounds on n from hypothesis h
  obtain ⟨hlo, hhi⟩ := h
  have hlo' : -2 ^ 63 ≤ n := by simpa using hlo
  have hhi' : n < 2 ^ 63 := by simpa using hhi
  -- decide the condition `2 * m < 2 ^ 64` using omega on the integer facts
  by_cases hcond : 2 * m < 2 ^ 64
  · rw [if_pos hcond]
    -- then n ≥ 0 and m = n
    have : (2 * m : ℤ) < 2 ^ 64 := by exact_mod_cast hcond
    omega
  · rw [if_neg hcond]
    omega

/-- `tryMk` of an in-range integer is `ok` with the given value. -/
lemma tryMk_eq_ok_of_inrange (n : ℤ) (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ n ∧ n < 2 ^ (IScalarTy.I64.numBits - 1)) :
    IScalar.tryMk IScalarTy.I64 n = ok (IScalar.ofIntCore n h) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  have hcb : IScalar.check_bounds IScalarTy.I64 n = true := by
    unfold IScalar.check_bounds
    rw [decide_eq_true_eq]
    exact h
  rw [dif_pos hcb]
  rfl

/-- Value of a `tryMk` that succeeds. -/
lemma tryMk_val_of_inrange (n : ℤ) (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ n ∧ n < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (IScalar.ofIntCore n h).val = n := by
  exact val_ofIntCore n h

/-- Addition lift: if the sum is in range, `a + b` succeeds with the right value. -/
lemma add_eq_ok_of_inrange (a b : Std.I64)
    (hsum : -2 ^ 63 ≤ a.val + b.val ∧ a.val + b.val < 2 ^ 63) :
    a + b = ok (IScalar.ofIntCore (a.val + b.val) (by simpa using hsum)) := by
  show IScalar.add a b = _
  unfold IScalar.add
  exact tryMk_eq_ok_of_inrange (a.val + b.val) (by simpa using hsum)

/-- Subtraction lift: if the difference is in range, `a - b` succeeds with the right value. -/
lemma sub_eq_ok_of_inrange (a b : Std.I64)
    (hdiff : -2 ^ 63 ≤ a.val - b.val ∧ a.val - b.val < 2 ^ 63) :
    a - b = ok (IScalar.ofIntCore (a.val - b.val)
      (by simpa using hdiff)) := by
  show IScalar.sub a b = _
  unfold IScalar.sub
  exact tryMk_eq_ok_of_inrange (a.val - b.val) (by simpa using hdiff)

/-- `(0#i64).val = 0`. -/
lemma val_zero_i64 : (0#i64 : Std.I64).val = 0 := rfl

/-- Negation lift: if the negation is in range, `0#i64 - a` succeeds with the right value. -/
lemma neg_eq_ok_of_inrange (a : Std.I64)
    (hneg : -2 ^ 63 ≤ -a.val ∧ -a.val < 2 ^ 63) :
    (0#i64 : Std.I64) - a = ok (IScalar.ofIntCore (-a.val) (by simpa using hneg)) := by
  show IScalar.sub (0#i64) a = _
  unfold IScalar.sub
  have : ((0#i64 : Std.I64)).val - a.val = -a.val := by rw [val_zero_i64]; ring
  rw [this]
  exact tryMk_eq_ok_of_inrange (-a.val) (by simpa using hneg)

/-- Every I64 value is `ofIntCore` of its own `.val`. -/
lemma eq_ofIntCore (x : Std.I64) (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val ∧ x.val < 2 ^ (IScalarTy.I64.numBits - 1)) :
    x = IScalar.ofIntCore x.val h := by
  have hb : x.bv = (IScalar.ofIntCore x.val h).bv := by
    apply BitVec.eq_of_toInt_eq
    show x.bv.toInt = (IScalar.ofIntCore x.val h).val
    exact (val_ofIntCore x.val h).symm
  exact congrArg IScalar.mk hb

/-- `ofIntCore` only depends on the integer value. -/
lemma ofIntCore_congr (n m : ℤ) (hn : -2 ^ (IScalarTy.I64.numBits - 1) ≤ n ∧ n < 2 ^ (IScalarTy.I64.numBits - 1))
    (hm : -2 ^ (IScalarTy.I64.numBits - 1) ≤ m ∧ m < 2 ^ (IScalarTy.I64.numBits - 1))
    (hnm : n = m) : IScalar.ofIntCore n hn = IScalar.ofIntCore m hm := by
  subst hnm; rfl

/-- `abs_i64` lift: when the negated value is in range, `abs_i64 x` succeeds with value `|x.val|`. -/
lemma abs_i64_eq_ok (x : Std.I64) (hr : -2 ^ 63 ≤ -x.val ∧ -x.val < 2 ^ 63) :
    abs_i64 x = ok (IScalar.ofIntCore |x.val| (by
      have hnum : IScalarTy.I64.numBits - 1 = 63 := rfl
      rw [hnum]
      have h1 : -2 ^ 63 ≤ |x.val| := le_trans (by norm_num) (abs_nonneg _)
      have hxb := i64_val_bounds x
      have h2 : |x.val| < 2 ^ 63 := by
        rw [abs_lt]; constructor <;> omega
      exact ⟨h1, h2⟩)) := by
  unfold abs_i64
  by_cases hx : x < 0#i64
  · rw [if_pos hx]
    have hxneg : x.val < 0 := by
      rw [IScalar.lt_equiv] at hx
      simpa using hx
    have hval : |x.val| = -x.val := by rw [abs_of_neg hxneg]
    have heq := neg_eq_ok_of_inrange x hr
    rw [show ((0#i64 : Std.I64) - x) = ok (IScalar.ofIntCore (-x.val) (by simpa using hr)) from heq]
    congr 1
    exact ofIntCore_congr _ _ _ _ hval.symm
  · rw [if_neg hx]
    have hxnn : 0 ≤ x.val := by
      have hx' : ¬ (x.val < (0#i64 : Std.I64).val) := by
        rw [← IScalar.lt_equiv]; exact hx
      simpa using hx'
    have hval : |x.val| = x.val := abs_of_nonneg hxnn
    have hxb := i64_val_bounds x
    have hxself : x = IScalar.ofIntCore x.val (by simpa using hxb) :=
      eq_ofIntCore x (by simpa using hxb)
    congr 1
    exact hxself.trans (ofIntCore_congr x.val |x.val| _ _ hval.symm)

/-- Addition succeeds with the right value. -/
lemma add_eq_ok_val (a b : Std.I64)
    (hsum : -2 ^ 63 ≤ a.val + b.val ∧ a.val + b.val < 2 ^ 63) :
    a + b = ok (IScalar.ofIntCore (a.val + b.val) (by simpa using hsum)) :=
  add_eq_ok_of_inrange a b hsum

/-- Subtraction succeeds with the right value. -/
lemma sub_eq_ok_val (a b : Std.I64)
    (hdiff : -2 ^ 63 ≤ a.val - b.val ∧ a.val - b.val < 2 ^ 63) :
    a - b = ok (IScalar.ofIntCore (a.val - b.val) (by simpa using hdiff)) :=
  sub_eq_ok_of_inrange a b hdiff

/-- `1 ≤ U32.max`. -/
lemma u32_one_le_max : (0 : Nat) + 1 ≤ Aeneas.Std.U32.max := by
  rw [Aeneas.Std.U32.max_eq]; norm_num

/-- `1 ≤ Usize.max`. -/
lemma usize_one_le_max : (1 : Nat) ≤ Aeneas.Std.Usize.max := by
  rw [Aeneas.Std.Usize.max_def]
  have h : 0 < Aeneas.Std.Usize.numBits :=
    Aeneas.Std.Usize.numBits_eq ▸ System.Platform.numBits_pos
  calc (1 : Nat) ≤ 2 ^ 1 - 1 := by norm_num
    _ ≤ 2 ^ Aeneas.Std.Usize.numBits - 1 := by
        apply Nat.sub_le_sub_right
        apply Nat.pow_le_pow_right (by norm_num) h

/-- `2 ≤ U32.max`. -/
lemma u32_two_le_max : (0 : Nat) + 2 ≤ Aeneas.Std.U32.max := by
  rw [Aeneas.Std.U32.max_eq]; norm_num

/-- `2 ≤ Usize.numBits`. -/
lemma usize_numBits_ge_two : 2 ≤ Aeneas.Std.Usize.numBits := by
  have heq : Aeneas.Std.Usize.numBits = System.Platform.numBits :=
    Aeneas.Std.Usize.numBits_eq
  rw [heq]
  rcases System.Platform.numBits_eq with h | h <;> omega

/-- `2 ≤ Usize.max`. -/
lemma usize_two_le_max : (2 : Nat) ≤ Aeneas.Std.Usize.max := by
  rw [Aeneas.Std.Usize.max_def]
  have h : 2 ≤ Aeneas.Std.Usize.numBits := usize_numBits_ge_two
  calc (2 : Nat) ≤ 2 ^ 2 - 1 := by norm_num
    _ ≤ 2 ^ Aeneas.Std.Usize.numBits - 1 := by
        apply Nat.sub_le_sub_right
        exact Nat.pow_le_pow_right (by norm_num) h

/-- General push-under-max equation. -/
lemma push_eq_ok {α : Type} (v : alloc.vec.Vec α) (x : α)
    (h32 : v.val.length + 1 ≤ Aeneas.Std.U32.max)
    (hsize : v.val.length + 1 ≤ Aeneas.Std.Usize.max) :
    alloc.vec.Vec.push v x =
      ok (alloc.vec.Vec.from (List.concat v.val x)
        (by
          simp only [List.length_concat]
          exact hsize)) := by
  unfold alloc.vec.Vec.push
  have hcond : (decide (v.val.length + 1 ≤ Aeneas.Std.U32.max) ||
      decide (v.val.length + 1 ≤ Aeneas.Std.Usize.max)) = true := by
    rw [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl h32
  simp only []
  rw [dif_pos hcond]

/-- `Vec.from` only depends on the list, not the length proof. -/
lemma from_congr {α : Type} (l₁ l₂ : List α) (h₁ : l₁.length ≤ Aeneas.Std.Usize.max)
    (h₂ : l₂.length ≤ Aeneas.Std.Usize.max) (heq : l₁ = l₂) :
    alloc.vec.Vec.from l₁ h₁ = alloc.vec.Vec.from l₂ h₂ := by
  subst heq; rfl

/-- Index extraction at `0` on a two-element vector. -/
lemma index_zero_two (a b : Std.I64) (h : ([a, b] : List Std.I64).length ≤ Aeneas.Std.Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
      (alloc.vec.Vec.from [a, b] h) (0#usize) = ok a := by
  unfold alloc.vec.Vec.index
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.from_val]
  rfl

/-- Index extraction at `1` on a two-element vector. -/
lemma index_one_two (a b : Std.I64) (h : ([a, b] : List Std.I64).length ≤ Aeneas.Std.Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
      (alloc.vec.Vec.from [a, b] h) (1#usize) = ok b := by
  unfold alloc.vec.Vec.index
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.from_val]
  rfl

/-- Two vectors with the same underlying list are equal. -/
lemma vec_ext {α : Type} (w1 w2 : alloc.vec.Vec α) (h : w1.val = w2.val) : w1 = w2 := by
  obtain ⟨s1⟩ := w1
  obtain ⟨s2⟩ := w2
  simp only [alloc.vec.Vec.val] at h
  congr 1
  exact Slice.ext _ _ (by simpa using h)

set_option maxHeartbeats 1000000 in
/-- `dfs t` returns a two-element vector whose entries, viewed as integers,
are `totalTilt t` and `subtreeSum t`. -/
lemma dfs_correct (t : Tree) (hn : nodeCount t ≤ 10000) (hb : InBounds t) :
    ∃ (w : alloc.vec.Vec Std.I64) (a b : Std.I64),
      dfs t = ok w ∧ w.val = [a, b] ∧ a.val = totalTilt t ∧ b.val = subtreeSum t := by
  induction t with
  | Null =>
    have hnew : (alloc.vec.Vec.new Std.I64).val.length = 0 := rfl
    -- the length proofs are propositions, so we use a single form
    have hp1 : alloc.vec.Vec.push (alloc.vec.Vec.new Std.I64) (0#i64) =
        ok (alloc.vec.Vec.from ([0#i64] : List Std.I64)
          (by simp only [List.length_singleton]; exact usize_one_le_max)) := by
      have h := push_eq_ok (alloc.vec.Vec.new Std.I64) (0#i64)
        (by rw [hnew]; exact u32_one_le_max)
        (by rw [hnew]; exact usize_one_le_max)
      refine h.trans (congrArg ok (from_congr _ _ _ _ ?_))
      show (List.concat (alloc.vec.Vec.new Std.I64).val (0#i64)) = ([0#i64] : List Std.I64)
      simp
    have hlen0 : ((alloc.vec.Vec.from ([0#i64] : List Std.I64)
        (by simp only [List.length_singleton]; exact usize_one_le_max))).val.length = 1 := by
      simp only [alloc.vec.Vec.from_val, List.length_singleton]
    have hp2 : alloc.vec.Vec.push
        (alloc.vec.Vec.from ([0#i64] : List Std.I64)
          (by simp only [List.length_singleton]; exact usize_one_le_max)) (0#i64) =
        ok (alloc.vec.Vec.from ([0#i64, 0#i64] : List Std.I64)
          (by simp only [List.length_cons, List.length_singleton]; exact usize_two_le_max)) := by
      have h := push_eq_ok (alloc.vec.Vec.from ([0#i64] : List Std.I64)
          (by simp only [List.length_singleton]; exact usize_one_le_max)) (0#i64)
        (by rw [hlen0]; exact u32_two_le_max)
        (by rw [hlen0]; exact usize_two_le_max)
      refine h.trans (congrArg ok (from_congr _ _ _ _ ?_))
      show (List.concat ([0#i64] : List Std.I64) (0#i64)) = ([0#i64, 0#i64] : List Std.I64)
      simp
    have hd : dfs Tree.Null =
        ok (alloc.vec.Vec.from ([0#i64, 0#i64] : List Std.I64)
          (by simp only [List.length_cons, List.length_singleton]; exact usize_two_le_max)) := by
      have hstep : dfs Tree.Null =
          ok (alloc.vec.Vec.from ([0#i64, 0#i64] : List Std.I64)
            (by simp only [List.length_cons, List.length_singleton]; exact usize_two_le_max)) := by
        have hdfseq : dfs Tree.Null =
            (do
              let v ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.I64) 0#i64
              alloc.vec.Vec.push v 0#i64) := by
          unfold dfs
          rfl
        rw [hdfseq, hp1]
        show (do
            let v ← ok (alloc.vec.Vec.from ([0#i64] : List Std.I64)
              (by simp only [List.length_singleton]; exact usize_one_le_max))
            alloc.vec.Vec.push v 0#i64) = _
        simp only [bind_tc_ok]
        exact hp2
      exact hstep
    refine ⟨_, (0#i64), (0#i64), hd, ?_, ?_, ?_⟩
    · show (_ : alloc.vec.Vec Std.I64).val = [_, _]
      rfl
    · rfl
    · rfl
  | Node v l r ihl ihr =>
    -- node count bound
    have hcn : nodeCount (Tree.Node v l r) ≤ 10000 := hn
    have hnode : nodeCount (Tree.Node v l r) = 1 + nodeCount l + nodeCount r := rfl
    have hcnL : nodeCount l ≤ 10000 := by omega
    have hcnR : nodeCount r ≤ 10000 := by omega
    -- InBounds of node and children
    obtain ⟨hvb, hbl, hbr⟩ := hb
    obtain ⟨wl, aL, bL, hwl, hwL, haL, hbL⟩ := ihl hcnL hbl
    obtain ⟨wr, aR, bR, hwr, hwR, haR, hbR⟩ := ihr hcnR hbr
    have hcLpos : (0 : Int) ≤ (nodeCount l : Int) := Int.natCast_nonneg _
    have hcRpos : (0 : Int) ≤ (nodeCount r : Int) := Int.natCast_nonneg _
    -- bounds on subtree sums and tilts
    have hslb := abs_le.mp (subtreeSum_abs l hbl)
    have hsrb := abs_le.mp (subtreeSum_abs r hbr)
    have htln : (0 : Int) ≤ totalTilt l := (totalTilt_bounds l hbl).1
    have htrn : (0 : Int) ≤ totalTilt r := (totalTilt_bounds r hbr).1
    have htlu : totalTilt l ≤ 1000 * (nodeCount l : Int) * (nodeCount l : Int) :=
      (totalTilt_bounds l hbl).2
    have htru : totalTilt r ≤ 1000 * (nodeCount r : Int) * (nodeCount r : Int) :=
      (totalTilt_bounds r hbr).2
    have hvb : -1000 ≤ v.val ∧ v.val ≤ 1000 := ⟨hvb.1, hvb.2⟩
    have hcL10000 : (nodeCount l : Int) ≤ 10000 := by exact_mod_cast hcnL
    have hcR10000 : (nodeCount r : Int) ≤ 10000 := by exact_mod_cast hcnR
    have hbig : (2 : Int) ^ 63 > 10 ^ 15 := by norm_num
    -- subtreeSum values range
    have hsl_range : -2 ^ 63 ≤ subtreeSum l ∧ subtreeSum l < 2 ^ 63 := by
      constructor <;> nlinarith [hslb.1, hslb.2, hcLpos, hcL10000]
    have hsr_range : -2 ^ 63 ≤ subtreeSum r ∧ subtreeSum r < 2 ^ 63 := by
      constructor <;> nlinarith [hsrb.1, hsrb.2, hcRpos, hcR10000]
    have hv_range : -2 ^ 63 ≤ v.val ∧ v.val < 2 ^ 63 := by
      constructor <;> nlinarith [hvb.1, hvb.2]
    -- reduce dfs on children
    have hlenL : ([aL, bL] : List Std.I64).length ≤ Aeneas.Std.Usize.max := by
      simp only [List.length_cons, List.length_singleton]; exact usize_two_le_max
    have hlenR : ([aR, bR] : List Std.I64).length ≤ Aeneas.Std.Usize.max := by
      simp only [List.length_cons, List.length_singleton]; exact usize_two_le_max
    have hwl_eq : wl = alloc.vec.Vec.from [aL, bL] hlenL :=
      vec_ext wl _ (by rw [hwL]; rfl)
    have hwr_eq : wr = alloc.vec.Vec.from [aR, bR] hlenR :=
      vec_ext wr _ (by rw [hwR]; rfl)
    have hil : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) wl
        (0#usize) = ok aL := by rw [hwl_eq]; exact index_zero_two aL bL hlenL
    have hil' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) wl
        (1#usize) = ok bL := by rw [hwl_eq]; exact index_one_two aL bL hlenL
    have hir : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) wr
        (0#usize) = ok aR := by rw [hwr_eq]; exact index_zero_two aR bR hlenR
    have hir' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) wr
        (1#usize) = ok bR := by rw [hwr_eq]; exact index_one_two aR bR hlenR
    -- node InBounds
    have hbn : InBounds (Tree.Node v l r) := ⟨hvb, hbl, hbr⟩
    -- range for the subtraction i = bL - bR
    have hi_diff : -2 ^ 63 ≤ bL.val - bR.val ∧ bL.val - bR.val < 2 ^ 63 := by
      constructor <;> nlinarith [hsl_range.1, hsl_range.2, hsr_range.1, hsr_range.2, hbig]
    -- range for diff = |i|
    have hdiffbound : |bL.val - bR.val| ≤ 20000000 := by rw [abs_le]; omega
    have hdiff_range : -2 ^ 63 ≤ -(bL.val - bR.val) ∧ -(bL.val - bR.val) < 2 ^ 63 := by
      have hb := abs_le.mp hdiffbound
      constructor <;> nlinarith [hb.1, hb.2, abs_nonneg (bL.val - bR.val)]
    have habs_range : -2 ^ 63 ≤ |bL.val - bR.val| ∧ |bL.val - bR.val| < 2 ^ 63 := by
      have hnum : IScalarTy.I64.numBits - 1 = 63 := rfl
      constructor
      · exact le_trans (by norm_num) (abs_nonneg _)
      · rw [abs_lt]; constructor <;> omega
    -- the concrete integer values
    let iv : Std.I64 := IScalar.ofIntCore (bL.val - bR.val) (by simpa using hi_diff)
    let dv : Std.I64 := IScalar.ofIntCore |bL.val - bR.val| (by simpa using habs_range)
    have hiv_val : iv.val = bL.val - bR.val := tryMk_val_of_inrange _ _
    have hdv_val : dv.val = |bL.val - bR.val| := tryMk_val_of_inrange _ _
    -- the subtraction operation succeeds
    have hsub_ok : bL - bR = ok iv := sub_eq_ok_val bL bR hi_diff
    -- abs_i64 of the difference succeeds
    have habs_ok : abs_i64 iv = ok dv := by
      have hr : -2 ^ 63 ≤ -iv.val ∧ -iv.val < 2 ^ 63 := by
        rw [hiv_val]; exact hdiff_range
      have := abs_i64_eq_ok iv hr
      rw [this]
      congr 1
      exact ofIntCore_congr _ _ _ _ (by rw [hiv_val])
    have hdv_abs : dv.val = |bL.val - bR.val| := hdv_val
    -- range for i1 = diff + ltilt
    have hi1_range : -2 ^ 63 ≤ dv.val + aL.val ∧ dv.val + aL.val < 2 ^ 63 := by
      rw [hdv_abs, haL]
      have hb := abs_le.mp hdiffbound
      have hsq : (nodeCount l : Int) * (nodeCount l : Int) ≤ 10000 * 10000 :=
        mul_le_mul hcL10000 hcL10000 hcLpos (by norm_num)
      constructor
      · nlinarith [hb.1, htln, abs_nonneg (bL.val - bR.val)]
      · nlinarith [hb.1, hb.2, htln, htlu, hsq]
    -- range for i2 = i1 + rtilt (= totalTilt node)
    have hi2_range : -2 ^ 63 ≤ (dv.val + aL.val) + aR.val ∧
        (dv.val + aL.val) + aR.val < 2 ^ 63 := by
      rw [hdv_abs, haL, haR]
      have hqb := totalTilt_bounds (Tree.Node v l r) hbn
      have hqbU := hqb.2
      rw [hnode] at hqbU
      have hncast : ((1 + nodeCount l + nodeCount r : Nat) : Int)
          = 1 + (nodeCount l : Int) + (nodeCount r : Int) := by push_cast; ring
      rw [hncast] at hqbU
      have hb := abs_le.mp hdiffbound
      constructor <;> nlinarith [hb.1, hb.2, htln, htrn, htlu, htru, hcLpos, hcRpos, hcL10000, hcR10000]
    -- range for i3 = value + lsum
    have hi3_range : -2 ^ 63 ≤ v.val + bL.val ∧ v.val + bL.val < 2 ^ 63 := by
      constructor <;> nlinarith [hsl_range.1, hsl_range.2, hv_range.1, hv_range.2]
    -- range for i4 = i3 + rsum
    have hi4_range : -2 ^ 63 ≤ (v.val + bL.val) + bR.val ∧
        (v.val + bL.val) + bR.val < 2 ^ 63 := by
      constructor <;> nlinarith [hsl_range.1, hsl_range.2, hsr_range.1, hsr_range.2]
    -- the concrete result values  a = i2 = totalTilt node, b = i4 = subtreeSum node
    -- (addition on Std.I64 lands in the Result monad, so we build the values
    --  via `ofIntCore` of the integer sums, whose `.val` is the sum itself.)
    let a : Std.I64 := IScalar.ofIntCore (dv.val + aL.val + aR.val) hi2_range
    let b : Std.I64 := IScalar.ofIntCore (v.val + bL.val + bR.val) hi4_range
    have ha_val : a.val = totalTilt (Tree.Node v l r) := by
      have : a.val = dv.val + aL.val + aR.val := tryMk_val_of_inrange _ _
      rw [this, hdv_abs, haL, haR]
      simp only [totalTilt, subtreeSum, haL, haR, hbL, hbR]
    have hb_val : b.val = subtreeSum (Tree.Node v l r) := by
      have : b.val = v.val + bL.val + bR.val := tryMk_val_of_inrange _ _
      rw [this, hbL, hbR]
      simp only [subtreeSum]
    -- dfs equation
    have hdfs : dfs (Tree.Node v l r)
        = ok (alloc.vec.Vec.from [a, b]
            (by simp only [List.length_cons, List.length_singleton]; exact usize_two_le_max)) := by
      -- unfold the definition of `dfs` on the constructor `Tree.Node v l r`,
      -- then restate the whole reduced do-block explicitly so that the bind
      -- combinators are syntactically clean (the plain `simp only [bind_tc_ok]`
      -- fails to fire on the match-reduced term).
      conv_lhs => unfold dfs
      rw [hwl, hwr]
      show (do
            let lv ← ok wl
            let rv ← ok wr
            let ltilt ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) lv 0#usize
            let lsum ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) lv 1#usize
            let rtilt ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) rv 0#usize
            let rsum ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) rv 1#usize
            let i ← lsum - rsum
            let diff ← abs_i64 i
            let i1 ← diff + ltilt
            let i2 ← i1 + rtilt
            let v' ← (alloc.vec.Vec.new Std.I64).push i2
            let i3 ← v + lsum
            let i4 ← i3 + rsum
            v'.push i4) = _
      simp only [bind_tc_ok, hil, hil', hir, hir']
      -- i1 = diff + ltilt = dv + aL
      rw [hsub_ok]
      simp only [bind_tc_ok]
      rw [habs_ok]
      simp only [bind_tc_ok]
      -- i1 = diff + ltilt = dv.val + aL.val, packaged as an ofIntCore
      rw [add_eq_ok_val dv aL hi1_range]
      simp only [bind_tc_ok]
      -- i2 = i1 + rtilt = a (since a.val = dv.val+aL.val+aR.val)
      have hrange1 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ dv.val + aL.val ∧
          dv.val + aL.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
        have hnum : IScalarTy.I64.numBits - 1 = 63 := rfl
        rw [hnum]; exact hi1_range
      let i1v : Std.I64 := IScalar.ofIntCore (dv.val + aL.val) hrange1
      have hi1v_val : i1v.val = dv.val + aL.val := tryMk_val_of_inrange _ _
      have hi2_ok : i1v + aR = ok a := by
        have hsum : -2 ^ 63 ≤ i1v.val + aR.val ∧ i1v.val + aR.val < 2 ^ 63 := by
          rw [hi1v_val]; exact hi2_range
        rw [add_eq_ok_val _ aR hsum]
        apply congrArg
        apply ofIntCore_congr
        rw [hi1v_val]
      rw [show IScalar.ofIntCore (dv.val + aL.val) (by simpa using hi1_range) = i1v from rfl]
      rw [hi2_ok]
      simp only [bind_tc_ok]
      -- push of i2
      rw [push_eq_ok (alloc.vec.Vec.new Std.I64) _ (by exact u32_one_le_max) (by exact usize_one_le_max)]
      simp only [bind_tc_ok]
      -- i3 = v + lsum = v + bL
      rw [add_eq_ok_val v bL hi3_range]
      simp only [bind_tc_ok]
      -- i4 = i3 + rsum = b
      have hrange3 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ v.val + bL.val ∧
          v.val + bL.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
        have hnum : IScalarTy.I64.numBits - 1 = 63 := rfl
        rw [hnum]; exact hi3_range
      let i3v : Std.I64 := IScalar.ofIntCore (v.val + bL.val) hrange3
      have hi3v_val : i3v.val = v.val + bL.val := tryMk_val_of_inrange _ _
      have hi4_ok : i3v + bR = ok b := by
        have hsum : -2 ^ 63 ≤ i3v.val + bR.val ∧ i3v.val + bR.val < 2 ^ 63 := by
          rw [hi3v_val]; exact hi4_range
        rw [add_eq_ok_val _ bR hsum]
        apply congrArg
        apply ofIntCore_congr
        rw [hi3v_val]
      rw [show IScalar.ofIntCore (v.val + bL.val) (by simpa using hi3_range) = i3v from rfl]
      rw [hi4_ok]
      simp only [bind_tc_ok]
      -- the inner push already reduced to `from (concat (new).val a)`; handle the outer push
      have hnewlen : (alloc.vec.Vec.new Std.I64).val.length = 0 := rfl
      -- length of the single-element concat is 1
      have hilen : (List.concat (alloc.vec.Vec.new Std.I64).val a).length = 1 := by
        rw [List.length_concat, hnewlen]
      -- name the inner vector
      set w : alloc.vec.Vec Std.I64 :=
        alloc.vec.Vec.from (List.concat (alloc.vec.Vec.new Std.I64).val a)
          (by simp only [List.length_concat, hnewlen]; exact usize_one_le_max) with hwdef
      have hwlen : w.val.length = 1 := by
        have : w.val = List.concat (alloc.vec.Vec.new Std.I64).val a := by
          rw [hwdef]; rfl
        rw [this, hilen]
      have hpush2 : w.push b
          = ok (alloc.vec.Vec.from ([a, b] : List Std.I64)
              (by simp only [List.length_cons, List.length_singleton]; exact usize_two_le_max)) := by
        have h := push_eq_ok w b
          (by rw [hwlen]; exact u32_two_le_max)
          (by rw [hwlen]; exact usize_two_le_max)
        refine h.trans (congrArg ok (from_congr _ _ _ _ ?_))
        show (List.concat w.val b) = ([a, b] : List Std.I64)
        rw [hwdef]
        simp
      rw [hpush2]
    exact ⟨_, a, b, hdfs, rfl, ha_val, hb_val⟩

/-- `find_tilt t` returns the `totalTilt t` as its integer value, whenever the
tree is bounded and small enough. -/
lemma find_tilt_correct (t : Tree) (hn : nodeCount t ≤ 10000) (hb : InBounds t) :
    ∃ a : Std.I64, find_tilt t = ok a ∧ a.val = totalTilt t := by
  obtain ⟨w, a, b, hdfs, hwval, ha_val, _⟩ := dfs_correct t hn hb
  refine ⟨a, ?_, ha_val⟩
  have hlen : ([a, b] : List Std.I64).length ≤ Aeneas.Std.Usize.max := by
    simp only [List.length_cons, List.length_singleton]; exact usize_two_le_max
  have hw_eq : w = alloc.vec.Vec.from [a, b] hlen := vec_ext w _ (by rw [hwval]; rfl)
  -- find_tilt t reduces definitionally to `index (dfs t) 0`
  show (dfs t >>= fun r =>
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) r 0#usize) = ok a
  rw [hdfs]
  simp only [bind_tc_ok]
  show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) w (0#usize) = ok a
  rw [hw_eq]
  exact index_zero_two a b hlen
end Aegis.FindTiltSemantics

end -- Aegis.FindTilt.Code.Semantics

namespace AegisSpec.FindTilt
open _root_.Aegis.FindTilt

  -- Bridge definitions between this namespace and `Aegis.FindTiltSemantics`.
  def inBounds_iff (t : Tree) :
      Aegis.FindTiltSemantics.InBounds t ↔ values_bounded t := by
    induction t with
    | Null => simp [Aegis.FindTiltSemantics.InBounds, values_bounded, ForallNodes]
    | Node v l r ihl ihr =>
      simp only [Aegis.FindTiltSemantics.InBounds, values_bounded, ForallNodes, ihl, ihr]

  lemma node_count_eq (t : Tree) :
      node_count t = Aegis.FindTiltSemantics.nodeCount t := by
    induction t with
    | Null => rfl
    | Node v l r ihl ihr => simp only [node_count, Aegis.FindTiltSemantics.nodeCount, ihl, ihr]

  lemma subtree_sum_eq (t : Tree) :
      subtree_sum t = Aegis.FindTiltSemantics.subtreeSum t := by
    induction t with
    | Null => rfl
    | Node v l r ihl ihr =>
      simp only [subtree_sum, Aegis.FindTiltSemantics.subtreeSum, ihl, ihr]

  lemma total_tilt_eq (t : Tree) :
      total_tilt t = Aegis.FindTiltSemantics.totalTilt t := by
    induction t with
    | Null => rfl
    | Node v l r ihl ihr =>
      simp only [total_tilt, Aegis.FindTiltSemantics.totalTilt, tilt,
        subtree_sum_eq, ihl, ihr]

  lemma mirror_nodeCount (t : Tree) :
      node_count (mirror t) = node_count t := by
    induction t with
    | Null => rfl
    | Node v l r ihl ihr =>
      show node_count (Tree.Node v (mirror r) (mirror l)) = _
      simp only [node_count, ihl, ihr]
      omega

  lemma mirror_inBounds {t : Tree} (hb : values_bounded t) :
      values_bounded (mirror t) := by
    induction t with
    | Null => trivial
    | Node v l r ihl ihr =>
      obtain ⟨hv, hbl, hbr⟩ := hb
      exact ⟨hv, ihr hbr, ihl hbl⟩

  lemma subtree_sum_mirror (t : Tree) :
      subtree_sum (mirror t) = subtree_sum t := by
    induction t with
    | Null => rfl
    | Node v l r ihl ihr =>
      show subtree_sum (Tree.Node v (mirror r) (mirror l)) = _
      simp only [subtree_sum, ihl, ihr]
      ring

  lemma total_tilt_mirror (t : Tree) :
      total_tilt (mirror t) = total_tilt t := by
    induction t with
    | Null => rfl
    | Node v l r ihl ihr =>
      show total_tilt (Tree.Node v (mirror r) (mirror l)) = _
      show (|subtree_sum (mirror r) - subtree_sum (mirror l)| : Int)
          + total_tilt (mirror r) + total_tilt (mirror l)
          = |subtree_sum l - subtree_sum r| + total_tilt l + total_tilt r
      rw [subtree_sum_mirror, subtree_sum_mirror, ihl, ihr, abs_sub_comm]
      ring

  /-- Define mirror(t) by mirror(Null)=Null and mirror(Node(v,l,r))=Node(v,mirror(r),mirror(l)). Then find_tilt(root) and find_tilt(mirror(root)) both return results, and those two results are equal.
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_10 (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000) :
      ∃ ans ans' : Std.I64,
        find_tilt root = ok ans ∧ find_tilt (mirror root) = ok ans' ∧ ans = ans' := by
    have hbRoot : Aegis.FindTiltSemantics.InBounds root :=
      AegisSpec.FindTilt.inBounds_iff root |>.mpr hb
    have hnRoot : Aegis.FindTiltSemantics.nodeCount root ≤ 10000 := by
      rw [← node_count_eq]; exact hn
    obtain ⟨ans, hfroot, hval⟩ :=
      Aegis.FindTiltSemantics.find_tilt_correct root hnRoot hbRoot
    have hbMir : Aegis.FindTiltSemantics.InBounds (mirror root) := by
      rw [AegisSpec.FindTilt.inBounds_iff]; exact mirror_inBounds hb
    have hnMir : Aegis.FindTiltSemantics.nodeCount (mirror root) ≤ 10000 := by
      rw [← node_count_eq, mirror_nodeCount]; exact hn
    obtain ⟨ans', hfmir, hval'⟩ :=
      Aegis.FindTiltSemantics.find_tilt_correct (mirror root) hnMir hbMir
    refine ⟨ans, ans', hfroot, hfmir, ?_⟩
    have hval_eq : ans.val = ans'.val := by
      rw [hval, hval', ← total_tilt_eq root, ← total_tilt_eq (mirror root),
        total_tilt_mirror root]
    exact IScalar.val_eq_imp ans ans' hval_eq

  theorem spec_10_neg :
      ¬ (∀ (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000), ∃ ans ans' : Std.I64,
          find_tilt root = ok ans ∧ find_tilt (mirror root) = ok ans' ∧ ans = ans') := by
    sorry

  /-- Define negate(t) by negate(Null)=Null and negate(Node(v,l,r))=Node(-v,negate(l),negate(r)). Then find_tilt(root) and find_tilt(negate(root)) both return results, and those two results are equal.
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_11 (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000) :
      ∃ ans ans' : Std.I64,
        find_tilt root = ok ans ∧ find_tilt (negate root) = ok ans' ∧ ans = ans' := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000), ∃ ans ans' : Std.I64,
          find_tilt root = ok ans ∧ find_tilt (negate root) = ok ans' ∧ ans = ans') := by
    sorry

  /-- If root = Node(v,l,r) and root' = Node(v',l,r) where v' is any integer with -1000 <= v' <= 1000, then find_tilt(root) and find_tilt(root') both return results, and those two results are equal.
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_12 (root root' : Tree) (v v' : Std.I64) (l r : Tree)
      (hb : values_bounded root) (hn : node_count root ≤ 10000)
      (hroot : root = Tree.Node v l r) (hroot' : root' = Tree.Node v' l r)
      (hv' : -1000 ≤ v'.val ∧ v'.val ≤ 1000) :
      ∃ ans ans' : Std.I64,
        find_tilt root = ok ans ∧ find_tilt root' = ok ans' ∧ ans = ans' := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (root root' : Tree) (v v' : Std.I64) (l r : Tree)
        (hb : values_bounded root) (hn : node_count root ≤ 10000)
        (hroot : root = Tree.Node v l r) (hroot' : root' = Tree.Node v' l r)
        (hv' : -1000 ≤ v'.val ∧ v'.val ≤ 1000), ∃ ans ans' : Std.I64,
          find_tilt root = ok ans ∧ find_tilt root' = ok ans' ∧ ans = ans') := by
    sorry

  /-- If every node value in root is 0, then find_tilt(root) returns 0.
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_13 (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000)
      (hzero : values_zero root) :
      ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = 0 := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000)
        (hzero : values_zero root), ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = 0) := by
    sorry

  /-- If root = Null, then find_tilt(root) returns 0. If root is nonempty, every node of root has at most one child, and every node value in root is nonnegative, then letting depth(root)=0 and depth(c)=depth(u)+1 for every child c of a node u, find_tilt(root) returns the sum over all nodes x of root of (value(x) * depth(x)).
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_14 (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000) :
      (root = Tree.Null →
          ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = 0) ∧
      (∀ (v : Std.I64) (l r : Tree), root = Tree.Node v l r → at_most_one_child root →
          values_nonneg root →
          ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = value_depth_sum root) := by
    sorry

  theorem spec_14_neg :
      ¬ (∀ (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000), (root = Tree.Null →
            ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = 0) ∧
        (∀ (v : Std.I64) (l r : Tree), root = Tree.Node v l r → at_most_one_child root →
            values_nonneg root →
            ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = value_depth_sum root)) := by
    sorry

  /-- If root = Node(v, Node(a, Null, Null), Node(b, Null, Null)), then find_tilt(root) returns |a - b|.
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_15 (root : Tree) (v a b : Std.I64) (hb : values_bounded root)
      (hn : node_count root ≤ 10000)
      (hroot : root =
        Tree.Node v (Tree.Node a Tree.Null Tree.Null) (Tree.Node b Tree.Null Tree.Null)) :
      ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = |a.val - b.val| := by
    sorry

  theorem spec_15_neg :
      ¬ (∀ (root : Tree) (v a b : Std.I64) (hb : values_bounded root)
        (hn : node_count root ≤ 10000)
        (hroot : root =
          Tree.Node v (Tree.Node a Tree.Null Tree.Null) (Tree.Node b Tree.Null Tree.Null)), ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = |a.val - b.val|) := by
    sorry

  end AegisSpec.FindTilt
