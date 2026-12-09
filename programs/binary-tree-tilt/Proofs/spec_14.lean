import Aegis.FindTilt.Code.Funs

/-
Proof of `spec_14` (binary-tree-tilt).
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

  /-- Define mirror(t) by mirror(Null)=Null and mirror(Node(v,l,r))=Node(v,mirror(r),mirror(l)). Then find_tilt(root) and find_tilt(mirror(root)) both return results, and those two results are equal.
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_10 (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000) :
      ∃ ans ans' : Std.I64,
        find_tilt root = ok ans ∧ find_tilt (mirror root) = ok ans' ∧ ans = ans' := by
    sorry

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

end AegisSpec.FindTilt

section -- inlined from Aegis.FindTilt.Code.Helpers

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.FindTilt

/-- `tryMk` on `I64` of an in-range integer produces `ok`. -/
theorem i64_tryMk_ok (z : ℤ) (h : -2 ^ 63 ≤ z ∧ z < 2 ^ 63) :
    ∃ w : Std.I64, IScalar.tryMk IScalarTy.I64 z = ok w ∧ w.val = z := by
  unfold IScalar.tryMk IScalar.tryMkOpt IScalar.check_bounds
  have hnb : IScalarTy.I64.numBits = 64 := rfl
  simp only [hnb]
  have hb : decide (-2 ^ (64 - 1) ≤ z ∧ z < 2 ^ (64 - 1)) = true := by
    norm_num
    omega
  simp only [hb, dif_pos]
  refine ⟨IScalar.ofIntCore z (by norm_num; omega), rfl, ?_⟩
  simp only [IScalar.val, IScalar.ofIntCore, BitVec.toInt]
  simp only [hnb]
  have hz63 : z < 2 ^ 63 := h.2
  -- name the bit-vector value
  simp only [BitVec.toNat_ofFin]
  -- now goal uses (z % 2^64).toNat directly
  have hlt : (z % 2 ^ 64).toNat < 2 ^ 64 := by omega
  rcases le_or_gt 0 z with hz0 | hz0
  · -- z ≥ 0
    have hmod : (z % 2 ^ 64).toNat = z.toNat := by omega
    have hcond : 2 * (z % 2 ^ 64).toNat < 2 ^ 64 := by rw [hmod]; omega
    rw [if_pos hcond, hmod]
    omega
  · -- z < 0
    have hmod : (z % 2 ^ 64).toNat = (z + 2 ^ 64).toNat := by omega
    have hge : (2:ℤ) * (z % 2 ^ 64).toNat ≥ 2 ^ 64 := by
      rw [hmod]
      have hb1 : (2:ℤ) ^ 63 ≤ (z + 2 ^ 64) := by omega
      have hb2 : (0:ℤ) ≤ z + 2 ^ 64 := by omega
      have : ((z + 2 ^ 64).toNat : ℤ) = z + 2 ^ 64 := by omega
      nlinarith [this, hb1]
    rw [if_neg (by push_cast; omega)]
    have heq : ((z + 2 ^ 64).toNat : ℤ) - 2 ^ 64 = z := by omega
    rw [hmod]
    push_cast
    omega

/-- Reduction of monadic addition on `I64` when the sum is in range. -/
theorem i64_add_ok (x y : Std.I64)
    (h : -2 ^ 63 ≤ (↑x : ℤ) + ↑y ∧ (↑x : ℤ) + ↑y < 2 ^ 63) :
    ∃ w : Std.I64, (x + y : Result Std.I64) = ok w ∧ w.val = (↑x : ℤ) + ↑y := by
  have := i64_tryMk_ok ((↑x : ℤ) + ↑y) h
  obtain ⟨w, hw, hwv⟩ := this
  refine ⟨w, ?_, hwv⟩
  show IScalar.tryMk IScalarTy.I64 ((↑x : ℤ) + ↑y) = ok w
  exact hw

/-- Reduction of monadic subtraction on `I64` when the difference is in range. -/
theorem i64_sub_ok (x y : Std.I64)
    (h : -2 ^ 63 ≤ (↑x : ℤ) - ↑y ∧ (↑x : ℤ) - ↑y < 2 ^ 63) :
    ∃ w : Std.I64, (x - y : Result Std.I64) = ok w ∧ w.val = (↑x : ℤ) - ↑y := by
  have := i64_tryMk_ok ((↑x : ℤ) - ↑y) h
  obtain ⟨w, hw, hwv⟩ := this
  refine ⟨w, ?_, hwv⟩
  show IScalar.tryMk IScalarTy.I64 ((↑x : ℤ) - ↑y) = ok w
  exact hw

/-- Reduction of `abs_i64` on a nonnegative input. -/
theorem abs_i64_of_nonneg (x : Std.I64) (h : 0 ≤ (↑x : ℤ)) :
    (abs_i64 x : Result Std.I64) = ok x := by
  unfold abs_i64
  rw [if_neg]
  simpa using h

/-- Reduction of `abs_i64` on a negative input. -/
theorem abs_i64_of_neg (x : Std.I64) (h : (↑x : ℤ) < 0) :
    (abs_i64 x : Result Std.I64) = (0#i64 - x) := by
  unfold abs_i64
  rw [if_pos]
  simpa using h

/-- `abs_i64` always succeeds and its result has absolute-value magnitude. -/
theorem abs_i64_val (x : Std.I64) (hlb : -(2:ℤ) ^ 63 + 1 ≤ (x.val : ℤ))
    (hub : (x.val : ℤ) < 2 ^ 63) :
    ∃ w : Std.I64, abs_i64 x = ok w ∧ w.val = |(x.val : ℤ)| := by
  rcases le_or_gt 0 (x.val : ℤ) with h | h
  · refine ⟨x, abs_i64_of_nonneg x h, ?_⟩
    rw [abs_of_nonneg h]
  · -- abs_i64 x = 0#i64 - x (monadic sub); compute via sub_ok
    have hneg : abs_i64 x = (0#i64 - x) := abs_i64_of_neg x h
    have hb : -2 ^ 63 ≤ (0 : ℤ) - (x.val : ℤ) ∧ (0 : ℤ) - (x.val : ℤ) < 2 ^ 63 := by
      refine ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hzv⟩ := i64_sub_ok (0#i64) x hb
    refine ⟨z, ?_, ?_⟩
    · rw [hneg, hz]
    · rw [hzv]
      rw [abs_of_neg h]
      have h0 : ((0#i64 : Std.I64).val : ℤ) = 0 := by simp
      push_cast [h0]
      ring

theorem u32_numBits : U32.numBits = 32 := by norm_num [U32.numBits]

theorem u32_max_eq : U32.max = 2 ^ U32.numBits - 1 := by norm_num [U32.max]

theorem small_le_u32max (n : ℕ) (hn : n < 2 ^ 32) : n ≤ U32.max := by
  rw [u32_max_eq, u32_numBits] at *
  omega

theorem usize_numBits_eq : Usize.numBits = System.Platform.numBits := by
  norm_num [Usize.numBits]

theorem small_le_usizemax (n : ℕ) (hn : n < 2 ^ 32) : n ≤ Usize.max := by
  have h : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    norm_num [Usize.max, Usize.numBits]
  have hb : (32 : ℕ) ≤ System.Platform.numBits := System.Platform.le_numBits
  have : (2:ℕ)^32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hb
  omega

theorem vec_concat_length (v : alloc.vec.Vec Std.I64) (x : Std.I64) :
    (v.val.concat x).length = v.val.length + 1 := by
  simp

theorem vec_push_ok (v : alloc.vec.Vec Std.I64) (x : Std.I64)
    (h : v.val.length + 1 ≤ U32.max) (h2 : v.val.length + 1 ≤ Usize.max) :
    v.push x = ok (alloc.vec.Vec.from (v.val.concat x) (by
      rw [vec_concat_length]; exact h2)) := by
  unfold alloc.vec.Vec.push
  rw [dif_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl h)]

/-- Two consecutive `push`es collapse to a single `from` on a two-element list
    (as seen inside the `dfs` Result do-block). -/
theorem vec_push_push_ok (x y : Std.I64)
    (h : ([x, y].length : ℕ) ≤ Usize.max) :
    (do let v ← (alloc.vec.Vec.new Std.I64).push x; v.push y :
        Result (alloc.vec.Vec Std.I64)) =
      ok (alloc.vec.Vec.from [x, y] h) := by
  rw [vec_push_ok (alloc.vec.Vec.new Std.I64) x
      (small_le_u32max _ (by norm_num)) (small_le_usizemax _ (by norm_num))]
  simp only [bind_ok]
  rw [vec_push_ok (alloc.vec.Vec.from ((alloc.vec.Vec.new Std.I64).val.concat x)
        (by rw [vec_concat_length]; exact small_le_usizemax _ (by norm_num))) y
        (small_le_u32max _ (by norm_num)) (small_le_usizemax _ (by norm_num))]
  congr 1

/-! ## Monadic tree quantities (mirroring `dfs`'s computation) -/

def subM : Tree → Result Std.I64
  | Tree.Null => ok 0#i64
  | Tree.Node v l r =>
    do let a ← subM l
       let b ← subM r
       let s1 ← v + a
       let s2 ← s1 + b
       ok s2

def totalM : Tree → Result Std.I64
  | Tree.Null => ok 0#i64
  | Tree.Node v l r =>
    do let a ← subM l
       let b ← subM r
       let i ← a - b
       let diff ← abs_i64 i
       let tl ← totalM l
       let tr ← totalM r
       let t1 ← diff + tl
       let t2 ← t1 + tr
       ok t2

/-! ## Integer semantics and range bounds -/

/-- Integer subtree sum (mirrors `subM`). -/
def subV : Tree → ℤ
  | Tree.Null => 0
  | Tree.Node v l r => (v : ℤ) + subV l + subV r

/-- Integer total tilt (mirrors `totalM`). -/
def totalV : Tree → ℤ
  | Tree.Null => 0
  | Tree.Node v l r =>
      |subV l - subV r| + totalV l + totalV r

/-- Number of nodes (mirrors `node_count`). -/
def cnt : Tree → ℕ
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + cnt l + cnt r

/-- All node values of `t` lie in `[-1000, 1000]`. -/
def ValBound : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r => (-1000 ≤ (v : ℤ) ∧ (v : ℤ) ≤ 1000) ∧ ValBound l ∧ ValBound r

/-- Subtree sum bound: `|subV t| ≤ 1000 * cnt t`. -/
theorem abs_subV_le (t : Tree) (hb : ValBound t) :
    |(subV t : ℤ)| ≤ 1000 * (cnt t : ℤ) := by
  induction t with
  | Null => simp [subV]
  | Node v l r ihl ihr =>
    obtain ⟨hv, hbl, hbr⟩ := hb
    simp only [subV, cnt] at *
    have hvl := ihl hbl
    have hvr := ihr hbr
    have hv1 : |(v : ℤ)| ≤ 1000 := by rw [abs_le]; exact hv
    -- |v + sl + sr| ≤ |v| + |sl| + |sr| ≤ 1000 + 1000*cl + 1000*cr = 1000*(1+cl+cr)
    calc |(v : ℤ) + subV l + subV r|
        ≤ |(v : ℤ)| + |subV l| + |subV r| := abs_add_three _ _ _
      _ ≤ 1000 + 1000 * (cnt l : ℤ) + 1000 * (cnt r : ℤ) := by linarith
      _ = 1000 * (1 + cnt l + cnt r) := by ring

/-- Total tilt bound: `|totalV t| ≤ 1000 * (cnt t)^2`. -/
theorem abs_totalV_le (t : Tree) (hb : ValBound t) :
    |(totalV t : ℤ)| ≤ 1000 * ((cnt t : ℤ))^2 := by
  induction t with
  | Null => simp [totalV]
  | Node v l r ihl ihr =>
    obtain ⟨hv, hbl, hbr⟩ := hb
    have hsl := abs_subV_le l hbl
    have hsr := abs_subV_le r hbr
    have htl := ihl hbl
    have htr := ihr hbr
    simp only [totalV]
    -- cnt = 1 + cl + cr
    have hcnt : (cnt (Tree.Node v l r) : ℤ) = 1 + cnt l + cnt r := by
      simp only [cnt]; push_cast; ring
    -- bound the outer abs by triangle inequality on three terms
    have htri : |(|subV l - subV r| + totalV l + totalV r)|
        ≤ |(|subV l - subV r|)| + |totalV l| + |totalV r| := abs_add_three _ _ _
    have htilt : |(|subV l - subV r|)| = |subV l - subV r| := by
      rw [abs_of_nonneg (abs_nonneg _)]
    have hsub : |subV l - subV r| ≤ |subV l| + |subV r| := abs_sub _ _
    have hl0 : (0:ℤ) ≤ cnt l := by positivity
    have hr0 : (0:ℤ) ≤ cnt r := by positivity
    have hquad : (|subV l| + |subV r|) + |totalV l| + |totalV r|
        ≤ 1000 * ((1 + cnt l + cnt r : ℤ))^2 := by
      nlinarith [hsl, hsr, htl, htr, hl0, hr0, sq_nonneg ((cnt l : ℤ) - (cnt r : ℤ))]
    calc |(|subV l - subV r| + totalV l + totalV r)|
        ≤ |(|subV l - subV r|)| + |totalV l| + |totalV r| := htri
      _ = |subV l - subV r| + |totalV l| + |totalV r| := by rw [htilt]
      _ ≤ (|subV l| + |subV r|) + |totalV l| + |totalV r| := by linarith
      _ ≤ 1000 * ((1 + cnt l + cnt r : ℤ))^2 := hquad
      _ = 1000 * ((cnt (Tree.Node v l r) : ℤ))^2 := by rw [hcnt]

/-- `subM` evaluates to the integer subtree sum, when values are bounded and
    the tree is small enough. -/
theorem subM_val (t : Tree) (hb : ValBound t) (hn : cnt t ≤ 10000) :
    ∃ w : Std.I64, subM t = ok w ∧ w.val = subV t := by
  induction t with
  | Null => exact ⟨0#i64, rfl, by simp [subV]⟩
  | Node v l r ihl ihr =>
    obtain ⟨hv, hbl, hbr⟩ := hb
    have hcl : cnt l ≤ 10000 := by
      have : cnt (Tree.Node v l r) = 1 + cnt l + cnt r := rfl
      omega
    have hcr : cnt r ≤ 10000 := by
      have : cnt (Tree.Node v l r) = 1 + cnt l + cnt r := rfl
      omega
    obtain ⟨aL, haL, haLv⟩ := ihl hbl hcl
    obtain ⟨bR, hbR, hbRv⟩ := ihr hbr hcr
    -- subM l = ok aL, subM r = ok bR
    have hsl : |(subV l : ℤ)| ≤ 1000 * (cnt l : ℤ) := abs_subV_le l hbl
    have hsr : |(subV r : ℤ)| ≤ 1000 * (cnt r : ℤ) := abs_subV_le r hbr
    have hv1 : |(v : ℤ)| ≤ 1000 := by rw [abs_le]; exact hv
    have hcl10 : (cnt l : ℤ) ≤ 10000 := by exact_mod_cast hcl
    have hcr10 : (cnt r : ℤ) ≤ 10000 := by exact_mod_cast hcr
    have hsubM : subM (Tree.Node v l r) =
        (do let a ← subM l; let b ← subM r; let s1 ← v + a; let s2 ← s1 + b; ok s2) := by
      rfl
    rw [hsubM, haL, hbR]
    simp only [bind_ok]
    -- s1 = v + aL, tryMk (v.val + subV l)
    have hs1_in : -2 ^ 63 ≤ (v.val : ℤ) + (aL.val : ℤ) ∧ (v.val : ℤ) + (aL.val : ℤ) < 2 ^ 63 := by
      rw [haLv]; rw [abs_le] at hsl hv1; omega
    obtain ⟨w1, hw1, hw1v⟩ := i64_add_ok v aL hs1_in
    rw [hw1]
    simp only [bind_ok]
    -- s2 = w1 + bR, tryMk (w1.val + subV r)
    have hs2_in : -2 ^ 63 ≤ (w1.val : ℤ) + (bR.val : ℤ) ∧ (w1.val : ℤ) + (bR.val : ℤ) < 2 ^ 63 := by
      rw [hw1v, hbRv, haLv]; rw [abs_le] at hsl hsr hv1; omega
    obtain ⟨w, hw, hwv⟩ := i64_add_ok w1 bR hs2_in
    refine ⟨w, ?_, ?_⟩
    · rw [hw]; simp only [bind_ok]
    · rw [hwv, hw1v, hbRv, haLv]
      simp only [subV]

/-- `totalM` evaluates to the integer total tilt, when values are bounded and
    the tree is small enough. -/
theorem totalM_val (t : Tree) (hb : ValBound t) (hn : cnt t ≤ 10000) :
    ∃ w : Std.I64, totalM t = ok w ∧ w.val = totalV t := by
  induction t with
  | Null => exact ⟨0#i64, rfl, by simp [totalV]⟩
  | Node v l r ihl ihr =>
    obtain ⟨hv, hbl, hbr⟩ := hb
    have hcl : cnt l ≤ 10000 := by
      have : cnt (Tree.Node v l r) = 1 + cnt l + cnt r := rfl
      omega
    have hcr : cnt r ≤ 10000 := by
      have : cnt (Tree.Node v l r) = 1 + cnt l + cnt r := rfl
      omega
    obtain ⟨aL, haL, haLv⟩ := ihl hbl hcl
    obtain ⟨bR, hbR, hbRv⟩ := ihr hbr hcr
    -- subM reductions
    obtain ⟨saL, hsaL, hsaLv⟩ := subM_val l hbl hcl
    obtain ⟨sbR, hsbR, hsbRv⟩ := subM_val r hbr hcr
    have hsl : |(subV l : ℤ)| ≤ 1000 * (cnt l : ℤ) := abs_subV_le l hbl
    have hsr : |(subV r : ℤ)| ≤ 1000 * (cnt r : ℤ) := abs_subV_le r hbr
    have hv1 : |(v : ℤ)| ≤ 1000 := by rw [abs_le]; exact hv
    have hcl10 : (cnt l : ℤ) ≤ 10000 := by exact_mod_cast hcl
    have hcr10 : (cnt r : ℤ) ≤ 10000 := by exact_mod_cast hcr
    -- totalM reductions for tl, tr
    have htlb : -1000 * ((cnt l : ℤ))^2 ≤ totalV l := by
      have := abs_totalV_le l hbl; rw [abs_le] at this; linarith
    have htub : totalV l ≤ 1000 * ((cnt l : ℤ))^2 := by
      have := abs_totalV_le l hbl; rw [abs_le] at this; linarith
    have htlb2 : -1000 * ((cnt r : ℤ))^2 ≤ totalV r := by
      have := abs_totalV_le r hbr; rw [abs_le] at this; linarith
    have htub2 : totalV r ≤ 1000 * ((cnt r : ℤ))^2 := by
      have := abs_totalV_le r hbr; rw [abs_le] at this; linarith
    have htotM : totalM (Tree.Node v l r) =
        (do let a ← subM l; let b ← subM r; let i ← a - b;
            let diff ← abs_i64 i; let tl ← totalM l; let tr ← totalM r;
            let t1 ← diff + tl; let t2 ← t1 + tr; ok t2) := rfl
    rw [htotM, hsaL, hsbR, haL, hbR]
    simp only [bind_ok]
    -- i = saL - sbR, in range
    have hi_in : -2 ^ 63 ≤ (saL.val : ℤ) - (sbR.val : ℤ) ∧ (saL.val : ℤ) - (sbR.val : ℤ) < 2 ^ 63 := by
      rw [hsaLv, hsbRv]; rw [abs_le] at hsl hsr; omega
    obtain ⟨i, hi, hiv⟩ := i64_sub_ok saL sbR hi_in
    rw [hi]
    simp only [bind_ok]
    -- diff = |i.val|, need abs_i64_val
    have hiv_lb : -(2:ℤ) ^ 63 + 1 ≤ (i.val : ℤ) := by
      rw [hiv]; rw [abs_le] at hsl hsr; omega
    have hiv_ub : (i.val : ℤ) < 2 ^ 63 := by
      rw [hiv]; rw [abs_le] at hsl hsr; omega
    obtain ⟨diff, hdiff, hdiffv⟩ := abs_i64_val i hiv_lb hiv_ub
    rw [hdiff]
    simp only [bind_ok]
    -- diff.val = |subV l - subV r|
    have hdiffval : diff.val = |subV l - subV r| := by rw [hdiffv, hiv, hsaLv, hsbRv]
    have habs : |(subV l : ℤ) - subV r| ≤ 1000 * (cnt l : ℤ) + 1000 * (cnt r : ℤ) := by
      have := abs_sub (subV l) (subV r)
      linarith [hsl, hsr]
    have h63 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
    have hclsq : (cnt l : ℤ)^2 ≤ 10000 * (cnt l : ℤ) := by nlinarith [hcl10, (by positivity : (0:ℤ) ≤ (cnt l : ℤ))]
    have hcrsq : (cnt r : ℤ)^2 ≤ 10000 * (cnt r : ℤ) := by nlinarith [hcr10, (by positivity : (0:ℤ) ≤ (cnt r : ℤ))]
    -- t1 = diff + aL, in range
    have ht1_in : -2 ^ 63 ≤ (diff.val : ℤ) + (aL.val : ℤ) ∧ (diff.val : ℤ) + (aL.val : ℤ) < 2 ^ 63 := by
      rw [hdiffval, haLv, h63]
      constructor <;> nlinarith [habs, htlb, htub, hclsq, hcrsq, hcl10, hcr10,
        (abs_nonneg (subV l - subV r))]
    obtain ⟨t1, ht1, ht1v⟩ := i64_add_ok diff aL ht1_in
    rw [ht1]
    simp only [bind_ok]
    -- t2 = t1 + bR, in range
    have ht2_in : -2 ^ 63 ≤ (t1.val : ℤ) + (bR.val : ℤ) ∧ (t1.val : ℤ) + (bR.val : ℤ) < 2 ^ 63 := by
      rw [ht1v, hdiffval, haLv, hbRv, h63]
      constructor <;> nlinarith [habs, htlb, htub, htlb2, htub2, hclsq, hcrsq, hcl10, hcr10,
        (abs_nonneg (subV l - subV r))]
    obtain ⟨w, hw, hwv⟩ := i64_add_ok t1 bR ht2_in
    refine ⟨w, ?_, ?_⟩
    · rw [hw]; simp only [bind_ok]
    · rw [hwv, ht1v, hdiffval, haLv, hbRv]
      simp only [totalV]

theorem dfs_eq (t : Tree) (hb : ValBound t) (hn : cnt t ≤ 10000) :
    ∃ (a b : Std.I64) (h : [a, b].length ≤ Usize.max),
      dfs t = ok (alloc.vec.Vec.from [a, b] h) ∧ totalM t = ok a ∧ subM t = ok b := by
  induction t with
  | Null =>
    refine ⟨0#i64, 0#i64, small_le_usizemax _ (by norm_num), ?_, rfl, rfl⟩
    rw [dfs.eq_def]
    rw [vec_push_ok (alloc.vec.Vec.new Std.I64) (0#i64)
        (small_le_u32max _ (by norm_num)) (small_le_usizemax _ (by norm_num))]
    simp only [bind_ok]
    rw [vec_push_ok _ (0#i64)
        (small_le_u32max _ (by simp)) (small_le_usizemax _ (by simp))]
    rfl
  | Node value L R ihl ihr =>
    obtain ⟨hv, hbl, hbr⟩ := hb
    have hcl : cnt L ≤ 10000 := by
      have : cnt (Tree.Node value L R) = 1 + cnt L + cnt R := rfl
      omega
    have hcr : cnt R ≤ 10000 := by
      have : cnt (Tree.Node value L R) = 1 + cnt L + cnt R := rfl
      omega
    obtain ⟨aL, bL, hl, hleq, htL, hsL⟩ := ihl hbl hcl
    obtain ⟨aR, bR, hr, hreq, htR, hsR⟩ := ihr hbr hcr
    rw [dfs.eq_def]
    dsimp only
    rw [hleq, hreq]
    simp only [bind_ok]
    have hi0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        (alloc.vec.Vec.from [aL, bL] hl) 0#usize = ok aL := rfl
    have hi1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        (alloc.vec.Vec.from [aL, bL] hl) 1#usize = ok bL := rfl
    have hi0R : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        (alloc.vec.Vec.from [aR, bR] hr) 0#usize = ok aR := rfl
    have hi1R : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        (alloc.vec.Vec.from [aR, bR] hr) 1#usize = ok bR := rfl
    rw [hi0, hi1, hi0R, hi1R]
    simp only [bind_ok]
    -- value facts for the witnesses
    have hblv : (bL.val : ℤ) = subV L := by
      obtain ⟨w, hw, hwv⟩ := subM_val L hbl hcl
      have hbw : bL = w := by
        have hh : (ok bL : Result Std.I64) = ok w := by rw [← hsL, hw]
        simpa using hh
      rw [hbw, hwv]
    have hbrv : (bR.val : ℤ) = subV R := by
      obtain ⟨w, hw, hwv⟩ := subM_val R hbr hcr
      have hbw : bR = w := by
        have hh : (ok bR : Result Std.I64) = ok w := by rw [← hsR, hw]
        simpa using hh
      rw [hbw, hwv]
    have halv : (aL.val : ℤ) = totalV L := by
      obtain ⟨w, hw, hwv⟩ := totalM_val L hbl hcl
      have haw : aL = w := by
        have hh : (ok aL : Result Std.I64) = ok w := by rw [← htL, hw]
        simpa using hh
      rw [haw, hwv]
    have harv : (aR.val : ℤ) = totalV R := by
      obtain ⟨w, hw, hwv⟩ := totalM_val R hbr hcr
      have haw : aR = w := by
        have hh : (ok aR : Result Std.I64) = ok w := by rw [← htR, hw]
        simpa using hh
      rw [haw, hwv]
    -- bounds on bL - bR for abs_i64
    have hsl : |(subV L : ℤ)| ≤ 1000 * (cnt L : ℤ) := abs_subV_le L hbl
    have hsr : |(subV R : ℤ)| ≤ 1000 * (cnt R : ℤ) := abs_subV_le R hbr
    have hcl10 : (cnt L : ℤ) ≤ 10000 := by exact_mod_cast hcl
    have hcr10 : (cnt R : ℤ) ≤ 10000 := by exact_mod_cast hcr
    have hv1 : |(value.val : ℤ)| ≤ 1000 := by rw [abs_le]; exact hv
    have h63 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
    have hclsq : (cnt L : ℤ)^2 ≤ 10000 * (cnt L : ℤ) := by
      nlinarith [hcl10, (by positivity : (0:ℤ) ≤ (cnt L : ℤ))]
    have hcrsq : (cnt R : ℤ)^2 ≤ 10000 * (cnt R : ℤ) := by
      nlinarith [hcr10, (by positivity : (0:ℤ) ≤ (cnt R : ℤ))]
    -- i = bL - bR in range
    have hi_in : -2 ^ 63 ≤ (bL.val : ℤ) - (bR.val : ℤ) ∧ (bL.val : ℤ) - (bR.val : ℤ) < 2 ^ 63 := by
      rw [hblv, hbrv]; rw [abs_le] at hsl hsr; omega
    obtain ⟨i, hi, hiv⟩ := i64_sub_ok bL bR hi_in
    rw [hi]
    simp only [bind_ok]
    -- diff = |i.val|, in safe range
    have hiv_lb : -(2:ℤ) ^ 63 + 1 ≤ (i.val : ℤ) := by
      rw [hiv, hblv, hbrv]; rw [abs_le] at hsl hsr; omega
    have hiv_ub : (i.val : ℤ) < 2 ^ 63 := by
      rw [hiv, hblv, hbrv]; rw [abs_le] at hsl hsr; omega
    obtain ⟨diff, hdiff, hdiffv⟩ := abs_i64_val i hiv_lb hiv_ub
    rw [hdiff]
    simp only [bind_ok]
    have hdiffval : diff.val = |subV L - subV R| := by rw [hdiffv, hiv, hblv, hbrv]
    have habs : |(subV L : ℤ) - subV R| ≤ 1000 * (cnt L : ℤ) + 1000 * (cnt R : ℤ) := by
      have := abs_sub (subV L) (subV R)
      linarith [hsl, hsr]
    have htlb : -1000 * ((cnt L : ℤ))^2 ≤ totalV L := by
      have := abs_totalV_le L hbl; rw [abs_le] at this; linarith
    have htub : totalV L ≤ 1000 * ((cnt L : ℤ))^2 := by
      have := abs_totalV_le L hbl; rw [abs_le] at this; linarith
    have htlb2 : -1000 * ((cnt R : ℤ))^2 ≤ totalV R := by
      have := abs_totalV_le R hbr; rw [abs_le] at this; linarith
    have htub2 : totalV R ≤ 1000 * ((cnt R : ℤ))^2 := by
      have := abs_totalV_le R hbr; rw [abs_le] at this; linarith
    -- concrete quadratic bounds
    have hLsq : (cnt L : ℤ)^2 ≤ 100000000 := by
      have h0 : (0:ℤ) ≤ (cnt L : ℤ) := by positivity
      nlinarith [hcl10, h0]
    have hRsq : (cnt R : ℤ)^2 ≤ 100000000 := by
      have h0 : (0:ℤ) ≤ (cnt R : ℤ) := by positivity
      nlinarith [hcr10, h0]
    have hLtot : -100000000000 ≤ totalV L := by linarith [htub, htlb, hLsq]
    have hLtot2 : totalV L ≤ 100000000000 := by linarith [htub, hLsq]
    have hRtot : -100000000000 ≤ totalV R := by linarith [htub2, htlb2, hRsq]
    have hRtot2 : totalV R ≤ 100000000000 := by linarith [htub2, hRsq]
    have habslim : |(subV L : ℤ) - subV R| ≤ 20000000 := by
      have hL0 : (0:ℤ) ≤ (cnt L : ℤ) := by positivity
      have hR0 : (0:ℤ) ≤ (cnt R : ℤ) := by positivity
      linarith [habs, hcl10, hcr10]
    -- t1 = diff + aL ; t2 = t1 + aR (= i2)
    have ht1_in : -(2:ℤ) ^ 63 ≤ (diff.val : ℤ) + (aL.val : ℤ) ∧ (diff.val : ℤ) + (aL.val : ℤ) < 2 ^ 63 := by
      rw [hdiffval, halv, h63]
      have h0 : (0:ℤ) ≤ |subV L - subV R| := abs_nonneg _
      constructor <;> linarith [habslim, hLtot, hLtot2, h0]
    obtain ⟨t1, ht1, ht1v⟩ := i64_add_ok diff aL ht1_in
    rw [ht1]
    simp only [bind_ok]
    have ht2_in : -(2:ℤ) ^ 63 ≤ (t1.val : ℤ) + (aR.val : ℤ) ∧ (t1.val : ℤ) + (aR.val : ℤ) < 2 ^ 63 := by
      rw [ht1v, hdiffval, halv, harv, h63]
      have h0 : (0:ℤ) ≤ |subV L - subV R| := abs_nonneg _
      constructor <;> linarith [habslim, hLtot, hLtot2, hRtot, hRtot2, h0]
    obtain ⟨i2, hi2, hi2v⟩ := i64_add_ok t1 aR ht2_in
    rw [hi2]
    simp only [bind_ok]
    -- i3 = value + bL ; i4 = i3 + bR
    have hsvL : |(subV L : ℤ)| ≤ 10000000 := by
      have hL0 : (0:ℤ) ≤ (cnt L : ℤ) := by positivity
      linarith [hsl, hcl10]
    have hsvR : |(subV R : ℤ)| ≤ 10000000 := by
      have hR0 : (0:ℤ) ≤ (cnt R : ℤ) := by positivity
      linarith [hsr, hcr10]
    have hi3_in : -2 ^ 63 ≤ (value.val : ℤ) + (bL.val : ℤ) ∧ (value.val : ℤ) + (bL.val : ℤ) < 2 ^ 63 := by
      rw [hblv, h63]
      have hv0 := abs_le.mp hv1
      have hl0 := abs_le.mp hsvL
      constructor <;> linarith [hv0.1, hv0.2, hl0.1, hl0.2]
    obtain ⟨i3, hi3, hi3v⟩ := i64_add_ok value bL hi3_in
    rw [hi3]
    simp only [bind_ok]
    have hi4_in : -2 ^ 63 ≤ (i3.val : ℤ) + (bR.val : ℤ) ∧ (i3.val : ℤ) + (bR.val : ℤ) < 2 ^ 63 := by
      rw [hi3v, hblv, hbrv, h63]
      have hv0 := abs_le.mp hv1
      have hl0 := abs_le.mp hsvL
      have hr0 := abs_le.mp hsvR
      constructor <;> linarith [hv0.1, hv0.2, hl0.1, hl0.2, hr0.1, hr0.2]
    obtain ⟨i4, hi4, hi4v⟩ := i64_add_ok i3 bR hi4_in
    rw [hi4]
    simp only [bind_ok]
    -- now goal: push i2 then push i4 on new vec ; reduce
    refine ⟨i2, i4, ?_, ?_, ?_, ?_⟩
    · show ([i2, i4].length : ℕ) ≤ Usize.max
      exact small_le_usizemax _ (by norm_num)
    · -- dfs (Node) = ok (from [i2, i4])
      exact vec_push_push_ok i2 i4 (small_le_usizemax _ (by norm_num))
    · -- totalM (Node) = ok i2
      have htotM : totalM (Tree.Node value L R) =
          (do let a ← subM L; let b ← subM R; let i ← a - b;
              let diff ← abs_i64 i; let tl ← totalM L; let tr ← totalM R;
              let t1 ← diff + tl; let t2 ← t1 + tr; ok t2) := rfl
      rw [htotM, hsL, hsR, htL, htR]
      simp only [bind_ok, hi, hdiff, ht1, hi2]
    · -- subM (Node) = ok i4
      have hsubLM : subM (Tree.Node value L R) =
          (do let a ← subM L; let b ← subM R; let s1 ← value + a; let s2 ← s1 + b; ok s2) := rfl
      rw [hsubLM, hsL, hsR]
      simp only [bind_ok, hi3, hi4]

end Aegis.FindTilt

end -- Aegis.FindTilt.Code.Helpers

namespace AegisSpec.FindTilt
open _root_.Aegis.FindTilt

  /-- `subtree_sum` agrees with the integer semantics `Dev.subV`. -/
  theorem subtree_sum_eq_subV (t : Tree) : subtree_sum t = Aegis.FindTilt.subV t := by
    induction t with
    | Null => simp [subtree_sum, Aegis.FindTilt.subV]
    | Node v l r ihl ihr => simp [subtree_sum, Aegis.FindTilt.subV, ihl, ihr]

  /-- `node_count` agrees with the node counter `Dev.cnt`. -/
  theorem node_count_eq_cnt (t : Tree) : node_count t = Aegis.FindTilt.cnt t := by
    induction t with
    | Null => simp [node_count, Aegis.FindTilt.cnt]
    | Node v l r ihl ihr => simp [node_count, Aegis.FindTilt.cnt, ihl, ihr]

  /-- `values_bounded` implies the bounded-value predicate `Dev.ValBound`. -/
  theorem values_bounded_to_ValBound (t : Tree) (hb : values_bounded t) :
      Aegis.FindTilt.ValBound t := by
    induction t with
    | Null => trivial
    | Node v l r ihl ihr =>
      have hv := hb
      simp only [values_bounded, ForallNodes] at hv
      refine ⟨⟨hv.1.1, hv.1.2⟩, ihl hv.2.1, ihr hv.2.2⟩

  /-- For a nonnegative tree, the integer subtree sum is nonnegative. -/
  theorem subV_nonneg (t : Tree) (hn : values_nonneg t) : 0 ≤ Aegis.FindTilt.subV t := by
    induction t with
    | Null => simp [Aegis.FindTilt.subV]
    | Node v l r ihl ihr =>
      have hv := hn
      simp only [values_nonneg, ForallNodes] at hv
      have hl := ihl hv.2.1
      have hr := ihr hv.2.2
      simp only [Aegis.FindTilt.subV]
      have : (0:ℤ) ≤ (v.val : ℤ) := hv.1
      linarith

  /-- Lemma A: shifting the depth argument up by one adds the full subtree sum. -/
  theorem value_depth_sum_from_succ (t : Tree) (d : Int) :
      value_depth_sum_from (d + 1) t = value_depth_sum_from d t + subtree_sum t := by
    induction t generalizing d with
    | Null => simp [value_depth_sum_from, subtree_sum]
    | Node v l r ihl ihr =>
      simp only [value_depth_sum_from, subtree_sum]
      have e1 := ihl (d + 1)
      have e2 := ihr (d + 1)
      rw [show value_depth_sum_from (d + 1 + 1) l = value_depth_sum_from (d + 1) l + subtree_sum l from e1]
      rw [show value_depth_sum_from (d + 1 + 1) r = value_depth_sum_from (d + 1) r + subtree_sum r from e2]
      ring

  /-- Lemma B: for an at-most-one-child nonnegative tree, the total tilt equals the
    depth-weighted value sum. -/
  theorem totalV_eq_value_depth_sum (t : Tree) (hamc : at_most_one_child t)
      (hnn : values_nonneg t) :
      Aegis.FindTilt.totalV t = value_depth_sum t := by
    induction t with
    | Null => simp [Aegis.FindTilt.totalV, value_depth_sum, value_depth_sum_from]
    | Node v l r ihl ihr =>
      obtain ⟨hchild, halc, hnlc⟩ := hamc
      have hnnl : values_nonneg l := by
        simp only [values_nonneg, ForallNodes] at hnn ⊢; exact hnn.2.1
      have hnnr : values_nonneg r := by
        simp only [values_nonneg, ForallNodes] at hnn ⊢; exact hnn.2.2
      have htv : Aegis.FindTilt.totalV (Tree.Node v l r)
          = |Aegis.FindTilt.subV l - Aegis.FindTilt.subV r|
            + Aegis.FindTilt.totalV l + Aegis.FindTilt.totalV r := rfl
      have hsub : subtree_sum (Tree.Node v l r)
          = v.val + subtree_sum l + subtree_sum r := rfl
      have hvds : value_depth_sum (Tree.Node v l r)
          = v.val * 0 + value_depth_sum_from 1 l + value_depth_sum_from 1 r := rfl
      rcases hchild with hl | hr
      · -- l = Null, right child r only
        subst hl
        have h1 : value_depth_sum_from 1 r = value_depth_sum_from 0 r + subtree_sum r :=
          value_depth_sum_from_succ r 0
        have h2 : value_depth_sum_from 1 Tree.Null = value_depth_sum_from 0 Tree.Null
            + subtree_sum Tree.Null := value_depth_sum_from_succ Tree.Null 0
        have ihrIH := ihr hnlc hnnr
        simp only [value_depth_sum] at ihrIH
        have hsn : subtree_sum Tree.Null = 0 := rfl
        have hv0 : value_depth_sum_from 0 Tree.Null = 0 := rfl
        have htnn : 0 ≤ Aegis.FindTilt.subV r := subV_nonneg r hnnr
        have hr0 : Aegis.FindTilt.subV Tree.Null = (0:ℤ) := rfl
        have hsr : subtree_sum r = Aegis.FindTilt.subV r := subtree_sum_eq_subV r
        rw [htv, hvds, h1, h2, hsn, hv0, hr0,
          abs_of_nonpos (by simp [hr0]; linarith),
          show Aegis.FindTilt.totalV Tree.Null = (0:ℤ) from rfl,
          ihrIH, hsr]
        ring
      · -- r = Null, left child l only
        subst hr
        have h1 : value_depth_sum_from 1 l = value_depth_sum_from 0 l + subtree_sum l :=
          value_depth_sum_from_succ l 0
        have h2 : value_depth_sum_from 1 Tree.Null = value_depth_sum_from 0 Tree.Null
            + subtree_sum Tree.Null := value_depth_sum_from_succ Tree.Null 0
        have ihlIH := ihl halc hnnl
        simp only [value_depth_sum] at ihlIH
        have hsn : subtree_sum Tree.Null = 0 := rfl
        have hv0 : value_depth_sum_from 0 Tree.Null = 0 := rfl
        have htnn : 0 ≤ Aegis.FindTilt.subV l := subV_nonneg l hnnl
        have hl0 : Aegis.FindTilt.subV Tree.Null = (0:ℤ) := rfl
        have hsl : subtree_sum l = Aegis.FindTilt.subV l := subtree_sum_eq_subV l
        rw [htv, hvds, h1, h2, hsn, hv0, hl0,
          abs_of_nonneg (by simp [hl0]; linarith),
          show Aegis.FindTilt.totalV Tree.Null = (0:ℤ) from rfl,
          ihlIH, hsl]
        ring

  /-- If root = Null, then find_tilt(root) returns 0. If root is nonempty, every node of root has at most one child, and every node value in root is nonnegative, then letting depth(root)=0 and depth(c)=depth(u)+1 for every child c of a node u, find_tilt(root) returns the sum over all nodes x of root of (value(x) * depth(x)).
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_14 (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000) :
      (root = Tree.Null →
          ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = 0) ∧
      (∀ (v : Std.I64) (l r : Tree), root = Tree.Node v l r → at_most_one_child root →
          values_nonneg root →
          ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = value_depth_sum root) := by
    constructor
    · -- Null case
      intro hroot
      refine ⟨0#i64, ?_, ?_⟩
      · subst hroot
        have hdf : Aegis.FindTilt.dfs Tree.Null
            = ok (alloc.vec.Vec.from [0#i64, 0#i64]
                (small_le_usizemax _ (by norm_num))) := by
          rw [dfs.eq_def]
          rw [vec_push_ok (alloc.vec.Vec.new Std.I64) (0#i64)
              (small_le_u32max _ (by norm_num)) (small_le_usizemax _ (by norm_num))]
          simp only [bind_ok]
          rw [vec_push_ok _ (0#i64)
              (small_le_u32max _ (by simp)) (small_le_usizemax _ (by simp))]
          rfl
        show find_tilt Tree.Null = ok (0#i64)
        rw [find_tilt.eq_def, hdf]
        simp only [bind_ok]
        rfl
      · rfl
    · -- Node case
      intro v l r hroot hamc hnn
      subst hroot
      have hbV : Aegis.FindTilt.ValBound (Tree.Node v l r) :=
        values_bounded_to_ValBound _ hb
      have hcnt : Aegis.FindTilt.cnt (Tree.Node v l r) ≤ 10000 := by
        rw [← node_count_eq_cnt]; exact hn
      obtain ⟨a, b, h, hdfs, htot, _hsub⟩ :=
        Aegis.FindTilt.dfs_eq (Tree.Node v l r) hbV hcnt
      obtain ⟨aw, haw, hawv⟩ := Aegis.FindTilt.totalM_val (Tree.Node v l r) hbV hcnt
      -- a = aw since totalM = ok a = ok aw
      have haeq : a = aw := by
        have hh : (ok a : Result Std.I64) = ok aw := by rw [← htot, haw]
        simpa using hh
      refine ⟨aw, ?_, ?_⟩
      · show find_tilt (Tree.Node v l r) = ok aw
        rw [find_tilt.eq_def, hdfs]
        simp only [bind_ok]
        show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
          (alloc.vec.Vec.from [a, b] h) 0#usize = ok aw
        rw [haeq]
        rfl
      · show aw.val = value_depth_sum (Tree.Node v l r)
        rw [hawv]
        exact totalV_eq_value_depth_sum (Tree.Node v l r) hamc hnn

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
