import Aegis.FindTilt.Code.Funs
import Aeneas

/-
Proof of `spec_9` (binary-tree-tilt).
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

end AegisSpec.FindTilt

section -- inlined from Aegis.FindTilt.FindTiltCorrectness

/-!
# Correctness foundations for `find_tilt`

Reusable lemmas relating the abstract machine execution of `dfs` on a tree to the
integer-valued quantities `subtree_sum` and `total_tilt`.
-/

open Aeneas Aeneas.Std Result
open _root_.Aegis.FindTilt

namespace FindTiltCorrectness

/-- The coercion of `Vec.from l h` back to a list is `l`. -/
theorem from_val {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
    (↑(alloc.vec.Vec.from l h) : List α) = l :=
  alloc.vec.Vec.from_val l h

/-- When pushing succeeds, the result vector coerces to `↑w ++ [x]`. -/
theorem push_repr {α : Type} (w : alloc.vec.Vec α) (x : α) (w' : alloc.vec.Vec α)
    (hpush : alloc.vec.Vec.push w x = ok w') :
    (↑w' : List α) = (↑w : List α) ++ [x] := by
  unfold alloc.vec.Vec.push at hpush
  simp only [] at hpush
  by_cases hc : (decide (((↑w : List α).length + 1) ≤ U32.max) ||
      decide (((↑w : List α).length + 1) ≤ Usize.max)) = true
  · rw [dif_pos hc] at hpush
    have := (Result.ok.injEq ..).mp hpush
    rw [← this, from_val, List.concat_eq_append]
  · rw [dif_neg hc] at hpush
    exact absurd hpush (by simp)

/-- If there is room, pushing succeeds. -/
theorem push_success {α : Type} (w : alloc.vec.Vec α) (x : α)
    (hlen : ((↑w : List α)).length + 1 ≤ U32.max) :
    ∃ w', alloc.vec.Vec.push w x = ok w' := by
  unfold alloc.vec.Vec.push
  have hc : (decide (((↑w : List α).length + 1) ≤ U32.max) ||
      decide (((↑w : List α).length + 1) ≤ Usize.max)) = true := by
    rw [Bool.or_eq_true]; left; rw [decide_eq_true_eq]; exact hlen
  rw [dif_pos hc]
  exact ⟨_, rfl⟩

/-- Index characterization in terms of the coercion list. -/
theorem index_eq {α : Type} (w : alloc.vec.Vec α) (i : Usize) :
    (core.slice.index.SliceIndexUsizeSlice α).index i w.slice
      = match ((↑w : List α))[(i : Nat)]? with
        | none => fail Error.arrayOutOfBounds
        | some x => ok x := by
  unfold core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
  show w.slice.index_usize i = _
  unfold Slice.index_usize
  congr 1

/-- Index at 0 of a two-element vector. -/
theorem index_zero {a b : Std.I64} (w : alloc.vec.Vec Std.I64)
    (hw : (↑w : List Std.I64) = [a, b]) :
    (core.slice.index.SliceIndexUsizeSlice Std.I64).index 0#usize w.slice = ok a := by
  rw [index_eq, hw]
  rfl

/-- Index at 1 of a two-element vector. -/
theorem index_one {a b : Std.I64} (w : alloc.vec.Vec Std.I64)
    (hw : (↑w : List Std.I64) = [a, b]) :
    (core.slice.index.SliceIndexUsizeSlice Std.I64).index 1#usize w.slice = ok b := by
  rw [index_eq, hw]
  rfl

/-- Index at 0 via `alloc.vec.Vec.index`. -/
theorem vec_index_zero {a b : Std.I64} (w : alloc.vec.Vec Std.I64)
    (hw : (↑w : List Std.I64) = [a, b]) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) w 0#usize = ok a :=
  index_zero w hw

/-- Index at 1 via `alloc.vec.Vec.index`. -/
theorem vec_index_one {a b : Std.I64} (w : alloc.vec.Vec Std.I64)
    (hw : (↑w : List Std.I64) = [a, b]) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) w 1#usize = ok b :=
  index_one w hw

/-! ### I64 arithmetic correctness foundations -/

/-- For an in-range integer, `tryMk` succeeds. -/
theorem tryMk_of_range (x : ℤ)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    IScalar.tryMk IScalarTy.I64 x = ok (IScalar.ofIntCore x h) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · unfold IScalar.check_bounds
    rw [decide_eq_true_eq]; exact h

/-- For an in-range integer, `tryMk` succeeds (restated for `Std.I64`). -/
theorem tryMk_I64_of_range {x : ℤ}
    (h : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) :
    IScalar.tryMk IScalarTy.I64 x = ok (IScalar.ofIntCore x (by simpa using h)) := by
  have := tryMk_of_range x (by simpa using h)
  simpa using this

/-- Range bound for I64 in the `numBits` form. -/
theorem i64_range_iff {x : ℤ} :
    (-2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) ↔
      (-2 ^ 63 ≤ x ∧ x < 2 ^ 63) := by
  constructor
  · intro h; simpa using h
  · intro h; simpa using h

/-- In-range addition of two core integers. -/
theorem add_core {x y : ℤ}
    (hx : -2 ^ 63 ≤ x ∧ x < 2 ^ 63)
    (hy : -2 ^ 63 ≤ y ∧ y < 2 ^ 63)
    (hxy : -2 ^ 63 ≤ x + y ∧ x + y < 2 ^ 63) :
    IScalar.ofIntCore x ((i64_range_iff).mpr hx) + IScalar.ofIntCore y ((i64_range_iff).mpr hy)
      = ok (IScalar.ofIntCore (x + y) ((i64_range_iff).mpr hxy)) := by
  show IScalar.add _ _ = _
  unfold IScalar.add
  show IScalar.tryMk IScalarTy.I64 (↑_ + ↑_) = _
  rw [IScalar.ofInt_val_eq, IScalar.ofInt_val_eq]
  exact tryMk_of_range _ ((i64_range_iff).mpr hxy)

/-- In-range subtraction of two core integers. -/
theorem sub_core {x y : ℤ}
    (hx : -2 ^ 63 ≤ x ∧ x < 2 ^ 63)
    (hy : -2 ^ 63 ≤ y ∧ y < 2 ^ 63)
    (hxy : -2 ^ 63 ≤ x - y ∧ x - y < 2 ^ 63) :
    IScalar.ofIntCore x ((i64_range_iff).mpr hx) - IScalar.ofIntCore y ((i64_range_iff).mpr hy)
      = ok (IScalar.ofIntCore (x - y) ((i64_range_iff).mpr hxy)) := by
  show IScalar.sub _ _ = _
  unfold IScalar.sub
  show IScalar.tryMk IScalarTy.I64 (↑_ - ↑_) = _
  rw [IScalar.ofInt_val_eq, IScalar.ofInt_val_eq]
  exact tryMk_of_range _ ((i64_range_iff).mpr hxy)

/-- `abs_i64` computes the signed absolute value (as a partial operation). -/
theorem abs_i64_eq (i : Std.I64) :
    abs_i64 i = if i < 0#i64 then 0#i64 - i else ok i := by
  unfold abs_i64
  rfl

/-! ### Integer-valued tree quantities (matching the Specs definitions) -/

/-- Integer-valued subtree sum. -/
def sSum : Tree → Int
  | Tree.Null => 0
  | Tree.Node v l r => v.val + sSum l + sSum r

/-- Integer-valued tilt of a single node. -/
def sTilt : Tree → Int
  | Tree.Null => 0
  | Tree.Node _ l r => |sSum l - sSum r|

/-- Integer-valued total tilt. -/
def tTilt : Tree → Int
  | Tree.Null => 0
  | Tree.Node v l r => sTilt (Tree.Node v l r) + tTilt l + tTilt r

/-- Local copy of `node_count` (definitionally equal to the one in Specs). -/
def locCount : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + locCount l + locCount r

/-- Local copy of `values_bounded` as a Prop on trees. -/
def LocBounded : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r =>
      ((-1000 : Int) ≤ v.val ∧ v.val ≤ (1000 : Int)) ∧ LocBounded l ∧ LocBounded r

/-- Every node value bounded implies value bounds on `sSum` and `tTilt`. -/
theorem sSum_bounds (t : Tree) (hb : LocBounded t) :
    -(1000 * (locCount t : Int)) ≤ sSum t ∧ sSum t ≤ 1000 * (locCount t : Int) := by
  induction t with
  | Null => simp [sSum]
  | Node v l r ihl ihr =>
    obtain ⟨hv1, hv2⟩ := hb.1
    obtain ⟨hl1, hl2⟩ := ihl hb.2.1
    obtain ⟨hr1, hr2⟩ := ihr hb.2.2
    simp only [sSum, locCount]
    push_cast
    constructor <;> nlinarith [hv1, hv2, hl1, hl2, hr1, hr2]

/-- `tTilt` is bounded by `1000 * locCount * locCount` (very loose). -/
theorem tTilt_bounds (t : Tree) (hb : LocBounded t) :
    0 ≤ tTilt t ∧ tTilt t ≤ 1000 * (locCount t : Int) * (locCount t : Int) := by
  induction t with
  | Null => simp only [tTilt, locCount]; norm_num
  | Node v l r ihl ihr =>
    obtain ⟨hl1, hl2⟩ := ihl hb.2.1
    obtain ⟨hr1, hr2⟩ := ihr hb.2.2
    obtain ⟨sv1, sv2⟩ := sSum_bounds l hb.2.1
    obtain ⟨sw1, sw2⟩ := sSum_bounds r hb.2.2
    simp only [tTilt, sTilt, locCount] at *
    push_cast
    have habs : |sSum l - sSum r| ≤ 1000 * ((locCount l : Int) + (locCount r : Int)) := by
      rw [abs_le]
      constructor <;> nlinarith [sv1, sv2, sw1, sw2]
    have hnn : (0 : Int) ≤ |sSum l - sSum r| := abs_nonneg _
    constructor
    · positivity
    · nlinarith [habs, hl1, hl2, hr1, hr2, hnn]

/-- The in-bounds proof that `0` sits in the I64 range. -/
theorem zero_i64_bounds : IScalar.cMin IScalarTy.I64 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ IScalar.cMax IScalarTy.I64 := by
  refine ⟨?_, ?_⟩
  · show -2 ^ 63 ≤ (0 : ℤ); norm_num
  · show (0 : ℤ) ≤ 2 ^ 63 - 1; norm_num

/-- Any in-range integer sits in the I64 range. -/
theorem i64_val_bounds (i : Std.I64) :
    IScalar.cMin IScalarTy.I64 ≤ (↑i.val : ℤ) ∧ (↑i.val : ℤ) ≤ IScalar.cMax IScalarTy.I64 := by
  have h := IScalar.hBounds i
  obtain ⟨h1, h2⟩ := h
  have hb : (IScalarTy.I64.numBits - 1 : ℕ) = 63 := rfl
  rw [hb] at h1 h2
  refine ⟨?_, ?_⟩
  · show -2 ^ 63 ≤ i.val; exact h1
  · show i.val ≤ 2 ^ 63 - 1; omega

/-- `0#i64` is `ofIntCore 0`. -/
theorem i64_zero_eq : (0#i64 : Std.I64) = IScalar.ofIntCore 0 ((i64_range_iff).mpr ⟨by norm_num, by norm_num⟩) := by
  have h := IScalar.ofInt_val (0#i64) zero_i64_bounds
  simpa [IScalar.ofInt] using h.symm

/-- Any in-range `i` is `ofIntCore i.val`. -/
theorem i64_eq_ofInt (i : Std.I64) (hi : -2 ^ 63 ≤ i.val ∧ i.val < 2 ^ 63) :
    i = IScalar.ofIntCore i.val ((i64_range_iff).mpr hi) := by
  have h := IScalar.ofInt_val i (i64_val_bounds i)
  simpa [IScalar.ofInt] using h.symm

/-- Success of addition of two in-range I64 values, tracking the integer sum. -/
theorem add_val (a b : Std.I64)
    (ha : -2 ^ 63 ≤ a.val ∧ a.val < 2 ^ 63)
    (hb : -2 ^ 63 ≤ b.val ∧ b.val < 2 ^ 63)
    (hab : -2 ^ 63 ≤ a.val + b.val ∧ a.val + b.val < 2 ^ 63) :
    ∃ c : Std.I64, a + b = ok c ∧ c.val = a.val + b.val := by
  rw [i64_eq_ofInt a ha, i64_eq_ofInt b hb]
  refine ⟨_, add_core ha hb hab, ?_⟩
  simp only [IScalar.ofInt_val_eq]

/-- A symmetric integer bound safely inside the I64 range. -/
theorem int_in_range {x : ℤ} (h1 : -(2 ^ 63 - 1) ≤ x) (h2 : x ≤ 2 ^ 63 - 1) :
    -2 ^ 63 ≤ x ∧ x < 2 ^ 63 := ⟨by omega, by omega⟩

/-- The total-tilt value of a node is in the I64 range, given crude bounds. -/
theorem tTilt_node_in_range {a b tl tr : ℤ}
    (hab : |a - b| ≤ (20000000 : ℤ)) (hl0 : 0 ≤ tl) (hr0 : 0 ≤ tr)
    (hle : tl ≤ (100000000000 : ℤ)) (hrle : tr ≤ (100000000000 : ℤ)) :
    -2 ^ 63 ≤ |a - b| + tl + tr ∧ |a - b| + tl + tr < 2 ^ 63 := by
  have hann := abs_nonneg (a - b)
  constructor
  · nlinarith [hab, hl0, hr0, hann]
  · nlinarith [hab, hle, hrle, hann]

/-- The subtree-sum value of a node is in the I64 range, given crude bounds. -/
theorem sSum_node_in_range {v l r : ℤ}
    (hl : -(10000000 : ℤ) ≤ l) (hle : l ≤ (10000000 : ℤ))
    (hr : -(10000000 : ℤ) ≤ r) (hrle : r ≤ (10000000 : ℤ))
    (hv : -(1000 : ℤ) ≤ v) (hvle : v ≤ (1000 : ℤ)) :
    -2 ^ 63 ≤ v + l + r ∧ v + l + r < 2 ^ 63 := by
  constructor
  · nlinarith [hl, hr, hv]
  · nlinarith [hle, hrle, hvle]

/-- Success of subtraction of two in-range I64 values, tracking the integer difference. -/
theorem sub_val (a b : Std.I64)
    (ha : -2 ^ 63 ≤ a.val ∧ a.val < 2 ^ 63)
    (hb : -2 ^ 63 ≤ b.val ∧ b.val < 2 ^ 63)
    (hab : -2 ^ 63 ≤ a.val - b.val ∧ a.val - b.val < 2 ^ 63) :
    ∃ c : Std.I64, a - b = ok c ∧ c.val = a.val - b.val := by
  rw [i64_eq_ofInt a ha, i64_eq_ofInt b hb]
  refine ⟨_, sub_core ha hb hab, ?_⟩
  simp only [IScalar.ofInt_val_eq]

/-- Absolute value always succeeds for an integer safely inside the I64 range
(and only then): the symmetric range `-(2^63-1) ≤ x ≤ 2^63-1` guarantees that
`|x|` is itself representable. -/
theorem abs_i64_succeeds (i : Std.I64)
    (hi : -(2 ^ 63 - 1) ≤ i.val ∧ i.val ≤ 2 ^ 63 - 1) :
    ∃ j : Std.I64, abs_i64 i = ok j ∧ j.val = |i.val| := by
  rw [abs_i64_eq]
  split
  · rename_i hc
    -- `0#i64 - i = ofIntCore 0 - ofIntCore i.val = ok (ofIntCore (0 - i.val))`
    have hiv : i.val < 0 := by exact_mod_cast hc
    have hb : (IScalarTy.I64.numBits - 1 : ℕ) = 63 := rfl
    have hlo : -(2 ^ 63 - 1) ≤ i.val := hi.1
    have hhi : i.val ≤ 2 ^ 63 - 1 := hi.2
    have hsub := sub_core (x := 0) (y := i.val)
      ⟨by norm_num, by norm_num⟩ ⟨by omega, by omega⟩
      ⟨by simp only [zero_sub]; omega, by simp only [zero_sub]; omega⟩
    have hrange : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (0 - i.val) ∧ (0 - i.val) < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rw [hb]; constructor <;> simp only [zero_sub] <;> omega
    refine ⟨IScalar.ofIntCore (0 - i.val) hrange, ?_, ?_⟩
    · nth_rewrite 1 [i64_zero_eq, i64_eq_ofInt i ⟨by omega, by omega⟩]
      exact hsub
    · show (IScalar.ofIntCore (0 - i.val) _).val = |i.val|
      rw [IScalar.ofInt_val_eq, abs_of_neg hiv]; ring
  · rename_i hc
    refine ⟨i, rfl, ?_⟩
    rw [abs_of_nonneg (by
      have hnn : ¬ (i < 0#i64) := hc
      have : (0#i64 : Std.I64) ≤ i := not_lt.mp hnn
      exact_mod_cast this)]

/-- `U32.max` is at least `2`, so small pushes always succeed. -/
theorem u32_max_ge_two : (2 : Nat) ≤ U32.max := by
  rw [U32.max_def, U32.numBits_eq]; norm_num

/-- The coercion of a fresh vector is the empty list. -/
theorem new_coe : (↑(alloc.vec.Vec.new α) : List α) = [] := by
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val]

theorem new_length : ((↑(alloc.vec.Vec.new α) : List α)).length = 0 := by
  rw [new_coe]; rfl

/-- Main correctness: on a bounded tree, `dfs` returns a two-element vector whose
first/second entries have integer values `tTilt t` and `sSum t`. -/
theorem dfs_correct : ∀ (t : Tree), LocBounded t → locCount t ≤ 10000 →
    ∃ (w' : alloc.vec.Vec Std.I64) (a b : Std.I64),
      dfs t = ok w' ∧ (↑w' : List Std.I64) = [a, b] ∧
        a.val = tTilt t ∧ b.val = sSum t := by
  intro t
  induction t with
  | Null =>
    intro _ _
    -- dfs Null = push (push new 0) 0
    obtain ⟨w1, hw1⟩ := push_success (alloc.vec.Vec.new Std.I64) (0#i64)
      (by rw [new_length]; have := u32_max_ge_two; omega)
    obtain ⟨w2, hw2⟩ := push_success w1 (0#i64)
      (by
        have hlen : ((↑w1 : List Std.I64)).length = 1 := by
          rw [push_repr _ _ _ hw1, new_coe]; rfl
        rw [hlen]; have := u32_max_ge_two; omega)
    refine ⟨w2, (0#i64), (0#i64), ?_, ?_, ?_, ?_⟩
    · show dfs Tree.Null = ok w2
      unfold dfs
      rw [hw1, bind_ok, hw2]
    · rw [push_repr w1 _ _ hw2, push_repr _ _ _ hw1, new_coe]
      rfl
    · rfl
    · rfl
  | Node v l r ihl ihr =>
    intro hb hnc
    -- induction hypotheses for the two subtrees
    obtain ⟨wl, al, bl, hwl, hwlst, hal, hbl⟩ := ihl hb.2.1 (by
      have := hnc; simp only [locCount] at this; omega)
    obtain ⟨wr, ar, br, hwr, hwrst, har, hbr⟩ := ihr hb.2.2 (by
      have := hnc; simp only [locCount] at this; omega)
    -- bounds on the subtree quantities
    obtain ⟨sv1, sv2⟩ := sSum_bounds l hb.2.1
    obtain ⟨sw1, sw2⟩ := sSum_bounds r hb.2.2
    obtain ⟨tl1, tl2⟩ := tTilt_bounds l hb.2.1
    obtain ⟨tr1, tr2⟩ := tTilt_bounds r hb.2.2
    -- value range of the node
    obtain ⟨hv1, hv2⟩ := hb.1
    -- the value counts
    have hcl : locCount l ≤ 10000 := by simp only [locCount] at hnc ⊢; omega
    have hcr : locCount r ≤ 10000 := by simp only [locCount] at hnc ⊢; omega
    -- integer count bounds
    have hclI : (locCount l : Int) ≤ 10000 := by exact_mod_cast hcl
    have hcrI : (locCount r : Int) ≤ 10000 := by exact_mod_cast hcr
    have hclI0 : (0 : Int) ≤ (locCount l : Int) := by positivity
    have hcrI0 : (0 : Int) ≤ (locCount r : Int) := by positivity
    -- concrete numeric bounds (far inside I64 range)
    have hslb : -2 ^ 63 ≤ sSum l ∧ sSum l < 2 ^ 63 := by
      constructor <;> nlinarith [sv1, sv2, hclI, hclI0]
    have hslb' : -2 ^ 63 ≤ sSum r ∧ sSum r < 2 ^ 63 := by
      constructor <;> nlinarith [sw1, sw2, hcrI, hcrI0]
    have htlb : -2 ^ 63 ≤ tTilt l ∧ tTilt l < 2 ^ 63 := by
      refine ⟨by nlinarith [tl1], by nlinarith [tl2, hclI]⟩
    have htlb' : -2 ^ 63 ≤ tTilt r ∧ tTilt r < 2 ^ 63 := by
      refine ⟨by nlinarith [tr1], by nlinarith [tr2, hcrI]⟩
    have hvb : -2 ^ 63 ≤ v.val ∧ v.val < 2 ^ 63 := by
      refine ⟨by nlinarith [hv1], by nlinarith [hv2]⟩
    -- concrete numeric bounds (far below 2^63 ≈ 9.2e18)
    have habs_le : |sSum l - sSum r| ≤ (20000000 : Int) := by
      rw [abs_le]; constructor <;>
        nlinarith [sv1, sv2, sw1, sw2, hclI, hcrI, hclI0, hcrI0]
    have htilt_l_le : tTilt l ≤ (100000000000 : Int) := by
      nlinarith [tl2, hclI]
    have htilt_r_le : tTilt r ≤ (100000000000 : Int) := by
      nlinarith [tr2, hcrI]
    have hsum_le : sSum l ≤ (10000000 : Int) := by linarith [sv2, hclI]
    have hsum_r_le : sSum r ≤ (10000000 : Int) := by linarith [sw2, hcrI]
    have hsum_l_ge : -(10000000 : Int) ≤ sSum l := by linarith [sv1, hclI]
    have hsum_r_ge : -(10000000 : Int) ≤ sSum r := by linarith [sw1, hcrI]
    -- index extraction results on the two result vectors
    have il0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) wl 0#usize
        = ok al := vec_index_zero wl hwlst
    have il1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) wl 1#usize
        = ok bl := vec_index_one wl hwlst
    have ir0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) wr 0#usize
        = ok ar := vec_index_zero wr hwrst
    have ir1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) wr 1#usize
        = ok br := vec_index_one wr hwrst
    -- range facts for the subtree values (as I64 entries)
    have halR : -2 ^ 63 ≤ al.val ∧ al.val < 2 ^ 63 := by rw [hal]; exact htlb
    have hblR : -2 ^ 63 ≤ bl.val ∧ bl.val < 2 ^ 63 := by rw [hbl]; exact hslb
    have harR : -2 ^ 63 ≤ ar.val ∧ ar.val < 2 ^ 63 := by rw [har]; exact htlb'
    have hbrR : -2 ^ 63 ≤ br.val ∧ br.val < 2 ^ 63 := by rw [hbr]; exact hslb'
    -- the difference i = lsum - rsum
    obtain ⟨i, hi, hiv⟩ := sub_val bl br hblR hbrR
      ⟨by simp only [hbl, hbr]; omega, by simp only [hbl, hbr]; omega⟩
    have hiv_eq : i.val = sSum l - sSum r := by rw [hiv, hbl, hbr]
    -- abs of i succeeds, giving the tilt of this node
    have hiRange : -(2 ^ 63 - 1) ≤ i.val ∧ i.val ≤ 2 ^ 63 - 1 := by
      have hl1 := hsum_l_ge
      have hl2 := hsum_le
      have hr1 := hsum_r_ge
      have hr2 := hsum_r_le
      have he : i.val = sSum l - sSum r := hiv_eq
      constructor <;> omega
    obtain ⟨j, hj, hjv⟩ := abs_i64_succeeds i hiRange
    have hjv_eq : j.val = |sSum l - sSum r| := by rw [hjv, hiv_eq]
    have hjR : -2 ^ 63 ≤ j.val ∧ j.val < 2 ^ 63 := by
      have h1 : j.val = |sSum l - sSum r| := hjv_eq
      have hle : |sSum l - sSum r| ≤ (20000000 : Int) := habs_le
      have hge : -(20000000 : Int) ≤ |sSum l - sSum r| := le_trans (by norm_num) (abs_nonneg _)
      rw [h1]; constructor <;> omega
    -- i1 = diff + ltilt
    obtain ⟨i1, hi1, hi1v⟩ := add_val j al hjR halR
      ⟨by simp only [hjv_eq, hal]; omega,
        by simp only [hjv_eq, hal]; omega⟩
    have hi1_eq : i1.val = |sSum l - sSum r| + tTilt l := by rw [hi1v, hjv_eq, hal]
    -- ranges for the new additions
    have hjR' : -2 ^ 63 ≤ j.val ∧ j.val < 2 ^ 63 := hjR
    have halR' : -2 ^ 63 ≤ al.val ∧ al.val < 2 ^ 63 := halR
    have harR' : -2 ^ 63 ≤ ar.val ∧ ar.val < 2 ^ 63 := harR
    -- i2 = i1 + rtilt = total tilt of this node
    have hi1R : -2 ^ 63 ≤ i1.val ∧ i1.val < 2 ^ 63 := by
      rw [hi1_eq]; constructor <;> omega
    obtain ⟨i2, hi2, hi2v⟩ := add_val i1 ar hi1R harR'
      ⟨by simp only [hi1_eq, har]; omega, by simp only [hi1_eq, har]; omega⟩
    have hi2_eq : i2.val = tTilt (Tree.Node v l r) := by
      rw [hi2v, hi1_eq, har]; simp only [tTilt, sTilt]
    -- i3 = value + lsum
    obtain ⟨i3, hi3, hi3v⟩ := add_val v bl hvb hblR
      ⟨by simp only [hbl]; omega, by simp only [hbl]; omega⟩
    have hi3_eq : i3.val = v.val + sSum l := by rw [hi3v, hbl]
    -- i4 = i3 + rsum = sum of this node
    have hi3R : -2 ^ 63 ≤ i3.val ∧ i3.val < 2 ^ 63 := by
      rw [hi3_eq]; constructor <;> omega
    obtain ⟨i4, hi4, hi4v⟩ := add_val i3 br hi3R hbrR
      ⟨by simp only [hi3_eq, hbr]; omega, by simp only [hi3_eq, hbr]; omega⟩
    have hi4_eq : i4.val = sSum (Tree.Node v l r) := by
      rw [hi4v, hi3_eq, hbr]; simp only [sSum]
    -- the two pushes on the fresh vector
    have htnR : -2 ^ 63 ≤ tTilt (Tree.Node v l r) ∧ tTilt (Tree.Node v l r) < 2 ^ 63 := by
      have he : tTilt (Tree.Node v l r) = |sSum l - sSum r| + tTilt l + tTilt r := by
        simp only [tTilt, sTilt]
      rw [he]
      exact tTilt_node_in_range (a := sSum l) (b := sSum r) (tl := tTilt l) (tr := tTilt r)
        habs_le tl1 tr1 htilt_l_le htilt_r_le
    have hsnR : -2 ^ 63 ≤ sSum (Tree.Node v l r) ∧ sSum (Tree.Node v l r) < 2 ^ 63 := by
      have he : sSum (Tree.Node v l r) = v.val + sSum l + sSum r := by simp only [sSum]
      rw [he]
      exact sSum_node_in_range (v := v.val) (l := sSum l) (r := sSum r)
        hsum_l_ge hsum_le hsum_r_ge hsum_r_le hv1 hv2
    have hi2R : -2 ^ 63 ≤ i2.val ∧ i2.val < 2 ^ 63 := by rw [hi2_eq]; exact htnR
    have hi4R : -2 ^ 63 ≤ i4.val ∧ i4.val < 2 ^ 63 := by rw [hi4_eq]; exact hsnR
    obtain ⟨w2, hw2⟩ := push_success (alloc.vec.Vec.new Std.I64) i2
      (by rw [new_length]; have := u32_max_ge_two; omega)
    obtain ⟨w3, hw3⟩ := push_success w2 i4
      (by
        have hlen : ((↑w2 : List Std.I64)).length = 1 := by
          rw [push_repr _ _ _ hw2, new_coe]; rfl
        rw [hlen]; have := u32_max_ge_two; omega)
    -- reduce the do-block
    have hdfs : dfs (Tree.Node v l r) = ok w3 := by
      unfold dfs
      rw [hwl, bind_ok, hwr, bind_ok, il0, bind_ok, il1, bind_ok, ir0, bind_ok,
        ir1, bind_ok, hi, bind_ok, hj, bind_ok, hi1, bind_ok, hi2, bind_ok,
        hw2, bind_ok, hi3, bind_ok, hi4, bind_ok, hw3]
    refine ⟨w3, i2, i4, hdfs, ?_, hi2_eq, hi4_eq⟩
    rw [push_repr w2 _ _ hw3, push_repr _ _ _ hw2, new_coe]
    rfl

end FindTiltCorrectness

end -- Aegis.FindTilt.FindTiltCorrectness

namespace AegisSpec.FindTilt
open _root_.Aegis.FindTilt

  /-- For every root of the form Node(v,l,r), whenever find_tilt(root) returns an i64 ans, ans = |subtree_sum(l) - subtree_sum(r)| + total_tilt(l) + total_tilt(r), where subtree_sum(Null)=0 and subtree_sum(Node(x,a,b))=x+subtree_sum(a)+subtree_sum(b), and total_tilt is the sum of tilts over all nodes as defined in spec_1.
    Preconditions: Every node value v in root satisfies -1000 <= v <= 1000, and the number of nodes (Node constructors) in root is at most 10000; the tree may be empty. -/
  theorem spec_9 (root : Tree) (v : Std.I64) (l r : Tree) (hb : values_bounded root)
      (hn : node_count root ≤ 10000) (hroot : root = Tree.Node v l r) :
      ∀ ans : Std.I64, find_tilt root = ok ans →
        ans.val = |subtree_sum l - subtree_sum r| + total_tilt l + total_tilt r := by
    -- the abstract integer quantities coincide with the Specs ones
    have hsum : ∀ t : Tree, FindTiltCorrectness.sSum t = subtree_sum t := by
      intro t; induction t with
      | Null => rfl
      | Node v l r ihl ihr =>
        simp only [FindTiltCorrectness.sSum, subtree_sum]
        rw [ihl, ihr]
    have htilt : ∀ t : Tree, FindTiltCorrectness.tTilt t = total_tilt t := by
      intro t; induction t with
      | Null => rfl
      | Node v l r ihl ihr =>
        simp only [FindTiltCorrectness.tTilt, FindTiltCorrectness.sTilt,
          total_tilt, tilt]
        rw [ihl, ihr, hsum l, hsum r]
    -- values_bounded implies LocBounded
    have hloc : ∀ t : Tree, values_bounded t → FindTiltCorrectness.LocBounded t := by
      intro t; induction t with
      | Null => intro _; trivial
      | Node v l r ihl ihr =>
        intro hb
        exact ⟨hb.1, ihl hb.2.1, ihr hb.2.2⟩
    -- locCount coincides with node_count
    have hcount : ∀ t : Tree, FindTiltCorrectness.locCount t = node_count t := by
      intro t; induction t with
      | Null => rfl
      | Node v l r ihl ihr =>
        simp only [FindTiltCorrectness.locCount, node_count]
        rw [ihl, ihr]
    subst hroot
    intro ans hfind
    -- run the correctness theorem
    obtain ⟨w', a, b, hdfeq, hw'eq, ha, hb'⟩ :=
      FindTiltCorrectness.dfs_correct (Tree.Node v l r) (hloc _ hb)
        (by rw [hcount]; exact hn)
    -- find_tilt on this node returns `a`
    have hfind_eq : find_tilt (Tree.Node v l r) = ok a := by
      unfold find_tilt
      rw [hdfeq, bind_ok]
      exact FindTiltCorrectness.index_zero w' hw'eq
    rw [hfind_eq] at hfind
    have hans : a = ans := Result.ok.injEq.mp hfind
    subst ans
    -- conclude using the definitional identities
    rw [ha, htilt (Tree.Node v l r)]
    simp only [total_tilt, tilt]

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
