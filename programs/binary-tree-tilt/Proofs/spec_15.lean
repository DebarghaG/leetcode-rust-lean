import Aegis.FindTilt.Code.Funs

/-
Proof of `spec_15` (binary-tree-tilt).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.FindTilt.Compute

open Aeneas Aeneas.Std Result

namespace Aegis.FindTilt

set_option maxRecDepth 4096

/-- Bounds on the value of an I64. -/
theorem i64_bounds (x : Std.I64) :
    (-2 ^ (64 - 1) ≤ x.val ∧ x.val < 2 ^ (64 - 1)) := by
  constructor
  · exact BitVec.le_toInt x.bv
  · have := BitVec.toInt_le (x := x.bv)
    show x.bv.toInt < 2 ^ (64 - 1)
    omega

/-- The value of `0#i64` is `0`. -/
theorem zero_i64_val : (0#i64).val = 0 := rfl

/-- Round-trip for `ofIntCore`. -/
theorem ofIntCore_val (x : Std.I64)
    (h : -2 ^ (64 - 1) ≤ x.val ∧ x.val < 2 ^ (64 - 1)) :
    IScalar.ofIntCore x.val h = x := by
  apply I64.bv_eq_imp_eq_iff.mpr
  apply BitVec.toNat_eq.mpr
  have hrt : BitVec.ofInt 64 x.val = x.bv := by
    have h2 : BitVec.ofInt 64 x.bv.toInt = x.bv := BitVec.ofInt_toInt (x := x.bv)
    exact h2
  have hnat : (BitVec.ofInt 64 x.val).toNat = (x.val % 2 ^ 64).toNat :=
    BitVec.toNat_ofInt x.val
  rw [hrt] at hnat
  rw [hnat]
  rfl

set_option maxHeartbeats 1000000 in
/-- The value round-trips through `ofIntCore`. -/
theorem val_ofIntCore (z : ℤ)
    (h : -2 ^ (64 - 1) ≤ z ∧ z < 2 ^ (64 - 1)) :
    (IScalar.ofIntCore (ty := IScalarTy.I64) z h).val = z := by
  unfold IScalar.val
  show (BitVec.ofInt 64 z).toInt = z
  exact BitVec.toInt_ofInt_eq_self (by norm_num) h.1 h.2

set_option maxHeartbeats 4000000 in
/-- Two `ofIntCore` with equal integer values are equal (proof irrelevance). -/
theorem ofIntCore_eq (z z' : ℤ) (h : z = z')
    (h1 : -2 ^ (64 - 1) ≤ z ∧ z < 2 ^ (64 - 1))
    (h2 : -2 ^ (64 - 1) ≤ z' ∧ z' < 2 ^ (64 - 1)) :
    IScalar.ofIntCore (ty := IScalarTy.I64) z h1 = IScalar.ofIntCore (ty := IScalarTy.I64) z' h2 := by
  subst h
  rfl

/-- Adding zero to an I64 leaves it unchanged (at the Result level). -/
theorem add_self_zero (x : Std.I64) : x + (0#i64) = ok x := by
  show IScalar.add x (0#i64) = ok x
  have hbnd : IScalar.check_bounds IScalarTy.I64 (x.val + (0#i64).val) = true := by
    unfold IScalar.check_bounds
    rw [zero_i64_val, add_zero]
    show decide (-2 ^ (64 - 1) ≤ x.val ∧ x.val < 2 ^ (64 - 1)) = true
    rw [decide_eq_true_eq]
    exact i64_bounds x
  unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos hbnd]
  simp only [zero_i64_val, add_zero]
  exact congrArg Result.ok (ofIntCore_val x (i64_bounds x))

/-- `tryMk` with a value in range produces `ok (ofIntCore z _)`. -/
theorem tryMk_ok (z : ℤ) (h : -2 ^ (64 - 1) ≤ z ∧ z < 2 ^ (64 - 1)) :
    IScalar.tryMk IScalarTy.I64 z = ok (IScalar.ofIntCore z h) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · unfold IScalar.check_bounds
    show decide (-2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ z ∧
        z < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) = true
    rw [decide_eq_true_eq]
    exact h

/-- Reduction for addition at the Result level, given a range proof for the sum. -/
theorem add_reduction (x y : Std.I64)
    (h : -2 ^ (64 - 1) ≤ x.val + y.val ∧ x.val + y.val < 2 ^ (64 - 1)) :
    x + y = ok (IScalar.ofIntCore (x.val + y.val) h) := by
  show IScalar.add x y = ok _
  unfold IScalar.add
  exact tryMk_ok _ h

/-- Reduction for subtraction at the Result level, given a range proof for the difference. -/
theorem sub_reduction (x y : Std.I64)
    (h : -2 ^ (64 - 1) ≤ x.val - y.val ∧ x.val - y.val < 2 ^ (64 - 1)) :
    x - y = ok (IScalar.ofIntCore (x.val - y.val) h) := by
  show IScalar.sub x y = ok _
  unfold IScalar.sub
  exact tryMk_ok _ h

theorem u32_numBits : U32.numBits = 32 := by
  norm_num [U32.numBits]

theorem usize_numBits : Usize.numBits = System.Platform.numBits := by
  norm_num [Usize.numBits]

theorem one_le_u32_max : (1:Nat) ≤ U32.max := by
  have h : U32.max = 2 ^ 32 - 1 := by rw [U32.max, u32_numBits]
  omega

theorem two_le_u32_max : (2:Nat) ≤ U32.max := by
  have h : U32.max = 2 ^ 32 - 1 := by rw [U32.max, u32_numBits]
  omega

theorem one_le_usize_max : (1:Nat) ≤ Usize.max := by
  have hnb : Usize.numBits = System.Platform.numBits := usize_numBits
  have h : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    simp only [Usize.max, hnb]
  rw [h]
  rcases System.Platform.numBits_eq with h32 | h64
  · rw [h32]; norm_num
  · rw [h64]; norm_num

theorem two_le_usize_max : (2:Nat) ≤ Usize.max := by
  have hnb : Usize.numBits = System.Platform.numBits := usize_numBits
  have h : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    simp only [Usize.max, hnb]
  rw [h]
  rcases System.Platform.numBits_eq with h32 | h64
  · rw [h32]; norm_num
  · rw [h64]; norm_num

/-- `push v x = ok (from [x] v)` for an empty vector. -/
theorem push_new_eq (x : Std.I64) :
    alloc.vec.Vec.push (alloc.vec.Vec.new Std.I64) x =
      ok (alloc.vec.Vec.from [x] one_le_usize_max) := by
  unfold alloc.vec.Vec.push
  simp only [show (alloc.vec.Vec.new Std.I64).length = 0 from rfl]
  rw [dif_pos]
  · rfl
  · show decide ((0 + 1 : Nat) ≤ U32.max) || decide ((0 + 1 : Nat) ≤ Usize.max) = true
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl one_le_u32_max

/-- `push (from [p]) q = ok (from [p, q])`. -/
theorem push_from_single (p q : Std.I64) :
    alloc.vec.Vec.push (alloc.vec.Vec.from [p] one_le_usize_max) q =
      ok (alloc.vec.Vec.from [p, q] two_le_usize_max) := by
  unfold alloc.vec.Vec.push
  simp only [show (alloc.vec.Vec.from [p] one_le_usize_max).length = 1 from rfl]
  rw [dif_pos]
  · rfl
  · show decide ((1 + 1 : Nat) ≤ U32.max) || decide ((1 + 1 : Nat) ≤ Usize.max) = true
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl two_le_u32_max

/-- Equality of the second element propagates through `from`. -/
theorem from_two_congr (a x y : Std.I64) (hxy : x = y)
    (p1 p2 : (2 : Nat) ≤ Usize.max) :
    alloc.vec.Vec.from [a, x] p1 = alloc.vec.Vec.from [a, y] p2 := by
  subst hxy
  rfl

/-- Index 0 of `from [p, q]` is `p`. -/
theorem index_two_zero (p q : Std.I64) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
      (alloc.vec.Vec.from [p, q] two_le_usize_max) 0#usize = ok p := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
    core.slice.index.Usize.index alloc.vec.Vec.from Slice.index_usize Slice.from
  rfl

/-- Index 1 of `from [p, q]` is `q`. -/
theorem index_two_one (p q : Std.I64) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
      (alloc.vec.Vec.from [p, q] two_le_usize_max) 1#usize = ok q := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
    core.slice.index.Usize.index alloc.vec.Vec.from Slice.index_usize Slice.from
  rfl

/-- `dfs Null = ok (from [0, 0])`. -/
theorem dfs_null :
    dfs Tree.Null = ok (alloc.vec.Vec.from [0#i64, 0#i64] two_le_usize_max) := by
  unfold dfs
  rw [push_new_eq, bind_ok, push_from_single]

/-- `abs_i64 0 = ok 0`. -/
theorem abs_i64_zero : abs_i64 (0#i64) = ok (0#i64) := by
  unfold abs_i64
  rw [if_neg (by decide)]

/-- `x - 0 = ok x` for any I64. -/
theorem sub_self_zero_val (x : Std.I64) : x - (0#i64) = ok x := by
  show IScalar.sub x (0#i64) = ok x
  have hbnd : IScalar.check_bounds IScalarTy.I64 (x.val - (0#i64).val) = true := by
    unfold IScalar.check_bounds
    rw [zero_i64_val, sub_zero]
    show decide (-2 ^ (64 - 1) ≤ x.val ∧ x.val < 2 ^ (64 - 1)) = true
    rw [decide_eq_true_eq]
    exact i64_bounds x
  unfold IScalar.sub IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos hbnd]
  simp only [zero_i64_val, sub_zero]
  exact congrArg Result.ok (ofIntCore_val x (i64_bounds x))

/-- In the negative case, `abs_i64 x = ok y` with `y.val = |x.val|`. -/
theorem abs_i64_neg (x : Std.I64) (hx : x < (0#i64))
    (hb : -2 ^ (64 - 1) ≤ -x.val ∧ -x.val < 2 ^ (64 - 1)) :
    abs_i64 x = ok (IScalar.ofIntCore (-x.val) hb) := by
  unfold abs_i64
  rw [if_pos hx]
  show IScalar.sub (0#i64) x = ok _
  have hbnd : IScalar.check_bounds IScalarTy.I64 ((0#i64).val - x.val) = true := by
    unfold IScalar.check_bounds
    rw [zero_i64_val]
    show decide (-2 ^ (64 - 1) ≤ (0:ℤ) - x.val ∧ (0:ℤ) - x.val < 2 ^ (64 - 1)) = true
    rw [decide_eq_true_eq]
    constructor <;> omega
  unfold IScalar.sub IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos hbnd]
  simp only [zero_i64_val, zero_sub]
  rfl

/-- In the non-negative case, `abs_i64 x = ok x`. -/
theorem abs_i64_nonneg (x : Std.I64) (hx : ¬ (x < (0#i64))) :
    abs_i64 x = ok x := by
  unfold abs_i64
  rw [if_neg hx]

/-- `dfs (Node a Null Null) = ok (from [0, a])`. -/
theorem dfs_leaf (a : Std.I64) :
    dfs (Tree.Node a Tree.Null Tree.Null) =
      ok (alloc.vec.Vec.from [0#i64, a] two_le_usize_max) := by
  unfold dfs
  rw [dfs_null]
  simp only [bind_ok, index_two_zero, index_two_one, sub_self_zero_val,
    abs_i64_zero, add_self_zero, push_new_eq, push_from_single]

/-- `dfs` on the full three-node tree, with both elements characterised. -/
theorem dfs_full (v a b : Std.I64)
    (hv : -1000 ≤ v.val ∧ v.val ≤ 1000)
    (ha : -1000 ≤ a.val ∧ a.val ≤ 1000)
    (hb : -1000 ≤ b.val ∧ b.val ≤ 1000) :
    ∃ d e : Std.I64,
      dfs (Tree.Node v (Tree.Node a Tree.Null Tree.Null)
          (Tree.Node b Tree.Null Tree.Null)) =
        ok (alloc.vec.Vec.from [d, e] two_le_usize_max) ∧
        d.val = |a.val - b.val| := by
  unfold dfs
  rw [dfs_leaf, dfs_leaf]
  simp only [bind_ok, index_two_zero, index_two_one]
  have hab : -2 ^ (64 - 1) ≤ a.val - b.val ∧ a.val - b.val < 2 ^ (64 - 1) := by
    constructor <;> omega
  have hva : -2 ^ (64 - 1) ≤ v.val + a.val ∧ v.val + a.val < 2 ^ (64 - 1) := by
    constructor <;> omega
  have hvab : -2 ^ (64 - 1) ≤ v.val + a.val + b.val ∧
      v.val + a.val + b.val < 2 ^ (64 - 1) := by
    constructor <;> omega
  rw [sub_reduction a b hab]
  simp only [bind_ok]
  -- diff ← abs_i64 (ofIntCore (a-b) _)
  -- i1 ← diff + 0, i2 ← diff + 0, push new i2
  -- i3 ← v + a, i4 ← i3 + b, push
  -- Reduce the adds of zero and the pushes first, deferring abs case.
  set e : Std.I64 := IScalar.ofIntCore (v.val + a.val + b.val) hvab with he
  have key : ∀ diff : Std.I64,
      (do
        let i1 ← diff + (0#i64)
        let i2 ← i1 + (0#i64)
        let v_1 ← (alloc.vec.Vec.new Std.I64).push i2
        let i3 ← v + a
        let i4 ← i3 + b
        v_1.push i4) =
      ok (alloc.vec.Vec.from
        [diff, e] two_le_usize_max) := by
    intro diff
    rw [add_self_zero diff, bind_ok, add_self_zero, bind_ok, push_new_eq]
    rw [add_reduction v a hva]
    simp only [bind_ok]
    rw [add_reduction (IScalar.ofIntCore (ty := IScalarTy.I64) (v.val + a.val) hva) b
          (by rw [val_ofIntCore]; exact hvab)]
    simp only [bind_ok]
    rw [push_from_single]
    congr 1
    apply from_two_congr
    rw [he]
    have hzeq : (IScalar.ofIntCore (ty := IScalarTy.I64) (v.val + a.val) hva).val + b.val
        = v.val + a.val + b.val := by rw [val_ofIntCore]
    have hbz : -2 ^ (64 - 1) ≤
          (IScalar.ofIntCore (ty := IScalarTy.I64) (v.val + a.val) hva).val + b.val ∧
        (IScalar.ofIntCore (ty := IScalarTy.I64) (v.val + a.val) hva).val + b.val
          < 2 ^ (64 - 1) := by rw [val_ofIntCore]; exact hvab
    exact ofIntCore_eq _ _ hzeq hbz hvab
  -- Now compute the outer abs part.
  -- After reduction, dfs = ok (from [diff_val, e]) where diff = abs_i64 (a-b).
  rcases le_or_gt 0 (a.val - b.val) with hpos | hneg
  · -- non-negative case: abs = self
    have hnn : ¬ ((IScalar.ofIntCore (ty := IScalarTy.I64) (a.val - b.val) hab) < (0#i64)) := by
      intro hlt
      have : (IScalar.ofIntCore (ty := IScalarTy.I64) (a.val - b.val) hab).val < (0#i64).val :=
        hlt
      rw [val_ofIntCore, zero_i64_val] at this
      omega
    rw [abs_i64_nonneg (IScalar.ofIntCore (ty := IScalarTy.I64) (a.val - b.val) hab) hnn,
        bind_ok, key]
    refine ⟨IScalar.ofIntCore (ty := IScalarTy.I64) (a.val - b.val) hab, e, rfl, ?_⟩
    rw [val_ofIntCore]
    rw [abs_of_nonneg (by omega)]
  · -- negative case: abs = negation
    have hbn : -2 ^ (64 - 1) ≤
          -(IScalar.ofIntCore (ty := IScalarTy.I64) (a.val - b.val) hab).val ∧
        -(IScalar.ofIntCore (ty := IScalarTy.I64) (a.val - b.val) hab).val
          < 2 ^ (64 - 1) := by
      rw [val_ofIntCore]; constructor <;> omega
    rw [abs_i64_neg (IScalar.ofIntCore (ty := IScalarTy.I64) (a.val - b.val) hab)
        (by
          have hval : (IScalar.ofIntCore (ty := IScalarTy.I64) (a.val - b.val) hab).val
              = a.val - b.val := val_ofIntCore _ hab
          show (IScalar.ofIntCore (ty := IScalarTy.I64) (a.val - b.val) hab) < (0#i64)
          have hlt : (IScalar.ofIntCore (ty := IScalarTy.I64) (a.val - b.val) hab).val
              < (0#i64).val := by rw [hval, zero_i64_val]; omega
          exact hlt) hbn,
        bind_ok, key]
    refine ⟨IScalar.ofIntCore (ty := IScalarTy.I64)
        (-(IScalar.ofIntCore (ty := IScalarTy.I64) (a.val - b.val) hab).val) hbn, e, rfl, ?_⟩
    rw [val_ofIntCore, val_ofIntCore, abs_of_neg (by omega)]

/-- `find_tilt` on the full three-node tree, with the value characterised. -/
theorem find_tilt_full (v a b : Std.I64)
    (hv : -1000 ≤ v.val ∧ v.val ≤ 1000)
    (ha : -1000 ≤ a.val ∧ a.val ≤ 1000)
    (hb : -1000 ≤ b.val ∧ b.val ≤ 1000) :
    ∃ ans : Std.I64,
      find_tilt (Tree.Node v (Tree.Node a Tree.Null Tree.Null)
          (Tree.Node b Tree.Null Tree.Null)) = ok ans ∧
        ans.val = |a.val - b.val| := by
  obtain ⟨d, e, hd, hdval⟩ := dfs_full v a b hv ha hb
  refine ⟨d, ?_, hdval⟩
  unfold find_tilt
  rw [hd]
  simp only [bind_ok]
  exact index_two_zero _ _

end Aegis.FindTilt

end -- Aegis.FindTilt.Compute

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
    subst hroot
    obtain ⟨hv, ⟨ha, _⟩, ⟨hb, _⟩⟩ := hb
    exact Aegis.FindTilt.find_tilt_full v a b hv ha hb

  theorem spec_15_neg :
      ¬ (∀ (root : Tree) (v a b : Std.I64) (hb : values_bounded root)
        (hn : node_count root ≤ 10000)
        (hroot : root =
          Tree.Node v (Tree.Node a Tree.Null Tree.Null) (Tree.Node b Tree.Null Tree.Null)), ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = |a.val - b.val|) := by
    sorry

  end AegisSpec.FindTilt
