import Aegis.FindTilt.Code.Funs

/-
Proof of `spec_7` (binary-tree-tilt).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.FindTilt.Code.Helpers

/-!
# Helper lemmas for `Aegis.FindTilt.find_tilt`

Computational characterizations of `dfs` on small trees, used to prove `spec_7`.
-/

open Aeneas Aeneas.Std Result
open _root_.Aegis.FindTilt

namespace Aegis.FindTilt.Probe

/-- `push` on a vector whose length fits reduces to concatenation. -/
theorem push_reduce {α : Type} (v : alloc.vec.Vec α) (e : α)
    (hlen : List.length v.val + 1 ≤ 4294967295) :
    ∃ w, alloc.vec.Vec.push v e = ok w ∧ w.val = v.val ++ [e] := by
  unfold alloc.vec.Vec.push
  have hguard : (decide (List.length v.val + 1 ≤ U32.max) ||
      decide (List.length v.val + 1 ≤ Usize.max)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    left
    rw [U32.max_eq]
    exact hlen
  rw [dif_pos hguard]
  refine ⟨_, rfl, ?_⟩
  rw [alloc.vec.Vec.from_val, List.concat_eq_append]

/-- Index read on a concrete vector value. -/
theorem index_from_val {α : Type} (w : alloc.vec.Vec α) (l : List α)
    (hl : w.val = l) (i : Usize) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) w i
      = match l[(↑i : Nat)]? with | none => fail Error.arrayOutOfBounds | some x => ok x := by
  unfold alloc.vec.Vec.index
  show w.slice.index_usize i = _
  rw [Slice.index_usize]
  simp only [Slice.getElem?_Usize_eq]
  have hslice : (↑w.slice : List α) = w.val := rfl
  rw [hslice, hl]
  rfl

/-- Every `Std.I64` value passes the `check_bounds` test. -/
theorem check_bounds_true (r : Std.I64) :
    IScalar.check_bounds IScalarTy.I64 (↑r : ℤ) = true := by
  unfold Aeneas.Std.IScalar.check_bounds
  have hcoe : (↑r : ℤ) = r.bv.toInt := rfl
  rw [hcoe, decide_eq_true_eq]
  refine ⟨BitVec.le_toInt r.bv, BitVec.toInt_lt (x := r.bv)⟩

/-- Round-trip: building an `I64` from the integer value of `r` recovers `r`. -/
theorem ofIntCore_coe (r : Std.I64)
    (h : -2^(64-1) ≤ (↑r : ℤ) ∧ (↑r : ℤ) < 2^(64-1)) :
    IScalar.ofIntCore (↑r : ℤ) h = r := by
  have hmod : (↑r : ℤ) % 2^64 = ↑(r.bv.toNat) := by
    have hcoe : (↑r : ℤ) = r.bv.toInt := rfl
    have hlt : r.bv.toNat < 2^64 := by
      have := r.bv.isLt (w := 64); simpa using this
    rw [hcoe, BitVec.toInt]
    split
    · omega
    · push_cast; omega
  have key : (((↑r : ℤ) % 2^64).toNat) = r.bv.toNat := by rw [hmod]; simp
  unfold Aeneas.Std.IScalar.ofIntCore
  simp only []
  congr 1
  congr 1
  apply Fin.ext
  show ((↑r : ℤ) % 2^64).toNat = r.bv.toNat
  exact key

/-- I64 subtraction reduces via `tryMk` when the result fits. -/
theorem i64_sub (x y r : Std.I64) (hr : (↑r : ℤ) = ↑x - ↑y) :
    x - y = ok r := by
  show x.sub y = _
  unfold Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk
  simp only [Aeneas.Std.IScalar.tryMkOpt]
  rw [hr.symm, dif_pos (check_bounds_true r)]
  have hbnd := ofIntCore_coe r ⟨by simpa using BitVec.le_toInt r.bv, by simpa using BitVec.toInt_lt (x := r.bv)⟩
  simpa using hbnd

/-- I64 addition reduces via `tryMk` when the result fits. -/
theorem i64_add (x y r : Std.I64) (hr : (↑r : ℤ) = ↑x + ↑y) :
    x + y = ok r := by
  show x.add y = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk
  simp only [Aeneas.Std.IScalar.tryMkOpt]
  rw [hr.symm, dif_pos (check_bounds_true r)]
  have hbnd := ofIntCore_coe r ⟨by simpa using BitVec.le_toInt r.bv, by simpa using BitVec.toInt_lt (x := r.bv)⟩
  simpa using hbnd

/-- `dfs Null` produces `[0, 0]`. -/
theorem dfs_null : ∃ w, dfs Tree.Null = ok w ∧ w.val = [(0#i64), (0#i64)] := by
  have hlen0 : List.length (alloc.vec.Vec.new Std.I64).val + 1 ≤ 4294967295 := by
    show List.length ([] : List Std.I64) + 1 ≤ 4294967295
    norm_num
  obtain ⟨w1, hw1, hw1val⟩ := push_reduce (alloc.vec.Vec.new Std.I64) (0#i64) hlen0
  have hlen1 : List.length w1.val + 1 ≤ 4294967295 := by
    rw [hw1val]; norm_num
  obtain ⟨w, hw, hwval⟩ := push_reduce w1 (0#i64) hlen1
  refine ⟨w, ?_, ?_⟩
  · unfold dfs
    rw [hw1]
    simp only [Std.pure_bind]
    rw [hw]
  · rw [hwval, hw1val]
    rfl

/-- `abs_i64 0` returns `0`. -/
theorem abs_i64_zero : abs_i64 (0#i64) = ok (0#i64) := by
  unfold abs_i64
  simp

/-- Any in-range integer is the value of some `Std.I64`. -/
theorem exists_i64_coe_eq (z : ℤ) (h1 : -2^(64-1) ≤ z) (h2 : z < 2^(64-1)) :
    ∃ r : Std.I64, (↑r : ℤ) = z :=
  ⟨⟨BitVec.ofInt 64 z⟩, BitVec.toInt_ofInt_eq_self (by norm_num) h1 h2⟩

/-- Value of `abs_i64 c` is `|c.val|` (as integers), for `c` strictly within range. -/
theorem abs_i64_val (c : Std.I64) (hlo : -(2^63 : ℤ) < (↑c : ℤ))
    (hhi : (↑c : ℤ) < (2^63 : ℤ)) :
    ∃ a : Std.I64, abs_i64 c = ok a ∧ a.val = |c.val| := by
  unfold abs_i64
  by_cases hc : c < 0#i64
  · rw [if_pos hc]
    have hcneg : (↑c : ℤ) < 0 := by
      have : (↑c : ℤ) < (↑(0#i64) : ℤ) := by exact_mod_cast hc
      simpa using this
    have hb1 : -(2^63 : ℤ) ≤ -(↑c : ℤ) := by linarith
    have hb2 : -(↑c : ℤ) < (2^63 : ℤ) := by linarith
    obtain ⟨r, hr⟩ := exists_i64_coe_eq (-(↑c : ℤ)) hb1 hb2
    have hsub : (0#i64 - c) = ok r := by
      apply i64_sub (0#i64) c r
      rw [hr]; simp
    rw [hsub]
    refine ⟨r, rfl, ?_⟩
    show (↑r : ℤ) = |↑c|
    rw [hr, abs_of_neg hcneg]
  · rw [if_neg hc]
    have hcnn : 0 ≤ (↑c : ℤ) := by
      have h0 : (0#i64 : Std.I64) ≤ c := not_lt.mp hc
      have : (↑(0#i64) : ℤ) ≤ (↑c : ℤ) := by exact_mod_cast h0
      simpa using this
    exact ⟨c, rfl, by rw [abs_of_nonneg hcnn]⟩

/-- `dfs (Node c Null Null)` produces `[0, c]`. -/
theorem dfs_node_cc (c : Std.I64) :
    ∃ w, dfs (Tree.Node c Tree.Null Tree.Null) = ok w ∧ w.val = [(0#i64), c] := by
  obtain ⟨wl, hwl, hwlval⟩ := dfs_null
  have hlen0 : List.length (alloc.vec.Vec.new Std.I64).val + 1 ≤ 4294967295 := by
    show List.length ([] : List Std.I64) + 1 ≤ 4294967295
    norm_num
  obtain ⟨w2, hw2, hw2val⟩ := push_reduce (alloc.vec.Vec.new Std.I64) (0#i64) hlen0
  have hlen2 : List.length w2.val + 1 ≤ 4294967295 := by rw [hw2val]; norm_num
  obtain ⟨w4, hw4, hw4val⟩ := push_reduce w2 c hlen2
  refine ⟨w4, ?_, ?_⟩
  · unfold dfs
    rw [hwl]
    simp only [Std.pure_bind]
    rw [index_from_val wl [(0#i64), (0#i64)] hwlval 0#usize,
        index_from_val wl [(0#i64), (0#i64)] hwlval 1#usize]
    norm_num [List.getElem?_cons]
    have e1 : ((0#i64 : Std.I64) - 0#i64) = ok (0#i64) := by apply i64_sub; simp
    have e3 : ((0#i64 : Std.I64) + 0#i64) = ok (0#i64) := by apply i64_add; simp
    have e4 : ((c : Std.I64) + 0#i64) = ok c := by apply i64_add; simp
    simp only [e1, abs_i64_zero, e3, e4, Std.pure_bind]
    rw [hw2, Std.pure_bind, hw4]
  · rw [hw4val, hw2val]
    show ([] : List Std.I64) ++ [0#i64] ++ [c] = [(0#i64), c]
    rfl

/-- `find_tilt` on the shape `Node v (Node c Null Null) Null` returns `abs_i64 c`. -/
theorem find_tilt_shape1 (v c : Std.I64)
    (hclo : -(1000 : ℤ) ≤ (↑c : ℤ)) (hchi : (↑c : ℤ) ≤ (1000 : ℤ))
    (hvlo : -(1000 : ℤ) ≤ (↑v : ℤ)) (hvhi : (↑v : ℤ) ≤ (1000 : ℤ)) :
    ∃ a : Std.I64, abs_i64 c = ok a ∧
      find_tilt (Tree.Node v (Tree.Node c Tree.Null Tree.Null) Tree.Null) = ok a ∧
      a.val = |c.val| := by
  have hclo : -(2^63 : ℤ) < (↑c : ℤ) := by norm_num; linarith
  have hchi : (↑c : ℤ) < (2^63 : ℤ) := by norm_num; linarith
  obtain ⟨a, ha, hav⟩ := abs_i64_val c hclo hchi
  obtain ⟨wl, hwl, hwlval⟩ := dfs_node_cc c
  obtain ⟨wr, hwr, hwrval⟩ := dfs_null
  have hbridge : (2:ℤ)^(64-1) = 2^63 := by norm_num
  obtain ⟨vc, hvc⟩ := exists_i64_coe_eq ((↑v : ℤ) + ↑c)
    (by rw [hbridge]; linarith)
    (by rw [hbridge]; linarith)
  refine ⟨a, ha, ?_, hav⟩
  have hlen0 : List.length (alloc.vec.Vec.new Std.I64).val + 1 ≤ 4294967295 := by
    show List.length ([] : List Std.I64) + 1 ≤ 4294967295
    norm_num
  obtain ⟨wA, hwA, hwAval⟩ := push_reduce (alloc.vec.Vec.new Std.I64) a hlen0
  have hlenB : List.length wA.val + 1 ≤ 4294967295 := by rw [hwAval]; norm_num
  obtain ⟨wB, hwB, hwBval⟩ := push_reduce wA vc hlenB
  unfold find_tilt dfs
  rw [hwl, hwr]
  simp only [Std.pure_bind]
  rw [index_from_val wl [(0#i64), c] hwlval 0#usize,
      index_from_val wl [(0#i64), c] hwlval 1#usize,
      index_from_val wr [(0#i64), (0#i64)] hwrval 0#usize,
      index_from_val wr [(0#i64), (0#i64)] hwrval 1#usize]
  norm_num [List.getElem?_cons]
  rw [show ((c : Std.I64) - 0#i64) = ok c by apply i64_sub; simp]
  simp only [Std.pure_bind]
  rw [ha]
  simp only [Std.pure_bind]
  rw [show ((a : Std.I64) + 0#i64) = ok a from (by apply i64_add; simp)]
  simp only [Std.pure_bind]
  rw [show ((a : Std.I64) + 0#i64) = ok a from (by apply i64_add; simp)]
  simp only [Std.pure_bind]
  rw [show ((v : Std.I64) + c) = ok vc by apply i64_add; exact hvc]
  simp only [Std.pure_bind]
  rw [show ((vc : Std.I64) + 0#i64) = ok vc by apply i64_add; simp]
  simp only [Std.pure_bind]
  rw [hwA, Std.pure_bind, hwB, Std.pure_bind]
  show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) wB 0#usize = ok a
  rw [index_from_val wB [a, vc] (by rw [hwBval, hwAval]; rfl) 0#usize]
  norm_num [List.getElem?_cons]

/-- `find_tilt` on the shape `Node v Null (Node c Null Null)` returns `|c|`. -/
theorem find_tilt_shape2 (v c : Std.I64)
    (hclo : -(1000 : ℤ) ≤ (↑c : ℤ)) (hchi : (↑c : ℤ) ≤ (1000 : ℤ))
    (hvlo : -(1000 : ℤ) ≤ (↑v : ℤ)) (hvhi : (↑v : ℤ) ≤ (1000 : ℤ)) :
    ∃ a : Std.I64, find_tilt (Tree.Node v Tree.Null (Tree.Node c Tree.Null Tree.Null))
      = ok a ∧ a.val = |c.val| := by
  have hclo' : -(2^63 : ℤ) < (↑c : ℤ) := by norm_num; linarith
  have hhi' : (↑c : ℤ) < (2^63 : ℤ) := by norm_num; linarith
  have hbridge : (2:ℤ)^(64-1) = 2^63 := by norm_num
  obtain ⟨wl, hwl, hwlval⟩ := dfs_null
  obtain ⟨wr, hwr, hwrval⟩ := dfs_node_cc c
  obtain ⟨nc, hnc⟩ := exists_i64_coe_eq (-(↑c : ℤ))
    (by rw [hbridge]; linarith)
    (by rw [hbridge]; linarith)
  obtain ⟨a, ha, hav⟩ := abs_i64_val nc (by rw [hbridge]; linarith)
    (by rw [hbridge]; linarith)
  have hav' : a.val = |c.val| := by
    rw [hav, hnc]; simp
  obtain ⟨vc, hvc⟩ := exists_i64_coe_eq ((↑v : ℤ) + ↑c)
    (by rw [hbridge]; linarith)
    (by rw [hbridge]; linarith)
  refine ⟨a, ?_, hav'⟩
  have hlen0 : List.length (alloc.vec.Vec.new Std.I64).val + 1 ≤ 4294967295 := by
    show List.length ([] : List Std.I64) + 1 ≤ 4294967295
    norm_num
  obtain ⟨wA, hwA, hwAval⟩ := push_reduce (alloc.vec.Vec.new Std.I64) a hlen0
  have hlenB : List.length wA.val + 1 ≤ 4294967295 := by rw [hwAval]; norm_num
  obtain ⟨wB, hwB, hwBval⟩ := push_reduce wA vc hlenB
  unfold find_tilt dfs
  rw [hwl, hwr]
  simp only [Std.pure_bind]
  rw [index_from_val wl [(0#i64), (0#i64)] hwlval 0#usize,
      index_from_val wl [(0#i64), (0#i64)] hwlval 1#usize,
      index_from_val wr [(0#i64), c] hwrval 0#usize,
      index_from_val wr [(0#i64), c] hwrval 1#usize]
  norm_num [List.getElem?_cons]
  rw [show ((0#i64 : Std.I64) - c) = ok nc by apply i64_sub; simp [hnc]]
  simp only [Std.pure_bind]
  rw [ha]
  simp only [Std.pure_bind]
  rw [show ((a : Std.I64) + 0#i64) = ok a from (by apply i64_add; simp)]
  simp only [Std.pure_bind]
  rw [show ((a : Std.I64) + 0#i64) = ok a from (by apply i64_add; simp)]
  simp only [Std.pure_bind]
  rw [show ((v : Std.I64) + 0#i64) = ok v by apply i64_add; simp]
  simp only [Std.pure_bind]
  rw [show ((v : Std.I64) + c) = ok vc by apply i64_add; exact hvc]
  simp only [Std.pure_bind]
  rw [hwA, Std.pure_bind, hwB, Std.pure_bind]
  show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) wB 0#usize = ok a
  rw [index_from_val wB [a, vc] (by rw [hwBval, hwAval]; rfl) 0#usize]
  norm_num [List.getElem?_cons]

end Aegis.FindTilt.Probe

end -- Aegis.FindTilt.Code.Helpers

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
    rcases hroot with hroot | hroot
    · subst hroot
      -- unfold `values_bounded` on this concrete tree
      have hvb : -1000 ≤ v.val ∧ v.val ≤ 1000 := hb.1
      have hcb : -1000 ≤ c.val ∧ c.val ≤ 1000 := hb.2.1.1
      obtain ⟨a, _, hav, hcval⟩ := Aegis.FindTilt.Probe.find_tilt_shape1 v c hcb.1 hcb.2 hvb.1 hvb.2
      exact ⟨a, hav, hcval⟩
    · subst hroot
      have hvb : -1000 ≤ v.val ∧ v.val ≤ 1000 := hb.1
      have hcb : -1000 ≤ c.val ∧ c.val ≤ 1000 := hb.2.2.1
      obtain ⟨a, ha, hav⟩ := Aegis.FindTilt.Probe.find_tilt_shape2 v c hcb.1 hcb.2 hvb.1 hvb.2
      exact ⟨a, ha, hav⟩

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
    sorry

  theorem spec_15_neg :
      ¬ (∀ (root : Tree) (v a b : Std.I64) (hb : values_bounded root)
        (hn : node_count root ≤ 10000)
        (hroot : root =
          Tree.Node v (Tree.Node a Tree.Null Tree.Null) (Tree.Node b Tree.Null Tree.Null)), ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = |a.val - b.val|) := by
    sorry

  end AegisSpec.FindTilt
