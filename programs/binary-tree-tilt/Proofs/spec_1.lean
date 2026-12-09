import Aegis.FindTilt.Code.Funs

/-
Proof of `spec_1` (binary-tree-tilt).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.FindTilt.AuxLib

/-!
Auxiliary computation lemmas for the `find_tilt` DFS implementation.
-/

open Aeneas Aeneas.Std Result
open _root_.Aegis.FindTilt

namespace Aegis.FindTiltAux

/-- The value of the anonymous `I64` constructor equals the integer, within range. -/
theorem mk_val (n : ℤ) (h1 : -2 ^ 63 ≤ n) (h2 : n ≤ 2 ^ 63 - 1) :
    ((⟨n⟩ : Std.I64)).val = n := by
  have h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ n ∧ n < 2 ^ (IScalarTy.I64.numBits - 1) := by
    rw [show IScalarTy.I64.numBits = 64 from rfl]
    have e1 : (2:ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
    constructor
    · rw [e1]; linarith
    · rw [e1]; linarith
  exact Aeneas.Std.I64.ofInt_val_eq h

/-- Equality of `Std.I64` elements follows from equality of their value fields. -/
theorem i64_ext {a b : Std.I64} (h : a.val = b.val) : a = b :=
  IScalar.val_eq_imp a b h

/-- A value bounded in absolute value by `10^7` lies in the `I64` range. -/
theorem in_i64_range_small (x : ℤ) (h1 : -(10000000 : ℤ) ≤ x) (h2 : x ≤ 10000000) :
    -2 ^ 63 ≤ x ∧ x ≤ 2 ^ 63 - 1 := by
  have e1 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
  constructor
  · rw [e1]; linarith
  · rw [e1]; linarith

/-- A value bounded in absolute value by `3·10^7` lies in the `I64` range. -/
theorem in_i64_range_med (x : ℤ) (h1 : -(30000000 : ℤ) ≤ x) (h2 : x ≤ 30000000) :
    -2 ^ 63 ≤ x ∧ x ≤ 2 ^ 63 - 1 := by
  have e1 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
  constructor
  · rw [e1]; linarith
  · rw [e1]; linarith

/-- A value bounded in absolute value by `3·10^11` lies in the `I64` range. -/
theorem in_i64_range_big (x : ℤ) (h1 : -(300000000000 : ℤ) ≤ x) (h2 : x ≤ 300000000000) :
    -2 ^ 63 ≤ x ∧ x ≤ 2 ^ 63 - 1 := by
  have e1 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
  constructor
  · rw [e1]; linarith
  · rw [e1]; linarith

/-- A value bounded in absolute value by `5·10^11` lies in the `I64` range. -/
theorem in_i64_range_xbig (x : ℤ) (h1 : -(500000000000 : ℤ) ≤ x) (h2 : x ≤ 500000000000) :
    -2 ^ 63 ≤ x ∧ x ≤ 2 ^ 63 - 1 := by
  have e1 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
  constructor
  · rw [e1]; linarith
  · rw [e1]; linarith

/-- A value bounded in absolute value by `2·10^11` lies in the `I64` range. -/
theorem in_i64_range_large (x : ℤ) (h1 : -(200000000000 : ℤ) ≤ x) (h2 : x ≤ 200000000000) :
    -2 ^ 63 ≤ x ∧ x ≤ 2 ^ 63 - 1 := by
  have e1 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
  constructor
  · rw [e1]; linarith
  · rw [e1]; linarith

/-- Capacity bound: any vector built in the DFS has length ≤ 2, well within `U32.max`. -/
theorem two_le_u32max : (2 : Nat) ≤ U32.max := by
  rw [U32.max_eq]; norm_num

/-- A push on a vector whose length+1 ≤ U32.max succeeds and yields the concatenated list. -/
theorem push_eq_ok {α : Type} (v : alloc.vec.Vec α) (x : α)
    (h : (↑v : List α).length + 1 ≤ U32.max) :
    ∃ w : alloc.vec.Vec α,
      alloc.vec.Vec.push v x = ok w ∧ (↑w : List α) = (↑v : List α).concat x := by
  have hcond : (decide ((↑v : List α).length + 1 ≤ U32.max) ||
      decide ((↑v : List α).length + 1 ≤ Usize.max)) = true := by
    rw [Bool.or_eq_true]; left; rw [decide_eq_true_eq]; exact h
  unfold alloc.vec.Vec.push
  rw [dif_pos hcond]
  exact ⟨_, rfl, alloc.vec.Vec.from_val _ _⟩

/-- Reading an index of a well-formed vector returns the element at that position. -/
theorem index_eq (v : alloc.vec.Vec Std.I64) (i : Usize)
    (h : (i : Nat) < (↑v : List Std.I64).length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
      = ok ((↑v : List Std.I64)[(i : Nat)]!) := by
  unfold alloc.vec.Vec.index
  show (v.slice).index_usize i = _
  unfold Aeneas.Std.Slice.index_usize
  have hval : (v.slice)[(i:Nat)]? = some ((↑v : List Std.I64)[(i:Nat)]!) := by
    show ((↑(v.slice) : List Std.I64))[(i:Nat)]? = some _
    rw [show ((↑(v.slice) : List Std.I64)) = (↑v : List Std.I64) from rfl]
    rw [List.getElem?_eq_getElem h, List.Inhabited_getElem_eq_getElem! _ _ h]
  rw [show (v.slice)[i]? = (v.slice)[(i:Nat)]? from rfl, hval]

/-- Subtraction of two `Std.I64` values succeeds and yields their integer difference,
    provided the difference lies in the `I64` range. -/
theorem sub_ok (a b : Std.I64)
    (h : -2 ^ 63 ≤ a.val - b.val ∧ a.val - b.val < 2 ^ 63) :
    ∃ v : Std.I64,
      @HSub.hSub Std.I64 Std.I64 (Result Std.I64) (instHSubIScalarResult) a b = ok v
        ∧ v.val = a.val - b.val := by
  refine ⟨Aeneas.Std.I64.ofIntCore (a.val - b.val)
      (by rw [show IScalarTy.I64.numBits = 64 from rfl]; exact h), ?_, ?_⟩
  · show ofOption (IScalar.tryMkOpt IScalarTy.I64 (a.val - b.val)) Error.integerOverflow = _
    unfold IScalar.tryMkOpt
    rw [dif_pos (by
      unfold IScalar.check_bounds
      rw [show IScalarTy.I64.numBits = 64 from rfl, decide_eq_true_eq]; omega)]
    rfl
  · exact Aeneas.Std.I64.ofInt_val_eq (by rw [show IScalarTy.I64.numBits = 64 from rfl]; exact h)

/-- Addition of two `Std.I64` values succeeds and yields their integer sum,
    provided the sum lies in the `I64` range. -/
theorem add_ok (a b : Std.I64)
    (h : -2 ^ 63 ≤ a.val + b.val ∧ a.val + b.val < 2 ^ 63) :
    ∃ v : Std.I64,
      @HAdd.hAdd Std.I64 Std.I64 (Result Std.I64) (instHAddIScalarResult) a b = ok v
        ∧ v.val = a.val + b.val := by
  refine ⟨Aeneas.Std.I64.ofIntCore (a.val + b.val)
      (by rw [show IScalarTy.I64.numBits = 64 from rfl]; exact h), ?_, ?_⟩
  · show ofOption (IScalar.tryMkOpt IScalarTy.I64 (a.val + b.val)) Error.integerOverflow = _
    unfold IScalar.tryMkOpt
    rw [dif_pos (by
      unfold IScalar.check_bounds
      rw [show IScalarTy.I64.numBits = 64 from rfl, decide_eq_true_eq]; omega)]
    rfl
  · exact Aeneas.Std.I64.ofInt_val_eq (by rw [show IScalarTy.I64.numBits = 64 from rfl]; exact h)

/-- `abs_i64` always succeeds and its result has value the absolute value of the argument's value,
    provided the argument lies strictly inside the `I64` range (so that `-x` also fits). -/
theorem abs_i64_eq (x : Std.I64) (hb : -2 ^ 63 < x.val ∧ x.val < 2 ^ 63) :
    ∃ d : Std.I64, abs_i64 x = ok d ∧ d.val = |x.val| := by
  unfold abs_i64
  by_cases hx : x < 0#i64
  · rw [if_pos hx]
    have hzero : (0#i64 : Std.I64).val = 0 := Aeneas.Std.I64.ofInt_val_eq (by
      rw [show IScalarTy.I64.numBits = 64 from rfl]
      constructor <;> norm_num)
    have hxval : x.val < 0 := by
      by_contra hc
      have h0 : (0#i64 : Std.I64) ≤ x := (IScalar.le_equiv 0#i64 x).mpr (by rw [hzero]; omega)
      exact absurd h0 (not_le.mpr hx)
    obtain ⟨v, hv, hvval⟩ := sub_ok (Aeneas.Std.I64.ofInt 0 (by
      rw [show Aeneas.Std.IScalar.cMin IScalarTy.I64 = -2 ^ 63 from rfl,
          show Aeneas.Std.IScalar.cMax IScalarTy.I64 = 2 ^ 63 - 1 from rfl]
      constructor <;> norm_num)) x
      (by
        obtain ⟨hb1, hb2⟩ := hb
        have hz : (Aeneas.Std.I64.ofInt 0 : Std.I64).val = 0 := by norm_num
        rw [hz]
        have e1 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
        rw [e1] at hb1 hb2 ⊢
        refine ⟨by linarith, by linarith⟩)
    refine ⟨v, hv, ?_⟩
    rw [hvval, hzero, abs_of_neg hxval]
    norm_num
  · rw [if_neg hx]
    refine ⟨x, rfl, ?_⟩
    have hxval : 0 ≤ x.val := by
      by_contra hc
      push_neg at hc
      exact hx (IScalar.lt_imp x 0#i64 (by simpa using hc))
    rw [abs_of_nonneg hxval]

end Aegis.FindTiltAux

end -- Aegis.FindTilt.AuxLib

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

 /-- Bound on `subtree_sum`: `|subtree_sum t| ≤ 1000 * node_count t`. -/
  theorem subtree_sum_abs_bound (t : Tree) (hb : values_bounded t) :
      |subtree_sum t| ≤ 1000 * (node_count t : Int) := by
    induction t with
    | Null => simp [subtree_sum, node_count]
    | Node v l r ihl ihr =>
      obtain ⟨hv, hbl, hbr⟩ := hb
      simp only [subtree_sum, node_count]
      rw [abs_le]
      obtain ⟨hl1, hl2⟩ := abs_le.mp (ihl hbl)
      obtain ⟨hr1, hr2⟩ := abs_le.mp (ihr hbr)
      have hv1 : -1000 ≤ v.val := hv.1
      have hv2 : v.val ≤ 1000 := hv.2
      constructor <;> push_cast <;> nlinarith [hl1, hl2, hr1, hr2, hv1, hv2]
 /-- Bound on `total_tilt`: `|total_tilt t| ≤ 2000 * (node_count t)^2`. -/
  theorem total_tilt_abs_bound (t : Tree) (hb : values_bounded t) :
      |total_tilt t| ≤ 2000 * ((node_count t : Int))^2 := by
    induction t with
    | Null => simp [total_tilt, node_count]
    | Node v l r ihl ihr =>
      obtain ⟨hv, hbl, hbr⟩ := hb
      have hcl := ihl hbl
      have hcr := ihr hbr
      -- tilt of this node = |subtree_sum l - subtree_sum r|
      have htilt2 := subtree_sum_abs_bound l hbl
      have hsr := subtree_sum_abs_bound r hbr
      have htilt_upper : tilt (Tree.Node v l r) ≤ 1000 * (node_count l : Int) + 1000 * (node_count r : Int) := by
        simp only [tilt]
        have hsl := subtree_sum_abs_bound l hbl
        have hsr := subtree_sum_abs_bound r hbr
        calc |subtree_sum l - subtree_sum r| ≤ |subtree_sum l| + |subtree_sum r| := abs_sub _ _
          _ ≤ 1000 * (node_count l : Int) + 1000 * (node_count r : Int) := by linarith
      have htilt_nonneg : 0 ≤ tilt (Tree.Node v l r) := by
        simp only [tilt]; positivity
      simp only [total_tilt, node_count]
      rw [abs_le]
      obtain ⟨hl1, hl2⟩ := abs_le.mp hcl
      obtain ⟨hr1, hr2⟩ := abs_le.mp hcr
      have hc : (1 + node_count l + node_count r : Nat) = (node_count l + node_count r + 1 : Nat) := by ring
      constructor
      · push_cast
        nlinarith [htilt_upper, htilt_nonneg, hl1, hl2, hr1, hr2, Nat.zero_le (node_count l), Nat.zero_le (node_count r)]
      · push_cast
        nlinarith [htilt_upper, htilt_nonneg, hl1, hl2, hr1, hr2, Nat.zero_le (node_count l), Nat.zero_le (node_count r)]
  open Aegis.FindTiltAux in
  /-- The DFS program, run on `node`, returns a two-element vector
      `[total_tilt node, subtree_sum node]`. -/
  theorem dfs_eq (node : Tree) (hb : values_bounded node) (hn : node_count node ≤ 10000) :
      ∃ w : alloc.vec.Vec Std.I64,
        dfs node = ok w ∧
          (↑w : List Std.I64) = [(⟨total_tilt node⟩ : Std.I64), (⟨subtree_sum node⟩ : Std.I64)] := by
    induction node with
    | Null =>
      simp only [dfs]
      have hn : ((↑(alloc.vec.Vec.new Std.I64) : List Std.I64).length + 1 ≤ U32.max) := by
        show (0 + 1 ≤ U32.max); have := two_le_u32max; omega
      obtain ⟨w1, hw1, hl1⟩ := push_eq_ok (alloc.vec.Vec.new Std.I64) (0#i64) hn
      have hn2 : ((↑w1 : List Std.I64).length + 1 ≤ U32.max) := by
        rw [hl1]
        show (([0#i64] : List Std.I64).length + 1 ≤ U32.max)
        simp only [List.length_cons, List.length_nil]; have := two_le_u32max; omega
      obtain ⟨w2, hw2, hl2⟩ := push_eq_ok w1 (0#i64) hn2
      refine ⟨w2, ?_, ?_⟩
      · rw [hw1, bind_ok]; exact hw2
      · rw [hl2, hl1]
        show (([0#i64] : List Std.I64).concat (0#i64)) = [(⟨total_tilt Tree.Null⟩ : Std.I64), (⟨subtree_sum Tree.Null⟩ : Std.I64)]
        simp only [total_tilt, subtree_sum]
        rfl
    | Node value left right ihl ihr =>
      obtain ⟨hv, hbl, hbr⟩ := hb
      have hcl10 : node_count left ≤ 10000 := by
        simp only [node_count] at hn ⊢; omega
      have hcr10 : node_count right ≤ 10000 := by
        simp only [node_count] at hn ⊢; omega
      obtain ⟨lv, hlv, hlvlist⟩ := ihl hbl hcl10
      obtain ⟨rv, hrv, hrvlist⟩ := ihr hbr hcr10
      simp only [dfs]
      rw [hlv, hrv, bind_ok, bind_ok]
      -- lengths of lv, rv are 2
      have hlvl : (↑lv : List Std.I64).length = 2 := by rw [hlvlist]; rfl
      have hrvl : (↑rv : List Std.I64).length = 2 := by rw [hrvlist]; rfl
      -- index computations
      have il0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) lv 0#usize
          = ok (⟨total_tilt left⟩ : Std.I64) := by
        rw [index_eq lv 0#usize (by rw [hlvl, show ((0#usize:Usize):Nat)=0 from rfl]; exact Nat.zero_lt_two)]
        rw [hlvlist]
        rfl
      have il1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) lv 1#usize
          = ok (⟨subtree_sum left⟩ : Std.I64) := by
        rw [index_eq lv 1#usize (by rw [hlvl, show ((1#usize:Usize):Nat)=1 from rfl]; omega)]
        rw [hlvlist]
        rfl
      have ir0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) rv 0#usize
          = ok (⟨total_tilt right⟩ : Std.I64) := by
        rw [index_eq rv 0#usize (by rw [hrvl, show ((0#usize:Usize):Nat)=0 from rfl]; exact Nat.zero_lt_two)]
        rw [hrvlist]
        rfl
      have ir1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) rv 1#usize
          = ok (⟨subtree_sum right⟩ : Std.I64) := by
        rw [index_eq rv 1#usize (by rw [hrvl, show ((1#usize:Usize):Nat)=1 from rfl]; omega)]
        rw [hrvlist]
        rfl
      rw [il0, il1, ir0, ir1, bind_ok, bind_ok, bind_ok, bind_ok]
      -- Abbreviations
      set Sl : Std.I64 := (⟨subtree_sum left⟩ : Std.I64) with hSl
      set Sr : Std.I64 := (⟨subtree_sum right⟩ : Std.I64) with hSr
      set Tl : Std.I64 := (⟨total_tilt left⟩ : Std.I64) with hTl
      set Tr : Std.I64 := (⟨total_tilt right⟩ : Std.I64) with hTr
      -- numeric bounds
      have e63 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
      have hSlb := subtree_sum_abs_bound left hbl
      have hSrb := subtree_sum_abs_bound right hbr
      have hTlb := total_tilt_abs_bound left hbl
      have hTrb := total_tilt_abs_bound right hbr
      have hc_l : (0:ℤ) ≤ (node_count left : Int) := by exact_mod_cast Nat.zero_le _
      have hc_r : (0:ℤ) ≤ (node_count right : Int) := by exact_mod_cast Nat.zero_le _
      obtain ⟨hsl1, hsl2⟩ := abs_le.mp hSlb
      obtain ⟨hsr1, hsr2⟩ := abs_le.mp hSrb
      obtain ⟨htl1, htl2⟩ := abs_le.mp hTlb
      obtain ⟨htr1, htr2⟩ := abs_le.mp hTrb
      -- concrete node-count bounds
      have hcl10N : node_count left ≤ 10000 := by
        simp only [node_count] at hn ⊢; omega
      have hcr10N : node_count right ≤ 10000 := by
        simp only [node_count] at hn ⊢; omega
      have hcl10 : (node_count left : Int) ≤ 10000 := by exact_mod_cast hcl10N
      have hcr10 : (node_count right : Int) ≤ 10000 := by exact_mod_cast hcr10N
      -- concrete value-range facts (within ±10^7)
      have hprod_l : (1000 : ℤ) * (node_count left : Int) ≤ 10000000 := by linarith [hcl10]
      have hprod_r : (1000 : ℤ) * (node_count right : Int) ≤ 10000000 := by linarith [hcr10]
      have hsl_lo : -(10000000 : ℤ) ≤ subtree_sum left := by linarith [hsl1, hprod_l]
      have hsl_hi : subtree_sum left ≤ 10000000 := by linarith [hsl2, hprod_l]
      have hsr_lo : -(10000000 : ℤ) ≤ subtree_sum right := by linarith [hsr1, hprod_r]
      have hsr_hi : subtree_sum right ≤ 10000000 := by linarith [hsr2, hprod_r]
      -- concrete value-range facts for tilts (within ±2·10^11)
      have hncsq_l : ((node_count left : Int))^2 ≤ 100000000 := by nlinarith [hc_l, hcl10]
      have hncsq_r : ((node_count right : Int))^2 ≤ 100000000 := by nlinarith [hc_r, hcr10]
      have htl_lo : -(200000000000 : ℤ) ≤ total_tilt left := by
        nlinarith [htl1, hncsq_l]
      have htl_hi : total_tilt left ≤ 200000000000 := by
        nlinarith [htl2, hncsq_l]
      have htr_lo : -(200000000000 : ℤ) ≤ total_tilt right := by
        nlinarith [htr1, hncsq_r]
      have htr_hi : total_tilt right ≤ 200000000000 := by
        nlinarith [htr2, hncsq_r]
      -- value equations for the Sl, Sr, Tl, Tr coercions
      have vSl : Sl.val = subtree_sum left := by
        rw [hSl]; exact Aegis.FindTiltAux.mk_val _
          (Aegis.FindTiltAux.in_i64_range_small _ hsl_lo hsl_hi).1
          (Aegis.FindTiltAux.in_i64_range_small _ hsl_lo hsl_hi).2
      have vSr : Sr.val = subtree_sum right := by
        rw [hSr]; exact Aegis.FindTiltAux.mk_val _
          (Aegis.FindTiltAux.in_i64_range_small _ hsr_lo hsr_hi).1
          (Aegis.FindTiltAux.in_i64_range_small _ hsr_lo hsr_hi).2
      have vTl : Tl.val = total_tilt left := by
        rw [hTl]; exact Aegis.FindTiltAux.mk_val _
          (Aegis.FindTiltAux.in_i64_range_large _ htl_lo htl_hi).1
          (Aegis.FindTiltAux.in_i64_range_large _ htl_lo htl_hi).2
      have vTr : Tr.val = total_tilt right := by
        rw [hTr]; exact Aegis.FindTiltAux.mk_val _
          (Aegis.FindTiltAux.in_i64_range_large _ htr_lo htr_hi).1
          (Aegis.FindTiltAux.in_i64_range_large _ htr_lo htr_hi).2
      -- bound on the absolute difference
      have hdabs : |subtree_sum left - subtree_sum right| ≤ 20000000 := by
        rw [abs_le]; constructor <;> linarith [hsl_lo, hsl_hi, hsr_lo, hsr_hi]
      -- 1. subtraction i = Sl - Sr  (abs_i64 needs strict range)
      obtain ⟨iV, hi, hiV⟩ := sub_ok Sl Sr
        (by
          rw [vSl, vSr]
          have hb := Aegis.FindTiltAux.in_i64_range_med (subtree_sum left - subtree_sum right)
            (by linarith [hsl_lo, hsl_hi, hsr_lo, hsr_hi])
            (by linarith [hsl_lo, hsl_hi, hsr_lo, hsr_hi])
          constructor
          · linarith [hb.1]
          · linarith [hb.2])
      -- 2. abs
      obtain ⟨diffV, hdiff, hdiffV⟩ := abs_i64_eq iV
        (by
          rw [hiV, vSl, vSr]
          have hb := Aegis.FindTiltAux.in_i64_range_med (subtree_sum left - subtree_sum right)
            (by linarith [hsl_lo, hsl_hi, hsr_lo, hsr_hi])
            (by linarith [hsl_lo, hsl_hi, hsr_lo, hsr_hi])
          constructor <;> linarith [hb.1, hb.2])
      -- 3. i1 = diff + Tl
      obtain ⟨i1V, hi1, hi1V⟩ := add_ok diffV Tl
        (by
          rw [hdiffV, hiV, vSl, vSr, vTl]
          have hb := Aegis.FindTiltAux.in_i64_range_big
            (|subtree_sum left - subtree_sum right| + total_tilt left)
            (by linarith [hdabs, htl_lo, htl_hi, abs_nonneg (subtree_sum left - subtree_sum right)])
            (by linarith [hdabs, htl_lo, htl_hi, abs_nonneg (subtree_sum left - subtree_sum right)])
          constructor <;> linarith [hb.1, hb.2])
      -- 4. i2 = i1 + Tr
      obtain ⟨i2V, hi2, hi2V⟩ := add_ok i1V Tr
        (by
          rw [hi1V, hdiffV, hiV, vSl, vSr, vTr, vTl]
          have hb := Aegis.FindTiltAux.in_i64_range_xbig
            (|subtree_sum left - subtree_sum right| + total_tilt left + total_tilt right)
            (by linarith [hdabs, htl_lo, htl_hi, htr_lo, htr_hi, abs_nonneg (subtree_sum left - subtree_sum right)])
            (by linarith [hdabs, htl_lo, htl_hi, htr_lo, htr_hi, abs_nonneg (subtree_sum left - subtree_sum right)])
          constructor <;> linarith [hb.1, hb.2])
      -- 5. i3 = value + Sl
      obtain ⟨i3V, hi3, hi3V⟩ := add_ok value Sl
        (by
          rw [vSl]
          have hb := Aegis.FindTiltAux.in_i64_range_med (value.val + subtree_sum left)
            (by linarith [hv.1, hsl_lo]) (by linarith [hv.2, hsl_hi])
          constructor <;> linarith [hb.1, hb.2])
      -- 6. i4 = i3 + Sr
      obtain ⟨i4V, hi4, hi4V⟩ := add_ok i3V Sr
        (by
          rw [hi3V, vSl, vSr]
          have hb := Aegis.FindTiltAux.in_i64_range_med (value.val + subtree_sum left + subtree_sum right)
            (by linarith [hv.1, hsl_lo, hsr_lo]) (by linarith [hv.2, hsl_hi, hsr_hi])
          constructor <;> linarith [hb.1, hb.2])
      -- bounds on node counts for the push step
      have hc2 : ((node_count left : Int) + (node_count right : Int)) ≤ 10000 := by
        have : node_count left + node_count right ≤ node_count (Tree.Node value left right) := by
          simp only [node_count]; omega
        have hbnd := hn
        omega
      -- 7. push i2
      have hp2 : ((↑(alloc.vec.Vec.new Std.I64) : List Std.I64).length + 1 ≤ U32.max) := by
        show (0 + 1 ≤ U32.max); have := two_le_u32max; omega
      obtain ⟨w2, hw2, hw2l⟩ := push_eq_ok (alloc.vec.Vec.new Std.I64) i2V hp2
      -- 8. push i4
      have hp4 : ((↑w2 : List Std.I64).length + 1 ≤ U32.max) := by
        rw [hw2l]; show (([i2V] : List Std.I64).length + 1 ≤ U32.max)
        simp only [List.length_cons, List.length_nil]; have := two_le_u32max; omega
      obtain ⟨w3, hw3, hw3l⟩ := push_eq_ok w2 i4V hp4
      -- assemble
      refine ⟨w3, ?_, ?_⟩
      · -- reduce the do-block
        rw [hi, bind_ok, hdiff, bind_ok, hi1, bind_ok, hi2, bind_ok, hw2, bind_ok, hi3, bind_ok, hi4, bind_ok, hw3]
      · -- list equality
        rw [hw3l, hw2l]
        show ([i2V, i4V] : List Std.I64) = [(⟨total_tilt (Tree.Node value left right)⟩ : Std.I64), (⟨subtree_sum (Tree.Node value left right)⟩ : Std.I64)]
        have e2 : i2V = (⟨total_tilt (Tree.Node value left right)⟩ : Std.I64) := by
          have hnode : total_tilt (Tree.Node value left right)
              = |subtree_sum left - subtree_sum right| + total_tilt left + total_tilt right := by
            simp only [total_tilt, tilt]
          have hbnd := Aegis.FindTiltAux.in_i64_range_xbig
            (|subtree_sum left - subtree_sum right| + total_tilt left + total_tilt right)
            (by have := e63; linarith [hdabs, htl_lo, htl_hi, htr_lo, htr_hi, abs_nonneg (subtree_sum left - subtree_sum right)])
            (by have := e63; linarith [hdabs, htl_lo, htl_hi, htr_lo, htr_hi, abs_nonneg (subtree_sum left - subtree_sum right)])
          have hv2 : i2V.val = (⟨total_tilt (Tree.Node value left right)⟩ : Std.I64).val := by
            rw [hnode]
            rw [hi2V, hi1V, hdiffV, hiV, vTr, vTl, vSl, vSr]
            exact (Aegis.FindTiltAux.mk_val _ hbnd.1 hbnd.2).symm
          exact Aegis.FindTiltAux.i64_ext hv2
        have e4 : i4V = (⟨subtree_sum (Tree.Node value left right)⟩ : Std.I64) := by
          have hnode : subtree_sum (Tree.Node value left right)
              = value.val + subtree_sum left + subtree_sum right := by
            simp only [subtree_sum]
          have hbnd := Aegis.FindTiltAux.in_i64_range_med
            (value.val + subtree_sum left + subtree_sum right)
            (by have := e63; linarith [hv.1, hsl_lo, hsr_lo])
            (by have := e63; linarith [hv.2, hsl_hi, hsr_hi])
          have hv4 : i4V.val = (⟨subtree_sum (Tree.Node value left right)⟩ : Std.I64).val := by
            rw [hnode]
            rw [hi4V, hi3V, vSr, vSl]
            exact (Aegis.FindTiltAux.mk_val _ hbnd.1 hbnd.2).symm
          exact Aegis.FindTiltAux.i64_ext hv4
        rw [e2, e4]

  theorem spec_1 (root : Tree) (hb : values_bounded root) (hn : node_count root ≤ 10000) :
      ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = total_tilt root := by
    obtain ⟨w, hw, hwlist⟩ := dfs_eq root hb hn
    refine ⟨⟨total_tilt root⟩, ?_, ?_⟩
    · simp only [find_tilt]
      rw [hw, bind_ok]
      have hwlen : (↑w : List Std.I64).length = 2 := by rw [hwlist]; rfl
      rw [Aegis.FindTiltAux.index_eq w 0#usize (by rw [hwlen]; exact Nat.zero_lt_two)]
      rw [hwlist]
      rfl
    · have habs := total_tilt_abs_bound root hb
      have hcr10 : (node_count root : Int) ≤ 10000 := by exact_mod_cast hn
      have hc0 : (0:ℤ) ≤ (node_count root : Int) := by exact_mod_cast Nat.zero_le _
      obtain ⟨hlo, hhi⟩ := abs_le.mp habs
      have hlo' : -(200000000000 : ℤ) ≤ total_tilt root := by nlinarith [hlo, hc0, hcr10]
      have hhi' : total_tilt root ≤ 200000000000 := by nlinarith [hhi, hc0, hcr10]
      exact Aegis.FindTiltAux.mk_val _
        (Aegis.FindTiltAux.in_i64_range_large _ hlo' hhi').1
        (Aegis.FindTiltAux.in_i64_range_large _ hlo' hhi').2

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
    sorry

  theorem spec_15_neg :
      ¬ (∀ (root : Tree) (v a b : Std.I64) (hb : values_bounded root)
        (hn : node_count root ≤ 10000)
        (hroot : root =
          Tree.Node v (Tree.Node a Tree.Null Tree.Null) (Tree.Node b Tree.Null Tree.Null)), ∃ ans : Std.I64, find_tilt root = ok ans ∧ ans.val = |a.val - b.val|) := by
    sorry

  end AegisSpec.FindTilt
