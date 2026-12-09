import Aegis.RightSideView.Code.Funs

/-
Proof of `spec_4` (binary-tree-right-side-view).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.RightSideView.right_side_view`

LeetCode problem `binary-tree-right-side-view`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.RightSideView

  open Aegis.RightSideView

  def values : Tree → List Std.I64
    | Tree.Null => []
    | Tree.Node v l r => v :: (values l ++ values r)

  def nodeCount : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => nodeCount l + nodeCount r + 1

  def AllValuesBounded (t : Tree) : Prop :=
    ∀ v : Std.I64, v ∈ values t → -100 ≤ v.val ∧ v.val ≤ 100

end AegisSpec.RightSideView

section -- inlined from Aegis.RightSideView.Helpers

/-!
Helper lemmas about `collect_right` / `right_side_view`.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.RightSideView

/-- The `length` field agrees with the length of the underlying list. -/
theorem vec_length_eq (v : alloc.vec.Vec Std.I64) : v.length = v.val.length := rfl

theorem hundred_le_max : (100 : Nat) ≤ Usize.max := by
  have hpow : Usize.max + 1 = 2 ^ System.Platform.numBits := Usize.max_succ_eq_pow
  have hbits : (32 : Nat) ≤ System.Platform.numBits := System.Platform.le_numBits
  have hle : (2 : Nat) ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by norm_num) hbits
  omega

/-- If the monadic `d + 1` overflows, then `d + 1` exceeds `Usize.max`. -/
theorem usize_add_one_overflow_imp (d : Std.Usize)
    (h : (d + 1#usize : Result Std.Usize) = fail Error.integerOverflow) :
    ¬ ((d : Nat) + 1 ≤ Usize.max) := by
  intro hbound
  -- unfold the dichotomy to recover the check_bounds failure
  have hb : UScalar.check_bounds UScalarTy.Usize (↑d + ↑1#usize) = false := by
    unfold Aeneas.Std.instHAddUScalarResult UScalar.add UScalar.tryMk at h
    simp only [UScalar.tryMkOpt] at h
    rcases hbe2 : UScalar.check_bounds UScalarTy.Usize (↑d + ↑1#usize) with _ | _
    · exact hbe2
    · simp only [hbe2] at h; exact absurd h (by simp)
  unfold UScalar.check_bounds at hb
  rw [decide_eq_false_iff_not] at hb
  push_neg at hb
  -- hb : 2 ^ numBits ≤ ↑d + ↑1#usize
  have hmax : Usize.max + 1 = 2 ^ System.Platform.numBits := Usize.max_succ_eq_pow
  have hnumbits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hnumbits] at hb
  have h1 : ((↑1#usize : Std.Usize) : Nat) = 1 := rfl
  omega

/-- Local copy of `nodeCount` (mirrors the definition in `Specs.lean`). -/
def nodeCount' : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => nodeCount' l + nodeCount' r + 1

/-- Properties of a successful `push`. -/
theorem push_spec (v : alloc.vec.Vec Std.I64) (x : Std.I64)
    (hsz : (decide ((v.val.length + 1 : Nat) ≤ U32.max) || decide ((v.val.length + 1 : Nat) ≤ Usize.max)) = true) :
    ∃ w : alloc.vec.Vec Std.I64, v.push x = ok w ∧ w.length = v.length + 1 ∧
      (∀ i : Nat, (hi : i < v.length) → w.val[i]? = v.val[i]?) ∧
      w.val[v.length]? = some x := by
  unfold alloc.vec.Vec.push
  simp only []
  rw [dif_pos hsz]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp [alloc.vec.Vec.length, alloc.vec.Vec.from, alloc.vec.Vec.val]
  · intro i hi
    have hi' : i < (alloc.vec.Vec.val v).length := hi
    simp [alloc.vec.Vec.val, alloc.vec.Vec.from, List.concat_eq_append]
    exact List.getElem?_append_left hi'
  · simp [alloc.vec.Vec.val, alloc.vec.Vec.from, List.concat_eq_append]

/-- The monadic `d + 1` either succeeds (with the in-bounds value) or fails with overflow. -/
theorem usize_add_one_dichotomy (d : Std.Usize) :
    (∃ i1 : Std.Usize, (d + 1#usize : Result Std.Usize) = ok i1 ∧ (i1 : Nat) = (d : Nat) + 1) ∨
      (d + 1#usize : Result Std.Usize) = fail Error.integerOverflow := by
  unfold Aeneas.Std.instHAddUScalarResult UScalar.add UScalar.tryMk
  simp only [UScalar.tryMkOpt]
  by_cases hb : UScalar.check_bounds UScalarTy.Usize (↑d + ↑1#usize) = true
  · left
    rw [dif_pos hb]
    refine ⟨UScalar.ofNatCore _ _, rfl, ?_⟩
    show (UScalar.ofNatCore (↑d + ↑1#usize) _ : Std.Usize).val = ↑d + 1
    rfl
  · right
    rw [dif_neg hb]
    rfl

/-- `collect_right` always succeeds, provided the output vector stays small enough
    so that every `push` succeeds. The bound `out.length + nodeCount' t ≤ Usize.max`
    guarantees that the length never exceeds `Usize.max`. -/
theorem collect_right_succ (t : Tree) (d : Std.Usize) (out : alloc.vec.Vec Std.I64)
    (hb : out.length + nodeCount' t ≤ Usize.max)
    (hd : (d : Nat) + nodeCount' t ≤ Usize.max) :
    ∃ r : alloc.vec.Vec Std.I64, collect_right t d out = ok r ∧
      out.length ≤ r.length ∧ r.val.length ≤ out.length + nodeCount' t ∧
      (∀ i : Nat, (hi : i < out.val.length) → r.val[i]? = out.val[i]?) ∧
      (∀ hj : out.val.length < r.val.length, r.val[out.val.length]?.isSome = true) := by
  induction t generalizing d out with
  | Null =>
    simp only [collect_right]
    refine ⟨out, rfl, le_refl _, by simp [nodeCount'], fun i hi => rfl, ?_⟩
    intro hj
    exact absurd hj (lt_irrefl _)
  | Node value left right ih_left ih_right =>
    simp only [collect_right]
    by_cases hcase : d = out.len
    · -- push case
      have hsz : (decide ((out.val.length + 1 : Nat) ≤ U32.max) || decide ((out.val.length + 1 : Nat) ≤ Usize.max)) = true := by
        have hle : out.val.length + 1 ≤ Usize.max := by
          have hstep : out.val.length + 1 ≤ out.val.length + nodeCount' (Tree.Node value left right) := by
            simp only [nodeCount']; omega
          exact le_trans hstep hb
        have hor : ((out.val.length + 1 : Nat) ≤ U32.max) ∨
            ((out.val.length + 1 : Nat) ≤ Usize.max) := Or.inr hle
        have hdec : (decide ((out.val.length + 1 : Nat) ≤ U32.max) ||
            decide ((out.val.length + 1 : Nat) ≤ Usize.max)) = decide (((out.val.length + 1 : Nat) ≤ U32.max) ∨
            ((out.val.length + 1 : Nat) ≤ Usize.max)) := Bool.or_eq_decide _ _
        rw [hdec, decide_eq_true_eq]
        exact hor
      rw [if_pos hcase]
      obtain ⟨w, hw, hwlen, hppush, hland⟩ := push_spec out value hsz
      -- bridge: both length representations agree
      have hw_eq : w.length = w.val.length := vec_length_eq w
      have ho_eq : out.length = out.val.length := vec_length_eq out
      have hwlen' : w.val.length = out.val.length + 1 := by
        rw [← hw_eq, ← ho_eq]; exact hwlen
      -- the goal is `(out.push value).bind (fun out1 => ...) = ok r`
      rw [hw, bind_ok]
      -- goal: (d+1).bind (fun i1 => (collect_right right i1 w).bind ...) = ok r
      have hw2 : w.length = w.val.length := vec_length_eq w
      rcases usize_add_one_dichotomy d with ⟨i1, hi1, hval⟩ | hfail
      · rw [hi1, bind_ok]
        -- goal: (collect_right right i1 w).bind (fun out2 => collect_right left i1 out2) = ok r
        have hbexp : out.length + (nodeCount' left + nodeCount' right + 1) ≤ Usize.max := by
          simpa only [nodeCount'] using hb
        have hdexp : (d : Nat) + (nodeCount' left + nodeCount' right + 1) ≤ Usize.max := by
          simpa only [nodeCount'] using hd
        obtain ⟨out2, hout2, _, hout2len, hpw, _⟩ := ih_right i1 w
          (by
            -- w.length + nodeCount' right ≤ Usize.max
            omega)
          (by
            -- (i1 : Nat) + nodeCount' right ≤ Usize.max
            omega)
        rw [hout2, bind_ok]
        -- goal: collect_right left i1 out2 = ok r
        have ho2 : out2.length = out2.val.length := vec_length_eq out2
        have hout2len' : out2.val.length ≤ w.val.length + nodeCount' right := by
          omega
        obtain ⟨r, hr, hrle, hrlen, hpout2, _⟩ := ih_left i1 out2
          (by
            -- out2.length + nodeCount' left ≤ Usize.max
            omega)
          (by
            -- (i1 : Nat) + nodeCount' left ≤ Usize.max
            omega)
        refine ⟨r, by rw [hr], ?_, ?_, ?_, ?_⟩
        · omega
        · simp only [nodeCount']; omega
        · -- prefix preservation
          intro i hi
          have hiw : i < w.val.length := by omega
          have hiout2 : i < out2.val.length := by omega
          calc r.val[i]? = out2.val[i]? := hpout2 i hiout2
            _ = w.val[i]? := hpw i hiw
            _ = out.val[i]? := hppush i hi
        · -- landing value survives at index out.val.length
          intro _
          have hiw : out.val.length < w.val.length := by omega
          have hiout2 : out.val.length < out2.val.length := by omega
          have hval : r.val[out.val.length]? = some value := by
            calc r.val[out.val.length]? = out2.val[out.val.length]? := hpout2 _ hiout2
              _ = w.val[out.val.length]? := hpw _ hiw
              _ = some value := hland
          rw [hval]
          rfl
      · -- fail case: impossible given the size bound
        have hoverflow := usize_add_one_overflow_imp d hfail
        have hdexp : (d : Nat) + (nodeCount' left + nodeCount' right + 1) ≤ Usize.max := by
          simpa only [nodeCount'] using hd
        exact absurd (by omega : (d : Nat) + 1 ≤ Usize.max) hoverflow
    · -- no push case
      rw [if_neg hcase]
      rcases usize_add_one_dichotomy d with ⟨i1, hi1, hval⟩ | hfail
      · rw [hi1]
        simp only [bind_ok]
        -- goal: (collect_right right i1 out).bind (fun out2 => collect_right left i1 out2) = ok r
        have hbexp : out.length + (nodeCount' left + nodeCount' right + 1) ≤ Usize.max := by
          simpa only [nodeCount'] using hb
        have hdexp : (d : Nat) + (nodeCount' left + nodeCount' right + 1) ≤ Usize.max := by
          simpa only [nodeCount'] using hd
        obtain ⟨out2, hout2, hout2le, _, hpout, hland_right⟩ := ih_right i1 out
          (by omega)
          (by omega)
        rw [hout2, bind_ok]
        have ho2 : out2.length = out2.val.length := vec_length_eq out2
        have ho_eq : out.length = out.val.length := vec_length_eq out
        obtain ⟨r, hr, hrle, hrlen, hpout2, hland_left⟩ := ih_left i1 out2
          (by omega)
          (by omega)
        refine ⟨r, by rw [hr], ?_, ?_, ?_, ?_⟩
        · omega
        · simp only [nodeCount']; omega
        · intro i hi
          have hbridge : out.length ≤ out2.val.length := by
            rw [← ho2]; exact hout2le
          have hiout2 : i < out2.val.length := by omega
          calc r.val[i]? = out2.val[i]? := hpout2 i hiout2
            _ = out.val[i]? := hpout i hi
        · -- landing value isSome, by case split on out vs out2 length
          intro hgt
          rcases lt_or_eq_of_le (show out.length ≤ out2.val.length by rw [← ho2]; exact hout2le) with hlt | heq
          · -- out.length < out2.length: use hland_right
            have hiw : out.val.length < out2.val.length := hlt
            have hsome := hland_right hiw
            have hchain : r.val[out.val.length]? = out2.val[out.val.length]? := hpout2 _ hiw
            rw [hchain]; exact hsome
          · -- out.length = out2.length: use hland_left
            have hout2_lt : out2.val.length < r.val.length := by
              have := ho2; omega
            have hsome := hland_left hout2_lt
            have heqval : out2.val.length = out.val.length := by omega
            rw [← heqval]; exact hsome
      · -- fail case: impossible given the size bound
        have hoverflow := usize_add_one_overflow_imp d hfail
        have hdexp : (d : Nat) + (nodeCount' left + nodeCount' right + 1) ≤ Usize.max := by
          simpa only [nodeCount'] using hd
        exact absurd (by omega : (d : Nat) + 1 ≤ Usize.max) hoverflow

/-- Value at index `0` of the result of `collect_right` on a non-null tree with
    an empty output vector at depth `0`.  The result has length at least `1` and
    its element at index `0` is the root value `v`. -/
theorem collect_right_node_head (v : Std.I64) (l rr : Tree)
    (hb : (alloc.vec.Vec.new Std.I64).length + nodeCount' (Tree.Node v l rr) ≤ Usize.max) :
    ∃ r : alloc.vec.Vec Std.I64,
      collect_right (Tree.Node v l rr) 0#usize (alloc.vec.Vec.new Std.I64) = ok r ∧
      1 ≤ r.val.length ∧ r.val[0]? = some v := by
  set out : alloc.vec.Vec Std.I64 := alloc.vec.Vec.new Std.I64 with hout_def
  have hout_len : out.val.length = 0 := by
    simp [hout_def, alloc.vec.Vec.val, alloc.vec.Vec.from]
  have hout_len_eq : out.length = out.val.length := vec_length_eq out
  have hsz : (decide ((out.val.length + 1 : Nat) ≤ U32.max) ||
      decide ((out.val.length + 1 : Nat) ≤ Usize.max)) = true := by
    have hle : out.val.length + 1 ≤ Usize.max := by
      have hstep : out.val.length + 1 ≤ out.val.length + nodeCount' (Tree.Node v l rr) := by
        simp only [nodeCount']; omega
      exact le_trans hstep hb
    have hor : ((out.val.length + 1 : Nat) ≤ U32.max) ∨
        ((out.val.length + 1 : Nat) ≤ Usize.max) := Or.inr hle
    simpa only [Bool.or_eq_decide, decide_eq_true_eq] using hor
  have h0 : ((0#usize : Std.Usize) : Nat) = 0 := rfl
  -- unfold one step of collect_right on the Node
  simp only [collect_right]
  rw [if_pos (by show (0#usize : Std.Usize) = alloc.vec.Vec.len out; show (0#usize : Std.Usize) = Usize.ofNatCore 0 _; rfl)]
  obtain ⟨w, hw, hwlen, hppush, hland⟩ := push_spec out v hsz
  rw [hw, bind_ok]
  have hw_eq : w.length = w.val.length := vec_length_eq w
  have hwlen' : w.val.length = out.val.length + 1 := by
    rw [← hw_eq, ← hout_len_eq]; exact hwlen
  rcases usize_add_one_dichotomy (0#usize) with ⟨i1, hi1, hval⟩ | hfail
  · rw [hi1, bind_ok]
    have h0u : ((0#usize : Std.Usize) : Nat) = 0 := rfl
    have hbn : out.length + (nodeCount' l + nodeCount' rr + 1) ≤ Usize.max := by
      simpa only [nodeCount'] using hb
    have hi1eq : (↑i1 : Nat) = (↑(0#usize) : Nat) + 1 := hval
    have hwlen_eq : w.length = out.length + 1 := hwlen
    have hb_right : w.length + nodeCount' rr ≤ Usize.max := by
      omega
    have hd_right : (↑i1 : Nat) + nodeCount' rr ≤ Usize.max := by
      omega
    obtain ⟨out2, hout2, hw_le, hlen_rr, hpw, _⟩ :=
      collect_right_succ rr i1 w hb_right hd_right
    have hb_left : out2.length + nodeCount' l ≤ Usize.max := by
      have hw_eq2 : w.length = w.val.length := vec_length_eq w
      have ho2 : out2.length = out2.val.length := vec_length_eq out2
      omega
    have hd_left : (↑i1 : Nat) + nodeCount' l ≤ Usize.max := by
      omega
    rw [hout2, bind_ok]
    obtain ⟨r, hr, hrle, hrlen, hpout2, _⟩ :=
      collect_right_succ l i1 out2 hb_left hd_left
    refine ⟨r, by rw [hr], ?_, ?_⟩
    · -- length ≥ 1 : chain w.length ≤ out2.length ≤ r.length, w.length = 1
      have hw1 : 1 ≤ w.val.length := by omega
      have hw_eq2 : w.length = w.val.length := vec_length_eq w
      have ho2 : out2.length = out2.val.length := vec_length_eq out2
      have hr_eq : r.length = r.val.length := vec_length_eq r
      omega
    · -- value at index 0 equals some v
      have hiw : (0 : Nat) < w.val.length := by omega
      have hiout2 : (0 : Nat) < out2.val.length := by
        have hw_eq2 : w.length = w.val.length := vec_length_eq w
        have ho2 : out2.length = out2.val.length := vec_length_eq out2
        omega
      have hchain : r.val[0]? = w.val[0]? := by
        calc r.val[0]? = out2.val[0]? := hpout2 0 hiout2
          _ = w.val[0]? := hpw 0 hiw
      rw [hchain]
      have hout_len0 : out.length = 0 := by omega
      rw [hout_len0] at hland
      exact hland
  · exfalso
    have hoverflow := usize_add_one_overflow_imp (0#usize) hfail
    have hdexp : ((0#usize : Std.Usize) : Nat) + 1 ≤ Usize.max := by
      have hbn : out.length + (nodeCount' l + nodeCount' rr + 1) ≤ Usize.max := by
        simpa only [nodeCount'] using hb
      omega
    exact hoverflow hdexp

end Aegis.RightSideView

end -- Aegis.RightSideView.Helpers

namespace AegisSpec.RightSideView
open Aegis.RightSideView

  theorem nodeCount_eq_nodeCount' (t : Tree) :
      nodeCount t = Aegis.RightSideView.nodeCount' t := by
    induction t with
    | Null => rfl
    | Node value left right ihl ihr =>
      show nodeCount left + nodeCount right + 1 =
        Aegis.RightSideView.nodeCount' left + Aegis.RightSideView.nodeCount' right + 1
      rw [ihl, ihr]

  def depths : Tree → Finset Nat
    | Tree.Null => ∅
    | Tree.Node _ l r => insert 0 ((depths l).image Nat.succ ∪ (depths r).image Nat.succ)

  def HasNodeAtDepth (t : Tree) (d : Nat) : Prop := d ∈ depths t

  def height : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => 1 + max (height l) (height r)

  def valueAtPath : Tree → List Bool → Option Std.I64
    | Tree.Null, _ => none
    | Tree.Node v _ _, [] => some v
    | Tree.Node _ l _, false :: p => valueAtPath l p
    | Tree.Node _ _ r, true :: p => valueAtPath r p

  def pathLt : List Bool → List Bool → Prop
    | [], [] => False
    | [], _ :: _ => True
    | _ :: _, [] => False
    | false :: xs, false :: ys => pathLt xs ys
    | false :: _, true :: _ => True
    | true :: _, false :: _ => False
    | true :: xs, true :: ys => pathLt xs ys

  def RightmostAt (t : Tree) (d : Nat) (v : Std.I64) : Prop :=
    ∃ p : List Bool, p.length = d ∧ valueAtPath t p = some v ∧
      ∀ q : List Bool, q.length = d → valueAtPath t q ≠ none → ¬ pathLt p q

  def UniqueNodeAt (t : Tree) (d : Nat) (v : Std.I64) : Prop :=
    ∃ p : List Bool, p.length = d ∧ valueAtPath t p = some v ∧
      ∀ q : List Bool, q.length = d → valueAtPath t q ≠ none → q = p

  def AtMostOneChild : Tree → Prop
    | Tree.Null => True
    | Tree.Node _ l r => (l = Tree.Null ∨ r = Tree.Null) ∧ AtMostOneChild l ∧ AtMostOneChild r

  def Perfect : Tree → Nat → Prop
    | Tree.Null, _ => False
    | Tree.Node _ l r, 0 => l = Tree.Null ∧ r = Tree.Null
    | Tree.Node _ l r, n + 1 => Perfect l n ∧ Perfect r n

  def valueOnRightSpine : Tree → Nat → Option Std.I64
    | Tree.Null, _ => none
    | Tree.Node v _ _, 0 => some v
    | Tree.Node _ _ r, n + 1 => valueOnRightSpine r n

  /-- Let H be the set of depths d ≥ 0 for which root has at least one node at depth d (the root, when present, has depth 0; a child of a depth-d node has depth d+1). For nodes at the same depth, order them left-to-right by their root-to-node paths, where at the first differing step a left-child step is before a right-child step. Whenever right_side_view returns a result r, len(r) = |H|, and for every d with 0 ≤ d < len(r), r[d] is the value of the unique node at depth d that is rightmost at that depth, i.e. no node at depth d is to the right of it.
    Preconditions: root is a Tree with at most 100 Node constructors, and every node value v satisfies -100 ≤ v ≤ 100. -/
  theorem spec_1 (root : Tree)
      (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        r.val.length = (depths root).card ∧
        ∀ (d : Nat) (hd : d < r.val.length), RightmostAt root d (r.val[d]'hd) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (root : Tree)
        (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root), ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
          r.val.length = (depths root).card ∧
          ∀ (d : Nat) (hd : d < r.val.length), RightmostAt root d (r.val[d]'hd)) := by
    sorry

  /-- For every root satisfying the preconditions, right_side_view returns a result r and does not fail (no panic, out-of-bounds access, or arithmetic overflow).
    Preconditions: root is a Tree with at most 100 Node constructors, and every node value v satisfies -100 ≤ v ≤ 100. -/
  theorem spec_2 (root : Tree)
      (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root) :
      ∃ r : alloc.vec.Vec Std.I64, right_side_view root = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (root : Tree)
        (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root), ∃ r : alloc.vec.Vec Std.I64, right_side_view root = ok r) := by
    sorry

  /-- Whenever right_side_view returns a result r, len(r) equals the number of nonnegative depths d at which root has at least one node. Equivalently, if root is Null then len(r) = 0, and if root is not Null then len(r) = 1 + max{d ≥ 0 | root has a node at depth d}, where depth 0 is the root.
    Preconditions: root is a Tree with at most 100 Node constructors, and every node value v satisfies -100 ≤ v ≤ 100. -/
  theorem spec_3 (root : Tree)
      (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        r.val.length = (depths root).card ∧
        (root = Tree.Null → r.val.length = 0) ∧
        (root ≠ Tree.Null → r.val.length = height root) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (root : Tree)
        (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root), ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
          r.val.length = (depths root).card ∧
          (root = Tree.Null → r.val.length = 0) ∧
          (root ≠ Tree.Null → r.val.length = height root)) := by
    sorry

  /-- Whenever right_side_view returns a result r, len(r) ≥ 1 and r[0] is the value stored at the root node of root.
    Preconditions: root is not Null, root has at most 100 nodes, and every node value in root satisfies -100 ≤ v ≤ 100. -/
  theorem spec_4 (v : Std.I64) (l rr : Tree)
      (hcount : nodeCount (Tree.Node v l rr) ≤ 100)
      (hbounded : AllValuesBounded (Tree.Node v l rr)) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view (Tree.Node v l rr) = ok r →
        1 ≤ r.val.length ∧
        ∀ (h0 : 0 < r.val.length), (r.val[0]'h0).val = v.val := by
    intro r hr
    -- the output vector at the root is empty, so a push happens immediately
    have hnc' : Aegis.RightSideView.nodeCount' (Tree.Node v l rr) ≤ 100 := by
      have h := nodeCount_eq_nodeCount' (Tree.Node v l rr)
      omega
    have hb : (alloc.vec.Vec.new Std.I64).length +
        Aegis.RightSideView.nodeCount' (Tree.Node v l rr) ≤ Usize.max := by
      have h100 : (100 : Nat) ≤ Usize.max := Aegis.RightSideView.hundred_le_max
      have hlen : (alloc.vec.Vec.new Std.I64).length = 0 := by
        simp [alloc.vec.Vec.length, alloc.vec.Vec.from, alloc.vec.Vec.val]
      rw [hlen]; omega
    obtain ⟨r', heq, hlen, hval⟩ :=
      Aegis.RightSideView.collect_right_node_head v l rr hb
    -- the result is unique
    have hr' : r' = r := by
      have hok : ok r' = ok r := by
        rw [← heq, ← hr]; rfl
      exact Result.ok.injEq ▸ hok
    subst hr'
    refine ⟨hlen, ?_⟩
    intro h0
    -- r.val[0]? = some v gives r.val[0] = v
    obtain ⟨_, hv⟩ := (List.getElem?_eq_some_iff).mp hval
    rw [hv]

  theorem spec_4_neg :
      ¬ (∀ (v : Std.I64) (l rr : Tree)
        (hcount : nodeCount (Tree.Node v l rr) ≤ 100)
        (hbounded : AllValuesBounded (Tree.Node v l rr)), ∀ r : alloc.vec.Vec Std.I64, right_side_view (Tree.Node v l rr) = ok r →
          1 ≤ r.val.length ∧
          ∀ (h0 : 0 < r.val.length), (r.val[0]'h0).val = v.val) := by
    sorry

  /-- Whenever right_side_view returns a result r, for every i with 0 ≤ i < len(r), there exists a node n at depth i of root such that the value of n is r[i] and no node at depth i of root is strictly to the right of n. Nodes at the same depth are ordered left-to-right by their root-to-node paths: at the first step where two paths differ, a left-child step is to the left of a right-child step.
    Preconditions: root is a Tree with at most 100 Node constructors, and every node value v satisfies -100 ≤ v ≤ 100. -/
  theorem spec_5 (root : Tree)
      (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        ∀ (i : Nat) (hi : i < r.val.length), RightmostAt root i (r.val[i]'hi) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (root : Tree)
        (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root), ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
          ∀ (i : Nat) (hi : i < r.val.length), RightmostAt root i (r.val[i]'hi)) := by
    sorry

  /-- Whenever right_side_view returns a result r, for every i with 0 ≤ i < len(r), -100 ≤ r[i] ≤ 100.
    Preconditions: root is a Tree with at most 100 Node constructors, and every node value v satisfies -100 ≤ v ≤ 100. -/
  theorem spec_6 (root : Tree)
      (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        ∀ (i : Nat) (hi : i < r.val.length),
          -100 ≤ (r.val[i]'hi).val ∧ (r.val[i]'hi).val ≤ 100 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (root : Tree)
        (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root), ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
          ∀ (i : Nat) (hi : i < r.val.length),
            -100 ≤ (r.val[i]'hi).val ∧ (r.val[i]'hi).val ≤ 100) := by
    sorry

  /-- Whenever right_side_view returns a result r, len(r) is at most the number of Node constructors in root; in particular len(r) ≤ 100.
    Preconditions: root is a Tree with at most 100 Node constructors, and every node value v satisfies -100 ≤ v ≤ 100. -/
  theorem spec_7 (root : Tree)
      (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        r.val.length ≤ nodeCount root ∧ r.val.length ≤ 100 := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (root : Tree)
        (hcount : nodeCount root ≤ 100) (hbounded : AllValuesBounded root), ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
          r.val.length ≤ nodeCount root ∧ r.val.length ≤ 100) := by
    sorry

  /-- Whenever right_side_view returns a result r, len(r) ≥ 2, and r[1] = w, the value stored at the root of the right subtree of root.
    Preconditions: root = Node(v, L, Node(w, A, B)) for some value v, value w, and trees L, A, B; all node values are in [-100,100] and root has at most 100 nodes. -/
  theorem spec_8 (v w : Std.I64) (L A B : Tree)
      (hcount : nodeCount (Tree.Node v L (Tree.Node w A B)) ≤ 100)
      (hbounded : AllValuesBounded (Tree.Node v L (Tree.Node w A B))) :
      ∀ r : alloc.vec.Vec Std.I64,
        right_side_view (Tree.Node v L (Tree.Node w A B)) = ok r →
        2 ≤ r.val.length ∧
        ∀ (h1 : 1 < r.val.length), (r.val[1]'h1).val = w.val := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (v w : Std.I64) (L A B : Tree)
        (hcount : nodeCount (Tree.Node v L (Tree.Node w A B)) ≤ 100)
        (hbounded : AllValuesBounded (Tree.Node v L (Tree.Node w A B))), ∀ r : alloc.vec.Vec Std.I64,
          right_side_view (Tree.Node v L (Tree.Node w A B)) = ok r →
          2 ≤ r.val.length ∧
          ∀ (h1 : 1 < r.val.length), (r.val[1]'h1).val = w.val) := by
    sorry

  /-- Whenever right_side_view returns a result r, len(r) ≥ 2 and r[1] = w, the value stored at the root of the left subtree of root.
    Preconditions: root = Node(v, Node(w, A, B), Null) for some value v, value w, and trees A, B; all node values are in [-100,100] and root has at most 100 nodes. -/
  theorem spec_9 (v w : Std.I64) (A B : Tree)
      (hcount : nodeCount (Tree.Node v (Tree.Node w A B) Tree.Null) ≤ 100)
      (hbounded : AllValuesBounded (Tree.Node v (Tree.Node w A B) Tree.Null)) :
      ∀ r : alloc.vec.Vec Std.I64,
        right_side_view (Tree.Node v (Tree.Node w A B) Tree.Null) = ok r →
        2 ≤ r.val.length ∧
        ∀ (h1 : 1 < r.val.length), (r.val[1]'h1).val = w.val := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (v w : Std.I64) (A B : Tree)
        (hcount : nodeCount (Tree.Node v (Tree.Node w A B) Tree.Null) ≤ 100)
        (hbounded : AllValuesBounded (Tree.Node v (Tree.Node w A B) Tree.Null)), ∀ r : alloc.vec.Vec Std.I64,
          right_side_view (Tree.Node v (Tree.Node w A B) Tree.Null) = ok r →
          2 ≤ r.val.length ∧
          ∀ (h1 : 1 < r.val.length), (r.val[1]'h1).val = w.val) := by
    sorry

  /-- Whenever right_side_view returns a result r, len(r) equals the number of nodes in root, and for every i with 0 ≤ i < len(r), r[i] is the value of the unique node at depth i in root. Thus r lists the values along the unique root-to-leaf path from top to bottom, and r is empty when root is Null.
    Preconditions: Every node in root has at most one non-Null child (so root is either Null or a single downward path); every node value is in [-100,100]; root has at most 100 nodes. -/
  theorem spec_10 (root : Tree)
      (hpath : AtMostOneChild root)
      (hbounded : AllValuesBounded root) (hcount : nodeCount root ≤ 100) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        r.val.length = nodeCount root ∧
        ∀ (i : Nat) (hi : i < r.val.length), UniqueNodeAt root i (r.val[i]'hi) := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (root : Tree)
        (hpath : AtMostOneChild root)
        (hbounded : AllValuesBounded root) (hcount : nodeCount root ≤ 100), ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
          r.val.length = nodeCount root ∧
          ∀ (i : Nat) (hi : i < r.val.length), UniqueNodeAt root i (r.val[i]'hi)) := by
    sorry

  /-- Whenever right_side_view returns a result r, for every depth d ≥ 1 with d < len(r), consider depth d-1 measured from the root of a subtree. If R has at least one node at depth d-1, then r[d] is the value of the rightmost node at depth d-1 in R, using the same left-to-right path order inside R; otherwise L has at least one node at depth d-1 and r[d] is the value of the rightmost node at depth d-1 in L.
    Preconditions: root = Node(v, L, R) for some value v and trees L, R; every node value is in [-100,100]; root has at most 100 nodes. -/
  theorem spec_11 (v : Std.I64) (L R : Tree)
      (hcount : nodeCount (Tree.Node v L R) ≤ 100)
      (hbounded : AllValuesBounded (Tree.Node v L R)) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view (Tree.Node v L R) = ok r →
        ∀ (d : Nat) (hd1 : 1 ≤ d) (hd : d < r.val.length),
          (HasNodeAtDepth R (d - 1) → RightmostAt R (d - 1) (r.val[d]'hd)) ∧
          (¬ HasNodeAtDepth R (d - 1) →
            HasNodeAtDepth L (d - 1) ∧ RightmostAt L (d - 1) (r.val[d]'hd)) := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (v : Std.I64) (L R : Tree)
        (hcount : nodeCount (Tree.Node v L R) ≤ 100)
        (hbounded : AllValuesBounded (Tree.Node v L R)), ∀ r : alloc.vec.Vec Std.I64, right_side_view (Tree.Node v L R) = ok r →
          ∀ (d : Nat) (hd1 : 1 ≤ d) (hd : d < r.val.length),
            (HasNodeAtDepth R (d - 1) → RightmostAt R (d - 1) (r.val[d]'hd)) ∧
            (¬ HasNodeAtDepth R (d - 1) →
              HasNodeAtDepth L (d - 1) ∧ RightmostAt L (d - 1) (r.val[d]'hd))) := by
    sorry

  /-- Let h be the height of the nonempty perfect tree root. Whenever right_side_view returns a result r, len(r) = h+1, and for every d with 0 ≤ d ≤ h, r[d] is the value of the node reached from the root by taking the right child exactly d times.
    Preconditions: root is a nonempty perfect binary tree of height h for some h ≥ 0: root is not Null, every node at depth < h has two non-Null children, every node at depth h is a leaf, and there are no nodes at depth > h. Every node value is in [-100,100], and root has at most 100 nodes. -/
  theorem spec_12 (root : Tree) (h : Nat)
      (hperfect : Perfect root h)
      (hbounded : AllValuesBounded root) (hcount : nodeCount root ≤ 100) :
      ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
        r.val.length = h + 1 ∧
        ∀ (d : Nat) (hd : d ≤ h), valueOnRightSpine root d = r.val[d]? := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (root : Tree) (h : Nat)
        (hperfect : Perfect root h)
        (hbounded : AllValuesBounded root) (hcount : nodeCount root ≤ 100), ∀ r : alloc.vec.Vec Std.I64, right_side_view root = ok r →
          r.val.length = h + 1 ∧
          ∀ (d : Nat) (hd : d ≤ h), valueOnRightSpine root d = r.val[d]?) := by
    sorry

  end AegisSpec.RightSideView
