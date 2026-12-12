import Aegis.BtreeGameWinningMove.Code.Funs

/-
Proof of `spec_2` (binary-tree-coloring-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.BtreeGameWinningMove.btree_game_winning_move`

LeetCode problem `binary-tree-coloring-game`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

open Aegis.BtreeGameWinningMove

namespace AegisSpec.BtreeGameWinningMove

def values : Tree → List Int
  | Tree.Null => []
  | Tree.Node v l r => values l ++ [v.val] ++ values r

def nodeCount : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => nodeCount l + 1 + nodeCount r

def occurs (a : Int) (t : Tree) : Prop := a ∈ values t

def Adj : Tree → Int → Int → Prop
  | Tree.Null, _, _ => False
  | Tree.Node v l r, a, b =>
      (v.val = a ∧ (b ∈ values l ∨ b ∈ values r)) ∨
      (v.val = b ∧ (a ∈ values l ∨ a ∈ values r)) ∨
      Adj l a b ∨ Adj r a b

def connectedAvoiding (t : Tree) (z a b : Int) : Prop :=
  Relation.ReflTransGen (fun u v => Adj t u v ∧ u ≠ z ∧ v ≠ z) a b

noncomputable def componentSize (t : Tree) (z y : Int) : Nat := by
  classical
  exact ((values t).toFinset.filter (fun w => w ≠ z ∧ connectedAvoiding t z y w)).card

def childSizes : Tree → Int → Option (Nat × Nat)
  | Tree.Null, _ => none
  | Tree.Node v l r, x =>
      if v.val = x then some (nodeCount l, nodeCount r)
      else
        match childSizes l x with
        | some s => some s
        | none => childSizes r x

def leftSize (t : Tree) (x : Int) : Nat := ((childSizes t x).map (fun s => s.1)).getD 0

def rightSize (t : Tree) (x : Int) : Nat := ((childSizes t x).map (fun s => s.2)).getD 0

def parentSize (t : Tree) (n : Nat) (x : Int) : Nat := n - 1 - leftSize t x - rightSize t x

def swapAt (x : Int) : Tree → Tree
  | Tree.Null => Tree.Null
  | Tree.Node v l r =>
      if v.val = x then Tree.Node v r l else Tree.Node v (swapAt x l) (swapAt x r)

def mirror : Tree → Tree
  | Tree.Null => Tree.Null
  | Tree.Node v l r => Tree.Node v (mirror r) (mirror l)

/-- The function returns a result r and r = true if and only if L > n/2 or R > n/2 or P > n/2, where L is the number of nodes in the left child subtree of the node with value x (0 if that node has no left child), R is the number of nodes in its right child subtree (0 if it has no right child), and P = n - 1 - L - R. Equivalently, since n is odd, r = true if and only if 2*L > n or 2*R > n or 2*P > n.
  Preconditions: root is a binary tree with exactly n nodes; n is odd and 1 <= n <= 100; the node values are pairwise distinct and are exactly the integers 1,2,...,n; 1 <= x <= n, so the node whose value is x exists in root. -/
theorem spec_1 (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val) :
    ∃ r : Bool,
      btree_game_winning_move root n x = ok r ∧
        (r = true ↔
          (leftSize root x.val > n.val.toNat / 2 ∨
            rightSize root x.val > n.val.toNat / 2 ∨
            parentSize root n.val.toNat x.val > n.val.toNat / 2)) ∧
        (r = true ↔
          (2 * leftSize root x.val > n.val.toNat ∨
            2 * rightSize root x.val > n.val.toNat ∨
            2 * parentSize root n.val.toNat x.val > n.val.toNat)) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val), ∃ r : Bool,
      btree_game_winning_move root n x = ok r ∧
        (r = true ↔
          (leftSize root x.val > n.val.toNat / 2 ∨
            rightSize root x.val > n.val.toNat / 2 ∨
            parentSize root n.val.toNat x.val > n.val.toNat / 2)) ∧
        (r = true ↔
          (2 * leftSize root x.val > n.val.toNat ∨
            2 * rightSize root x.val > n.val.toNat ∨
            2 * parentSize root n.val.toNat x.val > n.val.toNat))) := by
  sorry

/-- `tryMk` of a value in `[0, 2^63)` returns `ok` with that value. -/
theorem tryMk_small (z : ℤ) (h0 : (0:ℤ) ≤ z) (h2 : z < 9223372036854775808) :
    ∃ w : Std.I64, Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 z = ok w ∧ w.val = z := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 z = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    have hn : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
    rw [hn]; simp only [decide_eq_true_eq]
    constructor <;> norm_num <;> omega
  rw [dif_pos hb]
  refine ⟨_, rfl, ?_⟩
  unfold Aeneas.Std.IScalar.val Aeneas.Std.IScalar.ofIntCore
  simp only [BitVec.toInt, BitVec.toNat]
  have hn : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
  have hz64 : z % (2:ℤ)^64 = z := by
    apply Int.emod_eq_of_lt <;> norm_num <;> omega
  rw [hn, hz64]
  have hlt : 2 * (z.toNat) < 2^64 := by omega
  rw [if_pos hlt]
  omega

/-- Scalar addition of two values whose sum is in `[0, 2^63)` returns `ok` with that sum. -/
theorem add_small (x y : Std.I64) (h0 : (0:ℤ) ≤ x.val + y.val)
    (h2 : x.val + y.val < 9223372036854775808) :
    ∃ w : Std.I64, (x + y : Result Std.I64) = ok w ∧ w.val = x.val + y.val := by
  have heq : (x + y : Result Std.I64) =
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val + y.val) := rfl
  rw [heq]
  exact tryMk_small _ h0 h2

theorem sub_small (x y : Std.I64) (h0 : (0:ℤ) ≤ x.val - y.val)
    (h2 : x.val - y.val < 9223372036854775808) :
    ∃ w : Std.I64, (x - y : Result Std.I64) = ok w ∧ w.val = x.val - y.val := by
  have heq : (x - y : Result Std.I64) =
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val - y.val) := rfl
  rw [heq]
  exact tryMk_small _ h0 h2

theorem mul_small (x y : Std.I64) (h0 : (0:ℤ) ≤ x.val * y.val)
    (h2 : x.val * y.val < 9223372036854775808) :
    ∃ w : Std.I64, (x * y : Result Std.I64) = ok w ∧ w.val = x.val * y.val := by
  have heq : (x * y : Result Std.I64) =
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val * y.val) := rfl
  rw [heq]
  exact tryMk_small _ h0 h2

/-- `tryMk` of a value in `[−2^63, 2^63)` returns `ok` with that value (negative values allowed). -/
theorem tryMk_range (z : ℤ) (h0 : (-2:ℤ)^63 ≤ z) (h2 : z < 9223372036854775808) :
    ∃ w : Std.I64, Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 z = ok w ∧ w.val = z := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 z = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    have hn : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
    rw [hn]; simp only [decide_eq_true_eq]
    constructor <;> norm_num <;> omega
  rw [dif_pos hb]
  refine ⟨_, rfl, ?_⟩
  unfold Aeneas.Std.IScalar.val Aeneas.Std.IScalar.ofIntCore
  simp only [BitVec.toInt, BitVec.toNat]
  have hn : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
  rw [hn]
  have hmod_nonneg : (0:ℤ) ≤ z % 2^64 := Int.emod_nonneg z (by norm_num)
  have hmod_lt : z % 2^64 < 2^64 := Int.emod_lt_of_pos z (by norm_num)
  have hcast : ((z % 2^64).toNat : ℤ) = z % 2^64 := Int.toNat_of_nonneg hmod_nonneg
  by_cases hz : 0 ≤ z
  · have : z % 2^64 = z := Int.emod_eq_of_lt hz (by norm_num; omega)
    rw [this] at hcast
    rw [if_pos (by omega)]
    omega
  · push_neg at hz
    have heq : z % 2^64 = z + 2^64 := by
      have hkey := Int.emod_add_ediv_mul z (2^64 : ℤ)
      have hdiv : z / 2^64 = -1 := by omega
      rw [hdiv] at hkey
      linarith [hkey]
    rw [heq] at hcast
    rw [if_neg (by omega)]
    omega

/-- Scalar subtraction of two values whose difference is in `[−2^63, 2^63)` returns `ok` with that difference. -/
theorem sub_range (x y : Std.I64) (h0 : (-2:ℤ)^63 ≤ x.val - y.val)
    (h2 : x.val - y.val < 9223372036854775808) :
    ∃ w : Std.I64, (x - y : Result Std.I64) = ok w ∧ w.val = x.val - y.val := by
  have heq : (x - y : Result Std.I64) =
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val - y.val) := rfl
  rw [heq]
  exact tryMk_range _ h0 h2

/-- `size t = ok (nodeCount t)` whenever `nodeCount t < 2^63`. -/
theorem size_eq : ∀ (t : Tree), (h : (nodeCount t : ℤ) < 9223372036854775808) →
    ∃ w : Std.I64, size t = ok w ∧ w.val = (nodeCount t : ℤ) := by
  intro t
  induction t using Tree.rec with
  | Null =>
    intro h
    exact ⟨0#i64, by simp only [size], rfl⟩
  | Node v l r ihl ihr =>
    intro h
    have hnode : (nodeCount (Tree.Node v l r) : ℤ)
        = (nodeCount l : ℤ) + 1 + (nodeCount r : ℤ) := by
      simp only [nodeCount]; push_cast; ring
    have hl : (nodeCount l : ℤ) < 9223372036854775808 := by omega
    have hr : (nodeCount r : ℤ) < 9223372036854775808 := by omega
    obtain ⟨wl, hwl, hwlv⟩ := ihl hl
    obtain ⟨wr, hwr, hwrv⟩ := ihr hr
    have e1 : (1#i64).val = 1 := rfl
    have hwl0 : (0:ℤ) ≤ wl.val := by rw [hwlv]; positivity
    have hwr0 : (0:ℤ) ≤ wr.val := by rw [hwrv]; positivity
    obtain ⟨w1, hw1, hw1v⟩ := add_small (1#i64) wl (by rw [e1]; omega) (by rw [e1]; omega)
    obtain ⟨w, hw, hwv⟩ := add_small w1 wr (by rw [hw1v]; omega) (by rw [hw1v]; omega)
    refine ⟨w, ?_, ?_⟩
    · simp only [size, Std.pure_bind, hwl, hwr]
      rw [hw1]
      simp only [Std.pure_bind]
      exact hw
    · rw [hwv, hw1v, hwlv, hwrv, e1]
      simp only [nodeCount]
      push_cast
      ring

/-- `left_size_at` returns `ok` of a value in `[−1, 2^63)`, whenever the tree is small. -/
theorem left_size_at_eq (t : Tree) (x : Std.I64)
    (h : (nodeCount t : ℤ) < 9223372036854775808) :
    ∃ m : Std.I64, left_size_at t x = ok m ∧ (-1 : ℤ) ≤ m.val ∧ m.val < 9223372036854775808 ∧
      m.val ≤ (nodeCount t : ℤ) := by
  induction t using Tree.rec with
  | Null =>
    exact ⟨(-1)#i64, by simp only [left_size_at], by norm_num, by norm_num, by norm_num⟩
  | Node v l r ihl ihr =>
    have hnode : (nodeCount (Tree.Node v l r) : ℤ)
        = (nodeCount l : ℤ) + 1 + (nodeCount r : ℤ) := by
      simp only [nodeCount]; push_cast; ring
    have hl : (nodeCount l : ℤ) < 9223372036854775808 := by omega
    have hr : (nodeCount r : ℤ) < 9223372036854775808 := by omega
    have hle : (nodeCount l : ℤ) ≤ (nodeCount (Tree.Node v l r) : ℤ) := by omega
    have hle2 : (nodeCount r : ℤ) ≤ (nodeCount (Tree.Node v l r) : ℤ) := by omega
    by_cases hv : v = x
    · obtain ⟨m, hm, hmv⟩ := size_eq l hl
      refine ⟨m, ?_, by rw [hmv]; omega, by rw [hmv]; omega, by rw [hmv]; omega⟩
      unfold left_size_at
      rw [if_pos hv, hm]
    · obtain ⟨a, ha, halo, halt, haln⟩ := ihl hl
      by_cases ha0 : a ≥ (0#i64)
      · refine ⟨a, ?_, halo, halt, le_trans haln hle⟩
        unfold left_size_at
        rw [if_neg hv, ha]
        simp only [Std.pure_bind]
        rw [if_pos ha0]
      · obtain ⟨b, hb, hblo, hblt, hbln⟩ := ihr hr
        refine ⟨b, ?_, hblo, hblt, le_trans hbln hle2⟩
        unfold left_size_at
        rw [if_neg hv, ha]
        simp only [Std.pure_bind]
        rw [if_neg ha0, hb]

/-- `right_size_at` returns `ok` of a value in `[−1, 2^63)`, whenever the tree is small. -/
theorem right_size_at_eq (t : Tree) (x : Std.I64)
    (h : (nodeCount t : ℤ) < 9223372036854775808) :
    ∃ m : Std.I64, right_size_at t x = ok m ∧ (-1 : ℤ) ≤ m.val ∧ m.val < 9223372036854775808 ∧
      m.val ≤ (nodeCount t : ℤ) := by
  induction t using Tree.rec with
  | Null =>
    exact ⟨(-1)#i64, by simp only [right_size_at], by norm_num, by norm_num, by norm_num⟩
  | Node v l r ihl ihr =>
    have hnode : (nodeCount (Tree.Node v l r) : ℤ)
        = (nodeCount l : ℤ) + 1 + (nodeCount r : ℤ) := by
      simp only [nodeCount]; push_cast; ring
    have hl : (nodeCount l : ℤ) < 9223372036854775808 := by omega
    have hr : (nodeCount r : ℤ) < 9223372036854775808 := by omega
    have hle : (nodeCount l : ℤ) ≤ (nodeCount (Tree.Node v l r) : ℤ) := by omega
    have hle2 : (nodeCount r : ℤ) ≤ (nodeCount (Tree.Node v l r) : ℤ) := by omega
    by_cases hv : v = x
    · obtain ⟨m, hm, hmv⟩ := size_eq r hr
      refine ⟨m, ?_, by rw [hmv]; omega, by rw [hmv]; omega, by rw [hmv]; omega⟩
      unfold right_size_at
      rw [if_pos hv, hm]
    · obtain ⟨a, ha, halo, halt, haln⟩ := ihl hl
      by_cases ha0 : a ≥ (0#i64)
      · refine ⟨a, ?_, halo, halt, le_trans haln hle⟩
        unfold right_size_at
        rw [if_neg hv, ha]
        simp only [Std.pure_bind]
        rw [if_pos ha0]
      · obtain ⟨b, hb, hblo, hblt, hbln⟩ := ihr hr
        refine ⟨b, ?_, hblo, hblt, le_trans hbln hle2⟩
        unfold right_size_at
        rw [if_neg hv, ha]
        simp only [Std.pure_bind]
        rw [if_neg ha0, hb]

/-- The function returns a result r (a Bool) and does not fail for every input satisfying the preconditions.
  Preconditions: root is a binary tree with exactly n nodes; n is odd and 1 <= n <= 100; the node values are pairwise distinct and are exactly the integers 1,2,...,n; 1 <= x <= n, so the node whose value is x exists in root. -/
theorem spec_2 (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val) :
    ∃ r : Bool, btree_game_winning_move root n x = ok r := by
  have hbound : (nodeCount root : ℤ) < 9223372036854775808 := by
    have : nodeCount root ≤ 100 := by omega
    omega
  obtain ⟨left, hleft, hlo, hhi, hln⟩ := left_size_at_eq root x hbound
  obtain ⟨right, hright, hlo2, hhi2, hrn⟩ := right_size_at_eq root x hbound
  -- bounds on n: 1 ≤ n ≤ 100
  have hn_lo' : (1:ℤ) ≤ n.val := hn_lo
  have hn_hi' : n.val ≤ 100 := hn_hi
  have hroot100 : nodeCount root ≤ 100 := by omega
  have hlle : left.val ≤ 100 := by omega
  have hrle : right.val ≤ 100 := by omega
  unfold btree_game_winning_move
  rw [hleft, hright]
  simp only [Std.pure_bind]
  by_cases hL : left < 0#i64
  · exact ⟨false, by simp only [if_pos hL]⟩
  · by_cases hR : right < 0#i64
    · refine ⟨false, ?_⟩
      simp only [if_neg hL, if_pos hR]
    · simp only [if_neg hL, if_neg hR]
      have e1 : (1#i64).val = 1 := rfl
      have e2 : (2#i64).val = 2 := rfl
      have hn0 : (0:ℤ) ≤ n.val := by omega
      have e0 : (0#i64).val = 0 := rfl
      have hln : (0:ℤ) ≤ left.val := by
        by_contra h; exact hL (by rw [IScalar.lt_equiv, e0]; omega)
      have hrn : (0:ℤ) ≤ right.val := by
        by_contra h; exact hR (by rw [IScalar.lt_equiv, e0]; omega)
      -- reduce the scalar operations; all stay in range
      obtain ⟨i, hi, hiv⟩ := sub_small n (1#i64) (by rw [e1]; omega) (by rw [e1]; omega)
      obtain ⟨i1, hi1, hi1v⟩ := sub_range i left (by rw [hiv, e1]; omega) (by rw [hiv, e1]; omega)
      obtain ⟨ps, hps, hpsv⟩ := sub_range i1 right (by rw [hi1v, hiv, e1]; omega) (by rw [hi1v, hiv, e1]; omega)
      rw [hi, Std.pure_bind, hi1, Std.pure_bind, hps, Std.pure_bind]
      have hi0 : (0:ℤ) ≤ i.val := by rw [hiv]; omega
      have hpsle : ps.val ≤ 100 := by rw [hpsv]; omega
      -- helper: a scalar comparison `if p then ok a else ok b` returns ok of a or b
      -- both branches give a value in range; the final bool is decide (best1*2 > n)
      have hln0 : (0:ℤ) ≤ left.val := hln
      by_cases hb : right > left
      · rw [if_pos hb]
        simp only [Std.pure_bind]
        by_cases hb2 : ps > right
        · rw [if_pos hb2]
          have hp0 : (0:ℤ) ≤ ps.val := by
            have := (IScalar.lt_equiv right ps).mp hb2; omega
          simp only [Std.pure_bind]
          obtain ⟨i2, hi2, hi2v⟩ := mul_small ps (2#i64) (by rw [e2]; omega) (by rw [e2]; omega)
          rw [hi2, Std.pure_bind]
          exact ⟨decide (i2 > n), rfl⟩
        · rw [if_neg hb2]
          simp only [Std.pure_bind]
          obtain ⟨i2, hi2, hi2v⟩ := mul_small right (2#i64) (by rw [e2]; omega) (by rw [e2]; omega)
          rw [hi2, Std.pure_bind]
          exact ⟨decide (i2 > n), rfl⟩
      · rw [if_neg hb]
        simp only [Std.pure_bind]
        by_cases hb2 : ps > left
        · rw [if_pos hb2]
          have hp0 : (0:ℤ) ≤ ps.val := by
            have := (IScalar.lt_equiv left ps).mp hb2; omega
          simp only [Std.pure_bind]
          obtain ⟨i2, hi2, hi2v⟩ := mul_small ps (2#i64) (by rw [e2]; omega) (by rw [e2]; omega)
          rw [hi2, Std.pure_bind]
          exact ⟨decide (i2 > n), rfl⟩
        · rw [if_neg hb2]
          simp only [Std.pure_bind]
          obtain ⟨i2, hi2, hi2v⟩ := mul_small left (2#i64) (by rw [e2]; omega) (by rw [e2]; omega)
          rw [hi2, Std.pure_bind]
          exact ⟨decide (i2 > n), rfl⟩

theorem spec_2_neg :
    ¬ (∀ (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val), ∃ r : Bool, btree_game_winning_move root n x = ok r) := by
  sorry

/-- Whenever the function returns true, max(L, R, P) >= (n+1)/2, where L is the number of nodes in the left child subtree of the node with value x, R is the number of nodes in its right child subtree, and P = n - 1 - L - R.
  Preconditions: root is a binary tree with exactly n nodes; n is odd and 1 <= n <= 100; the node values are pairwise distinct and are exactly the integers 1,2,...,n; 1 <= x <= n, so the node whose value is x exists in root. -/
theorem spec_3 (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val) :
    ∀ r : Bool,
      btree_game_winning_move root n x = ok r → r = true →
        max (leftSize root x.val)
            (max (rightSize root x.val) (parentSize root n.val.toNat x.val)) ≥
          (n.val.toNat + 1) / 2 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val), ∀ r : Bool,
      btree_game_winning_move root n x = ok r → r = true →
        max (leftSize root x.val)
            (max (rightSize root x.val) (parentSize root n.val.toNat x.val)) ≥
          (n.val.toNat + 1) / 2) := by
  sorry

/-- Whenever the function returns false, max(L, R, P) <= (n-1)/2, where L is the number of nodes in the left child subtree of the node with value x, R is the number of nodes in its right child subtree, and P = n - 1 - L - R.
  Preconditions: root is a binary tree with exactly n nodes; n is odd and 1 <= n <= 100; the node values are pairwise distinct and are exactly the integers 1,2,...,n; 1 <= x <= n, so the node whose value is x exists in root. -/
theorem spec_4 (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val) :
    ∀ r : Bool,
      btree_game_winning_move root n x = ok r → r = false →
        max (leftSize root x.val)
            (max (rightSize root x.val) (parentSize root n.val.toNat x.val)) ≤
          (n.val.toNat - 1) / 2 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val), ∀ r : Bool,
      btree_game_winning_move root n x = ok r → r = false →
        max (leftSize root x.val)
            (max (rightSize root x.val) (parentSize root n.val.toNat x.val)) ≤
          (n.val.toNat - 1) / 2) := by
  sorry

/-- Whenever the function returns true, there exists a node y in root with value y != x such that y is adjacent to the node with value x and the connected component containing y after deleting the node with value x from the tree has size > n/2.
  Preconditions: root is a binary tree with exactly n nodes; n is odd and 1 <= n <= 100; the node values are pairwise distinct and are exactly the integers 1,2,...,n; 1 <= x <= n, so the node whose value is x exists in root. -/
theorem spec_5 (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val) :
    ∀ r : Bool,
      btree_game_winning_move root n x = ok r → r = true →
        ∃ y : Std.I64,
          occurs y.val root ∧ y.val ≠ x.val ∧ Adj root x.val y.val ∧
            componentSize root x.val y.val > n.val.toNat / 2 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val), ∀ r : Bool,
      btree_game_winning_move root n x = ok r → r = true →
        ∃ y : Std.I64,
          occurs y.val root ∧ y.val ≠ x.val ∧ Adj root x.val y.val ∧
            componentSize root x.val y.val > n.val.toNat / 2) := by
  sorry

/-- If the node with value x has a neighbor y such that the connected component containing y after deleting the node with value x from the tree has size > n/2, then the function returns a result r and r = true.
  Preconditions: root is a binary tree with exactly n nodes; n is odd and 1 <= n <= 100; the node values are pairwise distinct and are exactly the integers 1,2,...,n; 1 <= x <= n, so the node whose value is x exists in root. -/
theorem spec_6 (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val) :
    (∃ y : Std.I64,
        occurs y.val root ∧ y.val ≠ x.val ∧ Adj root x.val y.val ∧
          componentSize root x.val y.val > n.val.toNat / 2) →
      ∃ r : Bool, btree_game_winning_move root n x = ok r ∧ r = true := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val), (∃ y : Std.I64,
        occurs y.val root ∧ y.val ≠ x.val ∧ Adj root x.val y.val ∧
          componentSize root x.val y.val > n.val.toNat / 2) →
      ∃ r : Bool, btree_game_winning_move root n x = ok r ∧ r = true) := by
  sorry

/-- Let root' be the tree obtained from root by swapping the left and right child subtrees of the node with value x, leaving all other nodes and values unchanged. Then both calls btree_game_winning_move(root, n, x) and btree_game_winning_move(root', n, x) return results, and the returned Bools are equal.
  Preconditions: root is a binary tree with exactly n nodes; n is odd and 1 <= n <= 100; the node values are pairwise distinct and are exactly the integers 1,2,...,n; 1 <= x <= n, so the node whose value is x exists in root. -/
theorem spec_7 (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val) :
    ∃ r r' : Bool,
      btree_game_winning_move root n x = ok r ∧
        btree_game_winning_move (swapAt x.val root) n x = ok r' ∧ r = r' := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val), ∃ r r' : Bool,
      btree_game_winning_move root n x = ok r ∧
        btree_game_winning_move (swapAt x.val root) n x = ok r' ∧ r = r') := by
  sorry

/-- Let root' be the mirror image of root, defined by recursively swapping the left and right child of every node. Then both calls btree_game_winning_move(root, n, x) and btree_game_winning_move(root', n, x) return results, and the returned Bools are equal.
  Preconditions: root is a binary tree with exactly n nodes; n is odd and 1 <= n <= 100; the node values are pairwise distinct and are exactly the integers 1,2,...,n; 1 <= x <= n, so the node whose value is x exists in root. -/
theorem spec_8 (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val) :
    ∃ r r' : Bool,
      btree_game_winning_move root n x = ok r ∧
        btree_game_winning_move (mirror root) n x = ok r' ∧ r = r' := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (root : Tree) (n x : Std.I64)
    (hsize : nodeCount root = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup : (values root).Nodup)
    (hvalues : ∀ a : Int, a ∈ values root ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val), ∃ r r' : Bool,
      btree_game_winning_move root n x = ok r ∧
        btree_game_winning_move (mirror root) n x = ok r' ∧ r = r') := by
  sorry

/-- If the node with value x has left-subtree size L and right-subtree size R in both root1 and root2, then both calls btree_game_winning_move(root1, n, x) and btree_game_winning_move(root2, n, x) return results, and the returned Bools are equal.
  Preconditions: root1 and root2 are binary trees, each with exactly n nodes; n is odd and 1 <= n <= 100; in each tree the node values are pairwise distinct and are exactly the integers 1,2,...,n; 1 <= x <= n, so the node whose value is x exists in each tree. -/
theorem spec_9 (root1 root2 : Tree) (n x : Std.I64)
    (hsize1 : nodeCount root1 = n.val.toNat)
    (hsize2 : nodeCount root2 = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup1 : (values root1).Nodup)
    (hvalues1 : ∀ a : Int, a ∈ values root1 ↔ 1 ≤ a ∧ a ≤ n.val)
    (hnodup2 : (values root2).Nodup)
    (hvalues2 : ∀ a : Int, a ∈ values root2 ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val) :
    leftSize root1 x.val = leftSize root2 x.val →
      rightSize root1 x.val = rightSize root2 x.val →
        ∃ r1 r2 : Bool,
          btree_game_winning_move root1 n x = ok r1 ∧
            btree_game_winning_move root2 n x = ok r2 ∧ r1 = r2 := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (root1 root2 : Tree) (n x : Std.I64)
    (hsize1 : nodeCount root1 = n.val.toNat)
    (hsize2 : nodeCount root2 = n.val.toNat)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 100) (hn_odd : Odd n.val)
    (hnodup1 : (values root1).Nodup)
    (hvalues1 : ∀ a : Int, a ∈ values root1 ↔ 1 ≤ a ∧ a ≤ n.val)
    (hnodup2 : (values root2).Nodup)
    (hvalues2 : ∀ a : Int, a ∈ values root2 ↔ 1 ≤ a ∧ a ≤ n.val)
    (hx_lo : 1 ≤ x.val) (hx_hi : x.val ≤ n.val), leftSize root1 x.val = leftSize root2 x.val →
      rightSize root1 x.val = rightSize root2 x.val →
        ∃ r1 r2 : Bool,
          btree_game_winning_move root1 n x = ok r1 ∧
            btree_game_winning_move root2 n x = ok r2 ∧ r1 = r2) := by
  sorry

end AegisSpec.BtreeGameWinningMove
