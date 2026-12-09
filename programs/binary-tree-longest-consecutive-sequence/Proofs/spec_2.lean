import Aegis.LongestConsecutive.Code.Funs

/-
Proof of `spec_2` (binary-tree-longest-consecutive-sequence).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.LongestConsecutive.longest_consecutive`

LeetCode problem `binary-tree-longest-consecutive-sequence`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.LongestConsecutive

open Aegis.LongestConsecutive

def nodeVal : Tree → Option Int
  | Tree.Null => none
  | Tree.Node v _ _ => some v.val

def nodeCount : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => nodeCount l + nodeCount r + 1

def treeHeight : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + max (treeHeight l) (treeHeight r)

def nodeList : Tree → List Tree
  | Tree.Null => []
  | Tree.Node v l r => Tree.Node v l r :: (nodeList l ++ nodeList r)

def valueList : Tree → List Int
  | Tree.Null => []
  | Tree.Node v l r => v.val :: (valueList l ++ valueList r)

def ValuesInRange (t : Tree) : Prop := ∀ x ∈ valueList t, -30000 ≤ x ∧ x ≤ 30000

def leftChild : Tree → Tree
  | Tree.Null => Tree.Null
  | Tree.Node _ l _ => l

def rightChild : Tree → Tree
  | Tree.Null => Tree.Null
  | Tree.Node _ _ r => r

def IsChild (p c : Tree) : Prop :=
  match p with
  | Tree.Null => False
  | Tree.Node _ l r => (c = l ∨ c = r) ∧ c ≠ Tree.Null

def ConsecStep (p c : Tree) : Prop :=
  IsChild p c ∧ ∃ a : Int, nodeVal p = some a ∧ nodeVal c = some (a + 1)

def AtMostOneChild : Tree → Prop
  | Tree.Null => True
  | Tree.Node _ Tree.Null _ => True
  | Tree.Node _ _ Tree.Null => True
  | Tree.Node _ _ _ => False

def ChainStep : List Tree → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => ConsecStep a b ∧ ChainStep (b :: rest)

def IsConsecPath (root : Tree) (path : List Tree) : Prop :=
  path ≠ [] ∧ (∀ u, path.head? = some u → u ∈ nodeList root) ∧ ChainStep path

def extendDown (w : Int) : Tree → Nat
  | Tree.Null => 0
  | Tree.Node a l r =>
      if a.val = w + 1 then 1 + max (extendDown a.val l) (extendDown a.val r) else 0

def maxFromRoot : Tree → Nat
  | Tree.Null => 0
  | Tree.Node v l r => 1 + max (extendDown v.val l) (extendDown v.val r)

def maxDown : Tree → Nat
  | Tree.Null => 0
  | Tree.Node v l r => max (maxDown l) (max (maxDown r) (maxFromRoot (Tree.Node v l r)))

inductive InsertLeaf : Tree → Tree → Prop where
  | left (v w : Std.I64) (rest : Tree) :
      InsertLeaf (Tree.Node v Tree.Null rest)
        (Tree.Node v (Tree.Node w Tree.Null Tree.Null) rest)
  | right (v w : Std.I64) (l : Tree) :
      InsertLeaf (Tree.Node v l Tree.Null)
        (Tree.Node v l (Tree.Node w Tree.Null Tree.Null))
  | node_left {v : Std.I64} {l r l' : Tree} (h : InsertLeaf l l') :
      InsertLeaf (Tree.Node v l r) (Tree.Node v l' r)
  | node_right {v : Std.I64} {l r r' : Tree} (h : InsertLeaf r r') :
      InsertLeaf (Tree.Node v l r) (Tree.Node v l r')

inductive SwapsChildren : Tree → Tree → Prop where
  | null : SwapsChildren Tree.Null Tree.Null
  | keep {v : Std.I64} {l r l' r' : Tree} (hl : SwapsChildren l l')
      (hr : SwapsChildren r r') :
      SwapsChildren (Tree.Node v l r) (Tree.Node v l' r')
  | swap {v : Std.I64} {l r l' r' : Tree} (hl : SwapsChildren l l')
      (hr : SwapsChildren r r') :
      SwapsChildren (Tree.Node v l r) (Tree.Node v r' l')

/-- The function returns a result r and r is the maximum length of a consecutive downward path in root. That is: (1) there exists a downward path n0, n1, ..., n_{r-1} in root (a sequence of r nodes where each n_{i+1} is the left or right child of n_i) such that for every i with 0 <= i < r-1, val(n_{i+1}) = val(n_i) + 1; and (2) for every consecutive downward path in root of length k, k <= r.
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive. -/
theorem spec_1 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        (∃ path : List Tree,
          IsConsecPath root path ∧ res.val = (path.length : Int)) ∧
        (∀ path : List Tree,
          IsConsecPath root path → (path.length : Int) ≤ res.val) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root), ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        (∃ path : List Tree,
          IsConsecPath root path ∧ res.val = (path.length : Int)) ∧
        (∀ path : List Tree,
          IsConsecPath root path → (path.length : Int) ≤ res.val)) := by
  sorry

end AegisSpec.LongestConsecutive

section -- inlined from Aegis.LongestConsecutive.Helper

/-!
Helper lemmas about the `dfs` function used by `longest_consecutive`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option maxRecDepth 8000

namespace Aegis.LongestConsecutive

/-- Count of nodes in a subtree (mirrors the spec definition). -/
def nodeCount' : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => nodeCount' l + nodeCount' r + 1

/-- The "combine" step of `dfs` computes the maximum of the two subtree
    results and the current run length. -/
theorem combine_eq (cur lb rb : Std.I64) :
    (do
        let left_best ← ok lb
        let right_best ← ok rb
        let best ← if left_best > cur then ok left_best else ok cur
        if right_best > best then ok right_best else ok best)
      = ok (max rb (max lb cur)) := by
  have maxok : ∀ x y : Std.I64,
      (if x > y then ok x else ok y) = ok (max y x) := by
    intro x y; rw [max_def]
    by_cases h : x > y
    · simp only [h, if_true, if_pos h.le]
    · simp only [h, if_false]
      split_ifs with hy
      · have hxy : x ≤ y := by simpa [gt_iff_lt, not_lt] using h
        exact congrArg ok (le_antisymm hy hxy)
      · rfl
  simp only [bind_ok]
  have hlbcur : ¬ lb > cur → max lb cur = cur := fun h => max_eq_right (not_lt.mp h)
  by_cases h1 : lb > cur
  · simp only [h1, if_true, bind_ok]
    rw [maxok rb lb]
    congr 1
    rw [max_eq_left h1.le, max_comm]
  · simp only [h1, if_false, bind_ok]
    rw [maxok rb cur]
    congr 1
    rw [hlbcur h1, max_comm]

/-- Every 64-bit scalar value lies in the valid integer range. -/
theorem I64_val_bounds (a : Std.I64) :
    -(2^63) ≤ a.val ∧ a.val < 2^63 := by
  refine ⟨?_, ?_⟩
  · have h := BitVec.le_toInt a.bv
    show -(2^(IScalarTy.I64.numBits - 1)) ≤ a.bv.toInt
    exact h
  · have h := BitVec.toInt_lt (x := a.bv)
    show a.bv.toInt < 2^(IScalarTy.I64.numBits - 1)
    exact h

/-- Adding `1` to an in-range scalar returns `ok` of the successor value. -/
theorem add_one_eq (prev : Std.I64)
    (hprev : prev.val + 1 ≤ IScalar.cMax IScalarTy.I64) :
    (prev + 1#i64 : Result (IScalar IScalarTy.I64))
      = Result.ok (Aeneas.Std.I64.ofIntCore (prev.val + 1)
          (by
            obtain ⟨hlo, hhi⟩ := I64_val_bounds prev
            have hnb : IScalarTy.I64.numBits - 1 = 63 := rfl
            rw [hnb]
            refine ⟨by linarith, ?_⟩
            have hcmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := rfl
            rw [hcmax] at hprev
            omega)) := by
  unfold Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalar.add
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.IScalar.check_bounds
  obtain ⟨hlo, hhi⟩ := I64_val_bounds prev
  have h1 : ((1#i64 : Std.I64)).val = 1 := rfl
  have hbnd : decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ prev.val + 1 ∧
      prev.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1)) = true := by
    have hnb : IScalarTy.I64.numBits - 1 = 63 := rfl
    have hcmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := rfl
    have hprop : -2 ^ (IScalarTy.I64.numBits - 1) ≤ prev.val + 1 ∧
        prev.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rw [hnb]
      rw [hcmax] at hprev
      constructor
      · linarith
      · omega
    rw [decide_eq_true_iff]; exact hprop
  simp only [h1, hbnd, dif_pos, ofOption]
  rfl

/-- Mirrors `valueList`: the list of all node values in a tree. -/
def nodeVals : Tree → List Int
  | Tree.Null => []
  | Tree.Node v l r => v.val :: (nodeVals l ++ nodeVals r)

/-- All node values lie in the forbidden range. -/
def NodeBounded (t : Tree) : Prop := ∀ x ∈ nodeVals t, -30000 ≤ x ∧ x ≤ 30000

theorem NodeBounded.left {v : Std.I64} {l r : Tree}
    (h : NodeBounded (Tree.Node v l r)) : NodeBounded l := by
  intro x hx
  have hxmem : x ∈ nodeVals (Tree.Node v l r) := by
    simp only [nodeVals, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl hx)
  exact h x hxmem

theorem NodeBounded.right {v : Std.I64} {l r : Tree}
    (h : NodeBounded (Tree.Node v l r)) : NodeBounded r := by
  intro x hx
  have hxmem : x ∈ nodeVals (Tree.Node v l r) := by
    simp only [nodeVals, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr hx)
  exact h x hxmem

theorem NodeBounded.node {t : Tree} (h : NodeBounded t) (v : Std.I64)
    (l r : Tree) (hv : t = Tree.Node v l r) : -30000 ≤ v.val ∧ v.val ≤ 30000 := by
  subst hv
  exact h v.val (by simp [nodeVals])

set_option maxRecDepth 100000 in
/-- Key correctness property of `dfs`: it always returns `ok r` with
    `1 ≤ r ≤ nodeCount' node + prev_len` whenever `node ≠ Null`, and `r = 0`
    for `Null`. -/
theorem dfs_spec (node : Tree) (prev : Std.I64) (has_prev : Bool)
    (prev_len : Std.I64)
    (hbound : prev.val ≤ 30000)
    (hsize : (nodeCount' node : Int) + prev_len.val ≤ 30000)
    (hval : NodeBounded node) :
    (0 : Int) ≤ prev_len.val →
    ∃ r : Std.I64,
      dfs node prev has_prev prev_len = ok r ∧
      r.val ≤ (nodeCount' node : Int) + prev_len.val ∧
      (node ≠ Tree.Null → 1 ≤ r.val) := by
  induction node using Tree.rec generalizing prev has_prev prev_len with
  | Null =>
      intro hpos
      refine ⟨0#i64, ?_, ?_, ?_⟩
      · simp only [dfs, Tree.Null]
      · show (0#i64).val ≤ _
        simp only [nodeCount', Int.ofNat_zero]
        have : (0#i64).val = (0 : Int) := rfl
        rw [this]; linarith
      · intro h; exact absurd rfl h
  | Node v left right ihl ihr =>
      simp only [dfs]
      rcases has_prev with rfl | rfl
      · -- has_prev = false : cur = 1
        intro hpos
        simp only [Bool.false_eq_true, if_false, bind_ok]
        have hvb : -30000 ≤ v.val ∧ v.val ≤ 30000 := hval.node v left right rfl
        have hsz : (nodeCount' left : Int) + ((1#i64 : Std.I64).val) ≤ 30000 := by
          have hpar : (nodeCount' (Tree.Node v left right) : Int) + prev_len.val ≤ 30000 := hsize
          have h1v : ((1#i64 : Std.I64).val) = 1 := rfl
          have hlc : (nodeCount' left : Int) + 1 ≤ (nodeCount' (Tree.Node v left right) : Int) := by
            have h1 : nodeCount' left + 1 ≤ nodeCount' (Tree.Node v left right) := by
              simp only [nodeCount']; omega
            exact_mod_cast h1
          rw [h1v]
          have hpl : (0 : Int) ≤ prev_len.val := hpos
          omega
        have hszr : (nodeCount' right : Int) + ((1#i64 : Std.I64).val) ≤ 30000 := by
          have hpar : (nodeCount' (Tree.Node v left right) : Int) + prev_len.val ≤ 30000 := hsize
          have h1v : ((1#i64 : Std.I64).val) = 1 := rfl
          have hrc : (nodeCount' right : Int) + 1 ≤ (nodeCount' (Tree.Node v left right) : Int) := by
            have h1 : nodeCount' right + 1 ≤ nodeCount' (Tree.Node v left right) := by
              simp only [nodeCount']; omega
            exact_mod_cast h1
          rw [h1v]
          omega
        -- recursive calls: dfs left v true 1, dfs right v true 1
        obtain ⟨bl, hbl_eq, hbl_ub, hbl_lo⟩ :=
          ihl v true (1#i64) hvb.right hsz hval.left (by norm_num)
        obtain ⟨br, hbr_eq, hbr_ub, hbr_lo⟩ :=
          ihr v true (1#i64) hvb.right hszr hval.right (by norm_num)
        rw [hbl_eq, hbr_eq]
        rw [combine_eq (1#i64) bl br]
        refine ⟨max br (max bl (1#i64)), rfl, ?_, ?_⟩
        · -- upper bound
          have hblv := hbl_ub
          have hbrv := hbr_ub
          show (max br (max bl (1#i64))).val ≤ _
          simp only [IScalar.coe_max]
          have h1v : ((1#i64 : Std.I64)).val = 1 := rfl
          rw [h1v] at hblv hbrv
          simp only [nodeCount']
          push_cast
          omega
        · -- lower bound
          intro _
          show (1 : Int) ≤ (max br (max bl (1#i64))).val
          simp only [IScalar.coe_max]
          have h1v : ((1#i64 : Std.I64)).val = 1 := rfl
          rw [h1v]
          omega
      · -- has_prev = true
        intro hpos
        have hvb : -30000 ≤ v.val ∧ v.val ≤ 30000 := hval.node v left right rfl
        have hplen_le : prev_len.val ≤ 30000 := by
          have hc : (nodeCount' (Tree.Node v left right) : Int) ≥ 0 := by positivity
          omega
        have hplen_cmax : prev_len.val + 1 ≤ IScalar.cMax IScalarTy.I64 := by
          have hcmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := rfl
          rw [hcmax]; omega
        have hprev_cmax : prev.val + 1 ≤ IScalar.cMax IScalarTy.I64 := by
          have hcmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := rfl
          rw [hcmax]; omega
        set xc : Std.I64 := Aeneas.Std.I64.ofIntCore (prev.val + 1)
          (by
            obtain ⟨hlo, hhi⟩ := I64_val_bounds prev
            have hnb : IScalarTy.I64.numBits - 1 = 63 := rfl
            rw [hnb]
            have hbig : (30001 : Int) < 2^63 := by norm_num
            refine ⟨by linarith, ?_⟩
            omega) with hxc
        set pc : Std.I64 := Aeneas.Std.I64.ofIntCore (prev_len.val + 1)
          (by
            obtain ⟨hlo, hhi⟩ := I64_val_bounds prev_len
            have hnb : IScalarTy.I64.numBits - 1 = 63 := rfl
            rw [hnb]
            have hbig : (30001 : Int) < 2^63 := by norm_num
            refine ⟨by linarith, ?_⟩
            omega) with hpc
        have hxcv : xc.val = prev.val + 1 := Aeneas.Std.I64.ofInt_val_eq _
        have hpcv : pc.val = prev_len.val + 1 := Aeneas.Std.I64.ofInt_val_eq _
        rcases eq_or_ne v.val (xc.val) with heq | hne
        · -- v = i : cur = pc
          have hveq : v = xc := IScalar.val_eq_imp v xc heq
          -- reduce `prev + 1#i64` to `ok xc`
          have e1 : (prev + 1#i64 : Result (IScalar IScalarTy.I64)) = ok xc :=
            add_one_eq prev hprev_cmax
          -- reduce `prev_len + 1#i64` to `ok pc`
          have e2 : (prev_len + 1#i64 : Result (IScalar IScalarTy.I64)) = ok pc :=
            add_one_eq prev_len hplen_cmax
          have hcur :
              (do
                let i ← prev + 1#i64
                if v = i
                then prev_len + 1#i64
                else ok 1#i64 : Result (IScalar IScalarTy.I64)) = ok pc := by
            rw [e1, bind_ok, hveq, if_pos rfl, e2]
          simp only [ite_true, hcur, bind_ok]
          have hcur_pos : (0 : Int) ≤ pc.val := by rw [hpcv]; omega
          have hszl : (nodeCount' left : Int) + pc.val ≤ 30000 := by
            rw [hpcv]
            have hpar : (nodeCount' (Tree.Node v left right) : Int) + prev_len.val ≤ 30000 := hsize
            have he : (nodeCount' (Tree.Node v left right)) =
                nodeCount' left + nodeCount' right + 1 := rfl
            rw [he] at hpar
            push_cast at hpar ⊢
            omega
          have hszr : (nodeCount' right : Int) + pc.val ≤ 30000 := by
            rw [hpcv]
            have hpar : (nodeCount' (Tree.Node v left right) : Int) + prev_len.val ≤ 30000 := hsize
            have he : (nodeCount' (Tree.Node v left right)) =
                nodeCount' left + nodeCount' right + 1 := rfl
            rw [he] at hpar
            push_cast at hpar ⊢
            omega
          obtain ⟨bl, hbl_eq, hbl_ub, hbl_lo⟩ :=
            ihl v true pc hvb.right hszl hval.left hcur_pos
          obtain ⟨br, hbr_eq, hbr_ub, hbr_lo⟩ :=
            ihr v true pc hvb.right hszr hval.right hcur_pos
          rw [hbl_eq, hbr_eq]
          rw [combine_eq pc bl br]
          refine ⟨max br (max bl pc), rfl, ?_, ?_⟩
          · have hblv := hbl_ub
            have hbrv := hbr_ub
            show (max br (max bl pc)).val ≤ _
            simp only [IScalar.coe_max]
            rw [hpcv] at hblv hbrv
            simp only [nodeCount']
            push_cast
            omega
          · intro _
            show (1 : Int) ≤ (max br (max bl pc)).val
            simp only [IScalar.coe_max]
            rw [hpcv]
            omega
        · -- v ≠ i : cur = 1
          have hveq : ¬ v = xc := fun h => hne (by rw [h])
          have e1 : (prev + 1#i64 : Result (IScalar IScalarTy.I64)) = ok xc :=
            add_one_eq prev hprev_cmax
          have hcur :
              (do
                let i ← prev + 1#i64
                if v = i
                then prev_len + 1#i64
                else ok 1#i64 : Result (IScalar IScalarTy.I64)) = ok (1#i64) := by
            rw [e1, bind_ok, if_neg hveq]
          simp only [ite_true, hcur, bind_ok]
          have hsz : (nodeCount' left : Int) + ((1#i64 : Std.I64).val) ≤ 30000 := by
            have hpar : (nodeCount' (Tree.Node v left right) : Int) + prev_len.val ≤ 30000 := hsize
            have h1v : ((1#i64 : Std.I64).val) = 1 := rfl
            have hlc : (nodeCount' left : Int) + 1 ≤ (nodeCount' (Tree.Node v left right) : Int) := by
              have h1 : nodeCount' left + 1 ≤ nodeCount' (Tree.Node v left right) := by
                simp only [nodeCount']; omega
              exact_mod_cast h1
            rw [h1v]
            have hpl : (0 : Int) ≤ prev_len.val := hpos
            omega
          have hszr : (nodeCount' right : Int) + ((1#i64 : Std.I64).val) ≤ 30000 := by
            have hpar : (nodeCount' (Tree.Node v left right) : Int) + prev_len.val ≤ 30000 := hsize
            have h1v : ((1#i64 : Std.I64).val) = 1 := rfl
            have hrc : (nodeCount' right : Int) + 1 ≤ (nodeCount' (Tree.Node v left right) : Int) := by
              have h1 : nodeCount' right + 1 ≤ nodeCount' (Tree.Node v left right) := by
                simp only [nodeCount']; omega
              exact_mod_cast h1
            rw [h1v]
            have hpl : (0 : Int) ≤ prev_len.val := hpos
            omega
          obtain ⟨bl, hbl_eq, hbl_ub, hbl_lo⟩ :=
            ihl v true (1#i64) hvb.right hsz hval.left (by norm_num)
          obtain ⟨br, hbr_eq, hbr_ub, hbr_lo⟩ :=
            ihr v true (1#i64) hvb.right hszr hval.right (by norm_num)
          rw [hbl_eq, hbr_eq]
          rw [combine_eq (1#i64) bl br]
          refine ⟨max br (max bl (1#i64)), rfl, ?_, ?_⟩
          · have hblv := hbl_ub
            have hbrv := hbr_ub
            show (max br (max bl (1#i64))).val ≤ _
            simp only [IScalar.coe_max]
            have h1v : ((1#i64 : Std.I64)).val = 1 := rfl
            rw [h1v] at hblv hbrv
            simp only [nodeCount']
            push_cast
            omega
          · intro _
            show (1 : Int) ≤ (max br (max bl (1#i64))).val
            simp only [IScalar.coe_max]
            have h1v : ((1#i64 : Std.I64)).val = 1 := rfl
            rw [h1v]
            omega

end Aegis.LongestConsecutive

end -- Aegis.LongestConsecutive.Helper

namespace AegisSpec.LongestConsecutive
open Aegis.LongestConsecutive

/-- The function returns a result r and 1 <= r <= n, where n is the total number of nodes in root.
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive. -/
theorem spec_2 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        1 ≤ res.val ∧ res.val ≤ (nodeCount root : Int) := by
  -- Relate `nodeVals`/`nodeCount'` (from `Dev`) to `valueList`/`nodeCount`.
  have hvalist : ∀ t : Tree, valueList t = nodeVals t := by
    intro t
    induction t with
    | Null => rfl
    | Node v l r ihl ihr =>
        simp only [valueList, nodeVals, ihl, ihr]
  have hncount : ∀ t : Tree, nodeCount t = nodeCount' t := by
    intro t
    induction t with
    | Null => rfl
    | Node v l r ihl ihr =>
        simp only [nodeCount, nodeCount', ihl, ihr]
  -- Convert `ValuesInRange` into `NodeBounded`.
  have hbdd : NodeBounded root := by
    intro x hx
    rw [← hvalist] at hx
    exact hval x hx
  -- Size constraint.
  have hsz : (nodeCount' root : Int) + ((0#i64 : Std.I64).val) ≤ 30000 := by
    have h0 : ((0#i64 : Std.I64)).val = (0 : Int) := rfl
    rw [h0, ← hncount]
    have : (nodeCount root : Int) ≤ 30000 := by exact_mod_cast hhi
    simpa using this
  have hbound : ((0#i64 : Std.I64)).val ≤ 30000 := by
    show ((0#i64 : Std.I64)).val ≤ 30000
    norm_num
  have hpos : (0 : Int) ≤ ((0#i64 : Std.I64)).val := by norm_num
  obtain ⟨r, hr_eq, hr_ub, hr_lo⟩ :=
    dfs_spec root 0#i64 false 0#i64 hbound hsz hbdd hpos
  refine ⟨r, hr_eq, ?_, ?_⟩
  · exact hr_lo hne
  · rw [hncount] at *
    have h0 : ((0#i64 : Std.I64)).val = (0 : Int) := rfl
    rw [h0] at hr_ub
    simpa using hr_ub

theorem spec_2_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root), ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        1 ≤ res.val ∧ res.val ≤ (nodeCount root : Int)) := by
  sorry

/-- The function returns r = 1.
  Preconditions: root = Node(v, Null, Null) for some i64 v with -30000 <= v <= 30000. -/
theorem spec_3 (root : Tree) (v : Std.I64)
    (hroot : root = Tree.Node v Tree.Null Tree.Null)
    (hvlo : -30000 ≤ v.val) (hvhi : v.val ≤ 30000) :
    ∃ res : Std.I64, longest_consecutive root = ok res ∧ res.val = 1 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (root : Tree) (v : Std.I64)
    (hroot : root = Tree.Node v Tree.Null Tree.Null)
    (hvlo : -30000 ≤ v.val) (hvhi : v.val ≤ 30000), ∃ res : Std.I64, longest_consecutive root = ok res ∧ res.val = 1) := by
  sorry

/-- The function returns r = 2.
  Preconditions: root is either Node(v, Node(v+1, Null, Null), Null) or Node(v, Null, Node(v+1, Null, Null)), with -30000 <= v <= 29999. -/
theorem spec_4 (root : Tree) (v w : Std.I64)
    (hroot : root = Tree.Node v (Tree.Node w Tree.Null Tree.Null) Tree.Null ∨
      root = Tree.Node v Tree.Null (Tree.Node w Tree.Null Tree.Null))
    (hvlo : -30000 ≤ v.val) (hvhi : v.val ≤ 29999)
    (hw : w.val = v.val + 1) :
    ∃ res : Std.I64, longest_consecutive root = ok res ∧ res.val = 2 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (root : Tree) (v w : Std.I64)
    (hroot : root = Tree.Node v (Tree.Node w Tree.Null Tree.Null) Tree.Null ∨
      root = Tree.Node v Tree.Null (Tree.Node w Tree.Null Tree.Null))
    (hvlo : -30000 ≤ v.val) (hvhi : v.val ≤ 29999)
    (hw : w.val = v.val + 1), ∃ res : Std.I64, longest_consecutive root = ok res ∧ res.val = 2) := by
  sorry

/-- The function returns a result r and there exists a consecutive downward path in root of length r.
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive. -/
theorem spec_5 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        ∃ path : List Tree,
          IsConsecPath root path ∧ res.val = (path.length : Int) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root), ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        ∃ path : List Tree,
          IsConsecPath root path ∧ res.val = (path.length : Int)) := by
  sorry

/-- The function returns a result r and for every consecutive downward path in root of length k, k <= r.
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive. -/
theorem spec_6 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        ∀ path : List Tree,
          IsConsecPath root path → (path.length : Int) ≤ res.val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root), ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        ∀ path : List Tree,
          IsConsecPath root path → (path.length : Int) ≤ res.val) := by
  sorry

/-- Let r be the result of longest_consecutive(root) and r' be the result of longest_consecutive(root'). If both functions return results, then r' >= r.
  Preconditions: root is not Null and satisfies the node count and value range constraints; root' is obtained from root by attaching one new leaf node (with any value in [-30000, 30000]) to an empty left or right child of some node in root, and root' also satisfies the node count and value range constraints. -/
theorem spec_7 (root root' : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hins : InsertLeaf root root')
    (hlo' : 1 ≤ nodeCount root') (hhi' : nodeCount root' ≤ 30000)
    (hval' : ValuesInRange root')
    (res res' : Std.I64)
    (hres : longest_consecutive root = ok res)
    (hres' : longest_consecutive root' = ok res') :
    res.val ≤ res'.val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (root root' : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hins : InsertLeaf root root')
    (hlo' : 1 ≤ nodeCount root') (hhi' : nodeCount root' ≤ 30000)
    (hval' : ValuesInRange root')
    (res res' : Std.I64)
    (hres : longest_consecutive root = ok res)
    (hres' : longest_consecutive root' = ok res'), res.val ≤ res'.val) := by
  sorry

/-- Let r be the result of longest_consecutive(root) and r' be the result of longest_consecutive(root'). If both functions return results, then r' = r.
  Preconditions: root is not Null and satisfies the node count and value range constraints; root' is obtained from root by swapping the left and right subtrees at any set of nodes (i.e., replacing some Node(v, l, r) with Node(v, r, l)). -/
theorem spec_8 (root root' : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hswap : SwapsChildren root root')
    (res res' : Std.I64)
    (hres : longest_consecutive root = ok res)
    (hres' : longest_consecutive root' = ok res') :
    res'.val = res.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (root root' : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hswap : SwapsChildren root root')
    (res res' : Std.I64)
    (hres : longest_consecutive root = ok res)
    (hres' : longest_consecutive root' = ok res'), res'.val = res.val) := by
  sorry

/-- The function returns r = n, where n is the number of nodes in root.
  Preconditions: root is not Null; the tree is a single downward path (each node has at most one child); for every edge from a parent node to a child node, the child's value is exactly the parent's value + 1; all values are in [-30000, 30000]. -/
theorem spec_9 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hchain : ∀ u ∈ nodeList root, AtMostOneChild u)
    (hinc : ∀ u ∈ nodeList root, ∀ c : Tree, IsChild u c →
      ∃ a : Int, nodeVal u = some a ∧ nodeVal c = some (a + 1))
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧ res.val = (nodeCount root : Int) := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hchain : ∀ u ∈ nodeList root, AtMostOneChild u)
    (hinc : ∀ u ∈ nodeList root, ∀ c : Tree, IsChild u c →
      ∃ a : Int, nodeVal u = some a ∧ nodeVal c = some (a + 1))
    (hval : ValuesInRange root), ∃ res : Std.I64,
      longest_consecutive root = ok res ∧ res.val = (nodeCount root : Int)) := by
  sorry

/-- The function returns a result r and r = max(L, R, S), where: L is the maximum length of a consecutive downward path in the left subtree (0 if the left child is Null); R is the maximum length of a consecutive downward path in the right subtree (0 if the right child is Null); and S is the maximum length of a consecutive downward path in root that starts at the root.
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive. -/
theorem spec_10 (root : Tree) (v : Std.I64) (l r : Tree)
    (hroot : root = Tree.Node v l r)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        res.val =
          ((max (max (maxDown l) (maxDown r)) (maxFromRoot root) : Nat) : Int) := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (root : Tree) (v : Std.I64) (l r : Tree)
    (hroot : root = Tree.Node v l r)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root), ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        res.val =
          ((max (max (maxDown l) (maxDown r)) (maxFromRoot root) : Nat) : Int)) := by
  sorry

/-- The function returns a result r and r <= h, where h is the maximum number of nodes on any downward path in root (the height of the tree in nodes).
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive. -/
theorem spec_11 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧ res.val ≤ (treeHeight root : Int) := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root), ∃ res : Std.I64,
      longest_consecutive root = ok res ∧ res.val ≤ (treeHeight root : Int)) := by
  sorry

/-- The function returns a result r and r >= 2.
  Preconditions: root is not Null and satisfies the node count and value range constraints; there exists a node u in root with a child c such that val(c) = val(u) + 1. -/
theorem spec_12 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hedge : ∃ u ∈ nodeList root, ∃ c : Tree, ConsecStep u c) :
    ∃ res : Std.I64, longest_consecutive root = ok res ∧ 2 ≤ res.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hedge : ∃ u ∈ nodeList root, ∃ c : Tree, ConsecStep u c), ∃ res : Std.I64, longest_consecutive root = ok res ∧ 2 ≤ res.val) := by
  sorry

/-- The function returns a result r (i.e., it does not fail).
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive. -/
theorem spec_13 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64, longest_consecutive root = ok res := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root), ∃ res : Std.I64, longest_consecutive root = ok res) := by
  sorry

/-- The function returns a result r and r = 1.
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive; for every node u in root and every child c of u, val(c) != val(u)+1. -/
theorem spec_14 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hnone : ∀ u ∈ nodeList root, ∀ c : Tree, ¬ ConsecStep u c) :
    ∃ res : Std.I64, longest_consecutive root = ok res ∧ res.val = 1 := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root)
    (hnone : ∀ u ∈ nodeList root, ∀ c : Tree, ¬ ConsecStep u c), ∃ res : Std.I64, longest_consecutive root = ok res ∧ res.val = 1) := by
  sorry

end AegisSpec.LongestConsecutive
