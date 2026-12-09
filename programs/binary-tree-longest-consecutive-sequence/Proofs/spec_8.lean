import Aegis.LongestConsecutive.Code.Funs

/-
Proof of `spec_8` (binary-tree-longest-consecutive-sequence).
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

/-- The function returns a result r and 1 <= r <= n, where n is the total number of nodes in root.
  Preconditions: root is not Null; the number of nodes in root is between 1 and 30000 inclusive; every node's value is between -30000 and 30000 inclusive. -/
theorem spec_2 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧
        1 ≤ res.val ∧ res.val ≤ (nodeCount root : Int) := by
  sorry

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

/-- The DFS body, on successful inputs, computes `ok (max a (max b c))`. -/
theorem dfs_body_val (a b c : Std.I64) :
    ((do
        let left_best ← (ok a : Result Std.I64)
        let right_best ← (ok b : Result Std.I64)
        let best ← if left_best > c then ok left_best else ok c
        if right_best > best then ok right_best else ok best) : Result Std.I64) =
      ok (max a (max b c)) := by
  simp only [bind_ok]
  rcases lt_or_ge c a with hxz | hxz
  · -- c < a
    rw [if_pos hxz]
    simp only [bind_ok]
    rcases lt_or_ge a b with hyx | hyx
    · -- c < a, a < b : result b
      rw [if_pos hyx]; congr 1
      have hcb : c ≤ b := le_trans (le_of_lt hxz) (le_of_lt hyx)
      have hab : a ≤ b := le_of_lt hyx
      rw [max_eq_left hcb, max_eq_right hab]
    · -- c < a, b ≤ a : result a
      rw [if_neg (not_lt.mpr hyx)]; congr 1
      have hca : c ≤ a := le_of_lt hxz
      have hba : b ≤ a := hyx
      rw [max_eq_left (max_le hba hca)]
  · -- a ≤ c
    rw [if_neg (not_lt.mpr hxz)]
    simp only [bind_ok]
    rcases lt_or_ge c b with hzy | hzy
    · -- a ≤ c, c < b : result b
      rw [if_pos hzy]; congr 1
      have hcb : c ≤ b := le_of_lt hzy
      have hac : a ≤ c := hxz
      rw [max_eq_left hcb, max_eq_right (le_trans hac hcb)]
    · -- a ≤ c, b ≤ c : result c
      rw [if_neg (not_lt.mpr hzy)]; congr 1
      have hbc : b ≤ c := hzy
      have hca : a ≤ c := hxz
      rw [max_eq_right hbc, max_eq_right hca]

/-- The DFS inner body (after the two initial values are known) computes
`ok (max b (max a c))`. -/
theorem dfs_inner_val (a b c : Std.I64) :
    ((do
        let best ← if a > c then ok a else ok c
        if b > best then ok b else ok best) : Result Std.I64) =
      ok (max b (max a c)) := by
  rcases lt_or_ge c a with hxz | hxz
  · rw [if_pos hxz]
    simp only [bind_ok]
    rcases lt_or_ge a b with hyx | hyx
    · rw [if_pos hyx]; congr 1
      -- goal: b = max b (max a c), result is b
      have hca : c ≤ a := le_of_lt hxz
      have hab : a ≤ b := le_of_lt hyx
      have hcb : c ≤ b := le_trans hca hab
      rw [max_eq_left (max_le hab hcb)]
    · rw [if_neg (not_lt.mpr hyx)]; congr 1
      -- goal: a = max b (max a c), result is a
      have hca : c ≤ a := le_of_lt hxz
      have hba : b ≤ a := hyx
      rw [max_eq_left hca, max_eq_right hba]
  · rw [if_neg (not_lt.mpr hxz)]
    simp only [bind_ok]
    rcases lt_or_ge c b with hzy | hzy
    · rw [if_pos hzy]; congr 1
      rw [max_eq_right hxz, max_eq_left (le_of_lt hzy)]
    · rw [if_neg (not_lt.mpr hzy)]; congr 1
      -- goal: c = max b (max a c), result is c
      have hbc : b ≤ c := hzy
      have hac : a ≤ c := hxz
      rw [max_eq_right hac, max_eq_right hbc]

/-- The DFS body, on two successful inputs, computes the same value regardless of
the order of the two inputs. -/
theorem dfs_body_swap' (a b c : Std.I64) :
    ((do
        let left_best ← (ok a : Result Std.I64)
        let right_best ← (ok b : Result Std.I64)
        let best ← if left_best > c then ok left_best else ok c
        if right_best > best then ok right_best else ok best) : Result Std.I64) =
      ((do
        let left_best ← (ok b : Result Std.I64)
        let right_best ← (ok a : Result Std.I64)
        let best ← if left_best > c then ok left_best else ok c
        if right_best > best then ok right_best else ok best) : Result Std.I64) := by
  rw [dfs_body_val, dfs_body_val]
  congr 1
  simp only [max_comm, max_assoc, max_left_comm]

/-- The DFS body, on successful inputs, computes the same value when the two
values are swapped. -/
theorem dfs_body_swap (a b c : Std.I64) :
    ((do
        let left_best ← (ok a : Result Std.I64)
        let right_best ← (ok b : Result Std.I64)
        let best ← if left_best > c then ok left_best else ok c
        if right_best > best then ok right_best else ok best) : Result Std.I64) =
      ((do
        let left_best ← (ok b : Result Std.I64)
        let right_best ← (ok a : Result Std.I64)
        let best ← if left_best > c then ok left_best else ok c
        if right_best > best then ok right_best else ok best) : Result Std.I64) := by
  rw [dfs_body_val, dfs_body_val]
  congr 1
  simp only [max_comm, max_assoc, max_left_comm]

-- The following scalar/tree helpers mirror those in `Dev/Swap.lean` (which is not
-- on this project's library search path) so that `spec_8` can be proved here.

/-- If the sum of two IScalar values is in range, the monad addition returns ok of some value. -/
theorem IScalar_add_exists {ty : IScalarTy} (x y : IScalar ty)
    (h : decide (-2 ^ (ty.numBits - 1) ≤ (↑x + ↑y : ℤ) ∧ (↑x + ↑y : ℤ) < 2 ^ (ty.numBits - 1)) = true) :
    ∃ z, IScalar.add x y = ok z := by
  have hb : -2 ^ (ty.numBits - 1) ≤ (↑x + ↑y : ℤ) ∧ (↑x + ↑y : ℤ) < 2 ^ (ty.numBits - 1) := by
    rwa [decide_eq_true_eq] at h
  refine ⟨IScalar.ofIntCore (↑x + ↑y) hb, ?_⟩
  · show IScalar.tryMk ty (↑x + ↑y) = ok _
    unfold IScalar.tryMk IScalar.tryMkOpt Aeneas.Std.IScalar.check_bounds
    simp only [h, _root_.dite_true]
    rfl

/-- The monadic `a + 1` computation returns ok when `a` is not near the integer maximum. -/
theorem I64_add_one_exists (a : Std.I64) (ha : a.val < 2^63 - 1) :
    ∃ z, (a + 1#i64 : Result Std.I64) = ok z := by
  have := IScalar_add_exists (ty := IScalarTy.I64) a (1#i64) ?_
  · exact this
  · have hbits : IScalarTy.I64.numBits = 64 := rfl
    rw [decide_eq_true_eq]
    show (-2 ^ (IScalarTy.I64.numBits - 1) ≤ (↑a + ↑(1#i64) : ℤ) ∧
      (↑a + ↑(1#i64) : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1))
    rw [hbits]
    have hb := IScalar.hBounds a
    rw [hbits] at hb
    obtain ⟨hb1, hb2⟩ := hb
    have h1 : ((1#i64 : Std.I64) : ℤ) = 1 := rfl
    rw [h1]
    refine ⟨?_, ?_⟩ <;> omega

/-- Value of a successful `a + 1` computation. -/
theorem I64_add_one_val (a : Std.I64) (z : Std.I64)
    (h : (a + 1#i64 : Result Std.I64) = ok z) : z.val = a.val + 1 := by
  have hdef : (a + 1#i64 : Result Std.I64) =
      Aeneas.Std.IScalar.add a (1#i64) := rfl
  rw [hdef] at h
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.IScalar.check_bounds at h
  split_ifs at h with hb
  · have hbnd : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (↑a + ↑(1#i64) : ℤ) ∧
        (↑a + ↑(1#i64) : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rwa [decide_eq_true_eq] at hb
    have h' : (ok (IScalar.ofIntCore (↑a + ↑(1#i64)) hbnd) : Result Std.I64) = ok z := h
    rw [Result.ok.injEq] at h'
    subst h'
    have hval : (↑(IScalar.ofIntCore (↑a + ↑(1#i64)) hbnd) : ℤ) = ↑a + ↑(1#i64) :=
      IScalar.ofInt_val_eq hbnd
    have hfin : (↑(IScalar.ofIntCore (↑a + ↑(1#i64)) hbnd) : ℤ) = (↑a : ℤ) + 1 := by
      rw [hval]; rfl
    omega
  · exact absurd h (by simp)

/-- All node values of `t` lie in `[-30000, 30000]`. -/
def ValBounds : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r => (-30000 ≤ v.val ∧ v.val ≤ 30000) ∧ ValBounds l ∧ ValBounds r

/-- Height of a tree (longest path length). -/
def depth : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + max (depth l) (depth r)

/-- Number of nodes in a tree. -/
def nodeCount' : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + nodeCount' l + nodeCount' r

/-- Height of a tree is at most its node count. -/
theorem depth_le_nodeCount' (t : Tree) : depth t ≤ nodeCount' t := by
  induction t using Tree.rec with
  | Null => simp [depth, nodeCount']
  | Node v l r ihl ihr =>
      simp only [depth, nodeCount']
      omega

/-- `nodeCount` and `nodeCount'` agree on every tree. -/
theorem nodeCount_eq (t : Tree) : nodeCount t = nodeCount' t := by
  induction t using Tree.rec with
  | Null => rfl
  | Node v l r ihl ihr => simp only [nodeCount, nodeCount']; omega

/-- `ValuesInRange` implies `ValBounds`. -/
theorem valuesInRange_valBounds (t : Tree) (h : ValuesInRange t) : ValBounds t := by
  induction t using Tree.rec with
  | Null => trivial
  | Node v l r ihl ihr =>
      refine ⟨?_, ihl ?_, ihr ?_⟩
      · exact h v (by simp [valueList])
      · intro x hx; exact h x (by simp [valueList, hx])
      · intro x hx; exact h x (by simp [valueList, hx])

/-- Under the bounded hypotheses, `dfs` returns `ok v` on both `t` and its swapped
form `t'`, with the *same* value `v`.  This is the value-level statement that
`spec_8` uses; it avoids reasoning about error (div/vis) propagation entirely,
since under the bounds both computations succeed. -/
theorem dfs_swap_eq (t t' : Tree) (h : SwapsChildren t t') :
    ∀ (N dfr : Nat) (prev : Std.I64) (has_prev : Bool) (prev_len : Std.I64),
    prev.val ≤ 30000 → prev_len.val ≤ dfr → dfr + depth t ≤ N → N ≤ 30000 →
    ValBounds t →
    ∃ v : Std.I64,
      dfs t prev has_prev prev_len = ok v ∧
        dfs t' prev has_prev prev_len = ok v := by
  induction h with
  | null => intro _ _ _ _ _ _ _ _ _ _; exact ⟨0#i64, by unfold dfs; rfl, by unfold dfs; rfl⟩
  | keep hl hr ihl ihr =>
      rename_i v l r l' r'
      intro N dfr prev has_prev prev_len hp hpl hdN hN htval
      have hdl : depth l + 1 ≤ depth (Tree.Node v l r) := by
        have : depth (Tree.Node v l r) = 1 + max (depth l) (depth r) := rfl
        omega
      have hdr : depth r + 1 ≤ depth (Tree.Node v l r) := by
        have : depth (Tree.Node v l r) = 1 + max (depth l) (depth r) := rfl
        omega
      have hcur : ∃ cv : Std.I64,
          ((if has_prev then
              do
                let i ← prev + 1#i64
                if v = i then prev_len + 1#i64 else ok 1#i64
            else ok 1#i64) : Result Std.I64) = ok cv ∧ cv.val ≤ dfr + 1 := by
        rcases has_prev with _ | _
        · refine ⟨1#i64, by simp, ?_⟩
          have : ((1#i64 : Std.I64) : ℤ) = 1 := rfl
          omega
        · obtain ⟨iv, hiv⟩ := I64_add_one_exists prev (by omega)
          obtain ⟨plv, hplv⟩ := I64_add_one_exists prev_len (by omega)
          rw [hiv]
          simp only [bind_ok]
          by_cases hvcase : v = iv
          · refine ⟨plv, ?_, ?_⟩
            · simp only [hvcase, if_true]
              rw [hplv]
            · have hplv' := I64_add_one_val prev_len plv hplv
              omega
          · refine ⟨1#i64, ?_, ?_⟩
            · simp only [if_neg hvcase, ite_true]
            · have : ((1#i64 : Std.I64) : ℤ) = 1 := rfl
              omega
      obtain ⟨cv, hcv, hcvbound⟩ := hcur
      have hvl : ValBounds l := htval.2.1
      have hvr : ValBounds r := htval.2.2
      have hvle : v.val ≤ 30000 := htval.1.2
      have hcvle : cv.val ≤ dfr + 1 := hcvbound
      have hbl : (dfr + 1) + depth l ≤ N := by omega
      have hbr : (dfr + 1) + depth r ≤ N := by omega
      obtain ⟨al, hal, hal'⟩ := ihl N (dfr + 1) v true cv hvle hcvle hbl hN hvl
      obtain ⟨ar, har, har'⟩ := ihr N (dfr + 1) v true cv hvle hcvle hbr hN hvr
      unfold dfs
      rw [hcv]
      simp only [bind_ok]
      rw [hal, har, hal', har']
      refine ⟨max al (max ar cv), ?_, ?_⟩
      · rw [dfs_body_val]
      · rw [dfs_body_val]
  | swap hl hr ihl ihr =>
      rename_i v l r l' r'
      intro N dfr prev has_prev prev_len hp hpl hdN hN htval
      obtain ⟨hv, hvl, hvr⟩ := htval
      have hpos : 1 ≤ depth (Tree.Node v l r) := by
        have : depth (Tree.Node v l r) = 1 + max (depth l) (depth r) := rfl
        omega
      have hdl : depth l ≤ depth (Tree.Node v l r) - 1 := by
        have : depth (Tree.Node v l r) = 1 + max (depth l) (depth r) := rfl
        omega
      have hdr : depth r ≤ depth (Tree.Node v l r) - 1 := by
        have : depth (Tree.Node v l r) = 1 + max (depth l) (depth r) := rfl
        omega
      have hcur : ∃ cv : Std.I64,
          ((if has_prev then
              do
                let i ← prev + 1#i64
                if v = i then prev_len + 1#i64 else ok 1#i64
            else ok 1#i64) : Result Std.I64) = ok cv ∧ cv.val ≤ dfr + 1 := by
        rcases has_prev with _ | _
        · refine ⟨1#i64, by simp, ?_⟩
          have : ((1#i64 : Std.I64) : ℤ) = 1 := rfl
          omega
        · obtain ⟨iv, hiv⟩ := I64_add_one_exists prev (by omega)
          obtain ⟨plv, hplv⟩ := I64_add_one_exists prev_len (by omega)
          rw [hiv]
          simp only [bind_ok]
          by_cases hvcase : v = iv
          · refine ⟨plv, ?_, ?_⟩
            · simp only [hvcase, if_true]
              rw [hplv]
            · have hplv' := I64_add_one_val prev_len plv hplv
              omega
          · refine ⟨1#i64, ?_, ?_⟩
            · simp only [if_neg hvcase, ite_true]
            · have : ((1#i64 : Std.I64) : ℤ) = 1 := rfl
              omega
      obtain ⟨cv, hcv, hcvbound⟩ := hcur
      unfold dfs
      rw [hcv]
      simp only [bind_ok]
      have hvle : v.val ≤ 30000 := hv.2
      have hcvle : cv.val ≤ dfr + 1 := hcvbound
      have hbl : (dfr + 1) + depth l ≤ N := by
        have h1 : depth l + 1 ≤ depth (Tree.Node v l r) := by omega
        omega
      have hbr : (dfr + 1) + depth r ≤ N := by
        have h1 : depth r + 1 ≤ depth (Tree.Node v l r) := by omega
        omega
      have hal := ihl N (dfr + 1) v true cv hvle hcvle hbl hN hvl
      have har := ihr N (dfr + 1) v true cv hvle hcvle hbr hN hvr
      obtain ⟨al, hal, hal'⟩ := hal
      obtain ⟨ar, har, har'⟩ := har
      -- dfs t = body(dfs l, dfs r), dfs t' = body(dfs r', dfs l')
      rw [hal, har, hal', har']
      simp only [bind_ok]
      refine ⟨max al (max ar cv), ?_, ?_⟩
      · rw [dfs_inner_val]; congr 1; simp only [max_comm, max_assoc, max_left_comm]
      · rw [dfs_inner_val]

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
  have hdb : depth root ≤ nodeCount root := by
    rw [nodeCount_eq]; exact depth_le_nodeCount' root
  obtain ⟨v, hv1, hv2⟩ := dfs_swap_eq root root' hswap (nodeCount root) 0 0#i64 false 0#i64
    (by have : ((0#i64 : Std.I64) : ℤ) = 0 := rfl; omega)
    (by have : ((0#i64 : Std.I64) : ℤ) = 0 := rfl; omega)
    (by simp only [Nat.zero_add]; exact hdb)
    hhi
    (valuesInRange_valBounds root hval)
  have e1 : longest_consecutive root = dfs root 0#i64 false 0#i64 := rfl
  have e2 : longest_consecutive root' = dfs root' 0#i64 false 0#i64 := rfl
  have hrr : res = v := by
    have : (ok res : Result Std.I64) = ok v := by rw [← hres, e1, hv1]
    rwa [Result.ok.injEq] at this
  have hrr' : res' = v := by
    have : (ok res' : Result Std.I64) = ok v := by rw [← hres', e2, hv2]
    rwa [Result.ok.injEq] at this
  rw [hrr', hrr]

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
