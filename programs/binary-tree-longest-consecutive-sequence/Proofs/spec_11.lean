import Aegis.LongestConsecutive.Code.Funs

/-
Proof of `spec_11` (binary-tree-longest-consecutive-sequence).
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

end AegisSpec.LongestConsecutive

section -- inlined from Aegis.LongestConsecutive.Code.DfsBound

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open Aeneas Aeneas.Std Result

namespace Aegis.LongestConsecutive

/-- `treeHeightAux` mirrors the spec file's `treeHeight`. -/
def treeHeightAux : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + max (treeHeightAux l) (treeHeightAux r)

/-- In-range addition in the `Result` monad on `I64`: the sum is `ok` of the
clamped value, which here is the genuine integer sum since the sum lies in the
`I64` range. -/
theorem add_ok (x y : Std.I64)
    (hlo : (-9223372036854775808 : ℤ) ≤ x.val + y.val)
    (hhi : x.val + y.val ≤ 9223372036854775807) :
    (x + y) = ok (IScalar.ofInt (x.val + y.val) (by
      refine ⟨?_, ?_⟩
      · rw [show Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -9223372036854775808 from rfl]; omega
      · rw [show Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 9223372036854775807 from rfl]; omega)) := by
  unfold Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalar.add
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  simp only [Aeneas.Std.IScalar.cMin, Aeneas.Std.IScalar.cMax]
  norm_num
  rw [dif_pos ⟨hlo, by omega⟩]

/-- The value of `(1#i64 : Std.I64)` as an integer is `1`. -/
theorem one_val : (1#i64 : Std.I64).val = 1 := rfl

/-- Every `I64` value is at least the minimum. -/
theorem cMin_le_val (x : Std.I64) : (-9223372036854775808 : ℤ) ≤ x.val := by
  have h := BitVec.le_toInt x.bv
  norm_num at h ⊢
  omega

/-- Every `I64` value is at most the maximum. -/
theorem cMax_ge_val (x : Std.I64) : x.val ≤ (9223372036854775807 : ℤ) := by
  have h := BitVec.toInt_lt (x := x.bv)
  norm_num at h ⊢
  omega

/-- The integer value of `IScalar.ofInt x h` is `x`, for any valid bounds proof. -/
theorem ofInt_val (x : ℤ)
    (h : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ x ∧ x ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64) :
    (IScalar.ofInt x h).val = x := by
  unfold Aeneas.Std.IScalar.ofInt
  exact Aeneas.Std.IScalar.ofInt_val_eq (IScalar.bound_suffices Aeneas.Std.IScalarTy.I64 x h)

/-- All node values lie in the safe integer range `[-30000, 30000]`. -/
def SafeValues : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r =>
      (-30000 ≤ v.val ∧ v.val ≤ 30000) ∧ SafeValues l ∧ SafeValues r

/-- The monadic value `dfs` is `ok` of a value bounded by the length plus the
height of the subtree, provided the previous value and the length do not
overflow `I64`. -/
theorem dfs_le (node : Tree) (prev : Std.I64) (has_prev : Bool) (prev_len : Std.I64)
    (hpl : (0 : ℤ) ≤ prev_len.val)
    (hbig : prev_len.val + (treeHeightAux node : Int) ≤ 9223372036854775807)
    (hprev : (-30000 : ℤ) ≤ prev.val ∧ prev.val ≤ 30000) (hvals : SafeValues node) :
    ∃ r : Std.I64, dfs node prev has_prev prev_len = ok r ∧
      r.val ≤ prev_len.val + (treeHeightAux node : Int) := by
  induction node generalizing prev has_prev prev_len with
  | Null =>
      refine ⟨0#i64, ?_, ?_⟩
      · exact dfs.eq_1 prev has_prev prev_len
      · simp [treeHeightAux]
        exact hpl
  | Node v left right ihl ihr =>
      obtain ⟨hplo, hphi⟩ := hprev
      rw [dfs.eq_def]
      cases has_prev with
      | false =>
        simp only [Bool.false_eq_true, if_false]
        rw [bind_ok]
        have htree : (treeHeightAux (Tree.Node v left right) : Int)
            = 1 + max (treeHeightAux left : Int) (treeHeightAux right : Int) := by
          simp [treeHeightAux]
        obtain ⟨rl, eq_rl, bound_rl⟩ := ihl v true (1#i64) (by decide) (by
              simp only [treeHeightAux, one_val] at hbig ⊢; omega) hvals.1 hvals.2.1
        obtain ⟨rr, eq_rr, bound_rr⟩ := ihr v true (1#i64) (by decide) (by
              simp only [treeHeightAux, one_val] at hbig ⊢; omega) hvals.1 hvals.2.2
        rw [eq_rl, eq_rr]
        have h1 : (1#i64 : Std.I64).val = 1 := rfl
        have hrl : rl.val ≤ (1#i64 : Std.I64).val + (treeHeightAux left : Int) := bound_rl
        have hrr : rr.val ≤ (1#i64 : Std.I64).val + (treeHeightAux right : Int) := bound_rr
        have hrl' : rl.val ≤ 1 + (treeHeightAux left : Int) := by rw [h1] at hrl; exact hrl
        have hrr' : rr.val ≤ 1 + (treeHeightAux right : Int) := by rw [h1] at hrr; exact hrr
        refine ⟨if rl > (1#i64 : Std.I64) then (if rr > rl then rr else rl)
                  else (if rr > (1#i64 : Std.I64) then rr else (1#i64)), ?_, ?_⟩
        · by_cases hA : rl > (1#i64 : Std.I64) <;>
            by_cases hB : rr > rl <;> by_cases hC : rr > (1#i64 : Std.I64) <;>
              simp only [hA, hB, hC, if_true, if_false, bind_ok]
        · rw [htree]
          by_cases hA : rl > (1#i64 : Std.I64) <;>
            by_cases hB : rr > rl <;> by_cases hC : rr > (1#i64 : Std.I64) <;>
              simp only [hA, hB, hC, if_true, if_false] <;> omega
      | true =>
        simp only [reduceIte]
        -- reduce `prev + 1#i64` to `ok (ofInt (prev.val+1) _)`
        have hi_eq : (prev + (1#i64 : Std.I64))
            = ok (IScalar.ofInt (prev.val + 1) (by
              refine ⟨?_, ?_⟩
              · rw [show Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -9223372036854775808 from rfl]; omega
              · rw [show Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 9223372036854775807 from rfl]; omega)) := by
            have := add_ok prev (1#i64) (by
              rw [show (1#i64 : Std.I64).val = 1 from rfl]
              have := cMin_le_val prev
              omega) (by
              rw [show (1#i64 : Std.I64).val = 1 from rfl]; omega)
            simpa using this
        rw [hi_eq, bind_ok]
        -- now the inner block: `if v = i then prev_len + 1#i64 else ok 1#i64`
        -- where `i = ofInt (prev.val+1) _`
        by_cases hvi : v.val = prev.val + 1
        · -- extending case: cur = prev_len + 1#i64
          have hge : (1 : Int) ≤ (treeHeightAux (Tree.Node v left right) : Int) := by
            simp [treeHeightAux]
          have hlen_eq : prev_len + (1#i64 : Std.I64)
              = ok (IScalar.ofInt (prev_len.val + 1) (by
                refine ⟨?_, ?_⟩
                · rw [show Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -9223372036854775808 from rfl]; omega
                · rw [show Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 9223372036854775807 from rfl]; omega)) := by
            have := add_ok prev_len (1#i64) (by
              rw [show (1#i64 : Std.I64).val = 1 from rfl]; omega) (by
              rw [show (1#i64 : Std.I64).val = 1 from rfl]; omega)
            simpa using this
          -- the condition `v = i` reduces to `True` since v.val = prev.val+1
          have hcond : (v = (IScalar.ofInt (prev.val + 1) (by
              refine ⟨?_, ?_⟩
              · rw [show Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -9223372036854775808 from rfl]; omega
              · rw [show Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 9223372036854775807 from rfl]; omega))) := by
            apply Aeneas.Std.IScalar.val_eq_imp
            rw [ofInt_val]
            exact hvi
          rw [if_pos hcond, hlen_eq, bind_ok]
          -- cur = ofInt (prev_len.val+1) _, pass as prev_len to children
          have hcv : (IScalar.ofInt (prev_len.val + 1) (by
              refine ⟨?_, ?_⟩
              · rw [show Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -9223372036854775808 from rfl]; omega
              · rw [show Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 9223372036854775807 from rfl]; omega)).val = prev_len.val + 1 := by
            rw [ofInt_val]
          have htree : (treeHeightAux (Tree.Node v left right) : Int)
              = 1 + max (treeHeightAux left : Int) (treeHeightAux right : Int) := by
            simp [treeHeightAux]
          have hml : (treeHeightAux left : Int) ≤ max (treeHeightAux left : Int) (treeHeightAux right : Int) :=
            le_max_left _ _
          have hmr : (treeHeightAux right : Int) ≤ max (treeHeightAux left : Int) (treeHeightAux right : Int) :=
            le_max_right _ _
          obtain ⟨rl, eq_rl, bound_rl⟩ := ihl v true _
              (by rw [hcv]; omega)
              (by rw [hcv]; rw [htree] at hbig; omega)
              hvals.1 hvals.2.1
          obtain ⟨rr, eq_rr, bound_rr⟩ := ihr v true _
              (by rw [hcv]; omega)
              (by rw [hcv]; rw [htree] at hbig; omega)
              hvals.1 hvals.2.2
          rw [eq_rl, eq_rr]
          set cur : Std.I64 := IScalar.ofInt (prev_len.val + 1) (by
            refine ⟨?_, ?_⟩
            · rw [show Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -9223372036854775808 from rfl]; omega
            · rw [show Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 9223372036854775807 from rfl]; omega) with hcur_def
          refine ⟨if rl > cur then (if rr > rl then rr else rl)
                    else (if rr > cur then rr else cur), ?_, ?_⟩
          · by_cases hA : rl > cur <;>
              by_cases hB : rr > rl <;> by_cases hC : rr > cur <;>
                simp only [hA, hB, hC, if_true, if_false, bind_ok]
          · rw [htree]
            by_cases hA : rl > cur <;>
              by_cases hB : rr > rl <;> by_cases hC : rr > cur <;>
                simp only [hA, hB, hC, if_true, if_false, hcv] <;> omega
        · -- non-extending case: cur = ok 1#i64
          have hcond : ¬ (v = (IScalar.ofInt (prev.val + 1) (by
              refine ⟨?_, ?_⟩
              · rw [show Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -9223372036854775808 from rfl]; omega
              · rw [show Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 9223372036854775807 from rfl]; omega))) := by
            intro h
            apply hvi
            have := congrArg (fun x : Std.I64 => x.val) h
            rw [ofInt_val] at this
            exact this
          rw [if_neg hcond]
          simp only [bind_ok]
          have htree : (treeHeightAux (Tree.Node v left right) : Int)
              = 1 + max (treeHeightAux left : Int) (treeHeightAux right : Int) := by
            simp [treeHeightAux]
          obtain ⟨rl, eq_rl, bound_rl⟩ := ihl v true (1#i64) (by decide) (by
              simp only [treeHeightAux, one_val] at hbig ⊢; omega) hvals.1 hvals.2.1
          obtain ⟨rr, eq_rr, bound_rr⟩ := ihr v true (1#i64) (by decide) (by
              simp only [treeHeightAux, one_val] at hbig ⊢; omega) hvals.1 hvals.2.2
          rw [eq_rl, eq_rr]
          have h1 : (1#i64 : Std.I64).val = 1 := rfl
          have hrl : rl.val ≤ (1#i64 : Std.I64).val + (treeHeightAux left : Int) := bound_rl
          have hrr : rr.val ≤ (1#i64 : Std.I64).val + (treeHeightAux right : Int) := bound_rr
          have hrl' : rl.val ≤ 1 + (treeHeightAux left : Int) := by rw [h1] at hrl; exact hrl
          have hrr' : rr.val ≤ 1 + (treeHeightAux right : Int) := by rw [h1] at hrr; exact hrr
          refine ⟨if rl > (1#i64 : Std.I64) then (if rr > rl then rr else rl)
                    else (if rr > (1#i64 : Std.I64) then rr else (1#i64)), ?_, ?_⟩
          · by_cases hA : rl > (1#i64 : Std.I64) <;>
              by_cases hB : rr > rl <;> by_cases hC : rr > (1#i64 : Std.I64) <;>
                simp only [hA, hB, hC, if_true, if_false, bind_ok]
          · rw [htree]
            by_cases hA : rl > (1#i64 : Std.I64) <;>
              by_cases hB : rr > rl <;> by_cases hC : rr > (1#i64 : Std.I64) <;>
                simp only [hA, hB, hC, if_true, if_false] <;> omega

end Aegis.LongestConsecutive

end -- Aegis.LongestConsecutive.Code.DfsBound

namespace AegisSpec.LongestConsecutive
open Aegis.LongestConsecutive

/-- `treeHeightAux` (in `DfsBound`) agrees with the spec file's `treeHeight`. -/
theorem treeHeightAux_eq_treeHeight (t : Tree) :
    (treeHeightAux t : Int) = (treeHeight t : Int) := by
  induction t with
  | Null => rfl
  | Node v l r ihl ihr =>
    simp only [treeHeightAux, treeHeight]
    push_cast
    rw [ihl, ihr]

/-- The height of a tree is at most the number of its nodes. -/
theorem treeHeightAux_le_nodeCount (t : Tree) :
    treeHeightAux t ≤ nodeCount t := by
  induction t with
  | Null => simp [treeHeightAux, nodeCount]
  | Node v l r ihl ihr =>
    simp only [treeHeightAux, nodeCount]
    omega

/-- Every node value occurs in `valueList`, hence is in the safe range if the
tree satisfies `ValuesInRange`. -/
theorem safeValues_of_valuesInRange (t : Tree) (h : ValuesInRange t) :
    SafeValues t := by
  induction t with
  | Null => simp [SafeValues]
  | Node v l r ihl ihr =>
    have hl : ValuesInRange l := fun x hx => h x (by simp [valueList, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl hx))
    have hr : ValuesInRange r := fun x hx => h x (by simp [valueList, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr hx))
    refine ⟨?_, ihl hl, ihr hr⟩
    exact h v.val (by simp [valueList])

theorem spec_11 (root : Tree)
    (hne : root ≠ Tree.Null)
    (hlo : 1 ≤ nodeCount root) (hhi : nodeCount root ≤ 30000)
    (hval : ValuesInRange root) :
    ∃ res : Std.I64,
      longest_consecutive root = ok res ∧ res.val ≤ (treeHeight root : Int) := by
  have hsafe : SafeValues root := safeValues_of_valuesInRange root hval
  have h0 : (0#i64 : Std.I64).val = 0 := rfl
  have hbig : (0#i64 : Std.I64).val + (treeHeightAux root : Int) ≤ 9223372036854775807 := by
    have h1 : treeHeightAux root ≤ nodeCount root := treeHeightAux_le_nodeCount root
    have h2 : (treeHeightAux root : Int) ≤ (30000 : Int) := by
      have : (treeHeightAux root : Int) ≤ (nodeCount root : Int) := by exact_mod_cast h1
      have : (nodeCount root : Int) ≤ (30000 : Int) := by exact_mod_cast hhi
      omega
    rw [h0, zero_add]
    omega
  have hpl0 : (0 : ℤ) ≤ (0#i64 : Std.I64).val := by rw [h0]
  have hprev0 : (-30000 : ℤ) ≤ (0#i64 : Std.I64).val ∧ (0#i64 : Std.I64).val ≤ 30000 := by
    rw [h0]; constructor <;> norm_num
  obtain ⟨res, heq, hbound⟩ :=
    dfs_le root 0#i64 false 0#i64 hpl0 hbig hprev0 hsafe
  refine ⟨res, ?_, ?_⟩
  · rw [show longest_consecutive root = dfs root 0#i64 false 0#i64 from rfl]
    exact heq
  · rw [h0, zero_add] at hbound
    rw [treeHeightAux_eq_treeHeight] at hbound
    exact hbound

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
