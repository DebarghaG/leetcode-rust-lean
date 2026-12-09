import Aegis.LongestConsecutive.Code.Funs

/-
Proof of `spec_9` (binary-tree-longest-consecutive-sequence).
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

namespace Spec9Helpers

/-- The integer value of `tryMk` on an in-range integer recovers that integer. -/
theorem ofIntCore_val (x : ℤ) (h : -2^63 ≤ x ∧ x < 2^63) :
    ((Aeneas.Std.IScalar.ofIntCore x h : Std.I64) : ℤ) = x := by
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  simp only
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofFin]
  simp only [show (Aeneas.Std.IScalarTy.I64.numBits) = 64 from rfl]
  have hpos : (0:ℤ) < 2^64 := by norm_num
  have hn : (0:ℤ) ≤ x % 2^64 := Int.emod_nonneg x (by positivity)
  have hlt : x % 2^64 < 2^64 := Int.emod_lt_of_pos x hpos
  have htn : ((x % 2^64).toNat : ℤ) = x % 2^64 := Int.toNat_of_nonneg hn
  rw [htn]
  have hx1 : -2^63 ≤ x := h.1
  have hx2 : x < 2^63 := h.2
  rw [Int.bmod_eq_iff (by norm_num : (0:ℕ) < 2^64)]
  refine ⟨?_, ?_, ?_⟩
  · norm_num; omega
  · norm_num; omega
  · exact Int.dvd_self_sub_emod

theorem add_in_range (a b : Std.I64) (h1 : -2^63 ≤ (a:ℤ) + (b:ℤ))
    (h2 : (a:ℤ) + (b:ℤ) < 2^63) :
    ∃ c : Std.I64, (a + b : Result Std.I64) = ok c ∧ (c:ℤ) = (a:ℤ) + (b:ℤ) := by
  have hab : (a + b : Result Std.I64)
      = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 ((a:ℤ) + (b:ℤ)) := rfl
  rw [hab]
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 ((a:ℤ)+(b:ℤ)) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    norm_num [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]
    exact ⟨h1, h2⟩
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos hb]
  refine ⟨_, rfl, ?_⟩
  exact ofIntCore_val _ ⟨h1, h2⟩

theorem scalar_bounds (p : Std.I64) : -2^63 ≤ (p:ℤ) ∧ (p:ℤ) < 2^63 := by
  refine ⟨?_, ?_⟩
  · have := BitVec.le_toInt (w := 64) p.bv
    simpa using this
  · have := BitVec.toInt_le (w := 64) (x := p.bv)
    norm_num at this
    omega

theorem add_one_val (p : Std.I64) (h1 : -2^63 ≤ (p:ℤ) + 1) (h2 : (p:ℤ) + 1 < 2^63) :
    ∃ i : Std.I64, (p + 1#i64 : Result Std.I64) = ok i ∧ (i:ℤ) = (p:ℤ) + 1 := by
  have h1' : ((1#i64 : Std.I64) : ℤ) = 1 := rfl
  have hlo : -2^63 ≤ (p:ℤ) + ((1#i64 : Std.I64):ℤ) := by rw [h1']; exact h1
  have hhi : (p:ℤ) + ((1#i64 : Std.I64):ℤ) < 2^63 := by rw [h1']; exact h2
  have := add_in_range p (1#i64) hlo hhi
  obtain ⟨c, hc, hcv⟩ := this
  refine ⟨c, ?_, ?_⟩
  · rw [hc]
  · rw [hcv, h1']

theorem eq_val_iff (v i : Std.I64) : (v = i) ↔ (v.val = i.val) :=
  IScalar.val_eq_imp_iff

def valFun : Tree → Int → Bool → Nat → Nat
  | Tree.Null, _, _, _ => 0
  | Tree.Node v l r, p, hp, pl =>
      let cur : Nat := if hp then (if v.val = p + 1 then pl + 1 else 1) else 1
      let lb := valFun l v.val true cur
      let rb := valFun r v.val true cur
      max lb (max rb cur)

def nodeValInt : Tree → Int
  | Tree.Null => 0
  | Tree.Node v _ _ => v.val

def nc : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => nc l + nc r + 1

def nl : Tree → List Tree
  | Tree.Null => []
  | Tree.Node v l r => Tree.Node v l r :: (nl l ++ nl r)

theorem scalar_val_max (a b : Std.I64) :
    ((if a > b then a else b : Std.I64):ℤ) = max (a:ℤ) (b:ℤ) := by
  by_cases h : a > b
  · rw [if_pos h]
    have : (a:ℤ) ≥ (b:ℤ) := by exact_mod_cast h.le
    omega
  · rw [if_neg h]
    have : (a:ℤ) ≤ (b:ℤ) := by exact_mod_cast not_lt.mp h
    omega

theorem dfs_rel (t : Tree) (p pl : Std.I64) (hp : Bool) (N : Nat)
    (hp_lo : -2^63 ≤ (p:ℤ)) (hp_hi : (p:ℤ) ≤ 30000)
    (hpl0 : 0 ≤ (pl:ℤ))
    (hpl : (pl:ℤ) + (nc t : Nat) ≤ N)
    (hN_bdd : N ≤ 2^63 - 1)
    (hbound : ∀ w ∈ nl t, -30000 ≤ nodeValInt w ∧ nodeValInt w ≤ 30000) :
    ∃ c : Std.I64, dfs t p hp pl = ok c ∧ (c:ℤ) = ((valFun t p.val hp pl.val.toNat : Nat) : ℤ) := by
  induction t generalizing p hp pl with
  | Null =>
    refine ⟨0#i64, ?_, ?_⟩
    · simp only [dfs.eq_1]
    · show ((0#i64 : Std.I64):ℤ) = _
      simp [valFun]
  | Node v l r ihl ihr =>
    have hv_mem : Tree.Node v l r ∈ nl (Tree.Node v l r) := by simp [nl]
    have hv_lo : -30000 ≤ (v:ℤ) := (hbound _ hv_mem).1
    have hv_hi : (v:ℤ) ≤ 30000 := (hbound _ hv_mem).2
    have hbl : ∀ w ∈ nl l, -30000 ≤ nodeValInt w ∧ nodeValInt w ≤ 30000 := by
      intro w hw
      apply hbound
      simp only [nl, List.mem_cons, List.mem_append]
      right; left; exact hw
    have hbr : ∀ w ∈ nl r, -30000 ≤ nodeValInt w ∧ nodeValInt w ≤ 30000 := by
      intro w hw
      apply hbound
      simp only [nl, List.mem_cons, List.mem_append]
      right; right; exact hw
    have hnc : nc (Tree.Node v l r) = nc l + nc r + 1 := rfl
    have hvlo : -2^63 ≤ (v:ℤ) := by linarith
    have hvhi : (v:ℤ) ≤ 30000 := hv_hi
    have hpl_nn : 0 ≤ (pl:ℤ) := hpl0
    rcases hp with _ | _
    · have hcur : ((1#i64 : Std.I64):ℤ) = 1 := rfl
      have h1nn : (0:ℤ) ≤ ((1#i64 : Std.I64):ℤ) := by rw [hcur]; norm_num
      have hbl1 : ((1#i64 : Std.I64):ℤ) + (nc l : Nat) ≤ N := by rw [hnc] at hpl; push_cast at hpl ⊢; omega
      have hbr1 : ((1#i64 : Std.I64):ℤ) + (nc r : Nat) ≤ N := by rw [hnc] at hpl; push_cast at hpl ⊢; omega
      have IHl := ihl v (1#i64) true hvlo hvhi h1nn hbl1 hbl
      have ihr := ihr v (1#i64) true hvlo hvhi h1nn hbr1 hbr
      obtain ⟨cl, hcl, hcvl⟩ := IHl
      obtain ⟨cr, hcr, hcvr⟩ := ihr
      rw [dfs.eq_def]
      simp only [Bool.false_eq_true, if_false]
      simp only [bind_ok, hcl, hcr]
      refine ⟨if cr > (if cl > 1#i64 then cl else 1#i64) then cr else (if cl > 1#i64 then cl else 1#i64), ?_, ?_⟩
      · split_ifs <;> simp only [bind_ok] <;> split_ifs <;> first | rfl | simp_all
      · have hL : (cl:ℤ) = ((valFun l v.val true 1 : Nat) : ℤ) := by
          rw [hcvl]; norm_num
        have hR : (cr:ℤ) = ((valFun r v.val true 1 : Nat) : ℤ) := by
          rw [hcvr]; norm_num
        show ((if cr > (if cl > 1#i64 then cl else 1#i64) then cr else (if cl > 1#i64 then cl else 1#i64) : Std.I64):ℤ)
            = ((valFun (Tree.Node v l r) p.val false pl.val.toNat : Nat) : ℤ)
        simp only [valFun, Bool.false_eq_true, if_false]
        rw [scalar_val_max, scalar_val_max]
        have h1 : ((1#i64:Std.I64):ℤ) = 1 := rfl
        rw [hL, hR, h1]
        omega
    · have hcur1 : ((1#i64 : Std.I64):ℤ) = 1 := rfl
      have hvlo : -2^63 ≤ (v:ℤ) := by linarith
      have hvhi : (v:ℤ) ≤ 30000 := hv_hi
      have hp_add_lo : -2^63 ≤ (p:ℤ) + 1 := by linarith
      have hp_add_hi : (p:ℤ) + 1 < 2^63 := by linarith
      obtain ⟨i, hi_eq, hi_val⟩ := add_one_val p hp_add_lo hp_add_hi
      by_cases hconsec : (v:ℤ) = (p:ℤ) + 1
      · have hvv : v = i := by
          have : (v:ℤ) = (i:ℤ) := by rw [hi_val]; exact hconsec
          exact (eq_val_iff v i).mpr this
        have hNn : (N : ℤ) ≤ 2^63 - 1 := by
          have : ((2^63 - 1 : Nat) : ℤ) = 2^63 - 1 := by norm_num
          rw [← this]; exact_mod_cast hN_bdd
        have hpl_lo : -2^63 ≤ (pl:ℤ) + 1 := by linarith
        have hpl_hi : (pl:ℤ) + 1 < 2^63 := by
          have hge1 : (1:ℤ) ≤ (nc (Tree.Node v l r) : Nat) := by
            rw [hnc]; push_cast; omega
          push_cast at hpl ⊢
          omega
        obtain ⟨cur, hcur_eq, hcur_val⟩ := add_one_val pl hpl_lo hpl_hi
        have hplp_val : ((cur : Std.I64):ℤ) = (pl:ℤ) + 1 := hcur_val
        have hplp0 : (0:ℤ) ≤ (cur:ℤ) := by rw [hplp_val]; linarith
        have hblp : (cur:ℤ) + (nc l : Nat) ≤ N := by
          have := hpl; rw [hnc] at this; push_cast; push_cast at this; omega
        have hbrp : (cur:ℤ) + (nc r : Nat) ≤ N := by
          have := hpl; rw [hnc] at this; push_cast; push_cast at this; omega
        have IHl := ihl v cur true hvlo hvhi hplp0 hblp hbl
        have ihr := ihr v cur true hvlo hvhi hplp0 hbrp hbr
        obtain ⟨cl, hcl, hcvl⟩ := IHl
        obtain ⟨cr, hcr, hcvr⟩ := ihr
        rw [dfs.eq_def]
        simp only [if_true]
        simp only [bind_ok, hi_eq]
        rw [if_pos hvv]
        simp only [bind_ok, hcur_eq, hcl, hcr]
        refine ⟨if cr > (if cl > cur then cl else cur) then cr else (if cl > cur then cl else cur), ?_, ?_⟩
        · split_ifs <;> simp only [bind_ok] <;> split_ifs <;> first | rfl | simp_all
        · have hcvl' : (cl:ℤ) = ((valFun l v.val true cur.val.toNat : Nat) : ℤ) := hcvl
          have hcvr' : (cr:ℤ) = ((valFun r v.val true cur.val.toNat : Nat) : ℤ) := hcvr
          have hcurtn : cur.val.toNat = pl.val.toNat + 1 := by
            have h1 : ((cur.val.toNat : ℕ) : ℤ) = (cur:ℤ) := Int.toNat_of_nonneg (by positivity)
            have h2 : ((pl.val.toNat : ℕ) : ℤ) = (pl:ℤ) := Int.toNat_of_nonneg (by positivity)
            have : ((cur.val.toNat : ℕ) : ℤ) = ((pl.val.toNat + 1 : ℕ) : ℤ) := by
              push_cast; rw [h1, h2]; exact hplp_val
            exact_mod_cast this
          have hcond : v.val = p.val + 1 := by
            have : ((v.val : ℤ)) = ((p.val : ℤ) + 1) := by push_cast; exact hconsec
            exact_mod_cast this
          show ((if cr > (if cl > cur then cl else cur) then cr else (if cl > cur then cl else cur) : Std.I64):ℤ)
              = ((valFun (Tree.Node v l r) p.val true pl.val.toNat : Nat) : ℤ)
          simp only [valFun, if_true]
          rw [if_pos hcond]
          rw [scalar_val_max, scalar_val_max]
          rw [hcurtn] at hcvl' hcvr'
          rw [hcvl', hcvr']
          omega
      · have hbl1 : ((1#i64 : Std.I64):ℤ) + (nc l : Nat) ≤ N := by rw [hnc] at hpl; push_cast at hpl ⊢; omega
        have hbr1 : ((1#i64 : Std.I64):ℤ) + (nc r : Nat) ≤ N := by rw [hnc] at hpl; push_cast at hpl ⊢; omega
        have IHl := ihl v (1#i64) true hvlo hvhi (by rw [hcur1]; norm_num) hbl1 hbl
        have ihr := ihr v (1#i64) true hvlo hvhi (by rw [hcur1]; norm_num) hbr1 hbr
        obtain ⟨cl, hcl, hcvl⟩ := IHl
        obtain ⟨cr, hcr, hcvr⟩ := ihr
        have hvi : ¬ (v = i) := by
          intro h
          apply hconsec
          rw [← hi_val, h]
        rw [dfs.eq_def]
        simp only [if_true]
        simp only [bind_ok, hi_eq, hcl, hcr]
        rw [if_neg hvi]
        simp only [bind_ok]
        rw [hcl, hcr]
        refine ⟨if cr > (if cl > 1#i64 then cl else 1#i64) then cr else (if cl > 1#i64 then cl else 1#i64), ?_, ?_⟩
        · split_ifs <;> simp only [bind_ok] <;> split_ifs <;> first | rfl | simp_all
        · have hL : (cl:ℤ) = ((valFun l v.val true 1 : Nat) : ℤ) := by rw [hcvl]; norm_num
          have hR : (cr:ℤ) = ((valFun r v.val true 1 : Nat) : ℤ) := by rw [hcvr]; norm_num
          show ((if cr > (if cl > 1#i64 then cl else 1#i64) then cr else (if cl > 1#i64 then cl else 1#i64) : Std.I64):ℤ)
              = ((valFun (Tree.Node v l r) p.val true pl.val.toNat : Nat) : ℤ)
          simp only [valFun, if_true]
          rw [if_neg (show ¬ (v.val = p.val + 1) by
            intro h
            apply hconsec
            have : ((v.val : ℤ)) = ((p.val : ℤ) + 1) := by exact_mod_cast h
            push_cast at this; exact this)]
          rw [scalar_val_max, scalar_val_max]
          have h1 : ((1#i64:Std.I64):ℤ) = 1 := rfl
          rw [hL, hR, h1]
          omega

/-- For a single-path tree `t` with values in range, if the run parameters
`(p, hp, pl)` are consistent (`hp = false ∧ pl = 0`, or `hp = true` with the root
value equal to `p + 1`), then `valFun t p.val hp pl = pl + nc t`. -/
theorem chain_valFun :
    ∀ (t : Tree),
      (∀ u ∈ nl t, AtMostOneChild u) →
      (∀ u ∈ nl t, ∀ c : Tree, IsChild u c →
        ∃ a : Int, nodeVal u = some a ∧ nodeVal c = some (a + 1)) →
      (∀ w ∈ nl t, -30000 ≤ nodeValInt w ∧ nodeValInt w ≤ 30000) →
      ∀ (p : Std.I64) (pl : Nat) (hp : Bool),
        ((hp = false ∧ pl = 0) ∨ (hp = true ∧ 1 ≤ pl ∧ (nodeVal t = some (p.val + 1)))) →
        (-2^63 ≤ (p:ℤ)) → ((p:ℤ) ≤ 30000) →
        (valFun t p.val hp pl : Nat) = pl + nc t := by
  intro t
  induction t with
  | Null =>
    intro hchain hinc hval p pl hp hpcons _ _
    rcases hpcons with ⟨_, h0⟩ | ⟨_, _, hT⟩
    · subst h0; show (0 : Nat) = 0 + 0; rfl
    · exact absurd hT (by simp [nodeVal])
  | Node v l r ihl ihr =>
    intro hchain hinc hval p pl hp hpcons hp_lo hp_hi
    -- membership facts
    have hv_mem : Tree.Node v l r ∈ nl (Tree.Node v l r) := by simp [nl]
    have hv_lo : -30000 ≤ (v:ℤ) := by
      have := (hval _ hv_mem).1; simpa [nodeValInt] using this
    have hv_hi : (v:ℤ) ≤ 30000 := by
      have := (hval _ hv_mem).2; simpa [nodeValInt] using this
    -- chain properties for children (subsets of nodeList of the parent)
    have hchain_l : ∀ u ∈ nl l, AtMostOneChild u := by
      intro u hu; apply hchain; simp only [nl, List.mem_cons, List.mem_append]; right; left; exact hu
    have hchain_r : ∀ u ∈ nl r, AtMostOneChild u := by
      intro u hu; apply hchain; simp only [nl, List.mem_cons, List.mem_append]; right; right; exact hu
    have hinc_l : ∀ u ∈ nl l, ∀ c : Tree, IsChild u c →
        ∃ a : Int, nodeVal u = some a ∧ nodeVal c = some (a + 1) := by
      intro u hu c hc; exact hinc u (by simp only [nl, List.mem_cons, List.mem_append]; right; left; exact hu) c hc
    have hinc_r : ∀ u ∈ nl r, ∀ c : Tree, IsChild u c →
        ∃ a : Int, nodeVal u = some a ∧ nodeVal c = some (a + 1) := by
      intro u hu c hc; exact hinc u (by simp only [nl, List.mem_cons, List.mem_append]; right; right; exact hu) c hc
    have hval_l : ∀ w ∈ nl l, -30000 ≤ nodeValInt w ∧ nodeValInt w ≤ 30000 := by
      intro w hw; apply hval; simp only [nl, List.mem_cons, List.mem_append]; right; left; exact hw
    have hval_r : ∀ w ∈ nl r, -30000 ≤ nodeValInt w ∧ nodeValInt w ≤ 30000 := by
      intro w hw; apply hval; simp only [nl, List.mem_cons, List.mem_append]; right; right; exact hw
    have hnc : nc (Tree.Node v l r) = nc l + nc r + 1 := rfl
    -- root value as some v.val
    have hvroot : nodeVal (Tree.Node v l r) = some v.val := rfl
    -- which child is present (AtMostOneChild forces one to be Null)
    have hone : l = Tree.Null ∨ r = Tree.Null := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨hl, hr⟩ := hcon
      have hbad := hchain _ hv_mem
      simp only [AtMostOneChild] at hbad
    -- value of a non-null child of root
    have hchild_val : ∀ c : Tree, IsChild (Tree.Node v l r) c →
        nodeVal c = some (v.val + 1) := by
      intro c hc
      obtain ⟨a, ha, hac⟩ := hinc _ hv_mem c hc
      rw [hvroot] at ha
      have hvae : (v.val : Int) = a := by injection ha
      rw [← hvae] at hac; exact hac
    rcases hpcons with ⟨hfp, h0⟩ | ⟨htr, hpl1, hvc⟩
    · -- hp = false, pl = 0
      subst hfp; subst h0
      -- one child null; the other (if present) has value v.val+1
      rcases hone with hl | hr
      · subst hl
        rcases eq_or_ne r Tree.Null with hrN | hrN
        · subst hrN; simp only [valFun, nc, Bool.false_eq_true, if_false, if_true]; omega
        · have hr_val : nodeVal r = some (v.val + 1) :=
            hchild_val r ⟨Or.inr rfl, hrN⟩
          have IHr := ihr hchain_r hinc_r hval_r v 1 true
            (Or.inr ⟨rfl, by norm_num, hr_val⟩) (by omega) (by omega)
          simp only [valFun, nc, Bool.false_eq_true, if_false, if_true] at *
          omega
      · subst hr
        rcases eq_or_ne l Tree.Null with hlN | hlN
        · subst hlN; simp only [valFun, nc, Bool.false_eq_true, if_false, if_true]; omega
        · have hl_val : nodeVal l = some (v.val + 1) :=
            hchild_val l ⟨Or.inl rfl, hlN⟩
          have IHl := ihl hchain_l hinc_l hval_l v 1 true
            (Or.inr ⟨rfl, by norm_num, hl_val⟩) (by omega) (by omega)
          simp only [valFun, nc, Bool.false_eq_true, if_false, if_true] at *
          omega
    · -- hp = true, root value = p + 1
      have hvc' : nodeVal (Tree.Node v l r) = some (p.val + 1) := hvc
      rw [hvroot] at hvc'
      have hvpeq : (v.val : Int) = (p.val : Int) + 1 := by
        have := Option.some.inj hvc'; exact this
      have hconsec : v.val = p.val + 1 := by
        have : ((v.val : ℤ)) = ((p.val : ℤ) + 1) := by omega
        exact_mod_cast this
      simp only [valFun]
      rw [if_pos htr, if_pos hconsec]
      rcases hone with hl | hr
      · subst hl
        rcases eq_or_ne r Tree.Null with hrN | hrN
        · subst hrN; simp only [valFun, nc, Bool.false_eq_true, if_false, if_true]; omega
        · have hr_val : nodeVal r = some (v.val + 1) :=
            hchild_val r ⟨Or.inr rfl, hrN⟩
          have hcur_pl : 1 ≤ pl + 1 := by omega
          have IHr := ihr hchain_r hinc_r hval_r v (pl + 1) true
            (Or.inr ⟨rfl, hcur_pl, hr_val⟩) (by omega) (by omega)
          simp only [valFun, nc] at *
          omega
      · subst hr
        rcases eq_or_ne l Tree.Null with hlN | hlN
        · subst hlN; simp only [valFun, nc, Bool.false_eq_true, if_false, if_true]; omega
        · have hl_val : nodeVal l = some (v.val + 1) :=
            hchild_val l ⟨Or.inl rfl, hlN⟩
          have hcur_pl : 1 ≤ pl + 1 := by omega
          have IHl := ihl hchain_l hinc_l hval_l v (pl + 1) true
            (Or.inr ⟨rfl, hcur_pl, hl_val⟩) (by omega) (by omega)
          simp only [valFun, nc] at *
          omega

theorem nc_len (t : Tree) : (valueList t).length = nc t := by
  induction t with
  | Null => rfl
  | Node v l r ihl ihr =>
    simp only [valueList, List.length_cons, List.length_append, nc, ihl, ihr]

/-- For a single-path tree, every value in `valueList t` is at least the root
value. -/
theorem valList_ge_root :
    ∀ (t : Tree),
      (∀ u ∈ nl t, AtMostOneChild u) →
      (∀ u ∈ nl t, ∀ c : Tree, IsChild u c →
        ∃ a : Int, nodeVal u = some a ∧ nodeVal c = some (a + 1)) →
      ∀ x ∈ valueList t,
        (match t with
          | Tree.Null => 0
          | Tree.Node v _ _ => v.val) ≤ x := by
  intro t
  induction t with
  | Null => intro _ _ x hx; simp [valueList] at hx
  | Node v l r ihl ihr =>
    intro hchain hinc x hx
    have hv_mem : Tree.Node v l r ∈ nl (Tree.Node v l r) := by simp [nl]
    have hone : l = Tree.Null ∨ r = Tree.Null := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨hl, hr⟩ := hcon
      have hbad := hchain _ hv_mem
      simp only [AtMostOneChild] at hbad
    -- helper: a non-null child c of v has value v.val + 1
    have hchild : ∀ c : Tree, IsChild (Tree.Node v l r) c →
        nodeVal c = some (v.val + 1) := by
      intro c hc
      obtain ⟨a, ha, hac⟩ := hinc _ hv_mem c hc
      rw [show nodeVal (Tree.Node v l r) = some v.val from rfl] at ha
      have hvae : (v.val : Int) = a := by injection ha
      rw [← hvae] at hac; exact hac
    simp only [valueList, List.mem_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · rw [hx]
    · rcases hx with hx | hx
      · -- x ∈ valueList l
        rcases eq_or_ne l Tree.Null with hlN | hlN
        · subst hlN; simp [valueList] at hx
        · obtain ⟨w, l1, l2, rfl⟩ : ∃ w l1 l2, l = Tree.Node w l1 l2 := by
            cases l with
            | Null => exact absurd rfl hlN
            | Node w l1 l2 => exact ⟨w, l1, l2, rfl⟩
          have hl_val : nodeVal (Tree.Node w l1 l2) = some (v.val + 1) :=
            hchild _ ⟨Or.inl rfl, hlN⟩
          have hchain_l : ∀ u ∈ nl (Tree.Node w l1 l2), AtMostOneChild u := by
            intro u hu; exact hchain _ (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hu))))
          have hinc_l : ∀ u ∈ nl (Tree.Node w l1 l2), ∀ c : Tree, IsChild u c →
              ∃ a : Int, nodeVal u = some a ∧ nodeVal c = some (a + 1) := by
            intro u hu c hc; exact hinc u (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hu)))) c hc
          have hthis := ihl hchain_l hinc_l x hx
          have hwv : w.val = v.val + 1 := by
            have hnv : nodeVal (Tree.Node w l1 l2) = some w.val := rfl
            rw [hl_val] at hnv
            exact (Option.some.inj hnv).symm
          -- hthis : (match (Node w l1 l2) with ...) ≤ x = w.val ≤ x
          show v.val ≤ x
          simp only at hthis; omega
      · -- x ∈ valueList r
        rcases eq_or_ne r Tree.Null with hrN | hrN
        · subst hrN; simp [valueList] at hx
        · obtain ⟨w, r1, r2, rfl⟩ : ∃ w r1 r2, r = Tree.Node w r1 r2 := by
            cases r with
            | Null => exact absurd rfl hrN
            | Node w r1 r2 => exact ⟨w, r1, r2, rfl⟩
          have hr_val : nodeVal (Tree.Node w r1 r2) = some (v.val + 1) :=
            hchild _ ⟨Or.inr rfl, hrN⟩
          have hchain_r : ∀ u ∈ nl (Tree.Node w r1 r2), AtMostOneChild u := by
            intro u hu; exact hchain _ (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr hu))))
          have hinc_r : ∀ u ∈ nl (Tree.Node w r1 r2), ∀ c : Tree, IsChild u c →
              ∃ a : Int, nodeVal u = some a ∧ nodeVal c = some (a + 1) := by
            intro u hu c hc; exact hinc u (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr hu)))) c hc
          have hthis := ihr hchain_r hinc_r x hx
          have hwv : w.val = v.val + 1 := by
            have hnv : nodeVal (Tree.Node w r1 r2) = some w.val := rfl
            rw [hr_val] at hnv
            exact (Option.some.inj hnv).symm
          show v.val ≤ x
          simp only at hthis; omega

/-- For a single-path tree with consistent increment, the list of values is
strictly increasing. -/
theorem valList_sorted :
    ∀ (t : Tree),
      (∀ u ∈ nl t, AtMostOneChild u) →
      (∀ u ∈ nl t, ∀ c : Tree, IsChild u c →
        ∃ a : Int, nodeVal u = some a ∧ nodeVal c = some (a + 1)) →
      (valueList t).Pairwise (· < ·) := by
  intro t
  induction t with
  | Null =>
    intro _ _; simp [valueList]
  | Node v l r ihl ihr =>
    intro hchain hinc
    -- one child is null
    have hv_mem : Tree.Node v l r ∈ nl (Tree.Node v l r) := by simp [nl]
    have hone : l = Tree.Null ∨ r = Tree.Null := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨hl, hr⟩ := hcon
      have hbad := hchain _ hv_mem
      simp only [AtMostOneChild] at hbad
    -- a non-null child c of v has value v.val + 1
    have hchild : ∀ c : Tree, IsChild (Tree.Node v l r) c →
        nodeVal c = some (v.val + 1) := by
      intro c hc
      obtain ⟨a, ha, hac⟩ := hinc _ hv_mem c hc
      rw [show nodeVal (Tree.Node v l r) = some v.val from rfl] at ha
      have hvae : (v.val : Int) = a := by injection ha
      rw [← hvae] at hac; exact hac
    -- lower bound: every element of a non-null child's valueList exceeds v.val
    have hlb : ∀ (child : Tree), IsChild (Tree.Node v l r) child →
        ∀ b ∈ valueList child, v.val < b := by
      intro child hc b hb
      have hcval : nodeVal child = some (v.val + 1) := hchild child hc
      cases child with
      | Null => simp [valueList] at hb
      | Node w l' r' =>
        have hwv : w.val = v.val + 1 := by
          have hnv : nodeVal (Tree.Node w l' r') = some w.val := rfl
          rw [hcval] at hnv; exact (Option.some.inj hnv).symm
        have hmem : Tree.Node w l' r' = l ∨ Tree.Node w l' r' = r := by
          rcases hc with hch | hch <;> subst hch <;> simp
        have hmem_list : ∀ u ∈ nl (Tree.Node w l' r'), u ∈ nl (Tree.Node v l r) := by
          intro u hu
          rcases hmem with hch | hch
          · rw [hch] at hu
            simp only [nl, List.mem_cons, List.mem_append]; right; left; exact hu
          · rw [hch] at hu
            simp only [nl, List.mem_cons, List.mem_append]; right; right; exact hu
        have hchain_c : ∀ u ∈ nl (Tree.Node w l' r'), AtMostOneChild u := by
          intro u hu; exact hchain _ (hmem_list u hu)
        have hinc_c : ∀ u ∈ nl (Tree.Node w l' r'), ∀ c : Tree, IsChild u c →
            ∃ a : Int, nodeVal u = some a ∧ nodeVal c = some (a + 1) := by
          intro u hu c hc; exact hinc u (hmem_list u hu) c hc
        have hge := valList_ge_root (Tree.Node w l' r') hchain_c hinc_c b hb
        dsimp only at hge; omega
    rcases hone with hl | hr
    · -- l = Null
      subst hl
      rcases eq_or_ne r Tree.Null with hrN | hrN
      · subst hrN; simp [valueList]
      · have hr_val : nodeVal r = some (v.val + 1) := hchild r ⟨Or.inr rfl, hrN⟩
        have hchain_r : ∀ u ∈ nl r, AtMostOneChild u := by
          intro u hu; apply hchain; simp only [nl, List.mem_cons, List.mem_append]; right; right; exact hu
        have hinc_r : ∀ u ∈ nl r, ∀ c : Tree, IsChild u c →
            ∃ a : Int, nodeVal u = some a ∧ nodeVal c = some (a + 1) := by
          intro u hu c hc; exact hinc u (by
            simp only [nl, List.mem_cons, List.mem_append]; right; right; exact hu) c hc
        have hsorted_r := ihr hchain_r hinc_r
        show (v.val :: valueList r).Pairwise (· < ·)
        rw [List.pairwise_cons]
        exact ⟨hlb r ⟨Or.inr rfl, hrN⟩, hsorted_r⟩
    · -- r = Null
      subst hr
      rcases eq_or_ne l Tree.Null with hlN | hlN
      · subst hlN; simp [valueList]
      · have hl_val : nodeVal l = some (v.val + 1) := hchild l ⟨Or.inl rfl, hlN⟩
        have hchain_l : ∀ u ∈ nl l, AtMostOneChild u := by
          intro u hu; apply hchain; simp only [nl, List.mem_cons, List.mem_append]; right; left; exact hu
        have hinc_l : ∀ u ∈ nl l, ∀ c : Tree, IsChild u c →
            ∃ a : Int, nodeVal u = some a ∧ nodeVal c = some (a + 1) := by
          intro u hu c hc; exact hinc u (by
            simp only [nl, List.mem_cons, List.mem_append]; right; left; exact hu) c hc
        have hsorted_l := ihl hchain_l hinc_l
        simp only [valueList, List.append_nil]
        rw [List.pairwise_cons]
        exact ⟨hlb l ⟨Or.inl rfl, hlN⟩, hsorted_l⟩

/-- Every value in `valueList t` is the `nodeValInt` of some node in `nl t`. -/
theorem valList_mem_node (t : Tree) :
    ∀ x ∈ valueList t, ∃ w ∈ nl t, nodeValInt w = x := by
  induction t with
  | Null => intro x hx; simp [valueList, nl] at hx
  | Node v l r ihl ihr =>
    intro x hx
    simp only [valueList, nl, List.mem_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ⟨Tree.Node v l r, by simp [nl], by simp [nodeValInt, hx]⟩
    · rcases hx with hx | hx
      · obtain ⟨w, hw, hwv⟩ := ihl x hx
        exact ⟨w, by simp only [nl, List.mem_cons, List.mem_append]; right; left; exact hw, hwv⟩
      · obtain ⟨w, hw, hwv⟩ := ihr x hx
        exact ⟨w, by simp only [nl, List.mem_cons, List.mem_append]; right; right; exact hw, hwv⟩

/-- If a list is nodup and `f` is injective on its elements, the mapped list is
nodup. -/
theorem nodup_map_of_injOn {α β : Type*} (l : List α) (f : α → β)
    (hnodup : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.map_cons, List.nodup_cons]
    obtain ⟨hnotin, hrest⟩ := hnodup
    have hinj_l : ∀ a1 ∈ l, ∀ b ∈ l, f a1 = f b → a1 = b := by
      intro a1 ha1 b hb1 hab
      exact hinj a1 (List.mem_cons.mpr (Or.inr ha1)) b (List.mem_cons.mpr (Or.inr hb1)) hab
    refine ⟨?_, ih hrest hinj_l⟩
    · intro hfa
      rw [List.mem_map] at hfa
      obtain ⟨x, hx, hfx⟩ := hfa
      have hxa : a = x := hinj a (List.mem_cons.mpr (Or.inl rfl)) x (List.mem_cons.mpr (Or.inr hx)) hfx.symm
      exact hnotin (by rw [hxa]; exact hx)

/-- A duplicate-free list of naturals all below `n` has length at most `n`. -/
theorem nodup_nat_lt_length_le {l : List Nat} {n : Nat}
    (hnodup : l.Nodup) (hlt : ∀ x ∈ l, x < n) : l.length ≤ n := by
  have hsub : l ⊆ List.range n := by
    intro x hx
    rw [List.mem_range]; exact hlt x hx
  have := List.Nodup.length_le_of_subset hnodup hsub
  simpa using this

/-- For a single-path tree with consistent increment and values in range, the
number of nodes is at most 60001. -/
theorem nc_le (t : Tree)
    (hchain : ∀ u ∈ nl t, AtMostOneChild u)
    (hinc : ∀ u ∈ nl t, ∀ c : Tree, IsChild u c →
      ∃ a : Int, nodeVal u = some a ∧ nodeVal c = some (a + 1))
    (hval : ∀ w ∈ nl t, -30000 ≤ nodeValInt w ∧ nodeValInt w ≤ 30000) :
    nc t ≤ 60001 := by
  have hsorted := valList_sorted t hchain hinc
  -- nodup from pairwise strictly increasing
  have hnodup : (valueList t).Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    refine hsorted.imp ?_
    intro a b hab; exact ne_of_lt hab
  -- map values to naturals via x ↦ (x + 30000).toNat, all below 60001
  set g : Int → Nat := fun x => (x + 30000).toNat with hg
  -- every value of valueList is in [-30000, 30000]
  have hrange : ∀ x ∈ valueList t, -30000 ≤ x ∧ x ≤ 30000 := by
    intro x hx
    obtain ⟨w, hw, hwv⟩ := valList_mem_node t x hx
    have hb := hval w hw
    rw [hwv] at hb
    exact hb
  -- the mapped list is nodup
  have hinj : ∀ a ∈ valueList t, ∀ b ∈ valueList t, g a = g b → a = b := by
    intro a ha b hb hab
    have hA := hrange a ha
    have hB := hrange b hb
    simp only [hg] at hab
    have : a + 30000 = b + 30000 := by
      have h1 : (0:ℤ) ≤ a + 30000 := by omega
      have h2 : (0:ℤ) ≤ b + 30000 := by omega
      have := Int.toNat_of_nonneg h1
      have := Int.toNat_of_nonneg h2
      omega
    omega
  have hmap_nodup : ((valueList t).map g).Nodup :=
    nodup_map_of_injOn (valueList t) g hnodup hinj
  -- every mapped value is below 60001
  have hmap_lt : ∀ y ∈ (valueList t).map g, y < 60001 := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    have := hrange x hx
    simp only [hg] at hxy
    subst hxy
    omega
  have hlen := nodup_nat_lt_length_le hmap_nodup hmap_lt
  have heq : ((valueList t).map g).length = (valueList t).length := by simp [List.length_map]
  rw [heq] at hlen
  have hlen2 : (valueList t).length = nc t := nc_len t
  omega

/-- Every node in `nl t` has its integer value present in `valueList t`. -/
theorem nl_mem_valList (t : Tree) :
    ∀ w ∈ nl t, nodeValInt w ∈ valueList t := by
  induction t with
  | Null => intro w hw; simp [nl, valueList] at hw
  | Node v l r ihl ihr =>
    intro w hw
    simp only [nl, List.mem_cons, List.mem_append] at hw
    rcases hw with hw | hw
    · subst hw
      simp only [valueList, List.mem_cons]; left; simp [nodeValInt]
    · rcases hw with hw | hw
      · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl (ihl w hw))))
      · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr (ihr w hw))))

/-- `nodeCount` agrees with the local `nc`. -/
theorem nodeCount_eq_nc (t : Tree) : nodeCount t = nc t := by
  induction t with
  | Null => rfl
  | Node v l r ihl ihr =>
    show nodeCount l + nodeCount r + 1 = nc l + nc r + 1
    rw [ihl, ihr]

/-- `nodeList` agrees with the local `nl`. -/
theorem nodeList_eq_nl (t : Tree) : nodeList t = nl t := by
  induction t with
  | Null => rfl
  | Node v l r ihl ihr =>
    show Tree.Node v l r :: (nodeList l ++ nodeList r)
        = Tree.Node v l r :: (nl l ++ nl r)
    rw [ihl, ihr]

end Spec9Helpers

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
  -- `nodeList` and `nodeCount` agree with the local `nl` and `nc`.
  rw [Spec9Helpers.nodeList_eq_nl] at hchain hinc
  have hbound : ∀ w ∈ Spec9Helpers.nl root,
      -30000 ≤ Spec9Helpers.nodeValInt w ∧ Spec9Helpers.nodeValInt w ≤ 30000 := by
    intro w hw
    exact hval _ (Spec9Helpers.nl_mem_valList root w hw)
  -- node count bounds
  have hnc_le : Spec9Helpers.nc root ≤ 60001 :=
    Spec9Helpers.nc_le root hchain hinc hbound
  have hnc_eq : nodeCount root = Spec9Helpers.nc root :=
    Spec9Helpers.nodeCount_eq_nc root
  have hzero : (((0#i64) : Std.I64) : ℤ) = 0 := rfl
  -- apply the dfs relation
  have hp_lo : -2^63 ≤ (((0#i64) : Std.I64) : ℤ) := by rw [hzero]; norm_num
  have hp_hi : (((0#i64) : Std.I64) : ℤ) ≤ 30000 := by rw [hzero]; norm_num
  have hpl0 : (0:ℤ) ≤ (((0#i64) : Std.I64) : ℤ) := le_of_eq hzero.symm
  have hpl : (((0#i64) : Std.I64) : ℤ) + (Spec9Helpers.nc root : Nat)
      ≤ ((nodeCount root : Nat) : ℤ) := by
    rw [hnc_eq, hzero]; push_cast; push_cast at hpl0 ⊢; omega
  have hN_bdd : nodeCount root ≤ 2^63 - 1 := by
    have h1 : nodeCount root ≤ 60001 := by rw [hnc_eq]; exact hnc_le
    omega
  obtain ⟨c, hdc, hcv⟩ := Spec9Helpers.dfs_rel root (0#i64) (0#i64) false
    (nodeCount root) hp_lo hp_hi hpl0 hpl hN_bdd hbound
  -- compute valFun
  have hchain_root : Spec9Helpers.valFun root (0#i64).val false (0#i64).val.toNat
      = (0#i64).val.toNat + Spec9Helpers.nc root := by
    have := Spec9Helpers.chain_valFun root hchain hinc hbound (0#i64) 0 false
      (Or.inl ⟨rfl, rfl⟩) hp_lo hp_hi
    simpa using this
  refine ⟨c, hdc, ?_⟩
  -- hcv : (c:ℤ) = ((valFun root ... : Nat):ℤ)
  rw [hchain_root] at hcv
  -- goal : c.val = (nodeCount root : Int)
  show (c.val : ℤ) = (nodeCount root : ℤ)
  rw [hnc_eq]
  have h0tn : (((0#i64 : Std.I64).val.toNat : ℕ) : ℤ) = 0 := by norm_num
  have hcval : (c : ℤ) = ((Spec9Helpers.nc root : Nat) : ℤ) := by
    rw [hcv]; push_cast; rw [h0tn]; ring
  exact hcval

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
