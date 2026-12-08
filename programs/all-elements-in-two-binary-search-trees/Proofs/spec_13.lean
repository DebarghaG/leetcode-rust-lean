import Aegis.GetAllElements.Code.Funs

/-
Proof of `spec_13` (all-elements-in-two-binary-search-trees).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.GetAllElements.get_all_elements`

LeetCode problem `all-elements-in-two-binary-search-trees`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.GetAllElements

  open Aegis.GetAllElements

  def size : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ left right => size left + size right + 1

  def nodeValues : Tree → List Int
    | Tree.Null => []
    | Tree.Node v left right => nodeValues left ++ v.val :: nodeValues right

  def countNodes : Tree → Int → Nat
    | Tree.Null, _ => 0
    | Tree.Node v left right, x =>
        countNodes left x + (if v.val = x then 1 else 0) + countNodes right x

  def isBST : Tree → Prop
    | Tree.Null => True
    | Tree.Node v left right =>
        (∀ x ∈ nodeValues left, x ≤ v.val) ∧ (∀ x ∈ nodeValues right, v.val ≤ x) ∧
          isBST left ∧ isBST right

  def valuesInRange (T : Tree) : Prop := ∀ v ∈ nodeValues T, -100000 ≤ v ∧ v ≤ 100000

  /-- Whenever get_all_elements(root1, root2) returns a result r, r is exactly the nondecreasing sorted list of all node values of root1 and root2, with duplicates preserved. Equivalently: (a) len(r) = size(root1) + size(root2), where size(T) is the number of Node constructors in T; (b) for every i with 0 <= i < len(r) - 1, r[i] <= r[i+1]; and (c) for every integer v, the number of indices i with 0 <= i < len(r) and r[i] = v equals count_nodes(root1, v) + count_nodes(root2, v), where count_nodes(T, v) is the number of nodes of T whose value is v.
    Preconditions: root1 and root2 are binary search trees (for every node with value v, all values in its left subtree are <= v and all values in its right subtree are >= v); each tree contains between 0 and 5000 nodes; and every node value v satisfies -100000 <= v <= 100000. -/
  theorem spec_1 (root1 root2 : Tree)
      (hbst1 : isBST root1) (hbst2 : isBST root2)
      (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
      (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2) :
      ∀ r, get_all_elements root1 root2 = ok r →
        r.val.length = size root1 + size root2 ∧
          (∀ i (hi : i + 1 < r.val.length), (r.val[i]).val ≤ (r.val[i + 1]).val) ∧
          (∀ v : Int,
            (r.val.filter (fun x => x.val = v)).length = countNodes root1 v + countNodes root2 v) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (root1 root2 : Tree)
        (hbst1 : isBST root1) (hbst2 : isBST root2)
        (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
        (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2), ∀ r, get_all_elements root1 root2 = ok r →
          r.val.length = size root1 + size root2 ∧
            (∀ i (hi : i + 1 < r.val.length), (r.val[i]).val ≤ (r.val[i + 1]).val) ∧
            (∀ v : Int,
              (r.val.filter (fun x => x.val = v)).length = countNodes root1 v + countNodes root2 v)) := by
    sorry

  /-- get_all_elements(root1, root2) returns a result r; it does not fail, overflow, or panic.
    Preconditions: root1 and root2 are binary search trees (for every node with value v, all values in its left subtree are <= v and all values in its right subtree are >= v); each tree contains between 0 and 5000 nodes; and every node value v satisfies -100000 <= v <= 100000. -/
  theorem spec_2 (root1 root2 : Tree)
      (hbst1 : isBST root1) (hbst2 : isBST root2)
      (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
      (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2) :
      ∃ r, get_all_elements root1 root2 = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (root1 root2 : Tree)
        (hbst1 : isBST root1) (hbst2 : isBST root2)
        (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
        (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2), ∃ r, get_all_elements root1 root2 = ok r) := by
    sorry

  /-- Whenever get_all_elements(root1, root2) returns a result r, len(r) = size(root1) + size(root2), where size(T) is the number of Node constructors in T.
    Preconditions: root1 and root2 are binary search trees (for every node with value v, all values in its left subtree are <= v and all values in its right subtree are >= v); each tree contains between 0 and 5000 nodes; and every node value v satisfies -100000 <= v <= 100000. -/
  theorem spec_3 (root1 root2 : Tree)
      (hbst1 : isBST root1) (hbst2 : isBST root2)
      (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
      (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2) :
      ∀ r, get_all_elements root1 root2 = ok r →
        r.val.length = size root1 + size root2 := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (root1 root2 : Tree)
        (hbst1 : isBST root1) (hbst2 : isBST root2)
        (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
        (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2), ∀ r, get_all_elements root1 root2 = ok r →
          r.val.length = size root1 + size root2) := by
    sorry

  /-- Whenever get_all_elements(root1, root2) returns a result r, for every i with 0 <= i < len(r) - 1, r[i] <= r[i+1].
    Preconditions: root1 and root2 are binary search trees (for every node with value v, all values in its left subtree are <= v and all values in its right subtree are >= v); each tree contains between 0 and 5000 nodes; and every node value v satisfies -100000 <= v <= 100000. -/
  theorem spec_4 (root1 root2 : Tree)
      (hbst1 : isBST root1) (hbst2 : isBST root2)
      (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
      (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2) :
      ∀ r, get_all_elements root1 root2 = ok r →
        ∀ i (hi : i + 1 < r.val.length), (r.val[i]).val ≤ (r.val[i + 1]).val := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (root1 root2 : Tree)
        (hbst1 : isBST root1) (hbst2 : isBST root2)
        (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
        (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2), ∀ r, get_all_elements root1 root2 = ok r →
          ∀ i (hi : i + 1 < r.val.length), (r.val[i]).val ≤ (r.val[i + 1]).val) := by
    sorry

  /-- Whenever get_all_elements(root1, root2) returns a result r, for every integer v, the number of indices i with 0 <= i < len(r) and r[i] = v is at most count_nodes(root1, v) + count_nodes(root2, v), where count_nodes(T, v) is the number of nodes of T whose value is v.
    Preconditions: root1 and root2 are binary search trees (for every node with value v, all values in its left subtree are <= v and all values in its right subtree are >= v); each tree contains between 0 and 5000 nodes; and every node value v satisfies -100000 <= v <= 100000. -/
  theorem spec_5 (root1 root2 : Tree)
      (hbst1 : isBST root1) (hbst2 : isBST root2)
      (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
      (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2) :
      ∀ r, get_all_elements root1 root2 = ok r →
        ∀ v : Int,
          (r.val.filter (fun x => x.val = v)).length ≤
            countNodes root1 v + countNodes root2 v := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (root1 root2 : Tree)
        (hbst1 : isBST root1) (hbst2 : isBST root2)
        (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
        (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2), ∀ r, get_all_elements root1 root2 = ok r →
          ∀ v : Int,
            (r.val.filter (fun x => x.val = v)).length ≤
              countNodes root1 v + countNodes root2 v) := by
    sorry

  /-- Whenever get_all_elements(root1, root2) returns a result r, for every integer v, the number of indices i with 0 <= i < len(r) and r[i] = v is at least count_nodes(root1, v) + count_nodes(root2, v), where count_nodes(T, v) is the number of nodes of T whose value is v.
    Preconditions: root1 and root2 are binary search trees (for every node with value v, all values in its left subtree are <= v and all values in its right subtree are >= v); each tree contains between 0 and 5000 nodes; and every node value v satisfies -100000 <= v <= 100000. -/
  theorem spec_6 (root1 root2 : Tree)
      (hbst1 : isBST root1) (hbst2 : isBST root2)
      (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
      (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2) :
      ∀ r, get_all_elements root1 root2 = ok r →
        ∀ v : Int,
          countNodes root1 v + countNodes root2 v ≤
            (r.val.filter (fun x => x.val = v)).length := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (root1 root2 : Tree)
        (hbst1 : isBST root1) (hbst2 : isBST root2)
        (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
        (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2), ∀ r, get_all_elements root1 root2 = ok r →
          ∀ v : Int,
            countNodes root1 v + countNodes root2 v ≤
              (r.val.filter (fun x => x.val = v)).length) := by
    sorry

  /-- Whenever get_all_elements(root1, root2) returns a result r, for every i with 0 <= i < len(r), -100000 <= r[i] <= 100000.
    Preconditions: root1 and root2 are binary search trees (for every node with value v, all values in its left subtree are <= v and all values in its right subtree are >= v); each tree contains between 0 and 5000 nodes; and every node value v satisfies -100000 <= v <= 100000. -/
  theorem spec_7 (root1 root2 : Tree)
      (hbst1 : isBST root1) (hbst2 : isBST root2)
      (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
      (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2) :
      ∀ r, get_all_elements root1 root2 = ok r →
        ∀ i (hi : i < r.val.length), -100000 ≤ (r.val[i]).val ∧ (r.val[i]).val ≤ 100000 := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (root1 root2 : Tree)
        (hbst1 : isBST root1) (hbst2 : isBST root2)
        (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
        (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2), ∀ r, get_all_elements root1 root2 = ok r →
          ∀ i (hi : i < r.val.length), -100000 ≤ (r.val[i]).val ∧ (r.val[i]).val ≤ 100000) := by
    sorry

  /-- Whenever get_all_elements(root1, root2) returns a result r, len(r) <= 10000.
    Preconditions: root1 and root2 are binary search trees (for every node with value v, all values in its left subtree are <= v and all values in its right subtree are >= v); each tree contains between 0 and 5000 nodes; and every node value v satisfies -100000 <= v <= 100000. -/
  theorem spec_8 (root1 root2 : Tree)
      (hbst1 : isBST root1) (hbst2 : isBST root2)
      (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
      (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2) :
      ∀ r, get_all_elements root1 root2 = ok r → r.val.length ≤ 10000 := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (root1 root2 : Tree)
        (hbst1 : isBST root1) (hbst2 : isBST root2)
        (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
        (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2), ∀ r, get_all_elements root1 root2 = ok r → r.val.length ≤ 10000) := by
    sorry

  /-- Whenever get_all_elements(root1, root2) returns a result r and len(r) > 0, r[0] is the minimum of all node values occurring in root1 and root2; that is, r[0] <= v for every node value v in either tree, and r[0] is equal to some node value in root1 or root2.
    Preconditions: root1 and root2 are binary search trees (for every node with value v, all values in its left subtree are <= v and all values in its right subtree are >= v); each tree contains between 0 and 5000 nodes; and every node value v satisfies -100000 <= v <= 100000. -/
  theorem spec_9 (root1 root2 : Tree)
      (hbst1 : isBST root1) (hbst2 : isBST root2)
      (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
      (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2) :
      ∀ r, get_all_elements root1 root2 = ok r →
        ∀ (hpos : 0 < r.val.length),
          (∀ x ∈ nodeValues root1 ++ nodeValues root2, (r.val[0]).val ≤ x) ∧
            (r.val[0]).val ∈ nodeValues root1 ++ nodeValues root2 := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (root1 root2 : Tree)
        (hbst1 : isBST root1) (hbst2 : isBST root2)
        (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
        (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2), ∀ r, get_all_elements root1 root2 = ok r →
          ∀ (hpos : 0 < r.val.length),
            (∀ x ∈ nodeValues root1 ++ nodeValues root2, (r.val[0]).val ≤ x) ∧
              (r.val[0]).val ∈ nodeValues root1 ++ nodeValues root2) := by
    sorry

  /-- Whenever get_all_elements(root1, root2) returns a result r and len(r) > 0, r[len(r) - 1] is the maximum of all node values occurring in root1 and root2; that is, r[len(r) - 1] >= v for every node value v in either tree, and r[len(r) - 1] is equal to some node value in root1 or root2.
    Preconditions: root1 and root2 are binary search trees (for every node with value v, all values in its left subtree are <= v and all values in its right subtree are >= v); each tree contains between 0 and 5000 nodes; and every node value v satisfies -100000 <= v <= 100000. -/
  theorem spec_10 (root1 root2 : Tree)
      (hbst1 : isBST root1) (hbst2 : isBST root2)
      (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
      (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2) :
      ∀ r, get_all_elements root1 root2 = ok r →
        ∀ (hpos : 0 < r.val.length),
          (∀ x ∈ nodeValues root1 ++ nodeValues root2, x ≤ (r.val[r.val.length - 1]).val) ∧
            (r.val[r.val.length - 1]).val ∈ nodeValues root1 ++ nodeValues root2 := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (root1 root2 : Tree)
        (hbst1 : isBST root1) (hbst2 : isBST root2)
        (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
        (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2), ∀ r, get_all_elements root1 root2 = ok r →
          ∀ (hpos : 0 < r.val.length),
            (∀ x ∈ nodeValues root1 ++ nodeValues root2, x ≤ (r.val[r.val.length - 1]).val) ∧
              (r.val[r.val.length - 1]).val ∈ nodeValues root1 ++ nodeValues root2) := by
    sorry

  /-- Whenever get_all_elements(root1, root2) returns r and get_all_elements(root2, root1) returns r', we have len(r) = len(r') and r[i] = r'[i] for every i with 0 <= i < len(r).
    Preconditions: root1 and root2 are binary search trees (for every node with value v, all values in its left subtree are <= v and all values in its right subtree are >= v); each tree contains between 0 and 5000 nodes; and every node value v satisfies -100000 <= v <= 100000. -/
  theorem spec_11 (root1 root2 : Tree)
      (hbst1 : isBST root1) (hbst2 : isBST root2)
      (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
      (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2) :
      ∀ r r', get_all_elements root1 root2 = ok r → get_all_elements root2 root1 = ok r' →
        r.val.length = r'.val.length ∧
          r.val.map (fun x => x.val) = r'.val.map (fun x => x.val) := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (root1 root2 : Tree)
        (hbst1 : isBST root1) (hbst2 : isBST root2)
        (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
        (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2), ∀ r r', get_all_elements root1 root2 = ok r → get_all_elements root2 root1 = ok r' →
          r.val.length = r'.val.length ∧
            r.val.map (fun x => x.val) = r'.val.map (fun x => x.val)) := by
    sorry

  /-- Whenever get_all_elements(root1, root2) returns r and get_all_elements(root1', root2') returns r', we have len(r) = len(r') and r[i] = r'[i] for every i with 0 <= i < len(r).
    Preconditions: root1 and root2 are binary search trees (for every node with value v, all values in its left subtree are <= v and all values in its right subtree are >= v); each tree contains between 0 and 5000 nodes; and every node value v satisfies -100000 <= v <= 100000. For the shape-invariance claim, root1' and root2' are any binary search trees satisfying the same node-count and value-range constraints and having the same combined multiset of node values as root1 and root2. -/
  theorem spec_12 (root1 root2 root1' root2' : Tree)
      (hbst1 : isBST root1) (hbst2 : isBST root2)
      (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
      (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2)
      (hbst1' : isBST root1') (hbst2' : isBST root2')
      (hsize1' : size root1' ≤ 5000) (hsize2' : size root2' ≤ 5000)
      (hrange1' : valuesInRange root1') (hrange2' : valuesInRange root2')
      (hmultiset : ∀ v : Int, countNodes root1' v + countNodes root2' v
        = countNodes root1 v + countNodes root2 v) :
      ∀ r r', get_all_elements root1 root2 = ok r → get_all_elements root1' root2' = ok r' →
        r.val.length = r'.val.length ∧
          r.val.map (fun x => x.val) = r'.val.map (fun x => x.val) := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (root1 root2 root1' root2' : Tree)
        (hbst1 : isBST root1) (hbst2 : isBST root2)
        (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
        (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2)
        (hbst1' : isBST root1') (hbst2' : isBST root2')
        (hsize1' : size root1' ≤ 5000) (hsize2' : size root2' ≤ 5000)
        (hrange1' : valuesInRange root1') (hrange2' : valuesInRange root2')
        (hmultiset : ∀ v : Int, countNodes root1' v + countNodes root2' v
          = countNodes root1 v + countNodes root2 v), ∀ r r', get_all_elements root1 root2 = ok r → get_all_elements root1' root2' = ok r' →
          r.val.length = r'.val.length ∧
            r.val.map (fun x => x.val) = r'.val.map (fun x => x.val)) := by
    sorry

end AegisSpec.GetAllElements

section -- inlined from Aegis.GetAllElements.Dev

namespace Aegis.GetAllElements

open Aeneas Aeneas.Std Result

-- probe: bind reduction
example (a : Int) (f : Int → Result Int) :
    (ok a : Result Int) >>= f = f a := by
  exact bind_tc_ok a f

/-- If `bind x f = ok c`, then `x` must have been `ok a` for some `a` with `f a = ok c`. -/
theorem bind_eq_ok_elim {α β : Type} (x : Result α) (f : α → Result β) (c : β)
    (h : Aeneas.Std.bind x f = ok c) : ∃ a, x = ok a ∧ f a = ok c := by
  cases x with
  | ret a =>
    have hb : Aeneas.Std.bind (ok a : Result α) f = f a := bind_tc_ok a f
    rw [hb] at h
    exact ⟨a, rfl, h⟩
  | vis a k =>
    have key : Aeneas.Std.bind (vis a k) f
        = vis a (fun o => Aeneas.Std.bind (k o) f) := bind_vis a k f
    rw [key] at h
    simp at h
  | div =>
    have key : Aeneas.Std.bind (div : Result α) f = div := bind_div f
    rw [key] at h
    simp at h

-- Unfolding lemma for Aeneas.Std.loop
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x
      = (do let r ← body x
            match r with
              | ControlFlow.cont y => Aeneas.Std.loop body y
              | ControlFlow.done y => ok y) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

theorem index_mem (a : alloc.vec.Vec Std.I64) (i : Std.Usize)
    (_hi : (i : Nat) < (↑a : List Std.I64).length)
    (e : Std.I64)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) a i = ok e) :
    e ∈ (↑a : List Std.I64) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
    core.slice.index.Usize.index Aeneas.Std.Slice.index_usize at h
  simp only at h
  rcases hget : a.slice[i]? with _ | x
  · rw [hget] at h; exact absurd h (by simp)
  · rw [hget] at h
    simp only at h
    have he : e = x := Aeneas.Std.Result.ok.injEq ▸ h.symm
    subst he
    have hget2 : ((↑a : List Std.I64))[↑i]? = some e := hget
    exact List.mem_of_getElem? hget2

theorem push_coe (v : alloc.vec.Vec Std.I64) (x : Std.I64)
    {w : alloc.vec.Vec Std.I64} (h : alloc.vec.Vec.push v x = ok w) :
    (↑w : List Std.I64) = (↑v : List Std.I64) ++ [x] := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  by_cases hsize : (((↑v : List Std.I64).length + 1 ≤ U32.max) || ((↑v : List Std.I64).length + 1 ≤ Usize.max)) = true
  · rw [dif_pos hsize] at h
    have hw : alloc.vec.Vec.from ((↑v : List Std.I64).concat x) _ = w :=
      Aeneas.Std.Result.ok.injEq ▸ h
    rw [← hw, alloc.vec.Vec.from_val, List.concat_eq_append]
  · rw [dif_neg hsize] at h
    exact absurd h (by simp)

/-- List of node values of a tree, matching `AegisSpec.GetAllElements.nodeValues`. -/
def treeVals : Tree → List Int
  | Tree.Null => []
  | Tree.Node v left right => treeVals left ++ v.val :: treeVals right

theorem mem_treeVals_concat (t : Tree) {e : Std.I64}
    (h : e.val ∈ treeVals t ++ ([] : List Int)) : e.val ∈ treeVals t := by
  simpa using h

/-- Every element produced by `inorder t out` is a node value of `t` or already in `out`. -/
theorem inorder_mem : ∀ (t : Tree) (out : alloc.vec.Vec Std.I64)
    (out' : alloc.vec.Vec Std.I64),
    inorder t out = ok out' →
    ∀ e ∈ (↑out' : List Std.I64),
      e.val ∈ (↑out : List Std.I64).map (fun x => x.val) ++ treeVals t := by
  intro t
  induction t with
  | Null =>
    intro out out' h e he
    have hout : out' = out := by
      have h2 := h
      unfold inorder at h2
      simpa using h2.symm
    subst out'
    have hmem : e.val ∈ (↑out : List Std.I64).map (fun x => x.val) :=
      List.mem_map.mpr ⟨e, he, rfl⟩
    exact List.mem_append.mpr (Or.inl hmem)
  | Node v left right ihl ihr =>
    intro out out' h e he
    -- unfold one step
    have hstep : (do let out1 ← inorder left out
                     let out2 ← alloc.vec.Vec.push out1 v
                     inorder right out2) = ok out' := by
      have h2 := h
      unfold inorder at h2
      exact h2
    -- extract left result
    obtain ⟨out1, hleft, hrest⟩ := bind_eq_ok_elim (inorder left out)
      (fun out1 => (do let out2 ← alloc.vec.Vec.push out1 v
                       inorder right out2)) out' hstep
    -- extract push result
    obtain ⟨out2, hpush, hright⟩ := bind_eq_ok_elim (alloc.vec.Vec.push out1 v)
      (fun out2 => inorder right out2) out' hrest
    -- the right inorder result is `ok out'`
    -- membership of out1 in left results
    have hmem1 : ∀ x ∈ (↑out1 : List Std.I64),
        x.val ∈ (↑out : List Std.I64).map (fun x => x.val) ++ treeVals left :=
      ihl out out1 hleft
    -- push coercion
    have hpushcoe : (↑out2 : List Std.I64) = (↑out1 : List Std.I64) ++ [v] :=
      push_coe out1 v hpush
    -- membership of e in out' results (from right inorder)
    have hmem2 : e.val ∈ (↑out2 : List Std.I64).map (fun x => x.val) ++ treeVals right :=
      ihr out2 out' hright e he
    -- combine
    rw [hpushcoe] at hmem2
    simp only [List.map_append, List.mem_append] at hmem2
    rcases hmem2 with (hin | hv) | hv
    · -- e in map of out1; extract the witness and use hmem1
      obtain ⟨y, hyout, hyeq⟩ := List.mem_map.mp hin
      have hthis := hmem1 y hyout
      rw [hyeq] at hthis
      simp only [treeVals, List.mem_append, List.mem_cons] at hthis ⊢
      tauto
    · -- e = v.val, in v.val :: treeVals right ⊆ treeVals (node)
      refine List.mem_append.mpr (Or.inr ?_)
      simp only [treeVals, List.mem_append, List.mem_cons]
      obtain ⟨w, hwmem, hweq⟩ := List.mem_map.mp hv
      have hwv : w = v := by simpa using hwmem
      subst hwv
      exact Or.inr (Or.inl hweq.symm)
    · -- e in treeVals right
      refine List.mem_append.mpr (Or.inr ?_)
      simp only [treeVals, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inr hv)

/-- The increment `i + 1#usize` has value `(i:Nat) + 1`, provided the addition
    actually succeeded (i.e. did not overflow). -/
theorem inc_val (i : Std.Usize) (i3 : UScalar UScalarTy.Usize)
    (hinc : i + 1#usize = ok i3) :
    (i3 : Nat) = (i : Nat) + 1 := by
  -- i + 1#usize = tryMk Usize (i.val + 1)
  have hdef : i + 1#usize
      = UScalar.tryMk UScalarTy.Usize ((i : Nat) + 1) := rfl
  rw [hdef] at hinc
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.check_bounds at hinc
  by_cases hbound : decide (((i : Nat) + 1) < 2 ^ UScalarTy.Usize.numBits) = true
  · rw [dif_pos hbound] at hinc
    have heq : Aeneas.Std.UScalar.ofNatCore ((i : Nat) + 1) (by simpa using hbound) = i3 :=
      Aeneas.Std.Result.ok.injEq ▸ hinc
    rw [← heq]
    rfl
  · -- check failed: result is div, contradiction
    rw [dif_neg hbound] at hinc
    exact absurd hinc (by simp)

/-- Membership invariant for `loop1`: every element of the output is in
    `result` or in `a`. -/
theorem loop1_mem (a : alloc.vec.Vec Std.I64) :
    ∀ (n : Nat) (result : alloc.vec.Vec Std.I64) (i : Std.Usize),
      (alloc.vec.Vec.len a : Nat) - (i : Nat) = n →
      ∀ r, get_all_elements_loop1 a result i = ok r →
        ∀ x ∈ (↑r : List Std.I64),
          x ∈ (↑result : List Std.I64) ++ (↑a : List Std.I64) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro result i hi r h
    -- unfold loop1 one step
    rw [get_all_elements_loop1, loop_unfold] at h
    simp only at h
    -- peel the outer match bind: h = bind body matchfn = ok r
    obtain ⟨cf, hbody, hmatch⟩ :=
      bind_eq_ok_elim (get_all_elements_loop1.body a result i) _ r h
    by_cases hcond : i < (alloc.vec.Vec.len a)
    · -- process one element
      have hi_lt : (i : Nat) < (↑a : List Std.I64).length := by
        simpa [alloc.vec.Vec.len] using hcond
      -- reduce the body's `if`: it takes the then-branch since i < len a.
      -- We restate hbody with the condition spelled out so `if_pos` matches.
      have hbody2 :
          (if i < alloc.vec.Vec.len a then
            (do
              let i2 ← alloc.vec.Vec.index
                (core.slice.index.SliceIndexUsizeSlice Std.I64) a i
              let result1 ← result.push i2
              let i3 ← i + 1#usize
              ok (ControlFlow.cont (result1, i3)))
            else ok (ControlFlow.done result)) = ok cf := hbody
      rw [if_pos hcond] at hbody2
      -- hbody2 : (do index; push; inc; ok (cont (result1,i3))) = ok cf
      -- peel index
      obtain ⟨i2, hidx, hrest⟩ := bind_eq_ok_elim
        (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) a i)
        _ _ hbody2
      -- i2 ∈ a
      have hi2mem : i2 ∈ (↑a : List Std.I64) :=
        index_mem a i hi_lt i2 hidx
      -- peel push
      obtain ⟨res1, hpush, hrest2⟩ := bind_eq_ok_elim
        (result.push i2) _ _ hrest
      -- peel inc
      obtain ⟨i3', hinc, hrest3⟩ := bind_eq_ok_elim
        (i + 1#usize) _ _ hrest2
      -- push coercion: res1 = push result i2 ++ [i2]
      have hpushcoe : (↑res1 : List Std.I64) = (↑result : List Std.I64) ++ [i2] :=
        push_coe result i2 hpush
      -- membership of res1
      have hres1 : ∀ x ∈ (↑res1 : List Std.I64),
          x ∈ (↑result : List Std.I64) ++ (↑a : List Std.I64) := by
        intro x hx
        rw [hpushcoe] at hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact List.mem_append.mpr (Or.inl hx)
        · exact List.mem_append.mpr (Or.inr (hx ▸ hi2mem))
      -- from the last peel: ok (cont (res1,i3')) = ok cf, so cf = cont (res1,i3')
      have hcf_eq : cf = ControlFlow.cont (res1, i3') :=
        (Aeneas.Std.Result.ok.injEq ▸ hrest3).symm
      subst hcf_eq
      -- measure decreases; i3' is the increment value and i3' = i + 1
      have hi3eq : (i3' : Nat) = (i : Nat) + 1 := by
        -- i3' is the value of i + 1#usize; relate to i via hinc
        exact inc_val i i3' hinc
      have hcond' : (i : Nat) < (alloc.vec.Vec.len a : Nat) := by
        simpa [alloc.vec.Vec.len] using hcond
      have hmeasure : (alloc.vec.Vec.len a : Nat) - (i3' : Nat) < n := by
        omega
      -- recurse; hmatch : match (cont (res1,i3')) = ok r, i.e. loop ... = ok r
      have hmatch' : get_all_elements_loop1 a res1 i3' = ok r := by
        rw [get_all_elements_loop1]
        exact hmatch
      intro x hx
      have hxres := ih _ hmeasure res1 i3' rfl r hmatch' x hx
      -- hxres : x ∈ ↑res1 ++ ↑a = (↑result ++ [i2]) ++ ↑a
      rw [hpushcoe] at hxres
      simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hxres ⊢
      rcases hxres with h | h | h
      · exact Or.inl h
      · exact Or.inr (h ▸ hi2mem)
      · exact Or.inr h
    · -- done: body returns done, so r = result (condition i < len a is false)
      have hbody2 :
          (if i < alloc.vec.Vec.len a then
            (do
              let i2 ← alloc.vec.Vec.index
                (core.slice.index.SliceIndexUsizeSlice Std.I64) a i
              let result1 ← result.push i2
              let i3 ← i + 1#usize
              ok (ControlFlow.cont (result1, i3)))
            else ok (ControlFlow.done result)) = ok cf := hbody
      rw [if_neg hcond] at hbody2
      -- hbody2 : ok (done result) = ok cf
      have hcf : cf = ControlFlow.done result := by
        simpa using hbody2.symm
      subst hcf
      -- hmatch : match (done result) = ok r, i.e. ok result = ok r
      have hrr : result = r := by
        simpa using hmatch
      subst hrr
      intro x hx
      exact List.mem_append.mpr (Or.inl hx)

/-- Membership invariant for `loop2`: every element of the output is in
    `result` or in `b`. -/
theorem loop2_mem (b : alloc.vec.Vec Std.I64) :
    ∀ (n : Nat) (result : alloc.vec.Vec Std.I64) (j : Std.Usize),
      (alloc.vec.Vec.len b : Nat) - (j : Nat) = n →
      ∀ r, get_all_elements_loop2 b result j = ok r →
        ∀ x ∈ (↑r : List Std.I64),
          x ∈ (↑result : List Std.I64) ++ (↑b : List Std.I64) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro result j hi r h
    rw [get_all_elements_loop2, loop_unfold] at h
    simp only at h
    obtain ⟨cf, hbody, hmatch⟩ :=
      bind_eq_ok_elim (get_all_elements_loop2.body b result j) _ r h
    by_cases hcond : j < (alloc.vec.Vec.len b)
    · -- process one element
      have hj_lt : (j : Nat) < (↑b : List Std.I64).length := by
        simpa [alloc.vec.Vec.len] using hcond
      have hbody2 :
          (if j < alloc.vec.Vec.len b then
            (do
              let i1 ← alloc.vec.Vec.index
                (core.slice.index.SliceIndexUsizeSlice Std.I64) b j
              let result1 ← result.push i1
              let j1 ← j + 1#usize
              ok (ControlFlow.cont (result1, j1)))
            else ok (ControlFlow.done result)) = ok cf := hbody
      rw [if_pos hcond] at hbody2
      obtain ⟨i1, hidx, hrest⟩ := bind_eq_ok_elim
        (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) b j)
        _ _ hbody2
      have hi1mem : i1 ∈ (↑b : List Std.I64) :=
        index_mem b j hj_lt i1 hidx
      obtain ⟨res1, hpush, hrest2⟩ := bind_eq_ok_elim
        (result.push i1) _ _ hrest
      obtain ⟨j1', hinc, hrest3⟩ := bind_eq_ok_elim
        (j + 1#usize) _ _ hrest2
      have hpushcoe : (↑res1 : List Std.I64) = (↑result : List Std.I64) ++ [i1] :=
        push_coe result i1 hpush
      have hres1 : ∀ x ∈ (↑res1 : List Std.I64),
          x ∈ (↑result : List Std.I64) ++ (↑b : List Std.I64) := by
        intro x hx
        rw [hpushcoe] at hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact List.mem_append.mpr (Or.inl hx)
        · exact List.mem_append.mpr (Or.inr (hx ▸ hi1mem))
      have hcf_eq : cf = ControlFlow.cont (res1, j1') :=
        (Aeneas.Std.Result.ok.injEq ▸ hrest3).symm
      subst hcf_eq
      have hj1eq : (j1' : Nat) = (j : Nat) + 1 := inc_val j j1' hinc
      have hmeasure : (alloc.vec.Vec.len b : Nat) - (j1' : Nat) < n := by
        have hjcond : (j : Nat) < (alloc.vec.Vec.len b : Nat) := by
          simpa [alloc.vec.Vec.len] using hcond
        omega
      have hmatch' : get_all_elements_loop2 b res1 j1' = ok r := by
        rw [get_all_elements_loop2]
        exact hmatch
      intro x hx
      have hxres := ih _ hmeasure res1 j1' rfl r hmatch' x hx
      rw [hpushcoe] at hxres
      simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hxres ⊢
      rcases hxres with h | h | h
      · exact Or.inl h
      · exact Or.inr (h ▸ hi1mem)
      · exact Or.inr h
    · -- done branch
      have hbody2 :
          (if j < alloc.vec.Vec.len b then
            (do
              let i1 ← alloc.vec.Vec.index
                (core.slice.index.SliceIndexUsizeSlice Std.I64) b j
              let result1 ← result.push i1
              let j1 ← j + 1#usize
              ok (ControlFlow.cont (result1, j1)))
            else ok (ControlFlow.done result)) = ok cf := hbody
      rw [if_neg hcond] at hbody2
      have hcf : cf = ControlFlow.done result := by
        simpa using hbody2.symm
      subst hcf
      have hrr : result = r := by
        simpa using hmatch
      subst hrr
      intro x hx
      exact List.mem_append.mpr (Or.inl hx)

/-- Membership invariant for `loop0`: every element of the output is in `a` or
    `b`. -/
theorem loop0_mem (a b : alloc.vec.Vec Std.I64) :
    ∀ (n : Nat) (result : alloc.vec.Vec Std.I64) (i j : Std.Usize),
      ((alloc.vec.Vec.len a : Nat) - (i : Nat)) + ((alloc.vec.Vec.len b : Nat) - (j : Nat)) = n →
      (∀ x ∈ (↑result : List Std.I64),
        x ∈ (↑a : List Std.I64) ++ (↑b : List Std.I64)) →
      ∀ res, get_all_elements_loop0 a b result i j = ok res →
        ∀ x ∈ (↑res.1 : List Std.I64),
          x ∈ (↑a : List Std.I64) ++ (↑b : List Std.I64) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro result i j hi hres res h
    rw [get_all_elements_loop0, loop_unfold] at h
    simp only at h
    obtain ⟨cf, hbody, hmatch⟩ :=
      bind_eq_ok_elim (get_all_elements_loop0.body a b result i j) _ res h
    unfold get_all_elements_loop0.body at hbody
    simp only [] at hbody
    by_cases hia : i < (alloc.vec.Vec.len a)
    · by_cases hjb : j < (alloc.vec.Vec.len b)
      · -- both indices valid; split on i3 <= i4
        have hi_lt : (i : Nat) < (↑a : List Std.I64).length := by
          simpa [alloc.vec.Vec.len] using hia
        have hj_lt : (j : Nat) < (↑b : List Std.I64).length := by
          simpa [alloc.vec.Vec.len] using hjb
        -- the body has two nested ifs; reduce both to true
        rw [if_pos hia, if_pos hjb] at hbody
        -- peel index a → i3
        obtain ⟨i3, hidx3, hrest⟩ := bind_eq_ok_elim
          (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) a i) _ _ hbody
        have hi3mem : i3 ∈ (↑a : List Std.I64) := index_mem a i hi_lt i3 hidx3
        -- peel index b → i4
        obtain ⟨i4, hidx4, hrest2⟩ := bind_eq_ok_elim
          (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) b j) _ _ hrest
        have hi4mem : i4 ∈ (↑b : List Std.I64) := index_mem b j hj_lt i4 hidx4
        -- split on i3 <= i4
        by_cases hcmp : i3 <= i4
        · rw [if_pos hcmp] at hrest2
          -- push from a, inc i
          obtain ⟨res1, hpush, hrest3⟩ := bind_eq_ok_elim
            (result.push i3) _ _ hrest2
          obtain ⟨i5, hinc, hrest4⟩ := bind_eq_ok_elim (i + 1#usize) _ _ hrest3
          have hpushcoe : (↑res1 : List Std.I64) = (↑result : List Std.I64) ++ [i3] :=
            push_coe result i3 hpush
          have hres1 : ∀ x ∈ (↑res1 : List Std.I64),
              x ∈ (↑a : List Std.I64) ++ (↑b : List Std.I64) := by
            intro x hx
            rw [hpushcoe] at hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | hx
            · exact hres x hx
            · exact hx ▸ List.mem_append.mpr (Or.inl hi3mem)
          have hcf_eq : cf = ControlFlow.cont (res1, i5, j) :=
            (Aeneas.Std.Result.ok.injEq ▸ hrest4).symm
          subst hcf_eq
          have hi5eq : (i5 : Nat) = (i : Nat) + 1 := inc_val i i5 hinc
          have hmeasure : ((alloc.vec.Vec.len a : Nat) - (i5 : Nat))
              + ((alloc.vec.Vec.len b : Nat) - (j : Nat)) < n := by
            have hia' : (i : Nat) < (alloc.vec.Vec.len a : Nat) := by
              simpa [alloc.vec.Vec.len] using hia
            omega
          have hmatch' : get_all_elements_loop0 a b res1 i5 j = ok res := by
            rw [get_all_elements_loop0]
            exact hmatch
          exact ih _ hmeasure res1 i5 j rfl hres1 res hmatch'
        · rw [if_neg hcmp] at hrest2
          -- push from b, inc j
          obtain ⟨res1, hpush, hrest3⟩ := bind_eq_ok_elim
            (result.push i4) _ _ hrest2
          obtain ⟨j1', hinc, hrest4⟩ := bind_eq_ok_elim (j + 1#usize) _ _ hrest3
          have hpushcoe : (↑res1 : List Std.I64) = (↑result : List Std.I64) ++ [i4] :=
            push_coe result i4 hpush
          have hres1 : ∀ x ∈ (↑res1 : List Std.I64),
              x ∈ (↑a : List Std.I64) ++ (↑b : List Std.I64) := by
            intro x hx
            rw [hpushcoe] at hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | hx
            · exact hres x hx
            · exact hx ▸ List.mem_append.mpr (Or.inr hi4mem)
          have hcf_eq : cf = ControlFlow.cont (res1, i, j1') :=
            (Aeneas.Std.Result.ok.injEq ▸ hrest4).symm
          subst hcf_eq
          have hj1eq : (j1' : Nat) = (j : Nat) + 1 := inc_val j j1' hinc
          have hmeasure : ((alloc.vec.Vec.len a : Nat) - (i : Nat))
              + ((alloc.vec.Vec.len b : Nat) - (j1' : Nat)) < n := by
            have hjb' : (j : Nat) < (alloc.vec.Vec.len b : Nat) := by
              simpa [alloc.vec.Vec.len] using hjb
            omega
          have hmatch' : get_all_elements_loop0 a b res1 i j1' = ok res := by
            rw [get_all_elements_loop0]
            exact hmatch
          exact ih _ hmeasure res1 i j1' rfl hres1 res hmatch'
      · -- j not valid: done
        rw [if_pos hia, if_neg hjb] at hbody
        have hcf : cf = ControlFlow.done (result, i, j) := by
          simpa using hbody.symm
        subst hcf
        have heq : ((result, i, j) : alloc.vec.Vec Std.I64 × Std.Usize × Std.Usize) = res :=
          Aeneas.Std.Result.ok.injEq ▸ hmatch
        subst heq
        exact hres
    · -- i not valid: done
      rw [if_neg hia] at hbody
      have hcf : cf = ControlFlow.done (result, i, j) := by
        simpa using hbody.symm
      subst hcf
      have heq : ((result, i, j) : alloc.vec.Vec Std.I64 × Std.Usize × Std.Usize) = res :=
        Aeneas.Std.Result.ok.injEq ▸ hmatch
      subst heq
      exact hres

/-- Final membership lemma: every element of `get_all_elements root1 root2`
    is a node value of `root1` or `root2`. -/
theorem get_all_elements_mem (root1 root2 : Tree)
    (r : alloc.vec.Vec Std.I64)
    (h : get_all_elements root1 root2 = ok r) :
    ∀ x ∈ (↑r : List Std.I64),
      x.val ∈ (treeVals root1 : List Int) ++ (treeVals root2 : List Int) := by
  unfold get_all_elements at h
  obtain ⟨a, ha, hrest⟩ := bind_eq_ok_elim (inorder root1 (alloc.vec.Vec.new Std.I64))
    _ r h
  obtain ⟨b, hb, hrest2⟩ := bind_eq_ok_elim (inorder root2 (alloc.vec.Vec.new Std.I64))
    _ r hrest
  obtain ⟨triple, htriple, hrest3⟩ := bind_eq_ok_elim
    (get_all_elements_loop0 a b (alloc.vec.Vec.new Std.I64) 0#usize 0#usize) _ r hrest2
  obtain ⟨result, i, j⟩ := triple
  obtain ⟨result1, hresult1, hrest4⟩ := bind_eq_ok_elim
    (get_all_elements_loop1 a result i) _ r hrest3
  have hloop2 : get_all_elements_loop2 b result1 j = ok r := by
    simpa using hrest4
  have hres_mem : ∀ x ∈ (↑result : List Std.I64),
      x ∈ (↑a : List Std.I64) ++ (↑b : List Std.I64) :=
    loop0_mem a b ((alloc.vec.Vec.len a : Nat) + (alloc.vec.Vec.len b : Nat))
      (alloc.vec.Vec.new Std.I64) 0#usize 0#usize (by simp)
      (fun x hx => by simp at hx) (result, i, j) htriple
  have hr1_mem : ∀ x ∈ (↑result1 : List Std.I64),
      x ∈ (↑result : List Std.I64) ++ (↑a : List Std.I64) :=
    loop1_mem a ((alloc.vec.Vec.len a : Nat) - ((i : Nat))) result i
      rfl result1 hresult1
  have hr_mem : ∀ x ∈ (↑r : List Std.I64),
      x ∈ (↑result1 : List Std.I64) ++ (↑b : List Std.I64) :=
    loop2_mem b ((alloc.vec.Vec.len b : Nat) - ((j : Nat))) result1 j
      rfl r hloop2
  -- helper: every element of `a` is a node value of root1
  have ha_val : ∀ y ∈ (↑a : List Std.I64), y.val ∈ (treeVals root1 : List Int) := by
    intro y hy
    have hmem := inorder_mem root1 (alloc.vec.Vec.new Std.I64) a ha y hy
    have hempty : ((alloc.vec.Vec.new Std.I64 : alloc.vec.Vec Std.I64) :
        List Std.I64).map (fun z => z.val) = ([] : List Int) := by simp
    rw [hempty] at hmem
    simpa using hmem
  -- helper: every element of `b` is a node value of root2
  have hb_val : ∀ y ∈ (↑b : List Std.I64), y.val ∈ (treeVals root2 : List Int) := by
    intro y hy
    have hmem := inorder_mem root2 (alloc.vec.Vec.new Std.I64) b hb y hy
    have hempty : ((alloc.vec.Vec.new Std.I64 : alloc.vec.Vec Std.I64) :
        List Std.I64).map (fun z => z.val) = ([] : List Int) := by simp
    rw [hempty] at hmem
    simpa using hmem
  intro x hx
  -- x ∈ r : split into result1 or b
  rcases List.mem_append.mp (hr_mem x hx) with hx1 | hxb
  · -- x ∈ result1 : split into result or a
    rcases List.mem_append.mp (hr1_mem x hx1) with hx2 | hxa
    · -- x ∈ result : split into a or b
      rcases List.mem_append.mp (hres_mem x hx2) with hxa | hxb
      · exact List.mem_append.mpr (Or.inl (ha_val x hxa))
      · exact List.mem_append.mpr (Or.inr (hb_val x hxb))
    · exact List.mem_append.mpr (Or.inl (ha_val x hxa))
  · exact List.mem_append.mpr (Or.inr (hb_val x hxb))

end Aegis.GetAllElements

end -- Aegis.GetAllElements.Dev

namespace AegisSpec.GetAllElements
open Aegis.GetAllElements

  /-- Whenever get_all_elements(root1, root2) returns a result r, for every i with 0 <= i < len(r), there exists a node in root1 or in root2 whose value is r[i].
    Preconditions: root1 and root2 are binary search trees (for every node with value v, all values in its left subtree are <= v and all values in its right subtree are >= v); each tree contains between 0 and 5000 nodes; and every node value v satisfies -100000 <= v <= 100000. -/
  theorem spec_13 (root1 root2 : Tree)
      (hbst1 : isBST root1) (hbst2 : isBST root2)
      (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
      (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2) :
      ∀ r, get_all_elements root1 root2 = ok r →
        ∀ i (hi : i < r.val.length),
          (r.val[i]).val ∈ nodeValues root1 ++ nodeValues root2 := by
    intro r hr i hi
    have hmem := Aegis.GetAllElements.get_all_elements_mem root1 root2 r hr
      (r.val[i]) (List.getElem_mem hi)
    have heq : ∀ t : Tree, Aegis.GetAllElements.treeVals t = nodeValues t := by
      intro t; induction t with
      | Null => rfl
      | Node v left right ihl ihr =>
          simp only [Aegis.GetAllElements.treeVals, nodeValues, ihl, ihr]
    simp only [heq] at hmem
    exact hmem

  theorem spec_13_neg :
      ¬ (∀ (root1 root2 : Tree)
        (hbst1 : isBST root1) (hbst2 : isBST root2)
        (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
        (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2), ∀ r, get_all_elements root1 root2 = ok r →
          ∀ i (hi : i < r.val.length),
            (r.val[i]).val ∈ nodeValues root1 ++ nodeValues root2) := by
    sorry

  end AegisSpec.GetAllElements
