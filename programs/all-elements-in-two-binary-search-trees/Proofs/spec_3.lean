import Aegis.GetAllElements.Code.Funs

/-
Proof of `spec_3` (all-elements-in-two-binary-search-trees).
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

end AegisSpec.GetAllElements

section -- inlined from Aegis.GetAllElementsLength

/-!
# Length lemmas for `get_all_elements`

These lemmas establish that the various components of `get_all_elements` preserve
the length of the result vector in a predictable way.
-/

open Aeneas Aeneas.Std Result
open Aegis.GetAllElements

namespace Aegis.GetAllElements.Length

/-- `ok` is injective on the Aeneas `Result` monad. -/
theorem result_ok_inj {α : Type} (a b : α) (h : ok a = ok b) : a = b := by
  unfold Result at h
  exact @Data.Coinductive.ret_inj α RustEffect a b |>.mp h

/-- Length behaviour of a successful `push`. -/
theorem push_length {a : alloc.vec.Vec Std.I64} {x : Std.I64} {p : alloc.vec.Vec Std.I64}
    (h : alloc.vec.Vec.push a x = ok p) : p.val.length = a.val.length + 1 := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  split at h
  · rename_i hcond
    have hp : alloc.vec.Vec.from ((a.val).concat x) _ = p := result_ok_inj _ _ h
    rw [← hp, alloc.vec.Vec.from_val]
    simp
  · exact absurd h (by simp)

/-- When the index is in bounds, `Vec.index` succeeds. -/
theorem index_ok (b : alloc.vec.Vec Std.I64) (j : Std.Usize) (h : j.val < b.val.length) :
    ∃ v, (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) b j) = ok v := by
  show ∃ v, b.slice.index_usize j = ok v
  unfold Slice.index_usize
  rw [show (b.slice)[j]? = some (b.slice)[j.val] from ?_]
  · exact ⟨_, rfl⟩
  · show b.val[j.val]? = some b.val[j.val]
    exact List.getElem?_eq_getElem h

/-- `push` succeeds when there is space. -/
theorem push_ok (a : alloc.vec.Vec Std.I64) (x : Std.I64)
    (h : (decide ((a.val).length + 1 ≤ U32.max) || decide ((a.val).length + 1 ≤ Usize.max)) = true) :
    ∃ p, alloc.vec.Vec.push a x = ok p := by
  unfold alloc.vec.Vec.push
  simp only
  rw [dite_eq_left h]
  exact ⟨_, rfl⟩

/-- `push` fails with `maximumSizeExceeded` when there is no space. -/
theorem push_fail (a : alloc.vec.Vec Std.I64) (x : Std.I64)
    (h : ¬(decide ((a.val).length + 1 ≤ U32.max) || decide ((a.val).length + 1 ≤ Usize.max)) = true) :
    alloc.vec.Vec.push a x = fail Error.maximumSizeExceeded := by
  unfold alloc.vec.Vec.push
  simp only
  rw [dite_eq_right h]

/-- Value of the monadic increment when in range. -/
theorem incr_ok (j : Std.Usize) (h : j.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits) :
    (j + 1#usize : Result Std.Usize) = ok (⟨j.val + 1, h⟩) := by
  show UScalar.add j (1#usize) = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  simp only [UScalar.check_bounds]
  rw [dite_eq_left (by simpa using h)]
  rfl

/-- The monadic increment fails with integer overflow when out of range. -/
theorem incr_fail (j : Std.Usize)
    (h : ¬(j.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits)) :
    (j + 1#usize : Result Std.Usize) = fail Error.integerOverflow := by
  show UScalar.add j (1#usize) = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  simp only [UScalar.check_bounds]
  rw [dite_eq_right (by simpa using h)]
  rfl

/-- Length behaviour of loop2: it appends `b[j]`, ..., so the length grows by the
number of elements processed (capped so that we only claim the useful case
`j ≤ b.length`). -/
theorem loop2_length (b : alloc.vec.Vec Std.I64) :
    ∀ (n : ℕ) (result : alloc.vec.Vec Std.I64) (j : Std.Usize),
      b.val.length - j.val = n → ∀ r, j.val ≤ b.val.length →
      get_all_elements_loop2 b result j = ok r →
      r.val.length = result.val.length + (b.val.length - j.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro result j hn r hj h
    rw [get_all_elements_loop2, loop.eq_def] at h
    simp only [get_all_elements_loop2.body] at h
    by_cases hjb : j.val < b.val.length
    · rw [if_pos (show j < b.len from hjb)] at h
      -- inner do-block succeeds
      obtain ⟨i1, hi1⟩ := index_ok b j hjb
      -- after index, push
      rw [hi1] at h
      simp only [Std.pure_bind] at h
      -- case on push success/failure
      by_cases hcond : (decide ((result.val).length + 1 ≤ U32.max) ||
          decide ((result.val).length + 1 ≤ Usize.max)) = true
      · obtain ⟨p, hp⟩ := push_ok result i1 hcond
        rw [hp] at h
        simp only [Std.pure_bind] at h
        -- dichotomy on the monadic increment
        by_cases hbound : j.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits
        · rw [incr_ok j hbound] at h
          simp only [Std.pure_bind] at h
          set j' : Std.Usize := ⟨j.val + 1, hbound⟩ with hj'def
          have hval : j'.val = j.val + 1 := rfl
          have hrec : get_all_elements_loop2 b p j' = ok r := h
          have hj1le : j'.val ≤ b.val.length := by omega
          have hlt : b.val.length - j'.val < n := by omega
          have := ih (b.val.length - j'.val) hlt p j' rfl r hj1le hrec
          have hplen : p.val.length = result.val.length + 1 := push_length hp
          rw [this, hplen]
          omega
        · rw [incr_fail j hbound] at h
          simp at h
      · rw [push_fail result i1 hcond] at h
        simp at h
    · -- j = b.length
      have hje : j.val = b.val.length := le_antisymm hj (Nat.not_lt.mp hjb)
      rw [if_neg (by simpa using hjb)] at h
      simp only [Std.pure_bind] at h
      have hr : result = r := result_ok_inj _ _ h
      rw [← hr, hje]; simp

/-- Length behaviour of loop1: it appends all of `a` from index `i` onwards. -/
theorem loop1_length (a : alloc.vec.Vec Std.I64) :
    ∀ (n : ℕ) (result : alloc.vec.Vec Std.I64) (j : Std.Usize),
      a.val.length - j.val = n → ∀ r, j.val ≤ a.val.length →
      get_all_elements_loop1 a result j = ok r →
      r.val.length = result.val.length + (a.val.length - j.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro result j hn r hj h
    rw [get_all_elements_loop1, loop.eq_def] at h
    simp only [get_all_elements_loop1.body] at h
    by_cases hjb : j.val < a.val.length
    · rw [if_pos (show j < a.len from hjb)] at h
      obtain ⟨i1, hi1⟩ := index_ok a j hjb
      rw [hi1] at h
      simp only [Std.pure_bind] at h
      by_cases hcond : (decide ((result.val).length + 1 ≤ U32.max) ||
          decide ((result.val).length + 1 ≤ Usize.max)) = true
      · obtain ⟨p, hp⟩ := push_ok result i1 hcond
        rw [hp] at h
        simp only [Std.pure_bind] at h
        by_cases hbound : j.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits
        · rw [incr_ok j hbound] at h
          simp only [Std.pure_bind] at h
          set j' : Std.Usize := ⟨j.val + 1, hbound⟩ with hj'def
          have hval : j'.val = j.val + 1 := rfl
          have hrec : get_all_elements_loop1 a p j' = ok r := h
          have hj1le : j'.val ≤ a.val.length := by omega
          have hlt : a.val.length - j'.val < n := by omega
          have := ih (a.val.length - j'.val) hlt p j' rfl r hj1le hrec
          have hplen : p.val.length = result.val.length + 1 := push_length hp
          rw [this, hplen]
          omega
        · rw [incr_fail j hbound] at h
          simp at h
      · rw [push_fail result i1 hcond] at h
        simp at h
    · have hje : j.val = a.val.length := le_antisymm hj (Nat.not_lt.mp hjb)
      rw [if_neg (by simpa using hjb)] at h
      simp only [Std.pure_bind] at h
      have hr : result = r := result_ok_inj _ _ h
      rw [← hr, hje]; simp

/-- Length behaviour of loop0: it pushes one element per index of `a` and `b`
it processes, so the result grows by the number of indices consumed. -/
theorem loop0_length (a b : alloc.vec.Vec Std.I64) :
    ∀ (n : ℕ) (result : alloc.vec.Vec Std.I64) (i j : Std.Usize),
      i.val ≤ a.val.length → j.val ≤ b.val.length →
      (a.val.length - i.val) + (b.val.length - j.val) = n →
      ∀ (r : alloc.vec.Vec Std.I64) (i' j' : Std.Usize),
        get_all_elements_loop0 a b result i j = ok (r, i', j') →
        r.val.length = result.val.length + (i'.val - i.val) + (j'.val - j.val) ∧
          i.val ≤ i'.val ∧ j.val ≤ j'.val ∧
            i'.val ≤ a.val.length ∧ j'.val ≤ b.val.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro result i j hi hj hn r i' j' h
    rw [get_all_elements_loop0, loop.eq_def] at h
    simp only [get_all_elements_loop0.body] at h
    by_cases hia : i.val < a.val.length
    · rw [if_pos (show i < a.len from hia)] at h
      by_cases hjb : j.val < b.val.length
      · rw [if_pos (show j < b.len from hjb)] at h
        obtain ⟨i3, hi3⟩ := index_ok a i hia
        obtain ⟨i4, hi4⟩ := index_ok b j hjb
        rw [hi3, hi4] at h
        simp only [Std.pure_bind] at h
        by_cases hcmp : i3 ≤ i4
        · rw [if_pos hcmp] at h
          by_cases hcond : (decide ((result.val).length + 1 ≤ U32.max) ||
              decide ((result.val).length + 1 ≤ Usize.max)) = true
          · obtain ⟨p, hp⟩ := push_ok result i3 hcond
            rw [hp] at h
            simp only [Std.pure_bind] at h
            by_cases hbound : i.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits
            · rw [incr_ok i hbound] at h
              simp only [Std.pure_bind] at h
              set i'' : Std.Usize := ⟨i.val + 1, hbound⟩ with hi''def
              have hi''val : i''.val = i.val + 1 := rfl
              have hrec : get_all_elements_loop0 a b p i'' j = ok (r, i', j') := h
              have hlt : (a.val.length - i''.val) + (b.val.length - j.val) < n := by omega
              have hi''le : i''.val ≤ a.val.length := by omega
              have hjle : j.val ≤ b.val.length := hj
              have := ih ((a.val.length - i''.val) + (b.val.length - j.val)) hlt p i'' j
                hi''le hjle rfl r i' j' hrec
              obtain ⟨hlen, hi', hj', hi'', hj''⟩ := this
              have hplen : p.val.length = result.val.length + 1 := push_length hp
              refine ⟨?_, ?_, hj', hi'', hj''⟩
              · rw [hlen, hplen]; omega
              · omega
            · rw [incr_fail i hbound] at h
              simp at h
          · rw [push_fail result i3 hcond] at h
            simp at h
        · rw [if_neg hcmp] at h
          by_cases hcond : (decide ((result.val).length + 1 ≤ U32.max) ||
              decide ((result.val).length + 1 ≤ Usize.max)) = true
          · obtain ⟨p, hp⟩ := push_ok result i4 hcond
            rw [hp] at h
            simp only [Std.pure_bind] at h
            by_cases hbound : j.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits
            · rw [incr_ok j hbound] at h
              simp only [Std.pure_bind] at h
              set j'' : Std.Usize := ⟨j.val + 1, hbound⟩ with hj''def
              have hj''val : j''.val = j.val + 1 := rfl
              have hrec : get_all_elements_loop0 a b p i j'' = ok (r, i', j') := h
              have hlt : (a.val.length - i.val) + (b.val.length - j''.val) < n := by omega
              have hile : i.val ≤ a.val.length := hi
              have hj''le : j''.val ≤ b.val.length := by omega
              have := ih ((a.val.length - i.val) + (b.val.length - j''.val)) hlt p i j''
                hile hj''le rfl r i' j' hrec
              obtain ⟨hlen, hi', hj', hi'', hj''⟩ := this
              have hplen : p.val.length = result.val.length + 1 := push_length hp
              refine ⟨?_, hi', ?_, hi'', hj''⟩
              · rw [hlen, hplen]; omega
              · omega
            · rw [incr_fail j hbound] at h
              simp at h
          · rw [push_fail result i4 hcond] at h
            simp at h
      · -- j ≥ b.length, done
        rw [if_neg (by simpa using hjb)] at h
        simp only [Std.pure_bind] at h
        have key : ((result, i, j) : (alloc.vec.Vec Std.I64) × Std.Usize × Std.Usize)
            = (r, i', j') := result_ok_inj _ _ h
        obtain ⟨hr, hj⟩ := Prod.mk.injEq .. |>.mp key
        obtain ⟨hr2, hj2⟩ := Prod.mk.injEq .. |>.mp hj
        subst hr; subst hr2; subst hj2
        refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · -- i ≥ a.length, done
      rw [if_neg (by simpa using hia)] at h
      simp only [Std.pure_bind] at h
      have key : ((result, i, j) : (alloc.vec.Vec Std.I64) × Std.Usize × Std.Usize)
          = (r, i', j') := result_ok_inj _ _ h
      obtain ⟨hr, hj⟩ := Prod.mk.injEq .. |>.mp key
      obtain ⟨hr2, hj2⟩ := Prod.mk.injEq .. |>.mp hj
      subst hr; subst hr2; subst hj2
      refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Number of nodes in a tree (mirrors `AegisSpec.GetAllElements.size`). -/
def nodeCount : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ left right => nodeCount left + nodeCount right + 1

/-- If a bind yields `ok`, the first action must have succeeded. -/
theorem bind_ok {α β : Type} (e : Result α) (f : α → Result β) (r : β)
    (h : (e >>= f) = ok r) : ∃ a, e = ok a := by
  cases e with
  | ret a => exact ⟨a, rfl⟩
  | vis e => simp at h
  | div => simp at h

/-- Length behaviour of `inorder`: it appends every node value, so the length
grows by the number of nodes. -/
theorem inorder_length :
    ∀ (t : Tree) (n : ℕ) (out : alloc.vec.Vec Std.I64),
      nodeCount t = n → ∀ r, inorder t out = ok r →
      r.val.length = out.val.length + nodeCount t := by
  intro t
  induction t with
  | Null =>
    intro n out hn r h
    simp only [inorder] at h
    have hr : out = r := result_ok_inj _ _ h
    subst hr
    simp [nodeCount]
  | Node v left right ih_left ih_right =>
    intro n out hn r h
    rw [show nodeCount (Tree.Node v left right)
        = nodeCount left + nodeCount right + 1 from rfl] at hn
    simp only [inorder] at h
    -- first bind: inorder left out
    obtain ⟨o, ho⟩ := bind_ok _ _ _ h
    have hlen_left : o.val.length = out.val.length + nodeCount left :=
      ih_left (nodeCount left) out rfl o ho
    rw [ho] at h
    simp only [Std.pure_bind] at h
    -- second bind: push o v
    obtain ⟨p, hp⟩ := bind_ok _ _ _ h
    rw [hp] at h
    simp only [Std.pure_bind] at h
    -- now: inorder right p = ok r
    have hlen := ih_right (nodeCount right) p rfl r h
    have hplen : p.val.length = o.val.length + 1 := push_length hp
    refine ?_
    rw [hlen, hplen, hlen_left]
    simp only [nodeCount]
    omega

end Aegis.GetAllElements.Length

end -- Aegis.GetAllElementsLength

namespace AegisSpec.GetAllElements
open Aegis.GetAllElements

  /-- Whenever get_all_elements(root1, root2) returns a result r, len(r) = size(root1) + size(root2), where size(T) is the number of Node constructors in T.
    Preconditions: root1 and root2 are binary search trees (for every node with value v, all values in its left subtree are <= v and all values in its right subtree are >= v); each tree contains between 0 and 5000 nodes; and every node value v satisfies -100000 <= v <= 100000. -/
  theorem spec_3 (root1 root2 : Tree)
      (hbst1 : isBST root1) (hbst2 : isBST root2)
      (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
      (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2) :
      ∀ r, get_all_elements root1 root2 = ok r →
        r.val.length = size root1 + size root2 := by
    intro r h
    have hnc : ∀ t : Tree, Length.nodeCount t = size t := by
      intro t; induction t with
      | Null => rfl
      | Node v l r ihl ihr => simp only [Length.nodeCount, size]; omega
    unfold get_all_elements at h
    -- first bind: inorder root1
    obtain ⟨a, ha⟩ := Length.bind_ok _ _ _ h
    rw [ha] at h
    simp only [Std.pure_bind] at h
    -- second bind: inorder root2
    obtain ⟨b, hb⟩ := Length.bind_ok _ _ _ h
    rw [hb] at h
    simp only [Std.pure_bind] at h
    -- lengths of a, b
    have hlen_a : a.val.length = size root1 := by
      have := Length.inorder_length root1 (size root1) (alloc.vec.Vec.new Std.I64)
        (hnc root1) a ha
      have hnew : (alloc.vec.Vec.new Std.I64).val.length = 0 := rfl
      rw [hnew] at this
      have := hnc root1
      omega
    have hlen_b : b.val.length = size root2 := by
      have := Length.inorder_length root2 (size root2) (alloc.vec.Vec.new Std.I64)
        (hnc root2) b hb
      have hnew : (alloc.vec.Vec.new Std.I64).val.length = 0 := rfl
      rw [hnew] at this
      have := hnc root2
      omega
    -- loop0
    obtain ⟨triple, htriple⟩ := Length.bind_ok _ _ _ h
    obtain ⟨result, i, j⟩ := triple
    have hi0 : (0#usize).val ≤ a.val.length := by simp
    have hj0 : (0#usize).val ≤ b.val.length := by simp
    have hmeas : (a.val.length - (0#usize).val) + (b.val.length - (0#usize).val)
        = a.val.length + b.val.length := by simp
    obtain ⟨hres_len, hi_le, hj_le, hi'_le, hj'_le⟩ :=
      Length.loop0_length a b (a.val.length + b.val.length)
        (alloc.vec.Vec.new Std.I64) (0#usize) (0#usize) hi0 hj0 hmeas
        result i j htriple
    -- body after loop0
    have hbody : (do
        let result1 ← get_all_elements_loop1 a result i
        get_all_elements_loop2 b result1 j) = ok r := by
      rw [htriple] at h
      simp only [Std.pure_bind] at h
      exact h
    -- loop1
    obtain ⟨result1, hloop1⟩ := Length.bind_ok _ _ _ hbody
    have hlen1 := Length.loop1_length a (a.val.length - i.val) result i
      (by omega) result1 hi'_le hloop1
    -- loop2
    rw [hloop1] at hbody
    simp only [Std.pure_bind] at hbody
    have hlen2 := Length.loop2_length b (b.val.length - j.val) result1 j
      (by omega) r hj'_le hbody
    -- combine lengths
    have hnew : (alloc.vec.Vec.new Std.I64).val.length = 0 := rfl
    rw [hnew] at hres_len
    omega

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

  /-- Whenever get_all_elements(root1, root2) returns a result r, for every i with 0 <= i < len(r), there exists a node in root1 or in root2 whose value is r[i].
    Preconditions: root1 and root2 are binary search trees (for every node with value v, all values in its left subtree are <= v and all values in its right subtree are >= v); each tree contains between 0 and 5000 nodes; and every node value v satisfies -100000 <= v <= 100000. -/
  theorem spec_13 (root1 root2 : Tree)
      (hbst1 : isBST root1) (hbst2 : isBST root2)
      (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
      (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2) :
      ∀ r, get_all_elements root1 root2 = ok r →
        ∀ i (hi : i < r.val.length),
          (r.val[i]).val ∈ nodeValues root1 ++ nodeValues root2 := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (root1 root2 : Tree)
        (hbst1 : isBST root1) (hbst2 : isBST root2)
        (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
        (hrange1 : valuesInRange root1) (hrange2 : valuesInRange root2), ∀ r, get_all_elements root1 root2 = ok r →
          ∀ i (hi : i < r.val.length),
            (r.val[i]).val ∈ nodeValues root1 ++ nodeValues root2) := by
    sorry

  end AegisSpec.GetAllElements
