import Aegis.LevelOrder.Code.Funs

/-
Proof of `spec_7` (binary-tree-level-order-traversal).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.LevelOrder.Code.Helpers

/-!
Helper lemmas for the level-order traversal specification.
-/

namespace Aegis.LevelOrder

open Aeneas.Std

/-- The loop equation for `collect_levels_loop0`. -/
theorem collect_levels_loop0_eq
    (left_levels right_levels result : Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.I64))
    (depth : Aeneas.Std.Usize) :
    collect_levels_loop0 left_levels right_levels result depth =
      (do let r ← collect_levels_loop0.body left_levels right_levels result depth
          match r with
          | Aeneas.Std.ControlFlow.cont (result1, depth1) =>
              collect_levels_loop0 left_levels right_levels result1 depth1
          | Aeneas.Std.ControlFlow.done x => Aeneas.Std.Result.ok x) := by
  rw [collect_levels_loop0.eq_1, Aeneas.Std.loop.eq_1]
  congr 1
  funext r
  rcases r with (x | x)
  · exact collect_levels_loop0.eq_1 _ _ _ _
  · rfl

/-- A successful `push` reveals its underlying vector. -/
theorem push_eq_ok_of
    (res : Aeneas.Std.alloc.vec.Vec Aeneas.Std.I64) (row : Aeneas.Std.I64)
    {res1 : Aeneas.Std.alloc.vec.Vec Aeneas.Std.I64}
    (h : res.push row = Aeneas.Std.Result.ok res1) :
    res1.val = res.val.concat row := by
  unfold Aeneas.Std.alloc.vec.Vec.push at h
  by_cases hb : (decide (((res).val.length : ℕ) + 1 ≤ Aeneas.Std.U32.max) ||
      decide (((res).val.length : ℕ) + 1 ≤ Aeneas.Std.Usize.max)) = true
  · rw [dif_pos hb] at h
    simp only [Aeneas.Std.Result.ok.injEq] at h
    rw [← h, Aeneas.Std.alloc.vec.Vec.from_val]
  · rw [dif_neg hb] at h
    exact absurd h (by simp)

/-- Generic: a successful `push` reveals its underlying vector (any element type). -/
theorem push_eq_ok_of' {α : Type} (res : Aeneas.Std.alloc.vec.Vec α) (row : α)
    {res1 : Aeneas.Std.alloc.vec.Vec α}
    (h : res.push row = Aeneas.Std.Result.ok res1) :
    res1.val = res.val.concat row := by
  unfold Aeneas.Std.alloc.vec.Vec.push at h
  by_cases hb : (decide (((res).val.length : ℕ) + 1 ≤ Aeneas.Std.U32.max) ||
      decide (((res).val.length : ℕ) + 1 ≤ Aeneas.Std.Usize.max)) = true
  · rw [dif_pos hb] at h
    simp only [Aeneas.Std.Result.ok.injEq] at h
    rw [← h, Aeneas.Std.alloc.vec.Vec.from_val]
  · rw [dif_neg hb] at h
    exact absurd h (by simp)

/-- Length after a successful push. -/
theorem push_length_of
    (res : Aeneas.Std.alloc.vec.Vec Aeneas.Std.I64) (row : Aeneas.Std.I64)
    {res1 : Aeneas.Std.alloc.vec.Vec Aeneas.Std.I64}
    (h : res.push row = Aeneas.Std.Result.ok res1) :
    res1.val.length = res.val.length + 1 := by
  rw [push_eq_ok_of res row h]
  exact List.length_concat

/-- Index 0 is preserved by a successful push on a nonempty vector. -/
theorem push_index0_of
    (res : Aeneas.Std.alloc.vec.Vec Aeneas.Std.I64) (row : Aeneas.Std.I64)
    {res1 : Aeneas.Std.alloc.vec.Vec Aeneas.Std.I64}
    (h : res.push row = Aeneas.Std.Result.ok res1)
    (hpos : 1 ≤ res.val.length) :
    res1.val[0]? = res.val[0]? := by
  rw [push_eq_ok_of res row h]
  have h0 : 0 < res.val.length := hpos
  rw [List.concat_eq_append]
  exact List.getElem?_append_left h0

/-- A push inside a successful body makes the vector longer. -/
theorem push_length_ge
    (res : Aeneas.Std.alloc.vec.Vec Aeneas.Std.I64) (row : Aeneas.Std.I64)
    {res1 : Aeneas.Std.alloc.vec.Vec Aeneas.Std.I64}
    (h : res.push row = Aeneas.Std.Result.ok res1) :
    res.val.length ≤ res1.val.length := by
  rw [push_length_of res row h]; omega

/-- Generic: length after a successful push (any element type). -/
theorem push_length_of' {α : Type} (res : Aeneas.Std.alloc.vec.Vec α) (row : α)
    {res1 : Aeneas.Std.alloc.vec.Vec α}
    (h : res.push row = Aeneas.Std.Result.ok res1) :
    res1.val.length = res.val.length + 1 := by
  unfold Aeneas.Std.alloc.vec.Vec.push at h
  by_cases hb : (decide (((res).val.length : ℕ) + 1 ≤ Aeneas.Std.U32.max) ||
      decide (((res).val.length : ℕ) + 1 ≤ Aeneas.Std.Usize.max)) = true
  · rw [dif_pos hb] at h
    simp only [Aeneas.Std.Result.ok.injEq] at h
    rw [← h, Aeneas.Std.alloc.vec.Vec.from_val]; exact List.length_concat
  · rw [dif_neg hb] at h
    exact absurd h (by simp)

/-- Generic: index 0 preserved by a successful push on a nonempty vector. -/
theorem push_index0_of' {α : Type} (res : Aeneas.Std.alloc.vec.Vec α) (row : α)
    {res1 : Aeneas.Std.alloc.vec.Vec α}
    (h : res.push row = Aeneas.Std.Result.ok res1)
    (hpos : 1 ≤ res.val.length) :
    res1.val[0]? = res.val[0]? := by
  have heq : res1.val = res.val.concat row := by
    unfold Aeneas.Std.alloc.vec.Vec.push at h
    by_cases hb : (decide (((res).val.length : ℕ) + 1 ≤ Aeneas.Std.U32.max) ||
        decide (((res).val.length : ℕ) + 1 ≤ Aeneas.Std.Usize.max)) = true
    · rw [dif_pos hb] at h
      simp only [Aeneas.Std.Result.ok.injEq] at h
      rw [← h, Aeneas.Std.alloc.vec.Vec.from_val]
    · rw [dif_neg hb] at h
      exact absurd h (by simp)
  rw [heq]
  have h0 : 0 < res.val.length := hpos
  rw [List.concat_eq_append]
  exact List.getElem?_append_left h0

/-- From a successful bind, extract the inner result. -/
theorem exists_of_bind_ok {α β : Type} (e : Aeneas.Std.Result α) (g : α → Aeneas.Std.Result β)
    (c : β) (h : (e >>= g) = Aeneas.Std.Result.ok c) :
    ∃ b, e = Aeneas.Std.Result.ok b ∧ g b = Aeneas.Std.Result.ok c := by
  cases e with
  | ret b => rw [bind_tc_ok] at h; exact ⟨b, rfl, h⟩
  | div => exact absurd h (by simp)
  | vis h => exact absurd h (by simp)

/-- A successful `tryMk` on a `UScalar` reveals its underlying natural value. -/
theorem tryMk_ok_val {x : ℕ} {v : Aeneas.Std.Usize}
    (h : Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize x = Aeneas.Std.Result.ok v) :
    (v : ℕ) = x := by
  unfold Aeneas.Std.UScalar.tryMk at h
  unfold Aeneas.Std.UScalar.tryMkOpt at h
  by_cases hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize x = true
  · rw [dif_pos hb] at h
    change Aeneas.Std.Result.ok (Aeneas.Std.UScalar.ofNatCore x _) = Aeneas.Std.Result.ok v at h
    rw [Aeneas.Std.Result.ok.injEq] at h
    rw [← h]; rfl
  · rw [dif_neg hb] at h
    exact absurd h (by simp)

/-- The `depth + 1` step in the body is a monadic add that, on success, yields `depth + 1`. -/
theorem depth_add_one_val (depth : Aeneas.Std.Usize)
    {depth1 : Aeneas.Std.Usize}
    (h : (depth + 1#usize : Aeneas.Std.Result Aeneas.Std.Usize) = Aeneas.Std.Result.ok depth1) :
    (depth1 : Nat) = (depth : Nat) + 1 := by
  have hval : (depth + 1#usize : Aeneas.Std.Result Aeneas.Std.Usize)
      = Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize ((depth : Nat) + 1) := rfl
  rw [hval] at h
  exact tryMk_ok_val h

/-- The main invariant for `collect_levels_loop0`: the result is at least as long
    as the input and its first row is preserved. -/
theorem collect_levels_loop0_spec
    (L R : Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.I64)) :
    ∀ (m : Nat) (res : Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.I64))
      (depth : Aeneas.Std.Usize),
      max L.val.length R.val.length - (depth : Nat) ≤ m →
      1 ≤ res.val.length →
      ∀ res', collect_levels_loop0 L R res depth = Aeneas.Std.Result.ok res' →
        res'.val.length ≥ res.val.length ∧ res'.val[0]? = res.val[0]? := by
  intro m
  induction m with
  | zero =>
    intro res depth hm hpos res' hloop
    -- measure zero means depth ≥ max ≥ both lengths, so loop terminates immediately
    rw [collect_levels_loop0_eq] at hloop
    have hmax : max L.val.length R.val.length ≤ (depth : Nat) := by omega
    have hL : ¬ (depth < Aeneas.Std.alloc.vec.Vec.len L) := by
      have h := le_max_left L.val.length R.val.length
      have : (L.val.length : Nat) ≤ (depth : Nat) := le_trans h hmax
      intro hc; exact absurd hc (by exact_mod_cast Nat.not_lt.mpr this)
    have hR : ¬ (depth < Aeneas.Std.alloc.vec.Vec.len R) := by
      have h := le_max_right L.val.length R.val.length
      have : (R.val.length : Nat) ≤ (depth : Nat) := le_trans h hmax
      intro hc; exact absurd hc (by exact_mod_cast Nat.not_lt.mpr this)
    have hbody : collect_levels_loop0.body L R res depth
        = Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.done res) := by
      unfold collect_levels_loop0.body
      simp only [hL, hR, if_false]
    rw [hbody] at hloop
    simp only [bind_ok] at hloop
    -- hloop : ok res = ok res'
    have : res = res' := by
      have := hloop
      exact (Aeneas.Std.Result.ok.injEq .. ▸ this)
    subst this
    exact ⟨le_of_eq rfl, rfl⟩
  | succ m ih =>
    intro res depth hm hpos res' hloop
    rw [collect_levels_loop0_eq] at hloop
    -- The recursive step: from a cont branch with a successful push.
    have recurse : ∀ (rowX : Aeneas.Std.alloc.vec.Vec Aeneas.Std.I64)
        (res1 : Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.I64))
        (newDepth : Aeneas.Std.Usize)
        (hpush : res.push rowX = Aeneas.Std.Result.ok res1)
        (hval : (newDepth : Nat) = (depth : Nat) + 1)
        (hlt : (depth : Nat) < max L.val.length R.val.length)
        (hrec : collect_levels_loop0 L R res1 newDepth = Aeneas.Std.Result.ok res'),
        res'.val.length ≥ res.val.length ∧ res'.val[0]? = res.val[0]? := by
      intro rowX res1 newDepth hpush hval hlt hrec
      have hmeasure : max L.val.length R.val.length - (newDepth : Nat) ≤ m := by omega
      have hpos1 : 1 ≤ res1.val.length := by
        have := push_length_of' res rowX hpush
        omega
      have hih := ih res1 newDepth hmeasure hpos1 res' hrec
      have hlen : res1.val.length = res.val.length + 1 := push_length_of' res rowX hpush
      have hidx : res1.val[0]? = res.val[0]? := push_index0_of' res rowX hpush hpos
      constructor
      · omega
      · rw [← hidx]; exact hih.2
    -- helper: a cont branch forces depth < max
    have depth_lt_max_of : (depth < Aeneas.Std.alloc.vec.Vec.len L) ∨
        (depth < Aeneas.Std.alloc.vec.Vec.len R) →
        (depth : Nat) < max L.val.length R.val.length := by
      intro h
      rcases h with h | h
      · have : (L.val.length : Nat) ≤ max L.val.length R.val.length := le_max_left _ _
        have hc : (depth : Nat) < (L.val.length : Nat) := by exact_mod_cast h
        omega
      · have : (R.val.length : Nat) ≤ max L.val.length R.val.length := le_max_right _ _
        have hc : (depth : Nat) < (R.val.length : Nat) := by exact_mod_cast h
        omega
    by_cases hL : depth < Aeneas.Std.alloc.vec.Vec.len L
    · -- depth < len L
      by_cases hR : depth < Aeneas.Std.alloc.vec.Vec.len R
      · -- B1: loop0_loop0 L, loop0_loop1 R, push, cont
        unfold collect_levels_loop0.body at hloop
        simp only [hL, hR, if_true] at hloop
        obtain ⟨v1, hinner, hmf⟩ := exists_of_bind_ok _ _ _ hloop
        obtain ⟨r0, e0, t1⟩ := exists_of_bind_ok _ _ _ hinner
        obtain ⟨r1, e1, t2⟩ := exists_of_bind_ok _ _ _ t1
        obtain ⟨pushVal, ePush, t3⟩ := exists_of_bind_ok _ _ _ t2
        obtain ⟨depthVal, hdepthB, t4⟩ := exists_of_bind_ok _ _ _ t3
        have hv1 : v1 = Aeneas.Std.ControlFlow.cont (pushVal, depthVal) :=
          (Aeneas.Std.Result.ok.injEq .. ▸ t4).symm
        rw [hv1] at hmf
        have hdepth : (depthVal : Nat) = (depth : Nat) + 1 := depth_add_one_val _ hdepthB
        exact recurse r1 pushVal depthVal ePush hdepth (depth_lt_max_of (Or.inl hL)) hmf
      · -- B2: loop0_loop0 L, push (row r0), cont
        unfold collect_levels_loop0.body at hloop
        simp only [hL, hR, if_true, if_false] at hloop
        obtain ⟨v1, hinner, hmf⟩ := exists_of_bind_ok _ _ _ hloop
        obtain ⟨r0, e0, t1⟩ := exists_of_bind_ok _ _ _ hinner
        obtain ⟨pushVal, ePush, t3⟩ := exists_of_bind_ok _ _ _ t1
        obtain ⟨depthVal, hdepthB, t4⟩ := exists_of_bind_ok _ _ _ t3
        have hv1 : v1 = Aeneas.Std.ControlFlow.cont (pushVal, depthVal) :=
          (Aeneas.Std.Result.ok.injEq .. ▸ t4).symm
        rw [hv1] at hmf
        have hdepth : (depthVal : Nat) = (depth : Nat) + 1 := depth_add_one_val _ hdepthB
        exact recurse r0 pushVal depthVal ePush hdepth (depth_lt_max_of (Or.inl hL)) hmf
    · -- depth ≥ len L
      by_cases hR : depth < Aeneas.Std.alloc.vec.Vec.len R
      · -- B3: loop0_loop5 R, push, cont
        unfold collect_levels_loop0.body at hloop
        simp only [hL, hR, if_true, if_false] at hloop
        obtain ⟨v1, hinner, hmf⟩ := exists_of_bind_ok _ _ _ hloop
        obtain ⟨r0, e0, t1⟩ := exists_of_bind_ok _ _ _ hinner
        obtain ⟨pushVal, ePush, t3⟩ := exists_of_bind_ok _ _ _ t1
        obtain ⟨depthVal, hdepthB, t4⟩ := exists_of_bind_ok _ _ _ t3
        have hv1 : v1 = Aeneas.Std.ControlFlow.cont (pushVal, depthVal) :=
          (Aeneas.Std.Result.ok.injEq .. ▸ t4).symm
        rw [hv1] at hmf
        have hdepth : (depthVal : Nat) = (depth : Nat) + 1 := depth_add_one_val _ hdepthB
        exact recurse r0 pushVal depthVal ePush hdepth (depth_lt_max_of (Or.inr hR)) hmf
      · -- B4: both depths too large → done branch, result unchanged
        have hbody : collect_levels_loop0.body L R res depth
            = Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.done res) := by
          unfold collect_levels_loop0.body
          simp only [hL, hR, if_false]
        rw [hbody] at hloop
        simp only [bind_ok] at hloop
        have hres : res = res' := Aeneas.Std.Result.ok.injEq ▸ hloop
        rw [hres]
        exact ⟨le_of_eq rfl, rfl⟩

end Aegis.LevelOrder

end -- Aegis.LevelOrder.Code.Helpers

/-!
# Specifications of `Aegis.LevelOrder.level_order`

LeetCode problem `binary-tree-level-order-traversal`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
  open Aegis.LevelOrder

  namespace AegisSpec.LevelOrder

  abbrev Levels := alloc.vec.Vec (alloc.vec.Vec Std.I64)

  def H : Tree → Nat
    | .Null => 0
    | .Node _ l r => 1 + max (H l) (H r)

  def N : Tree → Nat
    | .Null => 0
    | .Node _ l r => 1 + N l + N r

  def L : Tree → Nat → List Int
    | .Null, _ => []
    | .Node v _ _, 0 => [v.val]
    | .Node _ l r, (k + 1) => L l k ++ L r k

  def ValuesInRange : Tree → Prop
    | .Null => True
    | .Node v l r => -1000 ≤ v.val ∧ v.val ≤ 1000 ∧ ValuesInRange l ∧ ValuesInRange r

  def nodesAtDepth : Tree → Nat → List Tree
    | .Null, _ => []
    | t@(.Node _ _ _), 0 => [t]
    | .Node _ l r, (k + 1) => nodesAtDepth l k ++ nodesAtDepth r k

  def nodeVal? : Tree → Option Int
    | .Null => none
    | .Node v _ _ => some v.val

  def leftChildVal? : Tree → Option Int
    | .Null => none
    | .Node _ l _ => match l with
      | .Null => none
      | .Node v _ _ => some v.val

  def rightChildVal? : Tree → Option Int
    | .Null => none
    | .Node _ _ r => match r with
      | .Null => none
      | .Node v _ _ => some v.val

  def rowVals (res : Levels) (k : Nat) : List Int :=
    (res.val[k]?.map (fun row => row.val.map IScalar.val)).getD []

  def totalEntries (res : Levels) : Nat :=
    (res.val.map (fun row => row.val.length)).sum

  inductive Dir where
    | L
    | R
    deriving DecidableEq

  def pathLt : List Dir → List Dir → Bool
    | [], [] => false
    | [], _ :: _ => true
    | _ :: _, [] => false
    | a :: ta, b :: tb =>
      match a, b with
      | .L, .L => pathLt ta tb
      | .L, .R => true
      | .R, .L => false
      | .R, .R => pathLt ta tb

  def nodePathsAtDepth : Tree → Nat → List (List Dir × Int)
    | .Null, _ => []
    | .Node v _ _, 0 => [([], v.val)]
    | .Node _ l r, (k + 1) =>
      (nodePathsAtDepth l k).map (fun p => (Dir.L :: p.1, p.2)) ++
        (nodePathsAtDepth r k).map (fun p => (Dir.R :: p.1, p.2))

  def levelByPaths (t : Tree) (k : Nat) : List Int :=
    ((nodePathsAtDepth t k).mergeSort (fun p q => pathLt p.1 q.1)).map (fun p => p.2)

  /-- The function returns a result res and: (1) len(res) = H(root), where H(Null) = 0 and H(Node(_, l, rt)) = 1 + max(H(l), H(rt)); (2) for every k with 0 <= k < len(res), res[k] = L(root, k), where L(Null, k) = [] for every k >= 0, L(Node(v, l, rt), 0) = [v], and L(Node(v, l, rt), k+1) = L(l, k) ++ L(rt, k) for every k >= 0, with ++ denoting list concatenation. Thus res is exactly the level-order traversal: levels from top to bottom, and each level from left to right.
    Preconditions: root is a Tree with at most 2000 nodes, and every node value v of root satisfies -1000 <= v <= 1000. -/
  theorem spec_1 (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root) :
      ∃ res : Levels,
        level_order root = ok res ∧
          res.val.length = H root ∧
            ∀ k (hk : k < res.val.length), (res.val[k]).val.map IScalar.val = L root k := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root), ∃ res : Levels,
          level_order root = ok res ∧
            res.val.length = H root ∧
              ∀ k (hk : k < res.val.length), (res.val[k]).val.map IScalar.val = L root k) := by
    sorry

  /-- The function returns a result r (it does not fail) for every root satisfying the preconditions.
    Preconditions: root is a Tree with at most 2000 nodes, and every node value v of root satisfies -1000 <= v <= 1000. -/
  theorem spec_2 (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root) :
      ∃ r : Levels, level_order root = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root), ∃ r : Levels, level_order root = ok r) := by
    sorry

  /-- Whenever the function returns a result r, every inner list is non-empty: for every k with 0 <= k < len(r), len(r[k]) >= 1.
    Preconditions: root is a Tree with at most 2000 nodes, and every node value v of root satisfies -1000 <= v <= 1000. -/
  theorem spec_3 (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
      (r : Levels) (hres : level_order root = ok r) :
      ∀ k (hk : k < r.val.length), 1 ≤ (r.val[k]).val.length := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
        (r : Levels) (hres : level_order root = ok r), ∀ k (hk : k < r.val.length), 1 ≤ (r.val[k]).val.length) := by
    sorry

  /-- Whenever the function returns a result res, the total number of entries in all inner lists equals the number of nodes of root: sum over k from 0 to len(res)-1 of len(res[k]) = N(root), where N(Null) = 0 and N(Node(_, l, rt)) = 1 + N(l) + N(rt).
    Preconditions: root is a Tree with at most 2000 nodes, and every node value v of root satisfies -1000 <= v <= 1000. -/
  theorem spec_4 (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
      (res : Levels) (hres : level_order root = ok res) :
      totalEntries res = N root := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
        (res : Levels) (hres : level_order root = ok res), totalEntries res = N root) := by
    sorry

  /-- Whenever the function returns a result r, for every k with 0 <= k < len(r), len(r[k]) <= 2^k.
    Preconditions: root is a Tree with at most 2000 nodes, and every node value v of root satisfies -1000 <= v <= 1000. -/
  theorem spec_5 (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
      (r : Levels) (hres : level_order root = ok r) :
      ∀ k (hk : k < r.val.length), (r.val[k]).val.length ≤ 2 ^ k := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
        (r : Levels) (hres : level_order root = ok r), ∀ k (hk : k < r.val.length), (r.val[k]).val.length ≤ 2 ^ k) := by
    sorry

  /-- Whenever the function returns a result res, len(res) <= N(root), where N(Null) = 0 and N(Node(_, l, rt)) = 1 + N(l) + N(rt). In particular, under the precondition len(res) <= 2000.
    Preconditions: root is a Tree with at most 2000 nodes, and every node value v of root satisfies -1000 <= v <= 1000. -/
  theorem spec_6 (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
      (res : Levels) (hres : level_order root = ok res) :
      res.val.length ≤ N root ∧ res.val.length ≤ 2000 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
        (res : Levels) (hres : level_order root = ok res), res.val.length ≤ N root ∧ res.val.length ≤ 2000) := by
    sorry

  /-- Whenever the function returns a result res, len(res) > 0, len(res[0]) = 1, and res[0][0] = v.
    Preconditions: root = Node(v, l, rt) for some integer v and subtrees l and rt, with at most 2000 total nodes and every node value between -1000 and 1000 inclusive. -/
  theorem spec_7 (v : Std.I64) (l rt : Tree) (hnodes : N (.Node v l rt) ≤ 2000)
      (hvalues : ValuesInRange (.Node v l rt)) (res : Levels)
      (hres : level_order (.Node v l rt) = ok res) :
      0 < res.val.length ∧ (rowVals res 0).length = 1 ∧ (rowVals res 0).head? = some v.val := by
    -- Unfold the definition of level_order on a node.
    have hlo : level_order (.Node v l rt) =
        (do let left_levels ← collect_levels l
            let right_levels ← collect_levels rt
            let root_level ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.I64) v
            let result ← alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.I64)) root_level
            collect_levels_loop0 left_levels right_levels result 0#usize) := by
      unfold level_order
      show collect_levels (.Node v l rt) = _
      simp only [collect_levels]
    rw [hlo] at hres
    -- Peel the bind chain to reach the loop0 call with the root row [[v]].
    obtain ⟨L, hL, t1⟩ := exists_of_bind_ok _ _ _ hres
    obtain ⟨R, hR, t2⟩ := exists_of_bind_ok _ _ _ t1
    obtain ⟨rootLevel, hroot, t3⟩ := exists_of_bind_ok _ _ _ t2
    obtain ⟨result0, hres0, hloop0⟩ := exists_of_bind_ok _ _ _ t3
    -- result0 is the root row [[v]].
    have hrootVal : rootLevel.val = [v] := by
      have := Aegis.LevelOrder.push_eq_ok_of (alloc.vec.Vec.new Std.I64) v hroot
      simpa using this
    have hres0Val : result0.val = [rootLevel] := by
      have := Aegis.LevelOrder.push_eq_ok_of'
        (alloc.vec.Vec.new (alloc.vec.Vec Std.I64)) rootLevel hres0
      simpa using this
    -- Apply the loop invariant.
    have hspec := Aegis.LevelOrder.collect_levels_loop0_spec L R
      (max L.val.length R.val.length) result0 0#usize (by simp) (by
        rw [hres0Val]; rfl) res hloop0
    obtain ⟨hlen, hidx⟩ := hspec
    -- length positivity
    have hpos : 0 < res.val.length := by
      have : 1 ≤ result0.val.length := by rw [hres0Val]; rfl
      omega
    refine ⟨hpos, ?_, ?_⟩
    · -- rowVals res 0 has length 1
      have h0 : res.val[0]? = result0.val[0]? := hidx
      have hr0 : result0.val[0]? = some rootLevel := by
        rw [hres0Val]; rfl
      rw [hr0] at h0
      -- rowVals res 0 = (rootLevel.val.map IScalar.val) = [v.val]
      have : rowVals res 0 = (rootLevel.val.map IScalar.val) := by
        unfold rowVals
        rw [h0]
        rfl
      rw [this, hrootVal]
      rfl
    · -- head? of rowVals res 0 = some v.val
      have h0 : res.val[0]? = result0.val[0]? := hidx
      have hr0 : result0.val[0]? = some rootLevel := by
        rw [hres0Val]; rfl
      rw [hr0] at h0
      have : rowVals res 0 = (rootLevel.val.map IScalar.val) := by
        unfold rowVals
        rw [h0]
        rfl
      rw [this, hrootVal]
      rfl

  theorem spec_7_neg :
      ¬ (∀ (v : Std.I64) (l rt : Tree) (hnodes : N (.Node v l rt) ≤ 2000)
        (hvalues : ValuesInRange (.Node v l rt)) (res : Levels)
        (hres : level_order (.Node v l rt) = ok res), 0 < res.val.length ∧ (rowVals res 0).length = 1 ∧ (rowVals res 0).head? = some v.val) := by
    sorry

  /-- Whenever the function returns a result r, for every k with 0 <= k+1 < len(r) and every integer x, the number of indices j with 0 <= j < len(r[k+1]) and r[k+1][j] = x equals the number of nodes u at depth k of root such that u has a left child with value x plus the number of nodes u at depth k of root such that u has a right child with value x.
    Preconditions: root is a Tree with at most 2000 nodes, and every node value v of root satisfies -1000 <= v <= 1000. -/
  theorem spec_8 (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
      (r : Levels) (hres : level_order root = ok r) :
      ∀ k (hk : k + 1 < r.val.length) (x : Int),
        ((r.val[k + 1]).val.map IScalar.val).countP (fun y => decide (y = x)) =
          (nodesAtDepth root k).countP (fun u => decide (leftChildVal? u = some x)) +
            (nodesAtDepth root k).countP (fun u => decide (rightChildVal? u = some x)) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
        (r : Levels) (hres : level_order root = ok r), ∀ k (hk : k + 1 < r.val.length) (x : Int),
          ((r.val[k + 1]).val.map IScalar.val).countP (fun y => decide (y = x)) =
            (nodesAtDepth root k).countP (fun u => decide (leftChildVal? u = some x)) +
              (nodesAtDepth root k).countP (fun u => decide (rightChildVal? u = some x))) := by
    sorry

  /-- Whenever the function returns a result r, for every k with 0 <= k < len(r) and every j with 0 <= j < len(r[k]), there exists a node u of root at depth k such that value(u) = r[k][j], where value(u) denotes the integer stored at node u.
    Preconditions: root is a Tree with at most 2000 nodes, and every node value v of root satisfies -1000 <= v <= 1000. -/
  theorem spec_9 (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
      (r : Levels) (hres : level_order root = ok r) :
      ∀ k (hk : k < r.val.length) (j : Nat),
        j < (rowVals r k).length →
          ∃ u : Tree, u ∈ nodesAtDepth root k ∧ nodeVal? u = (rowVals r k)[j]? := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
        (r : Levels) (hres : level_order root = ok r), ∀ k (hk : k < r.val.length) (j : Nat),
          j < (rowVals r k).length →
            ∃ u : Tree, u ∈ nodesAtDepth root k ∧ nodeVal? u = (rowVals r k)[j]?) := by
    sorry

  /-- Whenever the function returns a result r, for every node u of root, if u has depth k, then k < len(r) and there exists an index j with 0 <= j < len(r[k]) such that r[k][j] = value(u), where value(u) denotes the integer stored at node u.
    Preconditions: root is a Tree with at most 2000 nodes, and every node value v of root satisfies -1000 <= v <= 1000. -/
  theorem spec_10 (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
      (r : Levels) (hres : level_order root = ok r) :
      ∀ (k : Nat) (u : Tree), u ∈ nodesAtDepth root k →
        k < r.val.length ∧ ∃ j, j < (rowVals r k).length ∧ (rowVals r k)[j]? = nodeVal? u := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
        (r : Levels) (hres : level_order root = ok r), ∀ (k : Nat) (u : Tree), u ∈ nodesAtDepth root k →
          k < r.val.length ∧ ∃ j, j < (rowVals r k).length ∧ (rowVals r k)[j]? = nodeVal? u) := by
    sorry

  /-- Whenever the function returns a result r, for every k with 0 <= k < len(r), if all nodes of root at depth k are ordered by their root-to-node paths (a path is a word over L and R, empty at the root, L for a left edge and R for a right edge; words have equal length at fixed k and are compared lexicographically with L < R), and W is the list of their values in that order, then r[k] = W.
    Preconditions: root is a Tree with at most 2000 nodes, and every node value v of root satisfies -1000 <= v <= 1000. -/
  theorem spec_11 (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
      (r : Levels) (hres : level_order root = ok r) :
      ∀ k (hk : k < r.val.length), (r.val[k]).val.map IScalar.val = levelByPaths root k := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (root : Tree) (hnodes : N root ≤ 2000) (hvalues : ValuesInRange root)
        (r : Levels) (hres : level_order root = ok r), ∀ k (hk : k < r.val.length), (r.val[k]).val.map IScalar.val = levelByPaths root k) := by
    sorry

  /-- For any integer k >= 0, if k < H(root1), k < H(root2), and L(root1, k) = L(root2, k), where H(Null) = 0, H(Node(_, l, r)) = 1 + max(H(l), H(r)), L(Null, k) = [], L(Node(v, l, r), 0) = [v], and L(Node(v, l, r), k+1) = L(l, k) ++ L(r, k), then whenever level_order(root1) returns r1 and level_order(root2) returns r2, r1[k] = r2[k].
    Preconditions: root1 and root2 are Trees, each with at most 2000 nodes and every node value between -1000 and 1000 inclusive. -/
  theorem spec_12 (root1 root2 : Tree) (hnodes1 : N root1 ≤ 2000)
      (hvalues1 : ValuesInRange root1) (hnodes2 : N root2 ≤ 2000)
      (hvalues2 : ValuesInRange root2) (k : Nat) (hk1 : k < H root1) (hk2 : k < H root2)
      (hL : L root1 k = L root2 k) (r1 r2 : Levels)
      (h1 : level_order root1 = ok r1) (h2 : level_order root2 = ok r2) :
      rowVals r1 k = rowVals r2 k := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (root1 root2 : Tree) (hnodes1 : N root1 ≤ 2000)
        (hvalues1 : ValuesInRange root1) (hnodes2 : N root2 ≤ 2000)
        (hvalues2 : ValuesInRange root2) (k : Nat) (hk1 : k < H root1) (hk2 : k < H root2)
        (hL : L root1 k = L root2 k) (r1 r2 : Levels)
        (h1 : level_order root1 = ok r1) (h2 : level_order root2 = ok r2), rowVals r1 k = rowVals r2 k) := by
    sorry

  end AegisSpec.LevelOrder
