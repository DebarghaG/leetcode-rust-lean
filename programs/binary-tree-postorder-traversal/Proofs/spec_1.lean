import Aegis.PostorderTraversal.Code.Funs

/-
Proof of `spec_1` (binary-tree-postorder-traversal).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.PostorderTraversal.postorder_traversal`

LeetCode problem `binary-tree-postorder-traversal`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.PostorderTraversal

open Aegis.PostorderTraversal (Tree postorder_traversal)

def postorder : Tree → List ℤ
  | Tree.Null => []
  | Tree.Node v l r => postorder l ++ postorder r ++ [v.val]

def node_count : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + node_count l + node_count r

def values_in_range : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r => -100 ≤ v.val ∧ v.val ≤ 100 ∧ values_in_range l ∧ values_in_range r

def constraints (t : Tree) : Prop := node_count t ≤ 100 ∧ values_in_range t

def vec_vals (r : alloc.vec.Vec Aeneas.Std.I64) : List ℤ := r.val.map (fun x => x.val)

def list_count (xs : List ℤ) (x : ℤ) : Nat := xs.countP (fun y => decide (y = x))

def occur_count : Tree → ℤ → Nat
  | Tree.Null, _ => 0
  | Tree.Node v l r, x => (if v.val = x then 1 else 0) + occur_count l x + occur_count r x

end AegisSpec.PostorderTraversal

section -- inlined from Aegis.PostorderTraversal.Dev.Postorder

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.PostorderTraversal

/-- The addressable size bound is at least `2^32 - 1`, hence comfortably
larger than the trivial bounds we need. -/
theorem three_hundred_le_max : (300 : ℕ) ≤ Std.Usize.max := by
  have hdef : Std.Usize.max = 2 ^ Aeneas.Std.Usize.numBits - 1 :=
    Aeneas.Std.Usize.max_def
  have hbits : Aeneas.Std.Usize.numBits = System.Platform.numBits :=
    Aeneas.Std.Usize.numBits_eq
  have h32 : (32 : ℕ) ≤ System.Platform.numBits := System.Platform.le_numBits
  rw [hdef, hbits]
  calc (300 : ℕ) ≤ 2 ^ 32 - 1 := by norm_num
    _ ≤ 2 ^ System.Platform.numBits - 1 := by
        apply Nat.sub_le_sub_right
        exact Nat.pow_le_pow_right (by norm_num) h32

/-- Value of a successful index access. -/
theorem index_eq (right : alloc.vec.Vec Std.I64) (i : Std.Usize) (h : (i:Nat) < right.val.length) :
    (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) right i) =
      ok (right.val[i]'h) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
  show right.slice.index_usize i = _
  unfold alloc.vec.Vec.slice Slice.index_usize
  have hev : right.1[i]? = some (right.val[i]'h) := by
    show right.val[i]? = some (right.val[i]'h)
    exact List.getElem?_eq_getElem h
  rw [hev]

/-- A push succeeds when the size bound holds, and gives the appended value. -/
theorem push_eq (v : alloc.vec.Vec Std.I64) (x : Std.I64)
    (hb : (v.val.length + 1) ≤ Std.Usize.max) :
    ∃ w : alloc.vec.Vec Std.I64, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  have hcond : (decide ((v.val.length + 1 : Nat) ≤ U32.max) || decide ((v.val.length + 1 : Nat) ≤ Std.Usize.max)) = true := by
    rw [Bool.or_eq_true]
    right
    rw [decide_eq_true_eq]
    exact hb
  rw [dif_pos hcond]
  refine ⟨alloc.vec.Vec.from (v.val.concat x) _, rfl, ?_⟩
  rw [alloc.vec.Vec.from_val]
  rw [List.concat_eq_append]

/-- One unfolding step of the loop body. -/
theorem loop_body_eq (result right : alloc.vec.Vec Std.I64) (i : Std.Usize) :
    postorder_helper_loop.body right result i =
      (if i < right.len then
        (do
          let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) right i
          let result1 ← alloc.vec.Vec.push result i2
          let i3 ← i + 1#usize
          ok (ControlFlow.cont (result1, i3)))
      else ok (ControlFlow.done result)) := by
  unfold postorder_helper_loop.body
  rfl

/-- A successful increment of the loop index, when no overflow occurs. -/
theorem incr_eq (i : Std.Usize)
    (h : (i:Nat) + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    ∃ v : Std.Usize, (i + 1#usize : Result Std.Usize) = ok v ∧ ((v:Nat)) = (i:Nat) + 1 := by
  refine ⟨Aeneas.Std.UScalar.ofNatCore (ty := Aeneas.Std.UScalarTy.Usize) ((i:Nat) + 1) ?_, ?_, ?_⟩
  · -- proof that (i.val + 1) < 2^numBits (unused outside, but needed for ofNatCore)
    exact h
  · have key : (i + 1#usize : Result Std.Usize) =
        Aeneas.Std.UScalar.tryMk (ty := Aeneas.Std.UScalarTy.Usize) ((i:Nat) + 1) := by rfl
    rw [key]
    unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    have hc : decide ((i:Nat) + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) = true := by
      rw [decide_eq_true_eq]; exact h
    rw [dif_pos hc]
    rfl
  · rfl

/-- Characterization of the loop: starting from `result` at index `i`, it
appends `right.val.drop i` to `result`. -/
theorem loop_spec (n : Nat) (result right : alloc.vec.Vec Std.I64) (i : Std.Usize)
    (hn : right.val.length - (i:Nat) = n)
    (hi : (i:Nat) ≤ right.val.length)
    (hlen : right.val.length < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits)
    (hsize : result.val.length + right.val.length + n ≤ Std.Usize.max) :
    ∃ w : alloc.vec.Vec Std.I64,
      postorder_helper_loop result right i = ok w ∧ w.val = result.val ++ right.val.drop (i:Nat) := by
  induction n generalizing result i with
  | zero =>
    -- i = right.length, so body returns done
    have hieq : (i:Nat) = right.val.length := by omega
    refine ⟨result, ?_, by simp [hieq]⟩
    rw [postorder_helper_loop.eq_def]
    conv_lhs => rw [loop.eq_def]
    dsimp only []
    rw [loop_body_eq]
    have hlt : ¬ (i < right.len) := by
      have heq : i = right.len := UScalar.val_eq_imp_iff.mpr hieq
      rw [heq]; exact lt_irrefl _
    rw [if_neg hlt]
    simp only [Std.pure_bind]
  | succ m ih =>
    -- i < right.length
    have hilt : (i:Nat) < right.val.length := by omega
    have hlen1 : 1 ≤ right.val.length := by omega
    -- size bound for pushing one element
    have hpushsize : (result.val.length + 1) ≤ Std.Usize.max := by
      have : result.val.length + 1 ≤ result.val.length + right.val.length := by omega
      omega
    -- unfold one iteration of the loop
    refine ?_
    rw [postorder_helper_loop.eq_def, loop.eq_def]
    dsimp only []
    rw [loop_body_eq]
    have hlt : (i : Std.Usize) < right.len := (Bvify.Usize.lt_bv i right.len).mpr hilt
    rw [if_pos hlt]
    -- now: index >>= push >>= fun ... cont (result1, i+1) then match cont
    -- compute index
    rw [index_eq right i hilt]
    -- reduce the inner ok-bind
    simp only [Std.pure_bind]
    -- compute push: abstract the push term to match the goal exactly
    obtain ⟨result1, hpush_eq, hresult1⟩ := push_eq result (right.val[i]'hilt) hpushsize
    rw [hpush_eq]
    -- compute the increment result: there is a value v with (v:Nat) = i+1
    have hsmall : (i:Nat) + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by omega
    obtain ⟨v, hv_eq, hv_val⟩ := incr_eq i hsmall
    -- rewrite the increment bind
    rw [hv_eq]
    simp only [Std.pure_bind]
    -- now apply IH at index v
    have hvle : (v:Nat) ≤ right.val.length := by omega
    have hvlen : right.val.length - (v:Nat) = m := by omega
    have hlenresult1 : result1.val.length = result.val.length + 1 := by
      rw [hresult1, List.length_append, List.length_cons, List.length_nil]
    have hsize1 : result1.val.length + right.val.length + m ≤ Std.Usize.max := by
      omega
    obtain ⟨w, hw_eq, hw_val⟩ := ih result1 v hvlen hvle hsize1
    refine ⟨w, ?_, ?_⟩
    · show postorder_helper_loop result1 right v = ok w
      rw [hw_eq]
    · rw [hw_val, hresult1]
      -- goal: (result.val ++ [right.val[i]]) ++ right.val.drop v
      --     = result.val ++ right.val.drop i
      -- where v.val = i.val + 1, so right.val.drop i = right.val[i] :: right.val.drop v
      have hdrop : right.val.drop (i:Nat) =
          right.val[(i:Nat)]'hilt :: right.val.drop (v:Nat) := by
        have hge : (i:Nat) < right.val.length := hilt
        have := List.drop_eq_getElem_cons (l := right.val) (i := (i:Nat)) hge
        rw [this, hv_val]
      rw [hdrop, List.append_assoc, List.cons_append, List.nil_append]
      rfl

/-- Postorder listing as a plain list, mirroring `postorder`. -/
def postList : Tree → List Std.I64
  | Tree.Null => []
  | Tree.Node v l r => postList l ++ postList r ++ [v]

/-- Number of nodes, mirroring `node_count`. -/
def nodeCount : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + nodeCount l + nodeCount r

/-- The helper produces a vector whose listing is exactly the postorder listing
and whose length is the node count, provided the tree is small enough. -/
theorem helper_spec (t : Tree) (hc : nodeCount t ≤ 100) :
    ∃ r : alloc.vec.Vec Std.I64,
      postorder_helper t = ok r ∧
        r.val.length = nodeCount t ∧
        r.val.map (fun x => x.val) = postList t := by
  induction t with
  | Null =>
    refine ⟨alloc.vec.Vec.new Std.I64, ?_, ?_, ?_⟩
    · show postorder_helper Tree.Null = _
      unfold postorder_helper
      rfl
    · simp [nodeCount]
    · simp [postList]
  | Node v l r ihl ihr =>
    -- size bounds on subtrees
    have hcl : nodeCount l ≤ 100 := by
      have : 1 + nodeCount l + nodeCount r ≤ 100 := hc
      omega
    have hcr : nodeCount r ≤ 100 := by
      have : 1 + nodeCount l + nodeCount r ≤ 100 := hc
      omega
    obtain ⟨rl, hrl_eq, hrl_len, hrl_map⟩ := ihl hcl
    obtain ⟨rr, hrr_eq, hrr_len, hrr_map⟩ := ihr hcr
    -- the helper on Node reduces to a bind chain
    have hstep : postorder_helper (Tree.Node v l r) =
        (postorder_helper_loop rl rr 0#usize >>= fun rl1 => rl1.push v) := by
      conv_lhs => unfold postorder_helper
      rw [hrl_eq, hrr_eq]
      simp only [Std.pure_bind]
      rfl
    -- apply loop_spec with result = rl, right = rr, i = 0, n = rr.length
    have hlen_rr : rr.val.length < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      have h := Aeneas.Std.UScalar.hmax (ty := Aeneas.Std.UScalarTy.Usize) rr.len
      exact h
    have hsize : rl.val.length + rr.val.length + rr.val.length ≤ Std.Usize.max := by
      have h1 : rl.val.length = nodeCount l := hrl_len
      have h2 : rr.val.length = nodeCount r := hrr_len
      rw [h1, h2]
      have := three_hundred_le_max
      omega
    obtain ⟨w, hw_eq, hw_val⟩ :=
      loop_spec (n := rr.val.length) rl rr 0#usize
        (by simp) (by simp) hlen_rr hsize
    -- now push w v
    have hwlen : w.val.length = nodeCount l + nodeCount r := by
      have hd0 : List.drop (0#usize : Std.Usize) rr.val = rr.val := by
        show List.drop ((0 : Nat)) rr.val = rr.val
        simp
      rw [hw_val, List.length_append, hd0, hrl_len, hrr_len]
    have hpushsize : (w.val.length + 1) ≤ Std.Usize.max := by
      have := three_hundred_le_max
      omega
    obtain ⟨wr, hwr_eq, hwr_val⟩ := push_eq w v hpushsize
    refine ⟨wr, ?_, ?_, ?_⟩
    · -- postorder_helper_loop ... then push
      rw [hstep, hw_eq]
      rw [show (ok w : Result (alloc.vec.Vec Std.I64)) = pure w from rfl,
        LawfulMonad.pure_bind]
      exact hwr_eq
    · rw [hwr_val, List.length_append, hwlen]
      show nodeCount l + nodeCount r + 1 = nodeCount (Tree.Node v l r)
      simp only [nodeCount]
      omega
    · rw [hwr_val, hw_val]
      have hd0 : List.drop (0#usize : Std.Usize) rr.val = rr.val := by
        show List.drop ((0 : Nat)) rr.val = rr.val
        simp
      rw [hd0]
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [hrl_map, hrr_map]
      simp only [postList, bind_pure_comp, List.map_eq_map, List.map_append,
        List.map_singleton]

end Aegis.PostorderTraversal

end -- Aegis.PostorderTraversal.Dev.Postorder

namespace AegisSpec.PostorderTraversal
open Aegis.PostorderTraversal (Tree postorder_traversal)

/-- `postList` (in `Dev.Postorder`) listed through the `I64 → ℤ` coercion is
exactly `postorder`. -/
theorem postorder_eq_map_postList (t : Tree) :
    postorder t = (Aegis.PostorderTraversal.postList t).map (fun x => x.val) := by
  induction t with
  | Null => rfl
  | Node v l r ihl ihr =>
    show postorder l ++ postorder r ++ [v.val] =
      (Aegis.PostorderTraversal.postList l ++ Aegis.PostorderTraversal.postList r ++ [v]).map
        (fun x => x.val)
    rw [List.map_append, List.map_append, ihl, ihr, List.map_singleton]

theorem postList_length (t : Tree) :
    (Aegis.PostorderTraversal.postList t).length = node_count t := by
  have hlenNodeCount : ∀ s : Tree,
      (Aegis.PostorderTraversal.postList s).length = Aegis.PostorderTraversal.nodeCount s := by
    intro s
    induction s with
    | Null => rfl
    | Node v l r ihl ihr =>
      show (Aegis.PostorderTraversal.postList l ++ Aegis.PostorderTraversal.postList r ++ [v]).length =
        1 + Aegis.PostorderTraversal.nodeCount l + Aegis.PostorderTraversal.nodeCount r
      rw [List.length_append, List.length_append, List.length_cons, List.length_nil, ihl, ihr]
      omega
  have hbridge : ∀ s : Tree, Aegis.PostorderTraversal.nodeCount s = node_count s := by
    intro s
    induction s with
    | Null => rfl
    | Node v l r ihl ihr =>
      show 1 + Aegis.PostorderTraversal.nodeCount l + Aegis.PostorderTraversal.nodeCount r =
        1 + node_count l + node_count r
      rw [ihl, ihr]
  rw [hlenNodeCount, hbridge]

/-- Define postorder(Null) = [] (the empty sequence) and postorder(Node(v, L, R)) = postorder(L) concatenated with postorder(R) concatenated with [v]. Whenever the function returns a result r, the vector r is exactly postorder(root): len(r) = len(postorder(root)), and for every i with 0 <= i < len(r), r[i] is the (i+1)-st element of postorder(root).
  Preconditions: The finite Tree root satisfies the problem constraints: it contains at most 100 Node constructors, and every stored value v satisfies -100 <= v <= 100. -/
theorem spec_1 (root : Tree) (hroot : constraints root) :
    ∃ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r ∧
        r.val.length = (postorder root).length ∧
          ∀ i : Nat, i < r.val.length →
            (r.val[i]?).map (fun x => x.val) = (postorder root)[i]? := by
  have hbridge : ∀ t : Tree, Aegis.PostorderTraversal.nodeCount t = node_count t := by
    intro t
    induction t with
    | Null => rfl
    | Node v l r ihl ihr =>
      show 1 + Aegis.PostorderTraversal.nodeCount l + Aegis.PostorderTraversal.nodeCount r =
        1 + node_count l + node_count r
      rw [ihl, ihr]
  obtain ⟨r, heq, hlen, hmap⟩ :=
    Aegis.PostorderTraversal.helper_spec root (by
      rw [hbridge root]; exact hroot.1)
  -- key: mapping the values of `r` gives exactly the postorder listing
  have hmap' : r.val.map (fun x => x.val) =
      (Aegis.PostorderTraversal.postList root).map (fun x => x.val) := by
    simpa only [bind_pure_comp, List.map_eq_map] using hmap
  have hkey : r.val.map (fun x => x.val) = postorder root := by
    rw [postorder_eq_map_postList]; exact hmap'
  refine ⟨r, heq, ?_, ?_⟩
  · -- length
    show r.val.length = (postorder root).length
    rw [postorder_eq_map_postList, List.length_map, hlen, hbridge root,
      postList_length]
  · -- value at index i
    intro i hi
    have hmap2 := List.getElem?_map (l := r.val) (f := (fun x => x.val)) (i := i)
    rw [hkey] at hmap2
    exact hmap2.symm

theorem spec_1_neg :
    ¬ (∀ (root : Tree) (hroot : constraints root), ∃ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r ∧
        r.val.length = (postorder root).length ∧
          ∀ i : Nat, i < r.val.length →
            (r.val[i]?).map (fun x => x.val) = (postorder root)[i]?) := by
  sorry

/-- Define node_count(Null) = 0 and node_count(Node(v, L, R)) = 1 + node_count(L) + node_count(R). Whenever the function returns a result r, len(r) = node_count(root). Consequently, 0 <= len(r) <= 100.
  Preconditions: The finite Tree root satisfies the problem constraints: it contains at most 100 Node constructors, and every stored value v satisfies -100 <= v <= 100. -/
theorem spec_2 (root : Tree) (hroot : constraints root) :
    ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r →
        r.val.length = node_count root ∧ 0 ≤ r.val.length ∧ r.val.length ≤ 100 := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (root : Tree) (hroot : constraints root), ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r →
        r.val.length = node_count root ∧ 0 ≤ r.val.length ∧ r.val.length ≤ 100) := by
  sorry

/-- Whenever the function returns a result r, for every index i with 0 <= i < len(r), the value r[i] satisfies -100 <= r[i] <= 100.
  Preconditions: The finite Tree root satisfies the problem constraints: it contains at most 100 Node constructors, and every stored value v satisfies -100 <= v <= 100. -/
theorem spec_3 (root : Tree) (hroot : constraints root) :
    ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r →
        ∀ (i : Nat) (hi : i < r.val.length), -100 ≤ (r.val[i]'hi).val ∧ (r.val[i]'hi).val ≤ 100 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (root : Tree) (hroot : constraints root), ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r →
        ∀ (i : Nat) (hi : i < r.val.length), -100 ≤ (r.val[i]'hi).val ∧ (r.val[i]'hi).val ≤ 100) := by
  sorry

/-- Whenever the function returns a result r, if root = Node(v, L, R) for some value v and subtrees L and R, then len(r) > 0 and r[len(r)-1] = v.
  Preconditions: The finite Tree root satisfies the problem constraints: it contains at most 100 Node constructors, and every stored value v satisfies -100 <= v <= 100. -/
theorem spec_4 (root : Tree) (hroot : constraints root) :
    ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r →
        ∀ (v : Aeneas.Std.I64) (l rt : Tree), root = Tree.Node v l rt →
          0 < r.val.length ∧ r.val.getLast? = some v := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (root : Tree) (hroot : constraints root), ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r →
        ∀ (v : Aeneas.Std.I64) (l rt : Tree), root = Tree.Node v l rt →
          0 < r.val.length ∧ r.val.getLast? = some v) := by
  sorry

/-- Whenever the function returns a result r, for every integer x, the number of indices i with 0 <= i < len(r) and r[i] = x equals the number of Node occurrences in root whose stored value is x, counted with multiplicity.
  Preconditions: The finite Tree root satisfies the problem constraints: it contains at most 100 Node constructors, and every stored value v satisfies -100 <= v <= 100. -/
theorem spec_5 (root : Tree) (hroot : constraints root) :
    ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r →
        ∀ x : ℤ, list_count (vec_vals r) x = occur_count root x := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (root : Tree) (hroot : constraints root), ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r →
        ∀ x : ℤ, list_count (vec_vals r) x = occur_count root x) := by
  sorry

/-- Define node_count(Null) = 0, node_count(Node(a, A, B)) = 1 + node_count(A) + node_count(B), postorder(Null) = [], and postorder(Node(a, A, B)) = postorder(A) concatenated with postorder(B) concatenated with [a]. Whenever the function returns a result r, if root = Node(v, L, R), then len(r) >= node_count(L), and for every i with 0 <= i < node_count(L), r[i] = postorder(L)[i].
  Preconditions: The finite Tree root satisfies the problem constraints: it contains at most 100 Node constructors, and every stored value v satisfies -100 <= v <= 100. -/
theorem spec_6 (root : Tree) (hroot : constraints root) :
    ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r →
        ∀ (v : Aeneas.Std.I64) (l rt : Tree), root = Tree.Node v l rt →
          node_count l ≤ r.val.length ∧
            ∀ i : Nat, i < node_count l →
              (r.val[i]?).map (fun x => x.val) = (postorder l)[i]? := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (root : Tree) (hroot : constraints root), ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r →
        ∀ (v : Aeneas.Std.I64) (l rt : Tree), root = Tree.Node v l rt →
          node_count l ≤ r.val.length ∧
            ∀ i : Nat, i < node_count l →
              (r.val[i]?).map (fun x => x.val) = (postorder l)[i]?) := by
  sorry

/-- Define node_count(Null) = 0, node_count(Node(a, A, B)) = 1 + node_count(A) + node_count(B), postorder(Null) = [], and postorder(Node(a, A, B)) = postorder(A) concatenated with postorder(B) concatenated with [a]. Whenever the function returns a result r, if root = Node(v, L, R), then len(r) >= node_count(L) + node_count(R), and for every i with 0 <= i < node_count(R), r[node_count(L) + i] = postorder(R)[i].
  Preconditions: The finite Tree root satisfies the problem constraints: it contains at most 100 Node constructors, and every stored value v satisfies -100 <= v <= 100. -/
theorem spec_7 (root : Tree) (hroot : constraints root) :
    ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r →
        ∀ (v : Aeneas.Std.I64) (l rt : Tree), root = Tree.Node v l rt →
          node_count l + node_count rt ≤ r.val.length ∧
            ∀ i : Nat, i < node_count rt →
              (r.val[node_count l + i]?).map (fun x => x.val) = (postorder rt)[i]? := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (root : Tree) (hroot : constraints root), ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r →
        ∀ (v : Aeneas.Std.I64) (l rt : Tree), root = Tree.Node v l rt →
          node_count l + node_count rt ≤ r.val.length ∧
            ∀ i : Nat, i < node_count rt →
              (r.val[node_count l + i]?).map (fun x => x.val) = (postorder rt)[i]?) := by
  sorry

/-- The function returns a result r for every such root; in particular, it does not fail, panic, overflow, or access an out-of-bounds index.
  Preconditions: The finite Tree root satisfies the problem constraints: it contains at most 100 Node constructors, and every stored value v satisfies -100 <= v <= 100. -/
theorem spec_8 (root : Tree) (hroot : constraints root) :
    ∃ r : alloc.vec.Vec Aeneas.Std.I64, postorder_traversal root = ok r := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (root : Tree) (hroot : constraints root), ∃ r : alloc.vec.Vec Aeneas.Std.I64, postorder_traversal root = ok r) := by
  sorry

end AegisSpec.PostorderTraversal
