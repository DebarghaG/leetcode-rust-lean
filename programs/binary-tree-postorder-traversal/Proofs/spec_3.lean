import Aegis.PostorderTraversal.Code.Funs

/-
Proof of `spec_3` (binary-tree-postorder-traversal).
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
/-- Define postorder(Null) = [] (the empty sequence) and postorder(Node(v, L, R)) = postorder(L) concatenated with postorder(R) concatenated with [v]. Whenever the function returns a result r, the vector r is exactly postorder(root): len(r) = len(postorder(root)), and for every i with 0 <= i < len(r), r[i] is the (i+1)-st element of postorder(root).
  Preconditions: The finite Tree root satisfies the problem constraints: it contains at most 100 Node constructors, and every stored value v satisfies -100 <= v <= 100. -/
theorem spec_1 (root : Tree) (hroot : constraints root) :
    ∃ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r ∧
        r.val.length = (postorder root).length ∧
          ∀ i : Nat, i < r.val.length →
            (r.val[i]?).map (fun x => x.val) = (postorder root)[i]? := by
  sorry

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

theorem u32_max_ge : (100:Nat) ≤ Aeneas.Std.U32.max := by
  have hnb : Aeneas.Std.U32.numBits = 32 := Aeneas.Std.U32.numBits_eq
  simp only [Aeneas.Std.U32.max]
  rw [hnb]
  norm_num

namespace PostorderCorrectness

/-- Adding `1#usize` to an index, when the result stays in range, yields the
successor value. -/
theorem add_one_eq_ok (i : Aeneas.Std.Usize)
    (h : (i : ℕ) + 1 < 2 ^ (Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize)) :
    ∃ j : Aeneas.Std.Usize,
      (i + 1#usize : Aeneas.Std.Result Aeneas.Std.Usize) = ok j ∧ (j : ℕ) = (i : ℕ) + 1 := by
  refine ⟨⟨(i : ℕ) + 1, h⟩, ?_, rfl⟩
  show (i + 1#usize : Aeneas.Std.Result Aeneas.Std.Usize) = ok _
  have hone : (1#usize : Aeneas.Std.Usize).val = 1 := rfl
  have hbound : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize ((i : ℕ) + 1) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [decide_eq_true_eq]
    exact h
  show @Aeneas.Std.UScalar.add Aeneas.Std.UScalarTy.Usize i (1#usize) = ok _
  show Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize
      ((i : ℕ) + (1#usize : Aeneas.Std.Usize).val) = ok _
  rw [hone]
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt Aeneas.Std.Result.ofOption
  rw [dif_pos hbound]
  rfl

/-- Push appends a value, when the size condition holds. -/
theorem push_spec {α : Type} (v : alloc.vec.Vec α) (x : α)
    (h : v.val.length + 1 ≤ U32.max) :
    ∃ w : alloc.vec.Vec α, v.push x = ok w ∧ w.val = v.val.concat x := by
  unfold alloc.vec.Vec.push
  simp only
  rw [dif_pos (by simp [h])]
  refine ⟨_, rfl, ?_⟩
  exact alloc.vec.Vec.from_val _ _

/-- Index returns the element when in bounds. -/
theorem index_spec (right : alloc.vec.Vec I64) (i : Usize) (hi : (i:ℕ) < right.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice I64) right i
      = ok (right.val[(i:ℕ)]'hi) := by
  unfold core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
  show (alloc.vec.Vec.slice right).index_usize i = ok (right.val[(i:ℕ)]'hi)
  unfold Slice.index_usize
  have h2 : right.slice[i]? = some (right.val[(i:ℕ)]'hi) := by
    have := List.getElem?_eq_getElem hi
    convert this using 2
    rfl
  rw [h2]

/-- If the index `i` is already beyond the length of `right`, the loop returns
`result` immediately. -/
theorem postorder_helper_loop_of_le (result right : alloc.vec.Vec I64) (i : Usize)
    (hle : right.val.length ≤ (i:ℕ)) :
    Aegis.PostorderTraversal.postorder_helper_loop result right i = ok result := by
  rw [Aegis.PostorderTraversal.postorder_helper_loop.eq_1, Aeneas.Std.loop.eq_1]
  unfold Aegis.PostorderTraversal.postorder_helper_loop.body
  have hnot : ¬ (i < alloc.vec.Vec.len right) := by
    intro hc
    have hc2 : (i:ℕ) < ((alloc.vec.Vec.len right : Usize) : ℕ) :=
      (UScalar.lt_equiv i (alloc.vec.Vec.len right)).mp hc
    have hlen : ((alloc.vec.Vec.len right : Usize) : ℕ) = right.val.length := rfl
    rw [hlen] at hc2
    omega
  simp only [hnot, reduceDIte, reduceIte, if_false]
  rw [Std.pure_bind (ControlFlow.done result)]

/-- The loop copies `right` into `result`, element by element from index `i`. -/
theorem loop_copy : ∀ (n : Nat) (R0 right : alloc.vec.Vec I64) (i : Usize),
    right.val.length - (i:ℕ) = n →
    R0.val.length + (right.val.length - (i:ℕ)) ≤ U32.max →
    right.val.length ≤ 100 →
    ∀ r' : alloc.vec.Vec I64,
      Aegis.PostorderTraversal.postorder_helper_loop R0 right i = ok r' →
        r'.val.map (fun x => x.val)
          = R0.val.map (fun x => x.val) ++ (right.val.map (fun x => x.val)).drop (i:ℕ) := by
  intro n
  induction n with
  | zero =>
    intro R0 right i hstep hbound hrightlen r' hres
    -- right.val.length ≤ i, so i = right.val.length and loop returns R0
    have hge : right.val.length ≤ (i:ℕ) := Nat.le_of_sub_eq_zero hstep
    have heq : Aegis.PostorderTraversal.postorder_helper_loop R0 right i = ok R0 :=
      postorder_helper_loop_of_le R0 right i hge
    rw [heq] at hres
    have hr : r' = R0 := Aeneas.Std.Result.ok.injEq.mp hres.symm
    subst hr
    have hdrop : (right.val.map (fun x => x.val)).drop (i:ℕ) = [] := by
      apply List.drop_eq_nil_of_le
      rw [List.length_map]; exact hge
    rw [hdrop, List.append_nil]
  | succ n ih =>
    intro R0 right i hstep hbound hrightlen r' hres
    -- i < right.length
    have hilt : (i:ℕ) < right.val.length := by
      have : right.val.length - (i:ℕ) ≠ 0 := by rw [hstep]; omega
      omega
    have hnot : (i < alloc.vec.Vec.len right) := by
      have : (i:ℕ) < ((alloc.vec.Vec.len right : Usize) : ℕ) := by
        have hlen : ((alloc.vec.Vec.len right : Usize) : ℕ) = right.val.length := rfl
        rw [hlen]; exact hilt
      exact (UScalar.lt_equiv i (alloc.vec.Vec.len right)).symm.mp this
    -- unfold the loop once
    rw [Aegis.PostorderTraversal.postorder_helper_loop.eq_1,
        Aeneas.Std.loop.eq_1] at hres
    -- the body reduces: index then push then cont
    unfold Aegis.PostorderTraversal.postorder_helper_loop.body at hres
    dsimp only at hres
    simp only [if_pos hnot] at hres
    rw [index_spec right i hilt] at hres
    simp only [Std.pure_bind] at hres
    -- push succeeds under the size bound
    have hpushbound : R0.val.length + 1 ≤ U32.max := by
      have h1 : 1 ≤ right.val.length - (i:ℕ) := by omega
      omega
    obtain ⟨w, hw, hwval⟩ := push_spec R0 (right.val[(i:ℕ)]'hilt) hpushbound
    rw [hw] at hres
    simp only [Std.pure_bind] at hres
    -- now hres should be postorder_helper_loop w right (nextIndex) = ok r'
    -- generalize the (unwriteable) recursion index
    revert hres
    generalize hJ : (i + 1#usize) = jIndex
    intro hres
    -- the next index value is i.val + 1
    have hnumbits : 8 ≤ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize := by
      rw [Aeneas.Std.UScalarTy.numBits.eq_def]
      exact System.Platform.eight_le_numBits
    have hbound2 : (i : ℕ) + 1 < 2 ^ (Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) := by
      have hi_lt : (i : ℕ) < right.val.length := hilt
      have hle : (2:Nat) ^ 8 ≤ 2 ^ (Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) :=
        Nat.pow_le_pow_right (by norm_num) hnumbits
      have h256 : (2:Nat) ^ 8 = 256 := by norm_num
      omega
    obtain ⟨j, hjok, hjval⟩ := add_one_eq_ok i hbound2
    -- jIndex = i + 1#usize = ok j
    have hjIndex : jIndex = ok j := by rw [← hJ, hjok]
    rw [hjIndex] at hres
    simp only [Std.pure_bind] at hres
    -- hres : loop body (w, j) = ok r', i.e. postorder_helper_loop w right j = ok r'
    have hloop : Aegis.PostorderTraversal.postorder_helper_loop w right j = ok r' := hres
    -- apply the induction hypothesis at index j
    have hstep2 : right.val.length - (j:ℕ) = n := by
      rw [hjval]; omega
    have hwlen : w.val.length = R0.val.length + 1 := by
      rw [hwval, List.length_concat]
    have hbound2' : w.val.length + (right.val.length - (j:ℕ)) ≤ U32.max := by
      rw [hjval, hwlen]; omega
    have key := ih w right j hstep2 hbound2' hrightlen r' hloop
    -- key : map r' = map w ++ drop j (map right)
    rw [key]
    -- map w = map R0 ++ [right[i]]
    have hmapw : w.val.map (fun x => x.val)
        = R0.val.map (fun x => x.val) ++ [right.val[(i:ℕ)]'hilt].map (fun x => x.val) := by
      rw [hwval]
      rw [List.map_concat]
      simp
    rw [hmapw]
    -- drop i (map right) = [right[i]] ++ drop j (map right)  since j.val = i.val+1
    have hdrop : (right.val.map (fun x => x.val)).drop (i:ℕ)
        = [right.val[(i:ℕ)]'hilt].map (fun x => x.val)
          ++ (right.val.map (fun x => x.val)).drop (j:ℕ) := by
      have hji : (j:ℕ) = (i:ℕ) + 1 := hjval
      rw [hji]
      rw [List.drop_eq_getElem_cons (by rw [List.length_map]; exact hilt)]
      simp
    rw [hdrop]
    rw [List.append_assoc]

/-- The loop terminates and returns a result with the expected map property. -/
theorem loop_results : ∀ (n : Nat) (R0 right : alloc.vec.Vec I64) (i : Usize),
    right.val.length - (i:ℕ) = n →
    R0.val.length + (right.val.length - (i:ℕ)) ≤ U32.max →
    right.val.length ≤ 100 →
    ∃ r' : alloc.vec.Vec I64,
      Aegis.PostorderTraversal.postorder_helper_loop R0 right i = ok r' ∧
        r'.val.map (fun x => x.val)
          = R0.val.map (fun x => x.val) ++ (right.val.map (fun x => x.val)).drop (i:ℕ) := by
  intro n
  induction n with
  | zero =>
    intro R0 right i hstep hbound hrightlen
    have hge : right.val.length ≤ (i:ℕ) := Nat.le_of_sub_eq_zero hstep
    have heq : Aegis.PostorderTraversal.postorder_helper_loop R0 right i = ok R0 :=
      postorder_helper_loop_of_le R0 right i hge
    refine ⟨R0, heq, ?_⟩
    have hdrop : (right.val.map (fun x => x.val)).drop (i:ℕ) = [] := by
      apply List.drop_eq_nil_of_le
      rw [List.length_map]; exact hge
    rw [hdrop, List.append_nil]
  | succ n ih =>
    intro R0 right i hstep hbound hrightlen
    have hilt : (i:ℕ) < right.val.length := by
      have : right.val.length - (i:ℕ) ≠ 0 := by rw [hstep]; omega
      omega
    have hnot : (i < alloc.vec.Vec.len right) := by
      have : (i:ℕ) < ((alloc.vec.Vec.len right : Usize) : ℕ) := by
        have hlen : ((alloc.vec.Vec.len right : Usize) : ℕ) = right.val.length := rfl
        rw [hlen]; exact hilt
      exact (UScalar.lt_equiv i (alloc.vec.Vec.len right)).symm.mp this
    rw [Aegis.PostorderTraversal.postorder_helper_loop.eq_1,
        Aeneas.Std.loop.eq_1] 
    unfold Aegis.PostorderTraversal.postorder_helper_loop.body at *
    dsimp only
    simp only [if_pos hnot]
    rw [index_spec right i hilt]
    simp only [Std.pure_bind]
    have hpushbound : R0.val.length + 1 ≤ U32.max := by
      have h1 : 1 ≤ right.val.length - (i:ℕ) := by omega
      omega
    obtain ⟨w, hw, hwval⟩ := push_spec R0 (right.val[(i:ℕ)]'hilt) hpushbound
    rw [hw]
    simp only [Std.pure_bind]
    generalize hJ : (i + 1#usize) = jIndex
    have hnumbits : 8 ≤ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize := by
      rw [Aeneas.Std.UScalarTy.numBits.eq_def]
      exact System.Platform.eight_le_numBits
    have hbound2 : (i : ℕ) + 1 < 2 ^ (Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) := by
      have hle : (2:Nat) ^ 8 ≤ 2 ^ (Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) :=
        Nat.pow_le_pow_right (by norm_num) hnumbits
      have h256 : (2:Nat) ^ 8 = 256 := by norm_num
      omega
    obtain ⟨j, hjok, hjval⟩ := add_one_eq_ok i hbound2
    have hjIndex : jIndex = ok j := by rw [← hJ, hjok]
    rw [hjIndex]
    simp only [Std.pure_bind]
    have hstep2 : right.val.length - (j:ℕ) = n := by rw [hjval]; omega
    have hwlen : w.val.length = R0.val.length + 1 := by
      rw [hwval, List.length_concat]
    have hbound2' : w.val.length + (right.val.length - (j:ℕ)) ≤ U32.max := by
      rw [hjval, hwlen]; omega
    obtain ⟨r', hloop_eq, hloop_map⟩ := ih w right j hstep2 hbound2' hrightlen
    refine ⟨r', hloop_eq, ?_⟩
    rw [hloop_map]
    have hmapw : w.val.map (fun x => x.val)
        = R0.val.map (fun x => x.val) ++ [right.val[(i:ℕ)]'hilt].map (fun x => x.val) := by
      rw [hwval]; rw [List.map_concat]; simp
    rw [hmapw]
    have hdrop : (right.val.map (fun x => x.val)).drop (i:ℕ)
        = [right.val[(i:ℕ)]'hilt].map (fun x => x.val)
          ++ (right.val.map (fun x => x.val)).drop (j:ℕ) := by
      have hji : (j:ℕ) = (i:ℕ) + 1 := hjval
      rw [hji]
      rw [List.drop_eq_getElem_cons (by rw [List.length_map]; exact hilt)]
      simp
    rw [hdrop, List.append_assoc]

/-- Every value in the postorder list is in range, under `values_in_range`. -/
theorem postorder_mem_range : ∀ (t : Tree), values_in_range t →
    ∀ x : ℤ, x ∈ postorder t → -100 ≤ x ∧ x ≤ 100 := by
  intro t
  induction t with
  | Null => intro _ x hx; simp [postorder] at hx
  | Node v l r ihl ihr =>
    intro hrange v' hx
    obtain ⟨hv, hbound, hrl, hrr⟩ := hrange
    simp only [postorder, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · exact ihl hrl v' hx
    · exact ihr hrr v' hx
    · subst hx
      exact ⟨hv, hbound⟩

/-- Full correctness: under constraints, the helper returns a result whose value
list is the postorder traversal, with length equal to the node count. -/
theorem tree_correct : ∀ (t : Tree), constraints t →
    ∃ r : alloc.vec.Vec I64,
      Aegis.PostorderTraversal.postorder_helper t = ok r ∧
        r.val.map (fun x => x.val) = postorder t ∧
          r.val.length = node_count t := by
  intro t
  induction t with
  | Null =>
    intro hcon
    refine ⟨alloc.vec.Vec.new I64, ?_, ?_, ?_⟩
    · show Aegis.PostorderTraversal.postorder_helper Tree.Null = _
      unfold Aegis.PostorderTraversal.postorder_helper
      rfl
    · simp [postorder]
    · rfl
  | Node v l r ihl ihr =>
    intro hcon
    obtain ⟨hcount, hrange⟩ := hcon
    obtain ⟨hv, hbound, hrl, hrr⟩ := hrange
    have hcl : constraints l := by
      refine ⟨?_, hrl⟩
      show node_count l ≤ 100
      have hc : node_count (Tree.Node v l r) = 1 + node_count l + node_count r := rfl
      omega
    have hcr : constraints r := by
      refine ⟨?_, hrr⟩
      show node_count r ≤ 100
      have hc : node_count (Tree.Node v l r) = 1 + node_count l + node_count r := rfl
      omega
    obtain ⟨rl, hrl_eq, hrl_map, hrl_len⟩ := ihl hcl
    obtain ⟨rr, hrr_eq, hrr_map, hrr_len⟩ := ihr hcr
    -- lengths
    have hrlr_len : rl.val.length = node_count l := hrl_len
    have hrrr_len : rr.val.length = node_count r := hrr_len
    -- bounds for the loop
    have hrightlen : rr.val.length ≤ 100 := by
      rw [hrrr_len]
      have hc : node_count (Tree.Node v l r) = 1 + node_count l + node_count r := rfl
      omega
    have hbound : rl.val.length + (rr.val.length - (0:ℕ)) ≤ U32.max := by
      have hc : node_count (Tree.Node v l r) = 1 + node_count l + node_count r := rfl
      have : rl.val.length + rr.val.length ≤ 100 := by omega
      have hmax : (100:Nat) ≤ U32.max := u32_max_ge
      omega
    -- run the loop
    obtain ⟨r1, hloop_eq, hloop_map⟩ :=
      loop_results (rr.val.length) rl rr 0#usize
        (by simp) hbound hrightlen
    -- r1.map = rl.map ++ drop 0 (rr.map) = rl.map ++ rr.map
    have hr1_map : r1.val.map (fun x => x.val) = postorder l ++ postorder r := by
      rw [hloop_map]
      have h0 : ((0#usize : Aeneas.Std.Usize) : ℕ) = 0 := rfl
      rw [h0, List.drop_zero]
      rw [hrl_map, hrr_map]
    -- push r1 v
    have hc2 : node_count (Tree.Node v l r) = 1 + node_count l + node_count r := rfl
    have hlen : r1.val.length = node_count l + node_count r := by
      have h1 : r1.val.length = (r1.val.map (fun x => x.val)).length := by
        rw [List.length_map]
      rw [h1, hr1_map, List.length_append]
      have hl : (postorder l).length = node_count l := by
        rw [← hrl_map, List.length_map]; exact hrl_len
      have hr : (postorder r).length = node_count r := by
        rw [← hrr_map, List.length_map]; exact hrr_len
      rw [hl, hr]
    have hpushbound : r1.val.length + 1 ≤ U32.max := by
      have hmax : (100:Nat) ≤ U32.max := u32_max_ge
      omega
    obtain ⟨rwres, hr_eq, hr_val⟩ := push_spec r1 v hpushbound
    have hhelper : Aegis.PostorderTraversal.postorder_helper (Tree.Node v l r) = ok rwres := by
      show Aegis.PostorderTraversal.postorder_helper (Tree.Node v l r) = ok rwres
      unfold Aegis.PostorderTraversal.postorder_helper
      simp only [hrl_eq, hrr_eq, Std.pure_bind, hloop_eq]
      exact hr_eq
    refine ⟨rwres, hhelper, ?_, ?_⟩
    · rw [hr_val, List.map_concat, hr1_map]
      simp [postorder]
    · rw [hr_val, List.length_concat]
      show r1.val.length + 1 = node_count (Tree.Node v l r)
      rw [hlen, hc2]
      omega

end PostorderCorrectness

/-- Whenever the function returns a result r, for every index i with 0 <= i < len(r), the value r[i] satisfies -100 <= r[i] <= 100.
  Preconditions: The finite Tree root satisfies the problem constraints: it contains at most 100 Node constructors, and every stored value v satisfies -100 <= v <= 100. -/
theorem spec_3 (root : Tree) (hroot : constraints root) :
    ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r →
        ∀ (i : Nat) (hi : i < r.val.length), -100 ≤ (r.val[i]'hi).val ∧ (r.val[i]'hi).val ≤ 100 := by
  intro r hres i hi
  -- Obtain the correctness witness for `root`.
  obtain ⟨r0, heq, hmap, hlen⟩ :=
    PostorderCorrectness.tree_correct root hroot
  -- `postorder_traversal root = postorder_helper root = ok r0`, so `r = r0`.
  have hr0 : postorder_traversal root = ok r0 := heq
  have hreq : r = r0 := Aeneas.Std.Result.ok.injEq.mp (hres.symm.trans hr0)
  subst hreq
  -- The index bound in terms of the postorder list.
  have hi' : i < (postorder root).length := by
    rw [← hmap, List.length_map]; exact hi
  -- The value `r[i].val` is the i-th element of the postorder list.
  have hget : (r.val[i]'hi).val = (postorder root)[i]'hi' := by
    have h := List.getElem_map (fun x : Aeneas.Std.I64 => x.val)
      (l := r.val) (i := i) (h := by rw [List.length_map]; exact hi)
    -- h : (map f r.val)[i] = f (r.val[i]) = r.val[i].val
    have h2 : (postorder root)[i]'hi' = (r.val.map (fun x => x.val))[i]'(by rw [List.length_map]; exact hi) := by
      congr 1
      exact hmap.symm
    exact h.symm.trans h2.symm
  -- Apply the membership-in-range fact.
  have hmem : (r.val[i]'hi).val ∈ postorder root := by
    rw [hget]; exact List.getElem_mem hi'
  exact PostorderCorrectness.postorder_mem_range root hroot.2 _ hmem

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
