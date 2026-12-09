import Aegis.PostorderTraversal.Code.Funs

/-
Proof of `spec_5` (binary-tree-postorder-traversal).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.PostorderSpec

/-!
Helper lemmas for the postorder traversal specification.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace Aegis.PostorderTraversal

/-- The `Usize` maximum value equals `2 ^ numBits - 1`. -/
theorem usize_max_eq : Aeneas.Std.Usize.max = 2 ^ Aeneas.Std.Usize.numBits - 1 := by
  norm_num [Aeneas.Std.Usize.max]

/-- The number of bits of the `Usize` scalar type equals the platform word size. -/
theorem usize_numBits_eq3 : Aeneas.Std.Usize.numBits = System.Platform.numBits :=
  Aeneas.Std.Usize.numBits_eq

/-- The `Usize` maximum value is at least 100 (indeed ≥ 2^32 - 1). -/
theorem small_le_usize_max (n : Nat) (hn : n ≤ 100) : n ≤ Usize.max := by
  have hmax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    rw [usize_max_eq, usize_numBits_eq3]
  have h32 : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  rw [hmax]
  have hbig : (100 : Nat) ≤ 2 ^ 32 - 1 := by norm_num
  have hmono : 2 ^ 32 - 1 ≤ 2 ^ System.Platform.numBits - 1 := by
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h32
    omega
  omega

/-- The list of stored values of a vector (mirrors `Specs.vec_vals`). -/
def vv (r : alloc.vec.Vec Std.I64) : List ℤ := r.val.map (fun x => x.val)

/-- Unfold one iteration of `Aeneas.Std.loop`. -/
theorem std_loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (a : α) :
    Aeneas.Std.loop body a =
      (do let r ← body a
          match r with
            | ControlFlow.cont x => Aeneas.Std.loop body x
            | ControlFlow.done x => ok x) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- The addition `i + 1` on `Std.Usize` succeeds (returns `ok`) when there is
no overflow, with the obvious value. -/
theorem usize_add_one_ok (i : Std.Usize)
    (h : (i : Nat) + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    i + 1#usize = ok (Aeneas.Std.UScalar.ofNatCore ((i : Nat) + 1)
      (by exact h)) := by
  show Aeneas.Std.UScalar.add i (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  rw [dif_pos]
  show Aeneas.Std.UScalar.check_bounds _ _ = true
  unfold Aeneas.Std.UScalar.check_bounds
  have hcb : (decide ((↑i + ↑(1#usize) : Nat) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits)) = true := by
    simpa using h
  rw [hcb]
  rfl

theorem uscalar_ofNatCore_toNat (m : Nat) (h : m < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    ((Aeneas.Std.UScalar.ofNatCore m h : Std.Usize) : Nat) = m :=
  UScalar.ofNatCore_val_eq h

/-- Push always succeeds when the size bound holds and its underlying list
is the concatenation. -/
theorem vec_push_spec (result : alloc.vec.Vec Std.I64) (elem : Std.I64)
    (h : result.val.length + 1 ≤ Usize.max) :
    ∃ r : alloc.vec.Vec Std.I64, result.push elem = ok r ∧ r.val = result.val.concat elem := by
  have hsize : (decide ((result.val.length + 1 : Nat) ≤ U32.max) ||
      decide ((result.val.length + 1 : Nat) ≤ Usize.max)) = true := by
    have h2 : (result.val.length + 1 : Nat) ≤ Usize.max := h
    rw [Bool.or_eq_true]
    right
    rw [decide_eq_true_eq]
    exact h2
  unfold alloc.vec.Vec.push
  rw [dif_pos hsize]
  refine ⟨_, rfl, ?_⟩
  exact alloc.vec.Vec.from_val ((result.val).concat elem) _

/-- The index operation returns the element in bounds. -/
theorem vec_index_spec (right : alloc.vec.Vec Std.I64) (i : Std.Usize)
    (hi : (i : Nat) < right.val.length) :
    ∃ e : Std.I64, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) right i
      = ok e ∧ e = right.val.get ⟨(i : Nat), hi⟩ := by
  refine ⟨right.val.get ⟨(i : Nat), hi⟩, ?_, rfl⟩
  have this : (i : Nat) < right.val.length := hi
  have hget : right.slice[i]? = some (right.val.get ⟨(i : Nat), hi⟩) := by
    show right.val[(i : Nat)]? = some (right.val.get ⟨(i : Nat), hi⟩)
    exact List.getElem?_eq_getElem this
  show right.slice.index_usize i = _
  unfold Slice.index_usize
  rw [show right.slice[i]? = some (right.val.get ⟨(i : Nat), hi⟩) from hget]

/-- The body of `postorder_helper_loop` in the "continue" case. -/
theorem postorder_helper_loop_body_cont (result right : alloc.vec.Vec Std.I64)
    (i : Std.Usize) (hi : (i : Nat) < right.val.length)
    (hpush : result.val.length + 1 ≤ Usize.max)
    (hbound : (i : Nat) + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    ∃ (x : alloc.vec.Vec Std.I64) (j : Std.Usize) (e : Std.I64),
      postorder_helper_loop.body right result i =
        ok (cont (x, j)) ∧
        x.val = result.val.concat e ∧ e = right.val.get ⟨(i : Nat), hi⟩ ∧
        (j : Nat) = (i : Nat) + 1 := by
  unfold postorder_helper_loop.body
  have hlt : i < right.len := hi
  simp only [hlt, if_true]
  -- the do-block: index then push
  obtain ⟨e, hidx, he⟩ := vec_index_spec right i hi
  obtain ⟨r, hpush_eq, hval⟩ := vec_push_spec result e hpush
  have hadd := usize_add_one_ok i hbound
  refine ⟨r, Aeneas.Std.UScalar.ofNatCore ((i : Nat) + 1) (by exact hbound), e, ?_, ?_, he, ?_⟩
  · -- compute the do-block
    rw [hidx]
    simp only [bind_ok]
    rw [hpush_eq, hadd]
    simp only [bind_ok]
  · exact hval
  · exact uscalar_ofNatCore_toNat ((i : Nat) + 1) (by exact hbound)

/-- The body of `postorder_helper_loop` in the "done" case. -/
theorem postorder_helper_loop_body_done (result right : alloc.vec.Vec Std.I64)
    (i : Std.Usize) (hi : ¬ ((i : Nat) < right.val.length)) :
    postorder_helper_loop.body right result i = ok (done result) := by
  unfold postorder_helper_loop.body
  have hlt : ¬ i < right.len := hi
  simp only [hlt, if_false]

/-- Loop termination: for bounded vectors, the loop always finishes with `ok`. -/
theorem postorder_helper_loop_terminates (result right : alloc.vec.Vec Std.I64)
    (i : Std.Usize) (hlen : right.val.length ≤ Usize.max)
    (hinv : result.val.length + (right.val.length - (i : Nat)) ≤ Usize.max) :
    ∃ r : alloc.vec.Vec Std.I64,
      postorder_helper_loop result right i = ok r := by
  have main : ∀ (n : Nat) (a : alloc.vec.Vec Std.I64) (b : alloc.vec.Vec Std.I64)
      (k : Std.Usize), b.val.length ≤ Usize.max →
      a.val.length + (b.val.length - (k : Nat)) ≤ Usize.max →
      (b.val.length : Nat) - (k : Nat) ≤ n →
      ∃ r : alloc.vec.Vec Std.I64, postorder_helper_loop a b k = ok r := by
    intro n
    induction n with
    | zero =>
      intro a b k hlen hinv hmn
      have hge : ¬ ((k : Nat) < b.val.length) := by omega
      refine ⟨a, ?_⟩
      rw [postorder_helper_loop.eq_def]
      rw [std_loop_step]
      simp only
      rw [postorder_helper_loop_body_done a b k hge]
      simp only [bind_ok]
    | succ m ih =>
      intro a b k hlen hinv hmn
      by_cases hi : (k : Nat) < b.val.length
      · -- continue case
        have hpush : a.val.length + 1 ≤ Usize.max := by
          have h1 : 1 ≤ b.val.length - (k : Nat) := by omega
          omega
        have hknob : (k : Nat) < b.val.length := hi
        have hlenbits : b.val.length < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
          have := UScalar.hmax b.len
          rwa [alloc.vec.Vec.len_val] at this
        have hbound : (k : Nat) + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
          omega
        obtain ⟨x, j, e, hbody, hxval, he, hjval⟩ :=
          postorder_helper_loop_body_cont a b k hi hpush hbound
        have hxlen : x.val.length = a.val.length + 1 := by rw [hxval]; simp
        have hinvx : x.val.length + (b.val.length - (j : Nat)) ≤ Usize.max := by
          omega
        have hmn' : (b.val.length : Nat) - (j : Nat) ≤ m := by omega
        obtain ⟨r, hr⟩ := ih x b j hlen hinvx hmn'
        refine ⟨r, ?_⟩
        rw [postorder_helper_loop.eq_def, std_loop_step]
        simp only
        rw [hbody]
        simp only [bind_ok]
        exact hr
      · -- done case
        have hge : ¬ ((k : Nat) < b.val.length) := hi
        refine ⟨a, ?_⟩
        rw [postorder_helper_loop.eq_def]
        rw [std_loop_step]
        simp only
        rw [postorder_helper_loop_body_done a b k hge]
        simp only [bind_ok]
  exact main (right.val.length - (i : Nat)) result right i hlen hinv (le_refl _)

/-- Loop correctness: after the loop terminates with `ok r`, the vector built is
the original `result` followed by the remaining suffix of `right`. -/
theorem postorder_helper_loop_correct (result right : alloc.vec.Vec Std.I64)
    (i : Std.Usize) (hlen : right.val.length ≤ Usize.max)
    (hinv : result.val.length + (right.val.length - (i : Nat)) ≤ Usize.max) :
    ∀ n : Nat, (right.val.length : Nat) - (i : Nat) ≤ n →
      ∀ r : alloc.vec.Vec Std.I64,
        postorder_helper_loop result right i = ok r →
        vv r = vv result ++ (right.val.drop (i : Nat)).map (·.val) := by
  -- Generalize over the varying parameters so the IH is polymorphic.
  have main : ∀ (n : Nat) (a : alloc.vec.Vec Std.I64) (b : alloc.vec.Vec Std.I64)
      (k : Std.Usize), b.val.length ≤ Usize.max →
      a.val.length + (b.val.length - (k : Nat)) ≤ Usize.max →
      (b.val.length : Nat) - (k : Nat) ≤ n →
      ∀ r : alloc.vec.Vec Std.I64,
        postorder_helper_loop a b k = ok r →
        vv r = vv a ++ (b.val.drop (k : Nat)).map (·.val) := by
    intro n
    induction n with
    | zero =>
      intro a b k hlen hinv hmn r hr
      have hge : ¬ ((k : Nat) < b.val.length) := by omega
      rw [postorder_helper_loop.eq_def] at hr
      rw [std_loop_step] at hr
      simp only at hr
      rw [postorder_helper_loop_body_done a b k hge] at hr
      simp only [bind_ok, Result.ok.injEq] at hr
      subst hr
      have hdrop : b.val.drop (k : Nat) = [] := by
        apply List.drop_eq_nil_of_le
        omega
      rw [hdrop]; simp
    | succ m ih =>
      intro a b k hlen hinv hmn r hr
      rw [postorder_helper_loop.eq_def] at hr
      rw [std_loop_step] at hr
      simp only at hr
      by_cases hi : (k : Nat) < b.val.length
      · -- continue case
        have hpush : a.val.length + 1 ≤ Usize.max := by
          have h1 : 1 ≤ b.val.length - (k : Nat) := by omega
          omega
        have hknob : (k : Nat) < b.val.length := hi
        have hlenbits : b.val.length < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
          have := UScalar.hmax b.len
          rwa [alloc.vec.Vec.len_val] at this
        have hbound : (k : Nat) + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
          omega
        obtain ⟨x, j, e, hbody, hxval, he, hjval⟩ :=
          postorder_helper_loop_body_cont a b k hi hpush hbound
        rw [hbody] at hr
        simp only [bind_ok] at hr
        have hxinv : x.val.length + (b.val.length - (j : Nat)) ≤ Usize.max := by
          have hxlen : x.val.length = a.val.length + 1 := by
            rw [hxval]; simp
          omega
        have hmn' : (b.val.length : Nat) - (j : Nat) ≤ m := by
          omega
        have hrec := ih x b j hlen hxinv hmn' r hr
        rw [hrec]
        have hvx : vv x = vv a ++ [e.val] := by
          show x.val.map (fun y => y.val) = a.val.map (fun y => y.val) ++ [e.val]
          rw [hxval]
          simp [List.map_concat]
        rw [hvx]
        have hdrop_i : b.val.drop (k : Nat) = e :: b.val.drop ((k : Nat) + 1) := by
          have hd := List.drop_eq_getElem_cons (l := b.val) (i := (k : Nat)) hi
          rw [hd]
          congr 1
          rw [List.get_eq_getElem] at he
          exact he.symm
        rw [hdrop_i]
        simp [List.map_cons, hjval]
      · -- done case
        have hge : ¬ ((k : Nat) < b.val.length) := hi
        rw [postorder_helper_loop_body_done a b k hge] at hr
        simp only [bind_ok, Result.ok.injEq] at hr
        subst hr
        have hdrop : b.val.drop (k : Nat) = [] := by
          apply List.drop_eq_nil_of_le
          omega
        rw [hdrop]; simp
  intro n
  exact main n result right i hlen hinv

end Aegis.PostorderTraversal

end -- Aegis.PostorderSpec

/-!
# Specifications of `Aegis.PostorderTraversal.postorder_traversal`

LeetCode problem `binary-tree-postorder-traversal`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.PostorderTraversal

open Aegis.PostorderTraversal (Tree postorder_traversal postorder_helper postorder_helper_loop postorder_helper_loop.body)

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

open ControlFlow in
#print loop

/-- `postorder` length equals node count. -/
theorem postorder_length (t : Tree) : (postorder t).length = node_count t := by
  induction t with
  | Null => simp [postorder, node_count]
  | Node v l r ihl ihr =>
    simp only [postorder, node_count, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Combined termination and correctness of `postorder_helper`: for a constrained
tree `t`, the helper terminates with some vector `a` whose underlying list is
`postorder t`. -/
theorem postorder_helper_spec : ∀ (t : Tree), constraints t →
    ∃ a : alloc.vec.Vec Aeneas.Std.I64,
      postorder_helper t = ok a ∧ Aegis.PostorderTraversal.vv a = postorder t := by
  intro t
  induction t with
  | Null =>
    intro _
    refine ⟨alloc.vec.Vec.new Std.I64, ?_, rfl⟩
    rw [Aegis.PostorderTraversal.postorder_helper.eq_def]
  | Node v l rr ihl ihr =>
    intro ht
    have hcl : node_count l ≤ 100 := by
      have := ht.1; simp only [node_count] at this; omega
    have hcr : node_count rr ≤ 100 := by
      have := ht.1; simp only [node_count] at this; omega
    have hcl_r : node_count l + node_count rr ≤ 100 := by
      have h := ht.1
      simp only [node_count] at h
      omega
    have hcl' : constraints l := ⟨hcl, ht.2.2.2.1⟩
    have hcr' : constraints rr := ⟨hcr, ht.2.2.2.2⟩
    obtain ⟨rl, hL, hl'⟩ := ihl hcl'
    obtain ⟨rr0, hR, hr'⟩ := ihr hcr'
    have hrlen : rl.val.length = node_count l := by
      have := congrArg List.length hl'; simpa [Aegis.PostorderTraversal.vv, postorder_length] using this
    have hrrlen : rr0.val.length = node_count rr := by
      have := congrArg List.length hr'; simpa [Aegis.PostorderTraversal.vv, postorder_length] using this
    have hlen_bits : rr0.val.length ≤ Aeneas.Std.Usize.max := by
      have h1 : rr0.val.length ≤ 100 := by rw [hrrlen]; exact hcr
      exact le_trans h1 (Aegis.PostorderTraversal.small_le_usize_max 100 (le_refl 100))
    have hinv : rl.val.length + (rr0.val.length - (0 : Nat)) ≤ Aeneas.Std.Usize.max := by
      simp only [Nat.sub_zero]
      have h2 : rl.val.length + rr0.val.length ≤ 100 := by
        rw [hrlen, hrrlen]; exact hcl_r
      exact le_trans h2 (Aegis.PostorderTraversal.small_le_usize_max 100 (le_refl 100))
    obtain ⟨r1, hLoop⟩ := Aegis.PostorderTraversal.postorder_helper_loop_terminates
      rl rr0 0#usize hlen_bits hinv
    have hloopres := Aegis.PostorderTraversal.postorder_helper_loop_correct
      rl rr0 0#usize hlen_bits hinv (rr0.val.length) (le_refl _) r1 hLoop
    have hz : ((0#usize : Std.Usize) : Nat) = 0 := rfl
    rw [hz, List.drop_zero] at hloopres
    have hr1len : r1.val.length = node_count l + node_count rr := by
      have := congrArg List.length hloopres
      simp only [Aegis.PostorderTraversal.vv, List.length_append, List.length_map,
        List.length_nil] at this
      rw [hrlen, hrrlen] at this
      simpa [Aegis.PostorderTraversal.vv, postorder_length] using this
    obtain ⟨r2, hpush, hr2val⟩ := Aegis.PostorderTraversal.vec_push_spec r1 v (by
      have hu101 : (101 : Nat) ≤ Aeneas.Std.Usize.max := by
        have hmax : Aeneas.Std.Usize.max = 2 ^ System.Platform.numBits - 1 := by
          rw [Aegis.PostorderTraversal.usize_max_eq, Aegis.PostorderTraversal.usize_numBits_eq3]
        have h32 : 32 ≤ System.Platform.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> omega
        have hle : (2:Nat) ^ 32 ≤ 2 ^ System.Platform.numBits :=
          Nat.pow_le_pow_right (by norm_num) h32
        have h2p : (2:Nat) ^ 32 = 4294967296 := by norm_num
        rw [hmax]
        omega
      rw [hr1len]
      have := Aegis.PostorderTraversal.small_le_usize_max (node_count l + node_count rr) hcl_r
      omega)
    -- hpush : r1.push v = ok r2 ; the helper reduces to ok r2
    refine ⟨r2, ?_, ?_⟩
    · have hgoal : postorder_helper (Tree.Node v l rr)
          = (do let result ← postorder_helper l
                let right ← postorder_helper rr
                let result1 ← postorder_helper_loop result right 0#usize
                result1.push v) := Aegis.PostorderTraversal.postorder_helper.eq_def _
      rw [hgoal, hL, bind_ok, hR, bind_ok, hLoop, bind_ok]
      exact hpush
    · -- correctness of r2
      have hfinal : Aegis.PostorderTraversal.vv r2
          = Aegis.PostorderTraversal.vv r1 ++ [v.val] := by
        show r2.val.map (fun x => x.val) = r1.val.map (fun x => x.val) ++ [v.val]
        rw [hr2val]; simp
      rw [hfinal, hloopres, hl']
      show postorder l ++ Aegis.PostorderTraversal.vv rr0 ++ [v.val]
        = postorder l ++ postorder rr ++ [v.val]
      rw [hr']

/-- Correctness of `postorder_helper` (termination-free form). -/
theorem postorder_helper_correct : ∀ (t : Tree), constraints t →
    ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_helper t = ok r → Aegis.PostorderTraversal.vv r = postorder t := by
  intro t ht r hr
  obtain ⟨a, ha, hav⟩ := postorder_helper_spec t ht
  rw [ha] at hr
  have : a = r := by simpa using hr
  rw [← this]; exact hav

/-- Counting lemma: the number of occurrences of `x` in `postorder t` equals
`occur_count t x`. -/
theorem list_count_postorder (t : Tree) (x : ℤ) :
    list_count (postorder t) x = occur_count t x := by
  induction t with
  | Null => simp [list_count, postorder, occur_count]
  | Node v l r ihl ihr =>
    show (postorder l ++ postorder r ++ [v.val]).countP (fun y => decide (y = x))
      = occur_count (Tree.Node v l r) x
    simp only [occur_count]
    rw [List.countP_append, List.countP_append]
    have hv : ([v.val]).countP (fun y => decide (y = x)) = (if v.val = x then 1 else 0) := by
      simp [List.countP_cons]
    have hlr : (postorder l).countP (fun y => decide (y = x)) = occur_count l x := ihl
    have hrr : (postorder r).countP (fun y => decide (y = x)) = occur_count r x := ihr
    rw [hv, hlr, hrr]
    ring

/-- Whenever the function returns a result r, for every integer x, the number of indices i with 0 <= i < len(r) and r[i] = x equals the number of Node occurrences in root whose stored value is x, counted with multiplicity.
  Preconditions: The finite Tree root satisfies the problem constraints: it contains at most 100 Node constructors, and every stored value v satisfies -100 <= v <= 100. -/
theorem spec_5 (root : Tree) (hroot : constraints root) :
    ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r →
        ∀ x : ℤ, list_count (vec_vals r) x = occur_count root x := by
  intro r hr x
  have hcorrect : Aegis.PostorderTraversal.vv r = postorder root :=
    postorder_helper_correct root hroot r hr
  have hvv : vec_vals r = postorder root := hcorrect
  rw [hvv, list_count_postorder]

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
