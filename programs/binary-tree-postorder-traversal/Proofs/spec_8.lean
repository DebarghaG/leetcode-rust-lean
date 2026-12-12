import Aegis.PostorderTraversal.Code.Funs

/-
Proof of `spec_8` (binary-tree-postorder-traversal).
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

open Aegis.PostorderTraversal (Tree postorder_traversal postorder_helper)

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

end AegisSpec.PostorderTraversal

section -- inlined from Aegis.PostorderTerm

namespace AegisSpec.PostorderTerm

open Aegis.PostorderTraversal Aeneas Aeneas.Std Result

/-- Number of nodes in a tree (mirrors `AegisSpec.PostorderTraversal.node_count`). -/
def nodeCount : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + nodeCount l + nodeCount r

/-- Any `Usize` value is bounded by `Usize.rMax`. -/
theorem usize_le_rMax (u : Aeneas.Std.Usize) : (u : ℕ) ≤ Aeneas.Std.Usize.rMax := by
  have h : (u : ℕ) < 2 ^ System.Platform.numBits := u.bv.isLt
  unfold Aeneas.Std.Usize.rMax
  omega

/-- The coercion of a `Usize` to `ℕ` equals the `toNat` of its bit vector. -/
theorem usize_val_eq (u : Aeneas.Std.Usize) : (u : ℕ) = u.bv.toNat := rfl

/-- Adding two `Usize` values whose sum is bounded succeeds. -/
theorem usize_add_ok (i j : Aeneas.Std.Usize)
    (h : (i : ℕ) + (j : ℕ) ≤ Aeneas.Std.Usize.rMax) :
    ∃ k : Aeneas.Std.Usize, Aeneas.Std.UScalar.add i j = ok k ∧ (k : ℕ) = (i : ℕ) + (j : ℕ) := by
  have hlt : (i : ℕ) + (j : ℕ) < 2 ^ System.Platform.numBits := by
    unfold Aeneas.Std.Usize.rMax at h
    have hpow : 1 ≤ 2 ^ System.Platform.numBits := Nat.one_le_two_pow
    omega
  have hbits : (i : ℕ) + (j : ℕ) < 2 ^ (Aeneas.Std.UScalarTy.Usize.numBits) := by
    have heq : (2 : ℕ) ^ (Aeneas.Std.UScalarTy.Usize.numBits) = 2 ^ System.Platform.numBits := by
      congr 1
    rw [heq]; exact hlt
  have hbounds : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize ((i : ℕ) + (j : ℕ)) = true := by
    show decide ((i : ℕ) + (j : ℕ) < 2 ^ _) = true
    rw [decide_eq_true_eq]; exact hbits
  refine ⟨Aeneas.Std.UScalar.ofNatCore ((i : ℕ) + (j : ℕ)) hbits, ?_, ?_⟩
  · show Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize ((i : ℕ) + (j : ℕ)) = ok _
    rw [Aeneas.Std.UScalar.tryMk.eq_def]
    rw [Aeneas.Std.UScalar.tryMkOpt]
    rw [dif_pos hbounds]
    rfl
  · exact Aeneas.Std.UScalar.ofNatCore_val_eq _

/-- The value of `U32.max` as a `ℕ`. -/
theorem u32_max_eq : (U32.max : ℕ) = 4294967295 := by
  have h := U32.numBits_eq
  norm_num [U32.max, h]

/-- In-bounds indexing of a `Vec` returns `ok`. -/
theorem index_ok (right : alloc.vec.Vec I64) (i : Usize) (h : i < right.len) :
    ∃ v, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice I64) right i = ok v := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
  simp only []
  rw [Slice.index_usize.eq_def]
  have hlen : (↑i : ℕ) < right.val.length := by
    simpa using h
  have hslice : right.slice[i]? = some (right.val[(↑i : ℕ)]) := by
    show right.val[(↑i : ℕ)]? = some (right.val[(↑i : ℕ)])
    exact List.getElem?_eq_getElem hlen
  rw [hslice]
  exact ⟨right.val[(↑i : ℕ)], rfl⟩

/-- The maximum representable `Usize` value is at least `4294967295`. -/
theorem usize_max_ge : (4294967295 : ℕ) ≤ Aeneas.Std.Usize.max := by
  rw [show Aeneas.Std.Usize.max = 2 ^ System.Platform.numBits - 1 from by
    rw [Aeneas.Std.Usize.max_def, Aeneas.Std.Usize.numBits_eq]]
  have h := System.Platform.le_numBits
  have hpow : (2:ℕ)^32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at hpow ⊢
  omega

theorem push_length_ok (v : I64) (x : alloc.vec.Vec I64)
    (hb : x.val.length + 1 ≤ Usize.max) :
    ∃ r, x.push v = ok r ∧ r.val.length = x.val.length + 1 := by
  rw [alloc.vec.Vec.push.eq_def]
  have hcond : (decide ((x.val.length + 1) ≤ U32.max) || decide ((x.val.length + 1) ≤ Usize.max)) = true := by
    have h2 : decide ((x.val.length + 1) ≤ Usize.max) = true := by
      simp only [decide_eq_true_eq]; exact hb
    rw [Bool.or_eq_true]; exact Or.inr h2
  simp only [hcond, dif_pos]
  have hbconcat : (x.val.concat v).length ≤ Usize.max := by
    rw [List.length_concat]; exact hb
  refine ⟨alloc.vec.Vec.from (x.val.concat v) hbconcat, rfl, ?_⟩
  show (alloc.vec.Vec.from (x.val.concat v) hbconcat).val.length = x.val.length + 1
  show ((alloc.vec.Vec.from (x.val.concat v) hbconcat : alloc.vec.Vec I64)).val.length = x.val.length + 1
  show (Slice.from (x.val.concat v) _).length = x.val.length + 1
  show (↑(Slice.from (x.val.concat v) _) : List I64).length = x.val.length + 1
  rw [Slice.from_val]
  rw [List.length_concat]

/-- If `x.push v = ok r`, then `r` has length `x.val.length + 1`. -/
theorem push_eq_length (v : I64) (x : alloc.vec.Vec I64) (r : alloc.vec.Vec I64)
    (h : x.push v = ok r) : r.val.length = x.val.length + 1 := by
  rw [alloc.vec.Vec.push.eq_def] at h
  by_cases hcond : (decide ((x.val.length + 1) ≤ U32.max)
      || decide ((x.val.length + 1) ≤ Usize.max)) = true
  · rw [dif_pos hcond] at h
    have heq := ok_injective h
    have hval : r.val = x.val.concat v := by
      rw [← heq]; exact alloc.vec.Vec.from_val _ _
    rw [hval, List.length_concat]
  · rw [dif_neg hcond] at h
    exact absurd h (by simp)

theorem push_ok (v : alloc.vec.Vec I64) (x : I64) (hb : v.val.length + 1 ≤ 4294967295) :
    ∃ r, v.push x = ok r := by
  rw [alloc.vec.Vec.push.eq_def]
  have hcond : (decide ((v.val.length + 1) ≤ U32.max) || decide ((v.val.length + 1) ≤ Usize.max)) = true := by
    have h1 : decide ((v.val.length + 1) ≤ U32.max) = true := by
      simp only [decide_eq_true_eq]
      have h : (U32.max : ℕ) = 4294967295 := by
        have hb := U32.numBits_eq
        norm_num [U32.max, hb]
      rw [h]; omega
    rw [Bool.or_eq_true]; exact Or.inl h1
  simp only [hcond]
  exact ⟨_, rfl⟩

/-- The loop copies `right` into `result` and terminates with `ok`. -/
theorem loop_ok (result right : alloc.vec.Vec I64) (i : Aeneas.Std.Usize) (n : ℕ)
    (hn : (i : ℕ) + n = right.val.length)
    (hbound : result.val.length + n ≤ 4294967295) :
    ∃ r, postorder_helper_loop result right i = ok r ∧
      r.val.length = result.val.length + n := by
  induction n generalizing result i with
  | zero =>
    have hge : ¬ (i < right.len) := by
      intro hlt
      have : (i : ℕ) < right.val.length := by simpa using hlt
      omega
    refine ⟨result, ?_, ?_⟩
    · show loop (fun (r, i1) => postorder_helper_loop.body right r i1) (result, i) = ok _
      rw [Aeneas.Std.loop.eq_def]
      simp only [postorder_helper_loop.body.eq_def, if_neg hge]
      simp only [bind_ok]
    · show result.val.length + 0 = result.val.length + 0
      rfl
  | succ k ih =>
    have hlt : (i : ℕ) < right.val.length := by omega
    have hltlen : i < right.len := by simpa using hlt
    obtain ⟨v, hiv⟩ := index_ok right i hltlen
    have hr1 : 1 ≤ right.val.length := by omega
    obtain ⟨result1, hrp⟩ := push_ok result v (by omega)
    have hrlen : right.val.length ≤ Aeneas.Std.Usize.rMax := by
      have h := usize_le_rMax right.len
      have he : (right.len : ℕ) = right.val.length := by rfl
      omega
    have hib : (i : ℕ) + 1 ≤ Aeneas.Std.Usize.rMax := by
      have : (i : ℕ) < right.val.length := hlt
      omega
    have hcmax : (1 : ℕ) ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
      show (1 : ℕ) ≤ Aeneas.Std.U32.rMax
      unfold Aeneas.Std.U32.rMax
      norm_num
    obtain ⟨i3, hia, hi3val⟩ := usize_add_ok i (Aeneas.Std.Usize.ofNat 1 hcmax) (by
      simpa using hib)
    have hstep : postorder_helper_loop result right i
        = postorder_helper_loop result1 right i3 := by
      show loop (fun (r, i1) => postorder_helper_loop.body right r i1) (result, i)
          = loop (fun (r, i1) => postorder_helper_loop.body right r i1) (result1, i3)
      conv_lhs => rw [Aeneas.Std.loop.eq_def]
      simp only [postorder_helper_loop.body.eq_def, if_pos hltlen]
      rw [hiv]
      simp only [bind_ok]
      rw [hrp]
      simp only [bind_ok]
      rw [show (i + 1#usize : Aeneas.Std.Result Aeneas.Std.Usize) = ok i3 from hia]
      simp only [bind_ok]
    have hone : ((Aeneas.Std.Usize.ofNat 1 hcmax) : ℕ) = 1 := by
      simp
    have hn' : (i3 : ℕ) + k = right.val.length := by
      rw [hi3val, hone]; omega
    have hlen1 : result1.val.length = result.val.length + 1 :=
      push_eq_length v result result1 hrp
    have hbound' : result1.val.length + k ≤ 4294967295 := by
      omega
    obtain ⟨r, hr, hrLen⟩ := ih result1 i3 hn' hbound'
    refine ⟨r, by rw [hstep, hr], ?_⟩
    rw [hrLen, hlen1]; omega

/-- `postorder_helper` returns `ok r` with `r` having length `node_count t`,
    for any tree with at most 100 nodes. -/
theorem helper_ok (t : Tree) (h : nodeCount t ≤ 100) :
    ∃ r, postorder_helper t = ok r ∧ r.val.length = nodeCount t := by
  induction t with
  | Null =>
    refine ⟨alloc.vec.Vec.new I64, ?_, ?_⟩
    · show postorder_helper Tree.Null = ok _
      unfold postorder_helper
      simp only []
    · show (alloc.vec.Vec.new I64).val.length = nodeCount Tree.Null
      rfl
  | Node v l res ihl ihr =>
    have hlc : nodeCount l ≤ 100 := by
      have : nodeCount (Tree.Node v l res) = 1 + nodeCount l + nodeCount res := rfl
      omega
    have hrc : nodeCount res ≤ 100 := by
      have : nodeCount (Tree.Node v l res) = 1 + nodeCount l + nodeCount res := rfl
      omega
    obtain ⟨rl, hrl, hrlen⟩ := ihl hlc
    obtain ⟨rr, hrr, hrrlen⟩ := ihr hrc
    have hbound : rl.val.length + nodeCount res ≤ 4294967295 := by
      have he : nodeCount (Tree.Node v l res) = 1 + nodeCount l + nodeCount res := rfl
      omega
    have hn : (0 : ℕ) + nodeCount res = rr.val.length := by
      omega
    obtain ⟨result1, hr1, hlen_loop⟩ := loop_ok rl rr 0#usize (nodeCount res) hn hbound
    have hpushbound : result1.val.length + 1 ≤ 4294967295 := by
      have he : nodeCount (Tree.Node v l res) = 1 + nodeCount l + nodeCount res := rfl
      omega
    obtain ⟨r, hrpush⟩ := push_ok result1 v hpushbound
    refine ⟨r, ?_, ?_⟩
    · have hdef : postorder_helper (Tree.Node v l res)
          = postorder_helper l >>= fun result =>
              postorder_helper res >>= fun right =>
                postorder_helper_loop result right 0#usize >>= fun result1 =>
                  result1.push v := by
            simp only [postorder_helper]; rfl
      rw [hdef, hrl, hrr]
      rw [show (ok rl >>= fun result =>
            ok rr >>= fun right =>
              postorder_helper_loop result right 0#usize >>= fun result1 => result1.push v)
          = (ok rr >>= fun right =>
              postorder_helper_loop rl right 0#usize >>= fun result1 => result1.push v) from
            Aeneas.Std.bind_ok rl _]
      rw [show (ok rr >>= fun right =>
              postorder_helper_loop rl right 0#usize >>= fun result1 => result1.push v)
          = (postorder_helper_loop rl rr 0#usize >>= fun result1 => result1.push v) from
            Aeneas.Std.bind_ok rr _]
      rw [hr1, show (ok result1 >>= fun result1 => result1.push v)
            = result1.push v from Aeneas.Std.bind_ok result1 _, hrpush]
    · show r.val.length = nodeCount (Tree.Node v l res)
      have hlen : r.val.length = result1.val.length + 1 := push_eq_length v result1 r hrpush
      have hlen2 : result1.val.length = rl.val.length + nodeCount res := hlen_loop
      have he : nodeCount (Tree.Node v l res) = 1 + nodeCount l + nodeCount res := rfl
      rw [hlen, hlen2, hrlen, he]; omega

end AegisSpec.PostorderTerm

end -- Aegis.PostorderTerm

namespace AegisSpec.PostorderTraversal
open Aegis.PostorderTraversal (Tree postorder_traversal postorder_helper)

theorem spec_8 (root : Tree) (hroot : constraints root) :
    ∃ r : alloc.vec.Vec Aeneas.Std.I64, postorder_traversal root = ok r := by
  have heq : ∀ t : Tree, AegisSpec.PostorderTerm.nodeCount t = node_count t := by
    intro t; induction t with
    | Null => rfl
    | Node v l r ihl ihr => simp only [AegisSpec.PostorderTerm.nodeCount, node_count]; rw [ihl, ihr]
  have hcount : AegisSpec.PostorderTerm.nodeCount root ≤ 100 := by
    rw [heq]; exact hroot.1
  obtain ⟨r, hr, _⟩ := AegisSpec.PostorderTerm.helper_ok root hcount
  refine ⟨r, ?_⟩
  have hdef : postorder_traversal root = postorder_helper root := rfl
  rw [hdef, hr]



theorem spec_8_neg :
    ¬ (∀ (root : Tree) (hroot : constraints root), ∃ r : alloc.vec.Vec Aeneas.Std.I64, postorder_traversal root = ok r) := by
  sorry

end AegisSpec.PostorderTraversal
