import Aegis.PostorderTraversal.Code.Funs

/-
Proof of `spec_6` (binary-tree-postorder-traversal).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.PostorderTraversal.Correctness

/-!
# Correctness of `postorder_helper`

This module proves that `postorder_helper t` produces a vector whose list of
values equals `postorder t`.
-/

open Aeneas Aeneas.Std Result ControlFlow

open Aeneas.Data.ListN

namespace Aegis.PostorderTraversal

namespace PostorderCorrectness

/-- A monadic bind that yields `ok b` must have come from an `ok` first
value. -/
theorem bind_ok_elim {α β : Type} (x : Result α) (f : α → Result β) (b : β)
    (h : x >>= f = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x with
  | ret a => exact ⟨a, rfl, by rw [bind_tc_ok] at h; exact h⟩
  | div => simp at h
  | vis i => cases i; simp at h

/-- Round-trip: coercing `from l h` back to a list gives `l`. -/
theorem from_coe (l : List Std.I64) (h : l.length ≤ Usize.max) :
    ((Aeneas.Std.alloc.vec.Vec.from l h).val : List Std.I64) = l := by
  show Aeneas.Std.Slice.val (Aeneas.Std.Slice.from l h) = l
  unfold Aeneas.Std.Slice.val Aeneas.Std.Slice.from
  induction l with
  | nil => rfl
  | cons a l' ih =>
    have h' : l'.length ≤ Usize.max := by
      have : (a :: l').length = l'.length + 1 := rfl
      omega
    show a :: (ListN.fromList l').toList = a :: l'
    rw [ih h']

/-- Semantics of `push`: whenever it succeeds, the resulting list is the
concatenation, regardless of the (implicit) size condition. -/
theorem push_sem (v : alloc.vec.Vec Std.I64) (x : Std.I64)
    (r : alloc.vec.Vec Std.I64) (hr : alloc.vec.Vec.push v x = ok r) :
    (r.val : List Std.I64) = (v.val : List Std.I64).concat x := by
  unfold Aeneas.Std.alloc.vec.Vec.push at hr
  simp only [] at hr
  by_cases hb : (decide (((v.val : List Std.I64).length + 1) ≤ U32.max) ||
            decide (((v.val : List Std.I64).length + 1) ≤ Usize.max)) = true
  · rw [dif_pos hb] at hr
    have hr' := (ok.injEq (α := alloc.vec.Vec Std.I64)).mp hr
    subst hr'
    exact from_coe ((v.val : List Std.I64).concat x) _
  · rw [dif_neg hb] at hr
    exact absurd hr (by simp)

/-- Read semantics: a `Vec` index lookup is list indexing by `toNat`. -/
theorem read_sem (w : alloc.vec.Vec Std.I64) (i : Std.Usize) :
    ((w.val : List Std.I64))[Aeneas.Std.UScalar.val i]? = w.val[i]? := rfl

/-- Length of a `Vec` as a natural number. -/
theorem len_sem (w : alloc.vec.Vec Std.I64) :
    (w.val.length : Nat) = (w.val : List Std.I64).length := rfl

/-- In-bounds semantics of the slice index used in the loop body. -/
theorem index_sem_inbounds (w : alloc.vec.Vec Std.I64) (i : Std.Usize)
    (h : i.val < (w.val : List Std.I64).length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) w i
      = ok ((w.val : List Std.I64)[i.val]) := by
  have hq : (w.val : List Std.I64)[i.val]? = some ((w.val : List Std.I64)[i.val]) :=
    List.getElem?_eq_getElem h
  show Aeneas.Std.Slice.index_usize w.slice i = _
  unfold Aeneas.Std.Slice.index_usize
  have hqs : (w.slice)[i]? = some ((w.val : List Std.I64)[i.val]) := by
    show (w.val : List Std.I64)[i.val]? = some ((w.val : List Std.I64)[i.val])
    exact hq
  rw [hqs]

/-- `cMax` of `Usize` is `2^32 - 1`. -/
theorem cMax_Usize_eq :
    Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize = 2 ^ 32 - 1 := by
  simp only [Aeneas.Std.UScalar.cMax, Aeneas.Std.UScalar.rMax, Aeneas.Std.U32.rMax]
  norm_num

/-- The number of bits of `Usize` is at least `32`. -/
theorem numBits_ge :
    (2:ℕ) ^ 32 ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
  apply Nat.pow_le_pow_right (by norm_num)
  show 32 ≤ Aeneas.Std.UScalarTy.Usize.numBits
  have : Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits := by rfl
  rw [this]
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem val_ofNatCore (n : ℕ) (h : n < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    Aeneas.Std.UScalar.val (Aeneas.Std.UScalar.ofNatCore n h) = n := rfl

theorem val_ofNat (n : ℕ) (h : n ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize) :
    Aeneas.Std.UScalar.val (Aeneas.Std.UScalar.ofNat n h) = n := rfl

/-- Adding `1` to a `Usize` whose value is bounded computes as expected. -/
theorem uscalar_add_one (i : Std.Usize)
    (h : Aeneas.Std.UScalar.val i + 1 ≤ 2 ^ 32 - 1) :
    i + (1#usize) = ok (Aeneas.Std.UScalar.ofNatCore (Aeneas.Std.UScalar.val i + 1)
      (by
        have hng := numBits_ge
        have h32 : (2:ℕ) ^ 32 = 4294967296 := by norm_num
        omega)) := by
  show Aeneas.Std.UScalar.add i (Aeneas.Std.UScalar.ofNat 1 _) = _
  unfold Aeneas.Std.UScalar.add
  show Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize
      (Aeneas.Std.UScalar.val i + Aeneas.Std.UScalar.val (Aeneas.Std.UScalar.ofNat 1 _)) = _
  rw [val_ofNat]
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hlt : Aeneas.Std.UScalar.val i + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have hng := numBits_ge
    have h32 : (2:ℕ) ^ 32 = 4294967296 := by norm_num
    omega
  have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize
      (Aeneas.Std.UScalar.val i + 1) = true := decide_eq_true_eq.mpr hlt
  simp only [hb, dif_pos]
  rfl

/-- Correctness of the loop: it appends the suffix of `w` starting at `i`. -/
theorem loop_correct : ∀ (m : Nat) (s w : alloc.vec.Vec Std.I64) (i : Std.Usize)
    (res : alloc.vec.Vec Std.I64),
    (w.val : List Std.I64).length - i.val = m →
    (w.val : List Std.I64).length ≤ 100 →
    postorder_helper_loop s w i = ok res →
    (res.val : List Std.I64) = (s.val : List Std.I64) ++ (w.val : List Std.I64).drop i.val := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s w i res hm hbound hloop
    -- unfold one step
    conv_lhs at hloop => rw [postorder_helper_loop.eq_1]
    unfold Aeneas.Std.loop at hloop
    simp only [] at hloop
    rw [postorder_helper_loop.body.eq_def] at hloop
    simp only [] at hloop
    by_cases hc : i < w.len
    · -- in-bounds: step case
      rw [if_pos hc] at hloop
      -- i.val < w.val.length
      have hib : i.val < (w.val : List Std.I64).length := Nat.lt_of_succ_le hc
      -- the index succeeds
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) w i
          = ok ((w.val : List Std.I64)[i.val]) := index_sem_inbounds w i hib
      rw [hidx] at hloop
      simp only [bind_ok] at hloop
      -- now: (push s i2 >>= fun result1 => (i+1#usize) >>= fun i3 => ok (cont (result1,i3)))
      --      >>= fun r => match r with ... = ok res
      -- push must succeed else whole thing is error
      -- case split on whether push succeeds
      by_cases hb : (decide (((s.val : List Std.I64).length + 1) ≤ U32.max) ||
                decide (((s.val : List Std.I64).length + 1) ≤ Usize.max)) = true
      · -- push succeeds
        set result1 := Aeneas.Std.alloc.vec.Vec.from
          ((s.val : List Std.I64).concat ((w.val : List Std.I64)[i.val])) _ with hres1
        rw [show alloc.vec.Vec.push s ((w.val : List Std.I64)[i.val]) = ok result1 from by
          unfold Aeneas.Std.alloc.vec.Vec.push
          rw [dif_pos hb]] at hloop
        simp only [bind_ok] at hloop
        -- now the add step
        have hadd_bound : Aeneas.Std.UScalar.val i + 1 ≤ 2 ^ 32 - 1 := by
          have : i.val ≤ 100 := by omega
          have h32 : (2:ℕ) ^ 32 = 4294967296 := by norm_num
          omega
        by_cases hbadd : (decide (Aeneas.Std.UScalar.val i + 1 <
            2 ^ Aeneas.Std.UScalarTy.Usize.numBits)) = true
        · -- add succeeds
          rw [show i + (1#usize) = ok (Aeneas.Std.UScalar.ofNatCore
              (Aeneas.Std.UScalar.val i + 1) (by
                have hng := numBits_ge
                have h32' : (2:ℕ) ^ 32 = 4294967296 := by norm_num
                omega)) from uscalar_add_one i hadd_bound] at hloop
          simp only [bind_ok] at hloop
          -- now: postorder_helper_loop result1 w (ofNatCore ...) = ok res
          set i3 : Std.Usize := Aeneas.Std.UScalar.ofNatCore
            (Aeneas.Std.UScalar.val i + 1) (by
              have hng := numBits_ge
              have h32' : (2:ℕ) ^ 32 = 4294967296 := by norm_num
              omega) with hi3
          have hval_i3 : i3.val = i.val + 1 := val_ofNatCore _ _
          -- apply IH
          have hm' : (w.val : List Std.I64).length - i3.val = m - 1 := by
            rw [hval_i3]; omega
          have hlt : m - 1 < m := by omega
          have key := ih (m - 1) hlt result1 w i3 res hm' (by
            -- w.length ≤ 100
            exact hbound) hloop
          -- key : res = result1 ++ w.drop i3.val
          -- result1.val = s.val.concat (w[i]) = s.val ++ [w[i]]
          have hr1 : (result1.val : List Std.I64) = (s.val : List Std.I64).concat ((w.val : List Std.I64)[i.val]) := by
            rw [hres1]; exact from_coe _ _
          rw [hr1] at key
          -- goal: res = s ++ w.drop i.val
          rw [key, hval_i3, List.concat_eq_append, List.append_assoc]
          -- s ++ ([w[i]] ++ w.drop (i+1)) = s ++ w.drop i
          congr 1
          exact List.getElem_cons_drop hib
        · -- add fails: error, contradiction
          have hb1 : (1:ℕ) ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
            rw [cMax_Usize_eq]; norm_num
          have hadd_eq : i + (1#usize) = Aeneas.Std.UScalar.add i
              (Aeneas.Std.UScalar.ofNat 1 hb1) := rfl
          have hbadd2 : ¬ (Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize
              (Aeneas.Std.UScalar.val i + Aeneas.Std.UScalar.val (Aeneas.Std.UScalar.ofNat
                (ty := Aeneas.Std.UScalarTy.Usize) 1 hb1)) = true) := by
            rw [decide_eq_true_eq, val_ofNat]
            exact not_not.mp (by simpa using hbadd)
          rw [hadd_eq] at hloop
          unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
            at hloop
          rw [dif_neg hbadd2] at hloop
          simp at hloop
      · -- push fails: whole block is error, contradiction with ok res
        rw [show alloc.vec.Vec.push s ((w.val : List Std.I64)[i.val]) = _ from by
          unfold Aeneas.Std.alloc.vec.Vec.push
          rw [dif_neg hb]] at hloop
        simp at hloop
    · -- out-of-bounds: base case, res = s
      rw [if_neg hc] at hloop
      simp only [bind_ok] at hloop
      have hrs : res = s := by
        exact ((ok.injEq (α := alloc.vec.Vec Std.I64)).mp hloop).symm
      subst hrs
      have hdrop : (w.val : List Std.I64).drop i.val = [] := by
        apply List.drop_eq_nil_of_le
        rw [not_lt] at hc
        exact hc
      rw [hdrop, List.append_nil]

end PostorderCorrectness

end Aegis.PostorderTraversal

end -- Aegis.PostorderTraversal.Correctness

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

open Aegis.PostorderTraversal.PostorderCorrectness in
/-- Length correctness of `postorder_helper`: the vector it produces has length
equal to `node_count t`. -/
theorem helper_length (t : Tree) :
    ∀ (r : alloc.vec.Vec Aeneas.Std.I64) (_hroot : constraints t),
      postorder_helper t = ok r →
        r.val.length = node_count t := by
  induction t with
  | Null =>
    intro r _hroot hr
    rw [show postorder_helper Tree.Null = ok (alloc.vec.Vec.new Std.I64) by
      unfold postorder_helper; rfl] at hr
    have hr' : r = alloc.vec.Vec.new Std.I64 :=
      (ok.injEq (α := alloc.vec.Vec Aeneas.Std.I64)).mp hr.symm
    subst hr'
    rfl
  | Node v l rt ihl ihr =>
    intro r hroot hr
    rw [postorder_helper.eq_def (Tree.Node v l rt)] at hr
    simp only [] at hr
    obtain ⟨result, hl, hr1⟩ := bind_ok_elim (postorder_helper l) _ r hr
    obtain ⟨right, hr', hr2⟩ := bind_ok_elim (postorder_helper rt) _ r hr1
    obtain ⟨result1, hloop, hpush⟩ := bind_ok_elim _ _ r hr2
    have hcl : constraints l := ⟨by
      have hc : node_count (Tree.Node v l rt) ≤ 100 := hroot.1
      simp only [node_count] at hc; omega, hroot.2.2.2.1⟩
    have hcr : constraints rt := ⟨by
      have hc : node_count (Tree.Node v l rt) ≤ 100 := hroot.1
      simp only [node_count] at hc; omega, hroot.2.2.2.2⟩
    have hl_l := ihl result hcl hl
    have hl_r := ihr right hcr hr'
    have hbound : (right.val : List Aeneas.Std.I64).length ≤ 100 := by
      have hc : node_count (Tree.Node v l rt) ≤ 100 := hroot.1
      simp only [node_count] at hc
      omega
    -- length of result1 = length of result + length of right (loop appends whole w since i = 0)
    have hloop_len : result1.val.length = result.val.length + right.val.length := by
      have hlc :=
        Aegis.PostorderTraversal.PostorderCorrectness.loop_correct
          (right.val.length) result right (0#usize) result1
          (by simp) hbound hloop
      -- hlc : result1.val = result.val ++ right.val.drop (0#usize).val
      have hz : ((0#usize) : Std.Usize).val = 0 := rfl
      rw [hz, List.drop_zero] at hlc
      rw [hlc, List.length_append]
    have hpush_len : r.val.length = result1.val.length + 1 := by
      have hpv := push_sem result1 v r hpush
      -- hpv : r.val = result1.val.concat v
      rw [show r.val = result1.val.concat v from hpv]
      simp [List.concat_eq_append]
    have hgoal : r.val.length = 1 + node_count l + node_count rt := by
      omega
    rw [show node_count (Tree.Node v l rt) = 1 + node_count l + node_count rt from rfl]
    exact hgoal

open Aegis.PostorderTraversal.PostorderCorrectness in
/-- Correctness of `postorder_helper`: the vector it produces, read as a list of
values, is exactly `postorder t`. -/
theorem helper_correct (t : Tree) :
    ∀ (r : alloc.vec.Vec Aeneas.Std.I64) (_hroot : constraints t),
      postorder_helper t = ok r →
        (r.val : List Aeneas.Std.I64).map (fun x => x.val) = postorder t := by
  induction t with
  | Null =>
    intro r _hroot hr
    rw [show postorder_helper Tree.Null = ok (alloc.vec.Vec.new Std.I64) by
      unfold postorder_helper; rfl] at hr
    have hr' : r = alloc.vec.Vec.new Std.I64 :=
      (ok.injEq (α := alloc.vec.Vec Aeneas.Std.I64)).mp hr.symm
    subst hr'
    rfl
  | Node v l rt ihl ihr =>
    intro r hroot hr
    rw [postorder_helper.eq_def (Tree.Node v l rt)] at hr
    simp only [] at hr
    -- the outer bind must come from an `ok`
    obtain ⟨result, hl, hr1⟩ := bind_ok_elim (postorder_helper l) _ r hr
    -- the inner bind (helper rt) must also come from an `ok`
    obtain ⟨right, hr', hr2⟩ := bind_ok_elim (postorder_helper rt) _ r hr1
    -- now hr2 : postorder_helper_loop result right 0#usize >>= fun result1 => push result1 v = ok r
    obtain ⟨result1, hloop, hpush⟩ := bind_ok_elim _ _ r hr2
    -- bounds: length of right = node_count rt ≤ 100
    have hcr : constraints rt := ⟨by
      have hc : node_count (Tree.Node v l rt) ≤ 100 := hroot.1
      simp only [node_count] at hc; omega, hroot.2.2.2.2⟩
    have hlen_r : right.val.length = node_count rt := helper_length rt right hcr hr'
    have hbound : (right.val : List Aeneas.Std.I64).length ≤ 100 := by
      have hc : node_count (Tree.Node v l rt) ≤ 100 := hroot.1
      simp only [node_count] at hc
      omega
    -- loop correctness: result1.val = result.val ++ right.val.drop 0
    have hloop_correct :=
      Aegis.PostorderTraversal.PostorderCorrectness.loop_correct
        ((right.val : List Aeneas.Std.I64).length) result right (0#usize) result1
        (by simp) hbound hloop
    -- constraints on subtrees
    have hcl : constraints l := by
      refine ⟨?_, hroot.2.2.2.1⟩
      have hc : node_count (Tree.Node v l rt) ≤ 100 := hroot.1
      simp only [node_count] at hc
      omega
    have hcr : constraints rt := by
      refine ⟨?_, hroot.2.2.2.2⟩
      have hc : node_count (Tree.Node v l rt) ≤ 100 := hroot.1
      simp only [node_count] at hc
      omega
    -- values of result and right
    have hres_l := ihl result hcl hl
    have hres_r := ihr right hcr hr'
    -- push semantics
    have hpush_val := push_sem result1 v r hpush
    -- simplify loop drop index
    have hz : ((0#usize) : Std.Usize).val = 0 := rfl
    rw [hz, List.drop_zero] at hloop_correct
    -- assemble the mapped list
    rw [show r.val = result1.val.concat v from hpush_val]
    rw [List.concat_eq_append, List.map_append]
    rw [hloop_correct, List.map_append, hres_l, hres_r]
    rfl

/-- The length of `postorder t` equals `node_count t`. -/
theorem postorder_length (t : Tree) : (postorder t).length = node_count t := by
  cases t with
  | Null => rfl
  | Node v l r =>
    have hl := postorder_length l
    have hr := postorder_length r
    simp only [postorder, node_count, List.length_append, List.length_cons,
      List.length_nil]
    omega

open Aegis.PostorderTraversal.PostorderCorrectness in
/-- Define node_count(Null) = 0, node_count(Node(a, A, B)) = 1 + node_count(A) + node_count(B), postorder(Null) = [], and postorder(Node(a, A, B)) = postorder(A) concatenated with postorder(B) concatenated with [a]. Whenever the function returns a result r, if root = Node(v, L, R), then len(r) >= node_count(L), and for every i with 0 <= i < node_count(L), r[i] = postorder(L)[i].
  Preconditions: The finite Tree root satisfies the problem constraints: it contains at most 100 Node constructors, and every stored value v satisfies -100 <= v <= 100. -/
theorem spec_6 (root : Tree) (hroot : constraints root) :
    ∀ r : alloc.vec.Vec Aeneas.Std.I64,
      postorder_traversal root = ok r →
        ∀ (v : Aeneas.Std.I64) (l rt : Tree), root = Tree.Node v l rt →
          node_count l ≤ r.val.length ∧
            ∀ i : Nat, i < node_count l →
              (r.val[i]?).map (fun x => x.val) = (postorder l)[i]? := by
  intro r htrav v l rt hroot_eq
  subst hroot_eq
  -- subtree constraints
  have hcl : constraints l := ⟨by
    have hc : node_count (Tree.Node v l rt) ≤ 100 := hroot.1
    simp only [node_count] at hc; omega, hroot.2.2.2.1⟩
  have hcr : constraints rt := ⟨by
    have hc : node_count (Tree.Node v l rt) ≤ 100 := hroot.1
    simp only [node_count] at hc; omega, hroot.2.2.2.2⟩
  -- postorder_helper (Node v l rt) = ok r
  have hhelp : postorder_helper (Tree.Node v l rt) = ok r := by
    unfold postorder_traversal at htrav
    exact htrav
  -- the mapped list of values equals the full postorder
  have hmap : (r.val : List Aeneas.Std.I64).map (fun x => x.val)
      = postorder l ++ postorder rt ++ [v.val] := by
    exact helper_correct (Tree.Node v l rt) r hroot hhelp
  refine ⟨?_, ?_⟩
  · -- length bound
    rw [← postorder_length]
    -- r.val.length = length of the mapped list = length of the appended concatenation
    have hlen : r.val.length = (postorder l ++ postorder rt ++ [v.val]).length := by
      rw [← hmap, List.length_map]
    rw [hlen, List.length_append, List.length_append, List.length_cons]
    omega
  · intro i hi
    -- the index is within the first segment
    have hil : i < (postorder l).length := by rw [postorder_length]; exact hi
    -- r.val[i]?.map = (r.val.map)[i]?
    have hstep : (r.val[i]?).map (fun x => x.val)
        = ((r.val : List Aeneas.Std.I64).map (fun x => x.val))[i]? := by
      rw [List.getElem?_map]
    have hil2 : i < (postorder l ++ postorder rt).length := by
      rw [List.length_append]; omega
    have happ1 := List.getElem?_append_left (l₁ := postorder l ++ postorder rt)
      (l₂ := [v.val]) hil2
    have happ2 := List.getElem?_append_left (l₁ := postorder l)
      (l₂ := postorder rt) hil
    rw [hstep, hmap, happ1, happ2]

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
