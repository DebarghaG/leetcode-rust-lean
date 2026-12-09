import Aegis.Check.Code.Funs

/-
Proof of `spec_7` (check-if-array-is-sorted-and-rotated).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.Check.Code.SpecHelpers

/-!
Helper lemmas for the specification of `Aegis.Check.check`.
-/

open Aeneas Aeneas.Std Result ControlFlow Aegis.Check

namespace Dev.CheckSpec

/-- In-bounds evaluation of `Slice.index_usize`. -/
theorem index_usize_eq {α : Type} (nums : Slice α) (i : Usize)
    (h : (i : ℕ) < nums.val.length) :
    Slice.index_usize nums i = ok (nums.val[i.val]'h) := by
  unfold Aeneas.Std.Slice.index_usize
  rw [Slice.getElem?_Usize_eq]
  have he : (nums.val : List α)[(i:ℕ)]? = some ((nums.val)[(i.val)] : α) :=
    List.getElem?_eq_getElem h
  rw [he]

/-- Lean-side count of descents from index `i` up to `n`, matching the loop body. -/
def leanCount (nums : Slice Std.I64) (n i : ℕ) : ℤ :=
  if i < n then
    (if (nums.val[i]?).getD (⟨0⟩ : Std.I64) > (nums.val[(i + 1) % n]?).getD (⟨0⟩ : Std.I64) then 1 else 0)
      + leanCount nums n (i + 1)
  else 0

theorem leanCount_nonneg_aux (nums : Slice Std.I64) (n : ℕ) :
    ∀ (k i : ℕ), n ≤ i + k → 0 ≤ leanCount nums n i := by
  intro k
  induction k with
  | zero =>
    intro i hk
    unfold leanCount
    rw [if_neg (by omega)]
  | succ k ih =>
    intro i hk
    unfold leanCount
    split_ifs with h1 h2
    · have := ih (i + 1) (by omega)
      positivity
    · have := ih (i + 1) (by omega)
      linarith
    · rfl

theorem leanCount_nonneg (nums : Slice Std.I64) (n i : ℕ) :
    0 ≤ leanCount nums n i :=
  leanCount_nonneg_aux nums n (n + i) i (by omega)

/-- In-bounds reduction for `tryMk` on `Usize`. -/
theorem cb_lt (x : ℕ) (h : x < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.check_bounds UScalarTy.Usize x = true := by
  unfold UScalar.check_bounds
  rw [decide_eq_true_eq]
  exact h

theorem tryMk_add_ok (x y : Usize) (h : x.val + y.val < 2 ^ UScalarTy.Usize.numBits) :
    (x + y : Result Usize) = ok (⟨x.val + y.val, h⟩ : Usize) := by
  show UScalar.tryMk UScalarTy.Usize (x.val + y.val) = _
  rw [show UScalar.tryMk UScalarTy.Usize (x.val + y.val)
        = Result.ofOption (UScalar.tryMkOpt UScalarTy.Usize (x.val+y.val)) Error.integerOverflow from rfl]
  unfold UScalar.tryMkOpt
  rw [dif_pos (cb_lt _ h)]
  rfl

theorem usize_mod_ok (i n : Usize) (hn : n.val ≠ 0) :
    (i % n : Result Usize) = ok (⟨i.val % n.val, lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)) (UScalar.hmax n)⟩ : Usize) := by
  show UScalar.rem i n = _
  unfold UScalar.rem
  rw [if_pos]
  · rfl
  · exact bne_iff_ne.mpr hn

theorem i64_add_ok (x y : Std.I64) (hl : 0 ≤ x.val + y.val) (hu : x.val + y.val < 2^63) :
    ∃ c : Std.I64, (x + y : Result Std.I64) = ok c ∧ c.val = x.val + y.val := by
  have key : (x + y : Result Std.I64) =
      Result.ofOption (IScalar.tryMkOpt IScalarTy.I64 (x.val + y.val)) Error.integerOverflow := by
    show IScalar.add x y = _
    unfold IScalar.add
    rfl
  have hb : IScalar.check_bounds IScalarTy.I64 (x.val + y.val) = true := by
    unfold IScalar.check_bounds
    rw [decide_eq_true_eq]
    have hb64 : IScalarTy.I64.numBits = 64 := rfl
    rw [hb64]
    refine ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [key]
  unfold IScalar.tryMkOpt
  rw [dif_pos hb]
  refine ⟨_, rfl, ?_⟩
  show BitVec.toInt _ = x.val + y.val
  unfold Aeneas.Std.IScalar.ofIntCore BitVec.toInt
  have hb64 : IScalarTy.I64.numBits = 64 := rfl
  show (if 2 * (((x.val + y.val) % 2 ^ IScalarTy.I64.numBits).toNat) < 2 ^ IScalarTy.I64.numBits
        then ((((x.val + y.val) % 2 ^ IScalarTy.I64.numBits).toNat : ℕ) : ℤ)
        else (((x.val + y.val) % 2 ^ IScalarTy.I64.numBits).toNat : ℕ) - 2 ^ IScalarTy.I64.numBits) = x.val + y.val
  rw [hb64]
  have h1 : (x.val + y.val) % 2 ^ 64 = x.val + y.val :=
    Int.emod_eq_of_lt hl (by linarith)
  rw [h1]
  have h2 : ((x.val + y.val).toNat : ℤ) = x.val + y.val := by omega
  split_ifs with h
  · omega
  · omega

/-- One step of the loop body, inlined. -/
theorem check_loop_step (nums : Slice Std.I64) (n : Usize) (cnt : Std.I64)
    (i : Usize) (hi : (i : ℕ) < n.val) (hn : n.val ≠ 0) (hnlen : n.val ≤ nums.val.length)
    (hcnt_lb : 0 ≤ cnt.val) (hcnt_ub : cnt.val + 1 < 2^63) :
    ∃ (c : Std.I64) (j : Usize),
      check_loop.body nums n cnt i = ok (cont (c, j)) ∧
      c.val = cnt.val + (if (nums.val[i.val]?).getD (⟨0⟩ : Std.I64) > (nums.val[((i:ℕ) + 1) % n.val]?).getD (⟨0⟩ : Std.I64) then (1:ℤ) else 0) ∧
      j.val = i.val + 1 := by
  unfold check_loop.body
  have hin : i < n := hi
  rw [if_pos hin]
  set jval : Usize := ⟨i.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hi) (UScalar.hmax n)⟩ with hjval
  -- reduce i + 1#usize
  have hadd : (i + 1#usize : Result Usize) = ok jval := by
    have := tryMk_add_ok i (1#usize) (by
      have h1 : (1#usize : Usize).val = 1 := rfl
      have := UScalar.hmax n
      simp only [h1]
      omega)
    simpa [hjval] using this
  -- reduce next = jval % n
  have hmod : (jval % n : Result Usize) = ok (⟨jval.val % n.val,
      lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)) (UScalar.hmax n)⟩ : Usize) := by
    exact usize_mod_ok jval n hn
  -- index_usize for i
  have hilen : i.val < nums.val.length := lt_of_lt_of_le hi hnlen
  have hii : Slice.index_usize nums i = ok (nums.val[i.val]'hilen) := index_usize_eq nums i hilen
  -- next index in bounds
  have hnext_lt : (⟨jval.val % n.val, lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)) (UScalar.hmax n)⟩ : Usize).val < nums.val.length := by
    show jval.val % n.val < nums.val.length
    calc jval.val % n.val < n.val := Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
      _ ≤ nums.val.length := hnlen
  set nextval : Usize := ⟨jval.val % n.val, lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)) (UScalar.hmax n)⟩ with hnextval
  have hnext_eq : jval.val % n.val = (i.val + 1) % n.val := by rfl
  have hinext : Slice.index_usize nums nextval = ok (nums.val[nextval.val]'hnext_lt) :=
    index_usize_eq nums nextval hnext_lt
  -- reduce the whole bind chain
  rw [hadd]
  simp only [bind_ok]
  rw [hmod]
  simp only [bind_ok]
  rw [hii]
  simp only [bind_ok]
  rw [hinext]
  simp only [bind_ok]
  -- now goal: (if i2>i3 then cnt+1#i64 else ok cnt) >>= fun cnt1 => ok (cont (cnt1, jval)) = ok (cont (c,j)) ∧ ...
  -- the descent condition equivalence
  have hidx : nextval.val = (i.val + 1) % n.val := hnext_eq
  -- element at i
  have he_i : (nums.val[i.val]?).getD (⟨0⟩ : Std.I64) = nums.val[i.val]'hilen := by
    rw [List.getElem?_eq_getElem hilen]; rfl
  have he_next : (nums.val[(i.val + 1) % n.val]?).getD (⟨0⟩ : Std.I64) = nums.val[nextval.val]'hnext_lt := by
    rw [show (i.val + 1) % n.val = nextval.val from hidx.symm, List.getElem?_eq_getElem hnext_lt]; rfl
  have hone : (1#i64 : Std.I64).val = 1 := rfl
  by_cases hcond : nums.val[i.val]'hilen > nums.val[nextval.val]'hnext_lt
  · -- descent: cnt + 1
    obtain ⟨cc, hcc, hccv⟩ := i64_add_ok cnt (1#i64) (by rw [hone]; omega) (by rw [hone]; linarith)
    refine ⟨cc, jval, ?_, ?_, rfl⟩
    · rw [if_pos hcond, hcc, bind_ok]
    · rw [hccv, hone, he_i, he_next, if_pos hcond]
  · -- no descent: body is just ok cnt
    refine ⟨cnt, jval, ?_, ?_, rfl⟩
    · rw [if_neg hcond, bind_ok]
    · rw [he_i, he_next, if_neg hcond]; omega

/-- Unfolding of one iteration of `check_loop`. -/
theorem check_loop_iter (nums : Slice Std.I64) (n : Usize) (cnt : Std.I64) (i : Usize) :
    check_loop nums n cnt i =
      (check_loop.body nums n cnt i >>= fun x => match x with
        | cont x' => check_loop nums n x'.1 x'.2
        | done x' => ok x') := by
  conv_lhs => rw [check_loop.eq_1]
  rw [Aeneas.Std.loop.eq_1]
  simp only [check_loop.eq_1]
  congr 1
  funext x
  cases x <;> rfl

/-- The value computed by `check_loop` equals the starting count plus the descent count. -/
theorem check_loop_eval (nums : Slice Std.I64) (n : Usize) (hn : n.val ≠ 0)
    (hnlen : n.val ≤ nums.val.length) (hn100 : n.val ≤ 100) :
    ∀ (k : ℕ) (cnt : Std.I64) (i : Usize), (i.val < n.val → 0 ≤ cnt.val) →
      cnt.val + leanCount nums n.val i.val ≤ n.val → n.val - i.val ≤ k →
      ∃ c : Std.I64, check_loop nums n cnt i = ok c ∧ c.val = cnt.val + leanCount nums n.val i.val := by
  intro k
  induction k with
  | zero =>
    intro cnt i hlb hbound hkk
    -- here n.val - i.val ≤ 0, so i.val ≥ n.val, i.e. ¬ (i.val < n.val)
    have hnot : ¬ (i.val < n.val) := by omega
    have hb : check_loop.body nums n cnt i = ok (done cnt) := by
      unfold check_loop.body
      rw [if_neg (show ¬ (i < n) from hnot)]
    refine ⟨cnt, ?_, ?_⟩
    · rw [check_loop_iter, hb]; exact bind_ok (done cnt) _
    · have hz : leanCount nums n.val i.val = 0 := by
        unfold leanCount
        rw [if_neg hnot]
      rw [hz]; simp
  | succ k ih =>
    intro cnt i hlb hbound hkk
    by_cases hi : i.val < n.val
    · -- one descent step
      have hlc_nonneg : (0:ℤ) ≤ leanCount nums n.val i.val := leanCount_nonneg _ _ _
      have hcl : cnt.val ≤ n.val := by linarith
      have hcnt_ub : cnt.val + 1 < 2^63 := by
        have hbig : (101:ℤ) < 2^63 := by norm_num
        omega
      obtain ⟨c2, j2, hbody, hcval2, hj2val⟩ :=
        check_loop_step nums n cnt i hi hn hnlen (hlb hi) hcnt_ub
      -- the next index j2 with j2.val = i.val + 1
      have hi1val : j2.val = i.val + 1 := hj2val
      have hiter := check_loop_iter nums n cnt i
      -- the descent indicator at index i
      set d : ℤ := (if (nums.val[i.val]?).getD (⟨0⟩ : Std.I64) > (nums.val[(i.val + 1) % n.val]?).getD (⟨0⟩ : Std.I64) then (1:ℤ) else 0) with hd
      have hd0 : 0 ≤ d := by rw [hd]; split_ifs <;> norm_num
      have hd1 : d ≤ 1 := by rw [hd]; split_ifs <;> norm_num
      -- apply IH to the next state
      have hc2lb : 0 ≤ c2.val := by
        have := hlb hi
        rw [hcval2]; linarith
      have hc2bound : c2.val + leanCount nums n.val j2.val ≤ n.val := by
        rw [hcval2, hi1val]
        -- leanCount nums n i = d + leanCount nums n (i+1)
        have hlc : leanCount nums n.val i.val = d + leanCount nums n.val (i.val + 1) := by
          conv_lhs => unfold leanCount; rw [if_pos hi]
        rw [hlc] at hbound
        linarith
      obtain ⟨c', heq', hcval'⟩ := ih c2 j2 (fun _ => hc2lb) hc2bound (by rw [hi1val]; have := hi; have := hkk; omega)
      refine ⟨c', ?_, ?_⟩
      · rw [hiter, hbody]; exact (bind_ok (cont (c2, j2)) (fun x => match x with
          | cont x' => check_loop nums n x'.1 x'.2
          | done x' => ok x')).trans heq'
      · -- value equation
        have hlc : leanCount nums n.val i.val = d + leanCount nums n.val (i.val + 1) := by
          conv_lhs => unfold leanCount; rw [if_pos hi]
        have hc' : c'.val = c2.val + leanCount nums n.val (i.val + 1) := by
          rw [hcval', hi1val]
        have hc2d : c2.val = cnt.val + d := hcval2
        rw [hc', hc2d, hlc, add_assoc]
    · -- i.val ≥ n.val, base case
      have hnot : ¬ (i.val < n.val) := hi
      have hb : check_loop.body nums n cnt i = ok (done cnt) := by
        unfold check_loop.body
        rw [if_neg (show ¬ (i < n) from hnot)]
      refine ⟨cnt, ?_, ?_⟩
      · rw [check_loop_iter, hb]; exact bind_ok (done cnt) _
      · have hz : leanCount nums n.val i.val = 0 := by
          unfold leanCount
          rw [if_neg hnot]
        rw [hz]; simp

/-- The descent condition at index `i` (relative to `n`), as a `Prop`. -/
def descentCond (nums : Slice Std.I64) (n i : ℕ) : Prop :=
  (nums.val[i]?.getD (⟨0⟩ : Std.I64) > (nums.val[(i + 1) % n]?).getD (⟨0⟩ : Std.I64))

instance (nums : Slice Std.I64) (n i : ℕ) : Decidable (descentCond nums n i) := by
  unfold descentCond; infer_instance

/-- Nat-valued descent count over the window `range (n - i)` starting at index `i`. -/
def descentCountWindow (nums : Slice Std.I64) (n i : ℕ) : ℕ :=
  ((List.range (n - i)).filter (fun k => descentCond nums n (i + k))).length

/-- Length-preserving shift lemma for filtered ranges. -/
theorem filter_map_succ_length (P : ℕ → Prop) [DecidablePred P] (L : List ℕ) :
    ((L.map Nat.succ).filter P).length = (L.filter (fun k => P (k + 1))).length := by
  rw [List.filter_map, List.length_map]
  rfl

theorem leanCount_eq_window (nums : Slice Std.I64) (n i : ℕ) :
    leanCount nums n i = (descentCountWindow nums n i : ℤ) := by
  unfold leanCount descentCountWindow
  by_cases hi : i < n
  · rw [if_pos hi]
    -- n - i = (n - (i + 1)) + 1
    have hmn : n - i = (n - (i + 1)) + 1 := by omega
    rw [hmn, List.range_succ_eq_map, List.filter_cons]
    -- head element k = 0, index i + 0 = i
    have hcond : descentCond nums n i ↔
        (nums.val[i]?.getD (⟨0⟩ : Std.I64) > (nums.val[(i + 1) % n]?).getD (⟨0⟩ : Std.I64)) :=
      Iff.rfl
    -- the tail length equals the window at i+1
    have htail : ((List.range (n - (i + 1))).filter
        (fun k => descentCond nums n (i + (k + 1)))).length
        = descentCountWindow nums n (i + 1) := by
      unfold descentCountWindow
      apply congrArg
      apply List.filter_congr
      intro k _
      congr 2
      omega
    have hrec : leanCount nums n (i + 1) = (descentCountWindow nums n (i + 1) : ℤ) :=
      leanCount_eq_window nums n (i + 1)
    simp only [Nat.add_zero]
    by_cases hc : (nums.val[i]?.getD (⟨0⟩ : Std.I64) > (nums.val[(i + 1) % n]?).getD (⟨0⟩ : Std.I64))
    · have hc' : descentCond nums n i := hc
      rw [if_pos hc, if_pos (decide_eq_true_eq.mpr hc'), List.length_cons,
        filter_map_succ_length]
      have : descentCountWindow nums n (i + 1)
          = ((List.range (n - (i + 1))).filter
              (fun k => descentCond nums n (i + (k + 1)))).length := htail.symm
      rw [this] at hrec
      push_cast
      omega
    · have hc' : ¬ descentCond nums n i := hc
      rw [if_neg hc, if_neg (by rw [decide_eq_true_eq]; exact hc'),
        filter_map_succ_length]
      have : descentCountWindow nums n (i + 1)
          = ((List.range (n - (i + 1))).filter
              (fun k => descentCond nums n (i + (k + 1)))).length := htail.symm
      rw [this] at hrec
      push_cast
      omega
  · rw [if_neg hi]
    have hz : n - i = 0 := by omega
    rw [hz]
    simp

/-- When there are at least two descents in the window starting at `0`,
    there exist two distinct indices below `n` that are both descents. -/
theorem two_descents_of_leanCount (nums : Slice Std.I64) (n : ℕ)
    (h : 2 ≤ leanCount nums n 0) :
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧ descentCond nums n i ∧ descentCond nums n j := by
  rw [leanCount_eq_window] at h
  -- generalize the window list
  obtain ⟨L, hLeq⟩ : ∃ L, L = ((List.range (n - 0)).filter (fun k => descentCond nums n (0 + k))) :=
    ⟨_, rfl⟩
  have hlen : 2 ≤ L.length := by
    have : descentCountWindow nums n 0 = L.length := by rw [hLeq, descentCountWindow]
    have hcount : (leanCount nums n 0 : ℤ) = (L.length : ℤ) := by
      rw [leanCount_eq_window, ← this]
    have : leanCount nums n 0 = L.length := by exact_mod_cast hcount
    omega
  have hnodup : L.Nodup := by
    rw [hLeq]
    apply List.Nodup.filter
    exact List.nodup_range
  -- destructure the list into a :: b :: _
  rcases L with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hlen
  · simp at hlen
  · have hne : a ≠ b := by
      have hd := hnodup
      rw [List.nodup_cons] at hd
      intro hab
      exact hd.1 (hab ▸ List.mem_cons_self)
    have haL : a ∈ (List.range (n - 0)).filter (fun k => descentCond nums n (0 + k)) := by
      rw [← hLeq]; exact List.mem_cons_self
    have hbL : b ∈ (List.range (n - 0)).filter (fun k => descentCond nums n (0 + k)) := by
      rw [← hLeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
    simp only [List.mem_filter, List.mem_range, Nat.zero_add] at haL hbL
    exact ⟨a, b, haL.1, hbL.1, hne, decide_eq_true_eq.mp haL.2, decide_eq_true_eq.mp hbL.2⟩

end Dev.CheckSpec

end -- Aegis.Check.Code.SpecHelpers

/-!
# Specifications of `Aegis.Check.check`

LeetCode problem `check-if-array-is-sorted-and-rotated`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.Check

def elt (nums : Slice Std.I64) (i : ℕ) : ℤ :=
  match nums.val[i]? with
  | some x => x.val
  | none => 0

def eltMod (nums : Slice Std.I64) (i : ℤ) : ℤ :=
  elt nums ((i % (nums.val.length : ℤ)).toNat)

abbrev DescendingAt (nums : Slice Std.I64) (i : ℕ) : Prop :=
  elt nums i > elt nums ((i + 1) % nums.val.length)

def descentCount (nums : Slice Std.I64) : ℕ :=
  ((List.range nums.val.length).filter (fun i => DescendingAt nums i)).length

def CycSortedFrom (nums : Slice Std.I64) (s : ℕ) : Prop :=
  ∀ j, j < nums.val.length - 1 →
    elt nums ((s + j) % nums.val.length) ≤ elt nums ((s + j + 1) % nums.val.length)

/-- Let n = len(nums). The function returns a result r (i.e., it does not fail) and r = true if and only if there exists an integer s with 0 <= s < n such that for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n]. (This says nums is a rotation of a non-decreasing array.)
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_1 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∃ r, Aegis.Check.check nums = ok r ∧
      (r = true ↔ ∃ s, s < nums.val.length ∧ CycSortedFrom nums s) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∃ r, Aegis.Check.check nums = ok r ∧
      (r = true ↔ ∃ s, s < nums.val.length ∧ CycSortedFrom nums s)) := by
  sorry

/-- Let n = len(nums). The function returns a result r (i.e., it does not fail).
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_2 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∃ r, Aegis.Check.check nums = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∃ r, Aegis.Check.check nums = ok r) := by
  sorry

/-- Let n = len(nums). The function returns true if and only if the number of indices i with 0 <= i < n such that nums[i] > nums[(i+1) mod n] is at most 1.
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_3 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∃ r, Aegis.Check.check nums = ok r ∧ (r = true ↔ descentCount nums ≤ 1) := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∃ r, Aegis.Check.check nums = ok r ∧ (r = true ↔ descentCount nums ≤ 1)) := by
  sorry

/-- Let n = len(nums). For every integer k, let nums' be the slice of length n defined by nums'[i] = nums[(i+k) mod n] for 0 <= i < n. Then the function returns the same boolean result on nums' as it does on nums (i.e., check(nums') = check(nums)).
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_4 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ (k : ℤ) (nums' : Slice Std.I64),
      nums'.val.length = nums.val.length →
      (∀ i, i < nums.val.length → elt nums' i = eltMod nums ((i : ℤ) + k)) →
      Aegis.Check.check nums' = Aegis.Check.check nums := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ (k : ℤ) (nums' : Slice Std.I64),
      nums'.val.length = nums.val.length →
      (∀ i, i < nums.val.length → elt nums' i = eltMod nums ((i : ℤ) + k)) →
      Aegis.Check.check nums' = Aegis.Check.check nums) := by
  sorry

/-- Let n = len(nums). Whenever the function returns true, there exists an integer s with 0 <= s < n such that for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_5 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧ CycSortedFrom nums s := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧ CycSortedFrom nums s) := by
  sorry

/-- Let n = len(nums). Whenever the function returns true, there exists an integer s with 0 <= s < n such that: (1) nums[s] <= nums[i] for every i with 0 <= i < n (i.e., nums[s] is a minimum element), and (2) for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_6 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧
        (∀ i, i < nums.val.length → elt nums s ≤ elt nums i) ∧
        CycSortedFrom nums s := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧
        (∀ i, i < nums.val.length → elt nums s ≤ elt nums i) ∧
        CycSortedFrom nums s) := by
  sorry

/-- Let n = len(nums). Whenever the function returns false, there exist two distinct indices i and j with 0 <= i < n, 0 <= j < n, i != j, such that nums[i] > nums[(i+1) mod n] and nums[j] > nums[(j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_7 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ i ≠ j ∧
        DescendingAt nums i ∧ DescendingAt nums j := by
  intro r hcheck hr_false
  -- abbreviations
  set len := nums.val.length with hlen_def
  -- `elt` agrees with `getD` on in-bounds indices
  have elt_eq : ∀ (i : ℕ), i < len → elt nums i = (nums.val[i]?.getD (⟨0⟩ : Std.I64)) := by
    intro i hi
    unfold elt
    rw [List.getElem?_eq_getElem hi]
    rfl
  -- n = Slice.len nums, with n.val = len
  have hnlen_eq : (Slice.len nums).val = len := Slice.len_val nums
  -- n bounds
  have hn0 : (Slice.len nums).val ≠ 0 := by rw [hnlen_eq]; omega
  have hnlen : (Slice.len nums).val ≤ nums.val.length := by rw [hnlen_eq]
  have hn100 : (Slice.len nums).val ≤ 100 := by rw [hnlen_eq]; exact hlen_ub
  -- evaluate the loop
  have h0i64 : (0#i64 : Std.I64).val = (0:ℤ) := rfl
  have h0usize : (0#usize : Usize).val = 0 := rfl
  obtain ⟨c, hcloop, hcval⟩ :=
    Dev.CheckSpec.check_loop_eval nums (Slice.len nums) hn0 hnlen hn100
      (Slice.len nums).val 0#i64 0#usize
      (fun hlb => by rw [h0i64])
      (by
        rw [h0i64, zero_add]
        rw [h0usize, Dev.CheckSpec.leanCount_eq_window]
        have hwin : Dev.CheckSpec.descentCountWindow nums (Slice.len nums).val 0
            ≤ (Slice.len nums).val - 0 := by
          unfold Dev.CheckSpec.descentCountWindow
          calc ((List.range ((Slice.len nums).val - 0)).filter
                  (fun k => Dev.CheckSpec.descentCond nums (Slice.len nums).val (0 + k))).length
              ≤ (List.range ((Slice.len nums).val - 0)).length := List.length_filter_le _ _
            _ = (Slice.len nums).val - 0 := by rw [List.length_range]
        have hnn : (0:ℤ) ≤ (Dev.CheckSpec.descentCountWindow nums (Slice.len nums).val 0 : ℤ) := by
          positivity
        have : (0:ℤ) ≤ Dev.CheckSpec.leanCount nums (Slice.len nums).val 0 := by
          rw [Dev.CheckSpec.leanCount_eq_window]; exact hnn
        omega)
      (by rw [h0usize]; omega)
  -- check = ok (decide (c ≤ 1#i64))
  have hcheckval : Aegis.Check.check nums = ok (decide (c ≤ 1#i64)) := by
    have hne : (Slice.len nums) ≠ 0#usize := by
      intro hcontra; apply hn0; rw [hcontra]; rfl
    conv_lhs => unfold Aegis.Check.check
    simp only []
    rw [if_neg hne, hcloop]
    simp
  rw [hcheckval] at hcheck
  have hb : (decide (c ≤ 1#i64)) = r := by
    have := hcheck.symm
    rw [Result.ok.injEq] at this
    exact this.symm
  rw [← hb] at hr_false
  -- hr_false : decide (c ≤ 1#i64) = false, so 1#i64 < c
  have hc_ge2 : 2 ≤ c.val := by
    have hnot : ¬ ((c : Std.I64) ≤ 1#i64) := by
      intro hle
      have htrue : decide (c ≤ 1#i64) = true := decide_eq_true_eq.mpr hle
      rw [hr_false] at htrue
      exact absurd htrue (by decide)
    have h1 : (1#i64 : Std.I64).val = 1 := rfl
    have : ¬ (c.val ≤ 1) := by
      intro hv
      apply hnot
      show c.val ≤ (1#i64).val
      rw [h1]; exact_mod_cast hv
    omega
  -- so leanCount ≥ 2
  have hlc2 : 2 ≤ Dev.CheckSpec.leanCount nums (Slice.len nums).val 0 := by
    have : c.val = Dev.CheckSpec.leanCount nums (Slice.len nums).val 0 := by
      rw [hcval]; simp
    omega
  -- two descents
  obtain ⟨i, j, hi, hj, hij, hdi, hdj⟩ :=
    Dev.CheckSpec.two_descents_of_leanCount nums (Slice.len nums).val hlc2
  rw [hnlen_eq] at hi hj
  refine ⟨i, j, hi, hj, hij, ?_, ?_⟩
  · -- DescendingAt nums i
    show elt nums i > elt nums ((i + 1) % nums.val.length)
    rw [elt_eq i hi, elt_eq ((i + 1) % nums.val.length) (Nat.mod_lt _ (by omega))]
    exact hdi
  · show elt nums j > elt nums ((j + 1) % nums.val.length)
    rw [elt_eq j hj, elt_eq ((j + 1) % nums.val.length) (Nat.mod_lt _ (by omega))]
    exact hdj

theorem spec_7_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ i ≠ j ∧
        DescendingAt nums i ∧ DescendingAt nums j) := by
  sorry

/-- Let n = len(nums). Whenever the function returns false, for every integer s with 0 <= s < n there exists an index j with 0 <= j < n-1 such that nums[(s+j) mod n] > nums[(s+j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_8 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∀ s, s < nums.val.length →
        ∃ j, j < nums.val.length - 1 ∧
          elt nums ((s + j) % nums.val.length) > elt nums ((s + j + 1) % nums.val.length) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∀ s, s < nums.val.length →
        ∃ j, j < nums.val.length - 1 ∧
          elt nums ((s + j) % nums.val.length) > elt nums ((s + j + 1) % nums.val.length)) := by
  sorry

/-- Let n = len(nums). Whenever the function returns true and not all elements of nums are equal (i.e., there exist i and j with 0 <= i < n, 0 <= j < n such that nums[i] != nums[j]), there is exactly one index i with 0 <= i < n such that nums[i] > nums[(i+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_9 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = true →
      (∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ elt nums i ≠ elt nums j) →
      ∃! i, i < nums.val.length ∧ DescendingAt nums i := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = true →
      (∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ elt nums i ≠ elt nums j) →
      ∃! i, i < nums.val.length ∧ DescendingAt nums i) := by
  sorry

/-- Let n = len(nums). If there exists an integer s with 0 <= s < n such that for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n], then the function returns true.
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_10 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    (∃ s, s < nums.val.length ∧ CycSortedFrom nums s) →
      Aegis.Check.check nums = ok true := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), (∃ s, s < nums.val.length ∧ CycSortedFrom nums s) →
      Aegis.Check.check nums = ok true) := by
  sorry

end AegisSpec.Check
