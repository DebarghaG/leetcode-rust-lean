import Aegis.Check.Code.Funs

/-
Proof of `spec_1` (check-if-array-is-sorted-and-rotated).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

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

end AegisSpec.Check

section -- inlined from Aegis.Check.Code.CheckLoop

/-!
Helper lemmas for computing `Aegis.Check.check` on a slice of `Std.I64`.
-/

namespace DevCheckLoop

open Aeneas Aeneas.Std Result

/-- `i + 1#usize` computes to `ok ⟨i.val+1, _⟩` when in range. -/
theorem add_one_eq_ok (i : Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    i + 1#usize = ok (⟨i.val + 1, h⟩ : Usize) := by
  show UScalar.add i (1#usize) = ok (⟨i.val + 1, h⟩ : Usize)
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  simp only [UScalar.check_bounds, decide_eq_true_eq]
  rw [dif_pos]
  · rfl
  · exact h

/-- `i1 % n` computes to `ok ⟨i1.val % n.val, _⟩` when `n ≠ 0`. -/
theorem mod_eq_ok (i1 : Usize) (n : Usize) (hn : n.val ≠ 0)
    (h : i1.val % n.val < 2 ^ UScalarTy.Usize.numBits) :
    i1 % n = ok (⟨i1.val % n.val, h⟩ : Usize) := by
  show UScalar.rem i1 n = ok (⟨i1.val % n.val, h⟩ : Usize)
  unfold UScalar.rem
  rw [if_pos]
  · rfl
  · simp [hn]

/-! ### Combinatorial definitions (defeq to the ones in `Specs.lean`) -/

def elt (nums : Slice Std.I64) (i : ℕ) : ℤ :=
  match nums.val[i]? with
  | some x => x.val
  | none => 0

abbrev DescendingAt (nums : Slice Std.I64) (i : ℕ) : Prop :=
  elt nums i > elt nums ((i + 1) % nums.val.length)

def descFrom (nums : Slice Std.I64) (n i : ℕ) : ℕ :=
  ((List.range (n - i)).filter (fun k => DescendingAt nums (i + k))).length

theorem elem_val (nums : Slice Std.I64) (i : ℕ) (hi : i < nums.val.length) :
    (nums.val[i]).val = elt nums i := by
  unfold elt
  rw [List.getElem?_eq_getElem hi]

theorem index_usize_eq (nums : Slice Std.I64) (i : Usize) (x : Std.I64)
    (hx : nums[i]? = some x) : Slice.index_usize nums i = ok x := by
  unfold Slice.index_usize
  rw [hx]

theorem index_usize_elt (nums : Slice Std.I64) (i : Usize)
    (hi : i.val < nums.val.length) :
    Slice.index_usize nums i = ok (nums.val[i.val]) := by
  apply index_usize_eq
  show nums[i]? = some (nums.val[i.val])
  rw [show nums[i]? = nums.val[i.val]? from rfl,
      List.getElem?_eq_getElem hi]

theorem descFrom_succ (nums : Slice Std.I64) (n i : ℕ) (hi : i < n) :
    descFrom nums n i =
      (if DescendingAt nums i then 1 else 0) + descFrom nums n (i + 1) := by
  unfold descFrom
  have hni : n - i = (n - (i + 1)) + 1 := by omega
  rw [hni, List.range_succ_eq_map, List.filter_cons]
  have heq : ((List.map Nat.succ (List.range (n - (i + 1)))).filter
      (fun k => DescendingAt nums (i + k)))
      = List.map Nat.succ ((List.range (n - (i + 1))).filter
          (fun k => DescendingAt nums (i + 1 + k))) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro k _
    simp only [Function.comp_apply]
    congr 2
    omega
  rw [heq]
  simp only [Nat.add_zero]
  by_cases hd : DescendingAt nums i <;> simp [hd] <;> omega

/-- I64 add-one computes successfully when the counter is bounded. -/
theorem i64_add_one_eq_ok (cnt : Std.I64)
    (h : (↑cnt : ℤ) ≤ 100)
    (hlo : -(2^63) ≤ (↑cnt : ℤ)) :
    cnt + 1#i64 = ok (Aeneas.Std.I64.ofInt (cnt.val + 1) (by
      refine ⟨?_, ?_⟩
      · show Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ (↑cnt : ℤ) + 1
        rw [show Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2^63) from rfl]; omega
      · show (↑cnt : ℤ) + 1 ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64
        rw [show Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2^63 - 1 from rfl]; omega)) := by
  show Aeneas.Std.IScalar.add cnt (1#i64) = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  simp only [decide_eq_true_eq]
  rw [dif_pos]
  · congr 1
  · show -(2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) ≤ (↑cnt : ℤ) + (↑(1#i64) : ℤ) ∧
        (↑cnt : ℤ) + (↑(1#i64) : ℤ) < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)
    have h64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
    have hone : ((↑(1#i64) : ℤ)) = 1 := rfl
    rw [h64, hone]
    constructor
    · have := BitVec.le_toInt (x := cnt.bv)
      omega
    · have := BitVec.toInt_lt (x := cnt.bv)
      omega

/-! ### Loop body characterization -/

theorem check_loop_step (nums : Slice Std.I64) (n : Usize) (cnt : Std.I64)
    (i : Usize) :
    Aegis.Check.check_loop nums n cnt i =
      (do let r ← Aegis.Check.check_loop.body nums n cnt i
          match r with
            | ControlFlow.cont p => Aegis.Check.check_loop nums n p.1 p.2
            | ControlFlow.done c => ok c) := by
  unfold Aegis.Check.check_loop
  rw [Aeneas.Std.loop]
  dsimp only
  congr 1
  funext r
  cases r with
  | cont p => rfl
  | done c => rfl

theorem body_eq_ge (nums : Slice Std.I64) (n : Usize) (cnt : Std.I64)
    (i : Usize) (hi : ¬ i < n) :
    Aegis.Check.check_loop.body nums n cnt i = ok (ControlFlow.done cnt) := by
  unfold Aegis.Check.check_loop.body
  rw [if_neg hi]

/-- When `i < n`, the body returns `cont (c, v)` where `v.val = i.val + 1` and
    `c = cnt + 1` iff `nums[i] > nums[(i+1) % n]`. -/
theorem body_eq_lt (nums : Slice Std.I64) (n : Usize) (cnt : Std.I64)
    (i : Usize) (hi : i < n) (hn100 : n.val ≤ 100)
    (hlen : n.val ≤ nums.val.length)
    (hcnt_lb : -(2^63) ≤ (↑cnt : ℤ)) (hcnt_ub : (↑cnt : ℤ) ≤ 100) :
    ∃ (c : Std.I64) (v : Usize),
      Aegis.Check.check_loop.body nums n cnt i = ok (ControlFlow.cont (c, v)) ∧
        v.val = i.val + 1 ∧
        ((↑c : ℤ) = (↑cnt : ℤ) + 1 ↔ elt nums i.val > elt nums ((i.val + 1) % n.val)) ∧
        ((↑c : ℤ) = (↑cnt : ℤ) ∧ ¬ (elt nums i.val > elt nums ((i.val + 1) % n.val)) ∨
          (↑c : ℤ) = (↑cnt : ℤ) + 1 ∧ elt nums i.val > elt nums ((i.val + 1) % n.val)) := by
  have hin : i.val < n.val := hi
  have hn0 : n.val ≠ 0 := by omega
  -- bounds
  have hbits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  have h256 : (256 : ℕ) ≤ 2 ^ System.Platform.numBits := by
    have h8 : 8 ≤ System.Platform.numBits := System.Platform.eight_le_numBits
    calc (256 : ℕ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h8
  have hb1 : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have hrmax : Usize.rMax = 2 ^ System.Platform.numBits - 1 := rfl
    rw [hbits]
    omega
  have hb2 : (i.val + 1) % n.val < 2 ^ UScalarTy.Usize.numBits := by
    have hlt : (i.val + 1) % n.val < n.val := Nat.mod_lt _ (by omega)
    have h100 : n.val ≤ 100 := hn100
    rw [hbits]
    omega
  -- compute the add action
  have hadd := add_one_eq_ok i hb1
  -- compute the mod action
  have hmod := mod_eq_ok (⟨i.val + 1, hb1⟩ : Usize) n hn0 (by
    show (i.val + 1) % n.val < 2 ^ UScalarTy.Usize.numBits
    exact hb2)
  -- index_usize at i and at next
  have hi_lt_len : i.val < nums.val.length := lt_of_lt_of_le hin hlen
  have hidx_i := index_usize_elt nums i hi_lt_len
  have hnext_lt : (i.val + 1) % n.val < nums.val.length := by
    have : (i.val + 1) % n.val < n.val := Nat.mod_lt _ (by omega)
    omega
  have hidx_next := index_usize_elt nums ⟨(i.val + 1) % n.val, hb2⟩ hnext_lt
  -- unfold the body and compute
  unfold Aegis.Check.check_loop.body
  rw [if_pos hi]
  -- rewrite the add bind
  rw [show (i + 1#usize) = ok (⟨i.val + 1, hb1⟩ : Usize) from hadd]
  rw [Std.pure_bind]
  rw [show ((⟨i.val + 1, hb1⟩ : Usize) % n)
        = ok (⟨(i.val + 1) % n.val, hb2⟩ : Usize) from hmod]
  rw [Std.pure_bind]
  rw [hidx_i, hidx_next]
  rw [Std.pure_bind]
  rw [Std.pure_bind]
  -- inner if is result-valued: `if i2 > i3 then cnt + 1#i64 else ok cnt`
  have heqi : elt nums i.val = (nums.val[i.val]).val := (elem_val nums i.val hi_lt_len).symm
  have heqn : elt nums ((i.val + 1) % n.val) = (nums.val[(i.val + 1) % n.val]).val :=
    (elem_val nums ((i.val + 1) % n.val) hnext_lt).symm
  split_ifs with hc
  · -- descending: cnt1 = cnt + 1
    have hd : elt nums i.val > elt nums ((i.val + 1) % n.val) := by
      rw [heqi, heqn]; exact hc
    rw [i64_add_one_eq_ok cnt hcnt_ub hcnt_lb]
    rw [Std.pure_bind]
    have hcwb : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ ((cnt.val : ℤ) + 1) ∧
        ((cnt.val : ℤ) + 1) ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 :=
      ⟨by rw [show Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2^63) from rfl]; omega,
          by rw [show Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2^63 - 1 from rfl]; omega⟩
    refine ⟨Aeneas.Std.I64.ofInt ((cnt.val : ℤ) + 1) hcwb,
        (⟨i.val + 1, hb1⟩ : Usize), rfl, rfl, ?_, ?_⟩
    · exact iff_of_true (IScalar.ofInt_val_eq _) hd
    · right
      exact ⟨IScalar.ofInt_val_eq _, hd⟩
  · -- not descending: cnt1 = cnt
    have hd : ¬ (elt nums i.val > elt nums ((i.val + 1) % n.val)) := by
      rw [heqi, heqn]; exact hc
    rw [Std.pure_bind]
    refine ⟨cnt, (⟨i.val + 1, hb1⟩ : Usize), rfl, rfl, ?_, ?_⟩
    · simp only [hd, iff_false]
      omega
    · left
      refine ⟨?_, hd⟩
      show (cnt.val : ℤ) = (↑cnt : ℤ); rfl

/-- `descFrom nums n n = 0`. -/
theorem descFrom_self (nums : Slice Std.I64) (n : ℕ) :
    descFrom nums n n = 0 := by
  unfold descFrom
  simp

/-- `descFrom nums n i ≤ n`. -/
theorem descFrom_le (nums : Slice Std.I64) (n i : ℕ) :
    descFrom nums n i ≤ n := by
  unfold descFrom
  calc ((List.range (n - i)).filter (fun k => DescendingAt nums (i + k))).length
      ≤ (List.range (n - i)).length := List.length_filter_le _ _
    _ = n - i := by simp
    _ ≤ n := Nat.sub_le _ _

/-- The loop computes the descent count from index `i` to `n`. -/
theorem check_loop_eq (nums : Slice Std.I64) (n : Usize) (hn100 : n.val ≤ 100)
    (hnlen : n.val = nums.val.length) :
    ∀ (cnt : Std.I64) (i : Usize), i.val ≤ n.val → 0 ≤ (↑cnt : ℤ) →
      (↑cnt : ℤ) + (descFrom nums n.val i.val : ℤ) ≤ (n.val : ℤ) →
      ∃ z : Std.I64, Aegis.Check.check_loop nums n cnt i = ok z ∧
        (↑z : ℤ) = (↑cnt : ℤ) + (descFrom nums n.val i.val : ℤ) := by
  intro cnt i
  induction hni : n.val - i.val using Nat.strong_induction_on generalizing cnt i with
  | _ m ih =>
    intro hi hcnt_lb hcnt_ub
    by_cases hin : i.val < n.val
    · -- step case
      have hn0 : n.val ≠ 0 := by omega
      have hbnd1 : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have hrmax : Usize.rMax = 2 ^ System.Platform.numBits - 1 := rfl
        have hbits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
        have h256 : (256 : ℕ) ≤ 2 ^ System.Platform.numBits := by
          have h8 : 8 ≤ System.Platform.numBits := System.Platform.eight_le_numBits
          calc (256 : ℕ) = 2 ^ 8 := by norm_num
            _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h8
        rw [hbits]; omega
      have hbody := body_eq_lt nums n cnt i hin (by simpa using hn100) hnlen.le
        (by omega) (by omega)
      obtain ⟨c, v, hbody_eq, hv_val, _hiff, hdisj⟩ := hbody
      have hv_eq : v = (⟨i.val + 1, hbnd1⟩ : Usize) :=
        UScalar.val_eq_imp_iff.mpr hv_val
      -- bounds for the next counter c
      have hcn_lt : (↑c : ℤ) = (↑cnt : ℤ) + (if DescendingAt nums i.val then 1 else 0) := by
        by_cases hd : DescendingAt nums i.val
        · rw [if_pos hd]
          have hd' : elt nums i.val > elt nums ((i.val + 1) % n.val) := by
            rw [hnlen]; exact hd
          rcases hdisj with ⟨hc, hn⟩ | ⟨hc, _⟩
          · exact absurd hd' hn
          · rw [hc]
        · rw [if_neg hd]
          rcases hdisj with ⟨hc, _⟩ | ⟨hc, hd2⟩
          · rw [hc]; ring
          · rw [hnlen] at hd2; exact absurd hd2 hd
      have hcn_lb0 : 0 ≤ (↑c : ℤ) := by
        by_cases hd : DescendingAt nums i.val
        · rw [if_pos hd] at hcn_lt; omega
        · rw [if_neg hd] at hcn_lt; omega
      have hcn_ub : (↑c : ℤ) + (descFrom nums n.val (i.val + 1) : ℤ) ≤ (n.val : ℤ) := by
        have hdec' : descFrom nums n.val i.val =
            (if DescendingAt nums i.val then 1 else 0) + descFrom nums n.val (i.val + 1) :=
          descFrom_succ nums n.val i.val hin
        by_cases hd : DescendingAt nums i.val
        · rw [if_pos hd] at hcn_lt; rw [if_pos hd] at hdec'; push_cast at hdec' ⊢; omega
        · rw [if_neg hd] at hcn_lt; rw [if_neg hd] at hdec'; push_cast at hdec' ⊢; omega
      -- reduce via check_loop_step then recurse
      have hmeas : n.val - v.val = n.val - (i.val + 1) := by rw [hv_val]
      have hi1 : v.val ≤ n.val := by rw [hv_val]; omega
      have hcn_ub' : (↑c : ℤ) + (descFrom nums n.val v.val : ℤ) ≤ (n.val : ℤ) := by
        rw [hv_val]; exact hcn_ub
      have hrec := ih (n.val - v.val) (by
        have : v.val = i.val + 1 := hv_val
        omega) c v rfl hi1 hcn_lb0 hcn_ub'
      obtain ⟨z, hz_eq, hz_val⟩ := hrec
      refine ⟨z, ?_, ?_⟩
      · rw [check_loop_step, hbody_eq, Std.pure_bind]
        exact hz_eq
      -- arithmetic combination
      have hdec : descFrom nums n.val i.val =
          (if DescendingAt nums i.val then 1 else 0) + descFrom nums n.val (i.val + 1) :=
        descFrom_succ nums n.val i.val hin
      rw [hv_val] at hz_val
      rw [hz_val, hdec]
      by_cases hd : DescendingAt nums i.val
      · rw [if_pos hd] at hcn_lt ⊢; push_cast; omega
      · rw [if_neg hd] at hcn_lt ⊢; push_cast; omega
    · -- base case: i = n
      have hi_eq : i.val = n.val := by omega
      have hbody := body_eq_ge nums n cnt i (by simpa using hin)
      have hstep := check_loop_step nums n cnt i
      have hloop : Aegis.Check.check_loop nums n cnt i = ok cnt := by
        rw [hstep, hbody, Std.pure_bind]
      have hds : descFrom nums n.val i.val = 0 := by
        rw [hi_eq]; exact descFrom_self nums n.val
      refine ⟨cnt, hloop, ?_⟩
      rw [hds]; push_cast; omega

/-! ### Formula for `check` -/

/-- The check function computes the descent count threshold. -/
theorem check_eq (nums : Slice Std.I64) (hlen : 1 ≤ nums.val.length)
    (hlen_ub : nums.val.length ≤ 100) :
    Aegis.Check.check nums = ok (decide (descFrom nums nums.val.length 0 ≤ 1)) := by
  unfold Aegis.Check.check
  have hlenval : (Slice.len nums).val = nums.val.length := Slice.len_val nums
  have hn0 : ¬ (Slice.len nums = 0#usize) := by
    intro h
    have : (Slice.len nums).val = 0 := by rw [h]; rfl
    omega
  rw [if_neg hn0]
  have hn100 : (Slice.len nums).val ≤ 100 := by
    rw [hlenval]; exact hlen_ub
  have hzero : (0#usize).val = 0 := rfl
  have hzeroi : ((0#i64 : Std.I64) : ℤ) = 0 := rfl
  have hloop := check_loop_eq nums (Slice.len nums) hn100 hlenval 0#i64 0#usize
    (by rw [hzero]; exact Nat.zero_le _) (by norm_num) (by
      rw [hzero, hzeroi]
      simp only [zero_add]
      have := descFrom_le nums (Slice.len nums).val 0
      push_cast
      omega)
  obtain ⟨z, hz_eq, hz_val⟩ := hloop
  rw [hz_eq, Std.pure_bind]
  congr 1
  -- goal: (z <= 1#i64) = decide (descFrom nums nums.val.length 0 ≤ 1)
  show decide (z ≤ 1#i64) = decide (descFrom nums nums.val.length 0 ≤ 1)
  have hiff : (z ≤ 1#i64) ↔ (descFrom nums nums.val.length 0 ≤ 1) := by
    rw [IScalar.le_equiv]
    simp only [show ((↑(1#i64) : ℤ)) = 1 from rfl]
    have hzdesc : (↑z : ℤ) = (descFrom nums (Slice.len nums).val 0 : ℤ) := by
      rw [hz_val, hzeroi]; simp
    rw [hlenval] at hzdesc
    rw [hzdesc]
    exact_mod_cast Iff.rfl
  exact decide_eq_decide.mpr hiff

/-- `descFrom nums n 0` counts descents over all of `range n`. -/
theorem descFrom_zero_eq (nums : Slice Std.I64) (n : ℕ) :
    descFrom nums n 0 = ((List.range n).filter (fun i => DescendingAt nums i)).length := by
  unfold descFrom
  simp

/-! ### Cyclic reachability -/

/-- For `j < n - 1`, the position `(s + j) % n` is not the gap `(s + (n-1)) % n`. -/
theorem reachable_ne_gap (n s j : ℕ) (hj : j < n - 1) :
    (s + j) % n ≠ (s + (n - 1)) % n := by
  intro h
  have hle : s + j ≤ s + (n - 1) := by omega
  have hdvd : n ∣ ((s + (n - 1)) - (s + j)) :=
    (Nat.modEq_iff_dvd' hle).mp h
  have heq : (s + (n - 1)) - (s + j) = n - 1 - j := by omega
  rw [heq] at hdvd
  have hlt : n - 1 - j < n := by omega
  have hpos : 0 < n - 1 - j := by omega
  have := Nat.le_of_dvd hpos hdvd
  omega

/-- Reachability of positions: for `p < n` with `p` not the gap, there is a valid `j`. -/
theorem reachable_of_ne_gap (n s p : ℕ) (hn : 1 ≤ n) (hs : s < n) (hp : p < n)
    (hpne : p ≠ (s + (n - 1)) % n) :
    ∃ j, j < n - 1 ∧ (s + j) % n = p := by
  refine ⟨(p + (n - s)) % n, ?_, ?_⟩
  · -- j < n and j ≠ n - 1
    have hjlt : (p + (n - s)) % n < n := Nat.mod_lt _ (by omega)
    by_contra hge
    push_neg at hge
    -- then j = n - 1
    have hj : (p + (n - s)) % n = n - 1 := by omega
    apply hpne
    -- s + j ≡ p + n ≡ p [MOD n], and j ≡ n - 1, so p ≡ s + n - 1 [MOD n]
    have hmod : (s + (p + (n - s)) % n) % n = p % n := by
      have h1 : (p + (n - s)) % n ≡ p + (n - s) [MOD n] := Nat.mod_modEq _ _
      have h2 : s + (p + (n - s)) % n ≡ s + (p + (n - s)) [MOD n] := h1.add_left s
      have heq1 : s + (p + (n - s)) = p + n := by omega
      rw [heq1] at h2
      have h3 : p + n ≡ p [MOD n] := by
        unfold Nat.ModEq
        simp [Nat.add_mod_right]
      have h4 : s + (p + (n - s)) % n ≡ p [MOD n] := h2.trans h3
      exact h4
    -- now substitute hj: (p+(n-s))%n = n-1
    rw [hj] at hmod
    -- hmod : (s + (n - 1)) % n = p % n
    show p = (s + (n - 1)) % n
    rw [Nat.mod_eq_of_lt hp] at hmod
    omega
  · -- (s + j) % n = p
    have h1 : (p + (n - s)) % n ≡ p + (n - s) [MOD n] := Nat.mod_modEq _ _
    have h2 : s + (p + (n - s)) % n ≡ s + (p + (n - s)) [MOD n] := h1.add_left s
    have heq1 : s + (p + (n - s)) = p + n := by omega
    rw [heq1] at h2
    have h3 : p + n ≡ p [MOD n] := by
      unfold Nat.ModEq; simp [Nat.add_mod_right]
    have h4 : s + (p + (n - s)) % n ≡ p [MOD n] := h2.trans h3
    unfold Nat.ModEq at h4
    rw [Nat.mod_eq_of_lt hp] at h4
    exact h4

/-! ### Part C: combinatorial equivalence -/

/-- Indexing identity: for `n ≥ 2`, `((s+j)%n + 1)%n = (s+j+1)%n`. -/
theorem idx_succ_mod (n s j : ℕ) (hn : 2 ≤ n) :
    ((s + j) % n + 1) % n = (s + j + 1) % n := by
  rw [show s + j + 1 = (s + j) + 1 from rfl, Nat.add_mod (s + j) 1 n,
      Nat.mod_eq_of_lt (by omega : (1 : ℕ) < n)]

/-- For `n ≥ 2`, cyc-sortedness from `s` is equivalent to: every descent position
    equals the gap `(s + (n-1)) % n`. Here `n = nums.val.length`. -/
theorem cyc_iff_descents_gap (nums : Slice Std.I64) (s : ℕ)
    (hn : 2 ≤ nums.val.length) (hs : s < nums.val.length) :
    (∀ j, j < nums.val.length - 1 →
        elt nums ((s + j) % nums.val.length) ≤ elt nums ((s + j + 1) % nums.val.length)) ↔
     (∀ p, p < nums.val.length → DescendingAt nums p → p = (s + (nums.val.length - 1)) % nums.val.length) := by
  set n := nums.val.length with hndef
  constructor
  · intro hcyc p hp hdesc
    by_contra hpne
    obtain ⟨j, hj, hjp⟩ := reachable_of_ne_gap n s p (by omega) hs hp hpne
    -- DescendingAt nums p = elt nums p > elt nums ((p+1)%n)
    have hdesc' : elt nums p > elt nums ((p + 1) % n) := hdesc
    rw [← hjp] at hdesc'
    -- now hdesc' : elt nums ((s+j)%n) > elt nums (((s+j)%n + 1) % n)
    have hlt : elt nums ((s + j) % n) > elt nums (((s + j) % n + 1) % n) := hdesc'
    have hidx := idx_succ_mod n s j hn
    rw [hidx] at hlt
    -- contradiction with hcyc
    exact absurd (hcyc j hj) (not_le.mpr hlt)
  · intro hgap j hj
    by_contra hlt
    push_neg at hlt
    -- elt nums ((s+j)%n) > elt nums ((s+j+1)%n) means DescendingAt at p = (s+j)%n
    have hdec : DescendingAt nums ((s + j) % n) := by
      unfold DescendingAt
      have hidx := idx_succ_mod n s j hn
      rw [hidx]
      exact hlt
    have hplen : (s + j) % n < n := Nat.mod_lt _ (by omega)
    have := hgap ((s + j) % n) hplen hdec
    exact reachable_ne_gap n s j hj this

/-- For any `g < n` (with `n ≥ 1`) there is an `s < n` whose gap is `g`. -/
theorem exists_gap_eq (n g : ℕ) (hn : 1 ≤ n) (hg : g < n) :
    ∃ s, s < n ∧ (s + (n - 1)) % n = g := by
  refine ⟨(g + 1) % n, Nat.mod_lt _ (by omega), ?_⟩
  -- ((g+1)%n + (n-1)) % n = g
  have h2 : (g + 1) % n + (n - 1) ≡ (g + 1) + (n - 1) [MOD n] :=
    (Nat.mod_modEq (g + 1) n).add_right (n - 1)
  have h3 : (g + 1) + (n - 1) = g + n := by omega
  rw [h3] at h2
  have h4 : g + n ≡ g [MOD n] := by
    unfold Nat.ModEq; simp [Nat.add_mod_right]
  have h5 : (g + 1) % n + (n - 1) ≡ g [MOD n] := h2.trans h4
  unfold Nat.ModEq at h5
  rw [Nat.mod_eq_of_lt hg] at h5
  exact h5

/-- A descent cannot occur at index 0 when `n = 1`. -/
theorem no_descent_one (nums : Slice Std.I64) (hlen : nums.val.length = 1) :
    ¬ DescendingAt nums 0 := by
  unfold DescendingAt
  rw [hlen]
  simp

/-- A nodup list has at most one element iff all its elements are equal. -/
theorem length_le_one_iff_all_eq (L : List ℕ) (hnd : L.Nodup) :
    L.length ≤ 1 ↔ ∃ g, ∀ x ∈ L, x = g := by
  constructor
  · intro h
    rcases L with _ | ⟨a, rest⟩
    · exact ⟨0, by simp⟩
    · refine ⟨a, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rfl
      · have hrlen : rest.length = 0 := by
            have : (a :: rest).length = rest.length + 1 := rfl
            omega
        have : rest = [] := List.length_eq_zero_iff.mp hrlen
        subst this
        simp at hx
  · rintro ⟨g, hg⟩
    rcases L with _ | ⟨a, rest⟩
    · simp
    · -- rest nodup, all its elements equal a (= g), so rest is empty
      have ha : a ∈ a :: rest := by simp
      have hga : a = g := hg a ha
      have hrest : rest = [] := by
        rcases rest with _ | ⟨b, rest'⟩
        · rfl
        · exfalso
          have hb : b ∈ a :: b :: rest' := by simp
          have hgb : b = g := hg b hb
          have hab : a = b := by rw [hga, hgb]
          have hanot : a ∉ b :: rest' := (List.nodup_cons.mp hnd).1
          rw [hab] at hanot
          exact hanot (by simp)
      subst hrest
      simp

/-- Main combinatorial equivalence: the descent count is at most one iff there
    is a rotation that is cyclically sorted. -/
theorem descFrom_zero_le_one_iff (nums : Slice Std.I64) (hlen : 1 ≤ nums.val.length) :
    descFrom nums nums.val.length 0 ≤ 1 ↔
      ∃ s, s < nums.val.length ∧
        (∀ j, j < nums.val.length - 1 →
          elt nums ((s + j) % nums.val.length) ≤ elt nums ((s + j + 1) % nums.val.length)) := by
  set n := nums.val.length with hndef
  have hn1 : 1 ≤ n := hlen
  rcases Nat.lt_or_ge n 2 with hn1' | hn2
  · -- n = 1
    have hn_eq : n = 1 := by omega
    constructor
    · intro _
      refine ⟨0, by omega, ?_⟩
      intro j hj
      omega
    · intro _
      rw [descFrom_zero_eq]
      have hempty : (List.range n).filter (fun i => DescendingAt nums i) = [] := by
        rw [hn_eq, List.range_one]
        simp [no_descent_one nums (hndef.symm.trans hn_eq)]
      rw [hempty]; simp
  · -- n ≥ 2
    -- membership characterization of the descent list
    set L := (List.range n).filter (fun i => DescendingAt nums i) with hLdef
    have hLnodup : L.Nodup := by
      rw [hLdef]
      exact (List.nodup_range).filter _
    have hLmem : ∀ p, p ∈ L ↔ (p < n ∧ DescendingAt nums p) := by
      intro p
      rw [hLdef]
      simp [List.mem_filter, List.mem_range]
    have hLlen : descFrom nums n 0 = L.length := by rw [descFrom_zero_eq]
    have hgap_iff : (∃ s, s < n ∧
        (∀ j, j < n - 1 →
          elt nums ((s + j) % n) ≤ elt nums ((s + j + 1) % n))) ↔
        (∃ g, ∀ x ∈ L, x = g) := by
      constructor
      · rintro ⟨s, hs, hcyc⟩
        have hgap := (cyc_iff_descents_gap nums s hn2 hs).mp hcyc
        refine ⟨(s + (n - 1)) % n, ?_⟩
        intro x hx
        obtain ⟨hxn, hxdesc⟩ := (hLmem x).mp hx
        exact hgap x hxn hxdesc
      · rintro ⟨g, hg⟩
        rcases List.eq_nil_or_concat L with hnil | ⟨L', a, hLconcat⟩
        · -- L empty: take s = 0, vacuous
          refine ⟨0, by omega, ?_⟩
          rw [cyc_iff_descents_gap nums 0 hn2 (by omega)]
          intro p hpx hpdesc
          have : p ∈ L := (hLmem p).mpr ⟨hpx, hpdesc⟩
          rw [hnil] at this
          exact absurd this (by simp)
        · -- L = L' ++ [a], all elements = g, and a ∈ L so g = a, g < n
          have haL : a ∈ L := by rw [hLconcat]; simp
          have hga : a = g := hg a haL
          have han : a < n := by
            have := (hLmem a).mp haL
            exact this.1
          have hgn : g < n := by rw [← hga]; exact han
          obtain ⟨s, hs, hsg⟩ := exists_gap_eq n g hn1 hgn
          refine ⟨s, hs, ?_⟩
          rw [cyc_iff_descents_gap nums s hn2 hs]
          intro p hpx hpdesc
          have hpg : p = g := hg p ((hLmem p).mpr ⟨hpx, hpdesc⟩)
          rw [hpg, ← hsg]
    rw [hLlen]
    rw [hgap_iff]
    exact length_le_one_iff_all_eq L hLnodup

end DevCheckLoop

end -- Aegis.Check.Code.CheckLoop

namespace AegisSpec.Check


/-- Let n = len(nums). The function returns a result r (i.e., it does not fail) and r = true if and only if there exists an integer s with 0 <= s < n such that for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n]. (This says nums is a rotation of a non-decreasing array.)
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_1 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∃ r, Aegis.Check.check nums = ok r ∧
      (r = true ↔ ∃ s, s < nums.val.length ∧ CycSortedFrom nums s) := by
  refine ⟨decide (DevCheckLoop.descFrom nums nums.val.length 0 ≤ 1), ?_, ?_⟩
  · exact DevCheckLoop.check_eq nums hlen_lb hlen_ub
  · rw [decide_eq_true_eq]
    exact DevCheckLoop.descFrom_zero_le_one_iff nums hlen_lb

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
  sorry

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
