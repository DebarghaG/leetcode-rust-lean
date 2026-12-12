import Aegis.CheckIfExist.Code.Funs

/-
Proof of `spec_4` (check-if-n-and-its-double-exist).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.CheckIfExist.check_if_exist`

LeetCode problem `check-if-n-and-its-double-exist`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.CheckIfExist

namespace AegisSpec.CheckIfExist

open Aeneas Aeneas.Std Result
open Aegis.CheckIfExist

/-! ## Correctness machinery for `check_if_exist`

The following section develops the semantic evaluation of `check_if_exist` and
the main extraction lemma `check_if_exist_eval_true` used to prove `spec_4`.
-/

set_option maxHeartbeats 1000000

/-! ### Primitive facts about `Std.Usize` -/

theorem tryMk_eq_ok (x : ℕ) (h : x < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.tryMk UScalarTy.Usize x = ok (UScalar.ofNatCore x h) := by
  unfold UScalar.tryMk UScalar.tryMkOpt
  have hb : UScalar.check_bounds UScalarTy.Usize x = true := by
    unfold UScalar.check_bounds
    rw [decide_eq_true_eq]; exact h
  rw [dif_pos hb]; rfl

theorem add_eq_ok (a b : Std.Usize) (h : a.val + b.val < 2 ^ UScalarTy.Usize.numBits) :
    a + b = ok (UScalar.ofNatCore (a.val + b.val) h) := by
  show a.add b = _
  unfold UScalar.add
  exact tryMk_eq_ok _ h

/-- numBits is at least 32. -/
theorem numBits_ge_32 : 32 ≤ UScalarTy.Usize.numBits := by
  have heq : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [heq]
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem cMax_u32 : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by decide

theorem one_val : (1#usize : Std.Usize).val = 1 := by
  exact UScalar.ofNatCore_val_eq (UScalar.bound_suffices UScalarTy.Usize 1 (by decide))

theorem zero_val : (0#usize : Std.Usize).val = 0 := by
  exact UScalar.ofNatCore_val_eq (UScalar.bound_suffices UScalarTy.Usize 0 (by decide))

theorem lt_iff (a b : Std.Usize) : (a < b) ↔ a.val < b.val := UScalar.lt_equiv a b
theorem le_iff (a b : Std.Usize) : (a ≤ b) ↔ a.val ≤ b.val := UScalar.le_equiv a b
theorem ne_iff (a b : Std.Usize) : (a ≠ b) ↔ a.val ≠ b.val := UScalar.neq_to_neq_val

/-- Adding `1` to an index stays in range on the value side. -/
theorem add_one_eq_ok (a : Std.Usize) (h : a.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    a + 1#usize = ok (UScalar.ofNatCore (a.val + 1) (by simpa [one_val] using h)) :=
  add_eq_ok a (1#usize) (by simpa [one_val] using h)

/-- `index_usize` succeeds for an in-range index. -/
theorem index_usize_eq_ok (arr : Slice Std.I64) (k : Std.Usize)
    (hk : (k : ℕ) < arr.val.length) :
    Slice.index_usize arr k = ok (arr.val[k.val]) := by
  have h : arr.val[k]? = some (arr.val[k.val]) := by
    show arr.val[(k : ℕ)]? = some (arr.val[k.val])
    exact List.getElem?_eq_getElem hk
  have h2 : arr[k]? = arr.val[k]? := rfl
  unfold Slice.index_usize
  rw [h2, h]

/-! ### The "double" condition, expressed via optional element access -/

/-- Boolean predicate that `arr[i] = 2 * arr[j']` as `I64` values, using the
optional element access so no bounds proofs are needed. -/
def Dbl (arr : Slice Std.I64) (i j' : Std.Usize) : Bool :=
  match arr[i]? with
  | none => false
  | some v1 => match arr[j']? with
      | none => false
      | some v2 => decide (v1.val = 2 * v2.val)

/-- The proposition that some in-range index `j'` (with `j ≤ j' < n`) forms a
double pair with `i`. -/
def InnerReach (arr : Slice Std.I64) (n i : Std.Usize) (found : Bool) (j : Std.Usize) : Prop :=
  found = true ∨ ∃ j' : Std.Usize, j.val ≤ j'.val ∧ j'.val < n.val ∧
    (i.val ≠ j'.val) ∧ Dbl arr i j'

set_option maxRecDepth 10000 in
theorem ofIntCore_val (x : ℤ)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (IScalar.ofIntCore x h).val = x := by
  have heq : IScalarTy.I64.numBits = 64 := rfl
  unfold IScalar.ofIntCore IScalar.val
  simp only [heq]
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat, heq]
  have h0 : (0 : ℤ) ≤ x % 2 ^ 64 := Int.emod_nonneg x (by norm_num)
  have h1 : x % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos x (by norm_num)
  have hlb : -(2:ℤ) ^ 63 ≤ x := by
    have := h.1; rw [heq] at this; simpa using this
  have hub : x < (2:ℤ) ^ 63 := by
    have := h.2; rw [heq] at this; simpa using this
  rcases le_or_gt 0 x with hx | hx
  · -- x ≥ 0: x % 2^64 = x, condition holds
    have hmod : x % 2 ^ 64 = x := Int.emod_eq_of_lt hx (by
      have : (0:ℤ) ≤ x := hx
      nlinarith [hub])
    have hnat : (x % 2 ^ 64).toNat = x.toNat := by rw [hmod]
    rw [hnat]
    have hxnat : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
    rw [if_pos (by
      have : (x.toNat : ℤ) < 2 ^ 63 := by rw [hxnat]; exact hub
      have : (x.toNat : ℤ) < 2 ^ 64 := by nlinarith
      exact_mod_cast (by omega : 2 * x.toNat < 2 ^ 64))]
    rw [hxnat]
  · -- x < 0: x % 2^64 = x + 2^64, condition fails
    have hmod : x % 2 ^ 64 = x + 2 ^ 64 := by
      have := Int.emod_emod_of_dvd x (dvd_refl (2 ^ 64))
      omega
    have hnat : (x % 2 ^ 64).toNat = (x + 2 ^ 64).toNat := by rw [hmod]
    rw [hnat]
    rw [if_neg (by
      have hge : (2:ℤ) ^ 63 ≤ x + 2 ^ 64 := by linarith [hlb]
      have : (2:ℤ) ^ 63 ≤ ((x + 2 ^ 64).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg (by linarith)]; exact hge
      have : (2:ℤ) ^ 64 ≤ 2 * ((x + 2 ^ 64).toNat : ℤ) := by linarith
      exact_mod_cast (by omega : ¬ (2 * (x + 2 ^ 64).toNat < 2 ^ 64)))]
    have hxnat : ((x + 2 ^ 64).toNat : ℤ) = x + 2 ^ 64 := by
      rw [Int.toNat_of_nonneg (by linarith)]
    rw [hxnat]; ring

/-! ### Primitive facts about `Std.I64` arithmetic -/

theorem mul_eq_ok (a b : Std.I64)
    (h : -2 ^ (64 - 1) ≤ a.val * b.val ∧ a.val * b.val < 2 ^ (64 - 1)) :
    a * b = ok (IScalar.ofIntCore (a.val * b.val)
      (by
        have heq : IScalarTy.I64.numBits = 64 := rfl
        rw [show IScalarTy.I64.numBits - 1 = 63 from by rw [heq]]
        exact h)) := by
  show a.mul b = _
  unfold IScalar.mul
  unfold IScalar.tryMk IScalar.tryMkOpt
  have hb : IScalar.check_bounds IScalarTy.I64 (a.val * b.val) = true := by
    unfold IScalar.check_bounds
    rw [decide_eq_true_eq]
    have heq : IScalarTy.I64.numBits = 64 := rfl
    rw [heq]
    exact h
  rw [dif_pos hb]; rfl

theorem slice_len_eq (arr : Slice Std.I64) : Slice.len arr = arr.val.length := rfl

/-- `Dbl` on in-range indices is the decision of the value equation. -/
theorem dbl_eq (arr : Slice Std.I64) (i j : Std.Usize)
    (hi : i.val < arr.val.length) (hj : j.val < arr.val.length) :
    Dbl arr i j = decide ((arr.val[i.val]).val = 2 * (arr.val[j.val]).val) := by
  unfold Dbl
  have hi? : arr.val[i.val]? = some (arr.val[i.val]) :=
    List.getElem?_eq_getElem hi
  have hj? : arr.val[j.val]? = some (arr.val[j.val]) :=
    List.getElem?_eq_getElem hj
  show (match arr[i.val]? with
      | none => false
      | some v1 => match arr[j.val]? with
          | none => false
          | some v2 => decide (v1.val = 2 * v2.val)) = _
  rw [show arr[i.val]? = arr.val[i.val]? from rfl,
      show arr[j.val]? = arr.val[j.val]? from rfl, hi?, hj?]

/-- One step of the inner body at an in-range index, when `found = false` and
`i ≠ j`. -/
theorem inner_body_step (arr : Slice Std.I64) (n i j : Std.Usize)
    (hj : j.val < n.val) (hi : i.val < n.val) (hij : i.val ≠ j.val)
    (hn : n.val = arr.val.length)
    (hjb : j.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hbj : -1000 ≤ (arr.val[j.val]'(hj.trans_eq hn)).val ∧
      (arr.val[j.val]'(hj.trans_eq hn)).val ≤ 1000) :
    check_if_exist_loop0_loop0.body arr n i false j =
      ok (ControlFlow.cont (Dbl arr i j, UScalar.ofNatCore (j.val + 1) hjb)) := by
  rw [check_if_exist_loop0_loop0.body.eq_def]
  have hjn : j < n := lt_iff j n |>.mpr hj
  rw [if_pos hjn, if_neg (by simp)]
  -- the outer `if i != j`
  have hineq : i ≠ j := fun h => hij (congrArg UScalar.val h)
  have hij' : (i != j) = true := by
    cases hiv : (i != j) with
    | false => exact absurd hiv (by simp [hineq])
    | true => rfl
  rw [if_pos hij']
  -- resolve the index_usize calls
  simp only [index_usize_eq_ok arr i (hi.trans_eq hn),
      index_usize_eq_ok arr j (hj.trans_eq hn)]
  -- resolve the multiplication 2#i64 * (arr[j])
  have h2 : (2#i64 : Std.I64).val = 2 := rfl
  have hj1 : j + 1#usize = ok (UScalar.ofNatCore (j.val + 1) hjb) :=
    add_one_eq_ok j hjb
  -- the product as an `ok`-wrapped Result
  have hbig64 : (2000 : ℤ) < 2 ^ (64 - 1) := by norm_num
  have hbig : (2000 : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1) := by
    have heq : IScalarTy.I64.numBits = 64 := rfl
    rw [heq]; exact hbig64
  have hbound : -2 ^ (IScalarTy.I64.numBits - 1) ≤
      2 * (arr.val[j.val]'(hj.trans_eq hn)).val ∧
      2 * (arr.val[j.val]'(hj.trans_eq hn)).val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    obtain ⟨hl, hr⟩ := hbj
    constructor <;> linarith [hl, hr, hbig]
  have hprodval : (2#i64 : Std.I64) * arr.val[j.val]'(hj.trans_eq hn) =
      ok (IScalar.ofIntCore (2 * (arr.val[j.val]'(hj.trans_eq hn)).val) hbound) := by
    apply mul_eq_ok
    rw [h2]
    obtain ⟨hl, hr⟩ := hbj
    constructor <;> linarith [hl, hr, hbig]
  -- rewrite Dbl via dbl_eq
  rw [dbl_eq arr i j (hi.trans_eq hn) (hj.trans_eq hn)]
  -- reduce the inner do-block binds
  simp only [bind_ok]
  -- reduce the multiplication bind and the j1 bind
  rw [hprodval, bind_ok, hj1]
  -- now reduce the inner if and compare cont tuples
  have hval : (IScalar.ofIntCore
      (2 * (arr.val[j.val]'(hj.trans_eq hn)).val) hbound).val
      = 2 * (arr.val[j.val]'(hj.trans_eq hn)).val :=
    ofIntCore_val _ hbound
  have hinj : ∀ a b : Std.I64, a.val = b.val → a = b := by
    intro a b hab
    have hbv : a.bv = b.bv := by
      apply BitVec.eq_of_toInt_eq
      show a.val = b.val
      exact hab
    exact I64.bv_eq_imp_eq_iff.mpr hbv
  by_cases hc : (arr.val[i.val]'(hi.trans_eq hn)) =
      IScalar.ofIntCore (2 * (arr.val[j.val]'(hj.trans_eq hn)).val) hbound
  · rw [if_pos hc]
    simp only [bind_ok]
    have hval2 : ((arr.val[i.val]'(hi.trans_eq hn)).val) =
        2 * (arr.val[j.val]'(hj.trans_eq hn)).val := by rw [hc, hval]
    have hd : (decide ((arr.val[i.val]'(hi.trans_eq hn)).val =
        2 * (arr.val[j.val]'(hj.trans_eq hn)).val)) = true :=
      decide_eq_true_eq.mpr hval2
    rw [hd]
  · rw [if_neg hc]
    simp only [bind_ok]
    have hc' : (arr.val[i.val]'(hi.trans_eq hn)).val ≠
        2 * (arr.val[j.val]'(hj.trans_eq hn)).val := by
      intro hcon
      apply hc
      exact hinj _ _ (by rw [hval]; exact hcon)
    have hd : (decide ((arr.val[i.val]'(hi.trans_eq hn)).val =
        2 * (arr.val[j.val]'(hj.trans_eq hn)).val)) = false :=
      decide_eq_false_iff_not.mpr hc'
    rw [hd]

/-- The inner loop, starting from index `j`, scans indices `j, …, n-1`. Its
result is `true` exactly when `found` already was `true` or some index forms a
double pair with `i`. -/
theorem inner_loop_eval (arr : Slice Std.I64) (n : Std.Usize) (i : Std.Usize)
    (hi : i.val < n.val) (hn : n.val = arr.val.length) (hlen : n.val ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < n.val),
      -1000 ≤ (arr.val[k]'(hk.trans_eq hn)).val ∧
        (arr.val[k]'(hk.trans_eq hn)).val ≤ 1000)
    (found : Bool) (j : Std.Usize) (hj : j.val ≤ n.val) :
    ∃ b : Bool, check_if_exist_loop0_loop0 arr n found i j = ok b ∧
      (b = true → InnerReach arr n i found j) := by
  -- strong induction on the remaining number of iterations
  revert hj
  induction hm : (n.val - j.val) using Nat.strong_induction_on generalizing j found with
  | _ m IH =>
    subst hm
    intro hj
    rw [check_if_exist_loop0_loop0.eq_def]
    -- unfold the loop one step
    rw [Aeneas.Std.loop.eq_1]
    by_cases hjn : j.val < n.val
    · -- in range: run one body step
      rcases Bool.eq_false_or_eq_true found with hf | hf
      · -- found = true: loop returns immediately
        subst hf
        refine ⟨true, ?_, fun _ => Or.inl rfl⟩
        have hjn' : j < n := lt_iff j n |>.mpr hjn
        have hbody : check_if_exist_loop0_loop0.body arr n i true j
            = ok (ControlFlow.done true) := by
          rw [check_if_exist_loop0_loop0.body.eq_def]
          rw [if_pos hjn', if_pos rfl]
        dsimp only
        rw [hbody]
        simp only [bind_ok]
      · -- found = false: scan index j
        subst hf
        -- the body evaluates one step; record the bound on arr[j]
        have hnlt : n.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax n
        have hjb : j.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have hlt : j.val < n.val := hjn
          omega
        have hbj := hbounds j.val hjn
        -- the recursive call on the next index, with the decide result as new `found`
        have hnext : n.val - (j.val + 1) < n.val - j.val := by omega
        have hjle : j.val + 1 ≤ UScalar.cMax UScalarTy.Usize := by
          rw [cMax_u32]; omega
        have hval : (UScalar.ofNatCore (j.val + 1) hjb).val = j.val + 1 :=
          UScalar.ofNatCore_val_eq (UScalar.bound_suffices UScalarTy.Usize _ hjle)
        have heq : n.val - (UScalar.ofNatCore (j.val + 1) hjb).val = n.val - (j.val + 1) := by
          rw [hval]
        have hle : (UScalar.ofNatCore (j.val + 1) hjb).val ≤ n.val := by
          rw [hval]; omega
        -- the body value, depending on whether `i = j`
        by_cases hij : i.val = j.val
        · -- i = j: body returns cont (false, j+1)
          have hijneq : i = j := UScalar.val_eq_imp_iff.mpr hij
          have hbody : check_if_exist_loop0_loop0.body arr n i false j =
              ok (ControlFlow.cont (false, UScalar.ofNatCore (j.val + 1) hjb)) := by
            rw [check_if_exist_loop0_loop0.body.eq_def]
            have hjn' : j < n := lt_iff j n |>.mpr hjn
            rw [if_pos hjn', if_neg (by simp), hijneq]
            simp [add_one_eq_ok j hjb]
          obtain ⟨b, hbloop, hbreach⟩ :=
            IH (n.val - (j.val + 1)) hnext false
              (UScalar.ofNatCore (j.val + 1) hjb) heq hle
          refine ⟨b, ?_, ?_⟩
          · dsimp only
            rw [hbody, bind_ok]
            exact hbloop
          · intro hbt
            have hrec := hbreach hbt
            rcases hrec with hrec | ⟨j', hj'le, hj'n, hij', hdbl⟩
            · exact absurd hrec (by simp)
            · exact Or.inr ⟨j', by omega, hj'n, hij', hdbl⟩
        · -- i ≠ j: body returns cont (Dbl arr i j, j+1)
          have hbody := inner_body_step arr n i j hjn hi hij hn hjb hbj
          obtain ⟨b, hbloop, hbreach⟩ :=
            IH (n.val - (j.val + 1)) hnext (Dbl arr i j)
              (UScalar.ofNatCore (j.val + 1) hjb) heq hle
          refine ⟨b, ?_, ?_⟩
          · dsimp only
            rw [hbody, bind_ok]
            exact hbloop
          · intro hbt
            have hrec := hbreach hbt
            by_cases hd : Dbl arr i j = true
            · -- pair found at index j itself
              refine Or.inr ⟨j, le_refl _, hjn, hij, ?_⟩
              have heqdbl := dbl_eq arr i j (hi.trans_eq hn) (hjn.trans_eq hn)
              rw [heqdbl] at hd ⊢
              exact decide_eq_true_eq.mp hd
            · -- no pair at j; rely on the recursive call
              rcases hrec with hrec | ⟨j', hj'le, hj'n, hij', hdbl⟩
              · exact absurd hrec hd
              · exact Or.inr ⟨j', by omega, hj'n, hij', hdbl⟩
    · -- j ≥ n: loop terminates immediately, returns found
      have hje : j.val = n.val := le_antisymm hj (Nat.le_of_not_lt hjn)
      have hbody : check_if_exist_loop0_loop0.body arr n i found j
          = ok (ControlFlow.done found) := by
        rw [check_if_exist_loop0_loop0.body.eq_def]
        rw [if_neg (by simpa using hjn)]
      refine ⟨found, ?_, ?_⟩
      · dsimp only
        rw [hbody]
        simp only [bind_ok]
      · intro hbt
        exact Or.inl hbt

/-- Reachability proposition for the outer loop: starting from index `i`,
some scanned index `k` (with `i ≤ k < n`) found a double pair via the inner
loop. -/
def OuterReach (arr : Slice Std.I64) (n i : Std.Usize) (found : Bool) : Prop :=
  ∃ k : Std.Usize, i.val ≤ k.val ∧ k.val < n.val ∧
    (InnerReach arr n k found (0#usize))

set_option maxRecDepth 4000 in
/-- The outer loop, starting from index `i`, scans indices `i, …, n-1`. Its
result is `true` exactly when `found` was already `true` or some index found a
double pair via the inner loop. -/
theorem outer_loop_eval (arr : Slice Std.I64) (n : Std.Usize)
    (hlen : n.val ≤ 500) (hn : n.val = arr.val.length)
    (hbounds : ∀ (k : Nat) (hk : k < n.val),
      -1000 ≤ (arr.val[k]'(hk.trans_eq hn)).val ∧
        (arr.val[k]'(hk.trans_eq hn)).val ≤ 1000)
    (found : Bool) (hfound : found = false) (i : Std.Usize) (hi : i.val ≤ n.val) :
    ∃ b : Bool, check_if_exist_loop0 arr n found i = ok b ∧
      (b = true → OuterReach arr n i found) := by
  -- strong induction on n.val - i.val
  revert hi
  induction hm : (n.val - i.val) using Nat.strong_induction_on generalizing i found with
  | _ m IH =>
    subst hm
    intro hi
    by_cases hin : i.val < n.val
    · -- in range: run one body step
      subst hfound
      -- found = false: scan index i with inner loop from index 0
      obtain ⟨binner, hinnerloop, hinnerreach⟩ :=
        inner_loop_eval arr n i
          (by exact hin)
          hn hlen hbounds false
          (0#usize)
          (Nat.zero_le _)
      have hnlt : n.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax n
      have hlt2 : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have : i.val + 1 ≤ n.val := by omega
        omega
      have hval2 : (UScalar.ofNatCore (i.val + 1) hlt2).val = i.val + 1 :=
        UScalar.ofNatCore_val_eq (UScalar.bound_suffices UScalarTy.Usize _ (by rw [cMax_u32]; omega))
      have hle2 : (UScalar.ofNatCore (i.val + 1) hlt2).val ≤ n.val := by
        rw [hval2]; omega
      -- the body value, depending on whether the inner loop found a pair
      have hbody : check_if_exist_loop0.body arr n false i =
          ok (ControlFlow.cont
            (binner, UScalar.ofNatCore (i.val + 1) hlt2)) := by
        rw [check_if_exist_loop0.body.eq_def]
        have hin' : i < n := lt_iff i n |>.mpr hin
        rw [if_pos hin', if_neg (by simp)]
        rw [hinnerloop, add_one_eq_ok i hlt2]
        simp only [bind_ok]
      by_cases hb : binner = true
      · -- a pair was found at index i: continue to the next index with
        -- found = true, which terminates immediately
        subst hb
        refine ⟨true, ?_, ?_⟩
        · -- unfold the outer loop one more step; the body at index i+1 with
          -- found = true returns done true (regardless of the range test)
          have hbody1 : check_if_exist_loop0.body arr n true
              (UScalar.ofNatCore (i.val + 1) hlt2)
              = ok (ControlFlow.done true) := by
            rw [check_if_exist_loop0.body.eq_def]
            split
            · rw [if_pos rfl]
            · rfl
          -- the outer loop at `i` continues at `i+1` with found = true, then
          -- terminates immediately
          have hstep : check_if_exist_loop0 arr n false i =
              check_if_exist_loop0 arr n true (UScalar.ofNatCore (i.val + 1) hlt2) := by
            rw [check_if_exist_loop0.eq_def, Aeneas.Std.loop.eq_1]
            dsimp only
            rw [hbody, bind_ok]
            rfl
          have hstep2 : check_if_exist_loop0 arr n true (UScalar.ofNatCore (i.val + 1) hlt2)
              = ok true := by
            rw [check_if_exist_loop0.eq_def, Aeneas.Std.loop.eq_1]
            dsimp only
            rw [hbody1]
            simp only [bind_ok]
          exact hstep.trans hstep2
        · intro _
          exact ⟨i, le_refl _, hin, hinnerreach rfl⟩
      · -- no pair at i; recurse on the next index with found = false
        have hbfalse : binner = false := by simpa using hb
        subst hbfalse
        obtain ⟨b, hbloop, hbreach⟩ :=
          IH (n.val - (i.val + 1)) (by omega) false
            rfl (UScalar.ofNatCore (i.val + 1) hlt2)
            (by rw [hval2]) hle2
        refine ⟨b, ?_, ?_⟩
        · have hstep : check_if_exist_loop0 arr n false i =
              check_if_exist_loop0 arr n false (UScalar.ofNatCore (i.val + 1) hlt2) := by
            rw [check_if_exist_loop0.eq_def, Aeneas.Std.loop.eq_1]
            dsimp only
            rw [hbody, bind_ok]
            rfl
          exact hstep.trans hbloop
        · intro hbt
          have hrec := hbreach hbt
          rcases hrec with ⟨k, hkle, hkn, hkr⟩
          exact ⟨k, by omega, hkn, hkr⟩
    · -- i ≥ n: loop terminates immediately, returns found (= false)
      subst hfound
      have hbody : check_if_exist_loop0.body arr n false i
          = ok (ControlFlow.done false) := by
        rw [check_if_exist_loop0.body.eq_def]
        rw [if_neg (by simpa using hin)]
      refine ⟨false, ?_, ?_⟩
      · rw [check_if_exist_loop0.eq_def, Aeneas.Std.loop.eq_1]
        dsimp only
        rw [hbody]
        simp only [bind_ok]
      · intro hbt
        exact absurd hbt (by simp)

/-- Evaluating `check_if_exist` on an array satisfying the preconditions: if it
returns `true`, there are distinct in-range indices `k, j'` with
`arr[k] = 2 * arr[j']`. -/
theorem check_if_exist_eval_true (arr : Slice Std.I64)
    (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hres : check_if_exist arr = ok true) :
    ∃ (k j' : Nat) (hk : k < arr.val.length) (hj' : j' < arr.val.length),
      k ≠ j' ∧ (arr.val[k]'hk).val = 2 * (arr.val[j']'hj').val := by
  have hn : (Slice.len arr).val = arr.val.length := slice_len_eq arr
  have hlen : (Slice.len arr).val ≤ 500 := by rw [hn]; exact hlen_hi
  have hbounds' : ∀ (k : Nat) (hk : k < (Slice.len arr).val),
      -1000 ≤ (arr.val[k]'(hk.trans_eq hn)).val ∧
        (arr.val[k]'(hk.trans_eq hn)).val ≤ 1000 := by
    intro k hk; exact hbounds k (hk.trans_eq hn)
  have hi0 : (0#usize).val ≤ (Slice.len arr).val := Nat.zero_le _
  obtain ⟨b, hloop, hreach⟩ :=
    outer_loop_eval arr (Slice.len arr) hlen hn hbounds' false rfl (0#usize) hi0
  have hloop' : check_if_exist_loop0 arr (Slice.len arr) false (0#usize) = ok b := hloop
  have hres' : check_if_exist arr = ok b := by
    show check_if_exist_loop0 arr (Slice.len arr) false (0#usize) = ok b
    exact hloop'
  have hbtrue : b = true := by
    have hbt : (ok b : Result Bool) = ok true := by rw [← hres', hres]
    exact (Result.ok.injEq ..).mp hbt
  have hout : OuterReach arr (Slice.len arr) (0#usize) false := hreach hbtrue
  obtain ⟨k, hk0, hkn, hinner⟩ := hout
  -- InnerReach at index k with found = false
  rcases hinner with hf | ⟨j', hj'le, hj'n, hkj', hdbl⟩
  · exact absurd hf (by simp)
  · -- k ≠ j' and Dbl arr k j'
    have hklen : k.val < arr.val.length := by rw [← hn]; exact hkn
    have hj'len : j'.val < arr.val.length := by rw [← hn]; exact hj'n
    -- evaluate Dbl
    have hdb := dbl_eq arr k j' hklen hj'len
    -- Dbl arr k j' = true since the loop found it
    by_cases hd : Dbl arr k j' = true
    · rw [hdb] at hd
      have heq : (arr.val[k.val]).val = 2 * (arr.val[j'.val]).val :=
        decide_eq_true_eq.mp hd
      refine ⟨k.val, j'.val, hklen, hj'len, ?_, heq⟩
      intro h
      exact hkj' h
    · exact absurd hd (by simpa using hdbl)

def contents (arr : Slice Std.I64) : List ℤ := arr.val.map (fun x => x.val)

def HasDoublePair (arr : Slice Std.I64) : Prop :=
  ∃ (i : Nat) (hi : i < arr.val.length) (j : Nat) (hj : j < arr.val.length),
    i ≠ j ∧ (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val

def IsPermIndex (n : Nat) (p : Nat → Nat) : Prop :=
  (∀ k, k < n → p k < n) ∧
    (∀ k₁ k₂, k₁ < n → k₂ < n → p k₁ = p k₂ → k₁ = k₂)

def permutedContents (arr : Slice Std.I64) (p : Nat → Nat)
    (hp : ∀ k, k < arr.val.length → p k < arr.val.length) : List ℤ :=
  List.ofFn (fun k : Fin arr.val.length => (arr.val[p k.1]'(hp k.1 k.2)).val)

/-- Whenever check_if_exist returns a result r, r = true if and only if there exist indices i and j such that 0 <= i < len(arr), 0 <= j < len(arr), i != j, and arr[i] = 2 * arr[j] as mathematical integers. If no such pair of indices exists, then r = false.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_1 (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (r : Bool) (hr : check_if_exist arr = ok r) :
    (r = true ↔ HasDoublePair arr) ∧ (¬ HasDoublePair arr → r = false) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (r : Bool) (hr : check_if_exist arr = ok r), (r = true ↔ HasDoublePair arr) ∧ (¬ HasDoublePair arr → r = false)) := by
  sorry

/-- For every arr satisfying the preconditions, the call check_if_exist arr returns a Bool result r and does not fail, panic, go out of bounds, or overflow.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_2 (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    ∃ (r : Bool), check_if_exist arr = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000), ∃ (r : Bool), check_if_exist arr = ok r) := by
  sorry

/-- Whenever check_if_exist returns true, there exist indices i and j such that 0 <= i < len(arr), 0 <= j < len(arr), i != j, arr[i] is even, arr[j] = arr[i] / 2 using exact integer division, and arr[i] = 2 * arr[j].
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_3 (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    check_if_exist arr = ok true →
      ∃ (i : Nat) (hi : i < arr.val.length) (j : Nat) (hj : j < arr.val.length),
        i ≠ j ∧ 2 ∣ (arr.val[i]'hi).val ∧
          (arr.val[j]'hj).val = (arr.val[i]'hi).val / 2 ∧
          (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000), check_if_exist arr = ok true →
      ∃ (i : Nat) (hi : i < arr.val.length) (j : Nat) (hj : j < arr.val.length),
        i ≠ j ∧ 2 ∣ (arr.val[i]'hi).val ∧
          (arr.val[j]'hj).val = (arr.val[i]'hi).val / 2 ∧
          (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val) := by
  sorry

/-- Whenever check_if_exist returns true, there exists an index j with 0 <= j < len(arr) such that -500 <= arr[j] <= 500 and there exists an index i with 0 <= i < len(arr), i != j, and arr[i] = 2 * arr[j].
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_4 (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    check_if_exist arr = ok true →
      ∃ (j : Nat) (hj : j < arr.val.length),
        -500 ≤ (arr.val[j]'hj).val ∧ (arr.val[j]'hj).val ≤ 500 ∧
          ∃ (i : Nat) (hi : i < arr.val.length),
            i ≠ j ∧ (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val := by
  intro hres
  obtain ⟨k, j', hk, hj', hkj', heq⟩ :=
    check_if_exist_eval_true arr hlen_hi hbounds hres
  -- bound on arr[k]
  obtain ⟨hkl, hkr⟩ := hbounds k hk
  -- arr[j'] bounds from arr[k] = 2 * arr[j']
  refine ⟨j', hj', ?_, ?_, k, hk, hkj', heq⟩
  · omega
  · omega

theorem spec_4_neg :
    ¬ (∀ (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000), check_if_exist arr = ok true →
      ∃ (j : Nat) (hj : j < arr.val.length),
        -500 ≤ (arr.val[j]'hj).val ∧ (arr.val[j]'hj).val ≤ 500 ∧
          ∃ (i : Nat) (hi : i < arr.val.length),
            i ≠ j ∧ (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val) := by
  sorry

/-- For every bijection p from {0, ..., len(arr)-1} to itself, let arr_p be the slice of length len(arr) defined by arr_p[k] = arr[p(k)] for every k with 0 <= k < len(arr). Then check_if_exist arr_p returns the same Bool result as check_if_exist arr.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_5 (arr arrp : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (p : Nat → Nat) (hp : IsPermIndex arr.val.length p)
    (harrp : contents arrp = permutedContents arr p hp.1) :
    ∀ (r : Bool), check_if_exist arr = ok r ↔ check_if_exist arrp = ok r := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (arr arrp : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (p : Nat → Nat) (hp : IsPermIndex arr.val.length p)
    (harrp : contents arrp = permutedContents arr p hp.1), ∀ (r : Bool), check_if_exist arr = ok r ↔ check_if_exist arrp = ok r) := by
  sorry

/-- Let neg be the slice of length len(arr) defined by neg[k] = -arr[k] for every k with 0 <= k < len(arr). Then check_if_exist neg returns the same Bool result as check_if_exist arr.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_6 (arr neg : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hneg : contents neg = (contents arr).map (fun z => -z)) :
    ∀ (r : Bool), check_if_exist neg = ok r ↔ check_if_exist arr = ok r := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (arr neg : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hneg : contents neg = (contents arr).map (fun z => -z)), ∀ (r : Bool), check_if_exist neg = ok r ↔ check_if_exist arr = ok r) := by
  sorry

/-- For every integer c with c >= 1 such that -1000 <= c * arr[k] <= 1000 for every k with 0 <= k < len(arr), let scaled_c be the slice defined by scaled_c[k] = c * arr[k]. Then check_if_exist scaled_c returns the same Bool result as check_if_exist arr.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_7 (arr scaled : Slice Std.I64) (c : ℤ)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hc : 1 ≤ c)
    (hfactor : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ c * (arr.val[k]'hk).val ∧ c * (arr.val[k]'hk).val ≤ 1000)
    (hscaled : contents scaled = (contents arr).map (fun z => c * z)) :
    ∀ (r : Bool), check_if_exist scaled = ok r ↔ check_if_exist arr = ok r := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (arr scaled : Slice Std.I64) (c : ℤ)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hc : 1 ≤ c)
    (hfactor : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ c * (arr.val[k]'hk).val ∧ c * (arr.val[k]'hk).val ≤ 1000)
    (hscaled : contents scaled = (contents arr).map (fun z => c * z)), ∀ (r : Bool), check_if_exist scaled = ok r ↔ check_if_exist arr = ok r) := by
  sorry

/-- For every integer x with -1000 <= x <= 1000, let arr' be the slice of length len(arr)+1 obtained by appending x to arr. If check_if_exist arr returns true, then check_if_exist arr' returns true.
  Preconditions: len(arr) >= 2, len(arr) < 500, and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_8 (arr arr' : Slice Std.I64) (x : Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length < 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hx : -1000 ≤ x.val ∧ x.val ≤ 1000)
    (harr' : arr'.val = arr.val ++ [x]) :
    check_if_exist arr = ok true → check_if_exist arr' = ok true := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (arr arr' : Slice Std.I64) (x : Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length < 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hx : -1000 ≤ x.val ∧ x.val ≤ 1000)
    (harr' : arr'.val = arr.val ++ [x]), check_if_exist arr = ok true → check_if_exist arr' = ok true) := by
  sorry

/-- For every index k with 0 <= k < len(arr), let arr_k be the slice of length len(arr)-1 obtained by deleting the element at position k. If check_if_exist arr returns false, then check_if_exist arr_k returns false.
  Preconditions: len(arr) >= 3 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_9 (arr arrk : Slice Std.I64)
    (hlen_lo : 3 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (k : Nat) (hk : k < arr.val.length)
    (harrk : arrk.val = arr.val.take k ++ arr.val.drop (k + 1)) :
    check_if_exist arr = ok false → check_if_exist arrk = ok false := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (arr arrk : Slice Std.I64)
    (hlen_lo : 3 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (k : Nat) (hk : k < arr.val.length)
    (harrk : arrk.val = arr.val.take k ++ arr.val.drop (k + 1)), check_if_exist arr = ok false → check_if_exist arrk = ok false) := by
  sorry

end AegisSpec.CheckIfExist
