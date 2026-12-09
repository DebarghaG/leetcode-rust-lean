import Aegis.CheckIfExist.Code.Funs
import Aeneas

/-
Proof of `spec_9` (check-if-n-and-its-double-exist).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckIfExist.Correctness

/-!
# Correctness of `check_if_exist`

We prove that `check_if_exist arr = ok (decide (HasDoublePair arr))`, where
`HasDoublePair arr` holds iff there exist indices `i ≠ j` with
`arr[i] = 2 * arr[j]`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open Aegis.CheckIfExist

namespace Aegis.CheckIfExist

/-- Unfolding equation for the Aeneas `loop` combinator. -/
theorem loop_eq {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x = (do let r ← body x; match r with
      | ControlFlow.cont x' => Aeneas.Std.loop body x'
      | ControlFlow.done x => ok x) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-- In-bounds characterization of `Slice.index_usize`. -/
theorem index_usize_eq {α : Type} (v : Slice α) (i : Std.Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok (v.val[i.val]'h) := by
  unfold Aeneas.Std.Slice.index_usize
  show (match v.val[i.val]? with | none => fail _ | some x => ok x) = _
  rw [show v.val[i.val]? = some (v.val[i.val]'h) from by rw [List.getElem?_eq_getElem h]]

/-- Element of the slice at a natural index, defaulting to `0` out of bounds. -/
def sliceElt (arr : Slice Std.I64) (i : Nat) : Std.I64 := (arr.val[i]?.getD default)

/-- Pure "scanning" boolean: does there exist an index `j'` in `[a, a+m)` with
`i ≠ j'`, `j' < n`, and `arr[i] = 2 * arr[j']` (as integers)? -/
def scanBool (arr : Slice Std.I64) (n i a : Nat) : Nat → Bool
  | 0 => false
  | (m + 1) =>
      (if a < n ∧ i ≠ a ∧ (sliceElt arr i).val = 2 * (sliceElt arr a).val then true else false) ||
        scanBool arr n i (a + 1) m

/-- Unfolding lemma for `scanBool`. -/
theorem scanBool_succ (arr : Slice Std.I64) (n i a m : Nat) :
    scanBool arr n i a (m + 1) =
      ((if a < n ∧ i ≠ a ∧ (sliceElt arr i).val = 2 * (sliceElt arr a).val then true else false) ||
        scanBool arr n i (a + 1) m) := by
  conv_lhs => unfold scanBool

theorem scanBool_zero (arr : Slice Std.I64) (n i a : Nat) :
    scanBool arr n i a 0 = false := rfl

/-- For `a < arr.val.length`, `sliceElt` agrees with the actual element. -/
theorem sliceElt_eq (arr : Slice Std.I64) (a : Nat) (h : a < arr.val.length) :
    sliceElt arr a = arr.val[a]'h := by
  unfold sliceElt
  rw [List.getElem?_eq_getElem h]
  rfl

/-- The address bus of the target architecture has at least 9 usable bits
(it is 32 or 64). -/
theorem numBits_ge :
    9 ≤ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize := by
  have h : System.Platform.numBits = 32 ∨ System.Platform.numBits = 64 := by
    have := (System.Platform.getNumBits ()).property
    rcases this with h | h <;> [left; right] <;> exact h
  show 9 ≤ System.Platform.numBits
  omega

/-- Value of incrementing a `Usize` by one, when the result stays in range. -/
theorem usize_add_one (j : Std.Usize)
    (h : j.val + 1 < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) :
    (j + 1#usize) = Aeneas.Std.Result.ok (⟨j.val + 1, h⟩ : Std.Usize) := by
  have hb : decide (j.val + (1#usize).val < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) = true := by
    have : (1#usize : Std.Usize).val = 1 := rfl
    simp only [decide_eq_true_eq]; omega
  show Aeneas.Std.UScalar.add j (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  simp only [Aeneas.Std.UScalar.check_bounds, hb, dif_pos]
  rfl

/-- Value of doubling an `I64` scalar, when the result stays in range. -/
theorem i64_mul_two (z : Std.I64) (hz : -1000 ≤ z.val ∧ z.val ≤ 1000) :
    (2#i64 * z) = (Aeneas.Std.Result.ok
      (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (2 * z.val)
        (by rw [show Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 from rfl]
            constructor <;> omega)) : Result (Std.I64)) := by
  have hv : (2#i64 : Std.I64).val = 2 := rfl
  have hb : decide (-2 ^ (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 - 1) ≤ (2#i64 : Std.I64).val * z.val ∧ (2#i64 : Std.I64).val * z.val < 2 ^ (Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 - 1)) = true := by
    rw [show Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 from rfl, hv]
    simp only [decide_eq_true_eq]
    constructor <;> omega
  show IScalar.mul (2#i64) z = _
  simp only [IScalar.mul, IScalar.tryMk, IScalar.tryMkOpt, IScalar.check_bounds, hb, dif_pos]
  rfl

/-- One unfolding of the inner loop, given `j < n`. -/
theorem inner_loop_step (arr : Slice Std.I64) (n : Std.Usize) (found : Bool)
    (i j : Std.Usize) :
    check_if_exist_loop0_loop0 arr n found i j =
      (do let r ← check_if_exist_loop0_loop0.body arr n i found j
          match r with
          | ControlFlow.cont x' => check_if_exist_loop0_loop0 arr n x'.1 i x'.2
          | ControlFlow.done x => ok x) := by
  rw [show check_if_exist_loop0_loop0 arr n found i j = Aeneas.Std.loop
        (fun (p : Bool × Std.Usize) =>
          check_if_exist_loop0_loop0.body arr n i p.1 p.2) (found, j) from rfl,
      loop_eq]
  conv_rhs => unfold check_if_exist_loop0_loop0
  dsimp only
  congr 1
  funext r
  cases r <;> rfl

/-- If the loop body returns `done y`, the loop terminates with `ok y`. -/
theorem loop_done {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (y : β)
    (h : body x = ok (ControlFlow.done y)) : Aeneas.Std.loop body x = ok y := by
  conv_lhs => unfold Aeneas.Std.loop
  rw [h]
  exact Std.pure_bind (ControlFlow.done y) fun r =>
    match r with
    | ControlFlow.cont x => Aeneas.Std.loop body x
    | ControlFlow.done x => ok x

/-- Equality with a doubled value, as a Nat equation. -/
theorem i64_eq_double_iff (a b : Std.I64)
    (ha : -1000 ≤ a.val ∧ a.val ≤ 1000)
    (hb : -1000 ≤ b.val ∧ b.val ≤ 1000) :
    (a = Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (2 * b.val)
        (by rw [show Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 from rfl]
            constructor <;> omega)) ↔
      a.val = 2 * b.val := by
  constructor
  · intro heq
    have hz := congrArg (fun x : Std.I64 => (x : ℤ)) heq
    simp only [Aeneas.Std.IScalar.ofInt_val_eq] at hz
    omega
  · intro hval
    apply IScalar.val_eq_imp
    rw [Aeneas.Std.IScalar.ofInt_val_eq]
    have : (a.val : ℤ) = 2 * (b.val : ℤ) := by exact_mod_cast hval
    linarith

/-- The inner "doubling" test: given in-range indices, the do-block that checks
whether `arr[i] = 2 * arr[j]` returns `ok true` or `ok false` according to the
integer equation. -/
theorem inner_test_eq (arr : Slice Std.I64) (i j : Std.Usize)
    (hi : i.val < arr.val.length) (hj : j.val < arr.val.length)
    (hbounds : ∀ (a : Nat) (ha : a < arr.val.length),
      -1000 ≤ (arr.val[a]'ha).val ∧ (arr.val[a]'ha).val ≤ 1000) :
    (do let i1 ← Slice.index_usize arr i
        let i2 ← Slice.index_usize arr j
        let i3 ← 2#i64 * i2
        if i1 = i3 then ok true else ok false) =
      ok (if (arr.val[i.val]'hi).val = 2 * (arr.val[j.val]'hj).val then true else false) := by
  rw [index_usize_eq arr i hi, index_usize_eq arr j hj]
  -- collapse the binds on `ok`
  simp only [bind_ok]
  -- rewrite the doubled value
  have hb := i64_mul_two (arr.val[j.val]'hj) (hbounds j.val hj)
  rw [hb]
  simp only [bind_ok]
  -- relate the I64 equality to the Nat equation (proof-irrelevant)
  have hiff := i64_eq_double_iff (arr.val[i.val]'hi) (arr.val[j.val]'hj)
    ⟨(hbounds i.val hi).1, (hbounds i.val hi).2⟩ ⟨(hbounds j.val hj).1, (hbounds j.val hj).2⟩
  by_cases hc : (arr.val[i.val]'hi).val = 2 * (arr.val[j.val]'hj).val
  · rw [if_pos (hiff.mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]

/-- Characterization of the inner loop: starting at index `j`, with all array
elements in range, the loop returns `found` OR whether there is some index `a`
in `[j, n)` with `i ≠ a` and `arr[i] = 2 * arr[a]`. -/
theorem inner_loop_char (arr : Slice Std.I64) (n : Std.Usize) (hn : n.val = arr.val.length)
    (i : Std.Usize) (hi : i.val < arr.val.length)
    (found : Bool) (j : Std.Usize) (hjn : j.val ≤ n.val)
    (hbounds : ∀ (a : Nat) (ha : a < arr.val.length),
      -1000 ≤ (arr.val[a]'ha).val ∧ (arr.val[a]'ha).val ≤ 1000) :
    check_if_exist_loop0_loop0 arr n found i j =
      ok (found || scanBool arr n.val i.val j.val (n.val - j.val)) := by
  -- strong induction on the remaining count
  induction m : (n.val - j.val) using Nat.strong_induction_on generalizing j found with
  | _ m IH =>
    subst m
    rcases Nat.lt_or_ge j.val n.val with hjn' | hjn'
    · -- j < n : one step
      have hjlt : j.val < n.val := hjn'
      have hlt : (j : Std.Usize) < n := Bvify.Usize.lt_bv j n |>.mpr hjlt
      by_cases hf : found = true
      · -- found = true: loop returns immediately
        have hbody : check_if_exist_loop0_loop0.body arr n i found j
            = ok (ControlFlow.done found) := by
          unfold check_if_exist_loop0_loop0.body
          rw [if_pos hlt, if_pos hf]
        have hval : check_if_exist_loop0_loop0 arr n found i j = ok found :=
          loop_done _ _ _ hbody
        rw [hval, hf]
        -- scanBool over an empty-ish? no: n - j > 0 but found=true || anything = true
        have : (true || scanBool arr n.val i.val j.val (n.val - j.val)) = true := by
          cases scanBool arr n.val i.val j.val (n.val - j.val) <;> rfl
        rw [this]
      · -- found = false: step recurses
        have hffalse : found = false := by
          cases found <;> simp_all
        have hi : i.val < arr.val.length := hi
        have hj : j.val < arr.val.length := by rw [← hn]; exact hjlt
        -- the test boolean computed in this step (matches scanBool's condition)
        set test : Bool :=
          (if i.val ≠ j.val ∧ (sliceElt arr i.val).val = 2 * (sliceElt arr j.val).val
            then true else false) with htest
        have hiN : i.val < n.val := by rw [hn]; exact hi
        -- value equalities for the elements
        have hvI : (sliceElt arr i.val).val = (arr.val[i.val]'hi).val := by
          rw [sliceElt_eq arr i.val hi]
        have hvJ : (sliceElt arr j.val).val = (arr.val[j.val]'hj).val := by
          rw [sliceElt_eq arr j.val hj]
        -- the inner test expression equals `ok test`
        have hAtest : (if i != j then (do let i1 ← Slice.index_usize arr i; let i2 ← Slice.index_usize arr j; let i3 ← 2#i64 * i2; if i1 = i3 then ok true else ok found) else ok found) = ok test := by
          by_cases hij : i.val = j.val
          · -- i = j : the `if i != j` picks the else branch `ok found`
            have hieq : i = j := UScalar.val_eq_imp_iff.mpr hij
            have hne : (i != j) = false := by rw [hieq]; simp
            rw [if_neg (by rw [hne]; decide)]
            -- test is false since its condition requires i ≠ j
            have ht : test = false := by
              rw [htest, if_neg (by rintro ⟨hne', _⟩; exact hne' hij)]
            rw [ht, hffalse]
          · -- i ≠ j : the `if i != j` picks the do-block
            have hne : i ≠ j := fun h => hij (UScalar.val_eq_imp_iff.mp h)
            have hpos : (i != j) = true := bne_iff_ne.mpr hne
            rw [if_pos hpos]
            -- collapse the inner binds exactly as the body does
            rw [index_usize_eq arr i hi, index_usize_eq arr j hj]
            simp only [bind_ok]
            have hb := i64_mul_two (arr.val[j.val]'hj) (hbounds j.val hj)
            rw [hb]
            simp only [bind_ok]
            have hiff := i64_eq_double_iff (arr.val[i.val]'hi) (arr.val[j.val]'hj)
              ⟨(hbounds i.val hi).1, (hbounds i.val hi).2⟩ ⟨(hbounds j.val hj).1, (hbounds j.val hj).2⟩
            -- test's condition simplifies since i ≠ j
            have htcond : test =
                (if (arr.val[i.val]'hi).val = 2 * (arr.val[j.val]'hj).val then true else false) := by
              rw [htest, hvI, hvJ]
              by_cases hc : (arr.val[i.val]'hi).val = 2 * (arr.val[j.val]'hj).val
              · rw [if_pos ⟨fun h => hij h, hc⟩, if_pos hc]
              · rw [if_neg (fun h => hc h.2), if_neg hc]
            by_cases hc : (arr.val[i.val]'hi).val = 2 * (arr.val[j.val]'hj).val
            · rw [if_pos (hiff.mpr hc), htcond, if_pos hc]
            · rw [if_neg (fun h => hc (hiff.mp h)), htcond, if_neg hc, hffalse]
        -- reduce the full body to a single cont
        have hbound : j.val + 1 < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize := by
          have := UScalar.hmax n
          omega
        have hjb : (j + 1#usize : Result (Std.Usize)) =
            ok (⟨j.val + 1, hbound⟩ : Std.Usize) :=
          usize_add_one j hbound
        have hbody : check_if_exist_loop0_loop0.body arr n i found j =
            ok (ControlFlow.cont (test, ⟨j.val + 1, hbound⟩)) := by
          unfold check_if_exist_loop0_loop0.body
          rw [if_pos hlt, if_neg hf]
          -- rewrite the inner test to `ok test`
          rw [hAtest]
          -- collapse bind on ok test
          simp only [bind_ok]
          -- now reduce the `j + 1` bind
          rw [hjb]
          simp only [bind_ok]
        -- now compute the loop value via the step and the IH
        rw [inner_loop_step, hbody]
        simp only [bind_ok]
        -- goal: check_if_exist_loop0_loop0 arr n test i ⟨j.val+1,hbound⟩ = ok (...)
        set j' : Std.Usize := ⟨j.val + 1, hbound⟩ with hj'def
        have hj1le : j'.val ≤ n.val := by
          show j.val + 1 ≤ n.val; omega
        have hlt2 : n.val - j'.val < n.val - j.val := by
          show n.val - (j.val + 1) < n.val - j.val; omega
        have hrec := IH (n.val - j'.val) hlt2 test j' hj1le rfl
        rw [hrec]
        -- the scan ranges match: n - (j+1) = n - j - 1 and found=false
        rw [hffalse]
        congr 1
        -- scanBool arr n i j (n-j) = scanBool arr n i j' (n-j')
        have hstep : n.val - j.val = (n.val - j'.val) + 1 := by
          show n.val - j.val = (n.val - (j.val + 1)) + 1; omega
        have hjnlt : (j.val < n.val) := hjlt
        -- test's condition matches the scan condition (with the `j < n` conjunct true)
        have htesteq : test =
            (if j.val < n.val ∧ i.val ≠ j.val ∧
              (sliceElt arr i.val).val = 2 * (sliceElt arr j.val).val then true else false) := by
          rw [htest]
          by_cases hc : i.val ≠ j.val ∧ (sliceElt arr i.val).val = 2 * (sliceElt arr j.val).val
          · rw [if_pos hc, if_pos ⟨hjnlt, hc.1, hc.2⟩]
          · rw [if_neg hc, if_neg (fun h => hc ⟨h.2.1, h.2.2⟩)]
        rw [hstep, scanBool_succ, htesteq]
        have hj'val : j'.val = j.val + 1 := rfl
        simp only [hj'val, Bool.false_or]
    · -- j = n : done, scanBool over empty range = false
      have hjeq : j.val = n.val := le_antisymm hjn hjn'
      have hbody : check_if_exist_loop0_loop0.body arr n i found j
          = ok (ControlFlow.done found) := by
        unfold check_if_exist_loop0_loop0.body
        rw [if_neg (fun h => absurd (Bvify.Usize.lt_bv j n |>.mp h) (by omega : ¬ (j.val < n.val)))]
      have hval : check_if_exist_loop0_loop0 arr n found i j = ok found :=
        loop_done _ _ _ hbody
      rw [hval]
      have hzero : n.val - j.val = 0 := by omega
      rw [hzero, scanBool_zero]
      simp

/-- Outer scanning boolean from a starting index `i`: is there some index
`i'` in `[i, n)` with `scanBool arr n i' 0 n = true`? -/
def scanAllFrom (arr : Slice Std.I64) (n i : Nat) : Nat → Bool
  | 0 => false
  | (m + 1) =>
      (if i < n ∧ scanBool arr n i 0 n = true then true else false) ||
        scanAllFrom arr n (i + 1) m

theorem scanAllFrom_succ (arr : Slice Std.I64) (n i m : Nat) :
    scanAllFrom arr n i (m + 1) =
      ((if i < n ∧ scanBool arr n i 0 n = true then true else false) ||
        scanAllFrom arr n (i + 1) m) := by
  conv_lhs => unfold scanAllFrom

theorem scanAllFrom_zero (arr : Slice Std.I64) (n i : Nat) :
    scanAllFrom arr n i 0 = false := rfl

/-- Characterization of `scanBool`: there is some index `b` in `[a, a+m)` with
`i ≠ b`, `b < n`, and `arr[i] = 2 * arr[b]` (using default `0` out of range). -/
theorem scanBool_char (arr : Slice Std.I64) (n i a m : Nat) :
    scanBool arr n i a m = true ↔
      ∃ b, a ≤ b ∧ b < a + m ∧ b < n ∧ i ≠ b ∧
        (sliceElt arr i).val = 2 * (sliceElt arr b).val := by
  induction m generalizing a with
  | zero =>
    rw [scanBool_zero]
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨b, ha1, hb1, hb2, hb3, hb4⟩
      omega
  | succ k IH =>
    rw [scanBool_succ]
    constructor
    · intro h
      rcases Bool.or_eq_true_iff.mp h with hc | hrest
      · by_cases hC : a < n ∧ i ≠ a ∧ (sliceElt arr i).val = 2 * (sliceElt arr a).val
        · obtain ⟨hlt, hine, hdbl⟩ := hC
          exact ⟨a, le_refl a, by omega, hlt, hine, hdbl⟩
        · rw [if_neg hC] at hc; exact absurd hc (by decide)
      · obtain ⟨b, ha1, hb1, hb2, hb3, hb4⟩ := (IH (a + 1)).mp hrest
        exact ⟨b, by omega, by omega, hb2, hb3, hb4⟩
    · rintro ⟨b, hab, hba, hbn, hine, hdbl⟩
      rcases Nat.lt_or_ge b (a + 1) with hlt | hge
      · have hbeq : b = a := by omega
        subst hbeq
        rw [if_pos ⟨by omega, hine, hdbl⟩]
        exact Bool.or_eq_true_iff.mpr (Or.inl rfl)
      · have hrest := (IH (a + 1)).mpr ⟨b, by omega, by omega, hbn, hine, hdbl⟩
        exact Bool.or_eq_true_iff.mpr (Or.inr hrest)

/-- Characterization of `scanAllFrom`: there is some index `i'` in `[i, i+m)`
with `scanBool arr n i' 0 n = true`. -/
theorem scanAllFrom_char (arr : Slice Std.I64) (n i m : Nat) :
    scanAllFrom arr n i m = true ↔
      ∃ i', i ≤ i' ∧ i' < i + m ∧ i' < n ∧ scanBool arr n i' 0 n = true := by
  induction m generalizing i with
  | zero =>
    rw [scanAllFrom_zero]
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨i', hii, hi'k, hhn, hscan⟩
      omega
  | succ k IH =>
    rw [scanAllFrom_succ]
    constructor
    · intro h
      rcases Bool.or_eq_true_iff.mp h with hc | hrest
      · by_cases hC : i < n ∧ scanBool arr n i 0 n = true
        · exact ⟨i, le_refl i, by omega, hC.1, hC.2⟩
        · rw [if_neg hC] at hc; exact absurd hc (by decide)
      · obtain ⟨i', hi1, hi2, hi3, hscan⟩ := (IH (i + 1)).mp hrest
        exact ⟨i', by omega, by omega, hi3, hscan⟩
    · rintro ⟨i', hii, hi'k, hi'n, hscan⟩
      rcases Nat.lt_or_ge i' (i + 1) with hlt | hge
      · have hieq : i' = i := by omega
        subst hieq
        rw [if_pos ⟨hi'n, hscan⟩]
        exact Bool.or_eq_true_iff.mpr (Or.inl rfl)
      · have hge' : i + 1 ≤ i' := hge
        have hi'k' : i' < (i + 1) + k := by omega
        have hrest := (IH (i + 1)).mpr ⟨i', hge', hi'k', hi'n, hscan⟩
        exact Bool.or_eq_true_iff.mpr (Or.inr hrest)

/-- Characterization of the outer loop starting at any index `i` and any
`found` flag: with all elements in range, the loop returns `found OR` whether
some later index has a doubled companion. -/
theorem outer_loop_char (arr : Slice Std.I64) (n : Std.Usize)
    (hn : n.val = arr.val.length)
    (i : Std.Usize) (hi : i.val ≤ n.val)
    (found : Bool)
    (hbounds : ∀ (a : Nat) (ha : a < arr.val.length),
      -1000 ≤ (arr.val[a]'ha).val ∧ (arr.val[a]'ha).val ≤ 1000) :
    check_if_exist_loop0 arr n found i =
      ok (found || scanAllFrom arr n.val i.val (n.val - i.val)) := by
  -- strong induction on the remaining count n - i
  induction m : (n.val - i.val) using Nat.strong_induction_on generalizing i found with
  | _ m IH =>
    subst m
    rcases Nat.lt_or_ge i.val n.val with hlt | hge
    · -- i < n : one step
      have hltU : (i : Std.Usize) < n := Bvify.Usize.lt_bv i n |>.mpr hlt
      by_cases hf : found = true
      · -- found already true: loop returns immediately
        have hbody : check_if_exist_loop0.body arr n found i
            = ok (ControlFlow.done found) := by
          unfold check_if_exist_loop0.body
          rw [if_pos hltU, if_pos hf]
        have hval : check_if_exist_loop0 arr n found i = ok found :=
          loop_done _ _ _ hbody
        rw [hval, hf]; simp
      · have hffalse : found = false := by cases found <;> simp_all
        -- run the inner loop to compute `found1`
        have hiLen : i.val < arr.val.length := by rw [← hn]; exact hlt
        have hinner := inner_loop_char arr n hn i hiLen found (0#usize)
            (by simp) hbounds
        -- hinner : inner loop at j=0 returns ok (found || scanBool arr n i 0 n)
        rw [hffalse] at hinner
        have hbound : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize := by
          have := UScalar.hmax n; omega
        have hib : (i + 1#usize : Result (Std.Usize)) = ok (⟨i.val + 1, hbound⟩ : Std.Usize) :=
          usize_add_one i hbound
        -- compute the body
        have hbodyDone : check_if_exist_loop0.body arr n false i =
            ok (ControlFlow.cont
              (scanBool arr n.val i.val 0 (n.val), ⟨i.val + 1, hbound⟩)) := by
          unfold check_if_exist_loop0.body
          rw [if_pos hltU, if_neg (by decide)]
          rw [hinner]
          have h0 : (0#usize : Std.Usize).val = 0 := rfl
          simp only [hib, bind_ok, Bool.false_or, h0, Nat.sub_zero]
        -- unfold the outer loop one step
        have hstep : check_if_exist_loop0 arr n false i =
            (do let r ← check_if_exist_loop0.body arr n false i
                match r with
                | ControlFlow.cont x' => check_if_exist_loop0 arr n x'.1 x'.2
                | ControlFlow.done x => ok x) := by
          rw [show check_if_exist_loop0 arr n false i = Aeneas.Std.loop
                (fun (p : Bool × Std.Usize) =>
                  check_if_exist_loop0.body arr n p.1 p.2) (false, i) from rfl,
              loop_eq]
          conv_rhs => unfold check_if_exist_loop0
          dsimp only
          congr 1
          funext r
          cases r <;> rfl
        rw [hffalse, hstep, hbodyDone]
        simp only [bind_ok]
        -- apply the induction hypothesis at i' = ⟨i+1, hbound⟩
        have hle : (⟨i.val + 1, hbound⟩ : Std.Usize).val ≤ n.val := by
          show i.val + 1 ≤ n.val; omega
        have hlt3 : n.val - (⟨i.val + 1, hbound⟩ : Std.Usize).val < n.val - i.val := by
          show n.val - (i.val + 1) < n.val - i.val; omega
        have hrec := IH (n.val - (⟨i.val + 1, hbound⟩ : Std.Usize).val) hlt3
            (⟨i.val + 1, hbound⟩) hle (scanBool arr n.val i.val 0 n.val) rfl
        rw [hrec]
        -- the scanAllFrom value at `i` expands one step
        have heq : n.val - i.val = (n.val - (i.val + 1)) + 1 := by omega
        have hsa := scanAllFrom_succ arr n.val i.val (n.val - (i.val + 1))
        rw [← heq] at hsa
        -- the step's `if` condition simplifies since `i < n`
        have hstepBool :
            (if i.val < n.val ∧ scanBool arr n.val i.val 0 n.val = true then true else false)
              = scanBool arr n.val i.val 0 n.val := by
          by_cases hs : scanBool arr n.val i.val 0 n.val = true
          · rw [if_pos ⟨hlt, hs⟩, hs]
          · rw [if_neg (fun h => hs h.2)]
            cases hs2 : scanBool arr n.val i.val 0 n.val <;> simp_all
        -- normalize the index arithmetic in the goal
        show ok (scanBool arr n.val i.val 0 n.val ||
            scanAllFrom arr n.val (i.val + 1) (n.val - (i.val + 1))) =
          ok (false || scanAllFrom arr n.val i.val (n.val - i.val))
        rw [hsa, hstepBool, Bool.false_or]
    · -- i = n : done
      have hieq : i.val = n.val := le_antisymm hi hge
      have hbody : check_if_exist_loop0.body arr n found i
          = ok (ControlFlow.done found) := by
        unfold check_if_exist_loop0.body
        rw [if_neg (fun h => absurd (Bvify.Usize.lt_bv i n |>.mp h) (by omega : ¬ (i.val < n.val)))]
      have hval : check_if_exist_loop0 arr n found i = ok found :=
        loop_done _ _ _ hbody
      rw [hval]
      have hzero : n.val - i.val = 0 := by omega
      rw [hzero, scanAllFrom_zero]
      simp

/-- `(Slice.len arr).val = arr.val.length`. -/
theorem slice_len_val (arr : Slice Std.I64) : (Slice.len arr).val = arr.val.length := rfl

/-- Full correctness of `check_if_exist`: with all elements in range, the
function returns `scanAllFrom arr n 0 n`, i.e. whether some index has a doubled
companion. -/
theorem check_if_exist_eq (arr : Slice Std.I64)
    (hbounds : ∀ (a : Nat) (ha : a < arr.val.length),
      -1000 ≤ (arr.val[a]'ha).val ∧ (arr.val[a]'ha).val ≤ 1000) :
    check_if_exist arr =
      ok (scanAllFrom arr arr.val.length 0 arr.val.length) := by
  unfold check_if_exist
  have hn : (Slice.len arr).val = arr.val.length := slice_len_val arr
  have hle : (0#usize : Std.Usize).val ≤ (Slice.len arr).val := by simp
  rw [outer_loop_char arr (Slice.len arr) hn (0#usize) hle false hbounds]
  show ok (false || scanAllFrom arr arr.val.length 0 (arr.val.length - 0)) = _
  rw [Bool.false_or, Nat.sub_zero]

end Aegis.CheckIfExist

end -- Aegis.CheckIfExist.Correctness

/-!
# Specifications of `Aegis.CheckIfExist.check_if_exist`

LeetCode problem `check-if-n-and-its-double-exist`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.CheckIfExist

namespace AegisSpec.CheckIfExist

def contents (arr : Slice Std.I64) : List ℤ := arr.val.map (fun x => x.val)

def HasDoublePair (arr : Slice Std.I64) : Prop :=
  ∃ (i : Nat) (hi : i < arr.val.length) (j : Nat) (hj : j < arr.val.length),
    i ≠ j ∧ (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val

instance (arr : Slice Std.I64) : Decidable (HasDoublePair arr) := by
  unfold HasDoublePair
  infer_instance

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
  sorry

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

open Aegis.CheckIfExist in
/-- Bridge: `scanAllFrom arr N 0 N` (with `N = len(arr)`) is true iff `arr` has a
double pair, using actual in-range elements. -/
theorem scanAllFrom_eq_decide (arr : Slice Std.I64)
    (hbounds : ∀ (a : Nat) (ha : a < arr.val.length),
      -1000 ≤ (arr.val[a]'ha).val ∧ (arr.val[a]'ha).val ≤ 1000) :
    scanAllFrom arr arr.val.length 0 arr.val.length = decide (HasDoublePair arr) := by
  set N := arr.val.length with hN
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  rw [scanAllFrom_char arr N 0 N, Nat.zero_add]
  constructor
  · rintro ⟨i', _, _, hi'n, hscan⟩
    rw [scanBool_char arr N i' 0 N] at hscan
    obtain ⟨b, _, _, hbn, hine, hdbl⟩ := hscan
    rw [sliceElt_eq arr i' hi'n, sliceElt_eq arr b hbn] at hdbl
    exact ⟨i', hi'n, b, hbn, hine, hdbl⟩
  · rintro ⟨i, hi, j, hj, hine, hdbl⟩
    refine ⟨i, Nat.zero_le _, by omega, hi, ?_⟩
    rw [scanBool_char arr N i 0 N]
    exact ⟨j, Nat.zero_le _, by omega, hj, hine, by
      rw [sliceElt_eq arr i hi, sliceElt_eq arr j hj]; exact hdbl⟩

/-- Full correctness characterization: `check_if_exist arr = ok (decide (HasDoublePair arr))`. -/
theorem check_if_exist_decide (arr : Slice Std.I64)
    (hbounds : ∀ (a : Nat) (ha : a < arr.val.length),
      -1000 ≤ (arr.val[a]'ha).val ∧ (arr.val[a]'ha).val ≤ 1000) :
    check_if_exist arr = ok (decide (HasDoublePair arr)) := by
  rw [check_if_exist_eq arr hbounds, scanAllFrom_eq_decide arr hbounds]

/-- Deleting an element cannot destroy a double pair: if the shortened slice
`arr_k` has a double pair, so does `arr`. -/
theorem hasDoublePair_of_deleted (arr arrk : Slice Std.I64)
    (k : Nat) (hk : k < arr.val.length)
    (harrk : arrk.val = arr.val.take k ++ arr.val.drop (k + 1)) :
    HasDoublePair arrk → HasDoublePair arr := by
  rintro ⟨i, hi, j, hj, hine, hdbl⟩
  -- length of the dropped list
  have hlen : arrk.val.length = arr.val.length - 1 := by
    rw [harrk, List.length_append, List.length_take, List.length_drop]
    omega
  -- the value at each arrk index equals a value of arr at a shifted index
  have hval : ∀ (x : Nat) (hx : x < arrk.val.length),
      (x < k ∧ arrk.val[x]'hx = arr.val[x]'(by omega)) ∨
      (k ≤ x ∧ arrk.val[x]'hx = arr.val[x + 1]'(by omega)) := by
    intro x hx
    have htake_len : (arr.val.take k).length = k := by
      rw [List.length_take]; omega
    have hxeq : arrk.val[x]'hx = (arr.val.take k ++ arr.val.drop (k + 1))[x]'(harrk ▸ hx) :=
      List.getElem_of_eq harrk hx
    by_cases hxk : x < (arr.val.take k).length
    · left
      have hxk' : x < k := by rw [htake_len] at hxk; omega
      refine ⟨hxk', ?_⟩
      rw [hxeq, List.getElem_append_left hxk, List.getElem_take]
    · right
      have hge : k ≤ x := by rw [htake_len] at hxk; omega
      have hxk : (arr.val.take k).length ≤ x := by rw [htake_len]; omega
      refine ⟨hge, ?_⟩
      rw [hxeq, List.getElem_append_right hxk, List.getElem_drop]
      congr 1
      rw [htake_len]
      omega
  -- map each arrk index to an in-range arr index with the same value
  have mapIdx : ∀ (x : Nat) (hx : x < arrk.val.length),
      ∃ (y : Nat) (hy : y < arr.val.length), arrk.val[x]'hx = arr.val[y]'hy ∧
        (x < k → y = x) ∧ (k ≤ x → y = x + 1) := by
    intro x hx
    rcases hval x hx with ⟨hxk, he⟩ | ⟨hxk, he⟩
    · exact ⟨x, by omega, he, fun _ => rfl, fun _ => by omega⟩
    · exact ⟨x + 1, by omega, he, fun h => by omega, fun _ => rfl⟩
  -- obtain the mapped indices for i and j
  obtain ⟨yi, hyi, hyi_eq, hyi_lt, hyi_ge⟩ := mapIdx i hi
  obtain ⟨yj, hyj, hyj_eq, hyj_lt, hyj_ge⟩ := mapIdx j hj
  -- yi ≠ yj since the map is injective and i ≠ j
  have hyne : yi ≠ yj := by
    intro heq
    apply hine
    rcases Nat.lt_or_ge i k with hik | hik
    · rcases Nat.lt_or_ge j k with hjk | hjk
      · have e1 : yi = i := hyi_lt hik
        have e2 : yj = j := hyj_lt hjk
        omega
      · have e1 : yi = i := hyi_lt hik
        have e2 : yj = j + 1 := hyj_ge hjk
        omega
    · rcases Nat.lt_or_ge j k with hjk | hjk
      · have e1 : yi = i + 1 := hyi_ge hik
        have e2 : yj = j := hyj_lt hjk
        omega
      · have e1 : yi = i + 1 := hyi_ge hik
        have e2 : yj = j + 1 := hyj_ge hjk
        omega
  refine ⟨yi, hyi, yj, hyj, hyne, ?_⟩
  rw [← hyi_eq, ← hyj_eq]
  exact hdbl

/-- For every index k with 0 <= k < len(arr), let arr_k be the slice of length len(arr)-1 obtained by deleting the element at position k. If check_if_exist arr returns false, then check_if_exist arr_k returns false.
  Preconditions: len(arr) >= 3 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_9 (arr arrk : Slice Std.I64)
    (hlen_lo : 3 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (k : Nat) (hk : k < arr.val.length)
    (harrk : arrk.val = arr.val.take k ++ arr.val.drop (k + 1)) :
    check_if_exist arr = ok false → check_if_exist arrk = ok false := by
  classical
  intro harr_false
  -- bounds transfer to arrk, since each element equals an element of arr
  have hboundsK : ∀ (a : Nat) (ha : a < arrk.val.length),
      -1000 ≤ (arrk.val[a]'ha).val ∧ (arrk.val[a]'ha).val ≤ 1000 := by
    intro a ha
    have htake_len : (arr.val.take k).length = k := by
      rw [List.length_take]; omega
    have hxeq : arrk.val[a]'ha = (arr.val.take k ++ arr.val.drop (k + 1))[a]'(harrk ▸ ha) :=
      List.getElem_of_eq harrk ha
    by_cases hxk : a < (arr.val.take k).length
    · have hxk' : a < k := by rw [htake_len] at hxk; omega
      have halt : a < arr.val.length := by
        have h1 : a < (arr.val.take k).length := hxk
        have h2 : (arr.val.take k).length = k := htake_len
        have h3 : k < arr.val.length := hk
        omega
      have heq : arrk.val[a]'ha = arr.val[a]'halt := by
        rw [hxeq, List.getElem_append_left hxk, List.getElem_take]
      rw [heq]; exact hbounds a halt
    · have hge : k ≤ a := by rw [htake_len] at hxk; omega
      have hxk : (arr.val.take k).length ≤ a := by rw [htake_len]; omega
      have halt1 : a + 1 < arr.val.length := by
        have h1 : a < arrk.val.length := ha
        have h2 : arrk.val.length = arr.val.length - 1 := by
          rw [harrk, List.length_append, List.length_take, List.length_drop]; omega
        have h3 : 1 ≤ arr.val.length := by omega
        omega
      have heq : arrk.val[a]'ha = arr.val[a + 1]'halt1 := by
        rw [hxeq, List.getElem_append_right hxk, List.getElem_drop]
        congr 1; rw [htake_len]; omega
      rw [heq]; exact hbounds (a + 1) halt1
  -- arr has no double pair
  have hno : ¬ HasDoublePair arr := by
    intro hdp
    have hres := check_if_exist_decide arr hbounds
    rw [hres] at harr_false
    rw [Result.ok.injEq, decide_eq_false_iff_not] at harr_false
    exact harr_false hdp
  -- therefore arrk has no double pair
  have hnoK : ¬ HasDoublePair arrk := fun h => hno (hasDoublePair_of_deleted arr arrk k hk harrk h)
  rw [check_if_exist_decide arrk hboundsK, decide_eq_false_iff_not.mpr hnoK]

theorem spec_9_neg :
    ¬ (∀ (arr arrk : Slice Std.I64)
    (hlen_lo : 3 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (k : Nat) (hk : k < arr.val.length)
    (harrk : arrk.val = arr.val.take k ++ arr.val.drop (k + 1)), check_if_exist arr = ok false → check_if_exist arrk = ok false) := by
  sorry

end AegisSpec.CheckIfExist
