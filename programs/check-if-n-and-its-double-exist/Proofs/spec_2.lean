import Aegis.CheckIfExist.Code.Funs

/-
Proof of `spec_2` (check-if-n-and-its-double-exist).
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





/-- The scalar multiplication `a * b` unfolds to a `tryMk` of the product value. -/
theorem mul_eq_tryMk (a b : IScalar IScalarTy.I64) :
    (a * b : Result (IScalar IScalarTy.I64)) =
      IScalar.tryMk IScalarTy.I64 (↑a * ↑b) := rfl

/-- The scalar successor `j + 1` in the Result monad equals `ok SUC`. -/
theorem uscalar_succ (j : Std.Usize) (hb : j.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (j + 1#usize : Result Std.Usize) = ok ⟨j.val + 1, hb⟩ := by
  show UScalar.add j (1#usize) = ok ⟨j.val + 1, hb⟩
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds ofOption
  have hone : ((1#usize : Std.Usize).val) = 1 := rfl
  have hlt : decide ((j.val + (1#usize : Std.Usize).val) < 2 ^ UScalarTy.Usize.numBits) = true := by
    rw [hone]; simp only [decide_eq_true_eq]; exact hb
  rw [hone] at *
  simp only [hlt, dif_pos]
  rfl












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

theorem slice_val_length {α : Type} (v : Slice α) : v.val.length = v.leng := by
  unfold Slice.val
  exact Data.ListN.ListN_length v.list

/-- `Slice.index_usize` returns `ok x` when the index is in bounds. -/
theorem index_usize_inbounds {α : Type} (v : Slice α) (i : Std.Usize)
    (hi : i.val < v.leng) : ∃ x, Slice.index_usize v i = ok x := by
  have hv : i.val < v.val.length := by rw [slice_val_length]; exact hi
  refine ⟨v.val[i.val]'hv, ?_⟩
  unfold Slice.index_usize
  show (match v[i]? with | none => fail _ | some x => ok x) = ok _
  have key : v[i]? = some (v.val[i.val]'hv) := by simp
  rw [key]

/-- `Slice.index_usize` returns `ok x` when the index is in bounds, and the
    value equals the slice element. -/
theorem index_usize_inbounds_val (v : Slice Std.I64) (i : Std.Usize)
    (hi : i.val < v.leng) : ∃ x, Slice.index_usize v i = ok x ∧
      x.val = (v.val[i.val]'(by rw [slice_val_length]; exact hi)).val := by
  have hv : i.val < v.val.length := by rw [slice_val_length]; exact hi
  refine ⟨v.val[i.val]'hv, ?_, rfl⟩
  unfold Slice.index_usize
  have key : v[i]? = some (v.val[i.val]'hv) := by simp
  rw [key]

/-- The inner `double-check` block reduces whenever its scalar multiplication
    argument is already an `ok` value. -/
theorem inner_block_reduce {xi c : IScalar IScalarTy.I64}
    (M : Result (IScalar IScalarTy.I64)) (hM : M = ok c) :
    (do let i3 ← M; if xi = i3 then ok true else ok false) =
      ok (if xi = c then true else false) := by
  rw [hM]
  simp only [bind_ok]
  split <;> rfl

/-- The scalar literal `2` as an `IScalar I64`. -/
theorem two_val : ((2#i64 : IScalar IScalarTy.I64)).val = 2 := rfl

/-- `IScalar.tryMk` succeeds with `ok` when the value is in range. -/
theorem tryMk_ok {ty : IScalarTy} (v : ℤ)
    (h : -2 ^ (ty.numBits - 1) ≤ v ∧ v < 2 ^ (ty.numBits - 1)) :
    IScalar.tryMk ty v = ok (IScalar.ofIntCore v h) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  have hcb : IScalar.check_bounds ty v = true := by
    unfold IScalar.check_bounds
    rw [decide_eq_true_eq]; exact h
  rw [dif_pos hcb]
  rfl

/-- The inner loop always terminates with an `ok` result provided `i < n`. -/
theorem loop1_total (arr : Slice Std.I64) (n : Std.Usize) (found : Bool) (i : Std.Usize)
    (hi : i.val < n.val) (hn : n.val ≤ arr.val.length)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -(1000 : ℤ) ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    ∀ (j : Std.Usize), ∃ (r : Bool), check_if_exist_loop0_loop0 arr n found i j = ok r := by
  -- strong induction on the measure `n.val - j.val`, generalized over `found`
  have main : ∀ (m : Nat) (found : Bool) (j : Std.Usize), n.val - j.val = m →
      ∃ (r : Bool), check_if_exist_loop0_loop0 arr n found i j = ok r := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro found j hm
      rw [check_if_exist_loop0_loop0.eq_1, loop]
      by_cases hjn : j < n
      · -- j < n
        simp only [check_if_exist_loop0_loop0.body] at *
        by_cases hf : found = true
        · -- found = true: body returns done
          refine ⟨found, ?_⟩
          simp [hjn, hf]
        · -- found = false: access arrays, recurse on j+1
          have hjN : j.val < n.val := hjn
          have hil : i.val < arr.leng := by rw [← slice_val_length]; omega
          have hjl : j.val < arr.leng := by rw [← slice_val_length]; omega
          obtain ⟨xi, hxi⟩ := index_usize_inbounds arr i hil
          obtain ⟨xj, hxj⟩ := index_usize_inbounds arr j hjl
          -- the successor index `j+1`
          have hbnd : j.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
            have h1 : j.val + 1 ≤ n.val := by omega
            have h2 : n.val < 2 ^ UScalarTy.Usize.numBits := n.bv.isLt
            omega
          set SUC : Std.Usize := ⟨j.val + 1, hbnd⟩ with hSUC
          have hSUCval : SUC.val = j.val + 1 := rfl
          -- the next state is `(found1, j+1)` for some Boolean `found1`
          refine ?_
          -- reduce one iteration of the body, then match on `ok (cont ...)`
          simp only [hjn, hf, Bool.false_eq_true, ite_true, ite_false]
          have hadd : (j + 1#usize : Result Std.Usize) = ok SUC :=
            uscalar_succ j hbnd
          by_cases hij : (i != j) = true
          · -- i ≠ j: found1 is data-dependent
            rw [if_pos hij, hadd, hxi, hxj]
            simp only [bind_ok]
            -- bounds on the value at `j`
            have hjl_len : j.val < arr.val.length := by rw [slice_val_length]; exact hjl
            obtain ⟨xj', hxj', hxj'val⟩ := index_usize_inbounds_val arr j hjl
            -- `xj` and `xj'` are the same value returned by `index_usize`
            have hxjeq : xj = xj' := by
              have h := hxj.symm.trans hxj'
              rw [Result.ok.injEq] at h
              exact h
            have hxjval : xj.val = (arr.val[j.val]'hjl_len).val := by
              rw [hxjeq, hxj'val]
            have hjbounds := hbounds j.val hjl_len
            have hbits : (IScalarTy.I64).numBits - 1 = 63 := rfl
            -- the product `2 * xj` is in I64 scalar range
            have hlo : -2 ^ ((IScalarTy.I64).numBits - 1) ≤
                (2#i64 : IScalar IScalarTy.I64).val * xj.val := by
              rw [two_val, hxjval, hbits]; have := hjbounds.1; norm_num; omega
            have hhi : (2#i64 : IScalar IScalarTy.I64).val * xj.val <
                2 ^ ((IScalarTy.I64).numBits - 1) := by
              rw [two_val, hxjval, hbits]; have := hjbounds.2; norm_num; omega
            -- reduce the scalar multiplication to an `ok` value
            set c : IScalar IScalarTy.I64 :=
              IScalar.ofIntCore ((2#i64 : IScalar IScalarTy.I64).val * xj.val) ⟨hlo, hhi⟩
              with hc
            have hM : (2#i64 * xj : Result (IScalar IScalarTy.I64)) = ok c := by
              rw [mul_eq_tryMk]
              exact tryMk_ok _ ⟨hlo, hhi⟩
            -- apply the inner-block reduction lemma
            have hinner := inner_block_reduce (xi := xi) (2#i64 * xj) hM
            rw [hinner]
            -- recurse with the computed Boolean via the induction hypothesis
            have hltm : n.val - SUC.val < m := by rw [hSUCval]; omega
            simp only [bind_ok]
            obtain ⟨r, hr⟩ := ih (n.val - SUC.val) hltm (if xi = c then true else false) SUC rfl
            refine ⟨r, ?_⟩
            simp only [check_if_exist_loop0_loop0.eq_1, check_if_exist_loop0_loop0.body] at hr
            rw [hxi] at hr
            simp only [bind_ok] at hr
            exact hr
          · -- i = j: found1 = false
            rw [if_neg hij, hadd]
            simp only [bind_ok]
            obtain ⟨r, hr⟩ := ih (n.val - SUC.val) (by rw [hSUCval]; omega) false SUC rfl
            exact ⟨r, hr⟩
      · -- ¬ (j < n): body returns done, result is ok found
        refine ⟨found, ?_⟩
        simp only [check_if_exist_loop0_loop0.body]
        simp [hjn]
  intro j
  exact main (n.val - j.val) found j rfl

/-- The outer loop always terminates with an `ok` result provided `i < n`. -/
theorem loop0_total (arr : Slice Std.I64) (n : Std.Usize) (found : Bool)
    (hi : found = false) (hn : n.val ≤ arr.val.length)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -(1000 : ℤ) ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    ∀ (i : Std.Usize), i.val < n.val → ∃ (r : Bool), check_if_exist_loop0 arr n found i = ok r := by
  -- strong induction on the measure `n.val - i.val`, generalized over `found` and `i`
  have main : ∀ (m : Nat) (found' : Bool) (i : Std.Usize), n.val - i.val = m →
      ∃ (r : Bool), check_if_exist_loop0 arr n found' i = ok r := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro found' i hm
      rw [check_if_exist_loop0.eq_1, loop]
      by_cases hin : i < n
      · -- i < n: run inner loop (with found = false), then recurse on i+1
        have hinval : i.val < n.val := hin
        simp only [check_if_exist_loop0.body]
        by_cases hf : found' = true
        · -- found' = true: body returns done immediately
          refine ⟨found', ?_⟩
          simp only [hin, hf, ite_true, bind_ok]
        · -- found' = false
          simp only [hin, hf, Bool.false_eq_true, ite_false, if_true]
          have hfnd : found' = false := by
            cases found' with
            | false => rfl
            | true => exact absurd hf (by simp)
          -- the inner loop over j, started at `0#usize`
          have hil : i.val < arr.leng := by rw [← slice_val_length]; omega
          have hinner := loop1_total arr n false i hin hn hbounds 0#usize
          obtain ⟨r1, hr1⟩ := hinner
          -- reduce the inner-block bind
          rw [hr1]
          simp only [bind_ok]
          -- successor index `i+1`
          have hbnd : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
            have h1 : i.val + 1 ≤ n.val := by omega
            have h2 : n.val < 2 ^ UScalarTy.Usize.numBits := n.bv.isLt
            omega
          set SUC : Std.Usize := ⟨i.val + 1, hbnd⟩ with hSUC
          have hSUCval : SUC.val = i.val + 1 := rfl
          have hadd : (i + 1#usize : Result Std.Usize) = ok SUC := uscalar_succ i hbnd
          rw [hadd]
          simp only [bind_ok]
          -- recurse via the induction hypothesis
          have hltm : n.val - SUC.val < m := by rw [hSUCval]; omega
          obtain ⟨r, hr⟩ := ih (n.val - SUC.val) (by rw [hSUCval]; omega) r1 SUC rfl
          exact ⟨r, hr⟩
      · -- ¬ (i < n): body returns done, result is ok found'
        refine ⟨found', ?_⟩
        simp only [check_if_exist_loop0.body, if_neg hin, bind_ok]
  intro i hi_lt
  exact main (n.val - i.val) found i rfl

/-- For every arr satisfying the preconditions, the call check_if_exist arr returns a Bool result r and does not fail, panic, go out of bounds, or overflow.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_2 (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    ∃ (r : Bool), check_if_exist arr = ok r := by
  set n := Slice.len arr with hn
  have hn0 : (0#usize).val < n.val := by
    have : 0 < arr.val.length := by omega
    simpa [hn, Slice.len] using this
  have hnval : n.val = arr.val.length := by simp [hn, Slice.len]
  have hnle : n.val ≤ arr.val.length := by rw [hnval]
  have := loop0_total arr n false rfl hnle hbounds 0#usize hn0
  obtain ⟨r, hr⟩ := this
  exact ⟨r, hr⟩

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
