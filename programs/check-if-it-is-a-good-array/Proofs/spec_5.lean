import Aegis.IsGoodArray.Code.Funs
import Aeneas

/-
Proof of `spec_5` (check-if-it-is-a-good-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsGoodArray.Dev.GoodArray

/-!
Helper lemmas for the `is_good_array` loop.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.IsGoodArray

namespace Aegis.IsGoodArray.Dev

/-- Fixpoint / one-step unfolding equation for `gcd_i64_loop`. -/
theorem gcd_i64_loop_fix (a b : Std.I64) :
    gcd_i64_loop a b =
      (gcd_i64_loop.body a b >>= fun r =>
        match r with
          | .cont (x1, x2) => gcd_i64_loop x1 x2
          | .done v => ok v) := by
  conv_lhs => rw [gcd_i64_loop, loop]
  dsimp only
  simp only [gcd_i64_loop]
  congr 1
  funext r
  rcases r with ⟨x1, x2⟩ | v
  · rfl
  · rfl

/-- The body reduces to the conditional. -/
theorem gcd_i64_loop_body (a b : Std.I64) :
    gcd_i64_loop.body a b =
      (if b != (0#i64) then
        (do let r ← a % b; ok (ControlFlow.cont (b, r)))
      else ok (ControlFlow.done a)) := by
  unfold gcd_i64_loop.body
  rfl

/-- One step when the second argument is nonzero. -/
theorem gcd_i64_loop_step_ne (a b : Std.I64) (hb : b != 0#i64) :
    gcd_i64_loop a b =
      (a % b >>= fun r => gcd_i64_loop b r : Result Std.I64) := by
  rw [gcd_i64_loop_fix, gcd_i64_loop_body]
  simp only [hb, if_true]
  refine Eq.trans (bind_assoc_eq (a % b) (fun r => ok (ControlFlow.cont (b, r)))
    (fun r => match r with | .cont (x1, x2) => gcd_i64_loop x1 x2 | .done v => ok v)) ?_
  simp only [bind_tc_ok]

/-- One step when the second argument is zero. -/
theorem gcd_i64_loop_step_zero (a : Std.I64) :
    gcd_i64_loop a (0#i64) = ok a := by
  rw [gcd_i64_loop_fix, gcd_i64_loop_body]
  simp only [show ((0#i64) != (0#i64)) = False from by simp, if_false]
  rw [bind_tc_ok]

/-- Modulo by one is zero. -/
theorem gcd_i64_mod_one (a : Std.I64) :
    (a % (1#i64) : Result Std.I64) = ok (0#i64) := by
  show a.rem (1#i64) = ok (0#i64)
  unfold Aeneas.Std.IScalar.rem
  norm_num [BitVec.srem_one]
  rfl

/-- `gcd_i64 a 1 = ok 1`. -/
theorem gcd_i64_one_right (a : Std.I64) :
    gcd_i64 a (1#i64) = ok (1#i64) := by
  show gcd_i64_loop a (1#i64) = ok (1#i64)
  rw [gcd_i64_loop_step_ne a (1#i64) (by decide), gcd_i64_mod_one, bind_tc_ok,
    gcd_i64_loop_step_zero]

/-- Fixpoint / one-step unfolding equation for `is_good_array_loop`. -/
theorem is_good_array_loop_fix (nums : Slice Std.I64) (g : Std.I64) (i : Std.Usize) :
    is_good_array_loop nums g i =
      (is_good_array_loop.body nums g i >>= fun r =>
        match r with
          | .cont (x1, x2) => is_good_array_loop nums x1 x2
          | .done v => ok v) := by
  conv_lhs => rw [is_good_array_loop, loop]
  dsimp only
  simp only [is_good_array_loop]
  congr 1
  funext r
  rcases r with ⟨x1, x2⟩ | v
  · rfl
  · rfl

/-- The body reduces to the conditional. -/
theorem is_good_array_loop_body_eq (nums : Slice Std.I64) (g : Std.I64) (i : Std.Usize) :
    is_good_array_loop.body nums g i =
      (if i < Slice.len nums then
        (do let i2 ← Slice.index_usize nums i
            let g1 ← gcd_i64 g i2
            if g1 = 1#i64 then ok (ControlFlow.done (true : Bool))
            else let i3 ← i + 1#usize; ok (ControlFlow.cont (g1, i3)))
      else ok (ControlFlow.done (decide (g = 1#i64)))) := by
  unfold is_good_array_loop.body
  rfl

/-- For an in-bounds index, `index_usize` reads the underlying element. -/
theorem index_usize_eq_ok (nums : Slice Std.I64) (i : Std.Usize)
    (h : i.val < nums.val.length) :
    Slice.index_usize nums i = ok (nums.val[(i.val : Nat)]) := by
  unfold Slice.index_usize
  have h1 : (nums[i]? : Option Std.I64) = nums.val[(i.val : Nat)]? := rfl
  rw [h1, List.getElem?_eq_getElem h]

/-- One well-typed step equation for the loop at an in-bounds index. -/
theorem is_good_array_loop_step (nums : Slice Std.I64) (g : Std.I64) (j : Std.Usize)
    (hjlt : j < Slice.len nums) :
    is_good_array_loop nums g j =
      gcd_i64 g (nums.val[(j.val : Nat)]) >>= fun g1 =>
        if g1 = 1#i64 then ok (true : Bool)
        else (j + 1#usize) >>= fun i3 => is_good_array_loop nums g1 i3 := by
  have hjlen : j.val < nums.val.length := by
    have h := (Bvify.Usize.lt_bv j nums.len).mp hjlt
    exact h
  rw [is_good_array_loop_fix, is_good_array_loop_body_eq, if_pos hjlt]
  have hidx : Slice.index_usize nums j = ok (nums.val[(j.val : Nat)]) :=
    index_usize_eq_ok nums j hjlen
  conv_lhs => rw [hidx]
  -- generalize the read element so the fragile getElem proof disappears
  generalize hx : nums.val[(j.val : Nat)] = x
  -- apply bind_assoc to the nested ok-bind, then reduce definitionally
  refine Eq.trans (bind_assoc_eq _ _ _) ?_
  refine Eq.trans (bind_tc_ok _ _) ?_
  refine Eq.trans (bind_assoc_eq _ _ _) ?_
  congr 1
  funext g1
  split
  · simp only [bind_tc_ok]
  · refine Eq.trans (bind_assoc_eq _ _ _) ?_
    simp only [bind_tc_ok]

/-- For a nonzero divisor, the modulo operation succeeds. -/
theorem mod_succeeds (a b : Std.I64) (hb : b != 0#i64) :
    ∃ r : Std.I64, a % b = ok r ∧ r.val = (a.bv.srem b.bv).toInt := by
  refine ⟨IScalar.mk (a.bv.srem b.bv), ?_, rfl⟩
  show a.rem b = ok _
  unfold Aeneas.Std.IScalar.rem
  split
  · rfl
  · rename_i hc
    refine absurd ?_ hc
    have hbne : b ≠ (0#i64) := by simpa using hb
    show ((b.val : Int) != 0) = true
    have hne : (b.val : Int) ≠ 0 := by
      intro h
      apply hbne
      apply IScalar.val_eq_imp
      show b.val = (0#i64).val
      rw [show (0#i64).val = (0:Int) from rfl, h]
    exact (decide_eq_true_eq).mpr hne

/-- For `b ≥ 2`, modulo `1` by `b` is `1`. -/
theorem one_mod_eq_one (b : Std.I64) (hb : 2 ≤ b.val) :
    ((1#i64) % b : Result Std.I64) = ok (1#i64) := by
  have hbne : b != (0#i64) := by
    have hbv : (b.val : Int) ≠ 0 := by omega
    have hne : b ≠ (0#i64) := fun h => by
      apply hbv; rw [h]; rfl
    simpa using hne
  obtain ⟨r, hr, hrv⟩ := mod_succeeds (1#i64) b hbne
  have hrval : r.val = 1 := by
    rw [hrv]
    show ((1#i64).bv.srem b.bv).toInt = 1
    rw [BitVec.toInt_srem]
    show Int.tmod (1:Int) b.val = 1
    exact Int.tmod_eq_of_lt (by norm_num) (by omega)
  have heq : r = (1#i64) := by
    apply IScalar.val_eq_imp
    show r.val = (1#i64).val
    rw [hrval]
    rfl
  rw [hr, heq]

/-- `gcd_i64 1 b = ok 1` for `b ≥ 1`: the gcd of `1` and anything positive is `1`. -/
theorem gcd_i64_one_left (b : Std.I64) (hb : 1 ≤ b.val) :
    gcd_i64 (1#i64) b = ok (1#i64) := by
  show gcd_i64_loop (1#i64) b = ok (1#i64)
  by_cases hb1 : b.val = 1
  · -- b = 1
    have hbeq : b = (1#i64) := by
      apply IScalar.val_eq_imp
      show b.val = (1#i64).val
      rw [hb1]; rfl
    rw [hbeq, gcd_i64_loop_step_ne (1#i64) (1#i64) (by decide), gcd_i64_mod_one,
      bind_tc_ok, gcd_i64_loop_step_zero]
  · -- b ≥ 2
    have hb2 : 2 ≤ b.val := by omega
    have hbne : b != (0#i64) := by
      have hbv : (b.val : Int) ≠ 0 := by omega
      have hne : b ≠ (0#i64) := fun h => by
        apply hbv; rw [h]; rfl
      simpa using hne
    rw [gcd_i64_loop_step_ne (1#i64) b hbne, one_mod_eq_one b hb2, bind_tc_ok]
    exact gcd_i64_one_right b

/-- The modulo operation on `Std.I64` never fails: `gcd_i64` always returns `ok`. -/
theorem gcd_i64_total (a b : Std.I64) : ∃ v : Std.I64, gcd_i64 a b = ok v := by
  -- strong induction on the magnitude of `b`
  generalize hn : b.val.natAbs = n
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases hb0 : b = 0#i64
    · refine ⟨a, ?_⟩
      show gcd_i64_loop a b = ok a
      rw [hb0, gcd_i64_loop_step_zero a]
    · have hb : (b != 0#i64) = true := by simpa using hb0
      obtain ⟨r, hr, hrv⟩ := mod_succeeds a b hb
      -- the recursive call on (b, r) has smaller measure
      have hmeasure : r.val.natAbs < n := by
        have hbpos : 0 < b.val.natAbs := by
          rw [Int.natAbs_pos]
          intro h0
          apply hb0
          refine IScalar.val_eq_imp b (0#i64) ?_
          show b.val = (0#i64).val
          rw [h0]; rfl
        have hrem : r.val = a.val.tmod b.val := by
          rw [hrv]
          show (a.bv.srem b.bv).toInt = a.val.tmod b.val
          rw [BitVec.toInt_srem]
          rfl
        rw [← hn, hrem]
        calc (a.val.tmod b.val).natAbs = a.val.natAbs % b.val.natAbs :=
              Int.natAbs_tmod _ _
          _ < b.val.natAbs := Nat.mod_lt _ hbpos
      obtain ⟨v, hv⟩ := ih r.val.natAbs hmeasure b r rfl
      refine ⟨v, ?_⟩
      show gcd_i64_loop a b = ok v
      rw [gcd_i64_loop_step_ne a b hb, hr, bind_tc_ok]
      exact hv

/-- Auxiliary: the loop starting at `j` finds the `1` at index `m` by strong
    induction on the distance `m - j.val`. -/
theorem loop_finds_one_aux (nums : Slice Std.I64)
    (hlen_cmax : nums.val.length ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize) :
    ∀ (d : Nat) (g : Std.I64) (j : Std.Usize), j.val ≤ nums.val.length →
      ∀ m : Nat, m - j.val = d → j.val ≤ m → m < nums.val.length →
        nums.val[m]? = some (1#i64) →
        is_good_array_loop nums g j = ok (true : Bool) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro g j hj m hd hmj hmlt hm1
    have hjlt : j.val < nums.val.length := lt_of_le_of_lt hmj hmlt
    have hjlt' : j < Slice.len nums := (Bvify.Usize.lt_bv j nums.len).mpr hjlt
    have hjlen : j.val < nums.val.length := hjlt
    have hidx : Slice.index_usize nums j = ok (nums.val[(j.val : Nat)]) :=
      index_usize_eq_ok nums j hjlen
    rw [is_good_array_loop_step nums g j hjlt']
    by_cases hmeq : m = j.val
    · -- the `1` is the current element
      subst hmeq
      have hcur : nums.val[(j.val : Nat)] = (1#i64) := by
        rw [List.getElem?_eq_getElem hjlt] at hm1
        exact Option.some.injEq _ _ ▸ hm1
      -- generalize the read element so the fragile getElem proof disappears
      generalize hx : nums.val[(j.val : Nat)] = y at hcur ⊢
      rw [hcur, gcd_i64_one_right]
      simp
    · -- the `1` is at a later index
      have hgt : j.val < m := lt_of_le_of_ne hmj (fun h => hmeq h.symm)
      -- generalize the read element so the fragile getElem proof disappears
      generalize hx : nums.val[(j.val : Nat)] = y
      -- gcd always succeeds
      obtain ⟨g1, hg1eq⟩ := gcd_i64_total g y
      -- the next index value: `j + 1#usize` succeeds with value `j.val + 1`
      have hb : j.val + 1 ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize :=
        le_trans (by omega) hlen_cmax
      set nextj : Std.Usize := Std.Usize.ofNat (j.val + 1) hb with hnextj
      have hj1 : j + 1#usize = ok nextj := by
        unfold Aeneas.Std.instHAddUScalarResult Aeneas.Std.UScalar.add
        show Aeneas.Std.UScalar.tryMk _ (j.val + (1#usize).val) = _
        have h1 : (1#usize).val = 1 := rfl
        rw [h1]
        unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
        have hcb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize (j.val + 1)
            = true := by
          show decide (j.val + 1 < 2 ^ (Aeneas.Std.UScalarTy.numBits
            Aeneas.Std.UScalarTy.Usize)) = true
          have hmax : Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize
              < 2 ^ (Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) :=
            UScalar.hmax (Std.Usize.ofNat (Aeneas.Std.UScalar.cMax
              Aeneas.Std.UScalarTy.Usize) (le_refl _))
          have hle : j.val + 1 ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := hb
          exact decide_eq_true_eq.mpr (lt_of_le_of_lt hle hmax)
        rw [dif_pos hcb]
        rfl
      have hj1val : nextj.val = j.val + 1 := rfl
      -- recurse: distance decreases by one
      have hj1len : nextj.val ≤ nums.val.length := by rw [hj1val]; omega
      have hj1le : nextj.val ≤ m := by rw [hj1val]; omega
      have hdlt : m - nextj.val < d := by rw [hj1val]; omega
      rw [hg1eq]
      simp only [bind_tc_ok]
      by_cases h1 : g1 = 1#i64
      · simp only [h1, if_true]
      · simp only [h1, if_false, bind_tc_ok]
        rw [hj1]
        simp only [bind_tc_ok]
        exact ih (m - nextj.val) hdlt g1 nextj hj1len m rfl hj1le hmlt hm1

theorem loop_finds_one (nums : Slice Std.I64)
    (hlen_cmax : nums.val.length ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize) :
    ∀ (g : Std.I64) (j : Std.Usize), j.val ≤ nums.val.length →
    ∀ m : Nat, j.val ≤ m → m < nums.val.length →
      nums.val[m]? = some (1#i64) →
      is_good_array_loop nums g j = ok (true : Bool) :=
  fun g j hj m hmj hmlt hm1 =>
    loop_finds_one_aux nums hlen_cmax (m - j.val) g j hj m rfl hmj hmlt hm1

/-- Unfolding equation for `is_good_array` when the array is nonempty. -/
theorem is_good_array_eq (nums : Slice Std.I64)
    (hlen : (0#usize : Std.Usize) < Slice.len nums) :
    is_good_array nums =
      (do let g ← Slice.index_usize nums 0#usize
          is_good_array_loop nums g 1#usize : Result Bool) := by
  unfold is_good_array
  have hne : ¬ (Slice.len nums = (0#usize : Std.Usize)) := (ne_of_lt hlen).symm
  rw [if_neg hne]

/-- When the running gcd is `1` and the current index `j` is in bounds, the loop
    returns `ok true` as soon as the element at `j` is `≥ 1` (which makes the gcd
    stay `1`). -/
theorem is_good_array_loop_one (nums : Slice Std.I64) (j : Std.Usize)
    (hjlt : j < Slice.len nums) (hjlen : j.val < nums.val.length)
    (hj1 : (1#i64) ≤ nums.val[(j.val : Nat)]) :
    is_good_array_loop nums (1#i64) j = ok (true : Bool) := by
  rw [is_good_array_loop_step nums (1#i64) j hjlt]
  -- generalize the read element so the fragile getElem proof disappears
  generalize hx : nums.val[(j.val : Nat)] = x at hj1 ⊢
  have hgcd : gcd_i64 (1#i64) x = ok (1#i64) := gcd_i64_one_left _ hj1
  rw [hgcd]
  simp

/-- The whole computation returns `ok true` when there is a `1` at index `i`,
    for any `i` with `0 ≤ i < len(nums)` (given the element values are `≥ 1`). -/
theorem is_good_array_finds_one (nums : Slice Std.I64)
    (hlen_cmax : nums.val.length ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize)
    (hlen : 1 ≤ nums.val.length)
    (hlen_max : nums.val.length ≤ 100000)
    (hge1 : ∀ k, k < nums.val.length →
      ∀ v : Std.I64, nums.val[k]? = some v → (1#i64) ≤ v.val)
    (i : Nat) (hi : i < nums.val.length)
    (h1 : nums.val[i]? = some (1#i64)) :
    is_good_array nums = ok (true : Bool) := by
  rw [is_good_array_eq nums (by
    show (0#usize : Std.Usize) < Slice.len nums
    have h0 : (0#usize : Std.Usize).val = 0 := rfl
    have : (0#usize : Std.Usize).val < nums.val.length := by rw [h0]; omega
    exact (Bvify.Usize.lt_bv _ nums.len).mpr this)]
  by_cases hi0 : i = 0
  · -- first element is 1; gcd(1, nums[0]) = 1, then loop at j=1
    subst hi0
    have hg : Slice.index_usize nums 0#usize = ok (nums.val[(0:Nat)]) := by
      have hv0 : (0#usize : Std.Usize).val = 0 := rfl
      have : (0#usize : Std.Usize).val < nums.val.length := by rw [hv0]; omega
      exact index_usize_eq_ok nums 0#usize this
    have hbnd : (do let g ← Slice.index_usize nums 0#usize; is_good_array_loop nums g 1#usize : Result Bool) = is_good_array_loop nums (nums.val[(0:Nat)]) 1#usize := by
      rw [hg]; exact bind_tc_ok _ _
    rw [hbnd]
    have h0 : nums.val[(0:Nat)] = (1#i64) := by
      rw [List.getElem?_eq_getElem (show (0:Nat) < nums.val.length by omega)] at h1
      exact Option.some.injEq _ _ ▸ h1
    rw [h0]
    -- loop starting at j = 1 with g = 1
    by_cases hlt : (1#usize : Std.Usize) < Slice.len nums
    · -- in bounds: use the step lemma
      have hjlen : (1#usize : Std.Usize).val < nums.val.length :=
        (Bvify.Usize.lt_bv _ nums.len).mp hlt
      have helem : nums.val[((1#usize : Std.Usize).val : Nat)]?
          = some nums.val[((1#usize : Std.Usize).val : Nat)] :=
        List.getElem?_eq_getElem hjlen
      have hj1 := hge1 ((1#usize : Std.Usize).val) hjlen
        (nums.val[((1#usize : Std.Usize).val : Nat)]) helem
      exact is_good_array_loop_one nums 1#usize hlt hjlen hj1
    · -- out of bounds: loop returns done (g = 1) = ok true
      rw [is_good_array_loop_fix, is_good_array_loop_body_eq, if_neg hlt]
      simp only [bind_tc_ok, decide_true]
  · -- general case: find the 1 at index i using loop_finds_one
    have hg : Slice.index_usize nums 0#usize = ok (nums.val[(0:Nat)]) := by
      have h0 : (0#usize : Std.Usize).val = 0 := rfl
      have : (0#usize : Std.Usize).val < nums.val.length := by rw [h0]; omega
      exact index_usize_eq_ok nums 0#usize this
    have hbnd : (do let g ← Slice.index_usize nums 0#usize; is_good_array_loop nums g 1#usize : Result Bool) = is_good_array_loop nums (nums.val[(0:Nat)]) 1#usize := by
      rw [hg]; exact bind_tc_ok _ _
    rw [hbnd]
    have hval1 : (1#usize : Std.Usize).val = 1 := rfl
    refine loop_finds_one nums hlen_cmax (nums.val[(0:Nat)]) 1#usize ?_ i ?_ hi ?_
    · rw [hval1]; omega
    · rw [hval1]; omega
    · -- nums.val[i]? = some 1
      exact h1

theorem cmax_ge_100000 : (100000 : Nat) ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
  decide

end Aegis.IsGoodArray.Dev

end -- Aegis.IsGoodArray.Dev.GoodArray

/-!
# Specifications of `Aegis.IsGoodArray.is_good_array`

LeetCode problem `check-if-it-is-a-good-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
  open Aegis.IsGoodArray (is_good_array)

  namespace AegisSpec.IsGoodArray

  def contents (nums : Slice Std.I64) : List Int := nums.val.map (fun x => x.val)

  def DvdAll (d : Int) (l : List Int) : Prop := ∀ x ∈ l, d ∣ x

  def IsGCDAll (g : Int) (l : List Int) : Prop :=
    0 < g ∧ DvdAll g l ∧ ∀ d : Int, 0 < d → DvdAll d l → d ∣ g

  def IsGCD2 (g : Int) (x y : Int) : Prop := IsGCDAll g [x, y]

  def IsPrimeInt (p : Int) : Prop := 1 < p ∧ ∀ d : Int, 0 < d → d ∣ p → d = 1 ∨ d = p

  def nth (l : List Int) (i : Nat) : Int := l.getD i 0

  def dot : List Int → List Int → Int
    | [], _ => 0
    | _ :: _, [] => 0
    | x :: xs, y :: ys => x * y + dot xs ys

  /-- Let g be the greatest positive integer that divides nums[i] for every i with 0 <= i < len(nums). For every nums satisfying the preconditions, the function returns a result r and r = true if and only if g = 1.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_1 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∃ r : Bool, is_good_array nums = ok r ∧ (r = true ↔ IsGCDAll 1 (contents nums)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∃ r : Bool, is_good_array nums = ok r ∧ (r = true ↔ IsGCDAll 1 (contents nums))) := by
    sorry

  /-- For every nums satisfying the preconditions, the function returns a result r; it does not fail, panic, or overflow.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_2 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∃ r : Bool, is_good_array nums = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∃ r : Bool, is_good_array nums = ok r) := by
    sorry

  /-- For every nums satisfying the preconditions, whenever the function returns true, there exist integers c_0, c_1, ..., c_{len(nums)-1} such that sum_{i=0}^{len(nums)-1} c_i * nums[i] = 1.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_3 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∀ r : Bool, is_good_array nums = ok r → r = true →
        ∃ cs : List Int, cs.length = (contents nums).length ∧
          dot cs (contents nums) = 1 := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∀ r : Bool, is_good_array nums = ok r → r = true →
          ∃ cs : List Int, cs.length = (contents nums).length ∧
            dot cs (contents nums) = 1) := by
    sorry

  /-- For every nums satisfying the preconditions, if there exists an integer d with d > 1 such that d divides nums[i] for every i with 0 <= i < len(nums), then the function returns false.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_4 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hd : ∃ d : Int, 1 < d ∧ DvdAll d (contents nums)) :
      ∃ r : Bool, is_good_array nums = ok r ∧ r = false := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hd : ∃ d : Int, 1 < d ∧ DvdAll d (contents nums)), ∃ r : Bool, is_good_array nums = ok r ∧ r = false) := by
    sorry

  /-- For every nums satisfying the preconditions and every i with 0 <= i < len(nums), if nums[i] = 1, then the function returns true.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_5 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (i : Nat) (hi : i < (contents nums).length) (h1 : nth (contents nums) i = 1) :
      ∃ r : Bool, is_good_array nums = ok r ∧ r = true := by
    -- translate lengths
    have hlenmap : (contents nums).length = nums.val.length := by
      simp [contents, List.length_map]
    have hi_c : i < (contents nums).length := hi
    rw [hlenmap] at hi hlen hlen_max
    -- the element at index i equals 1 as an I64
    have hi' : i < nums.val.length := hi
    have hget : nums.val[i]? = some (1#i64) := by
      have hval : (contents nums)[i] = (1 : Int) := by
        have hd : (contents nums).getD i 0 = (contents nums)[i] :=
          List.getD_eq_getElem (contents nums) 0 hi_c
        show (contents nums)[i] = (1 : Int)
        rw [← hd]
        exact h1
      -- contents nums = map (·.val) over nums.val
      have hmap : (contents nums)[i] = (nums.val[i]).val := by
        simp [contents, List.getElem_map]
      rw [hmap] at hval
      have heq : nums.val[i] = (1#i64) := by
        apply IScalar.val_eq_imp
        show (nums.val[i]).val = (1#i64).val
        rw [hval]; rfl
      rw [List.getElem?_eq_getElem hi']
      rw [heq]
    -- bounds on values
    have hge1 : ∀ k, k < nums.val.length →
        ∀ v : Std.I64, nums.val[k]? = some v → (1#i64) ≤ v.val := by
      intro k hk v hv
      have hmem : v.val ∈ contents nums := by
        have hmapk : nums.val[k]? = some (nums.val[k]) := List.getElem?_eq_getElem hk
        rw [hv] at hmapk
        have hvk : v = nums.val[k] := Option.some.injEq _ _ ▸ hmapk
        subst hvk
        have hvv : nums.val[k] ∈ nums.val := List.getElem_mem hk
        rw [contents, List.mem_map]
        exact ⟨nums.val[k], hvv, rfl⟩
      have hb := hrange v.val hmem
      show (1#i64).val ≤ v.val
      show (1 : Int) ≤ v.val
      exact hb.1
    have hlen_cmax : nums.val.length ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize :=
      le_trans hlen_max Aegis.IsGoodArray.Dev.cmax_ge_100000
    refine ⟨true, ?_, rfl⟩
    exact Aegis.IsGoodArray.Dev.is_good_array_finds_one nums hlen_cmax hlen hlen_max hge1 i hi' hget

  theorem spec_5_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (i : Nat) (hi : i < (contents nums).length) (h1 : nth (contents nums) i = 1), ∃ r : Bool, is_good_array nums = ok r ∧ r = true) := by
    sorry

  /-- For every nums satisfying the preconditions and every i, j with 0 <= i < len(nums), 0 <= j < len(nums), and i != j, if gcd(nums[i], nums[j]) = 1, where gcd(x, y) is the greatest positive integer dividing both x and y, then the function returns true.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_6 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (i j : Nat)
      (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
      (hgcd : IsGCD2 1 (nth (contents nums) i) (nth (contents nums) j)) :
      ∃ r : Bool, is_good_array nums = ok r ∧ r = true := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (i j : Nat)
        (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
        (hgcd : IsGCD2 1 (nth (contents nums) i) (nth (contents nums) j)), ∃ r : Bool, is_good_array nums = ok r ∧ r = true) := by
    sorry

  /-- For every nums satisfying the preconditions and every bijection p from {0, ..., len(nums)-1} to itself, let ys be the array with len(ys) = len(nums) and ys[k] = nums[p(k)] for every k with 0 <= k < len(nums). Then whenever the function returns results r on nums and r' on ys, r = r'.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_7 (nums ys : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hys_len : (contents ys).length = (contents nums).length)
      (p : Nat → Nat)
      (hp_lt : ∀ a, a < (contents nums).length → p a < (contents nums).length)
      (hp_inj : ∀ a b, a < (contents nums).length → b < (contents nums).length → p a = p b → a = b)
      (hys : ∀ k, k < (contents nums).length → nth (contents ys) k = nth (contents nums) (p k)) :
      ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r' := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums ys : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hys_len : (contents ys).length = (contents nums).length)
        (p : Nat → Nat)
        (hp_lt : ∀ a, a < (contents nums).length → p a < (contents nums).length)
        (hp_inj : ∀ a b, a < (contents nums).length → b < (contents nums).length → p a = p b → a = b)
        (hys : ∀ k, k < (contents nums).length → nth (contents ys) k = nth (contents nums) (p k)), ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r') := by
    sorry

  /-- For every nums satisfying the preconditions, every value v, and every pair of distinct indices i, j with nums[i] = v and nums[j] = v, let xs be the array obtained from nums by deleting the element at index j: len(xs) = len(nums)-1, xs[k] = nums[k] for 0 <= k < j, and xs[k] = nums[k+1] for j <= k < len(xs). Then whenever the function returns results r on nums and r' on xs, r = r'.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_8 (nums xs : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (v : Int) (i j : Nat)
      (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
      (hvi : nth (contents nums) i = v) (hvj : nth (contents nums) j = v)
      (hxs_len : (contents xs).length = (contents nums).length - 1)
      (hxs_left : ∀ k, k < j → nth (contents xs) k = nth (contents nums) k)
      (hxs_right : ∀ k, j ≤ k → k < (contents xs).length →
        nth (contents xs) k = nth (contents nums) (k + 1)) :
      ∀ r r' : Bool, is_good_array nums = ok r → is_good_array xs = ok r' → r = r' := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums xs : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (v : Int) (i j : Nat)
        (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
        (hvi : nth (contents nums) i = v) (hvj : nth (contents nums) j = v)
        (hxs_len : (contents xs).length = (contents nums).length - 1)
        (hxs_left : ∀ k, k < j → nth (contents xs) k = nth (contents nums) k)
        (hxs_right : ∀ k, j ≤ k → k < (contents xs).length →
          nth (contents xs) k = nth (contents nums) (k + 1)), ∀ r r' : Bool, is_good_array nums = ok r → is_good_array xs = ok r' → r = r') := by
    sorry

  /-- For every nums satisfying the preconditions with len(nums) < 100000, and every integer k with 1 <= k <= 1000000000, if the function returns true on nums, then the function returns true on the array nums' of length len(nums)+1 with nums'[i] = nums[i] for 0 <= i < len(nums) and nums'[len(nums)] = k.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_9 (nums nums' : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hlen_lt : (contents nums).length < 100000)
      (k : Int) (hk_low : 1 ≤ k) (hk_high : k ≤ 1000000000)
      (h'len : (contents nums').length = (contents nums).length + 1)
      (h'prefix : ∀ i, i < (contents nums).length →
        nth (contents nums') i = nth (contents nums) i)
      (h'last : nth (contents nums') (contents nums).length = k) :
      ∀ r : Bool, is_good_array nums = ok r → r = true →
        ∃ r' : Bool, is_good_array nums' = ok r' ∧ r' = true := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums nums' : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hlen_lt : (contents nums).length < 100000)
        (k : Int) (hk_low : 1 ≤ k) (hk_high : k ≤ 1000000000)
        (h'len : (contents nums').length = (contents nums).length + 1)
        (h'prefix : ∀ i, i < (contents nums).length →
          nth (contents nums') i = nth (contents nums) i)
        (h'last : nth (contents nums') (contents nums).length = k), ∀ r : Bool, is_good_array nums = ok r → r = true →
          ∃ r' : Bool, is_good_array nums' = ok r' ∧ r' = true) := by
    sorry

  /-- For every nums satisfying the preconditions, if the function returns false on nums, then for every nonempty subsequence xs of nums, the function returns false on xs. Here a nonempty subsequence is defined by indices i_0 < i_1 < ... < i_{m-1} with m >= 1 and 0 <= i_0 <= i_{m-1} < len(nums), and xs[k] = nums[i_k] for 0 <= k < m.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_10 (nums xs : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (m : Nat) (hm : 1 ≤ m) (idx : Nat → Nat)
      (hidx_mono : ∀ a b, a < m → b < m → a < b → idx a < idx b)
      (hidx_bound : ∀ a, a < m → idx a < (contents nums).length)
      (hxs_len : (contents xs).length = m)
      (hxs : ∀ a, a < m → nth (contents xs) a = nth (contents nums) (idx a)) :
      ∀ r : Bool, is_good_array nums = ok r → r = false →
        ∃ r' : Bool, is_good_array xs = ok r' ∧ r' = false := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums xs : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (m : Nat) (hm : 1 ≤ m) (idx : Nat → Nat)
        (hidx_mono : ∀ a b, a < m → b < m → a < b → idx a < idx b)
        (hidx_bound : ∀ a, a < m → idx a < (contents nums).length)
        (hxs_len : (contents xs).length = m)
        (hxs : ∀ a, a < m → nth (contents xs) a = nth (contents nums) (idx a)), ∀ r : Bool, is_good_array nums = ok r → r = false →
          ∃ r' : Bool, is_good_array xs = ok r' ∧ r' = false) := by
    sorry

  /-- For every two arrays nums and ys satisfying the preconditions, let g be the greatest positive integer dividing every element of nums, and let h be the greatest positive integer dividing every element of ys. If g = h, then whenever the function returns results r on nums and r' on ys, r = r'.
    Preconditions: nums and ys are slices of 64-bit integers with 1 <= len(nums) <= 100000 and 1 <= len(ys) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000, and for every i with 0 <= i < len(ys), 1 <= ys[i] <= 1000000000. -/
  theorem spec_11 (nums ys : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hys_len : 1 ≤ (contents ys).length)
      (hys_len_max : (contents ys).length ≤ 100000)
      (hys_range : ∀ y ∈ contents ys, 1 ≤ y ∧ y ≤ 1000000000)
      (g h : Int) (hg : IsGCDAll g (contents nums)) (hh : IsGCDAll h (contents ys))
      (hgh : g = h) :
      ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r' := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (nums ys : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hys_len : 1 ≤ (contents ys).length)
        (hys_len_max : (contents ys).length ≤ 100000)
        (hys_range : ∀ y ∈ contents ys, 1 ≤ y ∧ y ≤ 1000000000)
        (g h : Int) (hg : IsGCDAll g (contents nums)) (hh : IsGCDAll h (contents ys))
        (hgh : g = h), ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r') := by
    sorry

  /-- For every nums satisfying the preconditions, if the function returns false on nums, then there exists a prime p, meaning an integer p > 1 whose only positive divisors are 1 and p, such that p divides nums[i] for every i with 0 <= i < len(nums).
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_12 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∀ r : Bool, is_good_array nums = ok r → r = false →
        ∃ p : Int, IsPrimeInt p ∧ DvdAll p (contents nums) := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∀ r : Bool, is_good_array nums = ok r → r = false →
          ∃ p : Int, IsPrimeInt p ∧ DvdAll p (contents nums)) := by
    sorry

  end AegisSpec.IsGoodArray
