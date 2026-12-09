import Aegis.IsGoodArray.Code.Funs
import Aeneas

/-
Proof of `spec_6` (check-if-it-is-a-good-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsGoodArray.Dev

/-!
Helper lemmas for reasoning about `Aegis.IsGoodArray.is_good_array`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.IsGoodArray

namespace Dev.IsGoodArray


-- len as nat
theorem slice_len_eq_length (s : Slice Std.I64) :
    ((s.len : Nat) = (s : List Std.I64).length) := by
  simp [Aeneas.Std.Slice.len]



-- Usize semantics probes
example (i j : Std.Usize) : (i < j) ↔ (i.bv < j.bv) := by rfl
-- BitVec/UScalar value lemmas
theorem usize_lt_iff (i j : Std.Usize) : (i < j) ↔ (i.bv.toNat < j.bv.toNat) := by rfl

theorem ofNat_toNat (n : Nat) (h : n ≤ UScalar.cMax UScalarTy.Usize) :
    ((UScalar.ofNat n h : Std.Usize)).bv.toNat = n := by rfl

-- coercion of ofNat to Nat
theorem ofNat_coe (n : Nat) (h : n ≤ UScalar.cMax UScalarTy.Usize) :
    ((UScalar.ofNat n h : Std.Usize)).bv.toNat = n := rfl

-- the "+1" addition succeeds when the result is ≤ cMax
theorem usize_add_one_eq (i : Std.Usize) (h : i.bv.toNat + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    (i + 1#usize : Result Std.Usize) =
      ok (UScalar.ofNat (i.bv.toNat + 1) (by exact h)) := by
  show Aeneas.Std.UScalar.add i (UScalar.ofNat 1 (by decide)) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have h1 : ((UScalar.ofNat 1 (by decide : (1:Nat) ≤ UScalar.cMax UScalarTy.Usize) : Std.Usize)).bv.toNat = 1 := rfl
  rw [dif_pos]
  · rfl
  · show UScalar.check_bounds UScalarTy.Usize (i.bv.toNat + 1) = true
    unfold Aeneas.Std.UScalar.check_bounds
    show decide (i.bv.toNat + 1 < 2 ^ UScalarTy.Usize.numBits) = true
    rw [decide_eq_true_iff]
    -- cMax Usize = U32.rMax = 2^32 - 1, and numBits ≥ 32
    have hcmax : UScalar.cMax UScalarTy.Usize = 4294967295 := rfl
    have hbits : (32 : ℕ) ≤ UScalarTy.Usize.numBits := System.Platform.le_numBits
    have h2pow : (2 : ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
      Nat.pow_le_pow_right (by norm_num) hbits
    rw [hcmax] at h
    have : (4294967295 : ℕ) < 2 ^ 32 := by norm_num
    omega

/-- Reading a slice element by an in-bounds `Usize` index via `index_usize`. -/
theorem index_usize_eq (v : Slice Std.I64) (i : Std.Usize)
    (h : i.bv.toNat < (v : List Std.I64).length) :
    Slice.index_usize v i = ok ((v : List Std.I64)[i.bv.toNat]) := by
  unfold Aeneas.Std.Slice.index_usize
  have heq : v[i]? = some ((v : List Std.I64)[i.bv.toNat]) := by
    show (v : List Std.I64)[i.bv.toNat]? = some ((v : List Std.I64)[i.bv.toNat])
    exact List.getElem?_eq_getElem h
  rw [heq]

/-- Fixpoint equation for the Aeneas `loop`. -/
theorem loop_eq {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = body x >>= (fun r => match r with
      | ControlFlow.cont x => loop body x
      | ControlFlow.done x => ok x) := by
  conv_lhs => rw [loop]
  rfl

/-- One unfolding step of `gcd_i64_loop`. -/
theorem gcd_i64_loop_eq (a b : Std.I64) :
    gcd_i64_loop a b = gcd_i64_loop.body a b >>= (fun r => match r with
      | ControlFlow.cont x => gcd_i64_loop x.1 x.2
      | ControlFlow.done x => ok x) := by
  show loop (fun x => match x with | (a1, b1) => gcd_i64_loop.body a1 b1) (a, b) = _
  rw [loop_eq]
  simp only [gcd_i64_loop]
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl



/-- The body of `gcd_i64_loop` evaluated. -/
theorem gcd_i64_loop_body (a b : Std.I64) :
    gcd_i64_loop.body a b =
      (do
        if b != 0#i64 then
          let r ← a % b
          ok (ControlFlow.cont (b, r))
        else ok (ControlFlow.done a)) := rfl

/-- The value of `a % b` as an integer, when `b ≠ 0`. -/
theorem I64_mod_toInt (a b : Std.I64) (hb : b ≠ (0#i64 : Std.I64)) :
    ((a % b : Result (IScalar IScalarTy.I64)) >>= (fun c => ok c.val)) =
      ok (a.val.tmod b.val) := by
  show ((Aeneas.Std.IScalar.rem a b : Result (IScalar IScalarTy.I64)) >>= (fun c => ok c.val)) = _
  unfold Aeneas.Std.IScalar.rem
  split_ifs with hc
  · show Std.bind (ok (⟨a.bv.srem b.bv⟩ : IScalar IScalarTy.I64)) (fun c => ok c.val) = _
    rw [Std.bind_ok]
    congr 1
    show (((a.bv.srem b.bv : BitVec 64).toInt) : ℤ) = a.val.tmod b.val
    rw [BitVec.toInt_srem, IScalar.bv_toInt_eq, IScalar.bv_toInt_eq]
  · exact absurd (by simp_all) hc

/-- One step of `gcd_i64` as an equation on `a, b`. -/
theorem gcd_i64_step (a b : Std.I64) :
    gcd_i64 a b =
      (do
        if b != 0#i64 then
          let r ← a % b
          gcd_i64 b r
        else ok a) := by
  show gcd_i64_loop a b = _
  rw [gcd_i64_loop_eq, gcd_i64_loop_body]
  split_ifs with h
  · -- b != 0
    show Std.bind (Std.bind (a % b) (fun r => ok (cont (b, r))))
        (fun r => match r with
          | cont x => gcd_i64_loop x.1 x.2 | done x => ok x) = _
    rw [Std.bind_assoc]
    simp only [Std.bind_ok]
  · show Std.bind (ok (done a))
        (fun r => match r with
          | cont (x : Std.I64 × Std.I64) => gcd_i64_loop x.1 x.2
            | done x => ok x) = ok a
    rw [Std.bind_ok]

/-- The Euclidean step at the value level: when `b ≠ 0`, `gcd_i64 a b` recurses on `b`
and the remainder `a % b` (whose `val` is `a.val.tmod b.val`). -/
theorem gcd_i64_step_val (a b : Std.I64) (hb : b ≠ (0#i64 : Std.I64)) :
    gcd_i64 a b = gcd_i64 b (⟨a.bv.srem b.bv⟩ : IScalar IScalarTy.I64) := by
  rw [gcd_i64_step]
  split_ifs with h
  · -- the remainder value
    have hmod : (a % b : Result (IScalar IScalarTy.I64)) =
        ok (⟨a.bv.srem b.bv⟩ : IScalar IScalarTy.I64) := by
      show (Aeneas.Std.IScalar.rem a b : Result (IScalar IScalarTy.I64)) = _
      unfold Aeneas.Std.IScalar.rem
      split_ifs with hc
      · rfl
      · exact absurd (by simp_all) hc
    rw [hmod]
    show Std.bind (ok (⟨a.bv.srem b.bv⟩ : IScalar IScalarTy.I64)) (fun r => gcd_i64 b r) = _
    rw [Std.bind_ok]
  · exact absurd (by simp_all) h

/-- Correctness of `gcd_i64`: for positive arguments it returns a positive common
divisor. -/
theorem gcd_i64_correct : ∀ (n : Nat) (a b : Std.I64), b.val.natAbs = n →
    0 < a.val → 0 < b.val →
    ∃ c : Std.I64, gcd_i64 a b = ok c ∧ 0 < c.val ∧ c.val ∣ a.val ∧ c.val ∣ b.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro a b hn ha hb
    by_cases hb0 : b = (0#i64 : Std.I64)
    · -- b = 0: base case
      subst hb0
      refine ⟨a, ?_, ha, dvd_refl _, dvd_zero _⟩
      show gcd_i64_loop a (0#i64) = ok a
      rw [gcd_i64_loop_eq, gcd_i64_loop_body]
      simp
    · -- b ≠ 0
      set r : Std.I64 := (⟨a.bv.srem b.bv⟩ : IScalar IScalarTy.I64) with hr
      have hstep : gcd_i64 a b = gcd_i64 b r := gcd_i64_step_val a b hb0
      have hrv : r.val = a.val.tmod b.val := by
        show (((a.bv.srem b.bv : BitVec 64).toInt) : ℤ) = a.val.tmod b.val
        rw [BitVec.toInt_srem, IScalar.bv_toInt_eq, IScalar.bv_toInt_eq]
      by_cases hr0 : r = (0#i64 : Std.I64)
      · -- r = 0, so gcd_i64 b r = ok b
        rw [hr0] at hstep
        have hdvd : b.val ∣ a.val := by
          have hz : a.val.tmod b.val = 0 := by rw [← hrv, hr0]; rfl
          exact Int.dvd_of_tmod_eq_zero hz
        refine ⟨b, ?_, hb, hdvd, dvd_refl _⟩
        rw [hstep, gcd_i64_step]
        simp
      · -- r ≠ 0, recurse
        have hrne : r.val ≠ 0 := fun h => hr0 (IScalar.val_eq_imp r (0#i64) h)
        have hr_pos : 0 < r.val := by
          rw [hrv]
          have h1 : 0 ≤ a.val.tmod b.val := Int.tmod_nonneg b.val (le_of_lt ha)
          have h2 : a.val.tmod b.val < b.val := Int.tmod_lt_of_pos a.val hb
          omega
        have hr_lt : r.val.natAbs < n := by
          have h1 : 0 ≤ r.val := by rw [hrv]; exact Int.tmod_nonneg b.val (le_of_lt ha)
          have h2 : r.val < b.val := by rw [hrv]; exact Int.tmod_lt_of_pos a.val hb
          rw [← hn]
          omega
        obtain ⟨c, hc_eq, hc_pos, hc_a, hc_r⟩ := IH r.val.natAbs hr_lt b r rfl hb hr_pos
        refine ⟨c, ?_, hc_pos, ?_, hc_a⟩
        · rw [hstep]; exact hc_eq
        · -- c.val ∣ a.val : a.val = r.val + b.val * (a.val.tdiv b.val)
          have key : a.val = r.val + b.val * (a.val.tdiv b.val) := by
            have := Int.tmod_add_mul_tdiv a.val b.val
            linarith
          rw [key]
          exact dvd_add hc_r (Dvd.dvd.mul_right hc_a _)

/-- `gcd_i64 g x` always succeeds and returns a positive common divisor of `g` and `x`
when `x` is positive. -/
theorem gcd_i64_div (g x : Std.I64) (hg : 0 < g.val) (hx : 0 < x.val) :
    ∃ c : Std.I64, gcd_i64 g x = ok c ∧ 0 < c.val ∧ c.val ∣ g.val ∧ c.val ∣ x.val := by
  obtain ⟨c, hc_eq, hc_pos, hc_g, hc_x⟩ :=
    gcd_i64_correct x.val.natAbs g x rfl hg hx
  exact ⟨c, hc_eq, hc_pos, hc_g, hc_x⟩

/-- Fixpoint equation for `is_good_array_loop`. -/
theorem is_good_array_loop_eq (nums : Slice Std.I64) (g : Std.I64) (i : Std.Usize) :
    is_good_array_loop nums g i = is_good_array_loop.body nums g i >>= (fun r => match r with
      | ControlFlow.cont x => is_good_array_loop nums x.1 x.2
      | ControlFlow.done x => ok x) := by
  show loop (fun x => match x with | (g1, i1) => is_good_array_loop.body nums g1 i1)
      (g, i) = _
  rw [loop_eq]
  simp only [is_good_array_loop]
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- One body step of `is_good_array_loop`. -/
theorem is_good_array_loop_step (nums : Slice Std.I64) (g : Std.I64) (i : Std.Usize) :
    is_good_array_loop.body nums g i =
      (do
        let i1 := Slice.len nums
        if i < i1
        then
          let i2 ← Slice.index_usize nums i
          let g1 ← gcd_i64 g i2
          if g1 = 1#i64
          then ok (done true)
          else let i3 ← i + 1#usize
               ok (cont (g1, i3))
        else ok (done (g = 1#i64))) := rfl

theorem decide_eq_beq (g : Std.I64) : decide (g = 1#i64) = (g == 1#i64) :=
  Eq.symm (Bool.beq_eq_decide_eq g 1#i64)

/-- Characterization of `is_good_array_loop`: starting from index `i` with start value `g`
(positive), the loop returns `ok (c == 1)` where `c` is a positive divisor of `g` and of every
element `nums.val[m]` for `i ≤ m < len`. -/
theorem is_good_array_loop_char (nums : Slice Std.I64)
    (hlen_le : (Slice.len nums).bv.toNat ≤ UScalar.cMax UScalarTy.Usize)
    (hpos : ∀ m : Nat, m < (nums : List Std.I64).length →
      0 < (List.getD (nums : List Std.I64) m (0#i64)).val) :
    ∀ (n : Nat) (i : Std.Usize) (g : Std.I64),
      (Slice.len nums).bv.toNat - i.bv.toNat = n → 0 < g.val →
      ∃ c : Std.I64, is_good_array_loop nums g i = ok (c == (1#i64)) ∧ 0 < c.val ∧
        c.val ∣ g.val ∧ (∀ m : Nat, i.bv.toNat ≤ m → m < (nums : List Std.I64).length →
          c.val ∣ (List.getD (nums : List Std.I64) m (0#i64)).val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro i g hn hg_pos
    set L : Nat := (Slice.len nums).bv.toNat with hL
    -- unfold one step
    rw [is_good_array_loop_eq, is_good_array_loop_step]
    by_cases hcase : i < (Slice.len nums)
    · -- in bounds: read element
      have hi_lt : i.bv.toNat < L := by
        have := usize_lt_iff i (Slice.len nums)
        exact this.mp hcase
      -- index_usize nums i = ok (nums.val[i.bv.toNat])
      have hidx : Slice.index_usize nums i = ok ((nums : List Std.I64)[i.bv.toNat]) := by
        have := slice_len_eq_length nums
        exact index_usize_eq nums i (by rw [← this]; exact hi_lt)
      -- the condition `i < len` holds
      simp only [show (i < Slice.len nums) = True from by simp [hcase]]
      simp only [if_true]
      rw [hidx, Std.bind_ok]
      -- positivity of the element at index i
      have hx_pos : 0 < ((nums : List Std.I64)[i.bv.toNat]).val := by
        have hget : (List.getD (nums : List Std.I64) i.bv.toNat (0#i64)) =
            (nums : List Std.I64)[i.bv.toNat] := by
          rw [List.getD_eq_getElem _ _ hi_lt]
        have hlen_lt : i.bv.toNat < (nums : List Std.I64).length := by
          have h : ((nums.len : Nat)) = (nums : List Std.I64).length := slice_len_eq_length nums
          have hcoe : (nums.len : Nat) = (nums.len).bv.toNat := rfl
          omega
        have := hpos i.bv.toNat hlen_lt
        rwa [hget] at this
      -- gcd correctness for the element
      obtain ⟨g1, hg1_eq, hg1_pos, hg1_g, hg1_x⟩ := gcd_i64_div g _ hg_pos hx_pos
      rw [hg1_eq]
      simp only [Std.bind_ok]
      by_cases hg1eq : g1 = (1#i64 : Std.I64)
      · -- gcd value is 1: terminate with c = 1
        simp only [hg1eq, if_true]
        refine ⟨1#i64, ?_, ?_, ?_, ?_⟩
        · -- result equation
          show Std.bind (ok (ControlFlow.done true))
              (fun r => match r with
                | ControlFlow.cont (x : Std.I64 × Std.Usize) =>
                    is_good_array_loop nums x.1 x.2
                | ControlFlow.done x => ok x) = ok ((1#i64 : Std.I64) == 1#i64)
          rw [Std.bind_ok]
          show ok true = ok ((1#i64 : Std.I64) == 1#i64)
          norm_num
        · show (0 : ℤ) < ((1#i64 : Std.I64)).val
          decide
        · have h1 : ((1#i64 : Std.I64)).val = 1 := rfl
          rw [h1]
          exact one_dvd _
        · intro m _ _
          have h1 : ((1#i64 : Std.I64)).val = 1 := rfl
          rw [h1]
          exact one_dvd _
      · -- gcd value ≠ 1: recurse at index i+1
        simp only [hg1eq, if_false]
        -- compute i + 1
        have hbound : i.bv.toNat + 1 ≤ UScalar.cMax UScalarTy.Usize := by
          have : i.bv.toNat < L := hi_lt
          omega
        have hi1 : (i + 1#usize : Result Std.Usize) =
            ok (UScalar.ofNat (i.bv.toNat + 1) (by exact hbound)) :=
          usize_add_one_eq i hbound
        -- measure for the recursion
        have hmeasure : L - (UScalar.ofNat (i.bv.toNat + 1) (by exact hbound)).bv.toNat =
            L - (i.bv.toNat + 1) := by rw [ofNat_toNat]
        have hlt : L - (UScalar.ofNat (i.bv.toNat + 1) (by exact hbound)).bv.toNat < n := by
          rw [hmeasure]
          omega
        -- apply IH at index i+1 with start g1
        obtain ⟨c', hc'_eq, hc'_pos, hc'_g1, hc'_suffix⟩ :=
          IH (L - (UScalar.ofNat (i.bv.toNat + 1) (by exact hbound)).bv.toNat) hlt
            (UScalar.ofNat (i.bv.toNat + 1) (by exact hbound)) g1
            (by rw [hmeasure]) hg1_pos
        -- the recursion index value
        have hi1val : (UScalar.ofNat (i.bv.toNat + 1) (by exact hbound)).bv.toNat =
            i.bv.toNat + 1 := ofNat_toNat _ _
        -- the loop body reduces to the recursive call
        refine ⟨c', ?_, hc'_pos, ?_, ?_⟩
        · -- result equation
          show (do let i3 ← i + 1#usize; ok (ControlFlow.cont (g1, i3)) :
                Result (ControlFlow (Std.I64 × Std.Usize) Bool)) >>=
              (fun r => match r with
                | ControlFlow.cont (x : Std.I64 × Std.Usize) =>
                    is_good_array_loop nums x.1 x.2
                | ControlFlow.done x => ok x) = ok (c' == 1#i64)
          rw [hi1]
          simp only [Std.bind_ok]
          show Std.bind (ok (ControlFlow.cont (g1, UScalar.ofNat (i.bv.toNat + 1) hbound)))
              (fun r => match r with
                | ControlFlow.cont (x : Std.I64 × Std.Usize) =>
                    is_good_array_loop nums x.1 x.2
                | ControlFlow.done x => ok x) = ok (c' == 1#i64)
          rw [Std.bind_ok]
          exact hc'_eq
        · -- c'.val ∣ g.val : g1.val ∣ g.val and c'.val ∣ g1.val
          exact dvd_trans hc'_g1 hg1_g
        · -- suffix divisibility: split on m = i.bv.toNat vs m ≥ i+1
          intro m hm1 hm2
          rcases Nat.lt_or_ge i.bv.toNat m with hlt_m | hge_m
          · -- m > i.bv.toNat, so m ≥ i.bv.toNat + 1, use IH suffix
            have hm1' : (UScalar.ofNat (i.bv.toNat + 1) (by exact hbound)).bv.toNat ≤ m := by
              rw [hi1val]; omega
            exact hc'_suffix m hm1' hm2
          · -- m = i.bv.toNat, element is x = nums[i], divides via hg1_x
            have hmeq : m = i.bv.toNat := le_antisymm hge_m hm1
            subst hmeq
            -- goal: c'.val ∣ (getD nums i.bv.toNat 0).val
            have hget : (List.getD (nums : List Std.I64) i.bv.toNat (0#i64)) =
                (nums : List Std.I64)[i.bv.toNat] := List.getD_eq_getElem _ _ hi_lt
            rw [hget]
            exact dvd_trans hc'_g1 hg1_x
            
    · -- out of bounds: done
      have hge : L ≤ i.bv.toNat := by
        have := usize_lt_iff i (Slice.len nums)
        by_contra hc
        exact hcase (this.mpr (by omega))
      simp only [show (i < Slice.len nums) = False from by simp [hcase]]
      simp only [if_false]
      refine ⟨g, ?_, hg_pos, dvd_refl _, ?_⟩
      · show (do ok (ControlFlow.done (decide (g = 1#i64))) >>=
            (fun r => match r with
              | ControlFlow.cont (x : Std.I64 × Std.Usize) => is_good_array_loop nums x.1 x.2
              | ControlFlow.done x => ok x)) = ok (g == 1#i64)
        show (Std.bind (ok (ControlFlow.done (decide (g = 1#i64))))
            (fun r => match r with
              | ControlFlow.cont (x : Std.I64 × Std.Usize) => is_good_array_loop nums x.1 x.2
              | ControlFlow.done x => ok x)) = ok (g == 1#i64)
        rw [Std.bind_ok]
        show ok (decide (g = 1#i64)) = ok (g == 1#i64)
        rw [decide_eq_beq]
      · intro m hm1 hm2
        have hlen : (nums : List Std.I64).length = L := slice_len_eq_length nums
        omega

end Dev.IsGoodArray

end -- Aegis.IsGoodArray.Dev

/-!
# Specifications of `Aegis.IsGoodArray.is_good_array`

LeetCode problem `check-if-it-is-a-good-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
  open Aegis.IsGoodArray (is_good_array)
  open Aegis.IsGoodArray (is_good_array_loop)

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
    sorry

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
    -- length relations
    have hlen_eq : (contents nums).length = (Slice.len nums).bv.toNat := by
      have h1 : (contents nums).length = (nums : List Std.I64).length := by
        simp [contents]
      have h2 := Dev.IsGoodArray.slice_len_eq_length nums
      rw [h1]
      exact h2.symm
    have hlen_pos : 1 ≤ (Slice.len nums).bv.toNat := by omega
    have hlen_le : (Slice.len nums).bv.toNat ≤ UScalar.cMax UScalarTy.Usize := by
      have hcmax : UScalar.cMax UScalarTy.Usize = 4294967295 := rfl
      rw [hcmax]; omega
    have hlist_len : (nums : List Std.I64).length = (Slice.len nums).bv.toNat := by
      have h1 := Dev.IsGoodArray.slice_len_eq_length nums
      have h2 : ((Slice.len nums : Nat)) = (Slice.len nums).bv.toNat := rfl
      omega
    -- positivity of every element of the underlying list
    have hpos : ∀ m : Nat, m < (nums : List Std.I64).length →
        0 < (List.getD (nums : List Std.I64) m (0#i64)).val := by
      intro m hm
      have hget : (List.getD (nums : List Std.I64) m (0#i64)) =
          (nums : List Std.I64)[m] := List.getD_eq_getElem _ _ hm
      rw [hget]
      have hmem : ((nums : List Std.I64)[m]).val ∈ contents nums := by
        have h1 : contents nums = (nums : List Std.I64).map (fun x => x.val) := rfl
        rw [h1]
        exact List.mem_map_of_mem (List.getElem_mem hm)
      have := hrange _ hmem
      omega
    -- relate nth contents to underlying list element
    have hnth : ∀ k : Nat, k < (contents nums).length →
        nth (contents nums) k = (List.getD (nums : List Std.I64) k (0#i64)).val := by
      intro k hk
      show (contents nums).getD k 0 = _
      have hmap : (contents nums).getD k 0 =
          ((nums : List Std.I64).getD k (0#i64)).val := by
        show ((nums : List Std.I64).map (fun x => x.val)).getD k ((fun x => x.val) (0#i64)) = _
        rw [List.getD_map]
      rw [hmap]
    -- Slice.len nums ≠ 0
    have hne : Slice.len nums ≠ 0#usize := by
      intro h0
      have : (Slice.len nums).bv.toNat = 0 := by rw [h0]; rfl
      omega
    -- reduce is_good_array
    have hidx : Slice.index_usize nums 0#usize = ok ((nums : List Std.I64)[0]) := by
      have h0lt : (0#usize : Std.Usize).bv.toNat < (nums : List Std.I64).length := by
        have : (0#usize : Std.Usize).bv.toNat = 0 := rfl
        rw [this]; omega
      exact Dev.IsGoodArray.index_usize_eq nums 0#usize h0lt
    have hgood : is_good_array nums = is_good_array_loop nums ((nums : List Std.I64)[0]) 1#usize := by
      unfold is_good_array
      simp only [hidx, Std.bind_ok]
      split_ifs with hc
      · exact absurd hc hne
      · rfl
    -- positivity of the first element
    have hval0 : 0 < ((nums : List Std.I64)[0]).val := by
      have hmem : ((nums : List Std.I64)[0]).val ∈ contents nums := by
        have h1 : contents nums = (nums : List Std.I64).map (fun x => x.val) := rfl
        rw [h1]; exact List.mem_map_of_mem (List.getElem_mem (by omega))
      have := hrange _ hmem; omega
    obtain ⟨W, hW_eq, hW_pos, hW_g, hW_suffix⟩ :=
      Dev.IsGoodArray.is_good_array_loop_char nums hlen_le hpos
        ((Slice.len nums).bv.toNat - (1#usize).bv.toNat) (1#usize) ((nums : List Std.I64)[0])
        rfl hval0
    -- W.val divides every element of contents
    have hW_dvd : ∀ k : Nat, k < (contents nums).length →
        W.val ∣ nth (contents nums) k := by
      intro k hk
      rw [hnth k hk]
      have hk' : k < (nums : List Std.I64).length := by
        have h1 : (contents nums).length = (nums : List Std.I64).length := by simp [contents]
        rw [← h1]; exact hk
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        have hget0 : (List.getD (nums : List Std.I64) 0 (0#i64)) =
            (nums : List Std.I64)[0] := List.getD_eq_getElem _ _ (by omega)
        rw [hget0]
        exact hW_g
      · have h1val : (1#usize : Std.Usize).bv.toNat = 1 := rfl
        exact hW_suffix k (by rw [h1val]; omega) hk'
    -- apply GCD maximality
    have hdvd1 : W.val ∣ (1 : Int) := by
      apply hgcd.2.2
      · exact hW_pos
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hW_dvd i hi
        · exact hW_dvd j hj
    have hWval1 : W.val = 1 := Int.eq_one_of_dvd_one (le_of_lt hW_pos) hdvd1
    have hWeq : W = (1#i64 : Std.I64) := by
      apply IScalar.val_eq_imp
      rw [hWval1]; rfl
    refine ⟨true, ?_, rfl⟩
    rw [hgood, hW_eq, hWeq]
    norm_num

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
