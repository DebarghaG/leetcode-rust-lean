import Aegis.IsGoodArray.Code.Funs

/-
Proof of `spec_10` (check-if-it-is-a-good-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsGoodArray.GoodArray

open Aeneas Aeneas.Std Result ControlFlow Error
namespace Aegis.IsGoodArray

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-- One unfolding step of `loop`. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (p : α) :
    (loop body p : Result β) = body p >>= (fun r => match r with
      | cont x => loop body x
      | done x => ok x) := by
  conv_lhs => unfold loop
  rfl

/-- One unfolding step of `gcd_i64`. -/
theorem gcd_i64_step (a b : Std.I64) :
    (gcd_i64 a b : Result Std.I64) =
      if b != 0#i64 then
        (a % b : Result Std.I64) >>= (fun x => gcd_i64_loop b x)
      else ok a := by
  show gcd_i64_loop a b = _
  conv_lhs => rw [show gcd_i64_loop a b = loop _ (a, b) from rfl, loop_step]
  show gcd_i64_loop.body a b >>= _ = _
  by_cases hb : b = 0#i64
  · have hc : ¬ ((b != 0#i64) = true) := by simp [hb]
    unfold gcd_i64_loop.body
    rw [if_neg hc, bind_tc_ok]
    subst hb
    rfl
  · have hc : ((b != 0#i64) = true) := bne_iff_ne.mpr hb
    unfold gcd_i64_loop.body
    simp only [hc, if_true]
    show ((a % b : Result Std.I64) >>= fun r => ok (cont (b, r))) >>= _ = _
    rw [bind_assoc_eq]
    simp only [bind_tc_ok]
    rfl

/-- The `rem` equation when `b ≠ 0`. -/
theorem mod_eq (a b : Std.I64) (hb : ((b.val : Int) != 0) = true) :
    (a % b : Result Std.I64) = ok (⟨a.bv.srem b.bv⟩ : Std.I64) := by
  show Aeneas.Std.IScalar.rem a b = _
  unfold Aeneas.Std.IScalar.rem
  rw [if_pos hb]

/-- Value of the remainder as an integer truncated modulo. -/
theorem val_mod (a b : Std.I64) (hb : ((b.val : Int) != 0) = true) :
    (⟨a.bv.srem b.bv⟩ : Std.I64).val = a.val.tmod b.val := by
  show (a.bv.srem b.bv).toInt = a.val.tmod b.val
  rw [BitVec.toInt_srem]
  rfl

/-- A 64-bit value is zero iff its integer value is zero. -/
theorem i64_val_eq_zero_iff (b : Std.I64) :
    b.val = (0 : Int) ↔ b = 0#i64 := by
  constructor
  · intro h
    have htn : b.bv.toNat = 0 := by
      have hval : b.val = if 2 * b.bv.toNat < 2 ^ 64 then (b.bv.toNat : Int)
          else (b.bv.toNat : Int) - 2 ^ 64 := by
        show b.bv.toInt = _
        exact BitVec.toInt_eq_toNat_cond b.bv
      rw [hval] at h
      split at h <;> omega
    have hbv0 : b.bv = 0 := by
      apply BitVec.toNat_injective (n := 64)
      rw [htn]; rfl
    exact I64.bv_eq_imp_eq_iff.mpr hbv0
  · intro h
    subst h
    rfl

/-- `b ≠ 0` iff its integer value is nonzero. -/
theorem bne_iff_val (b : Std.I64) :
    (b != 0#i64) = true ↔ ((b.val : Int) != 0) = true := by
  constructor
  · intro h
    have hb : b ≠ 0#i64 := bne_iff_ne.mp (by simpa using h)
    have hbv : b.val ≠ (0 : Int) := fun hc => hb ((i64_val_eq_zero_iff b).mp hc)
    exact bne_iff_ne.mpr hbv
  · intro h
    have hbv : b.val ≠ (0 : Int) := by simpa using h
    show (b != 0#i64) = true
    apply bne_iff_ne.mpr
    intro hbeq
    exact hbv ((i64_val_eq_zero_iff b).mpr hbeq)

/-- Recursive equation for `gcd_i64` when `b ≠ 0`. -/
theorem gcd_i64_rec (a b : Std.I64) (hb : (b != 0#i64) = true) :
    (gcd_i64 a b : Result Std.I64) = gcd_i64 b (⟨a.bv.srem b.bv⟩ : Std.I64) := by
  rw [gcd_i64_step]
  rw [if_pos hb]
  have hbval : ((b.val : Int) != 0) = true := (bne_iff_val b).mp hb
  rw [mod_eq a b hbval, bind_tc_ok]

/-- Correctness of `gcd_i64`: it returns a value dividing both inputs that is a
common divisor of all common divisors, and is nonnegative on nonnegative inputs. -/
theorem gcd_i64_correct (a b : Std.I64) :
    ∃ c : Std.I64, gcd_i64 a b = ok c ∧ c.val ∣ a.val ∧ c.val ∣ b.val ∧
      (∀ e : Int, e ∣ a.val → e ∣ b.val → e ∣ c.val) ∧
      (0 ≤ a.val → 0 ≤ b.val → 0 ≤ c.val) := by
  -- strong induction on the natAbs of the second argument
  generalize hn : b.val.natAbs = n
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n IH =>
    subst hn
    by_cases hb : b = 0#i64
    · -- base case: gcd a 0 = ok a
      have hstep := gcd_i64_step a b
      rw [if_neg (by simp [hb])] at hstep
      have hbv0 : b.val = (0 : Int) := (i64_val_eq_zero_iff b).mpr hb
      refine ⟨a, ?_, dvd_refl _, ⟨0, by rw [hbv0]; ring⟩, ?_, ?_⟩
      · show gcd_i64 a b = ok a
        exact hstep
      · intro e ha _; exact ha
      · intro ha _; exact ha
    · -- recursive case
      have hbne : (b != 0#i64) = true := bne_iff_ne.mpr hb
      have hbval : ((b.val : Int) != 0) = true := (bne_iff_val b).mp hbne
      have hrec := gcd_i64_rec a b hbne
      -- c' is the srem value
      set c' : Std.I64 := (⟨a.bv.srem b.bv⟩ : Std.I64) with hc'def
      have hc'val : c'.val = a.val.tmod b.val := val_mod a b hbval
      -- measure decreases
      have hmeasure : c'.val.natAbs < b.val.natAbs := by
        rw [hc'val, Int.natAbs_tmod]
        exact Nat.mod_lt _ (by
          rw [Int.natAbs_pos]
          intro h0
          exact hb ((i64_val_eq_zero_iff b).mp (by simpa using h0)))
      -- apply IH to (b, c')
      obtain ⟨d, hd_eq, hd_a, hd_b, hd_univ, hd_pos⟩ := IH c'.val.natAbs hmeasure b c' rfl
      -- hd_a : d ∣ b.val, hd_b : d ∣ c'.val
      refine ⟨d, ?_, ?_, hd_a, ?_, ?_⟩
      · -- gcd a b = ok d
        show gcd_i64 a b = ok d
        rw [hrec, hd_eq]
      · -- d.val ∣ a.val : from d.val ∣ b and d.val ∣ tmod
        have hmod : d.val ∣ a.val.tmod b.val := by rw [← hc'val]; exact hd_b
        have hsum : b.val * (a.val.tdiv b.val) + a.val.tmod b.val = a.val :=
          Int.mul_tdiv_add_tmod a.val b.val
        have hdvd : d.val ∣ b.val * (a.val.tdiv b.val) + a.val.tmod b.val :=
          dvd_add (Dvd.dvd.mul_right hd_a _) hmod
        rwa [hsum] at hdvd
      · -- universal: e ∣ d via IH universal
        intro e ea eb
        have hmod : e ∣ a.val.tmod b.val := by
          have hsum : b.val * (a.val.tdiv b.val) + a.val.tmod b.val = a.val :=
            Int.mul_tdiv_add_tmod a.val b.val
          have he_sum : e ∣ b.val * (a.val.tdiv b.val) + a.val.tmod b.val := by
            rw [hsum]; exact ea
          have hdvd_mul : e ∣ b.val * (a.val.tdiv b.val) := Dvd.dvd.mul_right eb _
          have heq : a.val.tmod b.val =
              (b.val * (a.val.tdiv b.val) + a.val.tmod b.val)
                - b.val * (a.val.tdiv b.val) := by ring
          rw [heq]; exact dvd_sub he_sum hdvd_mul
        exact hd_univ e eb (by rw [hc'val]; exact hmod)
      · -- positivity: 0 ≤ d.val from IH positivity
        intro ha_pos hb_pos
        have hc'_pos : 0 ≤ c'.val := by
          rw [hc'val]; exact Int.tmod_nonneg b.val ha_pos
        exact hd_pos hb_pos hc'_pos

/-- Value of `index_usize` when in bounds. -/
theorem index_usize_eq_ok (nums : Slice Std.I64) (i : Std.Usize)
    (h : i.val < nums.val.length) :
    ∃ v : Std.I64, Slice.index_usize nums i = ok v ∧ v.val = (nums.val[i.val]'h).val := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq nums i, List.getElem?_eq_getElem h]
  exact ⟨_, rfl, rfl⟩

/-- One unfolding step of `is_good_array_loop`. -/
theorem is_good_array_loop_step (nums : Slice Std.I64) (g : Std.I64) (i : Std.Usize) :
    (is_good_array_loop nums g i : Result Bool) =
      is_good_array_loop.body nums g i >>= (fun r => match r with
        | cont x => is_good_array_loop nums x.1 x.2
        | done x => ok x) := by
  conv_lhs => unfold is_good_array_loop
  rw [loop_step]
  congr 1
  funext r
  match r with
  | cont x => rfl
  | done x => rfl

/-- Binding `ok (cont (g, j))` with the loop matcher restarts the loop. -/
theorem loop_bind_cont_eq (nums : Slice Std.I64) (g : Std.I64) (j : Std.Usize) :
    ((ok (cont (g, j)) : Result (ControlFlow (Std.I64 × Std.Usize) Bool)) >>=
        (fun r => match r with
          | cont x => is_good_array_loop nums x.1 x.2
          | done x => ok x)) = is_good_array_loop nums g j := by
  rw [bind_tc_ok]

/-- Value of `i + 1#usize` in the Result monad, when there is no overflow. -/
theorem uscalar_add_one_eq (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result (UScalar UScalarTy.Usize)) =
      ok (⟨i.val + 1, h⟩ : UScalar UScalarTy.Usize) := by
  unfold Std.Usize
  simp only [HAdd.hAdd, Add.add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt,
    UScalar.check_bounds, Result.ofOption]
  rw [dif_pos (by rw [decide_eq_true_eq]; exact h)]
  rfl

/-- The continuation block after computing the next index reduces to a fresh
loop iteration at index `i + 1`. -/
theorem cont_restart (nums : Slice Std.I64) (c : Std.I64) (i : Std.Usize)
    (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ((do let i3 ← i + 1#usize; ok (cont (c, i3)) :
        Result (ControlFlow (Std.I64 × Std.Usize) Bool)) >>=
        (fun r => match r with
          | cont x => is_good_array_loop nums x.1 x.2
          | done x => ok x)) = is_good_array_loop nums c (⟨i.val + 1, h⟩ : Std.Usize) := by
  rw [uscalar_add_one_eq i h]
  calc ((ok (⟨i.val + 1, h⟩ : Std.Usize) : Result (UScalar UScalarTy.Usize)) >>=
          fun i3 => ok (cont (c, i3))) >>=
          (fun r => match r with
            | cont x => is_good_array_loop nums x.1 x.2
            | done x => ok x)
      = (ok (⟨i.val + 1, h⟩ : Std.Usize) : Result (UScalar UScalarTy.Usize)) >>=
          (fun i3 => ok (cont (c, i3)) >>=
            (fun r => match r with
              | cont x => is_good_array_loop nums x.1 x.2
              | done x => ok x)) := bind_assoc_eq _ _ _
    _ = ok (cont (c, (⟨i.val + 1, h⟩ : Std.Usize))) >>=
            (fun r => match r with
              | cont x => is_good_array_loop nums x.1 x.2
              | done x => ok x) := by rw [bind_tc_ok]
    _ = is_good_array_loop nums c (⟨i.val + 1, h⟩ : Std.Usize) :=
          loop_bind_cont_eq nums c _

/-- BACKWARD direction: if a divisor `d > 1` divides the running gcd `g` and all
elements of `nums`, and `g` is positive, then the loop returns `false`. -/
theorem is_good_array_loop_false_of_dvd (nums : Slice Std.I64) (d : Std.I64)
    (hd1 : 1 < d.val)
    (hdall : ∀ (k : Nat) (h : k < nums.val.length), d.val ∣ (nums.val[k]'h).val)
    (hnn : ∀ (k : Nat) (h : k < nums.val.length), (0 : Int) ≤ (nums.val[k]'h).val)
    (hlen_le : nums.val.length < 2 ^ UScalarTy.Usize.numBits) :
    ∀ (g : Std.I64) (i : Std.Usize), 0 < g.val → d.val ∣ g.val →
      is_good_array_loop nums g i = ok false := by
  -- strong induction on the measure (len - i).val
  -- the property, parametrized by the measure n = (len - i).val
  suffices H : ∀ n : Nat, ∀ (g : Std.I64) (i : Std.Usize),
      nums.val.length - i.val = n → 0 < g.val → d.val ∣ g.val →
        is_good_array_loop nums g i = ok false by
    intro g i hgpos hdg
    exact H _ g i rfl hgpos hdg
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro g i hn hgpos hdg
    by_cases hlt : i < Slice.len nums
    · -- step case: i < len, process one element
      rw [is_good_array_loop_step]
      -- unfold the body; since i < len, the if takes the true branch
      have hbody : (is_good_array_loop.body nums g i :
            Result (ControlFlow (Std.I64 × Std.Usize) Bool)) =
          (Slice.index_usize nums i >>= fun i2 =>
            gcd_i64 g i2 >>= fun g1 =>
              if g1 = 1#i64 then ok (done true)
              else (i + 1#usize) >>= fun i3 => ok (cont (g1, i3))) := by
        unfold is_good_array_loop.body
        simp only [hlt, if_true]
        rfl
      rw [hbody]
      -- in bounds
      have hin : i.val < nums.val.length := by
        have : i.val < (Slice.len nums).val := hlt
        simpa using this
      -- get the index value
      obtain ⟨i2, hi2_eq, hi2_val⟩ := index_usize_eq_ok nums i hin
      rw [hi2_eq]
      simp only [bind_tc_ok]
      -- now: gcd_i64 g i2 >>= fun g1 => if g1 = 1 then ... else continue
      obtain ⟨c, hc_eq, hc_g, hc_i2, hc_univ, hc_pos⟩ := gcd_i64_correct g i2
      -- value of i2 is nums.val[i.val].val
      have hi2_dvd : d.val ∣ i2.val := by
        rw [hi2_val]; exact hdall i.val hin
      -- d.val ∣ c.val
      have hdc : d.val ∣ c.val := by
        apply hc_univ d.val hdg hi2_dvd
      -- c.val ≠ 1
      have hc_ne1 : c ≠ 1#i64 := by
        intro heq
        have hd1c : d.val ∣ c.val := hdc
        rw [heq] at hd1c
        have h1 : d.val ≤ (1#i64).val := Int.le_of_dvd (by norm_num) hd1c
        have hval : (1#i64).val = 1 := rfl
        omega
      -- positivity of c (values are Int)
      have hc_pos' : 0 < c.val := by
        have hi2_nonneg : (0:Int) ≤ i2.val := by
          rw [hi2_val]; exact hnn i.val hin
        have h0 : (0:Int) ≤ c.val := hc_pos hgpos.le hi2_nonneg
        rcases lt_or_eq_of_le h0 with h | h
        · exact h
        · -- c.val = 0 ⟹ 0 ∣ g.val ⟹ g.val = 0, contradicting hgpos
          have hdvd0 : (0:Int) ∣ g.val := by
            have : c.val ∣ g.val := hc_g
            rwa [← h] at this
          have hg0 : g.val = 0 := zero_dvd_iff.mp hdvd0
          omega
      -- compute gcd step
      rw [hc_eq]
      simp only [bind_tc_ok]
      -- if c = 1 then ok done true, else continue
      rw [if_neg (by simpa using hc_ne1)]
      -- no overflow: i.val + 1 < 2^numBits
      have hoverflow : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        omega
      -- the continuation block reduces to a fresh loop at index i+1
      refine (cont_restart nums c i hoverflow).trans ?_
      -- apply the induction hypothesis at the new index
      have hWval : (⟨i.val + 1, hoverflow⟩ : Std.Usize).val = i.val + 1 := rfl
      have hmeasure : nums.val.length - (⟨i.val + 1, hoverflow⟩ : Std.Usize).val < n := by
        rw [hWval]; omega
      exact IH (nums.val.length - (⟨i.val + 1, hoverflow⟩ : Std.Usize).val)
        hmeasure c ⟨i.val + 1, hoverflow⟩ rfl hc_pos' hdc
    · -- base case: i ≥ len, result is done (g = 1)
      rw [is_good_array_loop_step]
      have hbody : (is_good_array_loop.body nums g i :
            Result (ControlFlow (Std.I64 × Std.Usize) Bool)) =
          (ok (done (g = 1#i64)) :
            Result (ControlFlow (Std.I64 × Std.Usize) Bool)) := by
        unfold is_good_array_loop.body
        simp only [hlt, Bool.false_eq_true, if_false]
      rw [hbody]
      simp only [bind_tc_ok]
      -- goal: ok (decide (g = 1#i64)) = ok false, i.e. g ≠ 1#i64
      have hg1 : g.val ≠ 1 := by
        intro hval
        -- d.val ∣ g.val, 1 < d.val, g.val > 0 ⟹ g.val ≥ d.val > 1
        have hle : d.val ≤ g.val := Int.le_of_dvd (by omega) hdg
        omega
      have hne : g ≠ 1#i64 := by
        intro heq
        apply hg1
        rw [heq]; rfl
      congr 1
      rw [decide_eq_false_iff_not]
      exact hne

/-- FORWARD direction: if the loop returns `false` starting from a positive
running gcd `g`, then there is a divisor `d > 1` of `g` and of every element
processed by the loop (those at indices `k` with `i ≤ k < len`). -/
theorem is_good_array_loop_false_gives_dvd (nums : Slice Std.I64)
    (hlen_le : nums.val.length < 2 ^ UScalarTy.Usize.numBits)
    (hnn : ∀ (k : Nat) (h : k < nums.val.length), (0 : Int) ≤ (nums.val[k]'h).val) :
    ∀ (g : Std.I64) (i : Std.Usize), 0 < g.val →
      is_good_array_loop nums g i = ok false →
      ∃ d : Std.I64, 1 < d.val ∧ d.val ∣ g.val ∧
        ∀ (k : Nat) (hk : i.val ≤ k ∧ k < nums.val.length), d.val ∣ (nums.val[k]'hk.2).val := by
  intro g i
  generalize hn : (nums.val.length - i.val) = nn
  induction nn using Nat.strong_induction_on generalizing g i with
  | _ nn IH =>
    subst hn
    intro hgpos hloop
    by_cases hlt : i < Slice.len nums
    · -- step case
      rw [is_good_array_loop_step] at hloop
      have hbody : (is_good_array_loop.body nums g i :
            Result (ControlFlow (Std.I64 × Std.Usize) Bool)) =
          (Slice.index_usize nums i >>= fun i2 =>
            gcd_i64 g i2 >>= fun g1 =>
              if g1 = 1#i64 then ok (done true)
              else (i + 1#usize) >>= fun i3 => ok (cont (g1, i3))) := by
        unfold is_good_array_loop.body
        simp only [hlt, if_true]
        rfl
      rw [hbody] at hloop
      have hin : i.val < nums.val.length := by
        have : i.val < (Slice.len nums).val := hlt
        simpa using this
      obtain ⟨i2, hi2_eq, hi2_val⟩ := index_usize_eq_ok nums i hin
      rw [hi2_eq] at hloop
      simp only [bind_tc_ok] at hloop
      obtain ⟨c, hc_eq, hc_g, hc_i2, hc_univ, hc_pos⟩ := gcd_i64_correct g i2
      -- value of i2 is nums.val[i.val].val
      -- c.val ≠ 1 (else result would be ok true)
      have hc_ne1 : c ≠ 1#i64 := by
        intro heq
        have hloop' := hloop
        rw [hc_eq] at hloop'
        simp only [bind_tc_ok, if_pos (show c = 1#i64 from heq)] at hloop'
        exact absurd hloop' (by simp)
      -- recurse: the continuation gives loop nums c (i+1) = ok false
      have hoverflow : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        omega
      have hcont : is_good_array_loop nums c (⟨i.val + 1, hoverflow⟩ : Std.Usize) = ok false := by
        rw [hc_eq] at hloop
        simp only [bind_tc_ok] at hloop
        rw [if_neg (by simpa using hc_ne1)] at hloop
        exact (cont_restart nums c i hoverflow).symm.trans hloop
      -- positivity of c
      have hc_pos' : 0 < c.val := by
        have hi2_nonneg : (0:Int) ≤ i2.val := by
          rw [hi2_val]; exact hnn i.val hin
        have h0 : (0:Int) ≤ c.val := hc_pos hgpos.le hi2_nonneg
        rcases lt_or_eq_of_le h0 with h | h
        · exact h
        · have hdvd0 : (0:Int) ∣ g.val := by rwa [← h] at hc_g
          have hg0 : g.val = 0 := zero_dvd_iff.mp hdvd0
          omega
      -- measure decreases
      have hmeasure : nums.val.length - (⟨i.val + 1, hoverflow⟩ : Std.Usize).val
          < nums.val.length - i.val := by
        have : (⟨i.val + 1, hoverflow⟩ : Std.Usize).val = i.val + 1 := rfl
        rw [this]; omega
      -- apply IH
      obtain ⟨d, hd1, hd_c, hd_rest⟩ :=
        IH (nums.val.length - (⟨i.val + 1, hoverflow⟩ : Std.Usize).val) hmeasure
          c ⟨i.val + 1, hoverflow⟩ rfl hc_pos' hcont
      refine ⟨d, hd1, ?_, ?_⟩
      · -- d.val ∣ g.val : d ∣ c ∣ g
        exact (hd_c.trans hc_g)
      · -- d.val ∣ nums.val[k] for i ≤ k < len
        intro k hk
        rcases eq_or_lt_of_le hk.1 with hki | hki
        · -- k = i : use d ∣ c ∣ i2 = nums[i]
          subst hki
          have hdc : d.val ∣ i2.val := hd_c.trans hc_i2
          rw [← hi2_val]; exact hdc
        · -- k > i : use IH rest, with measure condition
          exact hd_rest k ⟨hki, hk.2⟩
    · -- base case: i ≥ len.  No elements are processed, so the range condition
      -- is vacuous; we take `d = g`, which has value > 1.
      -- First, g ≠ 1#i64, else the loop would return ok true.
      have hg_ne : g ≠ 1#i64 := by
        intro heq
        rw [is_good_array_loop_step] at hloop
        have hbody : (is_good_array_loop.body nums g i :
              Result (ControlFlow (Std.I64 × Std.Usize) Bool)) =
            (ok (done (g = 1#i64)) :
              Result (ControlFlow (Std.I64 × Std.Usize) Bool)) := by
          unfold is_good_array_loop.body
          simp only [hlt, Bool.false_eq_true, if_false]
        rw [hbody] at hloop
        simp only [bind_tc_ok] at hloop
        rw [heq] at hloop
        simp only [decide_true] at hloop
        exact absurd hloop (by simp)
      -- hence g.val > 1
      have hg_gt : 1 < g.val := by
        have hne1 : g.val ≠ 1 := by
          intro hv
          apply hg_ne
          -- g.val = 1 > 0, so g.bv.toNat = 1 = (1#i64).bv.toNat
          have hval_g : g.val = if 2 * g.bv.toNat < 2 ^ 64 then (g.bv.toNat : Int)
              else (g.bv.toNat : Int) - 2 ^ 64 := by
            show g.bv.toInt = _
            exact BitVec.toInt_eq_toNat_cond g.bv
          have hval_one : (1#i64).val = if 2 * (1#i64 : Std.I64).bv.toNat < 2 ^ 64 then
              ((1#i64 : Std.I64).bv.toNat : Int)
              else ((1#i64 : Std.I64).bv.toNat : Int) - 2 ^ 64 := by
            show (1#i64 : Std.I64).bv.toInt = _
            exact BitVec.toInt_eq_toNat_cond (1#i64 : Std.I64).bv
          have htn_g : g.bv.toNat = 1 := by
            rw [hval_g] at hv
            split at hv
            · omega
            · exfalso; omega
          have htn_one : (1#i64 : Std.I64).bv.toNat = 1 := by decide
          have heqbv : g.bv.toNat = (1#i64 : Std.I64).bv.toNat := by rw [htn_g, htn_one]
          have hgbv : g.bv = (1#i64 : Std.I64).bv := BitVec.toNat_injective heqbv
          exact I64.bv_eq_imp_eq_iff.mpr hgbv
        omega
      refine ⟨g, hg_gt, dvd_refl _, ?_⟩
      -- range condition is vacuous: no k with i ≤ k < len
      have hge : nums.val.length ≤ i.val := by
        have : ¬ (i.val < (Slice.len nums).val) := fun hc => hlt hc
        simpa using this
      intro k hk
      omega

/-- The platform word size gives a huge address space: any array of length at
most `100000` is well within bounds. -/
theorem length_lt_two_pow_numBits (n : Nat) (hn : n ≤ 100000) :
    n < 2 ^ UScalarTy.Usize.numBits := by
  have hb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  have h32 : (32 : Nat) ≤ System.Platform.numBits := System.Platform.le_numBits
  rw [hb]
  calc n ≤ 100000 := hn
    _ < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32

end Aegis.IsGoodArray

end -- Aegis.IsGoodArray.GoodArray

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
    intro r hr hrfalse
    -- bridge: nth (contents _) k = value of element, for k < length
    have hbridge_nums : ∀ (k : Nat) (h : k < nums.val.length),
        nth (contents nums) k = (nums.val[k]'h).val := by
      intro k h
      have hm' : k < (List.map (fun x : Std.I64 => (x : Int)) nums.val).length := by
        simpa using h
      show (List.map (fun x : Std.I64 => (x : Int)) nums.val).getD k 0 = _
      rw [List.getD_eq_getElem _ _ hm', List.getElem_map]
    -- every element of nums is ≥ 1
    have hpos_nums : ∀ (k : Nat) (h : k < nums.val.length), (1 : Int) ≤ (nums.val[k]'h).val := by
      intro k h
      have hb := hbridge_nums k h
      have hr := hrange (nth (contents nums) k) (by
        have hmem : nums.val[k]'h ∈ nums.val := List.getElem_mem _
        have heq : nth (contents nums) k = (nums.val[k]'h).val := hbridge_nums k h
        rw [heq]
        exact List.mem_map_of_mem hmem)
      rw [hb] at hr
      omega
    -- length facts
    have hlen_nums : nums.val.length = (Slice.len nums).val := rfl
    have hlen_pos : 1 ≤ nums.val.length := by
      have : (contents nums).length = nums.val.length := by unfold contents; simp
      omega
    -- the outer `let i := Slice.len nums; if i = 0 ...` : since len ≠ 0
    have hne : (Slice.len nums) ≠ (0#usize) := by
      intro hc
      have : (Slice.len nums).val = 0 := by rw [hc]; rfl
      omega
    have hexpand : is_good_array nums =
        (if (Slice.len nums) = (0#usize) then (ok false : Result Bool) else
          (Slice.index_usize nums (0#usize) >>= fun g =>
            Aegis.IsGoodArray.is_good_array_loop nums g (1#usize))) := rfl
    rw [hexpand, if_neg hne] at hr
    -- index 0 is in bounds
    have h0bound : (0#usize).val < nums.val.length := by
      show (0 : Nat) < nums.val.length; omega
    obtain ⟨g0, hg0_eq, hg0_val⟩ := Aegis.IsGoodArray.index_usize_eq_ok nums (0#usize) h0bound
    rw [hg0_eq] at hr
    simp only [bind_tc_ok] at hr
    -- hr : is_good_array_loop nums g0 1#usize = ok false
    -- g0.val = nums[0].val
    have hg0val : g0.val = (nums.val[0]'hlen_pos).val := hg0_val
    -- g0 positive
    have hg0_pos : 0 < g0.val := by
      rw [hg0val]; have := hpos_nums 0 hlen_pos; omega
    -- length bound
    have hlen_le : nums.val.length < 2 ^ UScalarTy.Usize.numBits := by
      apply Aegis.IsGoodArray.length_lt_two_pow_numBits
      have : (contents nums).length = nums.val.length := by unfold contents; simp
      omega
    rw [hrfalse] at hr
    -- FORWARD
    have hnn_nums' : ∀ (k : Nat) (h : k < nums.val.length), (0 : Int) ≤ (nums.val[k]'h).val := by
      intro k h; have := hpos_nums k h; omega
    obtain ⟨d, hd1, hd_g0, hd_range⟩ :=
      Aegis.IsGoodArray.is_good_array_loop_false_gives_dvd nums hlen_le hnn_nums' g0 (1#usize)
        hg0_pos hr
    -- i.val of 1#usize is 1
    have h1val : (1#usize).val = 1 := rfl
    -- d divides every element of nums
    have hd_all : ∀ (k : Nat) (h : k < nums.val.length), d.val ∣ (nums.val[k]'h).val := by
      intro k h
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · -- k = 0 : d ∣ g0.val = nums[0].val
        subst hk0
        have : d.val ∣ g0.val := hd_g0
        rwa [hg0val] at this
      · -- k ≥ 1 : use hd_range with i = 1#usize, i.val = 1 ≤ k
        have hk : (1#usize).val ≤ k ∧ k < nums.val.length := by
          rw [h1val]; exact ⟨hkpos, h⟩
        exact hd_range k hk
    -- idx a ≥ a for a < m (strict monotonicity)
    have hidx_ge : ∀ a, a < m → a ≤ idx a := by
      intro a
      induction a with
      | zero => intro _; exact Nat.zero_le _
      | succ n IH =>
        intro hn
        have hn' : n < m := Nat.lt_of_succ_lt hn
        have hstep := hidx_mono n (n + 1) hn' hn (by omega)
        have := IH hn'
        omega
    have hm_le : m ≤ nums.val.length := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · omega
      · have hlast : m - 1 < m := by omega
        have := hidx_ge (m - 1) hlast
        have hb := hidx_bound (m - 1) hlast
        have : (contents nums).length = nums.val.length := by unfold contents; simp
        omega
    -- xs bridge facts
    have hlen_xs : xs.val.length = m := by
      have hcx : (contents xs).length = xs.val.length := by unfold contents; simp
      rw [← hcx, hxs_len]
    have hcn : (contents nums).length = nums.val.length := by unfold contents; simp
    have hbridge_xs : ∀ (k : Nat) (h : k < xs.val.length),
        nth (contents xs) k = (xs.val[k]'h).val := by
      intro k h
      have hm' : k < (List.map (fun x : Std.I64 => (x : Int)) xs.val).length := by
        simpa [hlen_xs] using h
      show (List.map (fun x : Std.I64 => (x : Int)) xs.val).getD k 0 = _
      rw [List.getD_eq_getElem _ _ hm', List.getElem_map]
    -- xs element value equals nums at idx
    have hxs_val : ∀ (a : Nat) (ha : a < m), (xs.val[a]'(by rw [hlen_xs]; exact ha)).val
        = (nums.val[idx a]'(by rw [← hcn]; exact hidx_bound a ha)).val := by
      intro a ha
      have hb := hbridge_xs a (by rw [hlen_xs]; exact ha)
      have hb2 := hbridge_nums (idx a) (by rw [← hcn]; exact hidx_bound a ha)
      have := hxs a ha
      rw [hb, hb2] at this
      exact this
    -- every element of xs is ≥ 1
    have hpos_xs : ∀ (k : Nat) (h : k < xs.val.length), (1 : Int) ≤ (xs.val[k]'h).val := by
      intro k h
      have hk : k < m := by rw [← hlen_xs]; exact h
      have hval := hxs_val k hk
      have hidx := hpos_nums (idx k) (by rw [← hcn]; exact hidx_bound k hk)
      rw [hval]; exact hidx
    -- d divides every element of xs
    have hd_all_xs : ∀ (k : Nat) (h : k < xs.val.length), d.val ∣ (xs.val[k]'h).val := by
      intro k h
      have hk : k < m := by rw [← hlen_xs]; exact h
      have hval := hxs_val k hk
      rw [hval]
      exact hd_all (idx k) (by rw [← hcn]; exact hidx_bound k hk)
    -- length bound for xs
    have hlen_le_xs : xs.val.length < 2 ^ UScalarTy.Usize.numBits := by
      apply Aegis.IsGoodArray.length_lt_two_pow_numBits
      have hnm : nums.val.length ≤ 100000 := by rw [← hcn]; exact hlen_max
      omega
    -- xs positive nonneg
    have hnn_xs' : ∀ (k : Nat) (h : k < xs.val.length), (0 : Int) ≤ (xs.val[k]'h).val := by
      intro k h; have := hpos_xs k h; omega
    -- apply BACKWARD to xs
    refine ⟨false, ?_, rfl⟩
    -- index 0 of xs in bounds
    have h0bound_xs : (0#usize).val < xs.val.length := by
      show (0 : Nat) < xs.val.length; rw [hlen_xs]; omega
    obtain ⟨g0x, hg0x_eq, hg0x_val⟩ :=
      Aegis.IsGoodArray.index_usize_eq_ok xs (0#usize) h0bound_xs
    have hg0xval : g0x.val = (xs.val[0]'h0bound_xs).val := hg0x_val
    have hg0x_pos : 0 < g0x.val := by
      rw [hg0xval]; have := hpos_xs 0 h0bound_xs; omega
    have hd_g0x : d.val ∣ g0x.val := by
      rw [hg0xval]; exact hd_all_xs 0 h0bound_xs
    -- reduce `is_good_array xs` to the loop form
    have hne_xs : (Slice.len xs) ≠ (0#usize) := by
      intro hc
      have h1 : (Slice.len xs).val = 0 := by rw [hc]; rfl
      have h2 : xs.val.length = 0 := h1
      omega
    have hexpand_xs : is_good_array xs =
        (if (Slice.len xs) = (0#usize) then (ok false : Result Bool) else
          (Slice.index_usize xs (0#usize) >>= fun g =>
            Aegis.IsGoodArray.is_good_array_loop xs g (1#usize))) := rfl
    rw [hexpand_xs, if_neg hne_xs, hg0x_eq]
    simp only [bind_tc_ok]
    exact Aegis.IsGoodArray.is_good_array_loop_false_of_dvd xs d hd1 hd_all_xs hnn_xs'
      hlen_le_xs g0x (1#usize) hg0x_pos hd_g0x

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
