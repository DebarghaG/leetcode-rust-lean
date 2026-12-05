import Aegis.IsArmstrong.Code.Funs

/-
Proof of `spec_6` (armstrong-number).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsArmstrong.Armstrong

open Aeneas Aeneas.Std Result ControlFlow

namespace Dev

/-! ## Step lemmas -/

theorem loop0_step (digits temp : I64) :
    Aegis.IsArmstrong.is_armstrong_loop0 digits temp =
      (do
        let r ← Aegis.IsArmstrong.is_armstrong_loop0.body digits temp
        match r with
          | ControlFlow.cont x => Aegis.IsArmstrong.is_armstrong_loop0 x.1 x.2
          | ControlFlow.done x => ok x) := by
  conv_lhs => unfold Aegis.IsArmstrong.is_armstrong_loop0 loop
  simp only []
  congr 1
  funext r
  match r with
  | ControlFlow.cont x => rfl
  | ControlFlow.done x => rfl

theorem loop12_step (digits digit power i : I64) :
    Aegis.IsArmstrong.is_armstrong_loop1_loop0 digits digit power i =
      (do
        let r ← Aegis.IsArmstrong.is_armstrong_loop1_loop0.body digits digit power i
        match r with
          | ControlFlow.cont x => Aegis.IsArmstrong.is_armstrong_loop1_loop0 digits digit x.1 x.2
          | ControlFlow.done x => ok x) := by
  conv_lhs => unfold Aegis.IsArmstrong.is_armstrong_loop1_loop0 loop
  simp only []
  congr 1
  funext r
  match r with
  | ControlFlow.cont x => rfl
  | ControlFlow.done x => rfl

/-! ## TryMk helper -/

/-- `tryMk` returns `ok` when the value is in bounds. -/
theorem tryMk_eq_ok (ty : IScalarTy) (x : ℤ)
    (h : -2 ^ (ty.numBits - 1) ≤ x ∧ x < 2 ^ (ty.numBits - 1)) :
    Aeneas.Std.IScalar.tryMk ty x = ok (Aeneas.Std.IScalar.ofIntCore x h) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos (by unfold Aeneas.Std.IScalar.check_bounds; rw [decide_eq_true_eq]; exact h)]
  rfl

/-! ## Operation value lemmas -/

-- I64 has numBits = 64
theorem i64_numBits : (IScalarTy.I64 : IScalarTy).numBits = 64 := rfl

theorem i64_bounds (x : ℤ) (h0 : 0 ≤ x) (h1 : x < 2 ^ 63) :
    -2 ^ ((IScalarTy.I64 : IScalarTy).numBits - 1) ≤ x ∧ x < 2 ^ ((IScalarTy.I64 : IScalarTy).numBits - 1) := by
  rw [i64_numBits]; norm_num; exact ⟨by linarith, by linarith⟩

/-- Value of scalar addition `x + y` when the sum is in range. -/
theorem add_eq_ok (x y : I64) (h0 : 0 ≤ x.val + y.val) (h1 : x.val + y.val < 2 ^ 63) :
    x + y = ok (Aeneas.Std.IScalar.ofIntCore (x.val + y.val) (i64_bounds _ h0 h1)) := by
  show Aeneas.Std.IScalar.tryMk _ (x.val + y.val) = _
  exact tryMk_eq_ok _ _ (i64_bounds _ h0 h1)

/-- Value of scalar multiplication `x * y` when in range. -/
theorem mul_eq_ok (x y : I64) (h0 : 0 ≤ x.val * y.val) (h1 : x.val * y.val < 2 ^ 63) :
    x * y = ok (Aeneas.Std.IScalar.ofIntCore (x.val * y.val) (i64_bounds _ h0 h1)) := by
  show Aeneas.Std.IScalar.tryMk _ (x.val * y.val) = _
  exact tryMk_eq_ok _ _ (i64_bounds _ h0 h1)

/-- Value of scalar multiplication `x * y` as a Result, and its `.val`. -/
theorem mul_eq_ok_val (x y : I64) (h0 : 0 ≤ x.val * y.val) (h1 : x.val * y.val < 2 ^ 63) :
    ∃ w : I64, x * y = ok w ∧ w.val = x.val * y.val := by
  refine ⟨_, mul_eq_ok x y h0 h1, ?_⟩
  rw [Aeneas.Std.IScalar.ofInt_val_eq]

/-- Value of scalar subtraction `x - y` when in range. -/
theorem sub_eq_ok (x y : I64) (h0 : 0 ≤ x.val - y.val) (h1 : x.val - y.val < 2 ^ 63) :
    x - y = ok (Aeneas.Std.IScalar.ofIntCore (x.val - y.val) (i64_bounds _ h0 h1)) := by
  show Aeneas.Std.IScalar.tryMk _ (x.val - y.val) = _
  exact tryMk_eq_ok _ _ (i64_bounds _ h0 h1)

/-- Value of scalar division by `10` when the dividend is nonnegative. -/
theorem div10_eq_ok (x : I64) (h0 : 0 ≤ x.val) (h1 : x.val < 2 ^ 63) :
    x / 10#i64 = ok (Aeneas.Std.IScalar.ofIntCore (x.val / 10)
      (by rw [i64_numBits]; norm_num; refine ⟨by omega, by omega⟩)) := by
  show Aeneas.Std.IScalar.div _ _ = _
  unfold Aeneas.Std.IScalar.div
  rw [if_pos (by decide), if_pos (by
    intro hcon
    simp only [Bool.and_eq_true] at hcon
    have h2 := hcon.2
    revert h2
    decide)]
  -- now goal: ok (x.bv.sdiv (10#i64).bv#iscalar) = ok (ofIntCore (x.val/10) _)
  rw [ok.injEq]
  apply IScalar.val_eq_imp
  rw [Aeneas.Std.IScalar.ofInt_val_eq]
  have hsd := BitVec.toInt_sdiv_of_ne_or_ne (w := 64) x.bv (10#i64).bv (Or.inr (by decide))
  have e1 : x.bv.toInt = x.val := rfl
  have e2 : (10#i64 : I64).bv.toInt = 10 := rfl
  rw [e1, e2] at hsd
  show (x.bv.sdiv (10#i64).bv).toInt = x.val / 10
  rw [hsd, Int.tdiv_eq_ediv_of_nonneg h0]

/-- Value of scalar remainder by `10` when the dividend is nonnegative. -/
theorem mod10_eq_ok (x : I64) (h0 : 0 ≤ x.val) (h1 : x.val < 2 ^ 63) :
    x % 10#i64 = ok (Aeneas.Std.IScalar.ofIntCore (x.val % 10)
      (by rw [i64_numBits]; norm_num; refine ⟨by omega, by omega⟩)) := by
  show Aeneas.Std.IScalar.rem _ _ = _
  unfold Aeneas.Std.IScalar.rem
  rw [if_pos (by decide)]
  rw [ok.injEq]
  apply IScalar.val_eq_imp
  rw [Aeneas.Std.IScalar.ofInt_val_eq]
  have hsr := BitVec.toInt_srem x.bv (10#i64).bv
  have e1 : x.bv.toInt = x.val := rfl
  have e2 : (10#i64 : I64).bv.toInt = 10 := rfl
  rw [e1, e2] at hsr
  show (x.bv.srem (10#i64).bv).toInt = x.val % 10
  rw [hsr, Int.tmod_eq_emod_of_nonneg h0]

/-- Value of `x + 1#i64` as a Result, and its `.val`, when `x` is nonneg and small. -/
theorem add_one_eq_ok (x : I64) (h0 : 0 ≤ x.val) (h1 : x.val + 1 < 2 ^ 63) :
    x + 1#i64 = ok (Aeneas.Std.IScalar.ofIntCore (x.val + 1)
      (i64_bounds _ (by linarith) h1)) := by
  have hv1 : (1#i64 : I64).val = 1 := rfl
  have := add_eq_ok x (1#i64) (by rw [hv1]; linarith) (by rw [hv1]; linarith)
  simpa [hv1] using this

theorem add_one_eq_ok_val (x : I64) (h0 : 0 ≤ x.val) (h1 : x.val + 1 < 2 ^ 63) :
    ∃ w : I64, x + 1#i64 = ok w ∧ w.val = x.val + 1 := by
  refine ⟨_, add_one_eq_ok x h0 h1, ?_⟩
  rw [Aeneas.Std.IScalar.ofInt_val_eq]

theorem add_eq_ok_val (x y : I64) (h0 : 0 ≤ x.val + y.val) (h1 : x.val + y.val < 2 ^ 63) :
    ∃ w : I64, x + y = ok w ∧ w.val = x.val + y.val := by
  refine ⟨_, add_eq_ok x y h0 h1, ?_⟩
  rw [Aeneas.Std.IScalar.ofInt_val_eq]

theorem div10_eq_ok_val (x : I64) (h0 : 0 ≤ x.val) (h1 : x.val < 2 ^ 63) :
    ∃ w : I64, x / 10#i64 = ok w ∧ w.val = x.val / 10 := by
  refine ⟨_, div10_eq_ok x h0 h1, ?_⟩
  rw [Aeneas.Std.IScalar.ofInt_val_eq]

theorem mod10_eq_ok_val (x : I64) (h0 : 0 ≤ x.val) (h1 : x.val < 2 ^ 63) :
    ∃ w : I64, x % 10#i64 = ok w ∧ w.val = x.val % 10 := by
  refine ⟨_, mod10_eq_ok x h0 h1, ?_⟩
  rw [Aeneas.Std.IScalar.ofInt_val_eq]

/-! ## Loop value lemmas -/

/-- Body of loop0 in the positive branch, exposing the resulting values. -/
theorem loop0_body_pos (digits temp : I64) (h : (0#i64) < temp)
    (hd0 : 0 ≤ digits.val) (hd1 : digits.val + 1 < 2 ^ 63) :
    ∃ a b : I64, Aegis.IsArmstrong.is_armstrong_loop0.body digits temp =
      ok (cont (a, b)) ∧ a.val = digits.val + 1 ∧ b.val = temp.val / 10 := by
  have ht0 : 0 ≤ temp.val := by
    have hv0 : (0#i64 : I64).val = 0 := rfl
    have hlt : (0#i64 : I64).val < temp.val := h
    omega
  have ht1 : temp.val < 2 ^ 63 := by
    have h := BitVec.toInt_lt (w := 64) (x := temp.bv)
    show temp.bv.toInt < 2 ^ 63
    simpa using h
  obtain ⟨a, ha, hav⟩ := add_one_eq_ok_val digits hd0 hd1
  obtain ⟨b, hb, hbv⟩ := div10_eq_ok_val temp ht0 ht1
  refine ⟨a, b, ?_, hav, hbv⟩
  unfold Aegis.IsArmstrong.is_armstrong_loop0.body
  rw [if_pos h, ha, bind_ok, hb, bind_ok]

/-- Body of loop0 in the negative branch (temp ≤ 0). -/
theorem loop0_body_neg (digits temp : I64) (h : ¬ (0#i64) < temp) :
    Aegis.IsArmstrong.is_armstrong_loop0.body digits temp = ok (done digits) := by
  unfold Aegis.IsArmstrong.is_armstrong_loop0.body
  rw [if_neg h]

/-- `loop0` counts decimal digits: starting from a nonnegative `digits`, the result has value
    `digits.val + (number of digits of temp)`. Proved by strong induction on `temp.val.toNat`. -/
theorem loop0_val (N : Nat) :
    ∀ digits temp : I64, 0 ≤ digits.val → digits.val + Nat.log 10 temp.val.toNat + 1 < 2 ^ 63 →
      temp.val.toNat = N →
      ∃ w : I64, Aegis.IsArmstrong.is_armstrong_loop0 digits temp = ok w ∧
        w.val = digits.val + (if temp.val.toNat = 0 then 0 else Nat.log 10 temp.val.toNat + 1) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro digits temp hd0 hd1 hN
    rcases Nat.eq_zero_or_pos N with hN0 | hN0
    · -- temp.val.toNat = 0, so temp ≤ 0: negative branch
      have htemp : ¬ (0#i64) < temp := by
        have hv0 : (0#i64 : I64).val = 0 := rfl
        intro hc
        have : (0#i64 : I64).val < temp.val := hc
        omega
      refine ⟨digits, ?_, ?_⟩
      · rw [loop0_step]
        have hbody := loop0_body_neg digits temp htemp
        rw [hbody, bind_ok]
      · have hz : temp.val.toNat = 0 := by omega
        rw [hz]; simp
    · -- temp.val.toNat > 0: positive branch, one iteration
      have hpos : (0#i64) < temp := by
        have hv0 : (0#i64 : I64).val = 0 := rfl
        by_contra hle
        push_neg at hle
        have hle2 : temp.val ≤ (0#i64 : I64).val := hle
        have hz : temp.val.toNat = 0 := by omega
        omega
      -- bounds for recursive call
      have hd1' : digits.val + 1 < 2 ^ 63 := by
        have hpow : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
        rw [hpow] at hd1 ⊢; omega
      have ht0 : 0 ≤ temp.val := by
        have hv0 : (0#i64 : I64).val = 0 := rfl
        have : (0#i64 : I64).val < temp.val := hpos
        omega
      have ht1 : temp.val < 2 ^ 63 := by
        have h := BitVec.toInt_lt (w := 64) (x := temp.bv)
        show temp.bv.toInt < 2 ^ 63
        simpa using h
      obtain ⟨a, b, hbod, ha, hb⟩ := loop0_body_pos digits temp hpos hd0 hd1'
      -- new digits value `d'` with d'.val = digits.val + 1
      obtain ⟨d', hd'eq, hd'v⟩ := add_one_eq_ok_val digits hd0 hd1'
      have hd'0 : 0 ≤ d'.val := by rw [hd'v]; omega
      have hd'v' : d'.val = digits.val + 1 := hd'v
      have had : a = d' := by
        apply IScalar.val_eq_imp
        rw [ha, hd'v]
      have hstep : Aegis.IsArmstrong.is_armstrong_loop0 digits temp
          = Aegis.IsArmstrong.is_armstrong_loop0 d' b := by
        rw [loop0_step, hbod, bind_ok, had]
      -- value arithmetic helper (valid once we know the recursive result)
      have hbtoNat : b.val.toNat = temp.val.toNat / 10 := by
        have hbnn : 0 ≤ b.val := by rw [hb]; omega
        have e1 : (b.val.toNat : ℤ) = b.val := Int.toNat_of_nonneg hbnn
        have e2 : (temp.val.toNat : ℤ) = temp.val := Int.toNat_of_nonneg ht0
        have e3 : (b.val.toNat : ℤ) = (temp.val.toNat : ℤ) / 10 := by rw [e1, e2, hb]
        have e4 : ((temp.val.toNat / 10 : Nat) : ℤ) = (temp.val.toNat : ℤ) / 10 :=
          Int.natCast_div _ _
        have : (b.val.toNat : ℤ) = ((temp.val.toNat / 10 : Nat) : ℤ) := by rw [e3, e4]
        exact_mod_cast this
      have htemp_ne : temp.val.toNat ≠ 0 := by omega
      rw [if_neg htemp_ne]
      rcases Nat.lt_or_ge (temp.val.toNat) 10 with hsmall | hbig
      · -- temp ∈ {1,...,9}: b.val.toNat = 0; compute directly (one more iteration then base).
        have hb0 : b.val.toNat = 0 := by rw [hbtoNat]; omega
        have hbnn : 0 ≤ b.val := by rw [hb]; omega
        have hb0' : b.val = 0 := by
          have e : (b.val.toNat : ℤ) = b.val := Int.toNat_of_nonneg hbnn
          omega
        -- loop0 digits temp = loop0 d' b = loop0 d' 0 = done d'
        have hstep2 : Aegis.IsArmstrong.is_armstrong_loop0 d' b
            = ok d' := by
          rw [loop0_step]
          have hbneg : ¬ (0#i64) < b := by
            intro hc
            have hlt : (0#i64 : I64).val < b.val := hc
            have hv0 : (0#i64 : I64).val = 0 := rfl
            omega
          have hbody := loop0_body_neg d' b hbneg
          rw [hbody, bind_ok]
        refine ⟨d', ?_, ?_⟩
        · rw [hstep, hstep2]
        · -- w.val = d'.val = digits.val + 1; target = digits.val + (log 10 temp + 1)
          rw [hd'v']
          have hlogt : Nat.log 10 temp.val.toNat = 0 := by
            rw [Nat.log_eq_zero_iff]; left; omega
          rw [hlogt]; push_cast; omega
      · -- temp ≥ 10: recurse on b = temp/10
        have hb_ne : b.val.toNat ≠ 0 := by rw [hbtoNat]; omega
        have hbN : b.val.toNat < N := by
          have hbv : b.val = temp.val / 10 := hb
          have hlt : temp.val / 10 < temp.val := Int.ediv_lt_self_of_pos_of_ne_one (by omega) (by norm_num)
          have hbnn : 0 ≤ b.val := by rw [hbv]; omega
          have e1 : (b.val.toNat : ℤ) = b.val := Int.toNat_of_nonneg hbnn
          have e2 : (temp.val.toNat : ℤ) = temp.val := Int.toNat_of_nonneg ht0
          have hlt2 : (b.val.toNat : ℤ) < (temp.val.toNat : ℤ) := by rw [e1, e2]; omega
          have : b.val.toNat < temp.val.toNat := by exact_mod_cast hlt2
          omega
        have hge : 1 ≤ Nat.log 10 temp.val.toNat := by
          apply Nat.le_log_of_pow_le (by norm_num)
          calc (10:ℕ) ^ 1 = 10 := by norm_num
            _ ≤ temp.val.toNat := hbig
        have hd'1 : d'.val + Nat.log 10 b.val.toNat + 1 < 2 ^ 63 := by
          have hlog : Nat.log 10 b.val.toNat = Nat.log 10 temp.val.toNat - 1 := by
            rw [hbtoNat]
            exact Nat.log_div_base 10 temp.val.toNat
          rw [hd'v', hlog]
          have hpow : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
          rw [hpow]; omega
        obtain ⟨w, hw, hwv⟩ := ih b.val.toNat hbN d' b hd'0 hd'1 rfl
        refine ⟨w, ?_, ?_⟩
        · rw [hstep]; exact hw
        · rw [hwv, if_neg hb_ne, hd'v']
          have hlog : Nat.log 10 b.val.toNat = Nat.log 10 temp.val.toNat - 1 := by
            rw [hbtoNat]
            exact Nat.log_div_base 10 temp.val.toNat
          rw [hlog]; omega

theorem loop12_body_pos (digits digit power i : I64) (h : i < digits)
    (hpd0 : 0 ≤ power.val * digit.val) (hpd1 : power.val * digit.val < 2 ^ 63)
    (hi0 : 0 ≤ i.val) (hi1 : i.val + 1 < 2 ^ 63) :
    ∃ a b : I64, Aegis.IsArmstrong.is_armstrong_loop1_loop0.body digits digit power i =
      ok (cont (a, b)) ∧ a.val = power.val * digit.val ∧ b.val = i.val + 1 := by
  obtain ⟨a, ha, hav⟩ := mul_eq_ok_val power digit hpd0 hpd1
  obtain ⟨b, hb, hbv⟩ := add_one_eq_ok_val i hi0 hi1
  refine ⟨a, b, ?_, hav, hbv⟩
  unfold Aegis.IsArmstrong.is_armstrong_loop1_loop0.body
  rw [if_pos h, ha, bind_ok, hb, bind_ok]

/-- Body of loop1_loop0 in the negative branch. -/
theorem loop12_body_neg (digits digit power i : I64) (h : ¬ i < digits) :
    Aegis.IsArmstrong.is_armstrong_loop1_loop0.body digits digit power i =
      ok (done power) := by
  unfold Aegis.IsArmstrong.is_armstrong_loop1_loop0.body
  rw [if_neg h]

/-- A power of a digit (`≤ 9`) with exponent `≤ 9` fits into `Int` (indeed `< 2^63`). -/
theorem digit_pow_lt (d e : Nat) (hd : d ≤ 9) (he : e ≤ 9) : d ^ e < 2 ^ 63 := by
  calc d ^ e ≤ 9 ^ e := Nat.pow_le_pow_left hd e
    _ ≤ 9 ^ 9 := Nat.pow_le_pow_right (by norm_num) he
    _ < 2 ^ 63 := by norm_num

/-- Integer version: for `0 ≤ d ≤ 9` and exponent `≤ 9`, `d ^ k < 2^63`. -/
theorem digit_pow_lt_int (d : ℤ) (hd0 : 0 ≤ d) (hd9 : d ≤ 9) (k : Nat) (hk : k ≤ 9) :
    d ^ k < 2 ^ 63 := by
  have hnat : (d.toNat) ^ k < 2 ^ 63 := digit_pow_lt d.toNat k (by omega) hk
  have hdc : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd0
  have heq : d ^ k = ((d.toNat ^ k : Nat) : ℤ) := by
    rw [Nat.cast_pow, hdc]
  rw [heq]; exact_mod_cast hnat

theorem loop12_pow_aux (digits digit : I64) (hd0 : 0 ≤ digit.val) (hd9 : digit.val ≤ 9)
    (hdig0 : 0 ≤ digits.val) (hdig : digits.val ≤ 9) :
    ∀ g : Nat, ∀ i power : I64, 0 ≤ i.val → i.val + g = digits.val.toNat →
      power.val = digit.val ^ i.val.toNat →
      ∃ w : I64, Aegis.IsArmstrong.is_armstrong_loop1_loop0 digits digit power i = ok w ∧
        w.val = power.val * digit.val ^ (digits.val.toNat - i.val.toNat) := by
  intro g
  induction g with
  | zero =>
    intro i power hi0 hig hpow
    have htne : (digits.val.toNat : ℤ) = digits.val := Int.toNat_of_nonneg hdig0
    have hieq : i.val = digits.val := by rw [htne] at hig; omega
    have hidig : i = digits := IScalar.val_eq_imp i digits hieq
    refine ⟨power, ?_, ?_⟩
    · rw [loop12_step]
      have hbody := loop12_body_neg digits digit power i (by rw [hidig]; exact fun hc => lt_irrefl digits hc)
      rw [hbody, bind_ok]
    · simp [hieq]
  | succ g ih =>
    intro i power hi0 hig hpow
    have hilt : i.val < digits.val := by omega
    have hiub : i.val.toNat + 1 ≤ digits.val.toNat := by omega
    -- power.val = digit.val ^ i.val, bounded
    have hpownn : 0 ≤ power.val := by rw [hpow]; exact pow_nonneg hd0 _
    have hpowlt : power.val < 2 ^ 63 := by
      rw [hpow]; exact digit_pow_lt_int digit.val hd0 hd9 i.val.toNat (by omega)
    have hpd0 : 0 ≤ power.val * digit.val := mul_nonneg hpownn hd0
    have hpd1 : power.val * digit.val < 2 ^ 63 := by
      have heq : power.val * digit.val = digit.val ^ (i.val.toNat + 1) := by
        rw [hpow]; ring
      rw [heq]; exact digit_pow_lt_int digit.val hd0 hd9 (i.val.toNat + 1) (by omega)
    have hi1 : i.val + 1 < 2 ^ 63 := by omega
    obtain ⟨a, b, hbod, ha, hb⟩ :=
      loop12_body_pos digits digit power i hilt hpd0 hpd1 hi0 hi1
    have hgap : b.val + (g : ℤ) = (digits.val.toNat : ℤ) := by rw [hb]; omega
    have haval : a.val = power.val * digit.val := ha
    -- recursive result for state (a, b) = (power*digit, i+1)
    have hbtn : b.val.toNat = i.val.toNat + 1 := by rw [hb]; omega
    have hpowb : a.val = digit.val ^ (b.val.toNat) := by
      rw [hbtn, haval, hpow]; ring
    obtain ⟨w, hw, hwv⟩ := ih b a (by rw [hb]; linarith) hgap hpowb
    refine ⟨w, ?_, ?_⟩
    · -- loop1_loop0 digits digit power i = loop1_loop0 digits digit a b
      rw [loop12_step, hbod, bind_ok]
      exact hw
    · -- w.val = (power*digit) * digit^(digits - (i+1)) = power * digit^(digits - i)
      rw [hwv, haval]
      have hbt : (b.val).toNat = i.val.toNat + 1 := by rw [hb]; omega
      rw [hbt]
      have key : power.val * digit.val * digit.val ^ (digits.val.toNat - (i.val.toNat + 1))
          = power.val * digit.val ^ (digits.val.toNat - i.val.toNat) := by
        have hexp : digits.val.toNat - i.val.toNat = (digits.val.toNat - (i.val.toNat + 1)) + 1 := by omega
        rw [hexp, pow_succ]; ring
      exact key

/-- Computing the power for one digit: `loop1_loop0 digits digit 1 0` returns a value of
    `digit.val ^ digits.val.toNat`. -/
theorem loop12_pow_one (digits digit : I64) (hd0 : 0 ≤ digit.val) (hd9 : digit.val ≤ 9)
    (hdig0 : 0 ≤ digits.val) (hdig : digits.val ≤ 9) :
    ∃ w : I64, Aegis.IsArmstrong.is_armstrong_loop1_loop0 digits digit 1#i64 0#i64 = ok w ∧
      w.val = digit.val ^ digits.val.toNat := by
  obtain ⟨w, hw, hwv⟩ :=
    loop12_pow_aux digits digit hd0 hd9 hdig0 hdig digits.val.toNat (0#i64) (1#i64)
      (by simp) (by simp) (by simp)
  refine ⟨w, hw, ?_⟩
  rw [hwv]
  have h0 : ((0#i64 : I64)).val.toNat = 0 := rfl
  have h1 : ((1#i64 : I64)).val = 1 := rfl
  rw [h0, h1]
  simp

theorem loop1_step (digits remaining total : I64) :
    Aegis.IsArmstrong.is_armstrong_loop1 digits remaining total =
      (do
        let r ← Aegis.IsArmstrong.is_armstrong_loop1.body digits remaining total
        match r with
          | ControlFlow.cont x => Aegis.IsArmstrong.is_armstrong_loop1 digits x.1 x.2
          | ControlFlow.done x => ok x) := by
  conv_lhs => unfold Aegis.IsArmstrong.is_armstrong_loop1 loop
  simp only []
  congr 1
  funext r
  match r with
  | ControlFlow.cont x => rfl
  | ControlFlow.done x => rfl

/-- Body of loop1 in the negative branch (remaining ≤ 0). -/
theorem loop1_body_neg (digits remaining total : I64) (h : ¬ (0#i64) < remaining) :
    Aegis.IsArmstrong.is_armstrong_loop1.body digits remaining total = ok (done total) := by
  unfold Aegis.IsArmstrong.is_armstrong_loop1.body
  rw [if_neg h]

/-- Body of loop1 in the positive branch, exposing the resulting values. -/
theorem loop1_body_pos (digits remaining total : I64) (h : (0#i64) < remaining)
    (ht0 : 0 ≤ remaining.val) (ht1 : remaining.val < 2 ^ 63)
    (hdig0 : 0 ≤ digits.val) (hdig : digits.val ≤ 9)
    (htotal0 : 0 ≤ total.val) (htotal_ub : total.val + 9 ^ digits.val.toNat < 2 ^ 63) :
    ∃ d r : I64, Aegis.IsArmstrong.is_armstrong_loop1.body digits remaining total =
      ok (cont (d, r)) ∧ d.val = remaining.val / 10 ∧ r.val = total.val +
        (remaining.val % 10) ^ digits.val.toNat := by
  obtain ⟨wm, hwm_eq, hwm_val⟩ := mod10_eq_ok_val remaining ht0 ht1
  have hd0 : 0 ≤ wm.val := by rw [hwm_val]; omega
  have hd9 : wm.val ≤ 9 := by rw [hwm_val]; omega
  -- power value from loop1_loop0 on the digit wm
  obtain ⟨pw, hpw_eq, hpwv⟩ := loop12_pow_one digits wm hd0 hd9 hdig0 hdig
  have hpownn : 0 ≤ pw.val := by rw [hpwv]; exact pow_nonneg hd0 _
  have hpow_le : pw.val ≤ 9 ^ digits.val.toNat := by
    rw [hpwv]; gcongr
  have hpow_lt : pw.val < 2 ^ 63 := by
    rw [hpwv]
    exact digit_pow_lt_int wm.val hd0 hd9 digits.val.toNat (by omega)
  -- add total + pw in range
  have hadd0 : 0 ≤ total.val + pw.val := by omega
  have hadd1 : total.val + pw.val < 2 ^ 63 := by omega
  obtain ⟨tt, htt_eq, htt_val⟩ := add_eq_ok_val total pw hadd0 hadd1
  obtain ⟨rr, hrr_eq, hrr_val⟩ := div10_eq_ok_val remaining ht0 ht1
  refine ⟨rr, tt, ?_, hrr_val, ?_⟩
  · unfold Aegis.IsArmstrong.is_armstrong_loop1.body
    rw [if_pos h, hwm_eq, bind_ok, hpw_eq, bind_ok, htt_eq, bind_ok, hrr_eq, bind_ok]
  · rw [htt_val, hpwv, hwm_val]

/-- `loop1` bound: the final total is at most
    `numDigits(remaining) * 9^(digit count) + total`, where `numDigits m = if m=0 then 0 else
    Nat.log 10 m + 1`. Proved by strong induction on `remaining.val.toNat`. -/
theorem loop1_bound (N : Nat) :
    ∀ digits remaining total : I64, 0 ≤ total.val → 0 ≤ digits.val → digits.val ≤ 9 →
      remaining.val.toNat = N →
      total.val + (if N = 0 then 0 else Nat.log 10 N + 1) * 9 ^ digits.val.toNat < 2 ^ 63 →
      ∃ w : I64, Aegis.IsArmstrong.is_armstrong_loop1 digits remaining total = ok w ∧
        w.val ≤ (if remaining.val.toNat = 0 then 0 else Nat.log 10 remaining.val.toNat + 1) *
            9 ^ digits.val.toNat + total.val := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro digits remaining total htotal0 hdig0 hdig hN htotal_ub
    rcases Nat.eq_zero_or_pos N with hN0 | hN0
    · -- remaining.val.toNat = 0, so remaining ≤ 0: negative branch, w = total
      have hrem : ¬ (0#i64) < remaining := by
        have hv0 : (0#i64 : I64).val = 0 := rfl
        intro hc
        have : (0#i64 : I64).val < remaining.val := hc
        omega
      refine ⟨total, ?_, ?_⟩
      · rw [loop1_step]
        have hbody := loop1_body_neg digits remaining total hrem
        rw [hbody, bind_ok]
      · have hz : remaining.val.toNat = 0 := by omega
        rw [hz]; simp
    · -- remaining.val.toNat > 0: positive branch, one iteration
      have hpos : (0#i64) < remaining := by
        have hv0 : (0#i64 : I64).val = 0 := rfl
        by_contra hle
        push_neg at hle
        have hle2 : remaining.val ≤ (0#i64 : I64).val := hle
        have hz : remaining.val.toNat = 0 := by omega
        omega
      have ht0 : 0 ≤ remaining.val := by
        have hv0 : (0#i64 : I64).val = 0 := rfl
        have : (0#i64 : I64).val < remaining.val := hpos
        omega
      have ht1 : remaining.val < 2 ^ 63 := by
        have h := BitVec.toInt_lt (w := 64) (x := remaining.bv)
        show remaining.bv.toInt < 2 ^ 63
        simpa using h
      have hdig0 : 0 ≤ digits.val := by omega
      have hNcoef : (1:ℤ) ≤ ((if N = 0 then 0 else Nat.log 10 N + 1 : ℕ) : ℤ) := by
        rw [if_neg (by omega : N ≠ 0)]; push_cast; omega
      have h9nn : (0:ℤ) ≤ 9 ^ digits.val.toNat := by positivity
      have hbody_ub : total.val + 9 ^ digits.val.toNat < 2 ^ 63 := by
        have hmul : (1:ℤ) * 9 ^ digits.val.toNat ≤
            ((if N = 0 then 0 else Nat.log 10 N + 1 : ℕ) : ℤ) * 9 ^ digits.val.toNat :=
          mul_le_mul_of_nonneg_right hNcoef h9nn
        have hle : total.val + 9 ^ digits.val.toNat ≤
            total.val + ((if N = 0 then 0 else Nat.log 10 N + 1 : ℕ) : ℤ) * 9 ^ digits.val.toNat := by
          linarith [hmul]
        linarith [hle, htotal_ub]
      obtain ⟨d, r, hbod, hd, hr⟩ :=
        loop1_body_pos digits remaining total hpos ht0 ht1 hdig0 hdig htotal0 hbody_ub
      -- d.val = remaining/10, r.val = total + (remaining%10)^k
      have hd0 : 0 ≤ d.val := by rw [hd]; omega
      -- d.val.toNat = remaining.val.toNat / 10
      have hdtc : d.val.toNat = remaining.val.toNat / 10 := by
        have hbnn : 0 ≤ d.val := hd0
        have e1 : (d.val.toNat : ℤ) = d.val := Int.toNat_of_nonneg hbnn
        have ern : (remaining.val.toNat : ℤ) = remaining.val := Int.toNat_of_nonneg ht0
        have e2 : (d.val.toNat : ℤ) = (remaining.val.toNat : ℤ) / 10 := by rw [e1, hd, ern]
        have e3 : ((remaining.val.toNat / 10 : Nat) : ℤ) = (remaining.val.toNat : ℤ) / 10 :=
          Int.natCast_div _ _
        have : (d.val.toNat : ℤ) = ((remaining.val.toNat / 10 : Nat) : ℤ) := by rw [e2, e3]
        exact_mod_cast this
      -- r nonneg
      have hmodnn : 0 ≤ remaining.val % 10 :=
        Int.emod_nonneg remaining.val (by norm_num : (10:ℤ) ≠ 0)
      have hr0 : 0 ≤ r.val := by
        rw [hr]
        have : (0:ℤ) ≤ (remaining.val % 10) ^ digits.val.toNat := pow_nonneg hmodnn _
        omega
      -- D/10 < D
      have hDpos : 0 < remaining.val.toNat := by omega
      have hlt : remaining.val.toNat / 10 < remaining.val.toNat :=
        Nat.div_lt_self hDpos (by norm_num)
      -- power bound: (remaining%10)^k ≤ 9^k
      have hmod9 : remaining.val % 10 ≤ 9 := by
        have := Int.emod_lt_of_pos remaining.val (by norm_num : (0:ℤ) < 10)
        omega
      have hpow_le : (remaining.val % 10) ^ digits.val.toNat ≤ 9 ^ digits.val.toNat := by
        gcongr
      -- coefficient equality in terms of remaining.val.toNat: C = C(d)+1
      have hCN : (if remaining.val.toNat = 0 then 0 else
            Nat.log 10 remaining.val.toNat + 1) =
          (if d.val.toNat = 0 then 0 else Nat.log 10 d.val.toNat + 1) + 1 := by
        rw [if_neg (by omega : remaining.val.toNat ≠ 0)]
        rcases Nat.lt_or_ge remaining.val.toNat 10 with hsmall | hbig
        · have hdz : d.val.toNat = 0 := by rw [hdtc]; omega
          rw [if_pos hdz]
          have hlog : Nat.log 10 remaining.val.toNat = 0 := by
            rw [Nat.log_eq_zero_iff]; left; omega
          rw [hlog]
        · have hdge : 0 < d.val.toNat := by rw [hdtc]; omega
          rw [if_neg (by omega : d.val.toNat ≠ 0)]
          have hge1 : 1 ≤ Nat.log 10 remaining.val.toNat := by
            apply Nat.le_log_of_pow_le (by norm_num)
            calc (10:ℕ) ^ 1 = 10 := by norm_num
              _ ≤ remaining.val.toNat := hbig
          have hlog : Nat.log 10 d.val.toNat = Nat.log 10 remaining.val.toNat - 1 := by
            rw [hdtc]; exact Nat.log_div_base 10 remaining.val.toNat
          rw [hlog]; omega
      -- bound for IH: r.val + C(d)*9^k < 2^63
      have hIH_ub : r.val + (if d.val.toNat = 0 then 0 else Nat.log 10 d.val.toNat + 1) *
            9 ^ digits.val.toNat < 2 ^ 63 := by
        have hrval : r.val = total.val + (remaining.val % 10) ^ digits.val.toNat := hr
        have hCN' : (if N = 0 then 0 else Nat.log 10 N + 1) =
            (if d.val.toNat = 0 then 0 else Nat.log 10 d.val.toNat + 1) + 1 := by
          rw [← hN]; exact hCN
        -- let C := C(d); htotal_ub: total + (C+1)*9^k < 2^63; power ≤ 9^k
        set C := (if d.val.toNat = 0 then 0 else Nat.log 10 d.val.toNat + 1) with hC
        rw [hCN'] at htotal_ub
        have hkey : total.val + ((C : ℤ) + 1) * 9 ^ digits.val.toNat < 2 ^ 63 := by
          push_cast at htotal_ub ⊢
          linarith [htotal_ub]
        rw [hrval]
        nlinarith [hkey, hpow_le, h9nn]
      -- apply IH to state (d, r)
      have hdN : d.val.toNat < N := by rw [hdtc, ← hN]; exact hlt
      obtain ⟨w, hw, hwv⟩ := ih d.val.toNat hdN digits d r hr0 hdig0 hdig rfl hIH_ub
      -- coefficient equality: C(D) = C(D/10) + 1
      have hcoef : (if remaining.val.toNat = 0 then 0 else
            Nat.log 10 remaining.val.toNat + 1) =
          (if d.val.toNat = 0 then 0 else Nat.log 10 d.val.toNat + 1) + 1 := by
        have hdt : d.val.toNat = remaining.val.toNat / 10 := hdtc
        rw [if_neg (by omega : remaining.val.toNat ≠ 0)]
        rcases Nat.lt_or_ge remaining.val.toNat 10 with hsmall | hbig
        · -- D ∈ {1..9}: D/10 = 0
          have : d.val.toNat = 0 := by rw [hdt]; omega
          rw [if_pos this]
          have hlog : Nat.log 10 remaining.val.toNat = 0 := by
            rw [Nat.log_eq_zero_iff]; left; omega
          rw [hlog]
        · -- D ≥ 10: D/10 ≥ 1
          have hdge : 0 < d.val.toNat := by rw [hdt]; omega
          rw [if_neg (by omega : d.val.toNat ≠ 0)]
          have hge1 : 1 ≤ Nat.log 10 remaining.val.toNat := by
            apply Nat.le_log_of_pow_le (by norm_num)
            calc (10:ℕ) ^ 1 = 10 := by norm_num
              _ ≤ remaining.val.toNat := hbig
          have hlog : Nat.log 10 d.val.toNat = Nat.log 10 remaining.val.toNat - 1 := by
            rw [hdt]; exact Nat.log_div_base 10 remaining.val.toNat
          rw [hlog]; omega
      -- combine
      refine ⟨w, ?_, ?_⟩
      · rw [loop1_step, hbod, bind_ok]; exact hw
      · -- w.val ≤ C(D/10)*9^k + r.val ≤ C(D)*9^k + total
        refine le_trans hwv ?_
        have hrval : r.val = total.val + (remaining.val % 10) ^ digits.val.toNat := hr
        calc (if d.val.toNat = 0 then 0 else Nat.log 10 d.val.toNat + 1) * 9 ^ digits.val.toNat
                + r.val
            = (if d.val.toNat = 0 then 0 else Nat.log 10 d.val.toNat + 1) * 9 ^ digits.val.toNat
                + total.val + (remaining.val % 10) ^ digits.val.toNat := by rw [hrval]; ring
          _ ≤ ((if d.val.toNat = 0 then 0 else Nat.log 10 d.val.toNat + 1) + 1) * 9 ^ digits.val.toNat
                + total.val := by
                have h9 : (0:ℤ) ≤ 9 ^ digits.val.toNat := by positivity
                nlinarith [hpow_le, h9]
          _ = (if remaining.val.toNat = 0 then 0 else
                Nat.log 10 remaining.val.toNat + 1) * 9 ^ digits.val.toNat + total.val := by
                rw [hcoef]; push_cast; ring

end Dev

end -- Aegis.IsArmstrong.Armstrong

/-!
# Specifications of `Aegis.IsArmstrong.is_armstrong`

LeetCode problem `armstrong-number`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  set_option autoImplicit false

  namespace AegisSpec.IsArmstrong

  def IsArmstrong (m : Nat) : Prop :=
    ∃ k : Nat, 1 ≤ k ∧ 10 ^ (k - 1) ≤ m ∧ m < 10 ^ k ∧
      m = ((List.range k).map (fun i => ((m / 10 ^ i) % 10) ^ k)).sum

  def numDigits (m : Nat) : Nat := if m = 0 then 0 else Nat.log 10 m + 1

  def knownArmstrongs : List Int :=
    [1, 2, 3, 4, 5, 6, 7, 8, 9,
      153, 370, 371, 407,
      1634, 8208, 9474,
      54748, 92727, 93084,
      548834,
      1741725, 4210818, 9800817, 9926315,
      24678050, 24678051, 88593477]

  /-- The function returns a result r and does not fail; moreover, r is true if and only if n is an Armstrong number. Here n is an Armstrong number exactly when, letting k be the unique positive integer with 10^(k-1) <= n < 10^k and defining d_i = (n / 10^i) mod 10 for 0 <= i < k using integer division, one has n = sum_{i=0}^{k-1} d_i^k. In particular, r is false exactly when this equality does not hold.
    Preconditions: 1 <= n <= 100000000. -/
  theorem spec_1 (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000) :
      ∃ r : Bool, Aegis.IsArmstrong.is_armstrong n = ok r ∧
        (r = true ↔ IsArmstrong n.val.toNat) ∧
        (r = false ↔ ¬ IsArmstrong n.val.toNat) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000), ∃ r : Bool, Aegis.IsArmstrong.is_armstrong n = ok r ∧
          (r = true ↔ IsArmstrong n.val.toNat) ∧
          (r = false ↔ ¬ IsArmstrong n.val.toNat)) := by
    sorry

  /-- The function returns a result, either true or false, and does not fail through panic, arithmetic overflow, or out-of-bounds access.
    Preconditions: 1 <= n <= 100000000. -/
  theorem spec_2 (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000) :
      ∃ r : Bool, Aegis.IsArmstrong.is_armstrong n = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000), ∃ r : Bool, Aegis.IsArmstrong.is_armstrong n = ok r) := by
    sorry

  /-- The function returns true.
    Preconditions: 1 <= n <= 9. -/
  theorem spec_3 (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 9) :
      Aegis.IsArmstrong.is_armstrong n = ok true := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 9), Aegis.IsArmstrong.is_armstrong n = ok true) := by
    sorry

  /-- The function returns false.
    Preconditions: There exists an integer k with 1 <= k <= 8 such that n = 10^k. -/
  theorem spec_4 (n : I64) (h : ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ n.val = 10 ^ k) :
      Aegis.IsArmstrong.is_armstrong n = ok false := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (n : I64) (h : ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ n.val = 10 ^ k), Aegis.IsArmstrong.is_armstrong n = ok false) := by
    sorry

  /-- Whenever the function returns true, n is one of the following integers: 1, 2, 3, 4, 5, 6, 7, 8, 9, 153, 370, 371, 407, 1634, 8208, 9474, 54748, 92727, 93084, 548834, 1741725, 4210818, 9800817, 9926315, 24678050, 24678051, 88593477.
    Preconditions: 1 <= n <= 100000000. -/
  theorem spec_5 (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000) :
      Aegis.IsArmstrong.is_armstrong n = ok true → n.val ∈ knownArmstrongs := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000), Aegis.IsArmstrong.is_armstrong n = ok true → n.val ∈ knownArmstrongs) := by
    sorry

  /-- Whenever the function returns true, letting k be the number of decimal digits of n, one has n <= k * 9^k.
    Preconditions: 1 <= n <= 100000000. -/
  theorem spec_6 (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000) :
      Aegis.IsArmstrong.is_armstrong n = ok true →
        n.val ≤ (numDigits n.val.toNat : Int) * 9 ^ numDigits n.val.toNat := by
    intro h
    -- n.val ≥ 1 so n.val.toNat ≠ 0
    have hn0 : n.val.toNat ≠ 0 := by omega
    -- bounds
    have hnle : n.val.toNat ≤ 100000000 := by omega
    -- numDigits of n, since n.val.toNat ≠ 0
    have hnd : numDigits n.val.toNat = Nat.log 10 n.val.toNat + 1 := by
      rw [numDigits, if_neg hn0]
    -- unfold the function once to expose the two loop bindings
    have hdig_nn : (0 ≤ (0#i64 : I64).val) := by show (0:ℤ) ≤ 0; rfl
    -- loop0 value: digits counts the decimal digits of n
    have hlogbound : (0#i64 : I64).val + Nat.log 10 n.val.toNat + 1 < 2 ^ 63 := by
      have hlog : Nat.log 10 n.val.toNat ≤ 8 := by
        calc Nat.log 10 n.val.toNat ≤ Nat.log 10 (10 ^ 8) := Nat.log_mono_right hnle
          _ = 8 := Nat.log_pow (by norm_num) 8
      have hpow63 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
      have h0 : ((0#i64 : I64)).val = 0 := rfl
      rw [h0, hpow63]
      push_cast
      omega
    obtain ⟨digits, hdigeq, hdigitsv⟩ :=
      Dev.loop0_val n.val.toNat (0#i64) n hdig_nn hlogbound rfl
    -- digits.val = numDigits n.val.toNat
    have hdigits_eq : digits.val = (numDigits n.val.toNat : ℤ) := by
      rw [hdigitsv, if_neg hn0, hnd]
      have h0 : ((0#i64 : I64)).val = 0 := rfl
      rw [h0]; push_cast; ring
    -- digit count bound: digits.val ≤ 9
    have hdig9 : digits.val ≤ 9 := by
      rw [hdigits_eq]
      have hlog : Nat.log 10 n.val.toNat ≤ 8 := by
        calc Nat.log 10 n.val.toNat ≤ Nat.log 10 (10 ^ 8) := Nat.log_mono_right hnle
          _ = 8 := Nat.log_pow (by norm_num) 8
      rw [hnd]; push_cast; omega
    have hdig0 : (0:ℤ) ≤ digits.val := by rw [hdigits_eq]; positivity
    -- loop1 bound
    have hk : digits.val.toNat ≤ 9 := by
      have hdg : digits.val.toNat = numDigits n.val.toNat := by
        have : (digits.val : ℤ) = (numDigits n.val.toNat : ℤ) := hdigits_eq
        omega
      rw [hdg, hnd]; omega
    have hcoef_bound :
        (0#i64 : I64).val +
          (if n.val.toNat = 0 then 0 else Nat.log 10 n.val.toNat + 1) *
            9 ^ digits.val.toNat < 2 ^ 63 := by
      have hlog : Nat.log 10 n.val.toNat ≤ 8 := by
        calc Nat.log 10 n.val.toNat ≤ Nat.log 10 (10 ^ 8) := Nat.log_mono_right hnle
          _ = 8 := Nat.log_pow (by norm_num) 8
      -- eliminate the (false) branch of the `if`
      rw [if_neg hn0]
      have h9pow : (9:ℤ) ^ digits.val.toNat ≤ 9 ^ 9 := by
        apply pow_le_pow_right₀ (by norm_num) hk
      have hpow_nn : (0:ℤ) ≤ 9 ^ digits.val.toNat := by positivity
      have hcoefZ : ((Nat.log 10 n.val.toNat + 1 : ℕ) : ℤ) ≤ 9 := by push_cast; omega
      have step1 : ((Nat.log 10 n.val.toNat + 1 : ℕ) : ℤ) * (9:ℤ) ^ digits.val.toNat
          ≤ (9:ℤ) * (9:ℤ) ^ digits.val.toNat :=
        mul_le_mul_of_nonneg_right hcoefZ hpow_nn
      have step2 : (9:ℤ) * (9:ℤ) ^ digits.val.toNat ≤ 9 * 9 ^ 9 :=
        mul_le_mul_of_nonneg_left h9pow (by norm_num)
      have hpow : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
      have h0 : ((0#i64 : I64)).val = 0 := rfl
      rw [h0, hpow]
      push_cast
      nlinarith [step1, step2]
    obtain ⟨w, hw_eq, hwv⟩ :=
      Dev.loop1_bound n.val.toNat digits n (0#i64) (by show (0:ℤ) ≤ 0; rfl) hdig0 hdig9 rfl
        hcoef_bound
    -- the result equality: w.val = total, and total = n from h
    have hn_eq : w.val = n.val := by
      have hcopy := h
      unfold Aegis.IsArmstrong.is_armstrong at hcopy
      simp only [hdigeq, hw_eq, bind_ok] at hcopy
      -- hcopy : ok (decide (w.val = n.val)) = ok true
      have heq : decide (w = n) = true := ok.injEq.mp hcopy
      have hwn : w = n := decide_eq_true_eq.mp heq
      exact congrArg IScalar.val hwn
    -- final bound
    rw [hn_eq] at hwv
    have hfinal : n.val ≤
        (if n.val.toNat = 0 then 0 else Nat.log 10 n.val.toNat + 1) *
          9 ^ digits.val.toNat + (0#i64 : I64).val := hwv
    have hcoef_eq : (if n.val.toNat = 0 then 0 else Nat.log 10 n.val.toNat + 1) =
        numDigits n.val.toNat := by simp [numDigits, if_neg hn0]
    have hk_eq : digits.val.toNat = numDigits n.val.toNat := by
      have : (digits.val : ℤ) = (numDigits n.val.toNat : ℤ) := hdigits_eq
      omega
    rw [hcoef_eq, hk_eq] at hfinal
    have h0 : ((0#i64 : I64)).val = 0 := rfl
    rw [h0] at hfinal
    simpa using hfinal

  theorem spec_6_neg :
      ¬ (∀ (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000), Aegis.IsArmstrong.is_armstrong n = ok true →
          n.val ≤ (numDigits n.val.toNat : Int) * 9 ^ numDigits n.val.toNat) := by
    sorry

  end AegisSpec.IsArmstrong
