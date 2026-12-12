import Aegis.RangeBitwiseAnd.Code.Funs
import Mathlib.Data.Int.Bitwise

/-
Proof of `spec_2` (bitwise-and-of-numbers-range).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.RangeBitwiseAnd.range_bitwise_and`

LeetCode problem `bitwise-and-of-numbers-range`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.RangeBitwiseAnd

open Aegis.RangeBitwiseAnd (range_bitwise_and)

#check @Aeneas.Std.loop
#print Aeneas.Std.loop
theorem loop_eq {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x = (do let r ← body x; match r with
      | ControlFlow.cont x => Aeneas.Std.loop body x
      | ControlFlow.done x => ok x) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

def bit (b : Nat) (y : Int) : Int := (y / (2 : Int) ^ b) % 2

def IsBitwiseAndOfRange (l r v : Int) : Prop :=
  ∀ b : Nat, bit b v = 1 ↔ ∀ x : Int, l ≤ x → x ≤ r → bit b x = 1

/-- Whenever the function returns a result r, r is the unique non-negative integer such that, for every integer b >= 0, bit_b(r) = 1 if and only if bit_b(x) = 1 for every integer x with left <= x <= right, where bit_b(y) = (y div 2^b) mod 2 for y >= 0. Equivalently, r is the bitwise AND of all integers in the inclusive range [left, right].
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_1 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) :
    0 ≤ r.val ∧ IsBitwiseAndOfRange left.val right.val r.val ∧
      ∀ v : Int, 0 ≤ v → IsBitwiseAndOfRange left.val right.val v → v = r.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r), 0 ≤ r.val ∧ IsBitwiseAndOfRange left.val right.val r.val ∧
      ∀ v : Int, 0 ≤ v → IsBitwiseAndOfRange left.val right.val v → v = r.val) := by
  sorry

open Aegis.RangeBitwiseAnd in
#print range_bitwise_and_loop.body

/-- Semantics of the right-shift by 1 on `Std.I64`: it always succeeds, and the
    result's value is `r.val >>> 1` (arithmetic/logical right shift of the value). -/
theorem shiftRight_one_val (r : Std.I64) :
    ∃ y : Std.I64, (r >>> 1#i32) = ok y ∧ y.val = r.val >>> (1 : ℕ) := by
  have h : (r >>> 1#i32) = IScalar.shiftRight r 1 := rfl
  refine ⟨⟨r.bv.sshiftRight 1⟩, ?_, ?_⟩
  · rw [h]
    unfold IScalar.shiftRight
    simp only [IScalarTy.numBits]
    norm_num
  · show (r.bv.sshiftRight 1).toInt = r.bv.toInt >>> (1 : ℕ)
    exact BitVec.toInt_sshiftRight

/-- If every iteration of a `ControlFlow` loop returns `ok`, and the state decreases
    (measured by `μ`, a `Nat`) on every `cont` step, then the loop terminates with `ok`. -/
theorem loop_exists_ok {α β : Type} (body : α → Result (ControlFlow α β))
    (μ : α → Nat)
    (h_body : ∀ x, ∃ c : ControlFlow α β, body x = ok c)
    (h_dec : ∀ x c, body x = ok (ControlFlow.cont c) → μ c < μ x) :
    ∀ x, ∃ b : β, Aeneas.Std.loop body x = ok b := by
  intro x
  induction hn : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    obtain ⟨c, hc⟩ := h_body x
    rw [loop_eq, hc]
    cases c with
    | done y => exact ⟨y, by simp⟩
    | cont y =>
      have hlt : μ y < μ x := h_dec x _ hc
      obtain ⟨b, hb⟩ := ih (μ y) hlt y rfl
      exact ⟨b, by simpa using hb⟩

/-- The body computes a `cont` step with the shifted values, given that both shifts succeed. -/
theorem body_eq_cont (l r shift : Std.I64) (h : l < r) (yl yr sh : Std.I64)
    (hl : l >>> 1#i32 = ok yl) (hr : r >>> 1#i32 = ok yr)
    (hs : shift + 1#i64 = ok sh) :
    Aegis.RangeBitwiseAnd.range_bitwise_and_loop.body l r shift
      = ok (ControlFlow.cont (yl, yr, sh)) := by
  unfold Aegis.RangeBitwiseAnd.range_bitwise_and_loop.body
  rw [if_pos h, hl, hr, hs]
  simp only [bind_ok]

/-- Value of `ofIntCore` when the value is nonnegative and in range (I64 specialisation). -/
theorem val_ofIntCore64 (x : ℤ) (hx0 : 0 ≤ x)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (IScalar.ofIntCore x h).val = x := by
  show (IScalar.ofIntCore x h).bv.toInt = x
  unfold IScalar.ofIntCore
  simp only
  have hnb : (IScalarTy.I64).numBits = 64 := rfl
  rw [hnb] at h
  have h63 : (2 : ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
  rw [h63] at h
  have hxlt : x < (2 : ℤ) ^ 64 := by
    have : (2 : ℤ) ^ 63 ≤ 2 ^ 64 := by
      apply pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith [h.2]
  set m : ℕ := (x % (2 : ℤ) ^ 64).toNat with hm
  have hmval : (m : ℤ) = x := by
    rw [hm]
    have : (x % (2 : ℤ) ^ 64) = x := Int.emod_eq_of_lt hx0 (by linarith)
    rw [this]
    omega
  have hmlt : m < 2 ^ 64 := by
    have : (m : ℤ) < 2 ^ 64 := by rw [hmval]; exact hxlt
    exact_mod_cast this
  rw [BitVec.toInt_ofFin]
  show (Int.bmod (m : ℤ) (2 ^ 64)) = x
  have hmx : (m : ℤ) < 2 ^ 63 := by rw [hmval]; exact h.2
  have hbmod : Int.bmod (m : ℤ) (2 ^ 64) = (m : ℤ) := by
    apply Int.bmod_eq_of_le
    · have h0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
      have he : ((2 : ℤ) ^ 64 / 2) = 2 ^ 63 := by norm_num
      push_cast
      have : (0 : ℤ) ≤ (2 : ℤ) ^ 63 := by positivity
      omega
    · push_cast
      have : (0 : ℤ) ≤ (2 : ℤ) ^ 63 := by positivity
      omega
  rw [hbmod, hmval]

/-- Value of `IScalar.one` is `1`. -/
theorem one_val : (IScalar.one : Std.I64).val = 1 := by
  show (IScalar.ofIntCore (1 : ℤ) _).val = 1
  exact val_ofIntCore64 1 (by norm_num) (by norm_num)

/-- Adding one to a `Std.I64` value succeeds when the result is in range, and the
    resulting value is `s.val + 1`. -/
theorem add_one_eq (s : Std.I64) (hs0 : 0 ≤ s.val)
    (hb : -2 ^ (IScalarTy.I64.numBits - 1) ≤ s.val + 1 ∧
    s.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1)) :
    ∃ sh : Std.I64, IScalar.add s IScalar.one = ok sh ∧ sh.val = s.val + 1 := by
  have hcb : IScalar.check_bounds (IScalarTy.I64) (s.val + 1) = true := by
    have hnb : (IScalarTy.I64).numBits = 64 := rfl
    simp only [IScalar.check_bounds, hnb] at hb ⊢
    rw [decide_eq_true_eq]
    exact hb
  refine ⟨IScalar.ofIntCore (s.val + 1) hb, ?_, ?_⟩
  · show IScalar.add s IScalar.one = _
    unfold IScalar.add IScalar.one IScalar.tryMk IScalar.tryMkOpt
    simp only [one_val]
    rw [dif_pos hcb]
    rfl
  · exact val_ofIntCore64 (s.val + 1) (by omega) hb

/-- The loop terminates on any state satisfying the invariant
    `0 ≤ l.val ≤ r.val` and the bound `shift.val + r.val ≤ 2^63 - 1`. -/
theorem loop_term :
    ∀ (n : Nat) (s : Std.I64 × Std.I64 × Std.I64),
      s.2.1.val ≤ n → 0 ≤ s.1.val → s.1.val ≤ s.2.1.val →
      0 ≤ s.2.2.val → s.2.2.val ≤ 63 → s.2.1.val < (2 : ℤ) ^ (63 - s.2.2.val.toNat) →
      ∃ b, Aeneas.Std.loop (fun (l1, r1, shift1) =>
        Aegis.RangeBitwiseAnd.range_bitwise_and_loop.body l1 r1 shift1) s = ok b ∧
        b.2.val ≤ 63 ∧ 0 ≤ b.2.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s h_n hl hlr hsh0 hsh63 hrbound
    obtain ⟨l, r, shift⟩ := s
    have h2 : (0 : ℤ) ≤ 2 ^ 63 := by positivity
    dsimp only at h_n hl hlr hsh0 hsh63 hrbound
    show ∃ b, (Aeneas.Std.loop (fun (x) => match x with
      | (l1, r1, shift1) => Aegis.RangeBitwiseAnd.range_bitwise_and_loop.body l1 r1 shift1)
        (l, r, shift) = ok b ∧ b.2.val ≤ 63 ∧ 0 ≤ b.2.val)
    rw [loop_eq]
    dsimp only
    by_cases hlt : l < r
    · -- cont step
      obtain ⟨yl, hyl_eq, hyl_val⟩ := shiftRight_one_val l
      obtain ⟨yr, hyr_eq, hyr_val⟩ := shiftRight_one_val r
      have hr1 : 1 ≤ r.val := le_trans (by omega) (lt_of_le_of_lt hl hlt)
      -- shift ≤ 62, so shift + 1 ≤ 63
      have hsh62 : shift.val ≤ 62 := by
        by_contra hcon
        push_neg at hcon
        have h63 : shift.val.toNat = 63 := by omega
        rw [h63] at hrbound
        simp only [Nat.sub_self, pow_zero] at hrbound
        omega
      -- bounds for shift + 1
      have hb : -2 ^ (IScalarTy.I64.numBits - 1) ≤ shift.val + 1 ∧
          shift.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1) := by
        have hnb : (IScalarTy.I64).numBits = 64 := rfl
        simp only [hnb]
        constructor
        · omega
        · omega
      obtain ⟨sh, hadd, hsh_val⟩ := add_one_eq shift hsh0 hb
      have hbody := body_eq_cont l r shift hlt yl yr sh (by rw [hyl_eq]) (by rw [hyr_eq]) hadd
      rw [hbody]
      have hyl_nonneg : 0 ≤ yl.val := by rw [hyl_val]; exact Int.le_shiftRight_of_nonneg hl
      have hr_nonneg : 0 ≤ r.val := le_trans hl hlr
      have hyr_nonneg : 0 ≤ yr.val := by rw [hyr_val]; exact Int.le_shiftRight_of_nonneg hr_nonneg
      have hyl_le_yr : yl.val ≤ yr.val := by
        rw [hyl_val, hyr_val, Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
        omega
      have hyr_lt : yr.val < r.val := by
        rw [hyr_val, Int.shiftRight_eq_div_pow]
        omega
      have hsh_nonneg : (0 : ℤ) ≤ sh.val := by rw [hsh_val]; omega
      have hsh63' : sh.val ≤ 63 := by rw [hsh_val]; omega
      have hyr_bound : yr.val < (2 : ℤ) ^ (63 - sh.val.toNat) := by
        have key : (2 : ℤ) ^ (63 - shift.val.toNat)
            = 2 * 2 ^ (63 - sh.val.toNat) := by
          rw [show (63 - shift.val.toNat) = (63 - sh.val.toNat) + 1 by omega, pow_succ]
          ring
        rw [key] at hrbound
        rw [hyr_val, Int.shiftRight_eq_div_pow]
        have hshnat : sh.val.toNat = (shift.val + 1).toNat := by rw [hsh_val]
        omega
      have hrn : r.val ≤ (n : ℤ) := h_n
      have hyrn : yr.val ≤ ((yr.val.toNat : ℤ)) := by omega
      simp only [bind_ok]
      obtain ⟨b, hb, hbshift, hbshift0⟩ := ih yr.val.toNat (by omega) (yl, yr, sh) (by omega)
        hyl_nonneg hyl_le_yr hsh_nonneg hsh63' hyr_bound
      exact ⟨b, hb, hbshift, hbshift0⟩
    · -- done step: l ≥ r, combined with l ≤ r gives l = r
      have hle : r ≤ l := not_lt.mp hlt
      have hbody : Aegis.RangeBitwiseAnd.range_bitwise_and_loop.body l r shift
          = ok (ControlFlow.done (l, shift)) := by
        unfold Aegis.RangeBitwiseAnd.range_bitwise_and_loop.body
        rw [if_neg hlt]
      rw [hbody]
      simp only [bind_ok]
      exact ⟨(l, shift), rfl, by exact_mod_cast hsh63, hsh0⟩

/-- Left-shifting any value by a scalar less than 64 succeeds. -/
theorem shiftLeft_ok (l s : Std.I64) (hs0 : 0 ≤ s.val) (hs : s.val < 64) :
    ∃ t, l <<< s = ok t := by
  have hsge : (↑s : ℤ) ≥ 0 := hs0
  have h : l <<< s = l.shiftLeft_IScalar s := rfl
  rw [h, IScalar.shiftLeft_IScalar, if_pos hsge]
  unfold IScalar.shiftLeft
  have hlt : (IScalar.toNat s) < (IScalarTy.I64).numBits := by
    have hnb : (IScalarTy.I64).numBits = 64 := rfl
    rw [hnb]
    have hsval : (IScalar.toNat s : ℤ) = s.val := by
      show ((s.val.toNat : ℤ)) = s.val
      omega
    have : (IScalar.toNat s : ℤ) < (2 : ℤ) ^ 6 := by
      rw [hsval]; norm_num; omega
    exact_mod_cast this
  rw [if_pos hlt]
  exact ⟨_, rfl⟩

theorem spec_2 (left right : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647) :
    ∃ r : Std.I64, range_bitwise_and left right = ok r := by
  have hz : (0#i64).val = 0 := by decide
  have hzn : (0#i64).val.toNat = 0 := by rw [hz]; rfl
  have hr0 : (0 : ℤ) ≤ right.val := le_trans h_left h_order
  -- the loop terminates
  obtain ⟨b, hb, hbshift, hbshift0⟩ := loop_term right.val.toNat (left, right, 0#i64)
    (by show right.val ≤ right.val.toNat; omega)
    h_left h_order (by rw [hz]) (by rw [hz]; norm_num) (by
      rw [hzn]
      calc right.val ≤ 2147483647 := h_right
        _ < (2 : ℤ) ^ 63 := by norm_num)
  -- unfold the function
  obtain ⟨l, shift⟩ := b
  unfold Aegis.RangeBitwiseAnd.range_bitwise_and Aegis.RangeBitwiseAnd.range_bitwise_and_loop
  rw [hb]
  -- now goal: (l, shift) bind then l <<< shift = ok ...
  simp only [bind_ok]
  -- apply shiftLeft_ok
  have hsh0 : 0 ≤ shift.val := hbshift0
  have hsh64 : shift.val < 64 := by
    have : shift.val ≤ 63 := hbshift
    omega
  exact shiftLeft_ok l shift hsh0 hsh64

theorem spec_2_neg :
    ¬ (∀ (left right : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647), ∃ r : Std.I64, range_bitwise_and left right = ok r) := by
  sorry

/-- Whenever the function returns a result r, 0 <= r <= left, and therefore r <= right.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_3 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) :
    0 ≤ r.val ∧ r.val ≤ left.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r), 0 ≤ r.val ∧ r.val ≤ left.val) := by
  sorry

/-- Whenever the function returns a result r and left = right, r = left.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_4 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (h_eq : left = right) :
    r = left := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (h_eq : left = right), r = left) := by
  sorry

/-- Whenever the function returns a result r and there exists an integer k >= 0 such that left = 2^k and right < 2^(k+1), then r = left.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_5 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (k : Nat)
    (h_pow : left.val = (2 : Int) ^ k) (h_lt : right.val < (2 : Int) ^ (k + 1)) :
    r = left := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (k : Nat)
    (h_pow : left.val = (2 : Int) ^ k) (h_lt : right.val < (2 : Int) ^ (k + 1)), r = left) := by
  sorry

/-- Whenever the function returns a result r, there exists an integer k >= 0 such that r = (left div 2^k) * 2^k; that is, r is obtained from left by clearing all bits below some bit position.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_6 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) :
    ∃ k : Nat, r.val = (left.val / (2 : Int) ^ k) * (2 : Int) ^ k := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r), ∃ k : Nat, r.val = (left.val / (2 : Int) ^ k) * (2 : Int) ^ k) := by
  sorry

/-- Whenever the function returns a result r, r is a bitwise subset of both endpoints: (r bitwise AND left) = r and (r bitwise AND right) = r.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_7 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) :
    Int.land r.val left.val = r.val ∧ Int.land r.val right.val = r.val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r), Int.land r.val left.val = r.val ∧ Int.land r.val right.val = r.val) := by
  sorry

/-- Whenever the function returns a result r and left < right, let h be the largest bit position at which left and right differ, i.e. bit_h(left) != bit_h(right) and bit_b(left) = bit_b(right) for every b > h, where bit_b(y) = (y div 2^b) mod 2. Then bit_b(r) = bit_b(left) for every b > h, and bit_b(r) = 0 for every b <= h.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_8 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (h_lt : left.val < right.val) (h : Nat)
    (h_diff : bit h left.val ≠ bit h right.val)
    (h_max : ∀ b : Nat, h < b → bit b left.val = bit b right.val) :
    (∀ b : Nat, h < b → bit b r.val = bit b left.val) ∧
      ∀ b : Nat, b ≤ h → bit b r.val = 0 := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (h_lt : left.val < right.val) (h : Nat)
    (h_diff : bit h left.val ≠ bit h right.val)
    (h_max : ∀ b : Nat, h < b → bit b left.val = bit b right.val), (∀ b : Nat, h < b → bit b r.val = bit b left.val) ∧
      ∀ b : Nat, b ≤ h → bit b r.val = 0) := by
  sorry

/-- For every integer m with left <= m < right, whenever the function returns r on (left, right), r1 on (left, m), and r2 on (m+1, right), it holds that r = r1 bitwise AND r2.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_9 (left right m m1 r r1 r2 : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_m_left : left.val ≤ m.val) (h_m_right : m.val < right.val)
    (h_m1 : m1.val = m.val + 1)
    (h_res : range_bitwise_and left right = ok r)
    (h_res1 : range_bitwise_and left m = ok r1)
    (h_res2 : range_bitwise_and m1 right = ok r2) :
    r.val = Int.land r1.val r2.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (left right m m1 r r1 r2 : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_m_left : left.val ≤ m.val) (h_m_right : m.val < right.val)
    (h_m1 : m1.val = m.val + 1)
    (h_res : range_bitwise_and left right = ok r)
    (h_res1 : range_bitwise_and left m = ok r1)
    (h_res2 : range_bitwise_and m1 right = ok r2), r.val = Int.land r1.val r2.val) := by
  sorry

/-- For all integers a and b with left <= a <= b <= right, whenever the function returns r on (left, right) and s on (a, b), it holds that (r bitwise AND s) = r; in particular r <= s.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_10 (left right a b r s : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_a : left.val ≤ a.val) (h_ab : a.val ≤ b.val) (h_b : b.val ≤ right.val)
    (h_res : range_bitwise_and left right = ok r)
    (h_res' : range_bitwise_and a b = ok s) :
    Int.land r.val s.val = r.val ∧ r.val ≤ s.val := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (left right a b r s : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_a : left.val ≤ a.val) (h_ab : a.val ≤ b.val) (h_b : b.val ≤ right.val)
    (h_res : range_bitwise_and left right = ok r)
    (h_res' : range_bitwise_and a b = ok s), Int.land r.val s.val = r.val ∧ r.val ≤ s.val) := by
  sorry

/-- Whenever the function returns a result r, for every bit position b >= 0, if bit_b(r) = 0 then there exists an integer x with left <= x <= right such that bit_b(x) = 0, where bit_b(y) = (y div 2^b) mod 2.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_11 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) :
    ∀ b : Nat, bit b r.val = 0 → ∃ x : Int, left.val ≤ x ∧ x ≤ right.val ∧ bit b x = 0 := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r), ∀ b : Nat, bit b r.val = 0 → ∃ x : Int, left.val ≤ x ∧ x ≤ right.val ∧ bit b x = 0) := by
  sorry

end AegisSpec.RangeBitwiseAnd
