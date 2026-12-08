import Aegis.IsSameAfterReversals.Code.Funs
import Aeneas

/-
Proof of `spec_7` (a-number-after-a-double-reversal).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsSameAfterReversals.Code.ResultBind

/-!
# Helper lemmas for `Aegis.IsSameAfterReversals`

Reusable facts about the Aeneas `Std.Result`/`ITree.bind` machinery and the
`Std.I64` modulo operation, used to prove the specification lemmas.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.ResultBind

/-- Binding `ITree.bind` on a `ret` value reduces to applying the continuation. -/
theorem bind_ret_eq {α β : Type} (a : α)
    (f : α → Data.Coinductive.ITree Aeneas.Std.RustEffect β) :
    Data.Coinductive.ITree.bind (Data.Coinductive.ITree.ret a) f = f a := by
  rw [Data.Coinductive.ITree.bind.eq_1, Data.Coinductive.unfold_ret]

/-- The modulo operation on `Std.I64` by the literal `10` always succeeds and
yields a value whose integer value is `x.val % 10`, provided `x.val ≥ 0`. -/
theorem mod_ten_eq_ok (x : Std.I64) (h : 0 ≤ x.val) :
    ∃ v : IScalar IScalarTy.I64,
      (x % 10#i64 : Result (IScalar IScalarTy.I64)) = ok v ∧ v.val = x.val % 10 := by
  have hmod : (x % 10#i64 : Result (IScalar IScalarTy.I64)) = IScalar.rem x 10#i64 := rfl
  rw [hmod]
  unfold IScalar.rem
  rw [if_pos]
  · refine ⟨_, rfl, ?_⟩
    rw [IScalar.val, BitVec.toInt_srem]
    exact Int.tmod_eq_emod_of_nonneg h
  · exact (by decide : ((10#i64 : Std.I64).val != 0) = true)

end AegisSpec.ResultBind

end -- Aegis.IsSameAfterReversals.Code.ResultBind

/-!
# Specifications of `Aegis.IsSameAfterReversals.is_same_after_reversals`

LeetCode problem `a-number-after-a-double-reversal`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace AegisSpec.IsSameAfterReversals



def revAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc => if n = 0 then acc else revAux fuel (n / 10) (acc * 10 + n % 10)

def revNat (n : Nat) : Nat := revAux (n + 1) n 0

def rev (n : Int) : Int := (revNat n.toNat : Int)

def digitsAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc => if n = 0 then acc else digitsAux fuel (n / 10) (acc + 1)

def digitsNat (n : Nat) : Nat := if n = 0 then 1 else digitsAux (n + 1) n 0

def numDigits (n : Int) : Nat := digitsNat n.toNat

/-- The function returns a result r (it does not fail) and r = true if and only if rev(rev(num)) = num, where for a non-negative integer n, rev(n) is the integer obtained by writing n in decimal, reversing the order of the digits, and dropping any leading zeros (so rev(0) = 0).
  Preconditions: num is an I64 and 0 <= num <= 10^6. -/
theorem spec_1 (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6) :
    ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r ∧
      (r = true ↔ rev (rev num.val) = num.val) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6), ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r ∧
      (r = true ↔ rev (rev num.val) = num.val)) := by
  sorry

/-- The function returns a result r for every such num; in particular, it does not overflow, panic, or otherwise fail.
  Preconditions: num is an I64 and 0 <= num <= 10^6. -/
theorem spec_2 (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6) :
    ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6), ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r) := by
  sorry

/-- The function returns a result r and r = true if and only if num = 0 or the last decimal digit of num is nonzero (equivalently, num mod 10 != 0).
  Preconditions: num is an I64 and 0 <= num <= 10^6. -/
theorem spec_3 (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6) :
    ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r ∧
      (r = true ↔ (num.val = 0 ∨ num.val % 10 ≠ 0)) := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6), ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r ∧
      (r = true ↔ (num.val = 0 ∨ num.val % 10 ≠ 0))) := by
  sorry

/-- The function returns a result r and r = true if and only if d(rev(num)) = d(num), where rev reverses decimal digits and drops leading zeros as in spec_1, and d(n) is the number of decimal digits of n with d(0) = 1.
  Preconditions: num is an I64 and 0 <= num <= 10^6. -/
theorem spec_4 (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6) :
    ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r ∧
      (r = true ↔ numDigits (rev num.val) = numDigits num.val) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (num : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6), ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals num = ok r ∧
      (r = true ↔ numDigits (rev num.val) = numDigits num.val)) := by
  sorry

/-- Let x = 10 * num. The function returns a result r on input x, and r = true if and only if num = 0.
  Preconditions: num is an I64 and 0 <= num <= 100000. -/
theorem spec_5 (num x : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 100000)
    (hx : x.val = 10 * num.val) :
    ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals x = ok r ∧
      (r = true ↔ num.val = 0) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (num x : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 100000)
    (hx : x.val = 10 * num.val), ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals x = ok r ∧
      (r = true ↔ num.val = 0)) := by
  sorry

/-- Let x = 10 * num + digit. The function returns a result r on input x, and r = true.
  Preconditions: num is an I64, 0 <= num <= 99999, and digit is an integer with 1 <= digit <= 9. -/
theorem spec_6 (num x : Std.I64) (digit : Int) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 99999)
    (hdlo : 1 ≤ digit) (hdhi : digit ≤ 9) (hx : x.val = 10 * num.val + digit) :
    ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals x = ok r ∧ r = true := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (num x : Std.I64) (digit : Int) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 99999)
    (hdlo : 1 ≤ digit) (hdhi : digit ≤ 9) (hx : x.val = 10 * num.val + digit), ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals x = ok r ∧ r = true) := by
  sorry

/-- For a positive `n`, the last decimal digit of `revAux fuel n acc` is nonzero,
regardless of the accumulator and fuel. This is because that last digit is the
leading (most significant) digit of `n`, which is nonzero for `n ≥ 1`. -/
theorem revAux_last_digit_ne_zero :
    ∀ (n : Nat), 1 ≤ n → ∀ (fuel acc : Nat), n ≤ fuel → revAux fuel n acc % 10 ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn fuel acc hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      rw [revAux]
      split
      · rename_i h; exact absurd h (by omega)
      · -- revAux f (n/10) (acc*10 + n%10)
        by_cases h10 : n / 10 = 0
        · -- n is a single digit 1..9
          have hnlt : n < 10 := by omega
          rw [h10]
          -- revAux f 0 x = x for any f
          have hred : revAux f 0 (acc * 10 + n % 10) = acc * 10 + n % 10 := by
            cases f with
            | zero => rfl
            | succ g => rfl
          rw [hred]
          have heq : (acc * 10 + n % 10) % 10 = n % 10 := by omega
          rw [heq]
          have : n % 10 = n := Nat.mod_eq_of_lt hnlt
          rw [this]; omega
        · -- n / 10 ≥ 1, recurse on n/10 which is smaller
          have hpos : 1 ≤ n / 10 := by omega
          have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by norm_num)
          -- n ≥ 10 hence f ≥ 9 ≥ 1, and n/10 ≤ f
          have hf : n / 10 ≤ f := by omega
          exact ih (n / 10) hlt hpos f (acc * 10 + n % 10) hf

/-- Let x = rev(num), where rev reverses decimal digits and drops leading zeros as in spec_1. The function returns a result r on input x, and r = true.
  Preconditions: num is an I64 and 0 <= num <= 10^6. -/
theorem spec_7 (num x : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6)
    (hx : x.val = rev num.val) :
    ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals x = ok r ∧ r = true := by
  set n := num.val.toNat with hn
  have hn_eq : (n : Int) = num.val := Int.toNat_of_nonneg hlo
  -- `rev num.val` is a nonnegative integer (it is `(revNat n : Int)`)
  have hrev_nonneg : 0 ≤ rev num.val := by
    unfold rev revNat; positivity
  have hx_nonneg : 0 ≤ x.val := by rw [hx]; exact hrev_nonneg
  -- if n = 0 then x = 0
  have hn_zero_imp : n = 0 → x = 0#i64 := by
    intro hn0
    have hnum0 : num.val = 0 := by
      have h0 : (n : Int) = 0 := by rw [hn0]; rfl
      omega
    have hxval : x.val = 0 := by
      rw [hx]
      have : rev num.val = 0 := by
        unfold rev revNat
        rw [hnum0]
        rfl
      rw [this]
    exact IScalar.val_eq_imp x (0#i64) (by rw [hxval]; rfl)
  by_cases hx0 : x = 0#i64
  · -- x = 0: the function returns ok true
    unfold Aegis.IsSameAfterReversals.is_same_after_reversals
    simp only [hx0]
    exact ⟨true, rfl, rfl⟩
  · -- x ≠ 0, so n ≥ 1
    -- the last digit of x is nonzero
    have hlast : x.val % 10 ≠ 0 := by
      have hnpos : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact absurd (hn_zero_imp h) hx0
        · exact h
      have key : revAux (n + 1) n 0 % 10 ≠ 0 :=
        revAux_last_digit_ne_zero n hnpos (n + 1) 0 (by omega)
      -- x.val = rev num.val = (revNat n : Int), and revNat n = revAux (n+1) n 0
      have hval : x.val = ((revAux (n + 1) n 0 : Nat) : Int) := by
        rw [hx]; rfl
      rw [hval]
      -- ((m : Int)) % 10 ≠ 0 from m % 10 ≠ 0
      have : ((revAux (n + 1) n 0 : Nat) : Int) % 10 = ((revAux (n + 1) n 0 % 10 : Nat) : Int) := by
        push_cast; ring
      rw [this]
      exact_mod_cast key
    -- unfold the function
    unfold Aegis.IsSameAfterReversals.is_same_after_reversals
    rw [if_neg hx0]
    -- reduce the modulo operation to an `ok`
    obtain ⟨v, hv_mod, hv_val⟩ := AegisSpec.ResultBind.mod_ten_eq_ok x hx_nonneg
    -- rewrite the bind and reduce it
    have hbind :
        (do let i ← x % 10#i64
            ok (i != 0#i64) : Result Bool) = ok (decide (v != 0#i64)) := by
      rw [hv_mod]
      exact Std.pure_bind v fun i => ok (i != 0#i64)
    rw [hbind]
    refine ⟨decide (v != 0#i64), rfl, ?_⟩
    -- show (v != 0) = true, i.e. v ≠ 0
    have hv_ne : ¬ (v = 0#i64) := by
      intro hcontra
      apply hlast
      rw [← hv_val, hcontra]
      simp
    simpa using hv_ne

theorem spec_7_neg :
    ¬ (∀ (num x : Std.I64) (hlo : 0 ≤ num.val) (hhi : num.val ≤ 10 ^ 6)
    (hx : x.val = rev num.val), ∃ r, Aegis.IsSameAfterReversals.is_same_after_reversals x = ok r ∧ r = true) := by
  sorry

/-- If (num1 = 0 if and only if num2 = 0) and the last decimal digit of num1 equals the last decimal digit of num2, then the function returns the same Boolean value on num1 and num2 (if it returns r1 on num1 and r2 on num2, then r1 = r2).
  Preconditions: num1 and num2 are I64 values with 0 <= num1 <= 10^6 and 0 <= num2 <= 10^6. -/
theorem spec_8 (num1 num2 : Std.I64) (h1lo : 0 ≤ num1.val) (h1hi : num1.val ≤ 10 ^ 6)
    (h2lo : 0 ≤ num2.val) (h2hi : num2.val ≤ 10 ^ 6)
    (hzero : (num1.val = 0 ↔ num2.val = 0)) (hdigit : num1.val % 10 = num2.val % 10) :
    ∀ r1 r2, Aegis.IsSameAfterReversals.is_same_after_reversals num1 = ok r1 →
      Aegis.IsSameAfterReversals.is_same_after_reversals num2 = ok r2 → r1 = r2 := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (num1 num2 : Std.I64) (h1lo : 0 ≤ num1.val) (h1hi : num1.val ≤ 10 ^ 6)
    (h2lo : 0 ≤ num2.val) (h2hi : num2.val ≤ 10 ^ 6)
    (hzero : (num1.val = 0 ↔ num2.val = 0)) (hdigit : num1.val % 10 = num2.val % 10), ∀ r1 r2, Aegis.IsSameAfterReversals.is_same_after_reversals num1 = ok r1 →
      Aegis.IsSameAfterReversals.is_same_after_reversals num2 = ok r2 → r1 = r2) := by
  sorry

end AegisSpec.IsSameAfterReversals
