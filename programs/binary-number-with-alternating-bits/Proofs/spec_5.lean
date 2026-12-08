import Aegis.HasAlternatingBits.Code.Funs

/-
Proof of `spec_5` (binary-number-with-alternating-bits).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.HasAlternatingBits.Code.AltBitsDev

namespace Dev

open Aeneas Aeneas.Std Result ControlFlow



/-! ## Scalar reduction lemmas -/

lemma mod2_reduces (x : Aeneas.Std.I64) :
    ∃ z : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64,
      x % (2#i64) = ok z ∧ (z : ℤ) = (x.val).tmod 2 := by
  rw [show x % (2#i64) = Aeneas.Std.IScalar.rem x (2#i64) from rfl,
      Aeneas.Std.IScalar.rem.eq_1]
  have hcond : (((2#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) : ℤ) != 0) = true := by
    decide
  rw [if_pos hcond]
  refine ⟨_, rfl, ?_⟩
  show (x.bv.srem ((2#i64 : Aeneas.Std.I64).bv#iscalar)).toInt = (x.bv.toInt).tmod 2
  rw [BitVec.toInt_srem]
  congr 1

lemma div2_reduces (x : Aeneas.Std.I64) :
    ∃ z : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64,
      x / (2#i64) = ok z ∧ (z : ℤ) = (x.val).tdiv 2 := by
  rw [show x / (2#i64) = Aeneas.Std.IScalar.div x (2#i64) from rfl,
      Aeneas.Std.IScalar.div.eq_1]
  have hcond : (((2#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) : ℤ) != 0) = true := by
    decide
  rw [if_pos hcond]
  have hne : ¬(decide ((x.val : ℤ) = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64) &&
      decide (((2#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) : ℤ) = -1)) = true := by
    have : decide (((2#i64 : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) : ℤ) = -1) = false := by
      decide
    simp [this]
  rw [if_pos hne]
  refine ⟨_, rfl, ?_⟩
  show (x.bv.sdiv ((2#i64 : Aeneas.Std.I64).bv#iscalar)).toInt = (x.bv.toInt).tdiv 2
  apply BitVec.toInt_sdiv_of_ne_or_ne
  right
  decide

/-! ## Expansion of `has_alternating_bits` -/

lemma has_alt_eq_bind (n : Aeneas.Std.I64) :
    Aegis.HasAlternatingBits.has_alternating_bits n =
      Aeneas.Std.bind (n % (2#i64))
        (fun prev => Aeneas.Std.bind (n / (2#i64))
          (fun x => Aegis.HasAlternatingBits.has_alternating_bits_loop x prev)) := rfl

/-! ## Loop unfolding -/

lemma body_eq (x prev : Aeneas.Std.I64) :
    Aegis.HasAlternatingBits.has_alternating_bits_loop.body x prev
      = (do
        if x > 0#i64 then
          let cur ← x % 2#i64
          if cur = prev then ok (ControlFlow.done false)
          else let x1 ← x / 2#i64
               ok (ControlFlow.cont (x1, cur))
        else ok (ControlFlow.done true)) := rfl

lemma loop_step (x prev : Aeneas.Std.I64) :
    Aegis.HasAlternatingBits.has_alternating_bits_loop x prev =
      Aeneas.Std.bind (Aegis.HasAlternatingBits.has_alternating_bits_loop.body x prev)
        (fun r => match r with
            | ControlFlow.cont y => Aegis.HasAlternatingBits.has_alternating_bits_loop y.1 y.2
            | ControlFlow.done x => ok x) := by
  unfold Aegis.HasAlternatingBits.has_alternating_bits_loop
  rw [Aeneas.Std.loop.eq_1]
  congr 1
  funext r
  cases r with
  | cont y => rfl
  | done x => rfl

/-! ## Helper values -/

def bit2 (x : Aeneas.Std.I64) : Aeneas.Std.I64 :=
  Aeneas.Std.I64.ofInt (x.val.tmod 2) (by
    have hcmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := by decide
    have hcmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
    rw [hcmin, hcmax]
    have h1 : -2 ≤ x.val.tmod 2 := by
      rcases Int.tmod_two_eq x.val with h | h | h <;> omega
    have h2 : x.val.tmod 2 ≤ 2 := by
      rcases Int.tmod_two_eq x.val with h | h | h <;> omega
    omega)

lemma bit2_val (x : Aeneas.Std.I64) : (bit2 x).val = x.val.tmod 2 := by
  have hcmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := by decide
  have hcmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
  have hb : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ x.val.tmod 2 ∧
      x.val.tmod 2 ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 := by
    rw [hcmin, hcmax]
    have h1 : -2 ≤ x.val.tmod 2 := by
      rcases Int.tmod_two_eq x.val with h | h | h <;> omega
    have h2 : x.val.tmod 2 ≤ 2 := by
      rcases Int.tmod_two_eq x.val with h | h | h <;> omega
    omega
  unfold bit2 Aeneas.Std.I64.ofInt Aeneas.Std.IScalar.ofInt
  exact IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 (x.val.tmod 2) hb)

lemma tdiv2_bounds (a : ℤ) (hlo : -2 ^ 63 ≤ a) (hhi : a ≤ 2 ^ 63 - 1) :
    -(2 ^ 62) ≤ a.tdiv 2 ∧ a.tdiv 2 ≤ 2 ^ 62 := by
  have hlo' : a.tdiv 2 * 2 ≤ a + (if 0 ≤ a then 0 else 1) := by
    have := Int.tdiv_mul_le a (b := 2) (by norm_num)
    simpa using this
  have hhi' : a < (a.tdiv 2 + 1) * 2 := by
    have := Int.lt_tdiv_add_one_mul_self a (b := 2) (by norm_num)
    simpa using this
  split_ifs at hlo' with hpos
  · constructor <;> omega
  · constructor <;> omega

def halfVal (x : Aeneas.Std.I64) : Aeneas.Std.I64 :=
  Aeneas.Std.I64.ofInt (x.val.tdiv 2) (by
    have hcmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := by decide
    have hcmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
    rw [hcmin, hcmax]
    have hmin : -(2 ^ (64 - 1)) ≤ x.val := @BitVec.le_toInt 64 x.bv
    have hmax : x.val < 2 ^ (64 - 1) := @BitVec.toInt_lt 64 x.bv
    have hb1 : -2 ^ 63 ≤ x.val := by omega
    have hb2 : x.val ≤ 2 ^ 63 - 1 := by omega
    have := tdiv2_bounds x.val hb1 hb2
    omega)

lemma halfVal_val (x : Aeneas.Std.I64) : (halfVal x).val = x.val.tdiv 2 := by
  have hcmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := by decide
  have hcmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
  have hb : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 ≤ x.val.tdiv 2 ∧
      x.val.tdiv 2 ≤ Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 := by
    rw [hcmin, hcmax]
    have hmin : -(2 ^ (64 - 1)) ≤ x.val := @BitVec.le_toInt 64 x.bv
    have hmax : x.val < 2 ^ (64 - 1) := @BitVec.toInt_lt 64 x.bv
    have hb1 : -2 ^ 63 ≤ x.val := by omega
    have hb2 : x.val ≤ 2 ^ 63 - 1 := by omega
    have := tdiv2_bounds x.val hb1 hb2
    omega
  unfold halfVal Aeneas.Std.I64.ofInt Aeneas.Std.IScalar.ofInt
  exact IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 (x.val.tdiv 2) hb)

/-! ## Characterization of the loop -/

/-- Predicate: `x` has alternating bits relative to the previous bit `prev`. -/
def AltBits (x prev : Aeneas.Std.I64) : Prop :=
  if x ≤ 0#i64 then True
  else x.val.tmod 2 ≠ prev.val ∧ AltBits (halfVal x) (bit2 x)
termination_by x.val.toNat
decreasing_by
  · show (halfVal x).val.toNat < x.val.toNat
    rename_i hguard
    have h0 : 0 < x.val := by
      have hlt : (0#i64 : Aeneas.Std.I64) < x := lt_of_not_ge hguard
      have hval0 : (0#i64 : Aeneas.Std.I64).val = 0 := by decide
      have h := (IScalar.lt_equiv (0#i64 : Aeneas.Std.I64) x)
      rw [hval0] at h
      exact h.mp hlt
    rw [halfVal_val]
    have hmin : -(2 ^ (64 - 1)) ≤ x.val := @BitVec.le_toInt 64 x.bv
    have hmax : x.val < 2 ^ (64 - 1) := @BitVec.toInt_lt 64 x.bv
    have htd : x.val.tdiv 2 = x.val / 2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
    omega

lemma bit2_mod (x : Aeneas.Std.I64) : ok (bit2 x) = x % (2#i64) := by
  obtain ⟨z, hz, hval⟩ := mod2_reduces x
  rw [hz]
  have : bit2 x = z := by
    apply IScalar.val_eq_imp
    show (bit2 x).val = (z : ℤ)
    rw [bit2_val, hval]
  rw [this]

lemma halfVal_div (x : Aeneas.Std.I64) : ok (halfVal x) = x / (2#i64) := by
  obtain ⟨z, hz, hval⟩ := div2_reduces x
  rw [hz]
  have : halfVal x = z := by
    apply IScalar.val_eq_imp
    show (halfVal x).val = (z : ℤ)
    rw [halfVal_val, hval]
  rw [this]

lemma loop_eq_ok_true_iff_aux (n : ℕ) :
    ∀ x prev : Aeneas.Std.I64, x.val.toNat = n →
      (Aegis.HasAlternatingBits.has_alternating_bits_loop x prev = ok true ↔ AltBits x prev) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x prev hx
    rw [loop_step x prev, body_eq x prev]
    by_cases hpos : (0#i64 : Aeneas.Std.I64) < x
    · -- x > 0 case
      rw [if_pos hpos]
      -- reduce the outer bind over the result of `x % 2`
      rw [← bit2_mod x, Aeneas.Std.pure_bind]
      -- now the condition `bit2 x = prev`
      have hval_eq : (bit2 x).val = x.val.tmod 2 := bit2_val x
      by_cases hcur : (bit2 x = prev)
      · -- cur = prev → ok (done false), never ok true; AltBits false
        rw [if_pos hcur, Aeneas.Std.pure_bind]
        -- goal: (ok false = ok true) ↔ AltBits x prev
        show (ok false = ok true) ↔ AltBits x prev
        constructor
        · intro hcontra
          simp at hcontra
        · intro hAlt
          -- derive contradiction from AltBits: right disjunct needs ≠, but cur = prev
          unfold AltBits at hAlt
          rw [if_neg (not_le.mpr hpos)] at hAlt
          have hpeq : x.val.tmod 2 = prev.val := by
            rw [← hval_eq, hcur]
          exact absurd hpeq hAlt.1
      · -- cur ≠ prev → recurse on halfVal/bit2
        rw [if_neg hcur]
        -- reduce inner bind over x / 2 to halfVal x
        rw [← halfVal_div x, Aeneas.Std.pure_bind, Aeneas.Std.pure_bind]
        -- goal: (loop (halfVal x) (bit2 x) = ok true) ↔ AltBits x prev
        have hlt : (halfVal x).val.toNat < n := by
          rw [← hx, halfVal_val]
          have h0 : 0 < x.val := by
            have hval0 : (0#i64 : Aeneas.Std.I64).val = 0 := by decide
            have h := (IScalar.lt_equiv (0#i64 : Aeneas.Std.I64) x)
            rw [hval0] at h
            exact h.mp hpos
          have hmin : -(2 ^ (64 - 1)) ≤ x.val := @BitVec.le_toInt 64 x.bv
          have hmax : x.val < 2 ^ (64 - 1) := @BitVec.toInt_lt 64 x.bv
          have htd : x.val.tdiv 2 = x.val / 2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
          omega
        rw [ih (halfVal x).val.toNat hlt (halfVal x) (bit2 x) rfl]
        -- now goal: AltBits (halfVal x) (bit2 x) ↔ AltBits x prev
        conv_rhs => rw [AltBits]
        rw [if_neg (not_le.mpr hpos)]
        constructor
        · intro hAlt
          have hne : x.val.tmod 2 ≠ prev.val := by
            rw [← hval_eq]
            intro heq
            exact hcur (IScalar.val_eq_imp (bit2 x) prev heq)
          exact ⟨hne, hAlt⟩
        · intro ⟨_, hrec⟩
          exact hrec
    · -- x ≤ 0 case
      have hle : x ≤ 0#i64 := not_lt.mp hpos
      rw [if_neg hpos]
      -- else branch: ok (done true), bind gives ok true (definitionally)
      have hAlt : AltBits x prev := by
        unfold AltBits
        rw [if_pos hle]; trivial
      constructor
      · intro _; exact hAlt
      · intro _
        exact Aeneas.Std.pure_bind _ _

lemma loop_eq_ok_true_iff (x prev : Aeneas.Std.I64) :
    Aegis.HasAlternatingBits.has_alternating_bits_loop x prev = ok true ↔ AltBits x prev :=
  loop_eq_ok_true_iff_aux x.val.toNat x prev rfl

end Dev

end -- Aegis.HasAlternatingBits.Code.AltBitsDev

/-!
# Specifications of `Aegis.HasAlternatingBits.has_alternating_bits`

LeetCode problem `binary-number-with-alternating-bits`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.HasAlternatingBits

  def bitAt (m : ℤ) (i : ℕ) : ℤ := (m / (2 : ℤ) ^ i) % 2

  def IsBitLength (m : ℤ) (k : ℕ) : Prop :=
    0 < k ∧ (2 : ℤ) ^ (k - 1) ≤ m ∧ m < (2 : ℤ) ^ k

  def AlternatesUpTo (m : ℤ) (k : ℕ) : Prop :=
    ∀ i : ℕ, i + 1 < k → bitAt m i ≠ bitAt m (i + 1)

  def HasAlternatingDigits (m : ℤ) : Prop :=
    ∀ k : ℕ, IsBitLength m k → AlternatesUpTo m k

  def pow2DivThree (k : ℕ) : ℤ := ((2 : ℤ) ^ (k + 1)) / 3

  lemma i64_val_bounds (n : Aeneas.Std.I64) : -2 ^ 63 ≤ n.val ∧ n.val ≤ 2 ^ 63 - 1 := by
    have h1 := @BitVec.le_toInt 64 n.bv
    have h2 := @BitVec.toInt_lt 64 n.bv
    simp only [Aeneas.Std.IScalar.val] at h1 h2 ⊢
    norm_num at h1 h2 ⊢
    omega

  def i64OfInt (x : ℤ) (h : -2 ^ 63 ≤ x ∧ x ≤ 2 ^ 63 - 1) : Aeneas.Std.I64 :=
    Aeneas.Std.I64.ofInt x (by
      have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := by decide
      have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
      omega)

  def halfI64 (n : Aeneas.Std.I64) : Aeneas.Std.I64 :=
    i64OfInt (n.val / 2) (by
      have hb := i64_val_bounds n
      omega)

  def doubleI64 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : 2 * n.val ≤ 2 ^ 31 - 1) :
      Aeneas.Std.I64 :=
    i64OfInt (2 * n.val) (by omega)

  /-- The call has_alternating_bits n returns a result r (it does not fail), and r = true if and only if the following holds: let k be the unique positive integer with 2^(k-1) <= n < 2^k, and for 0 <= i < k let bit_i = (n / 2^i) mod 2 (integer division and remainder). Then for every i with 0 <= i < k-1, bit_i != bit_{i+1}.
    Preconditions: 1 <= n <= 2^31 - 1. -/
  theorem spec_1 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1) :
      ∃ r, Aegis.HasAlternatingBits.has_alternating_bits n = ok r ∧
        (r = true ↔ HasAlternatingDigits n.val) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1), ∃ r, Aegis.HasAlternatingBits.has_alternating_bits n = ok r ∧
          (r = true ↔ HasAlternatingDigits n.val)) := by
    sorry

  /-- The call has_alternating_bits n returns a result of type Bool; it does not fail.
    Preconditions: 1 <= n <= 2^31 - 1. -/
  theorem spec_2 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1) :
      ∃ r, Aegis.HasAlternatingBits.has_alternating_bits n = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1), ∃ r, Aegis.HasAlternatingBits.has_alternating_bits n = ok r) := by
    sorry

  /-- The call has_alternating_bits n returns true.
    Preconditions: n = 1. -/
  theorem spec_3 (n : Aeneas.Std.I64) (hn : n.val = 1) :
      Aegis.HasAlternatingBits.has_alternating_bits n = ok true := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (hn : n.val = 1), Aegis.HasAlternatingBits.has_alternating_bits n = ok true) := by
    sorry

  /-- The call has_alternating_bits n returns false.
    Preconditions: n = 3. -/
  theorem spec_4 (n : Aeneas.Std.I64) (hn : n.val = 3) :
      Aegis.HasAlternatingBits.has_alternating_bits n = ok false := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (hn : n.val = 3), Aegis.HasAlternatingBits.has_alternating_bits n = ok false) := by
    sorry

  /-- If has_alternating_bits n returns true, then has_alternating_bits (n / 2) returns a result equal to true, where n / 2 is integer division.
    Preconditions: 2 <= n <= 2^31 - 1. -/
  theorem spec_5 (n : Aeneas.Std.I64) (h1 : 2 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
      (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true) :
      ∃ r, Aegis.HasAlternatingBits.has_alternating_bits (halfI64 n) = ok r ∧ r = true := by
    -- `halfI64 n = halfVal n` since both have value `n.val / 2`.
    have hhalf_val : (halfI64 n).val = n.val / 2 := by
      have hb : -2 ^ 63 ≤ n.val / 2 ∧ n.val / 2 ≤ 2 ^ 63 - 1 := by
        have := i64_val_bounds n; omega
      unfold halfI64 i64OfInt Aeneas.Std.I64.ofInt Aeneas.Std.IScalar.ofInt
      exact IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 (n.val / 2) hb)
    have hhalf : halfI64 n = Dev.halfVal n := by
      apply IScalar.val_eq_imp
      rw [hhalf_val, Dev.halfVal_val]
      exact (Int.tdiv_eq_ediv_of_nonneg (by omega)).symm
    -- expand `has_alternating_bits n` to the loop over `halfVal n` / `bit2 n`.
    have hexp : Aegis.HasAlternatingBits.has_alternating_bits n =
        Aegis.HasAlternatingBits.has_alternating_bits_loop (Dev.halfVal n) (Dev.bit2 n) := by
      rw [Dev.has_alt_eq_bind n, ← Dev.bit2_mod n, Aeneas.Std.pure_bind,
          ← Dev.halfVal_div n, Aeneas.Std.pure_bind]
    rw [hexp] at h
    -- from h, get AltBits (halfVal n) (bit2 n).
    rw [Dev.loop_eq_ok_true_iff] at h
    -- since halfVal n > 0, unfold AltBits to the recursive case.
    have hpos : (0#i64 : Aeneas.Std.I64) < Dev.halfVal n := by
      have hval0 : (0#i64 : Aeneas.Std.I64).val = 0 := by decide
      have hv : (Dev.halfVal n).val = n.val / 2 := by
        rw [Dev.halfVal_val]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
      have h := (IScalar.lt_equiv (0#i64 : Aeneas.Std.I64) (Dev.halfVal n))
      have hlt : (0#i64 : Aeneas.Std.I64).val < (Dev.halfVal n).val := by
        rw [hval0, hv]; omega
      exact h.mp hlt
    unfold Dev.AltBits at h
    rw [if_neg (not_le.mpr hpos)] at h
    -- now h : AltBits (halfVal (halfVal n)) (bit2 (halfVal n)) (roughly)
    -- expand `has_alternating_bits (halfI64 n)`.
    refine ⟨true, ?_, rfl⟩
    have hexp2 : Aegis.HasAlternatingBits.has_alternating_bits (halfI64 n) =
        Aegis.HasAlternatingBits.has_alternating_bits_loop
          (Dev.halfVal (halfI64 n)) (Dev.bit2 (halfI64 n)) := by
      rw [Dev.has_alt_eq_bind (halfI64 n), ← Dev.bit2_mod (halfI64 n),
          Aeneas.Std.pure_bind, ← Dev.halfVal_div (halfI64 n), Aeneas.Std.pure_bind]
    rw [hexp2, Dev.loop_eq_ok_true_iff]
    -- need AltBits (halfVal (halfI64 n)) (bit2 (halfI64 n))
    rw [hhalf]
    exact h.2

  theorem spec_5_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 2 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
        (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true), ∃ r, Aegis.HasAlternatingBits.has_alternating_bits (halfI64 n) = ok r ∧ r = true) := by
    sorry

  /-- If has_alternating_bits n returns true, then has_alternating_bits (2*n) returns a result equal to true.
    Preconditions: 1 <= n, n is odd, and 2*n <= 2^31 - 1. -/
  theorem spec_6 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val)
      (hodd : ∃ q : ℤ, n.val = 2 * q + 1) (h2 : 2 * n.val ≤ 2 ^ 31 - 1)
      (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true) :
      ∃ r, Aegis.HasAlternatingBits.has_alternating_bits (doubleI64 n h1 h2) = ok r ∧
        r = true := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val)
        (hodd : ∃ q : ℤ, n.val = 2 * q + 1) (h2 : 2 * n.val ≤ 2 ^ 31 - 1)
        (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true), ∃ r, Aegis.HasAlternatingBits.has_alternating_bits (doubleI64 n h1 h2) = ok r ∧
          r = true) := by
    sorry

  /-- If has_alternating_bits n returns true, then for every i with 0 <= i <= k-3, where k is the unique positive integer with 2^(k-1) <= n < 2^k, we have ((n / 2^i) mod 2) = ((n / 2^(i+2)) mod 2).
    Preconditions: 1 <= n <= 2^31 - 1. -/
  theorem spec_7 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
      (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true) :
      ∀ k : ℕ, IsBitLength n.val k → ∀ i : ℕ, i + 3 ≤ k → bitAt n.val i = bitAt n.val (i + 2) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
        (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true), ∀ k : ℕ, IsBitLength n.val k → ∀ i : ℕ, i + 3 ≤ k → bitAt n.val i = bitAt n.val (i + 2)) := by
    sorry

  /-- If has_alternating_bits n returns true, then there exists an integer k with 1 <= k <= 31 such that 2^(k-1) <= n < 2^k and n = floor(2^(k+1) / 3), where floor is the greatest integer not exceeding the rational value.
    Preconditions: 1 <= n <= 2^31 - 1. -/
  theorem spec_8 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
      (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true) :
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 31 ∧ IsBitLength n.val k ∧ n.val = pow2DivThree k := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
        (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true), ∃ k : ℕ, 1 ≤ k ∧ k ≤ 31 ∧ IsBitLength n.val k ∧ n.val = pow2DivThree k) := by
    sorry

  /-- If has_alternating_bits n returns true, then n <= 1431655765.
    Preconditions: 1 <= n <= 2^31 - 1. -/
  theorem spec_9 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
      (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true) :
      n.val ≤ 1431655765 := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
        (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true), n.val ≤ 1431655765) := by
    sorry

  end AegisSpec.HasAlternatingBits
