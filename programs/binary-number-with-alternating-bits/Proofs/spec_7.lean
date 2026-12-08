import Aegis.HasAlternatingBits.Code.Funs

/-
Proof of `spec_7` (binary-number-with-alternating-bits).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.HasAlternatingBits.Helpers

/-!
# Helper lemmas for `Aegis.HasAlternatingBits.has_alternating_bits`

Value-level bridging of the IScalar arithmetic operations, and a characterization
of `has_alternating_bits_loop` in terms of the alternating-bits predicate.
-/

open Aeneas Aeneas.Std Result Data.Coinductive

namespace Aegis.HasAlternatingBits.Helpers

/-- Value of `x % 2` as an integer. -/
lemma mod_val (x : Aeneas.Std.I64) :
    (x % 2#i64) = ok (⟨x.bv.srem (2:BitVec 64)⟩ : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) :=
  rfl

/-- Value of `x / 2#i64` as an integer. -/
lemma div_val (x : Aeneas.Std.I64) :
    (x / 2#i64) = ok (⟨x.bv.sdiv (2:BitVec 64)⟩ : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) := by
  rw [show (x / 2#i64) = Aeneas.Std.IScalar.div x (2#i64) from rfl]
  simp only [Aeneas.Std.IScalar.div]
  have hy : ((2#i64 : Aeneas.Std.I64).val : ℤ) = 2 := by decide
  rw [if_pos (by rw [hy]; decide), if_pos (by rw [hy]; norm_num)]
  have hb : (2#i64 : Aeneas.Std.I64).bv = (2 : BitVec 64) := by decide
  rw [hb]

lemma i64_val_bounds_lt (x : Aeneas.Std.I64) : x.val ≤ 2 ^ 63 - 1 := by
  have h2 := @BitVec.toInt_lt 64 x.bv
  show x.bv.toInt ≤ 2 ^ 63 - 1
  norm_num at h2 ⊢
  omega

/-- The integer value of `x % 2#i64`, valid for `0 ≤ x.val`. -/
lemma mod_valInt (x : Aeneas.Std.I64) (ha : (0 : ℤ) ≤ x.val) :
    (⟨x.bv.srem (2:BitVec 64)⟩ : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64).val = x.val % 2 := by
  show (x.bv.srem (2:BitVec 64)).toInt = x.val % 2
  rw [BitVec.toInt_srem]
  exact Int.tmod_eq_emod_of_nonneg ha

/-- The integer value of `x / 2#i64`, valid for `0 ≤ x.val ≤ 2^31 - 1`. -/
lemma div_valInt (x : Aeneas.Std.I64) (ha : (0 : ℤ) ≤ x.val) (hb : x.val ≤ 2 ^ 31 - 1) :
    (⟨x.bv.sdiv (2:BitVec 64)⟩ : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64).val = x.val / 2 := by
  show (x.bv.sdiv (2:BitVec 64)).toInt = x.val / 2
  rw [BitVec.toInt_sdiv]
  have h2 : BitVec.toInt (2 : BitVec 64) = 2 := by decide
  rw [h2]
  show (x.val.tdiv 2).bmod ((2:ℕ) ^ 64) = x.val / 2
  rw [Int.tdiv_eq_ediv_of_nonneg ha]
  have hbig : ((2:ℕ) ^ 64 : ℤ) = (18446744073709551616 : ℤ) := by norm_num
  have hlt : x.val / 2 < ((2:ℕ) ^ 64 : ℤ) := by
    rw [hbig]; have := i64_val_bounds_lt x; omega
  have hmod_lt : x.val / 2 % ((2:ℕ) ^ 64 : ℤ) < (((2:ℕ) ^ 64 : ℤ) + 1) / 2 := by
    have he := Int.emod_eq_of_lt (Int.ediv_nonneg ha (by norm_num)) hlt
    rw [he]; omega
  rw [Int.bmod_eq_emod_of_lt hmod_lt]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg ha (by norm_num)) hlt

/-- `bitAt m i := (m / 2^i) % 2`. -/
def bitAt (m : ℤ) (i : ℕ) : ℤ := (m / (2 : ℤ) ^ i) % 2

/-- Shifting the bit index relates division by 2. -/
lemma bitAt_div_two (x : ℤ) (hx : 0 ≤ x) (i : ℕ) :
    bitAt (x / 2) i = bitAt x (i + 1) := by
  unfold bitAt
  have : x / 2 / (2 : ℤ) ^ i = x / (2 : ℤ) ^ (i + 1) := by
    rw [pow_succ, mul_comm]
    exact Int.ediv_ediv_of_nonneg (by norm_num)
  rw [this]

/-- Bit-length predicate (mirrors `IsBitLength` in `Specs.lean`). -/
def IsBL (m : ℤ) (k : ℕ) : Prop := 0 < k ∧ (2 : ℤ) ^ (k - 1) ≤ m ∧ m < (2 : ℤ) ^ k

/-- Reduction of the loop body when `x > 0`. -/
lemma body_pos (x prev : Aeneas.Std.I64) (hx : 0 < x.val) :
    Aegis.HasAlternatingBits.has_alternating_bits_loop.body x prev =
      ok (if (⟨x.bv.srem (2:BitVec 64)⟩ : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) = prev
          then ControlFlow.done false
          else ControlFlow.cont (⟨x.bv.sdiv (2:BitVec 64)⟩,
            ⟨x.bv.srem (2:BitVec 64)⟩)) := by
  unfold Aegis.HasAlternatingBits.has_alternating_bits_loop.body
  rw [if_pos (show x > 0#i64 from hx)]
  rw [mod_val, div_val]
  simp only [bind_ok]
  split_ifs with hc <;> rfl

/-- Unfolding of one loop iteration when `x > 0`. -/
lemma loop_step (x prev : Aeneas.Std.I64) (hx : 0 < x.val) :
    Aegis.HasAlternatingBits.has_alternating_bits_loop x prev =
      (if (⟨x.bv.srem (2:BitVec 64)⟩ : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) = prev
          then ok false
          else Aegis.HasAlternatingBits.has_alternating_bits_loop
            (⟨x.bv.sdiv (2:BitVec 64)⟩ : Aeneas.Std.I64)
            (⟨x.bv.srem (2:BitVec 64)⟩ : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64)) := by
  rw [show (Aegis.HasAlternatingBits.has_alternating_bits_loop x prev)
        = Aeneas.Std.loop
            (fun (x1, prev1) => Aegis.HasAlternatingBits.has_alternating_bits_loop.body x1 prev1)
            (x, prev) from rfl]
  rw [Aeneas.Std.loop.eq_def]
  dsimp only
  rw [body_pos x prev hx]
  simp only [bind_ok]
  split_ifs with hc <;> rfl

/-- Characterization of the loop: if it returns `true` under a valid bit-length
constraint `IsBL m k`, then the bits of `m` alternate for indices below `k`, and
the lowest bit differs from the seed `prev`. -/
lemma loop_char (x prev : Aeneas.Std.I64) (k : ℕ) (hb : x.val ≤ 2 ^ 31 - 1)
    (hk : IsBL x.val k)
    (hloop : Aegis.HasAlternatingBits.has_alternating_bits_loop x prev = ok true) :
    (∀ i : ℕ, i + 1 < k → bitAt x.val i ≠ bitAt x.val (i + 1)) ∧
      bitAt x.val 0 ≠ prev.val := by
  -- general statement, strong induction on m = val.toNat
  suffices H : ∀ m : ℕ, ∀ (k : ℕ) (x prev : Aeneas.Std.I64), x.val.toNat = m →
      x.val ≤ 2 ^ 31 - 1 → IsBL x.val k →
      Aegis.HasAlternatingBits.has_alternating_bits_loop x prev = ok true →
      (∀ i : ℕ, i + 1 < k → bitAt x.val i ≠ bitAt x.val (i + 1)) ∧
        bitAt x.val 0 ≠ prev.val by
    exact H x.val.toNat k x prev rfl hb hk hloop
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro k x prev hxm hb hk hloop
    obtain ⟨hk0, hk1, hk2⟩ := hk
    -- x.val ≥ 2^(k-1) ≥ 1, so x > 0
    have hxpos : 0 < x.val := by
      have : (1 : ℤ) ≤ (2 : ℤ) ^ (k - 1) := one_le_pow₀ (by norm_num)
      omega
    -- abbreviations for the cur and next state
    set cur : Aeneas.Std.I64 :=
      (⟨x.bv.srem (2:BitVec 64)⟩ : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) with hcurdef
    set x' : Aeneas.Std.I64 :=
      (⟨x.bv.sdiv (2:BitVec 64)⟩ : Aeneas.Std.I64) with hx'def
    -- value of cur is x.val % 2
    have hcurval : cur.val = x.val % 2 := by
      rw [hcurdef]; exact mod_valInt x (le_of_lt hxpos)
    -- value of x' is x.val / 2
    have hx'val : x'.val = x.val / 2 := by
      rw [hx'def]; exact div_valInt x (le_of_lt hxpos) hb
    -- bitAt x.val 0 = x.val % 2
    have hbit0 : bitAt x.val 0 = x.val % 2 := by simp [bitAt]
    -- unfold the loop step
    rw [loop_step x prev hxpos] at hloop
    -- since loop = ok true, the condition must be false (else ok false)
    have hcond : ¬ (cur = prev) := by
      intro hc
      rw [if_pos hc] at hloop
      simp at hloop
    rw [if_neg hcond] at hloop
    -- now hloop : loop x' cur = ok true
    -- cur.val ≠ prev.val
    have hcur_ne : cur.val ≠ prev.val := by
      intro heq
      apply hcond
      exact IScalar.val_eq_imp cur prev heq
    -- bitAt x.val 0 ≠ prev.val
    have hbit0_ne : bitAt x.val 0 ≠ prev.val := by
      rw [hbit0, ← hcurval]; exact hcur_ne
    -- relate bitAt of x.val and x'
    have hshift : ∀ i : ℕ, bitAt x'.val i = bitAt x.val (i + 1) := by
      intro i
      rw [hx'val]
      exact bitAt_div_two x.val (le_of_lt hxpos) i
    rcases Nat.lt_or_ge k 2 with hk_lt | hk_ge
    · -- k = 1: alternation vacuous
      have hk_eq1 : k = 1 := by omega
      subst hk_eq1
      exact ⟨fun i hi => absurd hi (by omega), hbit0_ne⟩
    · -- k ≥ 2: recurse on x' with k-1
      have hk1pos : 0 < k - 1 := by omega
      -- IsBL x'.val (k-1)
      have hBL' : IsBL x'.val (k - 1) := by
        refine ⟨hk1pos, ?_, ?_⟩
        · -- 2^(k-2) ≤ x'.val = x.val/2
          have hle : (2 : ℤ) ^ (k - 1) ≤ x.val := hk1
          have : (2 : ℤ) ^ (k - 1) = 2 * 2 ^ (k - 2) := by
            rw [← pow_succ']
            congr 1; omega
          rw [this] at hle
          -- 2 * 2^(k-2) ≤ x.val ⟹ 2^(k-2) ≤ x.val/2
          rw [hx'val]
          exact Int.le_ediv_of_mul_le (show (0:ℤ) < 2 by norm_num)
            (show (2:ℤ) ^ (k - 2) * 2 ≤ x.val by linarith)
        · -- x'.val < 2^(k-1)
          have hlt : x.val < (2 : ℤ) ^ k := hk2
          have hkeq : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
            rw [← pow_succ']
            congr 1; omega
          rw [hkeq] at hlt
          rw [hx'val]
          exact Int.ediv_lt_of_lt_mul (show (0:ℤ) < 2 by norm_num)
            (show x.val < (2:ℤ) ^ (k - 1) * 2 by linarith)
      -- x'.val.toNat < m
      have hdec : x'.val.toNat < m := by
        rw [← hxm, hx'val]
        have : x.val / 2 < x.val := by omega
        omega
      -- apply IH
      obtain ⟨halt, hlow⟩ := IH x'.val.toNat hdec (k - 1) x' cur rfl
        (by rw [hx'val]; omega) hBL' hloop
      -- build alternation for x.val
      refine ⟨?_, hbit0_ne⟩
      intro i hi
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · -- i = 0: bitAt x.val 0 ≠ bitAt x.val 1
        subst hi0
        have h1 : bitAt x.val 1 = bitAt x'.val 0 := by
          rw [hshift 0]
        have h2 : bitAt x'.val 0 ≠ cur.val := hlow
        rw [h1, hbit0]
        intro heq
        apply h2
        rw [← heq, hcurval]
      · -- i ≥ 1: use IH at index i-1
        set j := i - 1 with hj
        have hij : i = j + 1 := by omega
        have hjlt : j + 1 < k - 1 := by omega
        have hjalt := halt j hjlt
        have e1 : bitAt x'.val j = bitAt x.val (j + 1) := hshift j
        have e2 : bitAt x'.val (j + 1) = bitAt x.val (j + 2) := hshift (j + 1)
        have : bitAt x.val (j + 1) ≠ bitAt x.val (j + 2) := by
          rw [← e1, ← e2]; exact hjalt
        rw [hij]
        have e3 : j + 2 = (j + 1) + 1 := by omega
        rw [e3] at this
        exact this

end Aegis.HasAlternatingBits.Helpers

end -- Aegis.HasAlternatingBits.Helpers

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
    sorry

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
    intro k hk
    -- if k < 3 the conclusion is vacuous
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · intro i hi; omega
    intro i hi
    -- reduce the top-level call to the loop form
    have hloop : Aegis.HasAlternatingBits.has_alternating_bits_loop
        (⟨n.bv.sdiv (2:BitVec 64)⟩ : Aeneas.Std.I64)
        (⟨n.bv.srem (2:BitVec 64)⟩ : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) = ok true := by
      have hrw := h
      rw [Aegis.HasAlternatingBits.has_alternating_bits] at hrw
      rw [Aegis.HasAlternatingBits.Helpers.mod_val,
          Aegis.HasAlternatingBits.Helpers.div_val] at hrw
      simp only [bind_ok] at hrw
      exact hrw
    -- n.val ≥ 0 and the bit-length of n/2
    have hn0 : (0 : ℤ) ≤ n.val := by omega
    obtain ⟨hk0, hk1, hk2⟩ := hk
    -- the loop ran on x = n/2 with prev = n%2; apply loop_char with k-1
    have hk1pos : 0 < k - 1 := by omega
    set x : Aeneas.Std.I64 := (⟨n.bv.sdiv (2:BitVec 64)⟩ : Aeneas.Std.I64) with hxdef
    set prev : Aeneas.Std.I64 := (⟨n.bv.srem (2:BitVec 64)⟩ : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64) with hprevdef
    -- value facts
    have hxval : x.val = n.val / 2 := by rw [hxdef]; exact Aegis.HasAlternatingBits.Helpers.div_valInt n hn0 h2
    have hprevval : prev.val = n.val % 2 := by rw [hprevdef]; exact Aegis.HasAlternatingBits.Helpers.mod_valInt n hn0
    -- IsBL x.val (k-1)
    have hBL : Aegis.HasAlternatingBits.Helpers.IsBL x.val (k - 1) := by
      refine ⟨hk1pos, ?_, ?_⟩
      · have : (2 : ℤ) ^ (k - 1) = 2 * 2 ^ (k - 2) := by
          rw [← pow_succ']; congr 1; omega
        rw [this] at hk1
        rw [hxval]
        exact Int.le_ediv_of_mul_le (show (0:ℤ) < 2 by norm_num)
          (show (2:ℤ) ^ (k - 2) * 2 ≤ n.val by linarith)
      · have : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [this] at hk2
        rw [hxval]
        exact Int.ediv_lt_of_lt_mul (show (0:ℤ) < 2 by norm_num)
          (show n.val < (2:ℤ) ^ (k - 1) * 2 by linarith)
    have hxle : x.val ≤ 2 ^ 31 - 1 := by rw [hxval]; omega
    have hchar := Aegis.HasAlternatingBits.Helpers.loop_char x prev (k - 1) hxle hBL hloop
    obtain ⟨halt, hlow⟩ := hchar
    -- shift relation: bitAt x.val i = bitAt n.val (i+1)
    have hshift : ∀ i : ℕ, Aegis.HasAlternatingBits.Helpers.bitAt x.val i = bitAt n.val (i + 1) := by
      intro i
      rw [hxval]
      exact Aegis.HasAlternatingBits.Helpers.bitAt_div_two n.val hn0 i
    -- bitAt n.val 0 = n.val % 2
    have hbit0 : bitAt n.val 0 = n.val % 2 := by simp [bitAt]
    -- full alternation of n.val's bits for indices j with j+1 < k
    have haltN : ∀ j : ℕ, j + 1 < k → bitAt n.val j ≠ bitAt n.val (j + 1) := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · subst hj0
        -- bitAt n.val 0 ≠ bitAt n.val 1
        have e0 : Aegis.HasAlternatingBits.Helpers.bitAt x.val 0 = bitAt n.val 1 := hshift 0
        have : Aegis.HasAlternatingBits.Helpers.bitAt x.val 0 ≠ prev.val := hlow
        rw [e0, hprevval] at this
        rw [hbit0]
        exact fun heq => this heq.symm
      · -- j ≥ 1: use halt at j-1
        set p := j - 1 with hp
        have hjp : j = p + 1 := by omega
        have hp_lt : p + 1 < k - 1 := by omega
        have := halt p hp_lt
        rw [hshift p, hshift (p + 1)] at this
        rw [hjp]
        exact this
    -- conclude spec_7
    -- alternation at i and i+1
    have ha1 : bitAt n.val i ≠ bitAt n.val (i + 1) := haltN i (by omega)
    have ha2 : bitAt n.val (i + 1) ≠ bitAt n.val (i + 2) := haltN (i + 1) (by omega)
    -- bits are in {0,1}
    have hb0 : bitAt n.val i = 0 ∨ bitAt n.val i = 1 := by
      have := Int.emod_two_eq_zero_or_one (n.val / (2:ℤ) ^ i)
      simpa [bitAt] using this
    have hb1 : bitAt n.val (i + 1) = 0 ∨ bitAt n.val (i + 1) = 1 := by
      have := Int.emod_two_eq_zero_or_one (n.val / (2:ℤ) ^ (i + 1))
      simpa [bitAt] using this
    have hb2 : bitAt n.val (i + 2) = 0 ∨ bitAt n.val (i + 2) = 1 := by
      have := Int.emod_two_eq_zero_or_one (n.val / (2:ℤ) ^ (i + 2))
      simpa [bitAt] using this
    omega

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
