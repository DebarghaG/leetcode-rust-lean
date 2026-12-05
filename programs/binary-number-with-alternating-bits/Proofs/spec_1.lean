import Aegis.HasAlternatingBits.Code.Funs
import Aeneas

/-
Proof of `spec_1` (binary-number-with-alternating-bits).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.HasAlternatingBits.AltBits

/-!
# Correctness of `has_alternating_bits`

We prove that the iterative `has_alternating_bits_loop` correctly computes whether
the bits of a nonnegative integer alternate, and relate it to `HasAlternatingDigits`.
-/

open Aeneas Aeneas.Std Result
open Aegis.HasAlternatingBits

namespace Aegis.HasAlternatingBits.AltBits

/-- Predicate: starting the loop from state `(x, prev)`, the result is `true`
iff every consecutive pair of bits of `x` differs, with the lowest bit of `x`
compared against `prev`. We bound the recursion depth by `N`. -/
def LoopOKAux (N : ℕ) (x prev : ℤ) : Prop :=
  match N with
  | 0 => True
  | N + 1 => if x > 0 then (x % 2 ≠ prev ∧ LoopOKAux N (x / 2) (x % 2)) else True

/-- Predicate: the alternating-bits condition for state `(x, prev)`. -/
def LoopOK (x prev : ℤ) : Prop := ∀ N, LoopOKAux N x prev

/-- `(2#i64).val = 2`. -/
lemma two_i64_val : (2#i64 : Std.I64).val = 2 := by decide

lemma mod_two_ok (x : Std.I64) (hx : 0 ≤ x.val) :
    ∃ c : Std.I64, x % (2#i64) = ok c ∧ c.val = x.val % 2 := by
  refine ⟨⟨x.bv.srem (2#i64).bv⟩, ?_, ?_⟩
  · show x.rem (2#i64) = ok _
    unfold Aeneas.Std.IScalar.rem
    norm_num
  · show (x.bv.srem (2#i64).bv).toInt = x.val % 2
    rw [BitVec.toInt_srem]
    have h2 : ((2#i64 : Std.I64).bv.toInt) = 2 := by decide
    show x.bv.toInt.tmod (2#i64).bv.toInt = x.val % 2
    rw [h2]
    show x.val.tmod 2 = x.val % 2
    exact Int.tmod_eq_emod_of_nonneg hx

lemma div_two_ok (x : Std.I64) (hx : 0 ≤ x.val) (hb : x.val ≤ 2 ^ 63 - 1) :
    ∃ d : Std.I64, x / (2#i64) = ok d ∧ d.val = x.val / 2 := by
  refine ⟨⟨x.bv.sdiv (2#i64).bv⟩, ?_, ?_⟩
  · show x.div (2#i64) = ok _
    unfold Aeneas.Std.IScalar.div
    norm_num
  · show (x.bv.sdiv (2#i64).bv).toInt = x.val / 2
    rw [BitVec.toInt_sdiv]
    have h2 : ((2#i64 : Std.I64).bv.toInt) = 2 := by decide
    rw [h2]
    show (x.bv.toInt.tdiv 2).bmod (2 ^ 64) = x.val / 2
    have hval : x.bv.toInt = x.val := rfl
    rw [hval]
    have htdiv : x.val.tdiv 2 = x.val / 2 := by
      rw [Int.tdiv_eq_ediv_of_nonneg hx]
    rw [htdiv]
    apply Int.bmod_eq_of_le
    · omega
    · omega

/-- One-step unfolding equation for `has_alternating_bits_loop`. -/
lemma loop_eq (s : Std.I64 × Std.I64) :
    Aeneas.Std.loop
      (fun (x1, prev1) => has_alternating_bits_loop.body x1 prev1) s =
      (do let r ← has_alternating_bits_loop.body s.1 s.2
          match r with
          | ControlFlow.cont x =>
              Aeneas.Std.loop
                (fun (x1, prev1) => has_alternating_bits_loop.body x1 prev1) x
          | ControlFlow.done x => ok x) := by
  conv_lhs => unfold Aeneas.Std.loop
  simp only []
  congr 1
  funext r
  cases r
  · rfl
  · rfl

/-- `has_alternating_bits_loop x prev` unfolds to one body step then recurses. -/
lemma has_alternating_bits_loop_eq (x prev : Std.I64) :
    has_alternating_bits_loop x prev =
      (do let r ← has_alternating_bits_loop.body x prev
          match r with
          | ControlFlow.cont (x1, prev1) =>
              has_alternating_bits_loop x1 prev1
          | ControlFlow.done b => ok b) := by
  show Aeneas.Std.loop
      (fun (x1, prev1) => has_alternating_bits_loop.body x1 prev1) (x, prev) = _
  rw [loop_eq]
  congr 1
  funext r
  cases r with
  | cont v =>
      obtain ⟨a, b⟩ := v
      rfl
  | done b => rfl

/-- Body equation when `x > 0`. -/
lemma body_pos (x prev : Std.I64) (hx : 0 < x.val) :
    has_alternating_bits_loop.body x prev =
      (do let cur ← x % (2#i64)
          if cur = prev then ok (ControlFlow.done false)
          else do let x1 ← x / (2#i64)
                  ok (ControlFlow.cont (x1, cur))) := by
  unfold has_alternating_bits_loop.body
  have hx0 : (0#i64 : Std.I64) < x := by
    have hlt : (0#i64 : Std.I64).val < x.val := by
      show 0 < x.val
      exact hx
    exact_mod_cast hlt
  rw [if_pos hx0]

/-- Body equation when `x ≤ 0`. -/
lemma body_nonpos (x prev : Std.I64) (hx : x.val ≤ 0) :
    has_alternating_bits_loop.body x prev = ok (ControlFlow.done true) := by
  unfold has_alternating_bits_loop.body
  have hx0 : ¬ ((0#i64 : Std.I64) < x) := by
    intro h
    have hlt : (0#i64 : Std.I64).val < x.val := by exact_mod_cast h
    show False
    simp only [show ((0#i64 : Std.I64).val = 0) from rfl] at hlt
    omega
  rw [if_neg hx0]

/-- The value of an `I64` lies in the valid integer range. -/
lemma i64_val_bounds' (n : Std.I64) : -2 ^ 63 ≤ n.val ∧ n.val ≤ 2 ^ 63 - 1 := by
  have h1 := @BitVec.le_toInt 64 n.bv
  have h2 := @BitVec.toInt_lt 64 n.bv
  simp only [Aeneas.Std.IScalar.val] at h1 h2 ⊢
  norm_num at h1 h2 ⊢
  omega

/-- Correctness of the alternating-bits loop for a nonnegative start state. -/
lemma loop_correct (x prev : Std.I64) (hx : 0 ≤ x.val) :
    ∃ b : Bool, has_alternating_bits_loop x prev = ok b ∧
      (b = true ↔ LoopOK x.val prev.val) := by
  -- strong induction on the size of `x`
  generalize hn : x.val.toNat = n
  induction n using Nat.strong_induction_on generalizing x prev with
  | _ n ih =>
    subst hn
    rcases lt_or_ge 0 x.val with hpos | hnonpos
    · -- x > 0 case
      obtain ⟨c, hc, hcval⟩ := mod_two_ok x hx
      obtain ⟨d, hd, hdval⟩ := div_two_ok x hx (by
        have := i64_val_bounds' x; omega)
      have hloop := has_alternating_bits_loop_eq x prev
      rw [body_pos x prev hpos] at hloop
      -- evaluate the bind with x % 2
      rw [show (x % (2#i64)) = ok c from hc] at hloop
      have hclt : c.val = x.val % 2 := hcval
      have hdlt : d.val = x.val / 2 := hdval
      have hd0 : 0 ≤ d.val := by rw [hdlt]; omega
      have hlt : d.val.toNat < x.val.toNat := by rw [hdlt]; omega
      by_cases hcur : c = prev
      · -- result is false; LoopOK fails
        refine ⟨false, ?_, ?_⟩
        · rw [hloop]
          simp only [bind_ok, if_pos hcur]
        · constructor
          · intro h; exact absurd h (by decide)
          · intro hLoopOK
            exfalso
            have := hLoopOK 1
            unfold LoopOKAux at this
            simp only [show (0:ℤ) < x.val from hpos, if_true] at this
            -- this.1 : x.val % 2 ≠ prev.val, but c = prev gives contradiction
            apply this.1
            rw [← hclt]
            have hcv : c.val = prev.val := by rw [hcur]
            rw [hcv]
      · -- result recurses on x/2 = d
        have hcprev : c.val ≠ prev.val := by
          intro h; exact hcur (IScalar.val_eq_imp c prev h)
        obtain ⟨b', hb', hb'eq⟩ := ih d.val.toNat hlt d c hd0 rfl
        -- rewrite the loop result: recurse on d with cur=c
        have hres : has_alternating_bits_loop x prev = ok b' := by
          rw [hloop]
          simp only [bind_ok, if_neg hcur]
          rw [show (x / (2#i64)) = ok d from hd]
          simpa using hb'
        refine ⟨b', hres, ?_⟩
        constructor
        · intro h
          have hrec : LoopOK d.val c.val := hb'eq.mp h
          intro N
          cases N with
          | zero => trivial
          | succ M =>
            unfold LoopOKAux
            simp only [show (0:ℤ) < x.val from hpos, if_true]
            rw [← hdlt, ← hclt]
            exact ⟨hcprev, hrec M⟩
        · intro hLoopOK
          have hrec : LoopOK d.val c.val := by
            intro N
            have := hLoopOK (N + 1)
            unfold LoopOKAux at this
            simp only [show (0:ℤ) < x.val from hpos, if_true] at this
            rw [← hdlt, ← hclt] at this
            exact this.2
          exact hb'eq.mpr hrec
    · -- x ≤ 0 case: x.val = 0, returns true
      have hx0 : x.val = 0 := le_antisymm hnonpos hx
      have hloop := has_alternating_bits_loop_eq x prev
      rw [body_nonpos x prev (le_of_eq hx0)] at hloop
      refine ⟨true, ?_, ?_⟩
      · rw [hloop]
        simp only [bind_ok]
      · constructor
        · intro _
          intro N
          unfold LoopOKAux
          cases N with
          | zero => trivial
          | succ M =>
            simp only [show ¬ ((0:ℤ) < x.val) from by rw [hx0]; omega, if_false]
        · intro _; rfl

/-- Fuel characterization of `LoopOKAux` applied to `(m/2, m%2)`. -/
lemma loopOKAux_iff (m : ℤ) (hm : 1 ≤ m) (N : ℕ) :
    LoopOKAux N (m / 2) (m % 2) ↔
      ∀ d : ℕ, d < N → (2 ^ (d + 1) ≤ m → (m / 2 ^ d) % 2 ≠ (m / 2 ^ (d + 1)) % 2) := by
  induction N generalizing m with
  | zero =>
    refine iff_of_true trivial ?_
    intro d hd
    omega
  | succ N ih =>
    rcases lt_or_ge m 2 with hm2 | hm2
    · -- m < 2, so m = 1, m/2 = 0
      have hm1 : m = 1 := by omega
      have hnp : ¬ ((0:ℤ) < m / 2) := by omega
      unfold LoopOKAux
      rw [if_neg hnp]
      constructor
      · intro _ d hd hdle
        exfalso
        have hle : (2:ℤ) ^ (d + 1) ≤ m := hdle
        rw [hm1] at hle
        have h2 : (2:ℤ) ^ (d + 1) ≥ 2 := by
          calc (2:ℤ) ^ (d + 1) ≥ 2 ^ 1 := by apply pow_le_pow_right₀ (by norm_num); omega
            _ = 2 := by norm_num
        omega
      · intro _; trivial
    · -- m ≥ 2, so m/2 > 0
      have hpos : (0 : ℤ) < m / 2 := by omega
      unfold LoopOKAux
      rw [if_pos hpos]
      -- rewrite the recursive call via IH with m' = m/2
      have hih := ih (m / 2) (by omega : (1:ℤ) ≤ m / 2)
      rw [hih]
      -- bit identity: ((m/2)/2^d) % 2 = (m/2^(d+1)) % 2
      have hbit : ∀ d : ℕ, ((m / 2) / 2 ^ d) % 2 = (m / 2 ^ (d + 1)) % 2 := by
        intro d
        congr 1
        rw [pow_succ', Int.ediv_mul_of_nonneg (by norm_num)]
      -- bit identity at d=0 for the lowest bit of m/2 vs m
      have hbit0 : ((m / 2) % 2) = (m / 2 ^ 1) % 2 := by
        have := hbit 0; simpa using this
      -- rewrite the conjunct about the lowest bit: m/2 % 2 ≠ m % 2
      -- becomes m/2^1 % 2 ≠ m % 2
      rw [hbit0]
      constructor
      · rintro ⟨h0, hrec⟩ d hd hdle
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0
          -- goal: m / 2^0 % 2 ≠ m / 2^1 % 2, i.e. m % 2 ≠ m/2 % 2
          have hm1 : m / 2 ^ (0:ℕ) = m := by simp
          rw [hm1]
          exact fun hc => h0 hc.symm
        · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
          have hd'N : d' < N := by omega
          have hdle' : 2 ^ (d' + 1) ≤ m / 2 := by
            have hle : (2:ℤ) ^ (d' + 1 + 1) ≤ m := by
              have hstep : (2:ℤ) ^ (d' + 1 + 1) ≤ 2 ^ (d' + 1 + 1) := le_refl _
              exact le_trans hstep hdle
            omega
          have hr := hrec d' hd'N hdle'
          rw [hbit d', hbit (d' + 1)] at hr
          exact hr
      · intro h
        refine ⟨?_, ?_⟩
        · have hlow := h 0 (by omega) (by
            have hle : (2:ℤ) ^ 1 ≤ m := by simpa using hm2
            exact hle)
          -- hlow : m / 2^0 % 2 ≠ m / 2^1 % 2, i.e. m % 2 ≠ m/2 % 2
          have hm1 : m / 2 ^ (0:ℕ) = m := by simp
          rw [hm1] at hlow
          exact fun hc => hlow hc.symm
        · intro d' hd'N hdle'
          have hdle : 2 ^ (d' + 1 + 1) ≤ m := by
            have h3 : (2:ℤ) ^ (d' + 1) ≤ m / 2 := hdle'
            have hmul : 2 * (m / 2) ≤ m := by
              have := Int.ediv_mul_le m (b := 2) (by norm_num)
              simpa [mul_comm] using this
            have hpow : (2:ℤ) ^ (d' + 1 + 1) = 2 * 2 ^ (d' + 1) := by ring
            rw [hpow]
            calc 2 * 2 ^ (d' + 1) ≤ 2 * (m / 2) := by nlinarith [h3]
              _ ≤ m := hmul
          have hh := h (d' + 1) (by omega) hdle
          -- hh : m/2^(d'+1)%2 ≠ m/2^(d'+1+1)%2
          rw [hbit d', hbit (d' + 1)]
          exact hh

/-- Characterization of `LoopOK` for the start state `(m/2, m%2)`. -/
lemma loopOK_iff (m : ℤ) (hm : 1 ≤ m) :
    LoopOK (m / 2) (m % 2) ↔
      ∀ d : ℕ, (2 ^ (d + 1) ≤ m → (m / 2 ^ d) % 2 ≠ (m / 2 ^ (d + 1)) % 2) := by
  constructor
  · intro hloop d hd
    have := hloop (d + 1)
    rw [loopOKAux_iff m hm (d + 1)] at this
    exact this d (Nat.lt_succ_self d) hd
  · intro h N
    rw [loopOKAux_iff m hm N]
    exact fun d hdN hd => h d hd

/-- There exists a valid bit length for a positive integer. -/
lemma exists_bitLength (m : ℤ) (hm : 1 ≤ m) :
    ∃ k : ℕ, 0 < k ∧ (2 : ℤ) ^ (k - 1) ≤ m ∧ m < (2 : ℤ) ^ k := by
  -- k = Nat.log 2 m + 1 works
  refine ⟨Nat.log 2 m.toNat + 1, by omega, ?_, ?_⟩
  · have hlog : (2 : ℕ) ^ (Nat.log 2 m.toNat) ≤ m.toNat := by
      exact Nat.pow_log_le_self 2 (by omega)
    have hcast : (2:ℤ) ^ (Nat.log 2 m.toNat) ≤ m := by
      have h2 : ((2 ^ (Nat.log 2 m.toNat) : ℕ) : ℤ) ≤ (m.toNat : ℤ) := by exact_mod_cast hlog
      rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ m)] at h2
      exact_mod_cast h2
    have hpow : (2:ℤ) ^ ((Nat.log 2 m.toNat + 1) - 1) = 2 ^ (Nat.log 2 m.toNat) := by
      norm_num
    rw [hpow]; exact hcast
  · have hlog : m.toNat < (2 : ℕ) ^ (Nat.log 2 m.toNat + 1) := by
      exact Nat.lt_pow_succ_log_self (b := 2) (by norm_num) m.toNat
    have hcast : (m : ℤ) < (2:ℤ) ^ (Nat.log 2 m.toNat + 1) := by
      have h2 : (m.toNat : ℤ) < ((2 ^ (Nat.log 2 m.toNat + 1) : ℕ) : ℤ) := by exact_mod_cast hlog
      rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ m)] at h2
      exact_mod_cast h2
    exact hcast

/-- The bit-alternation condition for all depths is equivalent to the
`HasAlternatingDigits`-style condition quantified over the bit length. -/
lemma alt_iff_forall (m : ℤ) (hm : 1 ≤ m) :
    (∀ d : ℕ, (2 ^ (d + 1) ≤ m → (m / 2 ^ d) % 2 ≠ (m / 2 ^ (d + 1)) % 2)) ↔
      (∀ k : ℕ, (0 < k ∧ (2 : ℤ) ^ (k - 1) ≤ m ∧ m < (2 : ℤ) ^ k) →
        ∀ i : ℕ, i + 1 < k → (m / 2 ^ i) % 2 ≠ (m / 2 ^ (i + 1)) % 2) := by
  constructor
  · intro h k ⟨hk1, hk2, hk3⟩ i hi
    -- i + 1 < k, so 2^(i+1) ≤ 2^(k-1) ≤ m
    have hle : (2:ℤ) ^ (i + 1) ≤ 2 ^ (k - 1) := by
      apply pow_le_pow_right₀ (by norm_num); omega
    have : (2:ℤ) ^ (i + 1) ≤ m := le_trans hle hk2
    exact h i this
  · intro h d hd
    -- need a bit length k for m
    obtain ⟨k, hk⟩ := exists_bitLength m hm
    obtain ⟨hk1, hk2, hk3⟩ := hk
    -- from 2^(d+1) ≤ m < 2^k get d+1 < k
    have hdlt : d + 1 < k := by
      by_contra hcon
      push_neg at hcon
      -- d + 1 ≥ k, so 2^(d+1) ≥ 2^k > m, contradiction with hd
      have : (2:ℤ) ^ k ≤ 2 ^ (d + 1) := by
        apply pow_le_pow_right₀ (by norm_num); omega
      have : (2:ℤ) ^ k ≤ m := le_trans this hd
      omega
    exact h k ⟨hk1, hk2, hk3⟩ d hdlt

end Aegis.HasAlternatingBits.AltBits

end -- Aegis.HasAlternatingBits.AltBits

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
    set m : ℤ := n.val with hm_def
    have hm1 : (1 : ℤ) ≤ m := h1
    -- bounds for division/mod
    have hnonneg : (0 : ℤ) ≤ n.val := by omega
    have hbound : n.val ≤ 2 ^ 63 - 1 := by
      have := i64_val_bounds n; omega
    obtain ⟨c, hc, hcval⟩ := Aegis.HasAlternatingBits.AltBits.mod_two_ok n hnonneg
    obtain ⟨d, hd, hdval⟩ := Aegis.HasAlternatingBits.AltBits.div_two_ok n hnonneg hbound
    -- unfold the function and rewrite the mod/div results
    have hfun : Aegis.HasAlternatingBits.has_alternating_bits n
        = Aegis.HasAlternatingBits.has_alternating_bits_loop d c := by
      unfold Aegis.HasAlternatingBits.has_alternating_bits
      rw [hc, hd]
      simp only [bind_ok]
    -- correctness of the loop
    have hd0 : (0 : ℤ) ≤ d.val := by rw [hdval]; omega
    obtain ⟨b, hb, hbeq⟩ := Aegis.HasAlternatingBits.AltBits.loop_correct d c hd0
    refine ⟨b, ?_, ?_⟩
    · rw [hfun]; exact hb
    · -- chain the equivalences
      rw [hbeq]
      -- LoopOK d.val c.val  with d.val = m/2, c.val = m%2
      rw [hdval, hcval] at hbeq ⊢
      have hloop : Aegis.HasAlternatingBits.AltBits.LoopOK (m / 2) (m % 2) ↔
          (∀ d : ℕ, (2 ^ (d + 1) ≤ m → (m / 2 ^ d) % 2 ≠ (m / 2 ^ (d + 1)) % 2)) :=
        Aegis.HasAlternatingBits.AltBits.loopOK_iff m hm1
      have halt := Aegis.HasAlternatingBits.AltBits.alt_iff_forall m hm1
      show (Aegis.HasAlternatingBits.AltBits.LoopOK (m / 2) (m % 2)) ↔ HasAlternatingDigits m
      rw [hloop, halt]
      -- now goal: (∀ k, IsBitLength m k → AlternatesUpTo m k) ↔ HasAlternatingDigits m
      rfl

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
