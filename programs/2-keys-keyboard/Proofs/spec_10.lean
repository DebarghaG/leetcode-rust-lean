import Aegis.MinSteps.Code.Funs
import Aeneas

/-
Proof of `spec_10` (2-keys-keyboard).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MinSteps.Code.Helper

/-!
Characterization of `Aegis.MinSteps.min_steps` as the sum of prime factors
counted with multiplicity (`Nat.primeFactorsList n).sum`).
-/

open Aeneas Aeneas.Std Result

namespace Aegis.MinSteps

/-- Lean mirror of the inner loop1: divide `m` by `d` repeatedly while
    `2 ≤ d`, `d ∣ m`, `0 < m`, accumulating `d` into `ans`. -/
def divLoop (d m ans : ℕ) : ℕ × ℕ :=
  if 2 ≤ d ∧ d ∣ m ∧ 0 < m then divLoop d (m / d) (ans + d) else (m, ans)
  termination_by m
  decreasing_by
    have hm : 0 < m := by omega
    have : m / d < m := Nat.div_lt_self hm (by omega)
    exact this

/-- Unfolding equation for `divLoop`. -/
theorem divLoop_eq (d m ans : ℕ) :
    divLoop d m ans =
      (if 2 ≤ d ∧ d ∣ m ∧ 0 < m then divLoop d (m / d) (ans + d) else (m, ans)) := by
  rw [divLoop]

/-- Characterization of `divLoop`: it strips all factors of `d` from `m`
    (with `d ≥ 2`, `m ≥ 1`), returning the reduced modulus and the accumulated
    multiple of `d`. -/
theorem divLoop_spec (d : ℕ) (hd : 2 ≤ d) (m ans : ℕ) (hm : 1 ≤ m) :
    ∃ k m' : ℕ, m = m' * d ^ k ∧ 1 ≤ m' ∧ ¬ (d ∣ m') ∧
      divLoop d m ans = (m', ans + d * k) := by
  induction m using Nat.strong_induction_on generalizing ans with
  | _ m ih =>
    by_cases hcond : 2 ≤ d ∧ d ∣ m ∧ 0 < m
    · -- recurse
      have hmd : m / d < m := Nat.div_lt_self (by omega) (by omega)
      have hdvd : d ∣ m := hcond.2.1
      have hdiv : m / d * d = m := Nat.div_mul_cancel hdvd
      have hmdpos : 1 ≤ m / d := by
        rcases Nat.eq_zero_or_pos (m / d) with h | h
        · rw [h] at hdiv; omega
        · exact h
      -- apply ih to m/d
      obtain ⟨k, m', hmk', hm'pos, hm'nd, hspec⟩ :=
        ih (m / d) hmd (ans + d) hmdpos
      refine ⟨k + 1, m', ?_, hm'pos, hm'nd, ?_⟩
      · -- m = m' * d^(k+1)
        have hmm : m = (m / d) * d := hdiv.symm
        rw [hmm, hmk']
        ring
      · rw [divLoop_eq]
        rw [if_pos hcond, hspec]
        ring_nf
    · -- base: return (m, ans)
      refine ⟨0, m, by ring, hm, ?_, ?_⟩
      · -- ¬ d ∣ m : from ¬cond. Since 2≤d, 0<m hold, must be ¬ d∣m
        intro hdvd
        exact hcond ⟨hd, hdvd, by omega⟩
      · rw [divLoop_eq, if_neg hcond]
        simp

/-- Lean mirror of the outer loop0 of `min_steps`. -/
def loopLean (m ans d : ℕ) : ℕ :=
  if 2 ≤ d ∧ d * d ≤ m then
     let p := divLoop d m ans
     loopLean p.1 p.2 (d + 1)
  else (if 1 < m then ans + m else ans)
  termination_by m - d
  decreasing_by
    -- then-branch: condition `2 ≤ d ∧ d * d ≤ m`
    rename_i hcond
    obtain ⟨hd, hdd⟩ := hcond
    have hm1 : 1 ≤ m := by nlinarith [hd, hdd]
    obtain ⟨k, m', hmk', hm'pos, hm'nd, hspec⟩ := divLoop_spec d hd m ans hm1
    rw [hspec]
    have hdle : 2 * d ≤ m := by nlinarith [hd, hdd]
    -- goal: m' - (d+1) < m - d
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · simp only [hk0, pow_zero, mul_one] at hmk'
      subst hmk'
      have : d + 1 ≤ m := by nlinarith [hd, hdd]
      omega
    · have hm'lt : m' < m := by
        rw [hmk']
        have hge : m' * d ≤ m' * d ^ k := by
          apply Nat.mul_le_mul_left
          calc d = d ^ 1 := (pow_one d).symm
          _ ≤ d ^ k := Nat.pow_le_pow_right (by omega) hkpos
        nlinarith [hm'pos]
      omega

/-- Unfolding equation for `loopLean`. -/
theorem loopLean_eq (m ans d : ℕ) :
    loopLean m ans d =
      (if 2 ≤ d ∧ d * d ≤ m then
         let p := divLoop d m ans
         loopLean p.1 p.2 (d + 1)
       else (if 1 < m then ans + m else ans)) := by
  rw [loopLean]

/-- Auxiliary characterization of `loopLean` by strong induction on the measure
    `m - d`. -/
theorem loopLean_spec_aux (N : ℕ) :
    ∀ d m ans : ℕ, 2 ≤ d → 1 ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ m → d ≤ p) → m - d = N →
      loopLean m ans d = ans + (Nat.primeFactorsList m).sum := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro d m ans hd hm hfac hN
    rw [loopLean_eq]
    by_cases hcond : 2 ≤ d ∧ d * d ≤ m
    · rw [if_pos hcond]
      obtain ⟨hd, hdd⟩ := hcond
      obtain ⟨k, m', hmk', hm'pos, hm'nd, hspec⟩ := divLoop_spec d hd m ans hm
      simp only [hspec]
      -- invariant: all prime factors of m' are ≥ d+1
      have hfac' : ∀ p : ℕ, p.Prime → p ∣ m' → d + 1 ≤ p := by
        intro p hp hpm'
        have hpm : p ∣ m := by rw [hmk']; exact Dvd.dvd.mul_right hpm' _
        have hpd : d ≤ p := hfac p hp hpm
        have hne : p ≠ d := by rintro rfl; exact hm'nd hpm'
        omega
      -- measure decreases
      have hN' : m' - (d + 1) < N := by
        rw [← hN]
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · simp only [hk0, pow_zero, mul_one] at hmk'
          subst hmk'
          have : d + 1 ≤ m := by nlinarith [hd, hdd]
          omega
        · have hm'lt : m' < m := by
            rw [hmk']
            have hge : m' * d ≤ m' * d ^ k := by
              apply Nat.mul_le_mul_left
              calc d = d ^ 1 := (pow_one d).symm
              _ ≤ d ^ k := Nat.pow_le_pow_right (by omega) hkpos
            nlinarith [hm'pos]
          have hdle : 2 * d ≤ m := by nlinarith [hd, hdd]
          omega
      have hrec := ih (m' - (d + 1)) hN' (d + 1) m' (ans + d * k) (by omega) hm'pos hfac' rfl
      rw [hrec]
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · -- k = 0 : m = m'
        simp only [hk0, pow_zero, mul_one] at hmk'
        subst hmk'
        simp [hk0]
      · -- k ≥ 1 : d is prime
        have hm'ne : m' ≠ 0 := by omega
        have hperm := Nat.perm_primeFactorsList_mul (a := m') (b := d ^ k) hm'ne
          (by positivity)
        have hsum : (Nat.primeFactorsList m).sum
            = (Nat.primeFactorsList m').sum + (Nat.primeFactorsList (d ^ k)).sum := by
          rw [hmk']
          calc (Nat.primeFactorsList (m' * d ^ k)).sum
              = (Nat.primeFactorsList m' ++ Nat.primeFactorsList (d ^ k)).sum :=
                hperm.sum_eq
            _ = _ := by rw [List.sum_append]
        have hdprime : d.Prime := by
          by_contra hnp
          obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (n := d) (by omega)
          have hdk_dvd : d ^ k ∣ m := by rw [hmk']; exact dvd_mul_left (d ^ k) m'
          have hqd : q ∣ m :=
            dvd_trans hqdvd (dvd_trans (dvd_pow_self d (by omega)) hdk_dvd)
          have hqfac := hfac q hq hqd
          have hqd' : q ≤ d := Nat.le_of_dvd (by omega) hqdvd
          have hqlt : q < d := by
            rcases lt_or_eq_of_le hqd' with h | h
            · exact h
            · exact absurd (h ▸ hq) hnp
          omega
        have hpow := Nat.Prime.primeFactorsList_pow hdprime k
        rw [hpow] at hsum
        simp only [List.sum_replicate, smul_eq_mul] at hsum
        -- hsum : sum m = sum m' + k * d ; goal: ans + d*k + sum m' = ans + sum m
        rw [hsum]; ring
    · rw [if_neg hcond]
      have hddlt : m < d * d := by
        by_contra hge
        exact hcond ⟨hd, not_lt.mp hge⟩
      rcases Nat.lt_or_ge 1 m with hlt | hge
      · -- 1 < m : show m prime, so sum = m
        have hmprime : m.Prime := by
          by_contra hnp
          have hsq := Nat.minFac_sq_le_self (by omega) hnp
          have hmf_prime : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
          have hmf_dvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
          have hmf_ge : d ≤ Nat.minFac m := hfac _ hmf_prime hmf_dvd
          have : d * d ≤ m := by nlinarith [hsq, hmf_ge]
          omega
        rw [Nat.primeFactorsList_prime hmprime, if_pos hlt]
        simp
      · -- m = 1
        have hm1 : m = 1 := by omega
        subst hm1
        simp

/-- Characterization of `loopLean` under the invariant that all prime factors
    of `m` are at least `d`. -/
theorem loopLean_spec (d m ans : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hfac : ∀ p : ℕ, p.Prime → p ∣ m → d ≤ p) :
    loopLean m ans d = ans + (Nat.primeFactorsList m).sum :=
  loopLean_spec_aux (m - d) d m ans hd hm hfac rfl

/-- Unfolding equation for the inner loop1. -/
theorem min_steps_loop0_loop0_eq (m ans d : Aeneas.Std.I64) :
    min_steps_loop0_loop0 m ans d =
      (min_steps_loop0_loop0.body d m ans >>= fun r =>
        match r with
        | .cont x => min_steps_loop0_loop0 x.1 x.2 d
        | .done x => Aeneas.Std.Result.ok x) := by
  conv_lhs => unfold min_steps_loop0_loop0 Aeneas.Std.loop
  dsimp only
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | c
  · rfl
  · rfl

/-- The `.val` of the I64 built from a natural number (small case). -/
theorem I64_val_ofNat (k : ℕ) (hk : k < 2 ^ 63) :
    (⟨BitVec.ofNat 64 k⟩ : Aeneas.Std.I64).val = (k : ℤ) := by
  show (BitVec.ofNat 64 k).toInt = (k : ℤ)
  unfold BitVec.toInt
  rw [BitVec.toNat_ofNat]
  have h64 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [h64, if_pos]
  push_cast; omega

/-- The `.val` coercion of a small `ofNat` cast back to `ℕ`. -/
theorem I64_coe_ofNat (k : ℕ) (hk : k < 2 ^ 63) :
    ((⟨BitVec.ofNat 64 k⟩ : Aeneas.Std.I64) : Int) = (k : Int) := by
  show (BitVec.ofNat 64 k).toInt = (k : Int)
  unfold BitVec.toInt
  rw [BitVec.toNat_ofNat]
  have h64 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [h64, if_pos]
  push_cast; omega

/-- Modulo of nat casts in the scalar `Result` monad. -/
theorem I64_mod_ofNat (m d : ℕ) (hd : 1 ≤ d) (hm : m < 2 ^ 63) (hd2 : d < 2 ^ 63) :
    (⟨BitVec.ofNat 64 m⟩ : Aeneas.Std.I64) % (⟨BitVec.ofNat 64 d⟩ : Aeneas.Std.I64)
      = Aeneas.Std.Result.ok (⟨BitVec.ofNat 64 (m % d)⟩ : Aeneas.Std.I64) := by
  have key : ∀ k : ℕ, k < 2 ^ 63 → (BitVec.ofNat 64 k).msb = false := by
    intro k hk
    rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
    have h64 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    rw [h64]
    have : (2 : ℕ) ^ (64 - 1) = 2 ^ 63 := by norm_num
    rw [this]
    simp only [decide_eq_false_iff_not, not_le]
    omega
  have hmsb := key m hm
  have hdmsb := key d hd2
  show Aeneas.Std.IScalar.rem (⟨BitVec.ofNat 64 m⟩ : Aeneas.Std.I64)
      (⟨BitVec.ofNat 64 d⟩ : Aeneas.Std.I64) = _
  unfold Aeneas.Std.IScalar.rem
  rw [if_pos]
  · congr 1
    rw [BitVec.srem_eq]
    simp only [hmsb, hdmsb]
    rw [BitVec.umod_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    congr 1
    rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
  · apply Bool.eq_true_of_not_eq_false
    intro hcontra
    have heq := (bne_eq_false_iff_eq).mp hcontra
    have hval := congrArg (fun x : Int => x) heq
    rw [I64_coe_ofNat d (by omega)] at heq
    have : (d : Int) = 0 := heq
    have : d = 0 := by exact_mod_cast this
    omega

/-- Division of nat casts in the scalar `Result` monad. -/
theorem I64_div_ofNat (m d : ℕ) (hd : 1 ≤ d) (hm : m < 2 ^ 63) (hd2 : d < 2 ^ 63) :
    (⟨BitVec.ofNat 64 m⟩ : Aeneas.Std.I64) / (⟨BitVec.ofNat 64 d⟩ : Aeneas.Std.I64)
      = Aeneas.Std.Result.ok (⟨BitVec.ofNat 64 (m / d)⟩ : Aeneas.Std.I64) := by
  have key : ∀ k : ℕ, k < 2 ^ 63 → (BitVec.ofNat 64 k).msb = false := by
    intro k hk
    rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
    have h64 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    rw [h64]
    have : (2 : ℕ) ^ (64 - 1) = 2 ^ 63 := by norm_num
    rw [this]
    simp only [decide_eq_false_iff_not, not_le]
    omega
  have hmsb := key m hm
  have hdmsb := key d hd2
  have hdne : ((⟨BitVec.ofNat 64 d⟩ : Aeneas.Std.I64) : Int) ≠ (0 : Int) := by
    rw [I64_coe_ofNat d hd2]; exact_mod_cast (by omega : (d : Int) ≠ 0)
  show Aeneas.Std.IScalar.div (⟨BitVec.ofNat 64 m⟩ : Aeneas.Std.I64)
      (⟨BitVec.ofNat 64 d⟩ : Aeneas.Std.I64) = _
  unfold Aeneas.Std.IScalar.div
  have hc1 : (((⟨BitVec.ofNat 64 d⟩ : Aeneas.Std.I64) : Int) != (0 : Int)) = true := by
    apply Bool.eq_true_of_not_eq_false
    exact fun h => hdne ((bne_eq_false_iff_eq).mp h)
  rw [if_pos hc1]
  rw [if_pos (by
    simp only [decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨_, h⟩
    rw [I64_coe_ofNat d hd2] at h
    exact_mod_cast (by omega : (d : Int) ≠ -1) h)]
  congr 1
  rw [BitVec.sdiv_eq]
  simp only [hmsb, hdmsb]
  rw [BitVec.udiv_eq, BitVec.udiv_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  congr 1
  rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]

/-- `check_bounds` for a small natural cast on I64 holds. -/
theorem I64_check_bounds_ofNat (k : ℕ) (hk : k < 2 ^ 63) :
    Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (k : Int) = true := by
  unfold Aeneas.Std.IScalar.check_bounds
  have hbits : Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 := rfl
  rw [hbits]
  simp only [decide_eq_true_eq]
  constructor
  · have : (0 : Int) ≤ (k : Int) := by positivity
    have h2 : (0 : Int) ≤ 2 ^ (64 - 1) := by positivity
    omega
  · have : (k : Int) < 2 ^ 63 := by exact_mod_cast hk
    have h2 : (2 : Int) ^ (64 - 1) = 2 ^ 63 := by norm_num
    omega

/-- `tryMk` of a small natural cast on I64 yields the scalar from `ofNat`. -/
theorem I64_tryMk_ofNat (k : ℕ) (hk : k < 2 ^ 63) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (k : Int)
      = ok (⟨BitVec.ofNat 64 k⟩ : Aeneas.Std.I64) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos (I64_check_bounds_ofNat k hk)]
  show Aeneas.Std.Result.ok _ = _
  unfold Aeneas.Std.IScalar.ofIntCore
  congr 1

/-- Addition of nat casts in the scalar `Result` monad. -/
theorem I64_add_ofNat (a b : ℕ) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (hab : a + b < 2 ^ 63) :
    (⟨BitVec.ofNat 64 a⟩ : Aeneas.Std.I64) + (⟨BitVec.ofNat 64 b⟩ : Aeneas.Std.I64)
      = ok (⟨BitVec.ofNat 64 (a + b)⟩ : Aeneas.Std.I64) := by
  show Aeneas.Std.IScalar.add (⟨BitVec.ofNat 64 a⟩ : Aeneas.Std.I64)
      (⟨BitVec.ofNat 64 b⟩ : Aeneas.Std.I64) = _
  unfold Aeneas.Std.IScalar.add
  have hsum : (((⟨BitVec.ofNat 64 a⟩ : Aeneas.Std.I64) : Int)
      + ((⟨BitVec.ofNat 64 b⟩ : Aeneas.Std.I64) : Int)) = ((a + b : ℕ) : Int) := by
    rw [I64_coe_ofNat a ha, I64_coe_ofNat b hb]; push_cast; ring
  rw [hsum, I64_tryMk_ofNat (a + b) hab]

/-- The inner loop1 computes `divLoop`. -/
theorem min_steps_loop0_loop0_eq_nat (d m ans : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hm63 : m < 2 ^ 63) (hd63 : d < 2 ^ 63)
    (hfac : ∀ p : ℕ, p.Prime → p ∣ m → d ≤ p)
    (hin : ans + (Nat.primeFactorsList m).sum < 2 ^ 63) :
    min_steps_loop0_loop0
        (⟨BitVec.ofNat 64 m⟩ : Aeneas.Std.I64)
        (⟨BitVec.ofNat 64 ans⟩ : Aeneas.Std.I64)
        (⟨BitVec.ofNat 64 d⟩ : Aeneas.Std.I64)
      = ok (⟨BitVec.ofNat 64 (divLoop d m ans).1⟩, ⟨BitVec.ofNat 64 (divLoop d m ans).2⟩) := by
  induction m using Nat.strong_induction_on generalizing ans with
  | _ m ih =>
    rw [min_steps_loop0_loop0_eq]
    -- abbreviations
    set M : Aeneas.Std.I64 := ⟨BitVec.ofNat 64 m⟩ with hM
    set A : Aeneas.Std.I64 := ⟨BitVec.ofNat 64 ans⟩ with hA
    set D : Aeneas.Std.I64 := ⟨BitVec.ofNat 64 d⟩ with hD
    -- compute M % D
    have hmod : M % D = Aeneas.Std.Result.ok (⟨BitVec.ofNat 64 (m % d)⟩ : Aeneas.Std.I64) :=
      I64_mod_ofNat m d (by omega) hm63 hd63
    -- the body unfolds to a bind on `M % D`
    show (min_steps_loop0_loop0.body D M A >>= fun r =>
        match r with
        | .cont x => min_steps_loop0_loop0 x.1 x.2 D
        | .done x => Aeneas.Std.Result.ok x) = _
    have hbody : min_steps_loop0_loop0.body D M A =
        (M % D) >>= fun i =>
          if i = (0#i64 : Aeneas.Std.I64) then
            (A + D) >>= fun ans1 => (M / D) >>= fun m1 =>
              Aeneas.Std.Result.ok (ControlFlow.cont (m1, ans1))
          else Aeneas.Std.Result.ok (ControlFlow.done (M, A)) := rfl
    rw [hbody, hmod]
    -- reduce the outer bind: `(body >>= g) = ...`  where body starts with `ok ⟨m%d⟩`
    rw [Aeneas.Std.bind_tc_ok]
    by_cases hdvd : d ∣ m
    · -- m % d = 0, so condition `i = 0` holds
      have hmod0 : (⟨BitVec.ofNat 64 (m % d)⟩ : Aeneas.Std.I64) = (0#i64 : Aeneas.Std.I64) := by
        rw [Nat.mod_eq_zero_of_dvd hdvd]; rfl
      rw [if_pos hmod0]
      -- d ≤ m since d ∣ m and m ≥ 1
      have hdle : d ≤ m := Nat.le_of_dvd hm hdvd
      -- d is prime: any prime factor p of d divides m so p ≥ d, forcing p = d.
      have hdprime : d.Prime := by
        by_contra hnp
        obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (n := d) (by omega)
        have hqm : q ∣ m := dvd_trans hqd hdvd
        have hqd' : d ≤ q := hfac q hq hqm
        have hqle : q ≤ d := Nat.le_of_dvd (by omega) hqd
        have : q = d := le_antisymm hqle hqd'
        exact hnp (this ▸ hq)
      -- d ≤ S(m) since d is a prime factor of m
      have hdmem : d ∈ Nat.primeFactorsList m :=
        (Nat.mem_primeFactorsList (by omega)).mpr ⟨hdprime, hdvd⟩
      have hdS : d ≤ (Nat.primeFactorsList m).sum := List.le_sum_of_mem hdmem
      -- ans + d < 2^63
      have hadn : ans + d < 2 ^ 63 := by omega
      have hadd : A + D = Aeneas.Std.Result.ok (⟨BitVec.ofNat 64 (ans + d)⟩ : Aeneas.Std.I64) :=
        I64_add_ofNat ans d (by omega) hd63 hadn
      -- m / d
      have hdiv : M / D = Aeneas.Std.Result.ok (⟨BitVec.ofNat 64 (m / d)⟩ : Aeneas.Std.I64) :=
        I64_div_ofNat m d (by omega) hm63 hd63
      rw [hadd, hdiv]
      -- reduce the remaining binds
      rw [Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_tc_ok]
      -- m/d < m and 1 ≤ m/d
      have hmd : m / d < m := Nat.div_lt_self (by omega) (by omega)
      have hmdpos : 1 ≤ m / d := by
        have hdm : m / d * d = m := Nat.div_mul_cancel hdvd
        rcases Nat.eq_zero_or_pos (m / d) with h | h
        · rw [h] at hdm; omega
        · exact h
      -- invariant for m/d : every prime factor of m/d is ≥ d (since it divides m)
      have hfac' : ∀ p : ℕ, p.Prime → p ∣ (m / d) → d ≤ p := by
        intro p hp hpm
        exact hfac p hp (dvd_trans hpm (Nat.div_dvd_of_dvd hdvd))
      -- factor-sum invariant preserved: S(m) = d + S(m/d)
      have hS : (Nat.primeFactorsList m).sum = d + (Nat.primeFactorsList (m / d)).sum := by
        have hmm : m = d * (m / d) := (Nat.mul_div_cancel' hdvd).symm
        have hne : d ≠ 0 := by omega
        have hperm := Nat.perm_primeFactorsList_mul (a := d) (b := m / d)
          (by omega) (by omega)
        have key : (Nat.primeFactorsList (d * (m / d))).sum
            = d + (Nat.primeFactorsList (m / d)).sum := by
          calc (Nat.primeFactorsList (d * (m / d))).sum
              = (Nat.primeFactorsList d ++ Nat.primeFactorsList (m / d)).sum := hperm.sum_eq
            _ = d + (Nat.primeFactorsList (m / d)).sum := by
                rw [List.sum_append, Nat.primeFactorsList_prime hdprime]; simp
        conv_lhs => rw [hmm]
        exact key
      have hin' : (ans + d) + (Nat.primeFactorsList (m / d)).sum < 2 ^ 63 := by
        rw [hS] at hin; omega
      -- recursion via ih on m/d
      have hrec := ih (m / d) hmd (ans + d) hmdpos (by omega) hfac' hin'
      -- divLoop d m ans = divLoop d (m/d) (ans+d)
      have hstepeq : divLoop d m ans = divLoop d (m / d) (ans + d) := by
        rw [divLoop_eq, if_pos ⟨hd, hdvd, by omega⟩]
      -- goal: match (cont ⟨m/d⟩ ⟨ans+d⟩) with ... = ok ⟨divLoop d m ans .1⟩, ⟨.2⟩
      show min_steps_loop0_loop0 (⟨BitVec.ofNat 64 (m / d)⟩ : Aeneas.Std.I64)
            (⟨BitVec.ofNat 64 (ans + d)⟩ : Aeneas.Std.I64) D = _
      rw [hrec, hstepeq]
    · -- ¬ d ∣ m : condition fails, returns done (m, ans), and divLoop is base case
      have hmodne : (⟨BitVec.ofNat 64 (m % d)⟩ : Aeneas.Std.I64) ≠ (0#i64 : Aeneas.Std.I64) := by
        intro hcontra
        have : m % d = 0 := by
          have hc := congrArg (fun x : Aeneas.Std.I64 => (x : Int)) hcontra
          rw [I64_coe_ofNat (m % d) (lt_trans (Nat.mod_lt m (by omega)) hd63)] at hc
          have h0 : ((0#i64 : Aeneas.Std.I64) : Int) = 0 := rfl
          rw [h0] at hc
          exact_mod_cast hc
        exact hdvd (Nat.dvd_of_mod_eq_zero this)
      rw [if_neg hmodne]
      -- reduce the bind on ok ⟨m,d⟩
      rw [Aeneas.Std.bind_tc_ok]
      -- goal: match (done (M,A)) with ... = ok ⟨divLoop d m ans .1⟩, ⟨.2⟩
      show Aeneas.Std.Result.ok (M, A) = _
      -- divLoop base case
      have hbase : divLoop d m ans = (m, ans) := by
        rw [divLoop_eq, if_neg]
        rintro ⟨_, h, _⟩; exact hdvd h
      rw [hbase]

/-- Unfolding equation for the outer loop0. -/
theorem min_steps_loop0_eq_unfold (m ans d : Aeneas.Std.I64) :
    min_steps_loop0 m ans d =
      (min_steps_loop0.body m ans d >>= fun r =>
        match r with
        | .cont x => min_steps_loop0 x.1 x.2.1 x.2.2
        | .done x => Aeneas.Std.Result.ok x) := by
  conv_lhs => unfold min_steps_loop0 Aeneas.Std.loop
  dsimp only
  congr 1
  funext r
  rcases r with ⟨a, b, c⟩ | e
  · rfl
  · rfl

/-- Lean mirror of the outer loop0, returning the final pair `(remaining m,
    accumulated ans)`. -/
def loopPair (m ans d : ℕ) : ℕ × ℕ :=
  if 2 ≤ d ∧ d * d ≤ m then
     let p := divLoop d m ans
     loopPair p.1 p.2 (d + 1)
  else (m, ans)
  termination_by m - d
  decreasing_by
    rename_i hcond
    obtain ⟨hd, hdd⟩ := hcond
    have hm1 : 1 ≤ m := by nlinarith [hd, hdd]
    obtain ⟨k, m', hmk', hm'pos, hm'nd, hspec⟩ := divLoop_spec d hd m ans hm1
    rw [hspec]
    have hdle : 2 * d ≤ m := by nlinarith [hd, hdd]
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · simp only [hk0, pow_zero, mul_one] at hmk'
      subst hmk'
      have : d + 1 ≤ m := by nlinarith [hd, hdd]
      omega
    · have hm'lt : m' < m := by
        rw [hmk']
        have hge : m' * d ≤ m' * d ^ k := by
          apply Nat.mul_le_mul_left
          calc d = d ^ 1 := (pow_one d).symm
          _ ≤ d ^ k := Nat.pow_le_pow_right (by omega) hkpos
        nlinarith [hm'pos]
      omega

/-- Unfolding equation for `loopPair`. -/
theorem loopPair_eq (m ans d : ℕ) :
    loopPair m ans d =
      (if 2 ≤ d ∧ d * d ≤ m then
         let p := divLoop d m ans
         loopPair p.1 p.2 (d + 1)
       else (m, ans)) := by
  rw [loopPair]

/-- Multiplication of nat casts in the scalar `Result` monad. -/
theorem I64_mul_ofNat (a b : ℕ) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (hab : a * b < 2 ^ 63) :
    (⟨BitVec.ofNat 64 a⟩ : Aeneas.Std.I64) * (⟨BitVec.ofNat 64 b⟩ : Aeneas.Std.I64)
      = ok (⟨BitVec.ofNat 64 (a * b)⟩ : Aeneas.Std.I64) := by
  show Aeneas.Std.IScalar.mul (⟨BitVec.ofNat 64 a⟩ : Aeneas.Std.I64)
      (⟨BitVec.ofNat 64 b⟩ : Aeneas.Std.I64) = _
  unfold Aeneas.Std.IScalar.mul
  have hprod : (((⟨BitVec.ofNat 64 a⟩ : Aeneas.Std.I64) : Int)
      * ((⟨BitVec.ofNat 64 b⟩ : Aeneas.Std.I64) : Int)) = ((a * b : ℕ) : Int) := by
    rw [I64_coe_ofNat a ha, I64_coe_ofNat b hb]; push_cast; ring
  rw [hprod, I64_tryMk_ofNat (a * b) hab]

/-- The condition `dd ≤ M` in the outer loop body, for small nat casts,
    is equivalent to the ℕ inequality `d * d ≤ m`. -/
theorem I64_mul_le_iff (d m : ℕ) (hdd63 : d * d < 2 ^ 63) (hm63 : m < 2 ^ 63) :
    ((⟨BitVec.ofNat 64 (d * d)⟩ : Aeneas.Std.I64) ≤ (⟨BitVec.ofNat 64 m⟩ : Aeneas.Std.I64))
      ↔ (d * d ≤ m) := by
  rw [IScalar.le_equiv]
  rw [I64_coe_ofNat (d * d) hdd63, I64_coe_ofNat m hm63]
  exact_mod_cast Iff.rfl

/-- The outer loop0 computes the final pair `(remaining m, accumulated ans)`,
    proved by strong induction on the measure `m - d`. -/
theorem min_steps_loop0_eq_nat_aux (N : ℕ) :
    ∀ d m ans : ℕ, 2 ≤ d → 1 ≤ m → m ≤ 1000 → m < 2 ^ 63 → d ≤ 1000 →
      (∀ p : ℕ, p.Prime → p ∣ m → d ≤ p) → m - d = N →
      ans + (Nat.primeFactorsList m).sum < 2 ^ 63 →
      min_steps_loop0
          (⟨BitVec.ofNat 64 m⟩ : Aeneas.Std.I64)
          (⟨BitVec.ofNat 64 ans⟩ : Aeneas.Std.I64)
          (⟨BitVec.ofNat 64 d⟩ : Aeneas.Std.I64)
        = ok (⟨BitVec.ofNat 64 (loopPair m ans d).1⟩,
              ⟨BitVec.ofNat 64 (loopPair m ans d).2⟩) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro d m ans hd hm hm_le hm63 hd_le hfac hN hin
    rw [min_steps_loop0_eq_unfold]
    set M : Aeneas.Std.I64 := ⟨BitVec.ofNat 64 m⟩ with hM
    set A : Aeneas.Std.I64 := ⟨BitVec.ofNat 64 ans⟩ with hA
    set D : Aeneas.Std.I64 := ⟨BitVec.ofNat 64 d⟩ with hD
    have hbody : min_steps_loop0.body M A D =
        (D * D) >>= fun dd =>
          if dd ≤ M then
            min_steps_loop0_loop0 M A D >>= fun p =>
              (D + (1#i64)) >>= fun d1 => ok (ControlFlow.cont (p.1, p.2, d1))
          else ok (ControlFlow.done (M, A)) := rfl
    rw [hbody]
    have hd_lt : d < 2 ^ 63 := by omega
    have hdd63 : d * d < 2 ^ 63 := by nlinarith [hd_le]
    have hdd : D * D = Aeneas.Std.Result.ok (⟨BitVec.ofNat 64 (d * d)⟩ : Aeneas.Std.I64) := by
      rw [hD, I64_mul_ofNat d d hd_lt hd_lt hdd63]
    rw [hdd, Aeneas.Std.bind_tc_ok]
    by_cases hcond : 2 ≤ d ∧ d * d ≤ m
    · -- then branch
      have hddlt : d * d < 2 ^ 63 := lt_of_le_of_lt hcond.2 hm63
      rw [if_pos ((I64_mul_le_iff d m hddlt hm63).mpr hcond.2)]
      have hinner := min_steps_loop0_loop0_eq_nat d m ans hd hm hm63 hd_lt hfac hin
      have hadd : D + (1#i64) = Aeneas.Std.Result.ok (⟨BitVec.ofNat 64 (d + 1)⟩ : Aeneas.Std.I64) := by
        rw [hD]
        have h1 : (1#i64 : Aeneas.Std.I64) = ⟨BitVec.ofNat 64 1⟩ := rfl
        rw [h1, I64_add_ofNat d 1 hd_lt (by norm_num) (by omega)]
      rw [hinner, hadd]
      rw [Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_tc_ok]
      show min_steps_loop0 (⟨BitVec.ofNat 64 (divLoop d m ans).1⟩ : Aeneas.Std.I64)
            (⟨BitVec.ofNat 64 (divLoop d m ans).2⟩ : Aeneas.Std.I64)
            (⟨BitVec.ofNat 64 (d + 1)⟩ : Aeneas.Std.I64) = _
      obtain ⟨k, m', hmk', hm'pos, hm'nd, hspec⟩ := divLoop_spec d hd m ans hm
      have hm'le : m' ≤ m := by
        rw [hmk']
        have : m' * 1 ≤ m' * d ^ k := by
          apply Nat.mul_le_mul_left
          calc (1 : ℕ) = d ^ 0 := (pow_zero d).symm
          _ ≤ d ^ k := Nat.pow_le_pow_right (by omega) (Nat.zero_le k)
        simpa using this
      have hfac' : ∀ p : ℕ, p.Prime → p ∣ m' → d + 1 ≤ p := by
        intro p hp hpm'
        have hpm : p ∣ m := by rw [hmk']; exact Dvd.dvd.mul_right hpm' _
        have hpd : d ≤ p := hfac p hp hpm
        have hne : p ≠ d := by rintro rfl; exact hm'nd hpm'
        omega
      have hmeasure : m' - (d + 1) < N := by
        rw [← hN]
        have hdle : 2 * d ≤ m := by nlinarith [hd, hcond.2]
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · simp only [hk0, pow_zero, mul_one] at hmk'
          subst hmk'
          have : d + 1 ≤ m := by nlinarith [hd, hcond.2]
          omega
        · have hm'lt : m' < m := by
            rw [hmk']
            have hge : m' * d ≤ m' * d ^ k := by
              apply Nat.mul_le_mul_left
              calc d = d ^ 1 := (pow_one d).symm
              _ ≤ d ^ k := Nat.pow_le_pow_right (by omega) hkpos
            nlinarith [hm'pos]
          omega
      -- factor-sum relation for the invariant
      have hsumrel : (ans + d * k) + (Nat.primeFactorsList m').sum < 2 ^ 63 := by
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · simp only [hk0, pow_zero, mul_one, Nat.mul_zero, Nat.add_zero] at hmk' hin ⊢
          have hmm : m = m' := by simpa using hmk'
          rw [hmm] at hin; omega
        · -- d is prime: its prime factors divide m, hence ≥ d, forcing d prime
          have hm'ne : m' ≠ 0 := by omega
          have hdvd_m : d ^ k ∣ m := by rw [hmk']; exact dvd_mul_left (d ^ k) m'
          have hdprime : d.Prime := by
            by_contra hnp
            obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (n := d) (by omega)
            have hqd_m : q ∣ m :=
              dvd_trans hqdvd (dvd_trans (dvd_pow_self d (by omega)) hdvd_m)
            have hqfac := hfac q hq hqd_m
            have hqd' : q ≤ d := Nat.le_of_dvd (by omega) hqdvd
            have hqlt : q < d := by
              rcases lt_or_eq_of_le hqd' with h | h
              · exact h
              · exact absurd (h ▸ hq) hnp
            omega
          have hperm := Nat.perm_primeFactorsList_mul (a := m') (b := d ^ k) hm'ne
            (by positivity)
          have hsum : (Nat.primeFactorsList m).sum
              = (Nat.primeFactorsList m').sum + (Nat.primeFactorsList (d ^ k)).sum := by
            rw [hmk']
            calc (Nat.primeFactorsList (m' * d ^ k)).sum
                = (Nat.primeFactorsList m' ++ Nat.primeFactorsList (d ^ k)).sum :=
                  hperm.sum_eq
              _ = _ := by rw [List.sum_append]
          have hpow := Nat.Prime.primeFactorsList_pow hdprime k
          rw [hpow] at hsum
          simp only [List.sum_replicate, smul_eq_mul] at hsum
          -- hsum : sum m = sum m' + k * d
          rw [hsum, Nat.mul_comm k d] at hin; omega
      have hd31 : d ≤ 31 := by nlinarith [hd, hcond.2, hm_le]
      have hrec := ih (m' - (d + 1)) hmeasure (d + 1) m' (ans + d * k)
        (by omega) hm'pos (by omega) (by omega) (by omega) hfac' rfl hsumrel
      have hlpe : loopPair m ans d = loopPair m' (ans + d * k) (d + 1) := by
        rw [loopPair_eq, if_pos hcond]
        show loopPair (divLoop d m ans).1 (divLoop d m ans).2 (d + 1) = _
        rw [hspec]
      rw [hlpe, hspec]
      exact hrec
    · -- else branch
      have hddlt : ¬ (d * d ≤ m) := fun h => hcond ⟨hd, h⟩
      rw [if_neg (by rw [I64_mul_le_iff d m hdd63 hm63]; exact hddlt)]
      rw [Aeneas.Std.bind_tc_ok]
      show Aeneas.Std.Result.ok (M, A) = _
      have hlp : loopPair m ans d = (m, ans) := by
        rw [loopPair_eq, if_neg hcond]
      rw [hlp]

/-- The outer loop0 computes the final pair `(remaining m, accumulated ans)`. -/
theorem min_steps_loop0_eq_nat (d m ans : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hm_le : m ≤ 1000) (hm63 : m < 2 ^ 63) (hd_le : d ≤ 1000)
    (hfac : ∀ p : ℕ, p.Prime → p ∣ m → d ≤ p)
    (hin : ans + (Nat.primeFactorsList m).sum < 2 ^ 63) :
    min_steps_loop0
        (⟨BitVec.ofNat 64 m⟩ : Aeneas.Std.I64)
        (⟨BitVec.ofNat 64 ans⟩ : Aeneas.Std.I64)
        (⟨BitVec.ofNat 64 d⟩ : Aeneas.Std.I64)
      = ok (⟨BitVec.ofNat 64 (loopPair m ans d).1⟩,
            ⟨BitVec.ofNat 64 (loopPair m ans d).2⟩) :=
  min_steps_loop0_eq_nat_aux (m - d) d m ans hd hm hm_le hm63 hd_le hfac rfl hin

/-- The final value produced by `loopPair` matches the factor-sum computed by
    `loopLean`: `if 1 < mf then af + mf else af = ans + S(m)`. -/
theorem loopPair_val (N : ℕ) :
    ∀ d m ans : ℕ, 2 ≤ d → 1 ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ m → d ≤ p) → m - d = N →
      (if 1 < (loopPair m ans d).1 then
         (loopPair m ans d).2 + (loopPair m ans d).1
       else (loopPair m ans d).2)
        = ans + (Nat.primeFactorsList m).sum := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro d m ans hd hm hfac hN
    rw [loopPair_eq]
    by_cases hcond : 2 ≤ d ∧ d * d ≤ m
    · rw [if_pos hcond]
      obtain ⟨hd, hdd⟩ := hcond
      obtain ⟨k, m', hmk', hm'pos, hm'nd, hspec⟩ := divLoop_spec d hd m ans hm
      simp only [hspec]
      have hfac' : ∀ p : ℕ, p.Prime → p ∣ m' → d + 1 ≤ p := by
        intro p hp hpm'
        have hpm : p ∣ m := by rw [hmk']; exact Dvd.dvd.mul_right hpm' _
        have hpd : d ≤ p := hfac p hp hpm
        have hne : p ≠ d := by rintro rfl; exact hm'nd hpm'
        omega
      have hmeasure : m' - (d + 1) < N := by
        rw [← hN]
        have hdle : 2 * d ≤ m := by nlinarith [hd, hdd]
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · simp only [hk0, pow_zero, mul_one] at hmk'
          subst hmk'
          have : d + 1 ≤ m := by nlinarith [hd, hdd]
          omega
        · have hm'lt : m' < m := by
            rw [hmk']
            have hge : m' * d ≤ m' * d ^ k := by
              apply Nat.mul_le_mul_left
              calc d = d ^ 1 := (pow_one d).symm
              _ ≤ d ^ k := Nat.pow_le_pow_right (by omega) hkpos
            nlinarith [hm'pos]
          omega
      have hrec := ih (m' - (d + 1)) hmeasure (d + 1) m' (ans + d * k)
        (by omega) hm'pos hfac' rfl
      rw [hrec]
      -- goal: (ans + d*k) + sum m' = ans + sum m
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · simp only [hk0, pow_zero, mul_one] at hmk'
        subst hmk'
        simp [hk0]
      · have hm'ne : m' ≠ 0 := by omega
        have hperm := Nat.perm_primeFactorsList_mul (a := m') (b := d ^ k) hm'ne
          (by positivity)
        have hsum : (Nat.primeFactorsList m).sum
            = (Nat.primeFactorsList m').sum + (Nat.primeFactorsList (d ^ k)).sum := by
          rw [hmk']
          calc (Nat.primeFactorsList (m' * d ^ k)).sum
              = (Nat.primeFactorsList m' ++ Nat.primeFactorsList (d ^ k)).sum :=
                hperm.sum_eq
            _ = _ := by rw [List.sum_append]
        have hdprime : d.Prime := by
          by_contra hnp
          obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (n := d) (by omega)
          have hdk_dvd : d ^ k ∣ m := by rw [hmk']; exact dvd_mul_left (d ^ k) m'
          have hqd : q ∣ m :=
            dvd_trans hqdvd (dvd_trans (dvd_pow_self d (by omega)) hdk_dvd)
          have hqfac := hfac q hq hqd
          have hqd' : q ≤ d := Nat.le_of_dvd (by omega) hqdvd
          have hqlt : q < d := by
            rcases lt_or_eq_of_le hqd' with h | h
            · exact h
            · exact absurd (h ▸ hq) hnp
          omega
        have hpow := Nat.Prime.primeFactorsList_pow hdprime k
        rw [hpow] at hsum
        simp only [List.sum_replicate, smul_eq_mul] at hsum
        -- hsum : sum m = sum m' + k * d
        rw [hsum]; ring
    · rw [if_neg hcond]
      rcases Nat.lt_or_ge 1 m with hlt | hge
      · have hmprime : m.Prime := by
          by_contra hnp
          have hsq := Nat.minFac_sq_le_self (by omega) hnp
          have hmf_prime : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
          have hmf_dvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
          have hmf_ge : d ≤ Nat.minFac m := hfac _ hmf_prime hmf_dvd
          have : d * d ≤ m := by nlinarith [hsq, hmf_ge]
          omega
        rw [Nat.primeFactorsList_prime hmprime, if_pos hlt]
        simp
      · have hm1 : m = 1 := by omega
        subst hm1
        simp

/-- The first component of `loopPair` never exceeds the modulus. -/
theorem loopPair_fst_le (N : ℕ) :
    ∀ d m ans : ℕ, 2 ≤ d → 1 ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ m → d ≤ p) → m - d = N →
      (loopPair m ans d).1 ≤ m := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro d m ans hd hm hfac hN
    rw [loopPair_eq]
    by_cases hcond : 2 ≤ d ∧ d * d ≤ m
    · rw [if_pos hcond]
      obtain ⟨hd, hdd⟩ := hcond
      obtain ⟨k, m', hmk', hm'pos, hm'nd, hspec⟩ := divLoop_spec d hd m ans hm
      simp only [hspec]
      have hmeasure : m' - (d + 1) < N := by
        rw [← hN]
        have hdle : 2 * d ≤ m := by nlinarith [hd, hdd]
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · simp only [hk0, pow_zero, mul_one] at hmk'
          subst hmk'; omega
        · have hm'lt : m' < m := by
            rw [hmk']
            have hge : m' * d ≤ m' * d ^ k := by
              apply Nat.mul_le_mul_left
              calc d = d ^ 1 := (pow_one d).symm
              _ ≤ d ^ k := Nat.pow_le_pow_right (by omega) hkpos
            nlinarith [hm'pos]
          omega
      have hfac' : ∀ p : ℕ, p.Prime → p ∣ m' → d + 1 ≤ p := by
        intro p hp hpm'
        have hpm : p ∣ m := by rw [hmk']; exact Dvd.dvd.mul_right hpm' _
        have hpd : d ≤ p := hfac p hp hpm
        have hne : p ≠ d := by rintro rfl; exact hm'nd hpm'
        omega
      have hrec := ih (m' - (d + 1)) hmeasure (d + 1) m' (ans + d * k)
        (by omega) hm'pos hfac' rfl
      have hm'le : m' ≤ m := by
        rw [hmk']
        have : m' * 1 ≤ m' * d ^ k := by
          apply Nat.mul_le_mul_left
          calc (1 : ℕ) = d ^ 0 := (pow_zero d).symm
          _ ≤ d ^ k := Nat.pow_le_pow_right (by omega) (Nat.zero_le k)
        simpa using this
      exact le_trans hrec hm'le
    · rw [if_neg hcond]

/-- The second component of `loopPair` is bounded by the accumulated answer
    plus the factor-sum of the modulus. -/
theorem loopPair_snd_le (N : ℕ) :
    ∀ d m ans : ℕ, 2 ≤ d → 1 ≤ m →
      (∀ p : ℕ, p.Prime → p ∣ m → d ≤ p) → m - d = N →
      (loopPair m ans d).2 ≤ ans + (Nat.primeFactorsList m).sum := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro d m ans hd hm hfac hN
    rw [loopPair_eq]
    by_cases hcond : 2 ≤ d ∧ d * d ≤ m
    · rw [if_pos hcond]
      obtain ⟨hd, hdd⟩ := hcond
      obtain ⟨k, m', hmk', hm'pos, hm'nd, hspec⟩ := divLoop_spec d hd m ans hm
      simp only [hspec]
      have hfac' : ∀ p : ℕ, p.Prime → p ∣ m' → d + 1 ≤ p := by
        intro p hp hpm'
        have hpm : p ∣ m := by rw [hmk']; exact Dvd.dvd.mul_right hpm' _
        have hpd : d ≤ p := hfac p hp hpm
        have hne : p ≠ d := by rintro rfl; exact hm'nd hpm'
        omega
      have hmeasure : m' - (d + 1) < N := by
        rw [← hN]
        have hdle : 2 * d ≤ m := by nlinarith [hd, hdd]
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · simp only [hk0, pow_zero, mul_one] at hmk'
          subst hmk'
          have hdm : d + 1 ≤ m := by nlinarith [hd, hdd]
          omega
        · have hm'lt : m' < m := by
            rw [hmk']
            have hge : m' * d ≤ m' * d ^ k := by
              apply Nat.mul_le_mul_left
              calc d = d ^ 1 := (pow_one d).symm
              _ ≤ d ^ k := Nat.pow_le_pow_right (by omega) hkpos
            nlinarith [hm'pos]
          omega
      have hrec := ih (m' - (d + 1)) hmeasure (d + 1) m' (ans + d * k)
        (by omega) hm'pos hfac' rfl
      -- hrec : (loopPair m' (ans+d*k) (d+1)).2 ≤ (ans+d*k) + sum m'
      -- goal : (loopPair m' (ans+d*k) (d+1)).2 ≤ ans + sum m
      have hsum : (Nat.primeFactorsList m).sum
          = (Nat.primeFactorsList m').sum + k * d := by
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · simp only [hk0, pow_zero, mul_one] at hmk'
          rw [hmk', hk0]; ring
        · have hm'ne : m' ≠ 0 := by omega
          have hperm := Nat.perm_primeFactorsList_mul (a := m') (b := d ^ k) hm'ne
            (by positivity)
          calc (Nat.primeFactorsList m).sum
              = (Nat.primeFactorsList m').sum + (Nat.primeFactorsList (d ^ k)).sum := by
                rw [hmk']
                calc (Nat.primeFactorsList (m' * d ^ k)).sum
                    = (Nat.primeFactorsList m' ++ Nat.primeFactorsList (d ^ k)).sum :=
                      hperm.sum_eq
                  _ = _ := by rw [List.sum_append]
            _ = _ := by
                have hdprime : d.Prime := by
                  by_contra hnp
                  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (n := d) (by omega)
                  have hdk_dvd : d ^ k ∣ m := by rw [hmk']; exact dvd_mul_left (d ^ k) m'
                  have hqd : q ∣ m :=
                    dvd_trans hqdvd (dvd_trans (dvd_pow_self d (by omega)) hdk_dvd)
                  have hqfac := hfac q hq hqd
                  have hqd' : q ≤ d := Nat.le_of_dvd (by omega) hqdvd
                  have hqlt : q < d := by
                    rcases lt_or_eq_of_le hqd' with h | h
                    · exact h
                    · exact absurd (h ▸ hq) hnp
                  omega
                have hpow := Nat.Prime.primeFactorsList_pow hdprime k
                rw [hpow]; simp [List.sum_replicate, smul_eq_mul]
      rw [hsum]
      calc (loopPair m' (ans + d * k) (d + 1)).2
          ≤ (ans + d * k) + (Nat.primeFactorsList m').sum := hrec
        _ = ans + ((Nat.primeFactorsList m').sum + k * d) := by ring
    · rw [if_neg hcond]
      have hle : ans ≤ ans + (Nat.primeFactorsList m).sum := Nat.le_add_right _ _
      exact hle

/-- For a list of natural numbers each at least `2`, the sum is at most the
    product. -/
theorem List.sum_le_prod_of_two_le {l : List ℕ} (h : ∀ a ∈ l, 2 ≤ a) :
    l.sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 2 ≤ a := h a (by simp)
    have ht : ∀ b ∈ t, 2 ≤ b := fun b hb => h b (by simp [hb])
    have iht := ih ht
    have hprod : (a :: t).prod = a * t.prod := by simp
    have hsum : (a :: t).sum = a + t.sum := by simp
    rw [hsum, hprod]
    -- goal: a + t.sum ≤ a * t.prod
    rcases t with _ | ⟨b, t'⟩
    · -- t = [] : t.sum = 0, t.prod = 1, goal a ≤ a * 1 = a
      simp
    · -- t = b :: t' nonempty, prod ≥ 2
      have hb : 2 ≤ b := ht b (by simp)
      have htp : (b :: t').prod ≤ a * (b :: t').prod :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hsle : (b :: t').sum ≤ (b :: t').prod := iht
      have hbprod : 2 ≤ (b :: t').prod := by
        rw [List.prod_cons]
        have hrest : 1 ≤ t'.prod :=
          List.one_le_prod (by intro x hx; have := ht x (List.mem_cons_of_mem _ hx); omega)
        nlinarith [hb, hrest]
      nlinarith [htp, hsle, ha, hbprod]

/-- The sum of the prime factors of `n` (with multiplicity) is at most `n`. -/
theorem primeFactorsList_sum_le (n : ℕ) :
    (Nat.primeFactorsList n).sum ≤ n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have hprod : (Nat.primeFactorsList n).prod = n := Nat.prod_primeFactorsList (by omega)
    have hle : (Nat.primeFactorsList n).sum ≤ (Nat.primeFactorsList n).prod := by
      apply List.sum_le_prod_of_two_le
      intro a ha
      have := Nat.prime_of_mem_primeFactorsList ha
      exact this.two_le
    rw [hprod] at hle
    exact hle

/-- A composite number (in the sense of having a factorization `a * b` with
    `2 ≤ a, b`) is not prime. -/
theorem not_prime_of_composite (n : ℕ) (hcomp : ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = n) :
    ¬ n.Prime := by
  obtain ⟨a, b, ha, hb, hab⟩ := hcomp
  intro hprime
  -- a ∣ n, and a ≠ 1, a ≠ n (since b ≥ 2 ⇒ a < n)
  have hadvd : a ∣ n := ⟨b, hab.symm⟩
  rcases (hprime.eq_one_or_self_of_dvd a hadvd) with h1 | hn
  · omega
  · -- a = n, but a * b = n with b ≥ 2 ⇒ n = a*b ≥ a*2 > a
    subst hn
    nlinarith

/-- For a composite `n ≠ 4` (with `2 ≤ n`), the sum of its prime factors (with
    multiplicity) is strictly less than `n`. -/
theorem primeFactorsList_sum_lt_of_composite (n : ℕ) (hn : 2 ≤ n)
    (hcomp : ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = n) (hn4 : n ≠ 4) :
    (Nat.primeFactorsList n).sum < n := by
  have hn1 : n ≠ 1 := by omega
  have hn0 : n ≠ 0 := by omega
  set p := Nat.minFac n with hp
  have hpprime : p.Prime := Nat.minFac_prime hn1
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  obtain ⟨q, hq⟩ := hpdvd
  have hp2 : 2 ≤ p := hpprime.two_le
  -- q ≥ 2
  have hq2 : 2 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at hq; omega
    · -- q ≥ 1; if q = 1 then n = p prime, contradiction
      rcases Nat.lt_or_ge q 2 with hlt | hge
      · -- q = 1
        have hq1 : q = 1 := by omega
        subst hq1
        have hnp : ¬ n.Prime := not_prime_of_composite n hcomp
        have : n = p := by rw [hq]; ring
        exact absurd (this ▸ hpprime) hnp
      · exact hge
  -- sum splitting: S(n) = S(p) + S(q) = p + S(q)
  have hperm := Nat.perm_primeFactorsList_mul (a := p) (b := q) (by omega) (by omega)
  have hsum_eq : (Nat.primeFactorsList n).sum
      = (Nat.primeFactorsList p).sum + (Nat.primeFactorsList q).sum := by
    rw [hq, hperm.sum_eq]; exact List.sum_append
  have hp_sum : (Nat.primeFactorsList p).sum = p := by
    rw [Nat.primeFactorsList_prime hpprime]; simp
  have hq_le : (Nat.primeFactorsList q).sum ≤ q := primeFactorsList_sum_le q
  have hn_eq : n = p * q := by rw [hq]
  -- p + q < n = p * q, since (p-1)(q-1) > 1 (fails only at p=q=2 i.e. n=4)
  have hpq_lt : p + q < p * q := by
    rcases Nat.lt_or_ge p 3 with hp3 | hp3
    · -- p = 2, so need q ≥ 3 (else n = 4)
      have hp2' : p = 2 := by omega
      have hq3 : 3 ≤ q := by
        rcases Nat.lt_or_ge q 3 with h | h
        · -- q = 2; then n = p*q = 4
          have hq2' : q = 2 := by omega
          rw [hp2', hq2'] at hn_eq; omega
        · exact h
      nlinarith [hp2', hq3]
    · nlinarith [hp3, hq2]
  rw [hsum_eq, hp_sum]
  omega

/-- Characterization of `min_steps` on a small nonnegative input `n = ⟨N⟩`:
    it returns the sum of the prime factors of `N` (with multiplicity). -/
theorem min_steps_eq_sum (N : ℕ) (hN : 1 ≤ N) (hle : N ≤ 1000) :
    min_steps (⟨BitVec.ofNat 64 N⟩ : Aeneas.Std.I64)
      = ok (⟨BitVec.ofNat 64 ((Nat.primeFactorsList N).sum)⟩ : Aeneas.Std.I64) := by
  have hmpr : ∀ p : ℕ, p.Prime → p ∣ N → 2 ≤ p := fun p hp _ => hp.two_le
  have h63 : N < 2 ^ 63 := by omega
  have hsum63 : (Nat.primeFactorsList N).sum < 2 ^ 63 := by
    have : (Nat.primeFactorsList N).sum ≤ N := primeFactorsList_sum_le N
    omega
  -- invariant for loop0 with d = 2
  have hinv : ∀ p : ℕ, p.Prime → p ∣ N → 2 ≤ p := hmpr
  have hloop := min_steps_loop0_eq_nat 2 N 0 (by norm_num) hN hle h63 (by norm_num)
    hinv (by omega)
  -- bounds on loopPair components
  have hfst : (loopPair N 0 2).1 ≤ N := loopPair_fst_le (N - 2) 2 N 0 (by norm_num) hN hinv rfl
  have hsnd : (loopPair N 0 2).2 ≤ (Nat.primeFactorsList N).sum := by
    have := loopPair_snd_le (N - 2) 2 N 0 (by norm_num) hN hinv rfl
    simpa using this
  have hfst63 : (loopPair N 0 2).1 < 2 ^ 63 := by omega
  have hsnd63 : (loopPair N 0 2).2 < 2 ^ 63 := by omega
  -- unfold min_steps
  show (min_steps_loop0 (⟨BitVec.ofNat 64 N⟩ : Aeneas.Std.I64) (0#i64) (2#i64) >>= fun r =>
        if r.1 > (1#i64) then r.2 + r.1 else ok r.2) = _
  have hzero : (0#i64 : Aeneas.Std.I64) = ⟨BitVec.ofNat 64 0⟩ := rfl
  have htwo : (2#i64 : Aeneas.Std.I64) = ⟨BitVec.ofNat 64 2⟩ := rfl
  rw [hzero, htwo] at *
  rw [hloop, Aeneas.Std.bind_tc_ok]
  have hval := loopPair_val (N - 2) 2 N 0 (by norm_num) hN hinv rfl
  -- abbreviations
  set mf := (loopPair N 0 2).1 with hmf
  set af := (loopPair N 0 2).2 with haf
  -- the I64 `if` condition `(⟨mf⟩ : I64) > 1#i64` is equivalent to `1 < mf`
  have hcond_iff : (((⟨BitVec.ofNat 64 mf⟩ : Aeneas.Std.I64)) > (1#i64)) ↔ (1 < mf) := by
    have h1 : (1#i64 : Aeneas.Std.I64) = ⟨BitVec.ofNat 64 1⟩ := rfl
    rw [gt_iff_lt, IScalar.lt_equiv, h1, I64_coe_ofNat mf hfst63,
      show ((⟨BitVec.ofNat 64 1⟩ : Aeneas.Std.I64) : Int) = (1 : Int) from rfl]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  by_cases hgt : 1 < mf
  · rw [if_pos (hcond_iff.mpr hgt)]
    -- result = ok (af + mf) = ok S
    have heq : af + mf = (Nat.primeFactorsList N).sum := by
      have := hval
      rw [if_pos hgt] at this
      omega
    have hgoal := I64_add_ofNat af mf hsnd63 hfst63 (by omega)
    rw [heq] at hgoal
    exact hgoal
  · rw [if_neg (fun h => hgt (hcond_iff.mp h))]
    -- result = ok af = ok S
    have heq : af = (Nat.primeFactorsList N).sum := by
      have := hval
      rw [if_neg hgt] at this
      omega
    show Aeneas.Std.Result.ok (⟨BitVec.ofNat 64 af⟩ : Aeneas.Std.I64)
        = ok (⟨BitVec.ofNat 64 ((Nat.primeFactorsList N).sum)⟩ : Aeneas.Std.I64)
    rw [heq]

end Aegis.MinSteps

end -- Aegis.MinSteps.Code.Helper

/-!
# Specifications of `Aegis.MinSteps.min_steps`

LeetCode problem `2-keys-keyboard`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.MinSteps

inductive Op where
  | copyAll
  | paste
  deriving DecidableEq, Repr

def Op.step : Op → ℤ × ℤ → ℤ × ℤ
  | .copyAll, st => (st.1, st.1)
  | .paste, st => (st.1 + st.2, st.2)

def runOps (st : ℤ × ℤ) : List Op → ℤ × ℤ
  | [] => st
  | o :: os => runOps (Op.step o st) os

def ReachesIn (n : ℤ) (k : ℕ) : Prop :=
  ∃ ops : List Op, ops.length = k ∧ (runOps (1, 0) ops).1 = n

def IsLeastStepCount (n r : ℤ) : Prop :=
  0 ≤ r ∧ ReachesIn n r.toNat ∧ ∀ k : ℕ, ReachesIn n k → r.toNat ≤ k

def IntPrime (m : ℤ) : Prop :=
  2 ≤ m ∧ ∀ d : ℤ, 1 ≤ d → d ∣ m → d = 1 ∨ d = m

def IntOddPrime (m : ℤ) : Prop :=
  2 < m ∧ ∀ d : ℤ, 1 ≤ d → d ∣ m → d = 1 ∨ d = m

def IntComposite (m : ℤ) : Prop :=
  ∃ a b : ℤ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = m

def IntPrimePower (n p : ℤ) (k : ℕ) : Prop :=
  IntPrime p ∧ 2 ≤ k ∧ n = p ^ k

def IntTwoPrimePower (n p q : ℤ) (a b : ℕ) : Prop :=
  IntPrime p ∧ IntPrime q ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ b ∧ n = p ^ a * q ^ b

def IntLeastPrimeDivisor (p n : ℤ) : Prop :=
  IntPrime p ∧ p ∣ n ∧ ∀ q : ℤ, IntPrime q → q ∣ n → p ≤ q

def FactorSums (n s : ℤ) : Prop :=
  ∃ l : List ℤ, (∀ a ∈ l, 2 ≤ a) ∧ l.prod = n ∧ l.sum = s

/-- The function returns a result r and r is the least nonnegative integer k for which there exists a finite sequence of k operations, each operation being either Copy All or Paste, starting from the state (screen = 1, clipboard = 0), where Copy All changes a state (s, c) to (s, s) and Paste changes (s, c) to (s + c, c), such that after the k operations the screen equals n. The clipboard after the last operation is unconstrained.
  Preconditions: 1 <= n <= 1000 (n is the i64 parameter, interpreted as a mathematical integer). -/
theorem spec_1 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ IsLeastStepCount n.val r.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ IsLeastStepCount n.val r.val) := by
  sorry

/-- The function returns a result r; in particular, it does not fail, overflow, or panic on any input in this range.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_2 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r) := by
  sorry

/-- The function returns a result r and r >= 0.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_3 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 0 ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 0 ≤ r.val) := by
  sorry

/-- The function returns a result r and r <= n.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_4 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val ≤ n.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val ≤ n.val) := by
  sorry

/-- The function returns a result r and r >= 2.
  Preconditions: 2 <= n <= 1000. -/
theorem spec_5 (n : Aeneas.Std.I64) (h1 : 2 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 2 ≤ r.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 2 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 2 ≤ r.val) := by
  sorry

/-- The function returns a result r and r = 0.
  Preconditions: n = 1. -/
theorem spec_6 (n : Aeneas.Std.I64) (hn : n.val = 1) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = 0 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn : n.val = 1), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = 0) := by
  sorry

/-- The function returns a result r and r = 2.
  Preconditions: n = 2. -/
theorem spec_7 (n : Aeneas.Std.I64) (hn : n.val = 2) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = 2 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn : n.val = 2), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = 2) := by
  sorry

/-- The function returns a result r and r >= 3.
  Preconditions: 3 <= n <= 1000. -/
theorem spec_8 (n : Aeneas.Std.I64) (h1 : 3 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 3 ≤ r.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 3 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 3 ≤ r.val) := by
  sorry

/-- The function returns a result r and r = n.
  Preconditions: 1 <= n <= 1000 and n is an odd prime (n > 2 and its only positive divisors are 1 and n). -/
theorem spec_9 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (hp : IntOddPrime n.val) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = n.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (hp : IntOddPrime n.val), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = n.val) := by
  sorry

/-- The function returns a result r and r < n.
  Preconditions: 1 <= n <= 1000, n is composite, and n != 4. -/
theorem spec_10 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (hc : IntComposite n.val) (h4 : n.val ≠ 4) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val < n.val := by
  -- work with the natural-number value N of n
  set N : ℕ := n.val.toNat with hNdef
  have hNval : (N : ℤ) = n.val := by
    rw [hNdef]; omega
  -- n is composite and ≠ 4, with 2 ≤ N ≤ 1000
  have hn2 : 2 ≤ N := by
    have : (2 : ℤ) ≤ (N : ℤ) := by
      rw [hNval]
      obtain ⟨a, b, ha, hb, hab⟩ := hc
      nlinarith [hab, ha, hb]
    exact_mod_cast this
  have h2N : N ≤ 1000 := by
    have : (N : ℤ) ≤ 1000 := by rw [hNval]; exact h2
    exact_mod_cast this
  have h4N : N ≠ 4 := by
    intro hcon
    apply h4
    rw [← hNval, hcon]; norm_num
  -- the natural-number factorization of N
  have hcomp : ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = N := by
    obtain ⟨a, b, ha, hb, hab⟩ := hc
    refine ⟨a.toNat, b.toNat, ?_, ?_, ?_⟩
    · omega
    · omega
    · have : ((a.toNat : ℤ) * (b.toNat : ℤ)) = ((N : ℤ)) := by
        rw [hNval]; push_cast [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ a),
          Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ b)]
          <;> rw [hab]
      exact_mod_cast this
  -- rewrite n as the ofNat cast of its value
  have h63 : N < 2 ^ 63 := by
    have : (N : ℤ) < 2 ^ 63 := by rw [hNval]; omega
    exact_mod_cast this
  have hroundtrip : n = (⟨BitVec.ofNat 64 N⟩ : Aeneas.Std.I64) := by
    apply Aeneas.Std.IScalar.val_eq_imp
    rw [Aegis.MinSteps.I64_val_ofNat N h63, hNval]
  -- compute min_steps
  have hsum := Aegis.MinSteps.min_steps_eq_sum N (by omega) h2N
  rw [hroundtrip]
  -- the factor-sum is < N
  have hlt := Aegis.MinSteps.primeFactorsList_sum_lt_of_composite N hn2 hcomp h4N
  refine ⟨⟨BitVec.ofNat 64 (Nat.primeFactorsList N).sum⟩, ?_, ?_⟩
  · rw [hsum]
  · show (BitVec.ofNat 64 (Nat.primeFactorsList N).sum).toInt < (⟨BitVec.ofNat 64 N⟩ : Aeneas.Std.I64).val
    have hle : (Nat.primeFactorsList N).sum < 2 ^ 63 := by omega
    have hL : (BitVec.ofNat 64 (Nat.primeFactorsList N).sum).toInt
        = ((Nat.primeFactorsList N).sum : ℤ) :=
      Aegis.MinSteps.I64_val_ofNat (Nat.primeFactorsList N).sum hle
    have hR : ((⟨BitVec.ofNat 64 N⟩ : Aeneas.Std.I64).val) = (N : ℤ) :=
      Aegis.MinSteps.I64_val_ofNat N h63
    rw [hL, hR]
    exact_mod_cast hlt

theorem spec_10_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (hc : IntComposite n.val) (h4 : n.val ≠ 4), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val < n.val) := by
  sorry

/-- The function returns a result r and r = k * p.
  Preconditions: 1 <= n <= 1000 and n = p^k for some prime p and integer k >= 2. -/
theorem spec_11 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (p : ℤ) (k : ℕ) (hpk : IntPrimePower n.val p k) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = (k : ℤ) * p := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (p : ℤ) (k : ℕ) (hpk : IntPrimePower n.val p k), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = (k : ℤ) * p) := by
  sorry

/-- The function returns a result r and r = a * p + b * q.
  Preconditions: 1 <= n <= 1000 and n = p^a * q^b where p and q are distinct primes and a >= 1, b >= 1 are integers. -/
theorem spec_12 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (p q : ℤ) (a b : ℕ) (hpq : IntTwoPrimePower n.val p q a b) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = (a : ℤ) * p + (b : ℤ) * q := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (p q : ℤ) (a b : ℕ) (hpq : IntTwoPrimePower n.val p q a b), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = (a : ℤ) * p + (b : ℤ) * q) := by
  sorry

/-- The function returns a result r and n <= 2^r, where 2^r is the usual integer power and r is the nonnegative operation count.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_13 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ n.val ≤ (2 : ℤ) ^ r.val.toNat := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ n.val ≤ (2 : ℤ) ^ r.val.toNat) := by
  sorry

/-- The function returns a result r and r >= p.
  Preconditions: 1 <= n <= 1000, n > 1, and p is the smallest prime divisor of n (the least prime p such that p divides n). -/
theorem spec_14 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) (hgt : 1 < n.val)
    (p : ℤ) (hp : IntLeastPrimeDivisor p n.val) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ p ≤ r.val := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) (hgt : 1 < n.val)
    (p : ℤ) (hp : IntLeastPrimeDivisor p n.val), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ p ≤ r.val) := by
  sorry

/-- The function returns a result r and there exists a finite sequence of exactly r operations, each being Copy All or Paste, starting from the state (screen = 1, clipboard = 0), where Copy All changes (s, c) to (s, s) and Paste changes (s, c) to (s + c, c), such that after the r operations the screen equals n.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_15 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ ReachesIn n.val r.val.toNat := by
  sorry

theorem spec_15_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ ReachesIn n.val r.val.toNat) := by
  sorry

/-- The function returns a result r; r = 0 when n = 1, and for n >= 2, r equals the sum of the prime factors of n counted with multiplicity (equivalently, the minimum over all factorizations n = a1 * ... * ak with each ai >= 2 of a1 + ... + ak).
  Preconditions: 1 <= n <= 1000. -/
theorem spec_16 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧
      (n.val = 1 → r.val = 0) ∧
      (2 ≤ n.val →
        FactorSums n.val r.val ∧ ∀ s : ℤ, FactorSums n.val s → r.val ≤ s) := by
  sorry

theorem spec_16_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧
      (n.val = 1 → r.val = 0) ∧
      (2 ≤ n.val →
        FactorSums n.val r.val ∧ ∀ s : ℤ, FactorSums n.val s → r.val ≤ s)) := by
  sorry

end AegisSpec.MinSteps
