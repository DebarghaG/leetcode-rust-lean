import Aegis.HasAlternatingBits.Code.Funs

/-
Proof of `spec_8` (binary-number-with-alternating-bits).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.HasAlternatingBits.AltBitsHelper

open Aeneas Aeneas.Std Result ControlFlow Error

namespace AltBitsDev

theorem mod_eq (x : Aeneas.Std.I64) :
    x % (2#i64) = ok (⟨x.bv.srem ((2#i64 : Aeneas.Std.I64).bv)⟩ : Aeneas.Std.I64) := by
  show x.rem (2#i64) = _
  unfold Aeneas.Std.IScalar.rem
  have hne : ((2#i64 : Aeneas.Std.I64).val != 0) = true := by
    simp only [show (2#i64 : Aeneas.Std.I64).val = 2 from by decide]; rfl
  rw [if_pos hne]

theorem div_eq (x : Aeneas.Std.I64) :
    x / (2#i64) = ok (⟨x.bv.sdiv ((2#i64 : Aeneas.Std.I64).bv)⟩ : Aeneas.Std.I64) := by
  show x.div (2#i64) = _
  unfold Aeneas.Std.IScalar.div
  have hne : ((2#i64 : Aeneas.Std.I64).val != 0) = true := by
    simp only [show (2#i64 : Aeneas.Std.I64).val = 2 from by decide]; rfl
  rw [if_pos hne]
  have hf : decide ((2#i64 : Aeneas.Std.I64).val = -1) = false := by
    simp only [show (2#i64 : Aeneas.Std.I64).val = 2 from by decide]; decide
  rw [hf]
  rw [if_pos (by simp)]

-- value of the mod result
theorem mod_val (x : Aeneas.Std.I64) (hx : 0 ≤ x.val) :
    (⟨x.bv.srem ((2#i64 : Aeneas.Std.I64).bv)⟩ : Aeneas.Std.I64).val = x.val % 2 := by
  show (x.bv.srem ((2#i64 : Aeneas.Std.I64).bv)).toInt = x.val % 2
  rw [BitVec.toInt_srem]
  have h2 : ((2#i64 : Aeneas.Std.I64).bv).toInt = 2 := by decide
  rw [h2]
  show x.bv.toInt.tmod 2 = x.bv.toInt % 2
  have hxv : x.bv.toInt = x.val := rfl
  rw [hxv]
  rw [Int.tmod_eq_emod]
  have : (0 : ℤ) ≤ x.val := hx
  simp [this]

-- value of the div result
theorem div_val (x : Aeneas.Std.I64) (hx : 0 ≤ x.val) :
    (⟨x.bv.sdiv ((2#i64 : Aeneas.Std.I64).bv)⟩ : Aeneas.Std.I64).val = x.val / 2 := by
  show (x.bv.sdiv ((2#i64 : Aeneas.Std.I64).bv)).toInt = x.val / 2
  rw [BitVec.toInt_sdiv_of_ne_or_ne]
  · show x.bv.toInt.tdiv 2 = x.val / 2
    have hxv : x.bv.toInt = x.val := rfl
    rw [hxv]
    have : x.val.tdiv 2 = x.val / 2 + (if 0 ≤ x.val ∨ (2:ℤ) ∣ x.val then 0 else (2:ℤ).sign) :=
      Int.tdiv_eq_ediv
    rw [this]
    simp [hx]
  · right
    show ((2#i64 : Aeneas.Std.I64).bv) ≠ (-1 : BitVec 64)
    decide

theorem bounds64 (b : ℤ) (h : -2 ^ 63 ≤ b ∧ b ≤ 2 ^ 63 - 1) :
    -2 ^ (IScalarTy.I64.numBits - 1) ≤ b ∧ b < 2 ^ (IScalarTy.I64.numBits - 1) := by
  have : IScalarTy.I64.numBits = 64 := by decide
  rw [this]; omega

theorem i64_bounds (n : Aeneas.Std.I64) : -2 ^ 63 ≤ n.val ∧ n.val ≤ 2 ^ 63 - 1 := by
  have h1 := @BitVec.le_toInt 64 n.bv
  have h2 := @BitVec.toInt_lt 64 n.bv
  simp only [Aeneas.Std.IScalar.val] at h1 h2 ⊢
  norm_num at h1 h2 ⊢
  omega

-- helper: build an I64 from a value with bound proof
noncomputable def mkI64 (b : ℤ) (h : -2 ^ 63 ≤ b ∧ b ≤ 2 ^ 63 - 1) : Aeneas.Std.I64 :=
  Aeneas.Std.I64.ofInt b (by
    have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := by decide
    have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
    omega)

@[simp] theorem mkI64_val (b : ℤ) (h : -2 ^ 63 ≤ b ∧ b ≤ 2 ^ 63 - 1) :
    (mkI64 b h).val = b := by
  unfold mkI64
  exact IScalar.ofInt_val_eq (bounds64 b h)

-- full one-step computation of the loop body
theorem body_eq (x prev : Aeneas.Std.I64) :
    Aegis.HasAlternatingBits.has_alternating_bits_loop.body x prev =
      (if 0 < x.val then
          (if x.val % 2 = prev.val then
             (ok (done false) : Result (ControlFlow (Aeneas.Std.I64 × Aeneas.Std.I64) Bool))
          else
             ok (cont (mkI64 (x.val / 2) (by have := i64_bounds x; omega),
                   mkI64 (x.val % 2) (by have := i64_bounds x; omega))))
       else ok (done true)) := by
  unfold Aegis.HasAlternatingBits.has_alternating_bits_loop.body
  by_cases hpos : 0 < x.val
  · have hxgt : x > (0#i64 : Aeneas.Std.I64) := by
      show x.val > (0#i64 : Aeneas.Std.I64).val; simpa using hpos
    rw [if_pos hxgt, mod_eq, div_eq, Aeneas.Std.bind_ok, Aeneas.Std.bind_ok, if_pos hpos]
    -- the two result values equal the mkI64 ones
    have hmod : (⟨x.bv.srem ((2#i64 : Aeneas.Std.I64).bv)⟩ : Aeneas.Std.I64)
        = mkI64 (x.val % 2) (by have := i64_bounds x; omega) := by
      apply IScalar.val_eq_imp
      rw [mod_val x (le_of_lt hpos), mkI64_val]
    have hdiv : (⟨x.bv.sdiv ((2#i64 : Aeneas.Std.I64).bv)⟩ : Aeneas.Std.I64)
        = mkI64 (x.val / 2) (by have := i64_bounds x; omega) := by
      apply IScalar.val_eq_imp
      rw [div_val x (le_of_lt hpos), mkI64_val]
    rw [hmod, hdiv]
    -- conditions match
    have hiff : (mkI64 (x.val % 2) (by have := i64_bounds x; omega) = prev)
        ↔ (x.val % 2 = prev.val) := by
      constructor
      · intro hc; rw [← mkI64_val (x.val % 2) (by have := i64_bounds x; omega), hc]
      · intro hc; apply IScalar.val_eq_imp; rw [mkI64_val]; exact hc
    by_cases hcur : x.val % 2 = prev.val
    · rw [if_pos (hiff.mpr hcur), if_pos hcur]
    · rw [if_neg (fun hc => hcur (hiff.mp hc)), if_neg hcur]
  · rw [if_neg (show ¬ x > (0#i64 : Aeneas.Std.I64) by
        intro hc; exact hpos (by show (0#i64 : Aeneas.Std.I64).val < x.val; simpa using hc)),
        if_neg hpos]

-- one reduction step of the Aeneas loop
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (s : α) :
    Aeneas.Std.loop body s =
      (do let r ← body s;
          match r with
          | cont y => Aeneas.Std.loop body y
          | done y => ok y) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

-- clean recursive predicate on integer values
def checkAlt (v : ℤ) (prev : ℤ) : Bool :=
  if 0 < v then (if v % 2 = prev then false else checkAlt (v / 2) (v % 2)) else true
termination_by v.toNat
decreasing_by
  · simp_wf; omega

-- the loop computes checkAlt on the values, by strong induction on x.val.toNat
theorem loop_eq_aux (N : ℕ) : ∀ (x prev : Aeneas.Std.I64), x.val.toNat = N →
    Aegis.HasAlternatingBits.has_alternating_bits_loop x prev =
      ok (checkAlt x.val prev.val) := by
  induction N using Nat.strong_induction_on with
  | _ m IH =>
    intro x prev hx
    unfold Aegis.HasAlternatingBits.has_alternating_bits_loop
    rw [loop_step]
    dsimp only
    rw [body_eq]
    by_cases hpos : 0 < x.val
    · rw [if_pos hpos]
      by_cases hcur : x.val % 2 = prev.val
      · -- cur = prev → done false
        rw [if_pos hcur, Aeneas.Std.bind_ok]
        change (ok false : Result Bool) = ok (checkAlt x.val prev.val)
        unfold checkAlt
        rw [if_pos hpos, if_pos hcur]
      · -- cur ≠ prev → recurse
        rw [if_neg hcur, Aeneas.Std.bind_ok]
        -- apply the induction hypothesis
        have hlt : (mkI64 (x.val / 2) (by have := i64_bounds x; omega)).val.toNat < m := by
          rw [mkI64_val]
          have h2 : (0 : ℤ) ≤ x.val := le_of_lt hpos
          have h3 : (x.val / 2).toNat = x.val.toNat / 2 := by
            omega
          rw [h3, hx]
          omega
        have hrec := IH _ hlt (mkI64 (x.val / 2) (by have := i64_bounds x; omega))
            (mkI64 (x.val % 2) (by have := i64_bounds x; omega)) rfl
        change Aegis.HasAlternatingBits.has_alternating_bits_loop
            (mkI64 (x.val / 2) (by have := i64_bounds x; omega))
            (mkI64 (x.val % 2) (by have := i64_bounds x; omega)) = _
        rw [hrec]
        congr 1
        rw [mkI64_val, mkI64_val]
        conv_rhs => unfold checkAlt
        rw [if_pos hpos, if_neg hcur]
    · -- negative or zero: done true
      rw [if_neg hpos, Aeneas.Std.bind_ok]
      change (ok true : Result Bool) = ok (checkAlt x.val prev.val)
      unfold checkAlt
      rw [if_neg hpos]

theorem loop_eq (x prev : Aeneas.Std.I64) :
    Aegis.HasAlternatingBits.has_alternating_bits_loop x prev =
      ok (checkAlt x.val prev.val) :=
  loop_eq_aux x.val.toNat x prev rfl

/-- The full function computes `checkAlt` on the value-level bits. -/
theorem has_alt_eq (n : Aeneas.Std.I64) (hn : 0 ≤ n.val) :
    Aegis.HasAlternatingBits.has_alternating_bits n =
      ok (checkAlt (n.val / 2) (n.val % 2)) := by
  unfold Aegis.HasAlternatingBits.has_alternating_bits
  rw [mod_eq, div_eq, Aeneas.Std.bind_ok, Aeneas.Std.bind_ok, loop_eq]
  congr 1
  rw [div_val n hn, mod_val n hn]

/-! ### Number theory: alternating-bit numbers -/

/-- `pow2DivThree k = floor(2^(k+1)/3)`. Copied from `Specs.lean`'s namespace. -/
def pow2DivThree' (k : ℕ) : ℤ := ((2 : ℤ) ^ (k + 1)) / 3

/-- floor(4a/3) = a + floor(a/3) for nonnegative a. -/
theorem floor_four_mul_div_three (a : ℤ) (ha : 0 ≤ a) :
    (4 * a) / 3 = a + a / 3 := by
  have hq := Int.emod_add_ediv_mul a 3
  have hmod := Int.emod_nonneg a (by norm_num : (3:ℤ) ≠ 0)
  have hmod3 := Int.emod_lt_of_pos a (by norm_num : (0:ℤ) < 3)
  set q := a / 3 with hqdef
  set r := a % 3 with hrdef
  -- a = 3*q + r, 0 ≤ r < 3
  have key : 4 * a = r + 3 * (a + q) := by omega
  have hr0 : 0 ≤ r := hmod
  have hr3 : r < 3 := hmod3
  -- (r + 3*(a+q))/3 = r/3 + (a+q) = a+q since 0 ≤ r < 3
  have hdiv : (r + 3 * (a + q)) / 3 = r / 3 + (a + q) :=
    Int.add_mul_ediv_left r (a + q) (by norm_num : (3:ℤ) ≠ 0)
  have hrdiv : r / 3 = 0 := by omega
  rw [key, hdiv, hrdiv]; ring

/-- Recurrence for `pow2DivThree'`: p(k) = 2^(k-1) + p(k-2), for k ≥ 2. -/
theorem pow2DivThree_rec (k : ℕ) (hk : 2 ≤ k) :
    pow2DivThree' k = 2 ^ (k - 1) + pow2DivThree' (k - 2) := by
  unfold pow2DivThree'
  have hexp : (2 : ℤ) ^ (k + 1) = 4 * 2 ^ (k - 1) := by
    have hk1 : k + 1 = (k - 1) + 2 := by omega
    rw [hk1, pow_add]; ring
  have hexp2 : (2 : ℤ) ^ ((k - 2) + 1) = 2 ^ (k - 1) := by
    congr 1; omega
  rw [hexp, hexp2]
  have hpos : (0 : ℤ) ≤ 2 ^ (k - 1) := by positivity
  exact floor_four_mul_div_three (2 ^ (k - 1)) hpos

/-- Mod-3 cycle of `2^(k+1)`. -/
theorem pow2_succ_mod_three (k : ℕ) :
    (2 : ℤ) ^ (k + 1) % 3 = if k % 2 = 0 then 2 else 1 := by
  induction k with
  | zero => decide
  | succ n ih =>
    have hstep : (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    rw [hstep, Int.mul_emod, ih]
    rcases Nat.even_or_odd n with he | ho
    · have hn : n % 2 = 0 := Nat.even_iff.mp he
      have hn1 : (n + 1) % 2 ≠ 0 := by omega
      rw [if_pos hn, if_neg hn1]; decide
    · have hn : n % 2 ≠ 0 := by have := Nat.odd_iff.mp ho; omega
      have hn1 : (n + 1) % 2 = 0 := by omega
      rw [if_neg hn, if_pos hn1]; decide

/-- The basic recurrence in usable form: p(k+2) = 2^(k+1) + p(k). -/
theorem pow2DivThree_rec' (k : ℕ) :
    pow2DivThree' (k + 2) = 2 ^ (k + 1) + pow2DivThree' k := by
  have := pow2DivThree_rec (k + 2) (by omega)
  have he1 : (k + 2) - 1 = k + 1 := by omega
  have he2 : (k + 2) - 2 = k := by omega
  rw [he1, he2] at this
  exact this

/-- Parity of `pow2DivThree'`: p(k) ≡ k (mod 2). -/
theorem pow2DivThree_parity (k : ℕ) : pow2DivThree' k % 2 = (k : ℤ) % 2 := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih1 ih2 =>
    -- p(n+2) = 2^(n+1) + p(n)
    have hrec := pow2DivThree_rec' n
    have hpow : (2 : ℤ) ^ (n + 1) % 2 = 0 := by
      have : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
      rw [this]; omega
    rw [hrec]
    -- (2^(n+1) + p(n)) % 2 = p(n) % 2 = n % 2 = (n+2) % 2
    have : (2 ^ (n + 1) + pow2DivThree' n) % 2 = pow2DivThree' n % 2 := by omega
    rw [this, ih1]
    push_cast; omega

/-- Key identity: p(k+1) = 2*p(k) + (1 - k%2), for k ≥ 1. -/
theorem pow2DivThree_succ (k : ℕ) (hk : 1 ≤ k) :
    pow2DivThree' (k + 1) = 2 * pow2DivThree' k + (1 - (k : ℤ) % 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set A : ℤ := 2 ^ (j + 1) with hA
  have hA2 : (2 : ℤ) ^ (j + 1 + 1) = 2 * A := by rw [hA]; ring
  have hA3 : (2 : ℤ) ^ (j + 1 + 1 + 1) = 4 * A := by rw [hA]; ring
  have hj : (3 : ℤ) * pow2DivThree' j + (if j % 2 = 0 then 2 else 1) = A := by
    have hq := Int.emod_add_ediv_mul ((2:ℤ) ^ (j + 1)) 3
    have hmod := pow2_succ_mod_three j
    unfold pow2DivThree'
    rw [← hA]
    rw [hmod] at hq
    linarith [hq]
  have hj1 : (3 : ℤ) * pow2DivThree' (j + 1) + (if (j + 1) % 2 = 0 then 2 else 1) = 2 * A := by
    have hq := Int.emod_add_ediv_mul ((2:ℤ) ^ (j + 1 + 1)) 3
    have hmod := pow2_succ_mod_three (j + 1)
    unfold pow2DivThree'
    rw [hmod] at hq
    rw [hA2] at hq ⊢
    omega
  have hgoal : pow2DivThree' (j + 2) = A + pow2DivThree' j := pow2DivThree_rec' j
  rcases Nat.even_or_odd j with he | ho
  · have hj0 : j % 2 = 0 := Nat.even_iff.mp he
    simp only [hj0, if_pos] at hj hj1
    have hj1v : (if (j + 1) % 2 = 0 then (2:ℤ) else 1) = 1 := by rw [if_neg (by omega)]
    rw [hj1v] at hj1
    have hcast : ((j + 1 : ℕ) : ℤ) % 2 = 1 := by
      have hjj : (j : ℤ) % 2 = 0 := by exact_mod_cast hj0
      push_cast; omega
    rw [hcast]
    have hj2 : pow2DivThree' (j + 1 + 1) = pow2DivThree' (j + 2) := by norm_num
    rw [← hj2] at hgoal ⊢
    linarith [hj, hj1, hgoal]
  · have hj0 : j % 2 = 1 := Nat.odd_iff.mp ho
    rw [if_neg (by rw [hj0]; decide)] at hj
    have hj1v : (if (j + 1) % 2 = 0 then (2:ℤ) else 1) = 2 := by rw [if_pos (by omega)]
    rw [hj1v] at hj1
    have hcast : ((j + 1 : ℕ) : ℤ) % 2 = 0 := by
      have hjj : (j : ℤ) % 2 = 1 := by exact_mod_cast hj0
      push_cast; omega
    rw [hcast]
    have hj2 : pow2DivThree' (j + 1 + 1) = pow2DivThree' (j + 2) := by norm_num
    rw [← hj2] at hgoal ⊢
    linarith [hj, hj1, hgoal]

/-- `pow2DivThree' 1 = 1`. -/
theorem pow2DivThree_one : pow2DivThree' 1 = 1 := by decide

/-- Bridge lemma: if `checkAlt` on the top bits of a positive natural `m`
returns `true`, then `m` has an alternating-bit length `k` and equals
`pow2DivThree' k`. -/
theorem checkAlt_true_exists (m : ℕ) (hm : 1 ≤ m)
    (hc : checkAlt ((m : ℤ) / 2) ((m : ℤ) % 2) = true) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 : ℤ) ^ (k - 1) ≤ (m : ℤ) ∧ (m : ℤ) < (2 : ℤ) ^ k ∧
      (m : ℤ) = pow2DivThree' k := by
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · -- base case m = 1
      have hm1 : m = 1 := by omega
      subst hm1
      refine ⟨1, by norm_num, by norm_num, by norm_num, ?_⟩
      simp [pow2DivThree_one]
    · -- inductive step m ≥ 2
      set w : ℕ := m / 2 with hw
      set b0 : ℤ := (m : ℤ) % 2 with hb0
      have hwpos : 1 ≤ w := by omega
      have hmlt : m < 2 * w + 2 := by omega
      have hmval : (m : ℤ) = 2 * ((w : ℤ)) + b0 := by
        have : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) + (m : ℤ) % 2 := by
          have h := Int.emod_add_ediv_mul (m : ℤ) 2
          push_cast
          omega
        rw [hb0]; push_cast; omega
      have hwposZ : (0 : ℤ) < (w : ℤ) := by exact_mod_cast hwpos
      have hcu : checkAlt ((w : ℤ)) b0 = true := by
        have : ((m : ℤ) / 2) = (w : ℤ) := by push_cast [hw]; omega
        rw [this] at hc; exact hc
      have hw_ne : (w : ℤ) % 2 ≠ b0 := by
        by_contra hcon
        apply absurd hcu
        unfold checkAlt
        rw [if_pos hwposZ, if_pos hcon]
        decide
      have hrec : checkAlt ((w : ℤ) / 2) ((w : ℤ) % 2) = true := by
        unfold checkAlt at hcu
        rw [if_pos hwposZ, if_neg hw_ne] at hcu
        exact hcu
      have hwlt : w < m := by omega
      obtain ⟨k', hk'1, hk'l, hk'r, hk'v⟩ := IH w hwlt hwpos hrec
      have hb0val : b0 = 1 - (w : ℤ) % 2 := by
        have h0 := Int.emod_nonneg (w : ℤ) (by norm_num : (2:ℤ) ≠ 0)
        have h1 := Int.emod_lt_of_pos (w : ℤ) (by norm_num : (0:ℤ) < 2)
        have hb0n := Int.emod_nonneg (m : ℤ) (by norm_num : (2:ℤ) ≠ 0)
        have hb0l := Int.emod_lt_of_pos (m : ℤ) (by norm_num : (0:ℤ) < 2)
        rw [hb0]
        omega
      have hparity : (w : ℤ) % 2 = (k' : ℤ) % 2 := by
        rw [hk'v]; exact pow2DivThree_parity k'
      refine ⟨k' + 1, by omega, ?_, ?_, ?_⟩
      · -- 2^k' ≤ m
        have : ((k' + 1) - 1) = k' := by omega
        rw [this]
        have hpow : (2 : ℤ) ^ k' = 2 * 2 ^ (k' - 1) := by
          have hk : k' = (k' - 1) + 1 := by omega
          conv_lhs => rw [hk]
          rw [pow_succ]; ring
        rw [hpow, hmval]
        have hpos1 : (0 : ℤ) ≤ 2 ^ (k' - 1) := by positivity
        have hb0n : (0 : ℤ) ≤ b0 := by
          rw [hb0]; exact Int.emod_nonneg (m : ℤ) (by norm_num : (2:ℤ) ≠ 0)
        nlinarith [hk'l, hb0n]
      · -- m < 2^(k'+1)
        have hpow : (2 : ℤ) ^ (k' + 1) = 2 * 2 ^ k' := by rw [pow_succ]; ring
        rw [hpow, hmval]
        nlinarith [hk'r]
      · -- m = pow2DivThree' (k'+1)
        have hrec := pow2DivThree_succ k' hk'1
        rw [hmval, hrec, ← hk'v, hb0val, ← hparity]

end AltBitsDev

end -- Aegis.HasAlternatingBits.AltBitsHelper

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
    have hbounds := i64_val_bounds n
    have hnn : (0 : ℤ) ≤ n.val := by omega
    have heq := AltBitsDev.has_alt_eq n hnn
    rw [heq] at h
    simp only [Result.ok.injEq] at h
    -- n.val is ℤ; use its natural-number value
    set m : ℕ := n.val.toNat with hm
    have hmval : (m : ℤ) = n.val := by
      rw [hm]; omega
    have h1m : 1 ≤ m := by exact_mod_cast (by omega : (1 : ℤ) ≤ (m : ℤ))
    have hc : AltBitsDev.checkAlt ((m : ℤ) / 2) ((m : ℤ) % 2) = true := by
      rw [hmval]; exact h
    obtain ⟨k, hk1, hkl, hku, hkv⟩ :=
      AltBitsDev.checkAlt_true_exists m h1m hc
    rw [hmval] at hkl hku hkv
    refine ⟨k, hk1, ?_, ⟨hk1, hkl, hku⟩, ?_⟩
    · -- k ≤ 31 from 2^(k-1) ≤ n.val ≤ 2^31 - 1 < 2^31
      have hlt : (2 : ℤ) ^ (k - 1) < 2 ^ 31 := by
        calc (2 : ℤ) ^ (k - 1) ≤ n.val := hkl
          _ ≤ 2 ^ 31 - 1 := by exact_mod_cast h2
          _ < 2 ^ 31 := by norm_num
      have : k - 1 < 31 := by
        by_contra hcon
        have : (31 : ℕ) ≤ k - 1 := by omega
        have hge : (2 : ℤ) ^ 31 ≤ 2 ^ (k - 1) := by
          apply pow_le_pow_right₀ (by norm_num) this
        omega
      omega
    · -- n.val = pow2DivThree k
      exact hkv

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
