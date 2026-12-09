import Aegis.BrokenCalc.Code.Funs

/-
Proof of `spec_10` (broken-calculator).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BrokenCalc.Helpers

open Aeneas Aeneas.Std Result ControlFlow

namespace Aegis.BrokenCalc

theorem loop_unfold (start t ops : Std.I64) :
    broken_calc_loop start t ops =
      (do let r ← broken_calc_loop.body start t ops
          match r with
            | cont x => broken_calc_loop start x.1 x.2
            | done x => ok x) := by
  -- unfold the loop fixpoint
  conv_lhs => unfold broken_calc_loop loop
  conv_rhs => unfold broken_calc_loop
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- Monadic addition of two I64 values that stay in range reduces to `ok` of the sum. -/
theorem add_eq_ok (a b : Std.I64)
    (h : -2 ^ (64 - 1) ≤ a.val + b.val ∧ a.val + b.val < 2 ^ (64 - 1)) :
    a + b = ok (IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val + b.val) h) := by
  show IScalar.add a b = _
  unfold IScalar.add Aeneas.Std.IScalar.tryMk IScalar.tryMkOpt
  have hb : IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true := by
    unfold IScalar.check_bounds
    have hnum : IScalarTy.I64.numBits = 64 := rfl
    rw [hnum, decide_eq_true_eq]
    exact ⟨by simpa using h.1, by simpa using h.2⟩
  simp only [hb, dif_pos, Option.bind_some]
  rfl

/-- Addition of two I64 values that exceed the upper bound errors. -/
theorem add_err_upper (a b : Std.I64) (h : a.val + b.val ≥ 2 ^ (64 - 1)) :
    IScalar.add a b = fail Error.integerOverflow := by
  show IScalar.add a b = _
  have hb : IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = false := by
    unfold IScalar.check_bounds
    rw [Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
    simp only [not_and, not_lt]
    intro _hcond
    have hnum : IScalarTy.I64.numBits = 64 := rfl
    rw [hnum]
    omega
  unfold IScalar.add Aeneas.Std.IScalar.tryMk IScalar.tryMkOpt
  simp only [hb, dif_neg, reduceCtorEq]
  rfl

/-- Monadic subtraction of two I64 values that stay in range reduces to `ok` of the difference. -/
theorem sub_eq_ok (a b : Std.I64)
    (h : -2 ^ (64 - 1) ≤ a.val - b.val ∧ a.val - b.val < 2 ^ (64 - 1)) :
    a - b = ok (IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val - b.val) h) := by
  show IScalar.sub a b = _
  unfold IScalar.sub Aeneas.Std.IScalar.tryMk IScalar.tryMkOpt
  have hb : IScalar.check_bounds IScalarTy.I64 (a.val - b.val) = true := by
    unfold IScalar.check_bounds
    have hnum : IScalarTy.I64.numBits = 64 := rfl
    rw [hnum, decide_eq_true_eq]
    constructor <;> · rw [hnum] at *; omega
  simp only [hb, dif_pos, Option.bind_some]
  rfl

/-- Subtraction of two I64 values that exceed the upper bound errors. -/
theorem sub_err (a b : Std.I64) (h : a.val - b.val ≥ 2 ^ (64 - 1)) :
    IScalar.sub a b = fail Error.integerOverflow := by
  show IScalar.sub a b = _
  have hb : IScalar.check_bounds IScalarTy.I64 (a.val - b.val) = false := by
    unfold IScalar.check_bounds
    rw [Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
    simp only [not_and, not_lt]
    intro _hcond
    have hnum : IScalarTy.I64.numBits = 64 := rfl
    rw [hnum]
    omega
  unfold IScalar.sub Aeneas.Std.IScalar.tryMk IScalar.tryMkOpt
  simp only [hb, dif_neg, reduceCtorEq]
  rfl

theorem val_lit2 : (2#i64 : Std.I64).val = 2 := by rfl
theorem val_lit1 : (1#i64 : Std.I64).val = 1 := by rfl
theorem val_lit0 : (0#i64 : Std.I64).val = 0 := by rfl

/-- mod by 2 -/
theorem mod_two_val (t : Std.I64) (m : Std.I64) (hm : t % 2#i64 = ok m) :
    m.val = t.val.tmod 2 := by
  have h2 : ((2#i64 : Std.I64) : Int) ≠ 0 := by rw [val_lit2]; norm_num
  show m.val = t.val.tmod 2
  have heq : t.rem (2#i64) = ok m := hm
  unfold IScalar.rem at heq
  rw [if_pos (by decide)] at heq
  have hmm := Result.ok.injEq.mp heq
  rw [← hmm]
  show (t.bv.srem (2#i64).bv).toInt = t.val.tmod 2
  rw [BitVec.toInt_srem]
  have h2v : ((2#i64 : Std.I64).bv).toInt = 2 := by rfl
  rw [h2v]
  rfl

/-- the mod-by-2 result is zero iff t is even -/
theorem mod_two_eq_zero_iff (t : Std.I64) :
    (t.val.tmod 2 = 0) ↔ (2 : Int) ∣ t.val :=
  Int.dvd_iff_tmod_eq_zero.symm

/-- div by 2 -/
theorem div_two_val (t : Std.I64) (d : Std.I64) (hd : t / 2#i64 = ok d) :
    d.val = t.val.tdiv 2 := by
  have heq : t.div (2#i64) = ok d := hd
  unfold IScalar.div at heq
  rw [if_pos (by decide)] at heq
  rw [if_pos (by
    intro hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact absurd hcond.2 (by decide))] at heq
  have hmm := Result.ok.injEq.mp heq
  rw [← hmm]
  show (t.bv.sdiv (2#i64).bv).toInt = t.val.tdiv 2
  rw [BitVec.toInt_sdiv_of_ne_or_ne]
  · rfl
  · right
    intro h
    have hval : ((2#i64 : Std.I64).bv).toInt = ((-1 : BitVec 64)).toInt := congrArg BitVec.toInt h
    simp at hval

/-- The `.val` of `IScalar.ofInt x` is `x` when `x` is in the I64 range. -/
theorem ofIntCore_val (x : Int) (h : -2 ^ (64 - 1) ≤ x ∧ x < 2 ^ (64 - 1)) :
    (IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) x h).val = x := by
  unfold IScalar.ofIntCore IScalar.val IScalar.bv
  show (BitVec.ofFin ⟨(x % 2 ^ (Aeneas.Std.IScalarTy.I64.numBits)).toNat, _⟩ : BitVec 64).toInt = x
  rw [BitVec.ofFin_eq_ofNat, BitVec.toInt_ofNat']
  show ((x % 2 ^ (Aeneas.Std.IScalarTy.I64.numBits)).toNat : Int).bmod (2 ^ 64) = x
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  rw [hnum]
  obtain ⟨h1, h2⟩ := h
  have ha0 : 0 ≤ x % (2 ^ 64 : Int) := Int.emod_nonneg _ (by norm_num)
  have ha1 : x % (2 ^ 64 : Int) < (2 ^ 64 : Int) := Int.emod_lt_of_pos _ (by norm_num)
  have hcast : (((x % (2:Int) ^ 64).toNat : Int)) = x % (2 ^ 64 : Int) := by
    rw [Int.toNat_of_nonneg ha0]
  rw [hcast]
  have hr0 : 0 ≤ x % (2:Int)^64 := Int.emod_nonneg _ (by positivity)
  have hr1 : x % (2:Int)^64 < (2:Int)^64 := Int.emod_lt_of_pos _ (by positivity)
  rw [Int.bmod_eq_emod]
  have hcc : (x % (2:Int)^64) % ((2:Nat)^64 : Int) = x % (2:Int)^64 :=
    Int.emod_emod_of_dvd _ (dvd_refl _)
  rcases lt_or_ge x 0 with hneg | hpos
  · have hrval : x % (2:Int)^64 = x + (2:Int)^64 := by
      have hlo : 0 ≤ x + (2:Int)^64 := by omega
      have hlt : x + (2:Int)^64 < (2:Int)^64 := by omega
      have heq : (x + (2:Int)^64) % (2^64) = x % (2^64) := by
        omega
      have := Int.emod_eq_of_lt hlo hlt
      omega
    rw [hrval]
    push_cast
    omega
  · have hrval : x % (2:Int)^64 = x := Int.emod_eq_of_lt hpos (by omega)
    rw [hrval]
    push_cast
    omega

/-- Subtraction result: when the difference is in the I64 range, subtraction succeeds. -/
theorem sub_eq_inrange (a b : Std.I64)
    (h : -2 ^ (64 - 1) ≤ a.val - b.val ∧ a.val - b.val < 2 ^ (64 - 1)) :
    ∃ c : Std.I64, a - b = ok c ∧ c.val = a.val - b.val :=
  ⟨IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val - b.val) h,
    sub_eq_ok a b h, by rw [ofIntCore_val _ h]⟩

/-- I64 value lower bound -/
theorem i64_val_lb (t : Std.I64) : -2 ^ (64 - 1) ≤ t.val := by
  show -2 ^ (64 - 1) ≤ t.bv.toInt
  exact BitVec.le_toInt t.bv

/-- I64 value upper bound -/
theorem i64_val_ub (t : Std.I64) : t.val < 2 ^ (64 - 1) := by
  show t.bv.toInt < 2 ^ (64 - 1)
  exact BitVec.toInt_lt (x := t.bv)

/-- add-one val -/
theorem add_one_val (ops : Std.I64) (hops : ops.val + 1 < 2 ^ (64 - 1)) :
    ∃ a : Std.I64, ops + 1#i64 = ok a ∧ a.val = ops.val + 1 := by
  have hlb := i64_val_lb ops
  have hv1 : (1#i64 : Std.I64).val = 1 := val_lit1
  have hlo : -2 ^ (64 - 1) ≤ ops.val + (1#i64 : Std.I64).val := by rw [hv1]; omega
  have hhi : ops.val + (1#i64 : Std.I64).val < 2 ^ (64 - 1) := by rw [hv1]; omega
  have hrange : -2 ^ (64 - 1) ≤ ops.val + (1#i64 : Std.I64).val ∧
      ops.val + (1#i64 : Std.I64).val < 2 ^ (64 - 1) := ⟨hlo, hhi⟩
  refine ⟨IScalar.ofIntCore (ty := IScalarTy.I64)
      (ops.val + (1#i64 : Std.I64).val) hrange, add_eq_ok ops (1#i64) hrange, ?_⟩
  rw [ofIntCore_val _ hrange, hv1]

/-- mod by 2 exists form -/
theorem mod_two_val_eq (t : Std.I64) :
    ∃ m : Std.I64, t % 2#i64 = ok m ∧ m.val = t.val.tmod 2 := by
  refine ⟨(t.bv.srem (2#i64).bv : BitVec 64)#iscalar, ?_, ?_⟩
  · show t.rem (2#i64) = ok _
    unfold IScalar.rem
    rw [if_pos (by decide)]
  · show (t.bv.srem (2#i64).bv).toInt = t.val.tmod 2
    rw [BitVec.toInt_srem]
    have h2v : ((2#i64 : Std.I64).bv).toInt = 2 := by rfl
    rw [h2v]
    rfl

/-- Std.I64 is injective on `.val`. -/
theorem val_injective {a b : Std.I64} (h : a.val = b.val) : a = b := by
  unfold IScalar.val at h
  have hbv : a.bv = b.bv := BitVec.toInt_inj.mp h
  exact congrArg IScalar.mk hbv

/-- div by 2 exists form -/
theorem div_two_exists (t : Std.I64) :
    ∃ d : Std.I64, t / 2#i64 = ok d ∧ d.val = t.val.tdiv 2 := by
  refine ⟨(t.bv.sdiv (2#i64).bv : BitVec 64)#iscalar, ?_, ?_⟩
  · show t.div (2#i64) = ok _
    unfold IScalar.div
    rw [if_pos (by decide), if_pos (by
      intro hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact absurd hcond.2 (by decide))]
  · show (t.bv.sdiv (2#i64).bv).toInt = t.val.tdiv 2
    rw [BitVec.toInt_sdiv_of_ne_or_ne]
    · rfl
    · right
      intro h
      have hval : ((2#i64 : Std.I64).bv).toInt = ((-1 : BitVec 64)).toInt := congrArg BitVec.toInt h
      simp at hval

/-- If the ops-increment would overflow, the body errors. -/
theorem body_errors_overflow (start t ops : Std.I64) (ht : t.val > start.val)
    (heven : 2 ∣ t.val) (hops : ¬ (ops.val + 1 < 2 ^ (64 - 1))) :
    broken_calc_loop.body start t ops = fail Error.integerOverflow := by
  unfold broken_calc_loop.body
  rw [if_pos (show t > start by exact_mod_cast ht)]
  obtain ⟨i0, hmod, hval⟩ := mod_two_val_eq t
  rw [hmod]
  simp only [bind_ok]
  have hi0 : i0 = (0#i64 : Std.I64) := by
    have : i0.val = (0#i64 : Std.I64).val := by
      rw [hval, val_lit0]
      exact (mod_two_eq_zero_iff t).mpr heven
    exact val_injective this
  rw [if_pos hi0]
  obtain ⟨d, hdiv, hdval⟩ := div_two_exists t
  have hadd : ops + 1#i64 = fail Error.integerOverflow := by
    apply add_err_upper
    simp only [val_lit1]
    omega
  rw [hdiv, hadd]
  simp only [bind_ok]
  exact bind_fail _ _

/-- Body step for even t (t > start): halves t. -/
theorem body_even (start t ops : Std.I64) (ht : t.val > start.val)
    (heven : 2 ∣ t.val) (hops : ops.val + 1 < 2 ^ (64 - 1)) :
    ∃ t1 ops1 : Std.I64, broken_calc_loop.body start t ops = ok (cont (t1, ops1)) ∧
      t1.val = t.val.tdiv 2 ∧ ops1.val = ops.val + 1 := by
  unfold broken_calc_loop.body
  rw [if_pos (show t > start by exact_mod_cast ht)]
  obtain ⟨i0, hmod, hval⟩ := mod_two_val_eq t
  rw [hmod]
  simp only [bind_ok]
  have hi0 : i0 = (0#i64 : Std.I64) := by
    have : i0.val = (0#i64 : Std.I64).val := by
      rw [hval, val_lit0]
      exact (mod_two_eq_zero_iff t).mpr heven
    exact val_injective this
  rw [if_pos hi0]
  obtain ⟨d, hdiv, hdval⟩ := div_two_exists t
  obtain ⟨a, hadd, haval⟩ := add_one_val ops hops
  rw [hdiv, hadd]
  refine ⟨d, a, ?_, hdval, haval⟩
  simp only [bind_ok]

/-- Body step for odd t with t+1 overflowing errors. -/
theorem body_odd_overflow (start t ops : Std.I64) (ht : t.val > start.val)
    (hodd : ¬ (2 : Int) ∣ t.val) (htb : ¬ (t.val + 1 < 2 ^ (64 - 1))) :
    broken_calc_loop.body start t ops = fail Error.integerOverflow := by
  unfold broken_calc_loop.body
  rw [if_pos (show t > start by exact_mod_cast ht)]
  obtain ⟨i0, hmod, hval⟩ := mod_two_val_eq t
  rw [hmod]
  simp only [bind_ok]
  have hi0 : i0 ≠ (0#i64 : Std.I64) := by
    intro heq
    apply hodd
    rw [← mod_two_eq_zero_iff, ← hval, heq, val_lit0]
  rw [if_neg hi0]
  have hadd : t + 1#i64 = fail Error.integerOverflow := by
    apply add_err_upper
    simp only [val_lit1]
    omega
  rw [hadd]
  exact bind_fail _ _

/-- Body step for odd t (t > start): increments t. -/
theorem body_odd (start t ops : Std.I64) (ht : t.val > start.val)
    (htb : t.val + 1 < 2 ^ (64 - 1))
    (hodd : ¬ (2 : Int) ∣ t.val) (hops : ops.val + 1 < 2 ^ (64 - 1)) :
    ∃ t1 ops1 : Std.I64, broken_calc_loop.body start t ops = ok (cont (t1, ops1)) ∧
      t1.val = t.val + 1 ∧ ops1.val = ops.val + 1 := by
  unfold broken_calc_loop.body
  rw [if_pos (show t > start by exact_mod_cast ht)]
  obtain ⟨i0, hmod, hval⟩ := mod_two_val_eq t
  rw [hmod]
  simp only [bind_ok]
  have hi0 : i0 ≠ (0#i64 : Std.I64) := by
    intro heq
    apply hodd
    rw [← mod_two_eq_zero_iff, ← hval, heq, val_lit0]
  rw [if_neg hi0]
  obtain ⟨d, hdiv, hdval⟩ := add_one_val t htb
  obtain ⟨a, hadd, haval⟩ := add_one_val ops hops
  rw [hdiv, hadd]
  refine ⟨d, a, ?_, hdval, haval⟩
  simp only [bind_ok]

theorem result_bind_ok {α β : Type} (e : Result α) (f : α → Result β) (r : β)
    (h : e >>= f = ok r) : ∃ y, e = ok y ∧ f y = ok r := by
  cases e with
  | ret value =>
    refine ⟨value, rfl, ?_⟩
    simpa using h
  | vis i k =>
    exact absurd h (by simp)
  | div =>
    exact absurd h (by simp)

/-- If `a - b = ok c`, then `c.val = a.val - b.val`. -/
theorem sub_val_of_eq (a b c : Std.I64) (h : a - b = ok c) :
    c.val = a.val - b.val := by
  have hlb := i64_val_lb a; have hub := i64_val_ub a
  have hlb2 := i64_val_lb b; have hub2 := i64_val_ub b
  have h2 : IScalar.sub a b = ok c := h
  unfold IScalar.sub Aeneas.Std.IScalar.tryMk IScalar.tryMkOpt at h2
  by_cases hb : IScalar.check_bounds IScalarTy.I64 (a.val - b.val) = true
  · have hcond := hb
    have hbnd : -2 ^ (64 - 1) ≤ a.val - b.val ∧ a.val - b.val < 2 ^ (64 - 1) := by
      have hc : IScalar.check_bounds IScalarTy.I64 (a.val - b.val) = true := hb
      unfold IScalar.check_bounds at hc
      rw [show IScalarTy.I64.numBits = 64 from rfl, decide_eq_true_eq] at hc
      exact hc
    obtain ⟨c', hc', hcval⟩ := sub_eq_inrange a b hbnd
    have heq : ok c = ok c' := h.symm.trans hc'
    have := Result.ok.injEq.mp heq
    rw [this, hcval]
  · exfalso
    rw [dif_neg hb] at h2
    exact absurd h2 (by simp)

/-- If `a + b = ok c`, then `c.val = a.val + b.val`. -/
theorem add_val_of_eq (a b c : Std.I64) (h : a + b = ok c) :
    c.val = a.val + b.val := by
  have hlb := i64_val_lb a; have hub := i64_val_ub a
  have hlb2 := i64_val_lb b; have hub2 := i64_val_ub b
  have h2 : IScalar.add a b = ok c := h
  unfold IScalar.add Aeneas.Std.IScalar.tryMk IScalar.tryMkOpt at h2
  by_cases hb : IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true
  · have hbnd : -2 ^ (64 - 1) ≤ a.val + b.val ∧ a.val + b.val < 2 ^ (64 - 1) := by
      have hc : IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true := hb
      unfold IScalar.check_bounds at hc
      rw [show IScalarTy.I64.numBits = 64 from rfl, decide_eq_true_eq] at hc
      exact hc
    have hc' := add_eq_ok a b hbnd
    have heq : ok c = ok (IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        (a.val + b.val) hbnd) := h.symm.trans hc'
    have hcc := Result.ok.injEq.mp heq
    rw [hcc, ofIntCore_val _ hbnd]
  · exfalso
    rw [dif_neg hb] at h2
    exact absurd h2 (by simp)

end Aegis.BrokenCalc

end -- Aegis.BrokenCalc.Helpers

/-!
# Specifications of `Aegis.BrokenCalc.broken_calc`

LeetCode problem `broken-calculator`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.BrokenCalc

def Allowed (x y : Int) : Prop := y = 2 * x ∨ y = x - 1

def RevAllowed (y z : Int) : Prop := z = y + 1 ∨ (y % 2 = 0 ∧ z = y / 2)

def Reach (R : Int → Int → Prop) (n : Nat) (a b : Int) : Prop :=
  ∃ p : Nat → Int, p 0 = a ∧ p n = b ∧ ∀ i, i < n → R (p i) (p (i + 1))

def IsMinLen (R : Int → Int → Prop) (r : Nat) (a b : Int) : Prop :=
  Reach R r a b ∧ ∀ m : Nat, Reach R m a b → r ≤ m

noncomputable def least (P : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ n, P n then Nat.find h else 0

theorem least_spec {P : Nat → Prop} (h : ∃ n, P n) : P (least P) := by
  classical
  unfold least
  rw [dif_pos h]
  exact Nat.find_spec h

theorem least_min {P : Nat → Prop} (h : ∃ n, P n) {k : Nat} (hk : P k) : least P ≤ k := by
  classical
  unfold least
  rw [dif_pos h]
  exact Nat.find_le hk

noncomputable def d (a b : Int) : Nat := least (fun n => Reach Allowed n a b)

noncomputable def leastK (s t : Int) : Nat := least (fun k => t ≤ s * (2 : Int) ^ k)

namespace leastKAux

/-- There is always some k with `t ≤ s * 2^k` when `1 ≤ s`. -/
theorem exists_k (s t : Int) (hs : 1 ≤ s) : ∃ k : Nat, t ≤ s * (2 : Int) ^ k := by
  refine ⟨t.toNat, ?_⟩
  have h2 : (t.toNat : Int) < (2 : Int) ^ t.toNat := by
    exact_mod_cast Nat.lt_two_pow_self
  rcases lt_or_ge t 0 with h0 | h0
  · have hnn : (0 : Int) ≤ (2 : Int) ^ t.toNat := by positivity
    have : (t.toNat : Int) ≤ s * (2 : Int) ^ t.toNat := by
      have : (0 : Int) ≤ t.toNat := by positivity
      nlinarith [hnn]
    omega
  · have ht : (t.toNat : Int) = t := Int.toNat_of_nonneg h0
    have h3 : t ≤ (2 : Int) ^ t.toNat := by rw [← ht]; exact le_of_lt h2
    have hle : (2 : Int) ^ t.toNat ≤ s * (2 : Int) ^ t.toNat := by
      have := mul_le_mul_of_nonneg_right hs (show (0:Int) ≤ (2:Int)^t.toNat by positivity)
      simpa using this
    calc t ≤ (2 : Int) ^ t.toNat := h3
      _ ≤ s * (2 : Int) ^ t.toNat := hle

/-- `leastK s t` satisfies the predicate. -/
theorem spec_pred (s t : Int) (hs : 1 ≤ s) :
    t ≤ s * (2 : Int) ^ (leastK s t) :=
  least_spec (exists_k s t hs)

/-- Minimality: if `t ≤ s * 2^k` then `leastK s t ≤ k`. -/
theorem le_of_pred (s t : Int) (hs : 1 ≤ s) (k : Nat) (hk : t ≤ s * (2 : Int) ^ k) :
    leastK s t ≤ k :=
  least_min (exists_k s t hs) hk

/-- For `t > s ≥ 1`, leastK is at least 1. -/
theorem one_le_leastK (s t : Int) (hs : 1 ≤ s) (ht : s < t) : 1 ≤ leastK s t := by
  by_contra h
  push_neg at h
  have h0 : leastK s t = 0 := Nat.lt_one_iff.mp h
  have hp := spec_pred s t hs
  rw [h0] at hp
  simp only [pow_zero, mul_one] at hp
  omega

/-- For `t ≤ s` (and `1 ≤ s`), leastK is 0. -/
theorem leastK_eq_zero (s t : Int) (hs : 1 ≤ s) (ht : t ≤ s) : leastK s t = 0 := by
  have h := le_of_pred s t hs 0 (by simpa using ht)
  omega

/-- Characterization: leastK s t ≤ k iff t ≤ s * 2^k (for 1 ≤ s). -/
theorem leastK_le_iff (s t : Int) (hs : 1 ≤ s) (k : Nat) :
    leastK s t ≤ k ↔ t ≤ s * (2 : Int) ^ k :=
  ⟨fun h => le_trans (spec_pred s t hs) (by
      have := pow_le_pow_right₀ (by norm_num : (1:Int) ≤ 2) h
      nlinarith [this]),
   fun h => le_of_pred s t hs k h⟩

/-- For even `t > s ≥ 1`, halving decreases leastK by exactly one. -/
theorem leastK_half (s t : Int) (hs : 1 ≤ s) (ht : s < t)
    (htdiv : t = 2 * (t / 2)) :
    leastK s (t / 2) + 1 = leastK s t := by
  set k := leastK s t with hk
  have hk1 : 1 ≤ k := one_le_leastK s t hs ht
  have hspec : t ≤ s * (2 : Int) ^ k := spec_pred s t hs
  have hhalf_le : leastK s (t / 2) ≤ k - 1 := by
    rw [leastK_le_iff s _ hs]
    have hpow : (2:Int)^k = 2 * (2:Int)^(k-1) := by
      rw [← pow_succ']; congr 1; omega
    nlinarith [hspec, hpow]
  have hhalf_ge : k - 1 ≤ leastK s (t / 2) := by
    have hle : t / 2 ≤ s * (2:Int)^(leastK s (t / 2)) := spec_pred s _ hs
    have hpow : (2:Int)^(leastK s (t / 2) + 1) = 2 * (2:Int)^(leastK s (t / 2)) := by
      rw [pow_succ]; ring
    have hts : t ≤ s * (2:Int)^(leastK s (t / 2) + 1) := by nlinarith [htdiv, hle, hpow]
    have := le_of_pred s t hs (leastK s (t / 2) + 1) hts
    omega
  omega

/-- The potential function Ψ_s(t) = leastK s t + s·2^(leastK s t) − t. -/
noncomputable def Psi (s t : Int) : Int :=
  (leastK s t : Int) + s * (2 : Int) ^ (leastK s t) - t

/-- Even step: Ψ_s(t) ≥ Ψ_s(t/2) + 1 for even t > s ≥ 1. -/
theorem psi_even (s t : Int) (hs : 1 ≤ s) (ht : s < t) (htdiv : t = 2 * (t / 2)) :
    Psi s (t / 2) + 1 ≤ Psi s t := by
  set k := leastK s t with hk
  have hk1 : 1 ≤ k := one_le_leastK s t hs ht
  have hspec : t ≤ s * (2 : Int) ^ k := spec_pred s t hs
  have hhalf : leastK s (t / 2) = k - 1 := by
    have := leastK_half s t hs ht htdiv
    omega
  have hpow : (2:Int)^k = 2 * (2:Int)^(k-1) := by rw [← pow_succ']; congr 1; omega
  unfold Psi
  rw [hhalf]
  have hpk1 : (2:Int)^(k-1) ≥ 0 := by positivity
  -- t/2 ≤ s * 2^(k-1)
  have hkey : t / 2 ≤ s * (2:Int)^(k-1) := by nlinarith [hspec, hpow]
  have hcast : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by
    have : 1 ≤ k := hk1
    push_cast [Nat.cast_sub this]; ring
  rw [hcast]
  nlinarith [hspec, hpow, hkey, hpk1]

/-- Odd step: Ψ_s(t) ≥ Ψ_s((t+1)/2) + 2 for odd t > s ≥ 1. -/
theorem psi_odd (s t : Int) (hs : 1 ≤ s) (ht : s < t) (htodd : ¬ (2 : Int) ∣ t) :
    Psi s ((t + 1) / 2) + 2 ≤ Psi s t := by
  set k := leastK s t with hk
  have hk1 : 1 ≤ k := one_le_leastK s t hs ht
  have hspec : t ≤ s * (2 : Int) ^ k := spec_pred s t hs
  -- t > s * 2^(k-1)
  have hgt : s * (2:Int)^(k-1) < t := by
    by_contra hc
    push_neg at hc
    have := le_of_pred s t hs (k-1) hc
    omega
  have hpowk : (2:Int)^k = 2 * (2:Int)^(k-1) := by rw [← pow_succ']; congr 1; omega
  -- t is strictly less than s*2^k (since t = s*2^k would be even)
  have htlt : t < s * (2:Int)^k := by
    rcases lt_or_eq_of_le hspec with h | h
    · exact h
    · exfalso
      apply htodd
      rw [h, hpowk]
      exact ⟨s * (2:Int)^(k-1), by ring⟩
  -- so t+1 ≤ s*2^k
  have ht1le : t + 1 ≤ s * (2:Int)^k := by omega
  -- leastK s (t+1) = k
  have hk_t1 : leastK s (t + 1) = k := by
    apply le_antisymm
    · exact le_of_pred s (t+1) hs k ht1le
    · by_contra hc
      push_neg at hc
      have hle : leastK s (t+1) ≤ k - 1 := by omega
      rw [leastK_le_iff s _ hs] at hle
      omega
  -- t+1 even
  have ht1even : (t + 1) = 2 * ((t + 1) / 2) := by omega
  have ht1_gt : s < t + 1 := by omega
  -- leastK s ((t+1)/2) = k - 1
  have hhalf : leastK s ((t + 1) / 2) = k - 1 := by
    have := leastK_half s (t+1) hs ht1_gt ht1even
    rw [hk_t1] at this
    omega
  unfold Psi
  rw [hhalf]
  have hcast : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by
    push_cast [Nat.cast_sub hk1]; ring
  rw [hcast]
  -- need: (k-1) + s*2^(k-1) - (t+1)/2 + 2 ≤ k + s*2^k - t
  -- i.e. s*2^(k-1) ≥ (t-1)/2 ... use t ≤ s*2^k
  have hpk1 : (2:Int)^(k-1) ≥ 0 := by positivity
  nlinarith [hspec, hpowk, hpk1, ht1even]

end leastKAux

/-- Whenever the function returns a result r, r is the minimum length of a finite sequence of allowed operations that starts with startValue and ends with target, where an allowed operation on an integer x is either replacing x by 2*x or replacing x by x-1. Empty sequences are allowed, so if startValue = target the minimum length is 0.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9 and 1 <= target <= 10^9. -/
theorem spec_1 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      IsMinLen Allowed r.val.toNat startValue.val target.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      IsMinLen Allowed r.val.toNat startValue.val target.val) := by
  sorry

/-- For every startValue and target satisfying the preconditions, the function returns a result r (it does not overflow, panic, or get stuck).
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9 and 1 <= target <= 10^9. -/
theorem spec_2 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9) :
    ∃ r, Aegis.BrokenCalc.broken_calc startValue target = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9), ∃ r, Aegis.BrokenCalc.broken_calc startValue target = ok r) := by
  sorry

/-- Whenever the function returns a result r, r = startValue - target.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9, 1 <= target <= 10^9, and startValue >= target. -/
theorem spec_3 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hge : target.val ≤ startValue.val) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = startValue.val - target.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hge : target.val ≤ startValue.val), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = startValue.val - target.val) := by
  sorry

/-- Whenever the function returns a result r, r = k.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9, 1 <= target <= 10^9, and there exists an integer k >= 0 such that target = startValue * 2^k. -/
theorem spec_4 (startValue target : Std.I64) (k : Nat)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hk : target.val = startValue.val * (2 : Int) ^ k) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = (k : Int) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (startValue target : Std.I64) (k : Nat)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hk : target.val = startValue.val * (2 : Int) ^ k), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = (k : Int)) := by
  sorry

/-- Whenever the function returns a result r, there exists a finite sequence of exactly r allowed operations that starts with startValue and ends with target, where an allowed operation on an integer x is either replacing x by 2*x or replacing x by x-1.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9 and 1 <= target <= 10^9. -/
theorem spec_5 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      Reach Allowed r.val.toNat startValue.val target.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      Reach Allowed r.val.toNat startValue.val target.val) := by
  sorry

/-- Whenever the function returns a result r, there is no finite sequence of allowed operations of length less than r that starts with startValue and ends with target, where an allowed operation on an integer x is either replacing x by 2*x or replacing x by x-1.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9 and 1 <= target <= 10^9. -/
theorem spec_6 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      ∀ m : Nat, m < r.val.toNat → ¬ Reach Allowed m startValue.val target.val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      ∀ m : Nat, m < r.val.toNat → ¬ Reach Allowed m startValue.val target.val) := by
  sorry

/-- Whenever the function returns a result r, r = 1 + d(startValue, target + 1), where d(a,b) is the minimum length of a finite sequence of allowed operations from the integer a to the integer b, and an allowed operation on an integer x is either replacing x by 2*x or replacing x by x-1.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9, 1 <= target <= 10^9, startValue < target, and target is odd. -/
theorem spec_7 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val) (hodd : target.val % 2 = 1) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = 1 + (d startValue.val (target.val + 1) : Int) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val) (hodd : target.val % 2 = 1), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = 1 + (d startValue.val (target.val + 1) : Int)) := by
  sorry

/-- Whenever the function returns a result r, r = 1 + min(d(startValue, target / 2), d(startValue, target + 1)), where target / 2 is exact integer division (target is even), d(a,b) is the minimum length of a finite sequence of allowed operations from the integer a to the integer b, and an allowed operation on an integer x is either replacing x by 2*x or replacing x by x-1.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9, 1 <= target <= 10^9, startValue < target, and target is even. -/
theorem spec_8 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val) (heven : target.val % 2 = 0) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = 1 + ((min (d startValue.val (target.val / 2))
        (d startValue.val (target.val + 1)) : Nat) : Int) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val) (heven : target.val % 2 = 0), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val = 1 + ((min (d startValue.val (target.val / 2))
        (d startValue.val (target.val + 1)) : Nat) : Int)) := by
  sorry

/-- Whenever the function returns a result r, startValue * 2^r >= target, where 2^r is the mathematical integer power and the multiplication is mathematical integer multiplication, not machine arithmetic.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9, 1 <= target <= 10^9, and startValue < target. -/
theorem spec_9 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      target.val ≤ startValue.val * (2 : Int) ^ r.val.toNat := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      target.val ≤ startValue.val * (2 : Int) ^ r.val.toNat) := by
  sorry

open Aegis.BrokenCalc in
/-- Loop invariant: if the loop starting at `t` with `ops` operations terminates with
value `tf` and `of` operations, then `of + (s - tf) ≤ ops + Ψ_s(t)`. -/
theorem loop_invariant (start : Std.I64) (hs : (1 : Int) ≤ start.val) :
    ∀ (n : Nat) (t ops : Std.I64), t.val.toNat = n → ∀ tf of,
      broken_calc_loop start t ops = ok (tf, of) →
      (of.val : Int) + (start.val - tf.val) ≤
        ops.val + leastKAux.Psi start.val t.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro t ops hnt tf of hloop
    rcases lt_or_ge t.val start.val with hle | hge
    · -- base case: t ≤ start, loop terminates immediately
      have hbody : broken_calc_loop.body start t ops = ok (ControlFlow.done (t, ops)) := by
        unfold broken_calc_loop.body
        rw [if_neg (by simp only [gt_iff_lt]; exact_mod_cast not_lt.mpr (le_of_lt hle))]
      have hloop_eq : broken_calc_loop start t ops = ok (t, ops) := by
        rw [loop_unfold, hbody]
        simp only [bind_ok]
      rw [hloop_eq] at hloop
      simp only [Result.ok.injEq, Prod.mk.injEq] at hloop
      obtain ⟨htf, hof⟩ := hloop
      subst htf hof
      have hpsi : leastKAux.Psi start.val t.val = start.val - t.val := by
        unfold leastKAux.Psi
        have hk : leastK start.val t.val = 0 :=
          leastKAux.leastK_eq_zero start.val t.val hs (le_of_lt hle)
        rw [hk]; simp
      rw [hpsi]
    · -- step case: t ≥ start; split t = start (base) vs t > start (step)
      rcases eq_or_lt_of_le hge with heq | hgt
      · -- t = start : same as base case
        have hts : t = start := val_injective heq.symm
        have hbody : broken_calc_loop.body start t ops = ok (ControlFlow.done (t, ops)) := by
          unfold broken_calc_loop.body
          rw [if_neg (by simp only [gt_iff_lt, not_lt]; rw [hts])]
        have hloop_eq : broken_calc_loop start t ops = ok (t, ops) := by
          rw [loop_unfold, hbody]
          simp only [bind_ok]
        rw [hloop_eq] at hloop
        simp only [Result.ok.injEq, Prod.mk.injEq] at hloop
        obtain ⟨htf, hof⟩ := hloop
        subst htf hof
        have hpsi : leastKAux.Psi start.val t.val = 0 := by
          unfold leastKAux.Psi
          have hk : leastK start.val t.val = 0 :=
            leastKAux.leastK_eq_zero start.val t.val hs (by rw [← hts])
          rw [hk]
          have hst : (start.val : Int) = t.val := by rw [hts]
          rw [hst]; simp
        have hst : (start.val : Int) = t.val := by rw [hts]
        rw [hpsi, hst]
        simp
      · -- t > start : the body runs
        have htg : t.val > start.val := hgt
        have ht2 : (2 : Int) ≤ t.val := by
          -- t > start ≥ 1, so t ≥ 2
          omega
        have ht0 : (0 : Int) ≤ t.val := by omega
        -- measure: t.val.tdiv 2 < t.val.toNat and (t.val+1)/2 < t.val.toNat
        rcases Int.even_or_odd t.val with heven | hodd
        · -- even case
          have heven2 : (2 : Int) ∣ t.val := heven.two_dvd
          by_cases hops : ops.val + 1 < 2 ^ (64 - 1)
          · -- body halves t
            obtain ⟨t1, ops1, hbody, ht1, hops1⟩ :=
              Aegis.BrokenCalc.body_even start t ops htg heven2 hops
            have hloop_eq : broken_calc_loop start t ops = broken_calc_loop start t1 ops1 := by
              rw [loop_unfold, hbody]
              simp only [bind_ok]
            rw [hloop_eq] at hloop
            -- measure decreases
            have hmeasure : t1.val.toNat < t.val.toNat := by
              have hdt1 : t1.val = t.val.tdiv 2 := ht1
              have : t1.val = t.val / 2 := by rw [hdt1, Int.tdiv_eq_ediv_of_nonneg ht0]
              have hle : t1.val.toNat ≤ t.val.toNat := by
                apply Int.toNat_le_toNat; rw [this]; omega
              have hlt : t1.val < t.val := by rw [this]; omega
              omega
            have hIH := IH t1.val.toNat (by rw [← hnt]; exact hmeasure) t1 ops1 rfl tf of hloop
            -- psi_even
            have htdiv : t.val = 2 * (t.val / 2) := by omega
            have hpsi := leastKAux.psi_even start.val t.val hs hgt htdiv
            -- t1.val = t.val / 2
            have ht1eq : t1.val = t.val / 2 := by rw [ht1, Int.tdiv_eq_ediv_of_nonneg ht0]
            rw [ht1eq] at hIH
            -- hIH : of + (start - tf) ≤ ops1 + Psi start (t/2)
            -- hpsi : Psi start (t/2) + 1 ≤ Psi start t
            -- ops1.val = ops.val + 1
            have : (ops1.val : Int) = ops.val + 1 := hops1
            omega
          · -- ops overflow: body errors
            have hfail : broken_calc_loop.body start t ops = fail Error.integerOverflow :=
              Aegis.BrokenCalc.body_errors_overflow start t ops htg heven2 hops
            have hloop_eq : broken_calc_loop start t ops = fail Error.integerOverflow := by
              rw [loop_unfold, hfail]
              exact bind_fail _ _
            rw [hloop_eq] at hloop
            exact absurd hloop (by simp)
        · -- odd case
          have hodd2 : ¬ (2 : Int) ∣ t.val := by
            simpa [Int.two_dvd_ne_zero, Int.odd_iff] using hodd
          by_cases hops : ops.val + 1 < 2 ^ (64 - 1)
          · by_cases htb : t.val + 1 < 2 ^ (64 - 1)
            · -- t+1 valid; body increments t then halves
              obtain ⟨t1, ops1, hbody, ht1, hops1⟩ :=
                Aegis.BrokenCalc.body_odd start t ops htg htb hodd2 hops
              have hloop_eq : broken_calc_loop start t ops = broken_calc_loop start t1 ops1 := by
                rw [loop_unfold, hbody]
                simp only [bind_ok]
              rw [hloop_eq] at hloop
              -- t1 = t+1, even, t1 > start
              have ht1even : (2 : Int) ∣ t1.val := by rw [ht1]; omega
              have ht1g : t1.val > start.val := by rw [ht1]; omega
              by_cases hops2 : ops1.val + 1 < 2 ^ (64 - 1)
              · -- body halves t1
                obtain ⟨t2, ops2, hbody2, ht2, hops2v⟩ :=
                  Aegis.BrokenCalc.body_even start t1 ops1 ht1g ht1even hops2
                have hloop_eq2 : broken_calc_loop start t1 ops1 = broken_calc_loop start t2 ops2 := by
                  rw [loop_unfold, hbody2]
                  simp only [bind_ok]
                rw [hloop_eq2] at hloop
                -- measure: t2.val = (t+1)/2 < t.val.toNat
                have hmeasure : t2.val.toNat < t.val.toNat := by
                  have hdt2 : t2.val = t1.val.tdiv 2 := ht2
                  have heq2 : t2.val = t1.val / 2 := by
                    rw [hdt2, Int.tdiv_eq_ediv_of_nonneg (by omega)]
                  have hlt : t2.val < t.val := by
                    rw [heq2, ht1]; omega
                  omega
                have hIH := IH t2.val.toNat (by rw [← hnt]; exact hmeasure) t2 ops2 rfl tf of hloop
                -- psi_odd: Psi start ((t+1)/2) + 2 ≤ Psi start t
                have hpsi := leastKAux.psi_odd start.val t.val hs hgt hodd2
                -- t2.val = (t.val+1)/2
                have ht2eq : t2.val = (t.val + 1) / 2 := by
                  rw [ht2, Int.tdiv_eq_ediv_of_nonneg (by omega), ht1]
                rw [ht2eq] at hIH
                have hops2v' : (ops2.val : Int) = ops.val + 2 := by
                  have h1 : (ops1.val : Int) = ops.val + 1 := hops1
                  omega
                omega
              · -- ops2 overflow at t1: body errors
                have hfail : broken_calc_loop.body start t1 ops1 = fail Error.integerOverflow :=
                  Aegis.BrokenCalc.body_errors_overflow start t1 ops1 ht1g ht1even hops2
                have hloop_eq : broken_calc_loop start t1 ops1 = fail Error.integerOverflow := by
                  rw [loop_unfold, hfail]
                  exact bind_fail _ _
                rw [hloop_eq] at hloop
                exact absurd hloop (by simp)
            · -- t+1 overflow: body errors
              have hfail : broken_calc_loop.body start t ops = fail Error.integerOverflow :=
                Aegis.BrokenCalc.body_odd_overflow start t ops htg hodd2 htb
              have hloop_eq : broken_calc_loop start t ops = fail Error.integerOverflow := by
                rw [loop_unfold, hfail]
                exact bind_fail _ _
              rw [hloop_eq] at hloop
              exact absurd hloop (by simp)
          · -- ops overflow: body errors (odd, ops+1 overflows)
            have hbody : broken_calc_loop.body start t ops = fail Error.integerOverflow := by
              unfold broken_calc_loop.body
              rw [if_pos (show t > start by exact_mod_cast htg)]
              obtain ⟨i0, hmod, hval⟩ := mod_two_val_eq t
              rw [hmod]
              simp only [bind_ok]
              have hi0 : i0 ≠ (0#i64 : Std.I64) := by
                intro heq
                apply hodd2
                rw [← mod_two_eq_zero_iff, ← hval, heq, val_lit0]
              rw [if_neg hi0]
              by_cases htb : t.val + 1 < 2 ^ (64 - 1)
              · -- t+1 succeeds but ops+1 overflows
                obtain ⟨t1, ht1eq, ht1val⟩ := add_one_val t htb
                rw [ht1eq]
                have hopsfail : ops + 1#i64 = fail Error.integerOverflow := by
                  apply add_err_upper
                  simp only [val_lit1]
                  omega
                rw [hopsfail]
                simp only [bind_ok, bind_fail]
              · -- t+1 overflows
                have hadd : t + 1#i64 = fail Error.integerOverflow := by
                  apply add_err_upper
                  simp only [val_lit1]
                  omega
                rw [hadd]
                exact bind_fail _ _
            have hloop_eq : broken_calc_loop start t ops = fail Error.integerOverflow := by
              rw [loop_unfold, hbody]
              exact bind_fail _ _
            rw [hloop_eq] at hloop
            exact absurd hloop (by simp)

/-- Let k be the least nonnegative integer such that startValue * 2^k >= target. Whenever the function returns a result r, r <= k + startValue * 2^k - target, where all arithmetic in this expression is mathematical integer arithmetic.
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9, 1 <= target <= 10^9, and startValue < target. -/
theorem spec_10 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val ≤ (leastK startValue.val target.val : Int) +
        (startValue.val * (2 : Int) ^ leastK startValue.val target.val - target.val) := by
  intro r hr
  -- The RHS is exactly Ψ_s(target).
  have hRHS : (leastK startValue.val target.val : Int) +
      (startValue.val * (2 : Int) ^ leastK startValue.val target.val - target.val) =
      leastKAux.Psi startValue.val target.val := by
    unfold leastKAux.Psi; ring
  rw [hRHS]
  -- Unfold broken_calc into the else branch.
  unfold Aegis.BrokenCalc.broken_calc at hr
  rw [if_neg (by simp only [ge_iff_le, not_le]; exact hlt)] at hr
  -- hr : (loop >>= fun (t,ops) => startValue - t >>= fun i => ops + i) = ok r
  -- Unpack the three nested binds.
  obtain ⟨tfops, hloop, hrest⟩ := Aegis.BrokenCalc.result_bind_ok
    (Aegis.BrokenCalc.broken_calc_loop startValue target 0#i64)
    (fun x => startValue - x.1 >>= fun i => x.2 + i) r hr
  obtain ⟨tf, ops⟩ := tfops
  -- hrest : (startValue - tf >>= fun i => ops + i) = ok r
  obtain ⟨i, hsub, hadd⟩ := Aegis.BrokenCalc.result_bind_ok
    (startValue - tf) (fun i => ops + i) r hrest
  -- hadd : (ops + i) = ok r
  -- From hsub: startValue - tf = ok i, so i.val = startValue.val - tf.val.
  have hivalue : i.val = startValue.val - tf.val :=
    Aegis.BrokenCalc.sub_val_of_eq startValue tf i hsub
  -- r.val = ops.val + i.val
  have hrval : r.val = ops.val + i.val :=
    Aegis.BrokenCalc.add_val_of_eq ops i r hadd
  -- Apply the invariant at t = target, ops = 0.
  have hinv := loop_invariant startValue hstart_lo target.val.toNat target (0#i64) rfl tf ops
    hloop
  -- hinv : of + (start - tf) ≤ 0 + Psi start target
  -- ops = of (both are the returned ops). Combine.
  have h0 : (0#i64 : Std.I64).val = 0 := by rfl
  omega

theorem spec_10_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hlt : startValue.val < target.val), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      r.val ≤ (leastK startValue.val target.val : Int) +
        (startValue.val * (2 : Int) ^ leastK startValue.val target.val - target.val)) := by
  sorry

/-- Whenever the function returns a result r, r is the minimum length of a finite sequence of reverse operations that starts at target and ends at startValue, where a reverse operation on an integer y is either replacing y by y+1 or, when y is even, replacing y by y/2 (integer division).
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9 and 1 <= target <= 10^9. -/
theorem spec_11 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      IsMinLen RevAllowed r.val.toNat target.val startValue.val := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      IsMinLen RevAllowed r.val.toNat target.val startValue.val) := by
  sorry

/-- Whenever the function returns a result r, every sequence of exactly r allowed operations that starts with startValue and ends with target uses only decrement operations (it contains no doubling operation).
  Preconditions: startValue and target are integers with 1 <= startValue <= 10^9, 1 <= target <= 10^9, and startValue > target. -/
theorem spec_12 (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hgt : target.val < startValue.val) :
    ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      ∀ (p : Nat → Int), p 0 = startValue.val → p r.val.toNat = target.val →
        (∀ i, i < r.val.toNat → Allowed (p i) (p (i + 1))) →
        ∀ i, i < r.val.toNat → p (i + 1) = p i - 1 := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (startValue target : Std.I64)
    (hstart_lo : 1 ≤ startValue.val) (hstart_hi : startValue.val ≤ 10 ^ 9)
    (htarget_lo : 1 ≤ target.val) (htarget_hi : target.val ≤ 10 ^ 9)
    (hgt : target.val < startValue.val), ∀ r, Aegis.BrokenCalc.broken_calc startValue target = ok r →
      ∀ (p : Nat → Int), p 0 = startValue.val → p r.val.toNat = target.val →
        (∀ i, i < r.val.toNat → Allowed (p i) (p (i + 1))) →
        ∀ i, i < r.val.toNat → p (i + 1) = p i - 1) := by
  sorry

end AegisSpec.BrokenCalc
