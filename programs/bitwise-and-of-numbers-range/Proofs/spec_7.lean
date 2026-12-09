import Aegis.RangeBitwiseAnd.Code.Funs
import Mathlib.Data.Int.Bitwise

/-
Proof of `spec_7` (bitwise-and-of-numbers-range).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.RangeBitwiseAnd.Helpers

open Aegis.RangeBitwiseAnd Aeneas Aeneas.Std Result

namespace Aegis.RangeBitwiseAnd.Helpers

/-! ## Bridge lemmas for `Aeneas.Std.I64` operations -/

theorem numBits_I64 : Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I64 = 64 := rfl

theorem numBits_I32 : Aeneas.Std.IScalarTy.numBits Aeneas.Std.IScalarTy.I32 = 32 := rfl

/-- Two `I64` values are equal when their integer values are equal. -/
theorem I64_eq_of_val_eq {a b : Aeneas.Std.I64} (h : a.val = b.val) : a = b := by
  cases a with
  | mk bv1 =>
    cases b with
    | mk bv2 =>
      have e1 : bv1.toInt = (⟨bv1⟩ : Aeneas.Std.I64).val := rfl
      have e2 : bv2.toInt = (⟨bv2⟩ : Aeneas.Std.I64).val := rfl
      have heq : bv1.toInt = bv2.toInt := by
        rw [e1, e2]; exact h
      exact congrArg (fun bv => (⟨bv⟩ : Aeneas.Std.I64)) (BitVec.toInt_inj.mp heq)

theorem check_bounds_I64_eq_true {v : Int} (h1 : -2 ^ (64 - 1) ≤ v) (h2 : v < 2 ^ (64 - 1)) :
    Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 v = true := by
  unfold Aeneas.Std.IScalar.check_bounds
  simp only [numBits_I64]
  rw [decide_eq_true_iff]
  exact ⟨h1, h2⟩

/-- The `tryMk` operation succeeds (returns `ok`) when the value is in range, and its
integer value is `v`. -/
theorem tryMk_eq_ok {v : Int} (h1 : -2 ^ (64 - 1) ≤ v) (h2 : v < 2 ^ (64 - 1)) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 v =
      Aeneas.Std.Result.ok (Aeneas.Std.IScalar.ofIntCore v
        ⟨by rw [numBits_I64]; linarith, by rw [numBits_I64]; linarith⟩) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.Result.ofOption Aeneas.Std.IScalar.tryMkOpt
  simp only [check_bounds_I64_eq_true h1 h2, dif_pos]

theorem ofIntCore_val (v : Int) (h1 : -2 ^ (64 - 1) ≤ v) (h2 : v < 2 ^ (64 - 1)) :
    (Aeneas.Std.IScalar.ofIntCore v
      ⟨by rw [numBits_I64]; linarith, by rw [numBits_I64]; linarith⟩ : Aeneas.Std.I64).val = v := by
  unfold Aeneas.Std.IScalar.ofIntCore
  change (BitVec.ofNatLT ((v % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat) _).toInt = v
  simp only [numBits_I64]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNatLT]
  have hnn : 0 ≤ v % (2 ^ 64 : Int) := Int.emod_nonneg v (by norm_num)
  have hlt : v % (2 ^ 64 : Int) < 2 ^ 64 := Int.emod_lt_of_pos v (by norm_num)
  have hcast : ((v % (2 ^ 64 : Int)).toNat : Int) = v % (2 ^ 64 : Int) := by omega
  rw [hcast]
  push_cast
  split <;> omega

/-- The integer value of a successful `tryMk` is the input. -/
theorem tryMk_val {v : Int} (h1 : -2 ^ (64 - 1) ≤ v) (h2 : v < 2 ^ (64 - 1)) :
    ∃ c : Aeneas.Std.I64, Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 v =
      Aeneas.Std.Result.ok c ∧ c.val = v := by
  refine ⟨_, tryMk_eq_ok h1 h2, ?_⟩
  exact ofIntCore_val v h1 h2

/-- Bit range membership for `I64`. -/
def InRange64 (v : Int) : Prop := -2 ^ (64 - 1) ≤ v ∧ v < 2 ^ (64 - 1)

/-- The monadic addition of two scalars, as a Result. -/
theorem add_eq (a b : Aeneas.Std.I64) :
    a + b = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val + b.val) := by
  rfl

/-- Addition succeeds in range. -/
theorem add_val {a b : Aeneas.Std.I64} (h1 : InRange64 (a.val + b.val)) :
    ∃ c : Aeneas.Std.I64, a + b = Aeneas.Std.Result.ok c ∧ c.val = a.val + b.val := by
  exact tryMk_val h1.1 h1.2

/-- Value of a left shift, when the result stays in range. -/
theorem shiftLeft_val (x : Aeneas.Std.I64) (k : Nat) (hx : 0 ≤ x.val)
    (hbound : x.val * 2 ^ k < 2 ^ 63) :
    ((⟨x.bv.shiftLeft k⟩ : Aeneas.Std.I64).val : Int) = x.val * 2 ^ k := by
  change (x.bv.shiftLeft k).toInt = x.val * 2 ^ k
  have hcond : 2 * x.bv.toNat < 2 ^ 64 := by
    have := (BitVec.toInt_pos_iff (x := x.bv)).mp hx
    simpa using this
  have hvval : (x.bv.toNat : Int) = x.val := by
    have h := BitVec.toInt_eq_toNat_of_lt (n := 64) hcond
    have he : x.bv.toInt = x.val := rfl
    omega
  have htn : (x.bv.shiftLeft k).toNat = (x.bv.toNat <<< k) % 2 ^ 64 := BitVec.toNat_shiftLeft
  have hmul : (x.bv.toNat <<< k) = x.bv.toNat * 2 ^ k := Nat.shiftLeft_eq _ _
  have hnat_lt : x.bv.toNat * 2 ^ k < 2 ^ 63 := by
    have h2 : ((x.bv.toNat * 2 ^ k : Nat) : Int) < (2 ^ 63 : Int) := by
      push_cast; rw [hvval]; exact hbound
    exact_mod_cast h2
  have hlt : 2 * (x.bv.shiftLeft k).toNat < 2 ^ 64 := by
    rw [htn]
    have hlt1 : (x.bv.toNat <<< k) < 2 ^ 64 := by
      rw [hmul]
      exact lt_of_lt_of_le hnat_lt (by norm_num)
    have hle : (x.bv.toNat <<< k) % 2 ^ 64 ≤ (x.bv.toNat <<< k) := Nat.mod_le _ _
    omega
  rw [BitVec.toInt_eq_toNat_of_lt hlt, htn]
  have hmodval : (x.bv.toNat <<< k) % 2 ^ 64 = (x.bv.toNat <<< k) := by
    rw [hmul]
    exact Nat.mod_eq_of_lt (by calc x.bv.toNat * 2 ^ k < 2 ^ 63 := hnat_lt
      _ ≤ 2 ^ 64 := by norm_num)
  rw [hmodval, hmul]
  push_cast
  rw [hvval]

/-- Value of a right shift by 1, when the original value is nonnegative. -/
theorem shiftRight_one_val (a : Aeneas.Std.I64) (ha : 0 ≤ a.val) :
    ∃ c : Aeneas.Std.I64, a >>> (1#i32) = Aeneas.Std.Result.ok c ∧ c.val = a.val >>> (1 : ℕ) := by
  have h2 : (1 : ℕ) < Aeneas.Std.IScalarTy.I64.numBits := by rw [numBits_I64]; norm_num
  refine ⟨⟨a.bv.sshiftRight (1 : ℕ)⟩, ?_, ?_⟩
  · -- a >>> 1#i32 = ok c
    show Aeneas.Std.IScalar.shiftRight a 1 = Aeneas.Std.Result.ok (⟨a.bv.sshiftRight (1 : ℕ)⟩ : Aeneas.Std.I64)
    unfold Aeneas.Std.IScalar.shiftRight
    rw [if_pos h2]
  · -- value
    have hval : (⟨a.bv.sshiftRight (1 : ℕ)⟩ : Aeneas.Std.I64).val = a.val >>> (1 : ℕ) := by
      change (a.bv.sshiftRight (1 : ℕ)).toInt = a.val >>> (1 : ℕ)
      rw [BitVec.toInt_sshiftRight]
      rfl
    exact hval

/-- One unfolding step of the loop. -/
theorem loop_step (l r s : Aeneas.Std.I64) :
    range_bitwise_and_loop l r s =
      (range_bitwise_and_loop.body l r s >>= fun r1 =>
        match r1 with
          | Aeneas.Std.ControlFlow.cont x => range_bitwise_and_loop x.1 x.2.1 x.2.2
          | Aeneas.Std.ControlFlow.done x => Aeneas.Std.Result.ok x) := by
  conv_lhs => unfold range_bitwise_and_loop Aeneas.Std.loop
  simp only []
  congr 1
  funext x
  cases x with
  | cont x => rfl
  | done x => rfl

/-- The loop body computes a conditional step. -/
theorem body_eq (l r s : Aeneas.Std.I64) :
    range_bitwise_and_loop.body l r s =
      (if h : l < r then
        do
          let l1 ← l >>> (1#i32)
          let r1 ← r >>> (1#i32)
          let shift1 ← s + (1#i64)
          Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.cont (l1, r1, shift1))
        else
          Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.done (l, s))) := by
  rfl

/-- When `l < r`, the loop takes one right-shift step, with explicit shifted values. -/
theorem step_lt (l r s : Aeneas.Std.I64) (h : l < r)
    (hl : 0 ≤ l.val) (hr : 0 ≤ r.val)
    (hs : InRange64 (s.val + 1)) :
    ∃ l1 r1 shift1 : Aeneas.Std.I64,
      l1.val = l.val >>> (1 : ℕ) ∧ r1.val = r.val >>> (1 : ℕ) ∧ shift1.val = s.val + 1 ∧
      range_bitwise_and_loop l r s = range_bitwise_and_loop l1 r1 shift1 := by
  obtain ⟨l1, hl1, hvL⟩ := shiftRight_one_val l hl
  obtain ⟨r1, hr1, hvR⟩ := shiftRight_one_val r hr
  obtain ⟨shift1, hs1, hv2⟩ := add_val (a := s) (b := (1#i64)) hs
  refine ⟨l1, r1, shift1, hvL, hvR, hv2, ?_⟩
  rw [loop_step, body_eq, dif_pos h]
  conv_lhs => rw [hl1, hr1, hs1]
  simp only [bind_ok]
  exact bind_ok _ _

/-- When `¬ l < r`, the loop terminates. -/
theorem step_done (l r s : Aeneas.Std.I64) (h : ¬ l < r) :
    range_bitwise_and_loop l r s = Aeneas.Std.Result.ok (l, s) := by
  rw [loop_step, body_eq, dif_neg h]
  exact bind_tc_ok _ _

/-- Characterization of the loop by strong induction on `r.val.toNat`. -/
theorem loop_exists (n : Nat) :
    ∀ l r s : Aeneas.Std.I64, r.val.toNat ≤ n → 0 ≤ l.val → l.val ≤ r.val →
      r.val < 2 ^ 63 → 0 ≤ s.val → s.val + (n : Int) < 2 ^ 63 →
      ∃ k : Nat, range_bitwise_and_loop l r s = Aeneas.Std.Result.ok (⟨l.val >>> k⟩, ⟨s.val + k⟩) ∧
        (l.val >>> k) = (r.val >>> k) ∧ k ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l r s hr hL hLR hR hs hsn
    by_cases hlt : l < r
    · -- step case
      have hr0 : 0 ≤ r.val := le_trans hL hLR
      -- n ≥ 1 since r ≥ 1
      have hrpos : 1 ≤ r.val := lt_of_le_of_lt hL hlt
      have hn1 : 1 ≤ n := by
        have : 1 ≤ r.val.toNat := by omega
        omega
      have h63 : (2 : Int) ^ (64 - 1) = 2 ^ 63 := by norm_num
      have hsrange : InRange64 (s.val + 1) := by
        refine ⟨by nlinarith [hs], ?_⟩
        have hnle : (1 : Int) ≤ (n : Int) := by exact_mod_cast hn1
        rw [h63]
        linarith
      obtain ⟨l1, r1, shift1, hvL, hvR, hvS, hloop⟩ := step_lt l r s hlt hL hr0 hsrange
      -- recursive measure: r1.val.toNat < r.val.toNat
      have hr1_lt : r1.val.toNat < r.val.toNat := by
        rw [hvR]
        have hlt1 : r.val >>> (1 : ℕ) < r.val := by
          rw [Int.shiftRight_eq_div_pow]
          norm_num
          omega
        omega
      have hsn1 : shift1.val + ((n - 1 : Nat) : Int) < 2 ^ 63 := by
        rw [hvS]
        have hc : ((n - 1 : Nat) : Int) + 1 = (n : Int) := by
          have : n = (n - 1) + 1 := by omega
          rw [this]; push_cast; ring
        nlinarith [hsn]
      -- monotonicity of >>> 1 for nonneg
      have hmonoL : l.val >>> (1 : ℕ) ≤ r.val >>> (1 : ℕ) := by
        rw [Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
        norm_num
        exact Int.ediv_le_ediv (by norm_num) hLR
      have hr1_bound : r1.val < 2 ^ 63 := by
        rw [hvR]
        calc r.val >>> (1 : ℕ) ≤ r.val := Int.shiftRight_le_of_nonneg hr0
          _ < 2 ^ 63 := hR
      obtain ⟨k', hloop', hval', hk'⟩ := ih (n - 1) (by omega) l1 r1 shift1 (by omega)
        (by rw [hvL]; exact Int.le_shiftRight_of_nonneg hL)
        (by rw [hvL, hvR]; exact hmonoL)
        hr1_bound
        (by rw [hvS]; linarith) hsn1
      have hcomp1 : (⟨l1.val >>> k'⟩ : Aeneas.Std.I64) = ⟨l.val >>> (k' + 1)⟩ := by
        apply congrArg
        rw [hvL, add_comm k' 1, Int.shiftRight_add l.val 1 k']
      have hcomp2 : (⟨shift1.val + k'⟩ : Aeneas.Std.I64) = ⟨s.val + ((k' + 1 : ℕ) : Int)⟩ := by
        apply congrArg
        rw [hvS]; push_cast; ring
      refine ⟨k' + 1, ?_, ?_, ?_⟩
      · rw [hloop, hloop']
        congr 1
        rw [Prod.mk.injEq]
        exact ⟨hcomp1, hcomp2⟩
      · -- l.val >>> (k'+1) = r.val >>> (k'+1)
        have hval'' : (l.val >>> (1 : ℕ)) >>> k' = (r.val >>> (1 : ℕ)) >>> k' := by
          rw [hvL, hvR] at hval'; exact hval'
        have hl : l.val >>> (k' + 1) = (l.val >>> (1 : ℕ)) >>> k' := by
          rw [add_comm k' 1, Int.shiftRight_add l.val 1 k']
        have hr2 : r.val >>> (k' + 1) = (r.val >>> (1 : ℕ)) >>> k' := by
          rw [add_comm k' 1, Int.shiftRight_add r.val 1 k']
        rw [hl, hr2]; exact hval''
      · omega
    · -- done case: ¬ l < r, with l ≤ r ⇒ l = r
      have heq : l.val = r.val := by
        have hlt' : ¬ l.val < r.val := fun h => hlt (IScalar.lt_equiv l r |>.mpr h)
        omega
      refine ⟨0, ?_, ?_, Nat.zero_le _⟩
      · rw [step_done l r s hlt]
        have h0 : (⟨l.val >>> (0 : ℕ)⟩ : Aeneas.Std.I64) = l := by
          have hev : l.val >>> (0 : ℕ) = l.val := by simp
          rw [hev]
          cases l with
          | mk bv => simp
        have hs0 : (⟨s.val + (0 : Nat)⟩ : Aeneas.Std.I64) = s := by
          cases s with
          | mk bv => simp
        congr 1
        rw [Prod.mk.injEq]
        exact ⟨h0.symm, hs0.symm⟩
      · show l.val >>> (0 : ℕ) = r.val >>> (0 : ℕ)
        have h0 : l.val >>> (0 : ℕ) = l.val := by simp
        have h0r : r.val >>> (0 : ℕ) = r.val := by simp
        rw [h0, heq, h0r]

/-! ## Value of casts and shifts -/

/-- The integer value of an in-range integer cast into `I64` is the integer itself. -/
theorem val_intCast_of_range (m : Int) (h0 : 0 ≤ m) (h1 : m < 2 ^ 63) :
    Aeneas.Std.IScalar.val (⟨m⟩ : Aeneas.Std.I64) = m := by
  show (Int.cast m : BitVec 64).toInt = m
  rw [BitVec.toInt_intCast]
  have hlt64 : m < ((2 ^ 64 : Nat) : Int) := by
    have hgt : (2 ^ 63 : Int) < ((2 ^ 64 : Nat) : Int) := by
      have heq : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := by push_cast
      rw [heq]; nlinarith
    exact lt_trans h1 hgt
  have hk : m % ((2 ^ 64 : Nat) : Int) = m := Int.emod_eq_of_lt h0 hlt64
  have hpos : m % ((2 ^ 64 : Nat) : Int) < (((2 ^ 64 : Nat) : Int) + 1) / 2 := by
    rw [hk]
    have he : (((2 ^ 64 : Nat) : Int) + 1) / 2 = 2 ^ 63 := by push_cast
    rw [he]; exact_mod_cast h1
  rw [Int.bmod_eq_emod_of_lt hpos, hk]

/-- Any `I64` value is strictly below `2 ^ 63`. -/
theorem val_lt_pow63 (x : Aeneas.Std.I64) : x.val < 2 ^ 63 := by
  have h := x.bv.toInt_lt (w := 64)
  simpa using h

/-- A nonnegative integer cast into `I64` has the obvious value. -/
theorem val_intCast_I64 (m : Int) (h0 : 0 ≤ m) (h1 : m < 2 ^ 63) :
    Aeneas.Std.IScalar.val (⟨m⟩ : Aeneas.Std.I64) = m :=
  val_intCast_of_range m h0 h1

/-- The condition `↑s ≥ 0` for a nonnegative integer cast into `I64`. -/
theorem val_intCast_nonneg (m : Int) (h0 : 0 ≤ m) (h1 : m < 2 ^ 63) :
    Aeneas.Std.IScalar.val (⟨m⟩ : Aeneas.Std.I64) ≥ 0 := by
  show (Int.cast m : BitVec 64).toInt ≥ 0
  rw [BitVec.toInt_intCast]
  have hbmod : m.bmod (2 ^ 64 : Nat) = m := by
    apply Int.bmod_eq_of_le
    · have : (0 : Int) ≤ ((2 ^ 64 : Nat) : Int) / 2 := by positivity
      omega
    · have he : (((2 ^ 64 : Nat) : Int) + 1) / 2 = 2 ^ 63 := by push_cast
      rw [he]; exact h1
  rw [hbmod]; exact h0

/-- A left shift by a nat `< 64` succeeds. -/
theorem shiftLeft_nat_ok (x : Aeneas.Std.I64) (k : Nat) (hk : k < 64) :
    x <<< (⟨(k : Int)⟩ : Aeneas.Std.I64) = Aeneas.Std.Result.ok (⟨x.bv.shiftLeft k⟩) := by
  show Aeneas.Std.IScalar.shiftLeft_IScalar x (⟨(k : Int)⟩ : Aeneas.Std.I64) = _
  unfold Aeneas.Std.IScalar.shiftLeft_IScalar
  have hc : Aeneas.Std.IScalar.val (⟨(k : Int)⟩ : Aeneas.Std.I64) ≥ 0 :=
    val_intCast_nonneg (k : Int) (Int.natCast_nonneg k) (by exact_mod_cast (by omega : (k:Int) < 2 ^ 63))
  rw [if_pos hc]
  have htn : (⟨(k : Int)⟩ : Aeneas.Std.I64).toNat = k := by
    have hval : (⟨(k : Int)⟩ : Aeneas.Std.I64).val = (k : Int) :=
      val_intCast_I64 (k : Int) (Int.natCast_nonneg k) (by exact_mod_cast (by omega : (k:Int) < 2 ^ 63))
    change ((⟨(k : Int)⟩ : Aeneas.Std.I64).val).toNat = k
    rw [hval]
    exact Int.toNat_natCast k
  show Aeneas.Std.IScalar.shiftLeft x (⟨(k : Int)⟩ : Aeneas.Std.I64).toNat = _
  rw [htn]
  unfold Aeneas.Std.IScalar.shiftLeft
  have hb : k < Aeneas.Std.IScalarTy.I64.numBits := by rw [numBits_I64]; exact hk
  rw [if_pos hb]

/-- Value of a successful left shift by a nat `< 64`. -/
theorem shiftLeft_nat_val (x : Aeneas.Std.I64) (k : Nat) (hk : k < 64)
    (hx : 0 ≤ x.val) (hbound : x.val * 2 ^ k < 2 ^ 63) :
    ∀ res : Aeneas.Std.I64, x <<< (⟨(k : Int)⟩ : Aeneas.Std.I64) = Aeneas.Std.Result.ok res →
      res.val = x.val * 2 ^ k := by
  intro res hres
  rw [shiftLeft_nat_ok x k hk] at hres
  simp only [Aeneas.Std.Result.ok.injEq] at hres
  rw [← hres]
  exact shiftLeft_val x k hx hbound

/-- Characterization of `range_bitwise_and`: given the preconditions, there is a `k`
such that the result equals `(left.val >>> k) * 2^k`, with `left.val >>> k = right.val >>> k`. -/
theorem range_bitwise_and_exists_k (left right r : Aeneas.Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = Aeneas.Std.Result.ok r) :
    ∃ k : Nat, r.val = (left.val >>> k) * 2 ^ k ∧ (left.val >>> k) = (right.val >>> k) := by
  -- right.val < 2^63 since right.val ≤ 2^2^31-1
  have hR63 : right.val < 2 ^ 63 := by nlinarith [h_right]
  have h0val : (0#i64).val = 0 := rfl
  have hpos : (0 : Int) ≤ right.val := le_trans h_left h_order
  obtain ⟨k, hloop, hlk, hkle⟩ :=
    loop_exists right.val.toNat left right (0#i64) (le_refl _) h_left h_order hR63
      (by rw [h0val])
      (by rw [h0val]; have : (right.val.toNat : Int) = right.val := Int.toNat_of_nonneg hpos
          rw [this]; simpa using hR63)
  refine ⟨k, ?_, hlk⟩
  -- compute range_bitwise_and
  have hval_r : (0#i64).val = 0 := rfl
  -- unfold range_bitwise_and and rewrite loop result
  have hshiftval : ((0#i64).val + k : Int) = (k : Int) := by rw [hval_r, zero_add]
  have hk63 : (k : Int) < 2 ^ 63 := by
    have hrt : (right.val.toNat : Int) < 2 ^ 63 := by
      rw [Int.toNat_of_nonneg hpos]; exact hR63
    have : (k : Int) ≤ (right.val.toNat : Int) := by exact_mod_cast hkle
    linarith
  have hloop2 : range_bitwise_and_loop left right 0#i64 =
      Aeneas.Std.Result.ok (⟨left.val >>> k⟩, ⟨(k : Int)⟩) := by
    rw [hloop]
    congr 1
    congr 1
    apply I64_eq_of_val_eq
    simp only [hval_r, Int.cast_zero, zero_add]
    rfl
  have hunfold : range_bitwise_and left right =
      (⟨left.val >>> k⟩ : Aeneas.Std.I64) <<< (⟨(k : Int)⟩ : Aeneas.Std.I64) := by
    unfold range_bitwise_and
    rw [hloop2]
    simp only [bind_ok]
    rfl
  rw [hunfold] at h_res
  -- get k < 64, otherwise shift fails
  have hk64 : k < 64 := by
    by_contra hge
    push_neg at hge
    -- shift by k ≥ 64 fails → result = fail ≠ ok r
    have hfail : (⟨left.val >>> k⟩ : Aeneas.Std.I64) <<< (⟨(k : Int)⟩ : Aeneas.Std.I64) =
        Aeneas.Std.Result.fail Error.integerOverflow := by
      show Aeneas.Std.IScalar.shiftLeft_IScalar _ _ = _
      unfold Aeneas.Std.IScalar.shiftLeft_IScalar
      have hc : (0 : Int) ≤ Aeneas.Std.IScalar.val (⟨(k : Int)⟩ : Aeneas.Std.I64) :=
        val_intCast_nonneg (k : Int) (Int.natCast_nonneg k)
          (by exact_mod_cast (by omega : (k:Int) < 2 ^ 63))
      rw [if_pos hc]
      show Aeneas.Std.IScalar.shiftLeft (⟨left.val >>> k⟩ : Aeneas.Std.I64) (⟨(k : Int)⟩ : Aeneas.Std.I64).toNat = _
      have htn : (⟨(k : Int)⟩ : Aeneas.Std.I64).toNat = k := by
        change ((⟨(k : Int)⟩ : Aeneas.Std.I64).val).toNat = k
        rw [val_intCast_I64 (k : Int) (Int.natCast_nonneg k)
          (by exact_mod_cast (by omega : (k:Int) < 2 ^ 63))]
        exact Int.toNat_natCast k
      rw [htn]
      unfold Aeneas.Std.IScalar.shiftLeft
      have hb : ¬ (k < Aeneas.Std.IScalarTy.I64.numBits) := by
        rw [numBits_I64]; omega
      rw [if_neg hb]
    rw [hfail] at h_res
    exact absurd h_res (by simp)
  -- value of left component as an integer
  have hvLbound : (left.val >>> k : Int) < 2 ^ 63 := by
    calc (left.val >>> k : Int) ≤ left.val := Int.shiftRight_le_of_nonneg h_left
      _ ≤ right.val := h_order
      _ < 2 ^ 63 := hR63
  have hvL : (⟨left.val >>> k⟩ : Aeneas.Std.I64).val = (left.val >>> k : Int) :=
    val_intCast_I64 (left.val >>> k) (Int.le_shiftRight_of_nonneg h_left) hvLbound
  have hx_nn : 0 ≤ (⟨left.val >>> k⟩ : Aeneas.Std.I64).val := by rw [hvL]; exact Int.le_shiftRight_of_nonneg h_left
  -- `(left.val >>> k) * 2^k ≤ left.val < 2^63`
  have hbound : (⟨left.val >>> k⟩ : Aeneas.Std.I64).val * 2 ^ k < 2 ^ 63 := by
    rw [hvL]
    -- left.val >>> k = left.val / 2^k, and (v/2^k)*2^k ≤ v
    have he1 : (left.val >>> k : Int) = left.val / (2 : Int) ^ k := by
      rw [Int.shiftRight_eq_div_pow]
      norm_num
    have hle : (left.val >>> k : Int) * 2 ^ k ≤ left.val := by
      rw [he1, mul_comm]
      exact Int.mul_ediv_self_le (by positivity)
    calc (left.val >>> k : Int) * 2 ^ k ≤ left.val := hle
      _ ≤ right.val := h_order
      _ < 2 ^ 63 := hR63
  have hval := shiftLeft_nat_val (⟨left.val >>> k⟩ : Aeneas.Std.I64) k hk64 hx_nn hbound r h_res
  rw [hvL] at hval
  exact hval

/-! ## Bitwise-subset helper lemmas -/

/-- For naturals, `(b >>> k) * 2^k` is a bitwise subset of `b`. -/
theorem nat_land_subset (b k : Nat) :
    ((b >>> k) * 2 ^ k) &&& b = (b >>> k) * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land]
  by_cases hik : i ≥ k
  · -- bit equals testBit b i
    have hbit : Nat.testBit ((b >>> k) * 2 ^ k) i = Nat.testBit b i := by
      rw [mul_comm, Nat.testBit_two_pow_mul]
      simp only [hik, decide_true]
      rw [Nat.testBit_shiftRight]
      have heq : k + (i - k) = i := by omega
      rw [heq]; simp
    rw [hbit]
    simp
  · -- bit is zero
    have hbit : Nat.testBit ((b >>> k) * 2 ^ k) i = false := by
      rw [mul_comm, Nat.testBit_two_pow_mul]
      simp only [hik, decide_false, Bool.false_and]
    rw [hbit]
    simp

/-- Land of two natural-cast integers is the natural-cast of their land. -/
theorem int_land_natCast (p q : Nat) :
    Int.land (p : Int) (q : Int) = ((p &&& q : Nat) : Int) := by
  rfl

/-- For nonnegative integers, `(a >>> k) * 2^k` is a bitwise subset of `a`. -/
theorem int_land_subset {a : Int} (ha : 0 ≤ a) (k : Nat) :
    Int.land ((a >>> k) * 2 ^ k) a = (a >>> k) * 2 ^ k := by
  -- reduce to natural numbers via toNat
  have hr_nn : 0 ≤ (a >>> k) * 2 ^ k := by
    apply mul_nonneg
    · exact Int.le_shiftRight_of_nonneg ha
    · positivity
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le ha
  rw [hq]
  have hcast : ((q : Int) >>> k) * 2 ^ k = (((q >>> k) * 2 ^ k : Nat) : Int) := by
    push_cast
    rfl
  rw [hcast, int_land_natCast]
  norm_cast
  exact nat_land_subset q k

end Aegis.RangeBitwiseAnd.Helpers

end -- Aegis.RangeBitwiseAnd.Helpers

/-!
# Specifications of `Aegis.RangeBitwiseAnd.range_bitwise_and`

LeetCode problem `bitwise-and-of-numbers-range`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.RangeBitwiseAnd

open Aegis.RangeBitwiseAnd (range_bitwise_and)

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

/-- For every pair (left, right) satisfying the preconditions, the function returns a result r; it does not fail, panic, or overflow.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_2 (left right : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647) :
    ∃ r : Std.I64, range_bitwise_and left right = ok r := by
  sorry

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
  obtain ⟨k, hrval, hlk⟩ :=
    Aegis.RangeBitwiseAnd.Helpers.range_bitwise_and_exists_k left right r
      h_left h_order h_right h_res
  have hrval' : r.val = (right.val >>> k) * 2 ^ k := by rw [hrval, hlk]
  have h_right_nn : 0 ≤ right.val := le_trans h_left h_order
  refine ⟨?_, ?_⟩
  · rw [hrval]
    exact Aegis.RangeBitwiseAnd.Helpers.int_land_subset h_left k
  · rw [hrval']
    exact Aegis.RangeBitwiseAnd.Helpers.int_land_subset h_right_nn k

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
