import Aegis.MinOperations.Code.Funs

/-
Proof of `spec_3` (apply-operations-to-make-sum-of-array-greater-than-or-equal-to-k).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MinOperations.ProofHelpers

open Aeneas Aeneas.Std Result

namespace Aegis.MinOps

/-- numBits of I64 is 64 -/
theorem numBits_I64 : (Std.IScalarTy.numBits Std.IScalarTy.I64) = 64 := rfl

/-- every I64 value is below `2^63` -/
theorem i64_val_lt (k : Std.I64) : k.val < 2^63 := by
  show k.bv.toInt < 2^63
  have := BitVec.toInt_lt (w := 64) (x := k.bv)
  simpa using this

/-- value of tryMk when in bounds -/
theorem tryMk_eq_ok (x : Int) (h0 : 0 ≤ x) (h1 : x < 2^63) :
    ∃ v : Std.I64, Std.IScalar.tryMk Std.IScalarTy.I64 x = ok v ∧ v.val = x := by
  have hb : Std.IScalar.check_bounds Std.IScalarTy.I64 x = true := by
    unfold Std.IScalar.check_bounds
    simp only [numBits_I64]
    rw [Bool.decide_iff]
    refine ⟨?_, ?_⟩
    · omega
    · push_cast; omega
  have hproof : (-(2 ^ (Std.IScalarTy.numBits Std.IScalarTy.I64 - 1)) ≤ x ∧
      x < 2 ^ (Std.IScalarTy.numBits Std.IScalarTy.I64 - 1)) := by
    rw [numBits_I64]; constructor <;> · push_cast; omega
  refine ⟨Std.IScalar.ofIntCore (ty := Std.IScalarTy.I64) x hproof, ?_, ?_⟩
  · unfold Std.IScalar.tryMk Std.IScalar.tryMkOpt Std.Result.ofOption
    simp only [hb, dif_pos]
  · unfold Std.IScalar.ofIntCore Std.IScalar.val
    simp only [numBits_I64]
    rw [BitVec.toInt_ofFin]
    simp only [Fin.val_mk]
    rw [Int.emod_eq_of_lt (by positivity) (by push_cast; omega)]
    rw [Int.toNat_of_nonneg (by positivity)]
    rw [Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)]

/-- addition of two nonnegative I64 with sum below 2^63 -/
theorem iadd_ok (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val)
    (hsum : a.val + b.val < 2^63) :
    ∃ v : Std.I64, a + b = ok v ∧ v.val = a.val + b.val := by
  have : a + b = Std.IScalar.tryMk Std.IScalarTy.I64 (a.val + b.val) := by
    rfl
  rw [this]
  exact tryMk_eq_ok (a.val + b.val) (by omega) hsum

/-- subtracting 1 from an I64 with value ≥ 1 -/
theorem isub_ok (a c : Std.I64) (hc : c.val = 1) (ha : 1 ≤ a.val)
    (h1 : a.val - c.val < 2^63) :
    ∃ v : Std.I64, a - c = ok v ∧ v.val = a.val - c.val := by
  have heq : a - c = Std.IScalar.tryMk Std.IScalarTy.I64 (a.val - c.val) := by
    rfl
  rw [heq]
  exact tryMk_eq_ok (a.val - c.val) (by omega) h1

/-- the condition `y.val ≠ 0` as a Bool -/
theorem bne_val_zero (b : Std.I64) (hb : 0 < b.val) : (b.val != 0) = true := by
  have h : b.val ≠ 0 := by omega
  exact Bool.eq_true_of_ne_false (by simpa [beq_iff_eq] using fun heq => h heq)

/-- dividing two I64 with the safe side-conditions yields the integer quotient -/
theorem idiv_eq_ok (a b : Std.I64) (hb : 0 < b.val) (ha : 0 ≤ a.val)
    (hne : a.bv ≠ BitVec.intMin 64 ∨ b.bv ≠ (-1 : BitVec 64)) :
    ∃ v : Std.I64, a / b = ok v ∧ v.val = a.val / b.val := by
  have hbne : (b.val != 0) = true := bne_val_zero b hb
  have hcond : ¬(decide (a.val = Std.IScalar.min Std.IScalarTy.I64) &&
      decide (b.val = -1)) = true := by
    intro h
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    omega
  have heq : a / b = ok (Std.IScalar.mk (ty := Std.IScalarTy.I64) (a.bv.sdiv b.bv)) := by
    show Std.IScalar.div a b = _
    unfold Std.IScalar.div
    rw [if_pos hbne, if_pos hcond]
  refine ⟨_, heq, ?_⟩
  have hval : (a.bv.sdiv b.bv).toInt = a.bv.toInt.tdiv b.bv.toInt :=
    BitVec.toInt_sdiv_of_ne_or_ne a.bv b.bv hne
  show (a.bv.sdiv b.bv).toInt = a.val / b.val
  rw [hval]
  have hav : a.bv.toInt = a.val := rfl
  have hbv : b.bv.toInt = b.val := rfl
  rw [hav, hbv, Int.tdiv_eq_ediv_of_nonneg ha]

/-- dividing a nonnegative I64 by any I64 with positive divisor yields a nonnegative result -/
theorem idiv_nonneg (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 < b.val) :
    ∃ v : Std.I64, a / b = ok v ∧ 0 ≤ v.val := by
  have hne : a.bv ≠ BitVec.intMin 64 ∨ b.bv ≠ (-1 : BitVec 64) := by
    left
    intro h
    have hval : a.bv.toInt = (BitVec.intMin 64).toInt := by rw [h]
    rw [BitVec.toInt_intMin] at hval
    have : a.bv.toInt = a.val := rfl
    omega
  obtain ⟨v, hv, hvv⟩ := idiv_eq_ok a b hb ha hne
  refine ⟨v, hv, ?_⟩
  rw [hvv]
  exact Int.ediv_nonneg ha (by omega)

/-- when `b.val ≤ a.val` and `1 ≤ b.val`, the quotient is at least one -/
theorem idiv_ge_one (a b : Std.I64) (hb : 1 ≤ b.val) (hba : b.val ≤ a.val) :
    ∃ v : Std.I64, a / b = ok v ∧ 1 ≤ v.val := by
  have ha : 0 ≤ a.val := by omega
  have hne : a.bv ≠ BitVec.intMin 64 ∨ b.bv ≠ (-1 : BitVec 64) := by
    left
    intro h
    have hval : a.bv.toInt = (BitVec.intMin 64).toInt := by rw [h]
    rw [BitVec.toInt_intMin] at hval
    have : a.bv.toInt = a.val := rfl
    omega
  obtain ⟨v, hv, hvv⟩ := idiv_eq_ok a b (by omega) ha hne
  refine ⟨v, hv, ?_⟩
  have hdiv : 1 ≤ a.val / b.val := Int.le_ediv_of_mul_le (by omega) (by omega)
  omega

/-- the quotient is at most the dividend for nonnegative operands -/
theorem idiv_le (a b : Std.I64) (hb : 1 ≤ b.val) (ha : 0 ≤ a.val) :
    ∃ v : Std.I64, a / b = ok v ∧ v.val ≤ a.val := by
  have hne : a.bv ≠ BitVec.intMin 64 ∨ b.bv ≠ (-1 : BitVec 64) := by
    left
    intro h
    have hval : a.bv.toInt = (BitVec.intMin 64).toInt := by rw [h]
    rw [BitVec.toInt_intMin] at hval
    have : a.bv.toInt = a.val := rfl
    omega
  obtain ⟨v, hv, hvv⟩ := idiv_eq_ok a b (by omega) ha hne
  refine ⟨v, hv, ?_⟩
  rw [hvv]
  exact Int.ediv_le_self b.val ha

/-- full bounds on the quotient for nonnegative operands -/
theorem idiv_bounds (a b : Std.I64) (hb : 1 ≤ b.val) (hba : b.val ≤ a.val) :
    ∃ v : Std.I64, a / b = ok v ∧ 1 ≤ v.val ∧ v.val ≤ a.val := by
  have ha : 0 ≤ a.val := by omega
  have hne : a.bv ≠ BitVec.intMin 64 ∨ b.bv ≠ (-1 : BitVec 64) := by
    left
    intro h
    have hval : a.bv.toInt = (BitVec.intMin 64).toInt := by rw [h]
    rw [BitVec.toInt_intMin] at hval
    have : a.bv.toInt = a.val := rfl
    omega
  obtain ⟨v, hv, hvv⟩ := idiv_eq_ok a b (by omega) ha hne
  refine ⟨v, hv, ?_, ?_⟩
  · have hdiv : 1 ≤ a.val / b.val := Int.le_ediv_of_mul_le (by omega) (by omega)
    omega
  · rw [hvv]
    exact Int.ediv_le_self b.val ha

/-- Unfolding one iteration of the loop. -/
theorem loop_cont (k best x : Std.I64) (p : Std.I64 × Std.I64)
    (hb : Aegis.MinOperations.min_operations_loop.body k best x
        = ok (ControlFlow.cont p)) :
    Aegis.MinOperations.min_operations_loop k best x
      = Aegis.MinOperations.min_operations_loop k p.1 p.2 := by
  conv_lhs => rw [Aegis.MinOperations.min_operations_loop.eq_1]
  unfold Aeneas.Std.loop
  dsimp only
  rw [hb]
  exact bind_ok _ _

theorem loop_done (k best x : Std.I64) (v : Std.I64)
    (hb : Aegis.MinOperations.min_operations_loop.body k best x
        = ok (ControlFlow.done v)) :
    Aegis.MinOperations.min_operations_loop k best x = ok v := by
  conv_lhs => rw [Aegis.MinOperations.min_operations_loop.eq_1]
  unfold Aeneas.Std.loop
  dsimp only
  rw [hb]
  exact bind_ok _ _

/-- The body in the `x ≤ k` branch reduces to a `cont` step. -/
theorem body_reduce_cont (k best x : Std.I64) (hx : x ≤ k) (hx1 : 1 ≤ x.val)
    (hb0 : 0 ≤ best.val) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) :
    ∃ b1 x1 : Std.I64,
      Aegis.MinOperations.min_operations_loop.body k best x
        = ok (ControlFlow.cont (b1, x1)) ∧ 0 ≤ b1.val ∧ x1.val = x.val + 1 := by
  have h1v : (1#i64).val = 1 := by decide
  have hxk : x.val ≤ k.val := IScalar.le_equiv x k |>.mp hx
  unfold Aegis.MinOperations.min_operations_loop.body
  rw [if_pos hx]
  -- i = k + x
  obtain ⟨ik, hik, hikv⟩ := iadd_ok k x (by omega) (by omega) (by omega)
  rw [hik, bind_ok]
  -- i1 = i - 1
  obtain ⟨i1, hi1, hi1v⟩ := isub_ok ik (1#i64) h1v (by omega) (by omega)
  rw [hi1, bind_ok]
  -- copies = i1 / x
  obtain ⟨copies, hcopies, hcopiesv, hcle⟩ := idiv_bounds i1 x hx1 (by omega)
  have hcopies_bound : copies.val ≤ k.val + x.val := by omega
  rw [hcopies, bind_ok]
  -- i2 = x - 1
  obtain ⟨i2, hi2, hi2v⟩ := isub_ok x (1#i64) h1v hx1 (by omega)
  rw [hi2, bind_ok]
  -- i3 = copies - 1
  obtain ⟨i3, hi3, hi3v⟩ := isub_ok copies (1#i64) h1v (by omega) (by omega)
  rw [hi3, bind_ok]
  -- operations = i2 + i3
  obtain ⟨ops, hops, hopsv⟩ := iadd_ok i2 i3 (by omega) (by omega) (by omega)
  rw [hops, bind_ok]
  -- x1 = x + 1
  obtain ⟨x1, hx1eq, hx1v⟩ := iadd_ok x (1#i64) (by omega) (by omega) (by omega)
  rw [hx1eq]
  refine ⟨if ops.val < best.val then ops else best, x1, ?_, ?_, ?_⟩
  · by_cases hc : ops.val < best.val
    · rw [if_pos hc, if_pos (by exact_mod_cast hc), bind_ok, bind_ok]
    · rw [if_neg hc, if_neg (by exact_mod_cast hc), bind_ok, bind_ok]
  · by_cases hc : ops.val < best.val <;> simp only [hc, if_true, if_false] <;> omega
  · omega

/-- Destructor for `Result I64`, returning the head functor. -/
def destr (t : Result Std.I64) :
    Data.Coinductive.ITreeF RustEffect Std.I64 (Result Std.I64) := by
  cases t with
  | ret a => exact Data.Coinductive.ITreeF.ret a
  | div => exact Data.Coinductive.ITreeF.div
  | vis x => exact Data.Coinductive.ITreeF.vis x (fun _ => ok (1#i64))

theorem destr_ok (a : Std.I64) : destr (ok a) = Data.Coinductive.ITreeF.ret a := rfl

/-- `ok` is injective on `Result I64`. -/
theorem ok_inj {a b : Std.I64} (h : ok a = ok b) : a = b := by
  have h2 : destr (ok a) = destr (ok b) := congrArg destr h
  exact Data.Coinductive.ITreeF.ret.inj h2

/-- When `1 ≤ k`, there is a nonnegative value `v` with `k - 1#i64 = ok v`. -/
theorem k_sub_one_ok (k : Std.I64) (hk : 1 ≤ k.val) :
    ∃ v : Std.I64, k - 1#i64 = ok v ∧ 0 ≤ v.val := by
  have h1v : (1#i64).val = 1 := by decide
  obtain ⟨v, hv, hvv⟩ := isub_ok k (1#i64) h1v hk (by have := i64_val_lt k; omega)
  refine ⟨v, hv, ?_⟩
  rw [hvv]; omega

/-- `min_operations` unfolds to one iteration of the loop with a nonnegative `best`. -/
theorem min_operations_eq (k : Std.I64) (hk : 1 ≤ k.val) :
    ∃ v : Std.I64, Aegis.MinOperations.min_operations k
      = Aegis.MinOperations.min_operations_loop k v 1#i64 ∧ 0 ≤ v.val := by
  obtain ⟨v, hv, hv0⟩ := k_sub_one_ok k hk
  refine ⟨v, ?_, hv0⟩
  unfold Aegis.MinOperations.min_operations
  rw [hv, bind_ok]

/-- The loop always returns a nonnegative value when started with nonnegative
    `best` and `x ≥ 1`, for `k ≤ 100000`. -/
theorem loop_invariant (k best x : Std.I64) (hb0 : 0 ≤ best.val) (hx1 : 1 ≤ x.val)
    (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
    (hr : Aegis.MinOperations.min_operations_loop k best x = ok r) :
    0 ≤ r.val := by
  -- strong induction on the number of remaining iterations
  generalize hn : (k.val + 1 - x.val).toNat = n
  induction n using Nat.strong_induction_on generalizing k best x with
  | _ n ih =>
    subst hn
    by_cases hxk : x ≤ k
    · -- one more iteration
      obtain ⟨b1, x1, hbody, hb1, hx1v⟩ :=
        body_reduce_cont k best x hxk hx1 hb0 hk1 hk2
      have hstep := loop_cont k best x (b1, x1) hbody
      rw [hstep] at hr
      have hx1pos : 1 ≤ x1.val := by rw [hx1v]; omega
      -- the measure strictly decreases
      have hdec : (k.val + 1 - x1.val).toNat < (k.val + 1 - x.val).toNat := by
        have hkx : x.val ≤ k.val := IScalar.le_equiv x k |>.mp hxk
        omega
      dsimp only at hr
      exact ih _ hdec k b1 x1 hb1 hx1pos hk1 hk2 hr rfl
    · -- termination: body returns done best
      have hbody : Aegis.MinOperations.min_operations_loop.body k best x
          = ok (ControlFlow.done best) := by
        unfold Aegis.MinOperations.min_operations_loop.body
        rw [if_neg hxk]
      have hstep := loop_done k best x best hbody
      rw [hstep] at hr
      have hrb : r = best := (ok_inj hr).symm
      rw [hrb]
      exact hb0

end Aegis.MinOps

end -- Aegis.MinOperations.ProofHelpers

/-!
# Specifications of `Aegis.MinOperations.min_operations`

LeetCode problem `apply-operations-to-make-sum-of-array-greater-than-or-equal-to-k`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.MinOperations

  def operations_values (k : ℤ) : Set ℤ :=
    { r | ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ k ≤ a * b ∧ a + b - 2 = r }

  def IsLeastSqrtCeil (k s : ℤ) : Prop :=
    0 < s ∧ k ≤ s * s ∧ ∀ t : ℤ, 0 < t → k ≤ t * t → s ≤ t

  def IsGreatestSqrtFloor (k s : ℤ) : Prop :=
    0 ≤ s ∧ s * s ≤ k ∧ ∀ t : ℤ, 0 ≤ t → t * t ≤ k → t ≤ s

  /-- The function returns a result r (it does not fail), and r = min { a + b - 2 | a and b are positive integers and a * b >= k }.
    Preconditions: 1 <= k <= 100000 (k is the value of the parameter k). -/
  theorem spec_1 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) :
      ∃ r : Std.I64,
        Aegis.MinOperations.min_operations k = ok r ∧
          IsLeast (operations_values k.val) r.val := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000), ∃ r : Std.I64,
          Aegis.MinOperations.min_operations k = ok r ∧
            IsLeast (operations_values k.val) r.val) := by
    sorry

  /-- For every k with 1 <= k <= 100000, the function returns a result r; it does not fail (no overflow, out-of-bounds, panic, or other run-time failure).
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_2 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) :
      ∃ r : Std.I64, Aegis.MinOperations.min_operations k = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000), ∃ r : Std.I64, Aegis.MinOperations.min_operations k = ok r) := by
    sorry

  /-- Whenever the function returns a result r on input k, 0 <= r.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_3 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      0 ≤ r.val := by
    obtain ⟨v, hmin, hv0⟩ := Aegis.MinOps.min_operations_eq k hk1
    rw [hmin] at hr
    exact Aegis.MinOps.loop_invariant k v (1#i64) hv0 (by decide) hk1 hk2 r hr

  theorem spec_3_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), 0 ≤ r.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, (r + 2) * (r + 2) >= 4 * k.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_4 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      (r.val + 2) * (r.val + 2) ≥ 4 * k.val := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), (r.val + 2) * (r.val + 2) ≥ 4 * k.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, if r > 0 then (r + 1) * (r + 1) < 4 * k.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_5 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) (hr0 : r.val > 0) :
      (r.val + 1) * (r.val + 1) < 4 * k.val := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r) (hr0 : r.val > 0), (r.val + 1) * (r.val + 1) < 4 * k.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, r = 0 if and only if k = 1.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_6 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      r.val = 0 ↔ k.val = 1 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), r.val = 0 ↔ k.val = 1) := by
    sorry

  /-- Whenever the function returns a result r on input k, r <= k - 1.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_7 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      r.val ≤ k.val - 1 := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), r.val ≤ k.val - 1) := by
    sorry

  /-- Let s be the least positive integer such that s * s >= k. Whenever the function returns a result r on input k, r <= 2 * s - 2.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_8 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
      (hs : IsLeastSqrtCeil k.val s) :
      r.val ≤ 2 * s - 2 := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
        (hs : IsLeastSqrtCeil k.val s), r.val ≤ 2 * s - 2) := by
    sorry

  /-- Let s be the greatest integer such that 0 <= s and s * s <= k. Whenever the function returns a result r on input k, r >= 2 * s - 2.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_9 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
      (hs : IsGreatestSqrtFloor k.val s) :
      r.val ≥ 2 * s - 2 := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
        (hs : IsGreatestSqrtFloor k.val s), r.val ≥ 2 * s - 2) := by
    sorry

  /-- Whenever the function returns a result r on input k, there exist positive integers a and b such that a * b >= k and a + b - 2 = r.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_10 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ k.val ≤ a * b ∧ a + b - 2 = r.val := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ k.val ≤ a * b ∧ a + b - 2 = r.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, for every pair of positive integers a and b with a * b >= k, we have r <= a + b - 2.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_11 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → k.val ≤ a * b → r.val ≤ a + b - 2 := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → k.val ≤ a * b → r.val ≤ a + b - 2) := by
    sorry

  /-- If min_operations(k1) returns r1 and min_operations(k2) returns r2, then r1 <= r2.
    Preconditions: 1 <= k1 <= k2 <= 100000. -/
  theorem spec_12 (k1 k2 : Std.I64) (hk1 : 1 ≤ k1.val) (hk12 : k1.val ≤ k2.val)
      (hk2 : k2.val ≤ 100000) (r1 r2 : Std.I64)
      (hr1 : Aegis.MinOperations.min_operations k1 = ok r1)
      (hr2 : Aegis.MinOperations.min_operations k2 = ok r2) :
      r1.val ≤ r2.val := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (k1 k2 : Std.I64) (hk1 : 1 ≤ k1.val) (hk12 : k1.val ≤ k2.val)
        (hk2 : k2.val ≤ 100000) (r1 r2 : Std.I64)
        (hr1 : Aegis.MinOperations.min_operations k1 = ok r1)
        (hr2 : Aegis.MinOperations.min_operations k2 = ok r2), r1.val ≤ r2.val) := by
    sorry

  /-- If min_operations(k) returns r and min_operations(k + 1) returns r', then r <= r' <= r + 1.
    Preconditions: 1 <= k < 100000. -/
  theorem spec_13 (k k' : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val < 100000)
      (hsucc : k'.val = k.val + 1) (r r' : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r)
      (hr' : Aegis.MinOperations.min_operations k' = ok r') :
      r.val ≤ r'.val ∧ r'.val ≤ r.val + 1 := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (k k' : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val < 100000)
        (hsucc : k'.val = k.val + 1) (r r' : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r)
        (hr' : Aegis.MinOperations.min_operations k' = ok r'), r.val ≤ r'.val ∧ r'.val ≤ r.val + 1) := by
    sorry

  end AegisSpec.MinOperations
