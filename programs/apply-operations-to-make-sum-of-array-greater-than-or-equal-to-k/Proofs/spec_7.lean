import Aegis.MinOperations.Code.Funs

/-
Proof of `spec_7` (apply-operations-to-make-sum-of-array-greater-than-or-equal-to-k).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MinOperations.Reduce

/-!
# Reduction lemmas for `Aegis.MinOperations.min_operations`

Helper lemmas used to prove the specifications.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.MinOperations.Reduce

theorem ofIntCore_val (w : ℤ) (h1 : -2^(64-1) ≤ w) (h2 : w < 2^(64-1)) :
    (Std.IScalar.ofIntCore w ⟨h1, h2⟩ : Std.I64).val = w :=
  Std.IScalar.ofInt_val_eq ⟨h1, h2⟩

/-- One unfolding step of the coinductive loop. -/
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x = body x >>= fun r => match r with
      | ControlFlow.cont x' => Aeneas.Std.loop body x'
      | ControlFlow.done v => Result.ok v := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- The `I64` numeral `1`. -/
theorem one_val : (1#i64 : Std.I64).val = 1 := by decide

theorem nb64 : Std.IScalarTy.I64.numBits = 64 := rfl

/-- Adding two `I64` values whose sum fits in range returns `ok` with the explicit value. -/
theorem add_eq (a b : Std.I64)
    (h1 : -2^(64-1) ≤ a.val + b.val) (h2 : a.val + b.val < 2^(64-1)) :
    (a + b : Result (Std.I64)) =
      Result.ok (Std.IScalar.ofIntCore (a.val + b.val) ⟨h1, h2⟩) := by
  show Std.IScalar.tryMk _ _ = _
  unfold Std.IScalar.tryMk Std.IScalar.tryMkOpt
  simp only [Std.IScalar.check_bounds]
  have hb : decide (-2^(Std.IScalarTy.I64.numBits - 1) ≤ a.val + b.val ∧
      a.val + b.val < 2^(Std.IScalarTy.I64.numBits - 1)) = true := by
    have hn : Std.IScalarTy.I64.numBits = 64 := rfl
    rw [hn]; exact decide_eq_true_iff.mpr ⟨h1, h2⟩
  rw [dif_pos hb]
  rfl

/-- Subtracting two `I64` values whose difference fits in range returns `ok` with the explicit value. -/
theorem sub_eq (a b : Std.I64)
    (h1 : -2^(64-1) ≤ a.val - b.val) (h2 : a.val - b.val < 2^(64-1)) :
    (a - b : Result (Std.I64)) =
      Result.ok (Std.IScalar.ofIntCore (a.val - b.val) ⟨h1, h2⟩) := by
  show Std.IScalar.sub a b = _
  show Std.IScalar.tryMk _ _ = _
  unfold Std.IScalar.tryMk Std.IScalar.tryMkOpt
  simp only [Std.IScalar.check_bounds]
  have hb : decide (-2^(Std.IScalarTy.I64.numBits - 1) ≤ a.val - b.val ∧
      a.val - b.val < 2^(Std.IScalarTy.I64.numBits - 1)) = true := by
    have hn : Std.IScalarTy.I64.numBits = 64 := rfl
    rw [hn]; exact decide_eq_true_iff.mpr ⟨h1, h2⟩
  rw [dif_pos hb]
  rfl

/-- Dividing two `I64` values with nonzero denominator returns `ok` with some value. -/
theorem div_ok (x y : Std.I64) (hy : y.val ≠ 0)
    (hne : ¬ (x.val = Std.IScalar.min Std.IScalarTy.I64 ∧ y.val = -1)) :
    ∃ v : Std.I64, (x / y : Result (Std.I64)) = Result.ok v := by
  rw [show (x / y : Result (Std.I64)) = Std.IScalar.div x y from rfl]
  unfold Std.IScalar.div
  split
  · split
    · exact ⟨_, rfl⟩
    · rename_i h
      apply absurd _ hne
      rw [Bool.not_eq_true] at h
      simpa using h
  · rename_i h
    exact absurd (by simpa using h) hy

/-- Dividing a nonnegative `I64` by a positive `I64` returns `ok` with a nonnegative value. -/
theorem div_ok_nonneg (i1 x : Std.I64) (hi1 : 0 ≤ i1.val) (hx : 1 ≤ x.val) :
    ∃ v : Std.I64, (i1 / x : Result (Std.I64)) = Result.ok v ∧ 0 ≤ v.val ∧ v.val ≤ i1.val := by
  have hx0 : ((x : ℤ)) ≠ 0 := by omega
  have hmsb : i1.bv.msb = false := by
    rw [BitVec.msb_eq_toInt, decide_eq_false_iff_not]
    have heq : i1.val = i1.bv.toInt := rfl
    omega
  rw [show (i1 / x : Result (Std.I64)) = Std.IScalar.div i1 x from rfl]
  unfold Std.IScalar.div
  have hc1 : ((x : ℤ) != 0) = true := by simp; omega
  have hc2 : ¬((decide (i1.val = Std.IScalar.min Std.IScalarTy.I64) && decide (x.val = -1)) = true) := by
    intro h
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
    obtain ⟨_, h2⟩ := h
    omega
  rw [if_pos hc1, if_pos hc2]
  have hxmsb : x.bv.msb = false := by
    rw [BitVec.msb_eq_toInt, decide_eq_false_iff_not]
    have heq : x.val = x.bv.toInt := rfl
    omega
  -- sdiv of two nonneg vectors is nonneg
  have htoNat : (i1.bv.sdiv x.bv).toNat = i1.bv.toNat / x.bv.toNat := by
    rw [BitVec.toNat_sdiv]
    simp only [hmsb, hxmsb]
    rw [BitVec.udiv]
    simp
  have hi1nat : i1.bv.toNat < 2 ^ 63 := by
    have heq : i1.val = i1.bv.toInt := rfl
    have := BitVec.toInt_pos_iff (x := i1.bv)
    -- msb false means value nonneg and < 2^63
    have hlt : 2 * i1.bv.toNat < 2 ^ 64 := by
      have h := BitVec.msb_eq_false_iff_two_mul_lt (w := 64) (x := i1.bv)
      exact (h.mp hmsb)
    omega
  have hxnat : 1 ≤ x.bv.toNat := by
    have heq : x.val = x.bv.toInt := rfl
    have hxtoNat : x.bv.toInt = x.bv.toNat := BitVec.toInt_eq_toNat_of_msb hxmsb
    omega
  have hi1toNat : i1.bv.toNat = i1.val := by
    have heq : i1.val = i1.bv.toInt := rfl
    have : i1.bv.toInt = i1.bv.toNat := BitVec.toInt_eq_toNat_of_msb hmsb
    omega
  have hvv : (i1.bv.sdiv x.bv#iscalar : Std.I64).val = (i1.bv.sdiv x.bv).toInt := rfl
  have hle : i1.bv.toNat / x.bv.toNat ≤ i1.bv.toNat := Nat.div_le_self _ _
  -- the signed division result has msb false (nonneg) since both operands are nonneg
  have hsdiv_eq_udiv : i1.bv.sdiv x.bv = i1.bv.udiv x.bv := by
    rw [BitVec.sdiv_eq]; simp only [hmsb, hxmsb]
  have hmsb_sdiv : (i1.bv.sdiv x.bv).msb = false := by
    rw [hsdiv_eq_udiv, BitVec.udiv_eq, BitVec.msb_udiv, hmsb]
    simp
  have hvv2 : (i1.bv.sdiv x.bv#iscalar : Std.I64).val = (i1.bv.sdiv x.bv).toNat := by
    rw [hvv, BitVec.toInt_eq_toNat_of_msb hmsb_sdiv]
  refine ⟨_, rfl, ?_, ?_⟩
  · show (0 : ℤ) ≤ (i1.bv.sdiv x.bv#iscalar : Std.I64).val
    rw [hvv2, htoNat]
    omega
  · show (i1.bv.sdiv x.bv#iscalar : Std.I64).val ≤ i1.val
    rw [hvv2, htoNat]
    omega

/-- Subtraction returning `ok` with the explicit value. -/
theorem sub_val (a b : Std.I64)
    (h1 : -2^(64-1) ≤ a.val - b.val) (h2 : a.val - b.val < 2^(64-1)) :
    (a - b : Result (Std.I64)) = Result.ok (Std.IScalar.ofIntCore (a.val - b.val) ⟨h1, h2⟩) ∧
      (Std.IScalar.ofIntCore (a.val - b.val) ⟨h1, h2⟩ : Std.I64).val = a.val - b.val := by
  refine ⟨sub_eq a b h1 h2, ?_⟩
  exact ofIntCore_val _ h1 h2

/-- Addition returning `ok` with the explicit value. -/
theorem add_val (a b : Std.I64)
    (h1 : -2^(64-1) ≤ a.val + b.val) (h2 : a.val + b.val < 2^(64-1)) :
    (a + b : Result (Std.I64)) = Result.ok (Std.IScalar.ofIntCore (a.val + b.val) ⟨h1, h2⟩) ∧
      (Std.IScalar.ofIntCore (a.val + b.val) ⟨h1, h2⟩ : Std.I64).val = a.val + b.val := by
  refine ⟨add_eq a b h1 h2, ?_⟩
  exact ofIntCore_val _ h1 h2

/-- Unfolding of the loop body when `x ≤ k`: it returns `cont (best1, x1)`
    with `best1 ≤ best` and `x1 = x + 1`. -/
theorem body_cont (k best x : Std.I64) (hk2 : k.val ≤ 100000) (hx1 : 1 ≤ x.val)
    (hxk : x.val ≤ k.val) :
    ∃ b1 x1 : Std.I64,
      min_operations_loop.body k best x = Result.ok (ControlFlow.cont (b1, x1)) ∧
      b1.val ≤ best.val ∧ x1.val = x.val + 1 := by
  have hn : Std.IScalarTy.I64.numBits = 64 := rfl
  have hone : (1#i64 : Std.I64).val = 1 := one_val
  -- Range facts for k + x
  have hkx_add : -2^(64-1) ≤ k.val + x.val ∧ k.val + x.val < 2^(64-1) := by
    constructor <;> norm_num [hn] <;> omega
  -- condition holds
  have hcond : x ≤ k := by
    have : (x.val : ℤ) ≤ (k.val : ℤ) := hxk
    exact this
  -- name the intermediate scalar values
  set I : Std.I64 := Std.IScalar.ofIntCore (k.val + x.val) ⟨by rw [hn]; exact hkx_add.1, by rw [hn]; exact hkx_add.2⟩ with hI_def
  have hI_val : I.val = k.val + x.val := ofIntCore_val (k.val + x.val) (by rw [← hn]; exact hkx_add.1) (by rw [← hn]; exact hkx_add.2)
  -- i = k + x returns ok with value I
  have hi : (k + x : Result (Std.I64)) = Result.ok I := add_eq k x hkx_add.1 hkx_add.2
  -- i1 = I - 1 returns ok with value (k+x)-1
  have hi1_bounds : -2^(64-1) ≤ I.val - (1:ℤ) ∧ I.val - (1:ℤ) < 2^(64-1) := by
    rw [hI_val]; constructor <;> norm_num [hn] <;> omega
  obtain ⟨hi1, hi1_val⟩ := sub_val I (1#i64) hi1_bounds.1 hi1_bounds.2
  -- copies = J / x returns ok with nonneg value
  have hi1_nonneg : (0 : ℤ) ≤ (Std.IScalar.ofIntCore (I.val - (1#i64).val)
      ⟨hi1_bounds.1, hi1_bounds.2⟩ : Std.I64).val := by
    have hv : (Std.IScalar.ofIntCore (I.val - (1#i64).val)
        ⟨hi1_bounds.1, hi1_bounds.2⟩ : Std.I64).val = I.val - (1#i64).val :=
      ofIntCore_val _ hi1_bounds.1 hi1_bounds.2
    rw [hv, hI_val, hone]; omega
  obtain ⟨copies, hcopies, hcopies_nonneg, copies_le⟩ :=
    div_ok_nonneg (Std.IScalar.ofIntCore (I.val - (1#i64).val)
      ⟨hi1_bounds.1, hi1_bounds.2⟩) x hi1_nonneg (by omega)
  have copies_le_I : copies.val ≤ I.val - (1#i64).val := by
    have hv : (Std.IScalar.ofIntCore (I.val - (1#i64).val)
        ⟨hi1_bounds.1, hi1_bounds.2⟩ : Std.I64).val = I.val - (1#i64).val :=
      ofIntCore_val _ hi1_bounds.1 hi1_bounds.2
    rw [hv] at copies_le; exact copies_le
  -- value scalars for i2 and i3
  have hJ2_bounds : -2^(64-1) ≤ x.val - (1#i64).val ∧ x.val - (1#i64).val < 2^(64-1) := by
    constructor <;> norm_num [hn] <;> omega
  set J2 : Std.I64 := Std.IScalar.ofIntCore (x.val - (1#i64).val)
    ⟨hJ2_bounds.1, hJ2_bounds.2⟩ with hJ2_def
  have hJ2_val : J2.val = x.val - (1#i64).val := ofIntCore_val _ hJ2_bounds.1 hJ2_bounds.2
  have hJ3_bounds : -2^(64-1) ≤ copies.val - (1#i64).val ∧ copies.val - (1#i64).val < 2^(64-1) := by
    constructor <;> norm_num [hn] <;> omega
  set J3 : Std.I64 := Std.IScalar.ofIntCore (copies.val - (1#i64).val)
    ⟨hJ3_bounds.1, hJ3_bounds.2⟩ with hJ3_def
  have hJ3_val : J3.val = copies.val - (1#i64).val := ofIntCore_val _ hJ3_bounds.1 hJ3_bounds.2
  -- hi3 : copies - 1#i64 = ok J3
  have hi3 : (copies - 1#i64 : Result (Std.I64)) = Result.ok J3 :=
    sub_eq copies (1#i64) hJ3_bounds.1 hJ3_bounds.2
  -- hi2 : x - 1#i64 = ok J2
  have hi2 : (x - 1#i64 : Result (Std.I64)) = Result.ok J2 :=
    sub_eq x (1#i64) hJ2_bounds.1 hJ2_bounds.2
  -- bounds for operations = J2 + J3
  have hop_bounds : -2^(64-1) ≤ J2.val + J3.val ∧ J2.val + J3.val < 2^(64-1) := by
    rw [hJ2_val, hJ3_val]; constructor <;> norm_num [hn] <;> omega
  obtain ⟨hops, ops_val⟩ := add_val J2 J3 hop_bounds.1 hop_bounds.2
  -- x + 1
  have hx1add_bounds : -2^(64-1) ≤ x.val + (1:ℤ) ∧ x.val + (1:ℤ) < 2^(64-1) := by
    constructor <;> norm_num [hn] <;> omega
  obtain ⟨hx1add, hx1add_val⟩ := add_val x (1#i64) hx1add_bounds.1 hx1add_bounds.2
  rw [hx1add_val, hone] at hx1add_val
  -- unfold the body
  unfold min_operations_loop.body
  rw [if_pos hcond]
  -- rewrite the chain of binds
  rw [hi]
  simp only [bind_ok]
  rw [hi1]
  simp only [bind_ok]
  rw [hcopies]
  simp only [bind_ok]
  rw [hi2]
  simp only [bind_ok]
  rw [hi3]
  simp only [bind_ok]
  rw [hops]
  simp only [bind_ok]
  rw [hx1add]
  simp only [bind_ok]
  -- now the remaining if-bind on (operations < best)
  split
  · -- branch: operations < best, best1 = operations
    refine ⟨Std.IScalar.ofIntCore (J2.val + J3.val) ⟨hop_bounds.1, hop_bounds.2⟩,
      Std.IScalar.ofIntCore (x.val + (1#i64).val) ⟨hx1add_bounds.1, hx1add_bounds.2⟩,
      ?_, ?_, ?_⟩
    · simp only [bind_ok]
    · -- best1.val = ops.val ≤ best.val
      rename_i hlt
      have hv1 : (Std.IScalar.ofIntCore (J2.val + J3.val)
          ⟨hop_bounds.1, hop_bounds.2⟩ : Std.I64).val = J2.val + J3.val :=
        ofIntCore_val _ hop_bounds.1 hop_bounds.2
      have hv2 : (Std.IScalar.ofIntCore (x.val + (1#i64).val)
          ⟨hx1add_bounds.1, hx1add_bounds.2⟩ : Std.I64).val = x.val + (1#i64).val :=
        ofIntCore_val _ hx1add_bounds.1 hx1add_bounds.2
      have hbd : (Std.IScalar.ofIntCore (J2.val + J3.val)
          ⟨hop_bounds.1, hop_bounds.2⟩ : Std.I64).val < best.val := hlt
      omega
    · have hv2 : (Std.IScalar.ofIntCore (x.val + (1#i64).val)
          ⟨hx1add_bounds.1, hx1add_bounds.2⟩ : Std.I64).val = x.val + (1#i64).val :=
        ofIntCore_val _ hx1add_bounds.1 hx1add_bounds.2
      rw [hv2, hone]
  · -- branch: best, best1 = best
    refine ⟨best,
      Std.IScalar.ofIntCore (x.val + (1#i64).val) ⟨hx1add_bounds.1, hx1add_bounds.2⟩,
      ?_, ?_, ?_⟩
    · simp only [bind_ok]
    · omega
    · have hv2 : (Std.IScalar.ofIntCore (x.val + (1#i64).val)
          ⟨hx1add_bounds.1, hx1add_bounds.2⟩ : Std.I64).val = x.val + (1#i64).val :=
        ofIntCore_val _ hx1add_bounds.1 hx1add_bounds.2
      rw [hv2, hone]

/-- Unfolding of the loop body when `¬ x ≤ k`: it returns `done best`. -/
theorem body_done (k best x : Std.I64) (hcond : ¬ x ≤ k) :
    min_operations_loop.body k best x = Result.ok (ControlFlow.done best) := by
  unfold min_operations_loop.body
  rw [if_neg hcond]

/-- Unfolding one step of the loop. -/
theorem loop_step (k best x : Std.I64) :
    min_operations_loop k best x =
      min_operations_loop.body k best x >>= fun r => match r with
        | ControlFlow.cont x' =>
            Aeneas.Std.loop (fun (best1, x1) => min_operations_loop.body k best1 x1) x'
        | ControlFlow.done v => Result.ok v := by
  show Aeneas.Std.loop (fun (best1, x1) => min_operations_loop.body k best1 x1) (best, x) = _
  rw [loop_unfold]
  dsimp only
  congr 1
  funext r
  cases r <;> rfl

theorem le_iff_val (x k : Std.I64) : x ≤ k ↔ x.val ≤ k.val := Iff.rfl

/-- The loop preserves `best.val ≤ k.val - 1` and terminates with a result. -/
theorem loop_invariant (k : Std.I64) (hk2 : k.val ≤ 100000) :
    ∀ (n : ℕ) (best x : Std.I64), (k.val + 1 - x.val).toNat ≤ n →
      best.val ≤ k.val - 1 → 1 ≤ x.val →
      ∃ b : Std.I64, min_operations_loop k best x = Result.ok b ∧ b.val ≤ best.val := by
  intro n
  induction n with
  | zero =>
    intro best x hmeas hbest hx
    -- measure 0 means x ≥ k + 1, so x > k, body returns done
    have hcond : ¬ (x.val ≤ k.val) := by
      intro h
      have hpos : (0:ℤ) ≤ k.val + 1 - x.val := by omega
      have h2 := Int.toNat_of_nonneg hpos
      omega
    refine ⟨best, ?_, le_refl _⟩
    rw [loop_step, body_done k best x (by exact hcond), bind_tc_ok]
  | succ m ih =>
    intro best x hmeas hbest hx
    by_cases hcond : x ≤ k
    · -- step via body_cont
      obtain ⟨b1, x1, heq, hle, hx1eq⟩ := body_cont k best x hk2 hx hcond
      have hx1_pos : 1 ≤ x1.val := by rw [hx1eq]; omega
      have hbest1 : b1.val ≤ k.val - 1 := by omega
      -- measure decreases
      have hdec : (k.val + 1 - x1.val).toNat ≤ m := by
        have hxv : x.val ≤ k.val := hcond
        have ha : (0:ℤ) ≤ k.val + 1 - x.val := by omega
        have hb : (0:ℤ) ≤ k.val + 1 - x1.val := by omega
        have h1 : (k.val + 1 - x.val).toNat = (k.val + 1 - x1.val).toNat + 1 := by
          omega
        omega
      obtain ⟨b, hloop, hble⟩ := ih b1 x1 hdec hbest1 hx1_pos
      refine ⟨b, ?_, by omega⟩
      rw [loop_step, heq, bind_tc_ok]
      exact hloop
    · -- x > k, body returns done
      refine ⟨best, ?_, le_refl _⟩
      rw [loop_step, body_done k best x hcond, bind_tc_ok]

end Aegis.MinOperations.Reduce

end -- Aegis.MinOperations.Reduce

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
    sorry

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
    open Aegis.MinOperations.Reduce in
    -- The subtraction `k - 1` returns `ok` with value `k.val - 1`.
    have hn : Std.IScalarTy.I64.numBits = 64 := rfl
    have hsub_bounds : -2^(64-1) ≤ k.val - (1:ℤ) ∧ k.val - (1:ℤ) < 2^(64-1) := by
      constructor <;> norm_num [hn] <;> omega
    set best0 : Std.I64 :=
      Std.IScalar.ofIntCore (k.val - (1#i64).val) ⟨hsub_bounds.1, hsub_bounds.2⟩ with hbest0_def
    have hbest0_val : best0.val = k.val - 1 := by
      rw [hbest0_def]
      exact ofIntCore_val _ (by rw [← hn]; exact hsub_bounds.1) (by rw [← hn]; exact hsub_bounds.2)
    have hsub : (k - 1#i64 : Result (Std.I64)) = Result.ok best0 := by
      rw [sub_eq k (1#i64) hsub_bounds.1 hsub_bounds.2]
    -- Unfold `min_operations`.
    have hinit : Aegis.MinOperations.min_operations k =
        Aegis.MinOperations.min_operations_loop k best0 (1#i64) := by
      show (do let best ← k - 1#i64; Aegis.MinOperations.min_operations_loop k best (1#i64)) = _
      rw [hsub, bind_tc_ok]
    -- Apply the loop invariant.
    obtain ⟨b, hloop, hble⟩ :=
      loop_invariant k hk2 k.val.toNat best0 (1#i64)
        (by rw [one_val]; omega) (by rw [hbest0_val]) (by rw [one_val])
    rw [hinit, hloop] at hr
    have hr_eq : r = b := Result.ok.injEq.mp hr.symm
    rw [hr_eq]
    rw [hbest0_val] at hble
    exact hble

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
