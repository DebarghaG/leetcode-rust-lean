import Aegis.MinOperations.Code.Funs

/-
Proof of `spec_13` (apply-operations-to-make-sum-of-array-greater-than-or-equal-to-k).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MinOperations.Dev.MinOps

/-!
# Helper lemmas for `Aegis.MinOperations.min_operations`

Reverse-engineers the Aeneas `Result`-lifted `I64` arithmetic used in the loop
and characterises the value of `min_operations_loop`.
-/

open Aegis.MinOperations Aeneas.Std Result

namespace Aegis.MinOperations.Dev

/-- The 64-bit signed range bound. -/
def InBounds64 (x : ℤ) : Prop := -9223372036854775808 ≤ x ∧ x < 9223372036854775808

lemma numBits_I64 : (Aeneas.Std.IScalarTy.I64).numBits - 1 = 63 := rfl

/-- A value in the I64 range is exactly its `val`. -/
lemma ofIntCore_val {x : ℤ}
    (h : -2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) ≤ x ∧ x < 2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1)) :
    (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) x h).val = x :=
  Aeneas.Std.IScalar.ofInt_val_eq h

lemma tryMkOpt_some {x : ℤ}
    (h : -2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) ≤ x ∧ x < 2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1)) :
    Aeneas.Std.IScalar.tryMkOpt Aeneas.Std.IScalarTy.I64 x
      = some (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) x h) := by
  unfold Aeneas.Std.IScalar.tryMkOpt
  simp only [Aeneas.Std.IScalar.check_bounds]
  rw [dif_pos (by simp only [decide_eq_true_eq]; exact h)]

/-- Reduction of the lifted `I64` addition when the result is in range. -/
lemma lift_add (a b : Aeneas.Std.I64)
    (hs : -2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) ≤ a.val + b.val ∧
           a.val + b.val < 2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1)) :
    (@HAdd.hAdd.{0,0,0} Aeneas.Std.I64 Aeneas.Std.I64 (Aeneas.Std.Result Aeneas.Std.I64)
        (@Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalarTy.I64) a b)
      = @Aeneas.Std.Result.ok.{0} Aeneas.Std.I64
          (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val + b.val) hs) := by
  have hadd : (@HAdd.hAdd.{0,0,0} Aeneas.Std.I64 Aeneas.Std.I64 (Aeneas.Std.Result Aeneas.Std.I64)
        (@Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalarTy.I64) a b)
      = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val + b.val) := rfl
  rw [hadd]
  unfold Aeneas.Std.IScalar.tryMk
  rw [tryMkOpt_some hs]
  rfl

/-- Reduction of the lifted `I64` subtraction when the result is in range. -/
lemma lift_sub (a b : Aeneas.Std.I64)
    (hs : -2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) ≤ a.val - b.val ∧
           a.val - b.val < 2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1)) :
    (@HSub.hSub.{0,0,0} Aeneas.Std.I64 Aeneas.Std.I64 (Aeneas.Std.Result Aeneas.Std.I64)
        (@Aeneas.Std.instHSubIScalarResult Aeneas.Std.IScalarTy.I64) a b)
      = @Aeneas.Std.Result.ok.{0} Aeneas.Std.I64
          (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val - b.val) hs) := by
  have hsub : (@HSub.hSub.{0,0,0} Aeneas.Std.I64 Aeneas.Std.I64 (Aeneas.Std.Result Aeneas.Std.I64)
        (@Aeneas.Std.instHSubIScalarResult Aeneas.Std.IScalarTy.I64) a b)
      = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val - b.val) := rfl
  rw [hsub]
  unfold Aeneas.Std.IScalar.tryMk
  rw [tryMkOpt_some hs]
  rfl

/-- Reduction of the lifted `I64` division: it returns `ok c` where
    `c.val = a.val.tdiv b.val`, provided `b ≠ 0, -1`. -/
lemma lift_div_val (a b : Aeneas.Std.I64) (hb0 : b.val ≠ 0) (hb1 : b.val ≠ -1) :
    ∃ c : Aeneas.Std.I64,
      (@HDiv.hDiv.{0,0,0} Aeneas.Std.I64 Aeneas.Std.I64 (Aeneas.Std.Result Aeneas.Std.I64)
        (@Aeneas.Std.instHDivIScalarResult Aeneas.Std.IScalarTy.I64) a b)
        = @Aeneas.Std.Result.ok.{0} Aeneas.Std.I64 c ∧ c.val = a.val.tdiv b.val := by
  rw [show (a / b) = a.div b from rfl]
  unfold Aeneas.Std.IScalar.div
  have hc1 : ((b.val != 0) : Bool) = true := by
    cases h : (b.val != 0) with
    | false => exact absurd (by simpa using h) hb0
    | true => rfl
  have hc2 : ((decide (a.val = IScalar.min Aeneas.Std.IScalarTy.I64) &&
      decide (b.val = -1)) : Bool) = false := by
    have hb1' : (decide (b.val = -1)) = false := by simp [hb1]
    rw [hb1', Bool.and_false]
  have hcond : ¬(decide (a.val = IScalar.min Aeneas.Std.IScalarTy.I64) &&
      decide (b.val = -1)) = true := by rw [hc2]; simp
  simp only [hc1, if_true]
  rw [if_pos hcond]
  refine ⟨Aeneas.Std.IScalar.mk (ty := Aeneas.Std.IScalarTy.I64) (a.bv.sdiv b.bv), rfl, ?_⟩
  show (a.bv.sdiv b.bv).toInt = a.val.tdiv b.val
  rw [BitVec.toInt_sdiv_of_ne_or_ne]
  · rfl
  · -- a.bv ≠ intMin 64 ∨ b.bv ≠ -1 ; prove right disjunct
    right
    intro h
    apply hb1
    have h2 : b.bv.toInt = ((-1 : BitVec 64)).toInt := congrArg BitVec.toInt h
    have h3 : ((-1 : BitVec 64)).toInt = (-1 : ℤ) := by decide
    rw [show b.bv.toInt = b.val from rfl, h3] at h2
    exact h2

/-- Integer operation count used in the loop body for parameter `k` and probe `x`. -/
def opsVal (k x : Aeneas.Std.I64) : ℤ :=
  (x.val - 1) + ((k.val + x.val - 1).tdiv x.val - 1)

lemma opsVal_nonneg (k x : Aeneas.Std.I64) (hk1 : 1 ≤ k.val) (hx1 : 1 ≤ x.val)
    (hxk : x.val ≤ k.val) : 0 ≤ opsVal k x := by
  unfold opsVal
  have hc : 1 ≤ (k.val + x.val - 1).tdiv x.val := by
    have hx0 : 0 < x.val := hx1
    have hle : x.val ≤ k.val + x.val - 1 := by omega
    calc (1 : ℤ) = x.val.tdiv x.val := by rw [Int.tdiv_self (by omega)]
      _ ≤ (k.val + x.val - 1).tdiv x.val := Int.tdiv_le_tdiv hx0 hle
  omega

lemma opsVal_bounds (k x : Aeneas.Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000)
    (hx1 : 1 ≤ x.val) (hxk : x.val ≤ k.val) :
    -2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) ≤ opsVal k x ∧
      opsVal k x < 2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) := by
  have hnn := opsVal_nonneg k x hk1 hx1 hxk
  rw [numBits_I64]
  constructor
  · linarith
  · -- opsVal ≤ k.val + x.val ≤ 200000 < 2^63
    have hbound : opsVal k x ≤ k.val + 2 * x.val := by
      unfold opsVal
      have hc : (k.val + x.val - 1).tdiv x.val ≤ k.val + x.val - 1 :=
        Int.tdiv_le_self x.val (by omega)
      omega
    have h2 : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
    omega

lemma xval_add_one_bounds (k x : Aeneas.Std.I64) (hx1 : 1 ≤ x.val) (hxk : x.val ≤ k.val)
    (hk2 : k.val ≤ 100000) :
    -2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) ≤ x.val + 1 ∧
      x.val + 1 < 2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) := by
  rw [numBits_I64]
  have h2 : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
  refine ⟨by omega, by omega⟩

/-- Shorthand for the I64 range bounds in `numBits` form. -/
lemma in64 {z : ℤ} (h : -9223372036854775808 ≤ z ∧ z < 9223372036854775808) :
    -2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) ≤ z ∧ z < 2 ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) := by
  have hp : (2:ℤ) ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) = 9223372036854775808 := by
    rw [numBits_I64]; norm_num
  omega

/-- Reduction of the loop body when `x ≤ k`. -/
lemma body_reduce (k best x : Aeneas.Std.I64) (hx : x ≤ k)
    (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (hx1 : 1 ≤ x.val) (hxk : x.val ≤ k.val) :
    min_operations_loop.body k best x =
      @Aeneas.Std.Result.ok.{0} (ControlFlow (Aeneas.Std.I64 × Aeneas.Std.I64) Aeneas.Std.I64)
        (ControlFlow.cont
          (((if opsVal k x < best.val then
              Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (opsVal k x)
                (opsVal_bounds k x hk1 hk2 hx1 hxk)
            else best),
              Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (x.val + 1)
                (xval_add_one_bounds k x hx1 hxk hk2)))) := by
  have hp : (2:ℤ) ^ ((Aeneas.Std.IScalarTy.I64).numBits - 1) = 9223372036854775808 := by
    rw [numBits_I64]; norm_num
  unfold min_operations_loop.body
  rw [if_pos hx]
  rw [Dev.lift_add k x (in64 ⟨by omega, by omega⟩), bind_ok]
  rw [Dev.lift_sub _ (1#i64) (in64 ⟨by simp; omega, by simp; omega⟩), bind_ok]
  obtain ⟨copies, hcopies, hcopies_val⟩ := Dev.lift_div_val _ x (by omega) (by omega)
  rw [hcopies, bind_ok]
  have hcval : copies.val = (k.val + x.val - 1).tdiv x.val := by
    rw [hcopies_val]
    show (((IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        (↑(IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (k.val + x.val) _) - 1#i64) _)).val).tdiv _
        = (k.val + x.val - 1).tdiv _
    rw [ofIntCore_val, ofIntCore_val]
    norm_num
  have hc_lb : 0 ≤ copies.val := by
    rw [hcval]; apply Int.tdiv_nonneg (by omega) (by omega)
  have hc_ub : copies.val ≤ k.val + x.val - 1 := by
    rw [hcval]; exact Int.tdiv_le_self x.val (by omega)
  rw [Dev.lift_sub x (1#i64) (in64 ⟨by simp; omega, by simp; omega⟩), bind_ok]
  rw [Dev.lift_sub copies (1#i64) (in64 ⟨by simp; omega, by simp; omega⟩), bind_ok]
  rw [Dev.lift_add _ _ (in64 ⟨by simp; omega, by simp; omega⟩), bind_ok]
  rw [Dev.lift_add x (1#i64) (in64 ⟨by simp; omega, by simp; omega⟩)]
  simp only [bind_ok, ofIntCore_val]
  have hval : (x.val - 1) + (copies.val - 1) = opsVal k x := by
    rw [opsVal, hcval]
  simp only [← hval]
  split_ifs <;> simp only [bind_ok] <;> simp_all <;> omega

/-- The minimum of `opsVal k y` over probes `y` with `x ≤ y ≤ k`, compared
    against the running `best`. This is exactly the value computed by the loop. -/
def loopMin (k best x : ℤ) : ℤ :=
  if x ≤ k then loopMin k (min ((x - 1) + ((k + x - 1).tdiv x - 1)) best) (x + 1)
  else best
termination_by (k - x + 1).toNat
decreasing_by
  · -- x + 1 is strictly closer to k than x when x ≤ k
    rename_i h
    have h2 : k - (x + 1) + 1 = (k - x) := by ring
    rw [h2]
    -- goal: (k - x).toNat < (k - x + 1).toNat, with x ≤ k so 0 ≤ k - x
    generalize hm : (k - x) = m at *
    have he : (m + 1).toNat = m.toNat + 1 := by
      have h1 : (m + 1).toNat = m.toNat + (1:ℤ).toNat := by
        rw [Int.toNat_add (by omega) (by norm_num)]
      simpa using h1
    rw [he]
    omega

/-- The loop returns a value whose integer equals `loopMin k best x`. -/
lemma loop_value (k best x : Aeneas.Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000)
    (hx1 : 1 ≤ x.val) :
    ∃ v : Aeneas.Std.I64, min_operations_loop k best x = Result.ok v ∧ v.val = loopMin k.val best.val x.val := by
  -- strong induction on a fixed natural measure n = (k.val - x.val + 1).toNat
  -- generalize over the measure together with the probe, then induct on the nat
  have key : ∀ n : ℕ, ∀ best x : Aeneas.Std.I64, (k.val - x.val + 1).toNat = n → 1 ≤ x.val →
      ∃ v : Aeneas.Std.I64, min_operations_loop k best x = Result.ok v ∧
        v.val = loopMin k.val best.val x.val := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro best x hmn hx1
      rw [min_operations_loop.eq_def, loop.eq_def]
      dsimp only
      rcases lt_or_ge k.val x.val with hxk | hxk
      · -- termination case: x.val > k.val
        have hxk' : ¬ (x.val ≤ k.val) := by omega
        have hxle : ¬ x ≤ k := hxk'
        have hbody : min_operations_loop.body k best x =
            @Aeneas.Std.Result.ok.{0} (ControlFlow (Aeneas.Std.I64 × Aeneas.Std.I64) Aeneas.Std.I64)
              (ControlFlow.done best) := by
          unfold min_operations_loop.body
          rw [if_neg hxle]
        refine ⟨best, ?_, ?_⟩
        · rw [hbody]
          simp only [bind_ok]
        · show best.val = loopMin k.val best.val x.val
          unfold loopMin
          rw [if_neg hxk']
      · -- probe case: x ≤ k
        have hxle : x ≤ k := hxk
        -- reduce the body for this probe
        have hbody := body_reduce k best x hxle hk1 hk2 hx1 hxk
        rw [hbody]
        simp only [bind_ok]
        -- next state: best1 (new best) and x1 (next probe), with their valuations
        set best1 : Aeneas.Std.I64 :=
          (if opsVal k x < best.val then
            Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (opsVal k x)
              (opsVal_bounds k x hk1 hk2 hx1 hxk)
          else best) with hbest1def
        set x1 : Aeneas.Std.I64 :=
          Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (x.val + 1)
            (xval_add_one_bounds k x hx1 hxk hk2) with hx1def
        have hx1val : x1.val = x.val + 1 := by rw [hx1def, ofIntCore_val]
        have hbest1val : best1.val = min (opsVal k x) best.val := by
          rw [hbest1def]
          split_ifs with h
          · rw [ofIntCore_val]; exact (min_eq_left (le_of_lt h)).symm
          · exact (min_eq_right (not_lt.mp h)).symm
        -- measure decreases for the successor probe
        have hdec : (k.val - x1.val + 1).toNat < n := by
          rw [← hmn, hx1val]
          -- goal: (k - (x+1) + 1).toNat < (k - x + 1).toNat, i.e. (k-x).toNat < (k-x+1).toNat
          have h2 : k.val - (x.val + 1) + 1 = (k.val - x.val) := by ring
          rw [h2]
          generalize hm : (k.val - x.val) = m at *
          have he : (m + 1).toNat = m.toNat + 1 := by
            have h1 : (m + 1).toNat = m.toNat + (1:ℤ).toNat := by
              rw [Int.toNat_add (by omega) (by norm_num)]
            simpa using h1
          rw [he]; omega
        have hx1' : 1 ≤ x1.val := by rw [hx1val]; omega
        -- apply the induction hypothesis at the next probe
        obtain ⟨v', hv'eq, hv'val⟩ := ih _ hdec best1 x1 rfl hx1'
        refine ⟨v', ?_, ?_⟩
        · -- current step reduces to the recursive call
          exact hv'eq
        · -- value equals loopMin at this probe
          rw [hv'val]
          show loopMin k.val best1.val x1.val = loopMin k.val best.val x.val
          -- unfold loopMin once on the RHS (probe x ≤ k)
          have hRHS : loopMin k.val best.val x.val
              = loopMin k.val (min ((x.val - 1) + ((k.val + x.val - 1).tdiv x.val - 1)) best.val) (x.val + 1) := by
            rw [loopMin]
            rw [if_pos (show x.val ≤ k.val from hxk)]
          rw [hRHS, hbest1val, hx1val]
          -- LHS is loopMin k (min (opsVal k x) best) (x+1); opsVal unfolds to the same expr
          rfl
  exact key _ best x rfl hx1

/-- Integer-valued operation count (same formula as `opsVal`, but on `ℤ`). -/
def opsValZ (k x : ℤ) : ℤ := (x - 1) + ((k + x - 1).tdiv x - 1)

/-- One unfolding step of `loopMin` when `x ≤ k`: it recurses with the running
    best updated to `min (opsValZ k x) best`. -/
lemma loopMin_step (k best x : ℤ) (hx : x ≤ k) :
    loopMin k best x = loopMin k (min (opsValZ k x) best) (x + 1) := by
  have h : loopMin k best x
      = (if x ≤ k then loopMin k (min ((x - 1) + ((k + x - 1).tdiv x - 1)) best) (x + 1)
          else best) := by
    rw [loopMin]
  rw [h, if_pos hx]
  rfl

/-- `loopMin k best x ≤ best` always. -/
lemma loopMin_le_best (k : ℤ) (best x : ℤ) : loopMin k best x ≤ best := by
  -- strong induction on the measure (k - x + 1).toNat, universally over best
  have key : ∀ n : ℕ, ∀ x : ℤ, (k - x + 1).toNat = n → ∀ best : ℤ, loopMin k best x ≤ best := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hnx best
      rcases lt_or_ge k x with hxk | hxk
      · -- x > k: loopMin = best
        have hxk' : ¬ (x ≤ k) := by omega
        have he : loopMin k best x = best := by rw [loopMin, if_neg hxk']
        rw [he]
      · -- x ≤ k: recurse with updated best
        have hstep : loopMin k best x = loopMin k (min (opsValZ k x) best) (x + 1) :=
          loopMin_step k best x hxk
        have hrec : loopMin k (min (opsValZ k x) best) (x + 1) ≤ min (opsValZ k x) best := by
          have hmeasure : (k - (x + 1) + 1).toNat < n := by
            rw [← hnx]
            have h2 : k - (x + 1) + 1 = (k - x) := by ring
            rw [h2]
            generalize hm : (k - x) = m at *
            have he : (m + 1).toNat = m.toNat + 1 := by
              have h1 : (m + 1).toNat = m.toNat + (1:ℤ).toNat := by
                rw [Int.toNat_add (by omega) (by norm_num)]
              simpa using h1
            rw [he]; omega
          exact ih _ hmeasure (x + 1) rfl (min (opsValZ k x) best)
        rw [hstep]
        calc loopMin k (min (opsValZ k x) best) (x + 1)
            ≤ min (opsValZ k x) best := hrec
          _ ≤ best := min_le_right _ _
  exact key _ x rfl best

/-- `loopMin k best x ≤ opsValZ k y` for every probe `y` with `x ≤ y ≤ k`. -/
lemma loopMin_le_opsVal (k : ℤ) (best x : ℤ) (hk1 : 1 ≤ k) (hx1 : 1 ≤ x) (hxk : x ≤ k) :
    ∀ y : ℤ, x ≤ y → y ≤ k → loopMin k best x ≤ opsValZ k y := by
  -- strong induction on the measure (k - x + 1).toNat, universally over best
  have key : ∀ n : ℕ, ∀ x : ℤ, (k - x + 1).toNat = n → 1 ≤ x → x ≤ k →
      ∀ best : ℤ, ∀ y : ℤ, x ≤ y → y ≤ k → loopMin k best x ≤ opsValZ k y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hnx hx1 hxk best y hxy hyk
      rcases eq_or_lt_of_le hxy with hyx | hyx
      · -- y = x: loopMin = loopMin k (min (opsValZ k x) best) (x+1) ≤ opsValZ k x
        subst hyx
        rw [loopMin_step k best x hxk]
        calc loopMin k (min (opsValZ k x) best) (x + 1)
            ≤ min (opsValZ k x) best := loopMin_le_best k _ _
          _ ≤ opsValZ k x := min_le_left _ _
      · -- y > x: recurse to x+1
        have hxk1 : x + 1 ≤ k := by omega
        have hmeasure : (k - (x + 1) + 1).toNat < n := by
          rw [← hnx]
          have h2 : k - (x + 1) + 1 = (k - x) := by ring
          rw [h2]
          generalize hm : (k - x) = m at *
          have he : (m + 1).toNat = m.toNat + 1 := by
            have h1 : (m + 1).toNat = m.toNat + (1:ℤ).toNat := by
              rw [Int.toNat_add (by omega) (by norm_num)]
            simpa using h1
          rw [he]; omega
        have hx1' : 1 ≤ x + 1 := by omega
        have hrec := ih _ hmeasure (x + 1) rfl hx1' hxk1 (min (opsValZ k x) best) y (by omega) hyk
        have hstep : loopMin k best x = loopMin k (min (opsValZ k x) best) (x + 1) :=
          loopMin_step k best x hxk
        rw [hstep]
        exact hrec
  intro y hxy hyk
  exact key _ x rfl hx1 hxk best y hxy hyk

/-- `loopMin k best x` either equals `best` or equals `opsValZ k y` for some
    probe `y` in `[x, k]`. -/
lemma loopMin_mem (k : ℤ) (best x : ℤ) (hk1 : 1 ≤ k) (hx1 : 1 ≤ x) (hxk : x ≤ k) :
    loopMin k best x = best ∨ ∃ y : ℤ, x ≤ y ∧ y ≤ k ∧ loopMin k best x = opsValZ k y := by
  -- strong induction on the measure (k - x + 1).toNat, universally over best
  have key : ∀ n : ℕ, ∀ x : ℤ, (k - x + 1).toNat = n → 1 ≤ x → x ≤ k →
      ∀ best : ℤ, loopMin k best x = best ∨
        ∃ y : ℤ, x ≤ y ∧ y ≤ k ∧ loopMin k best x = opsValZ k y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hnx hx1 hxk best
      rcases eq_or_lt_of_le hxk with hxe | hxt
      · -- x = k: last probe; loopMin = loopMin k (min (opsValZ k x) best) (x+1),
        -- and x+1 > k so that recurses to best
        have hxk1 : ¬ (x + 1 ≤ k) := by omega
        have hstep : loopMin k best x = loopMin k (min (opsValZ k x) best) (x + 1) :=
          loopMin_step k best x hxk
        have hbase : loopMin k (min (opsValZ k x) best) (x + 1) = min (opsValZ k x) best := by
          rw [loopMin, if_neg hxk1]
        rw [hstep, hbase]
        -- min (opsValZ k x) best = best ∨ = opsValZ k x
        rcases le_total (opsValZ k x) best with hle | hle
        · right; exact ⟨x, le_refl _, by omega, by rw [min_eq_left hle]⟩
        · left; rw [min_eq_right hle]
      · -- x < k: recurse to x+1
        have hxk1 : x + 1 ≤ k := by omega
        have hstep : loopMin k best x = loopMin k (min (opsValZ k x) best) (x + 1) :=
          loopMin_step k best x hxk
        have hmeasure : (k - (x + 1) + 1).toNat < n := by
          rw [← hnx]
          have h2 : k - (x + 1) + 1 = (k - x) := by ring
          rw [h2]
          generalize hm : (k - x) = m at *
          have he : (m + 1).toNat = m.toNat + 1 := by
            have h1 : (m + 1).toNat = m.toNat + (1:ℤ).toNat := by
              rw [Int.toNat_add (by omega) (by norm_num)]
            simpa using h1
          rw [he]; omega
        have hx1' : 1 ≤ x + 1 := by omega
        rcases ih _ hmeasure (x + 1) rfl hx1' hxk1 (min (opsValZ k x) best) with hrec | ⟨y, hy⟩
        · -- recursion returns best' = min (opsValZ k x) best
          rw [hstep, hrec]
          rcases le_total (opsValZ k x) best with hle | hle
          · right; exact ⟨x, le_refl _, by omega, by rw [min_eq_left hle]⟩
          · left; rw [min_eq_right hle]
        · -- recursion returns opsValZ k y for some y ∈ [x+1, k]
          right
          obtain ⟨hy1, hy2, hy3⟩ := hy
          exact ⟨y, by omega, hy2, by rw [hstep]; exact hy3⟩
  exact key _ x rfl hx1 hxk best

/-- For a probe `y ≥ 1` and target `k ≥ 1`, the pair `(y, b)` with
    `b = (k+y-1).tdiv y = ⌈k/y⌉` is feasible: `1 ≤ b`, `k ≤ y*b`, and its
    cost `y + b - 2` equals `opsValZ k y`. -/
lemma opsValZ_pair (k y : ℤ) (hk1 : 1 ≤ k) (hy1 : 1 ≤ y) :
    1 ≤ (k + y - 1).tdiv y ∧ k ≤ y * ((k + y - 1).tdiv y) ∧
      y + ((k + y - 1).tdiv y) - 2 = opsValZ k y := by
  set b := (k + y - 1).tdiv y with hb
  have hy0 : 0 < y := hy1
  -- 1 ≤ b : since y ≤ k+y-1, tdiv is monotone, y.tdiv y = 1
  have hb1 : 1 ≤ b := by
    have hle : y ≤ k + y - 1 := by omega
    have hmono : y.tdiv y ≤ (k + y - 1).tdiv y := Int.tdiv_le_tdiv hy0 hle
    rw [Int.tdiv_self (by omega)] at hmono
    omega
  -- k ≤ y * b : ceiling division property
  have hkb : k ≤ y * b := by
    have hlt := Int.lt_mul_tdiv_self_add (x := k + y - 1) (k := y) hy0
    -- (k+y-1) < y * b + y
    nlinarith [hlt]
  refine ⟨hb1, hkb, ?_⟩
  unfold opsValZ
  ring

/-- Ceiling division bound: if `1 ≤ a`, `1 ≤ b` and `k ≤ a*b`, then
    `⌈k/a⌉ = (k+a-1).tdiv a` is at most `b`. -/
lemma tdiv_ceil_le (k a b : ℤ) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : k ≤ a * b) :
    (k + a - 1).tdiv a ≤ b := by
  set q := (k + a - 1).tdiv a with hq
  set r := (k + a - 1).tmod a with hr
  have hdm := Int.tdiv_mul_add_tmod (k + a - 1) a   -- q*a + r = k+a-1
  have hr0 : 0 ≤ r := by
    rw [hr]; exact Int.tmod_nonneg a (by omega)
  have hra : r < a := by
    rw [hr]; exact Int.tmod_lt_of_pos _ (by omega)
  -- q*a + r = k + a - 1, 0 ≤ r < a, k ≤ a*b ; want q ≤ b
  by_contra hcon
  push_neg at hcon   -- b < q, i.e. b + 1 ≤ q
  have hqge : b + 1 ≤ q := by omega
  -- then (b+1)*a ≤ q*a = k+a-1-r ≤ k+a-1, but k ≤ a*b gives contradiction
  have h1 : (b + 1) * a ≤ q * a := by
    apply mul_le_mul_of_nonneg_right hqge (by omega)
  nlinarith [h1, hdm, hr0, hab, ha]

/-- The value returned by `min_operations k` (for `1 ≤ k ≤ 100000`) equals
    `loopMin k.val (k.val - 1) 1`. -/
lemma min_operations_value (k : Aeneas.Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) :
    ∃ v : Aeneas.Std.I64, min_operations k = Result.ok v ∧
      v.val = loopMin k.val (k.val - 1) 1 := by
  have h1 : (1#i64).val = 1 := by rfl
  have hsub : (k - 1#i64) =
      @Aeneas.Std.Result.ok.{0} Aeneas.Std.I64
        (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (k.val - 1)
          (in64 ⟨by omega, by omega⟩)) :=
    Dev.lift_sub k (1#i64) (in64 ⟨by simp; omega, by simp; omega⟩)
  unfold min_operations
  rw [hsub, bind_ok]
  obtain ⟨v, hvEq, hvVal⟩ := loop_value k _ (1#i64) hk1 hk2 (by rw [h1])
  refine ⟨v, ?_, ?_⟩
  · exact hvEq
  · rw [hvVal]
    congr 1
    rw [ofIntCore_val]

/-- Feasibility: the value returned by `min_operations k` is achievable by some
    pair `(a, b)` of positive integers with `k ≤ a*b` and cost `a + b - 2`. -/
lemma min_operations_feasible (k : Aeneas.Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000)
    (r : Aeneas.Std.I64) (hr : min_operations k = Result.ok r) :
    ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ k.val ≤ a * b ∧ a + b - 2 = r.val := by
  obtain ⟨v, hvEq, hvVal⟩ := min_operations_value k hk1 hk2
  rw [hr] at hvEq
  -- hvEq : ok r = ok v, so r = v
  simp only [Result.ok.injEq] at hvEq
  subst hvEq
  have hk1' : (1 : ℤ) ≤ k.val := hk1
  rcases loopMin_mem k.val (k.val - 1) 1 hk1' (le_refl _) hk1 with hbest | ⟨y, hy1, hyk, hyops⟩
  · -- returns best = k.val - 1, pair (1, k.val)
    refine ⟨1, k.val, le_refl _, hk1, by omega, ?_⟩
    rw [hbest] at hvVal
    omega
  · -- returns opsValZ k.val y, pair (y, ⌈k/y⌉)
    obtain ⟨hb1, hkb, hcost⟩ := opsValZ_pair k.val y hk1 hy1
    refine ⟨y, (k.val + y - 1).tdiv y, hy1, hb1, hkb, ?_⟩
    rw [hyops] at hvVal
    omega

/-- Optimality: every feasible pair `(a, b)` for `k` has cost `a + b - 2` at
    least the value returned by `min_operations k`. -/
lemma min_operations_optimal (k : Aeneas.Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000)
    (r : Aeneas.Std.I64) (hr : min_operations k = Result.ok r)
    (a b : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : k.val ≤ a * b) :
    r.val ≤ a + b - 2 := by
  obtain ⟨v, hvEq, hvVal⟩ := min_operations_value k hk1 hk2
  rw [hr] at hvEq
  simp only [Result.ok.injEq] at hvEq
  subst hvEq
  rw [hvVal]
  have hk1' : (1 : ℤ) ≤ k.val := hk1
  have hx1 : (1 : ℤ) ≤ 1 := le_refl _
  have hxk : (1 : ℤ) ≤ k.val := hk1
  rcases le_or_gt a k.val with hak | hak
  · -- a ≤ k: use loopMin_le_opsVal with probe a
    have hle := loopMin_le_opsVal k.val (k.val - 1) 1 hk1' hx1 hxk a ha hak
    -- opsValZ k.val a = (a-1) + ((k+a-1).tdiv a - 1) ≤ (a-1) + (b-1) = a+b-2
    have hceil : (k.val + a - 1).tdiv a ≤ b := tdiv_ceil_le k.val a b hk1 ha hb hab
    have hopseq : opsValZ k.val a = (a - 1) + ((k.val + a - 1).tdiv a - 1) := rfl
    omega
  · -- a > k: use loopMin_le_best, value ≤ k.val - 1 ≤ a+b-2
    have hle := loopMin_le_best k.val (k.val - 1) 1
    omega

end Aegis.MinOperations.Dev

end -- Aegis.MinOperations.Dev.MinOps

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
    have hk1' : 1 ≤ k'.val := by omega
    have hk2' : k'.val ≤ 100000 := by omega
    obtain ⟨a, b, ha1, hb1, hab, hcost⟩ :=
      Aegis.MinOperations.Dev.min_operations_feasible k' hk1' hk2' r' hr'
    obtain ⟨a0, b0, ha0, hb0, hab0, hcost0⟩ :=
      Aegis.MinOperations.Dev.min_operations_feasible k hk1 (by omega) r hr
    constructor
    · -- r.val ≤ r'.val : optimality of r for k on pair (a,b), k.val ≤ a*b
      have hopt := Aegis.MinOperations.Dev.min_operations_optimal k hk1 (by omega) r hr a b ha1 hb1
        (by omega)
      omega
    · -- r'.val ≤ r.val + 1 : optimality of r' for k+1 on pair (a0, b0+1)
      have hopt := Aegis.MinOperations.Dev.min_operations_optimal k' hk1' hk2' r' hr' a0 (b0 + 1)
        ha0 (by omega) (by nlinarith)
      omega

  theorem spec_13_neg :
      ¬ (∀ (k k' : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val < 100000)
        (hsucc : k'.val = k.val + 1) (r r' : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r)
        (hr' : Aegis.MinOperations.min_operations k' = ok r'), r.val ≤ r'.val ∧ r'.val ≤ r.val + 1) := by
    sorry

  end AegisSpec.MinOperations
