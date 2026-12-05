import Aegis.ArrangeCoins.Code.Funs

/-
Proof of `spec_1` (arranging-coins).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.ArrangeCoinsLoop

/-!
# Semantics of `arrange_coins_loop`

We characterize the loop by its one-step unfolding equations, obtained from the
generated equation lemma `arrange_coins_loop.eq_1` together with the fixed-point
unfolding of `Aeneas.Std.loop`.
-/

namespace Aegis.ArrangeCoins

open Aeneas Aeneas.Std Result ControlFlow Error

/-- Triangular number. -/
def T64 (k : Int) : Int := k * (k + 1) / 2

/-- `T64 0 = 0`. -/
theorem T64_zero : T64 0 = 0 := by simp [T64]

/-- The value of `Std.I64.ofInt` is the given nonnegative integer. -/
theorem ofInt_val (v : Int) (hv : 0 ≤ v)
    (h : -9223372036854775808 ≤ v ∧ v ≤ 9223372036854775807) :
    (Std.I64.ofInt v h).val = v := by
  simp only [Aeneas.Std.I64.ofInt, Aeneas.Std.IScalar.ofInt, Aeneas.Std.IScalar.val,
    Aeneas.Std.IScalar.ofIntCore_bv, BitVec.toInt_ofInt, Aeneas.Std.IScalarTy.numBits]
  have hm : ((2 : Nat) ^ 64) = 18446744073709551616 := by norm_num
  rw [hm, Int.bmod_eq_of_le (by omega) (by omega)]

/-- `2 * T64 k = k * (k + 1)` (the product of consecutive integers is even). -/
theorem two_mul_T64 (k : Int) : 2 * T64 k = k * (k + 1) := by
  unfold T64
  have hdvd : (2 : Int) ∣ k * (k + 1) := by
    rcases Int.even_or_odd k with he | ho
    · obtain ⟨c, hc⟩ := he
      exact ⟨c * (k + 1), by rw [hc]; ring⟩
    · obtain ⟨c, hc⟩ := ho
      exact ⟨k * (c + 1), by rw [hc]; ring⟩
  rw [Int.mul_ediv_cancel' hdvd]

/-- Recursion for `T64`. -/
theorem T64_succ (k : Int) : T64 (k + 1) = T64 k + (k + 1) := by
  have h1 := two_mul_T64 (k + 1)
  have h2 := two_mul_T64 k
  have h1' : 2 * T64 (k + 1) = k * k + 3 * k + 2 := by rw [h1]; ring
  have h2' : 2 * T64 k = k * k + k := by rw [h2]; ring
  omega

/-- `T64` is monotone on nonnegative integers. -/
theorem T64_mono {a b : Int} (hab : a ≤ b) (ha : 0 ≤ a) : T64 a ≤ T64 b := by
  -- induction on `n := (b - a).toNat`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  subst hn
  induction n with
  | zero => simp
  | succ m ih =>
    have : a + (m + 1 : ℕ) = (a + (m : ℕ)) + 1 := by push_cast; ring
    rw [this, T64_succ]
    have hstep : (0 : Int) ≤ a + (m : ℕ) := by positivity
    omega

/-- `T64` strictly increases at nonnegative arguments. -/
theorem T64_lt_succ {k : Int} (hk : 0 ≤ k) : T64 k < T64 (k + 1) := by
  rw [T64_succ]
  omega

/-- `T64` is strictly monotone on nonnegative integers. -/
theorem T64_strictMono {a b : Int} (hab : a ≤ b) (ha : 0 ≤ a) : T64 a ≤ T64 b :=
  T64_mono hab ha

/-- Uniqueness of the staircase answer given the two bracketing inequalities. -/
theorem T64_unique {N k r' : Int} (hk : 0 ≤ k) (hr' : 0 ≤ r')
    (h1 : T64 k ≤ N) (h2 : N < T64 (k + 1))
    (h3 : T64 r' ≤ N) (h4 : N < T64 (r' + 1)) : r' = k := by
  rcases lt_trichotomy r' k with hlt | heq | hgt
  · -- r' < k: then r'+1 ≤ k, so T64(r'+1) ≤ T64 k ≤ N, contradicting N < T64(r'+1)
    have hmono : T64 (r' + 1) ≤ T64 k := T64_mono (by omega) (by omega)
    omega
  · exact heq
  · -- r' > k: then k+1 ≤ r', so T64(k+1) ≤ T64 r' ≤ N, contradicting N < T64(k+1)
    have hmono : T64 (k + 1) ≤ T64 r' := T64_mono (by omega) (by omega)
    omega

/-- `bind (pure a) g = g a`. -/
theorem bind_pure_val {α β : Type} [Monad m] [LawfulMonad m] (a : α) (g : α → m β) :
    bind (pure a) g = g a := pure_bind a g

/-- The bounds for a 64-bit scalar. -/
theorem cMin_I64 : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 = -9223372036854775808 := rfl
theorem cMax_I64 : Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 = 9223372036854775807 := rfl

/-- `tryMk v = ok (ofInt v)` whenever `v` is within the 64-bit bounds. -/
theorem tryMk_eq_ok (v : Int)
    (h : -9223372036854775808 ≤ v ∧ v ≤ 9223372036854775807) :
    Aeneas.Std.IScalar.tryMk Std.IScalarTy.I64 v =
      ok (Std.I64.ofInt v (by rw [cMin_I64, cMax_I64]; exact h)) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.Result.ofOption
  simp only [Aeneas.Std.IScalar.check_bounds]
  have hcond : (-2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ v ∧ v < 2 ^ (Std.IScalarTy.I64.numBits - 1)) := by
    rw [show Std.IScalarTy.I64.numBits = 64 from rfl]
    have hmin : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 = -9223372036854775808 := rfl
    have hmax : Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 = 9223372036854775807 := rfl
    omega
  rw [dif_pos (by rw [decide_eq_true_eq]; exact hcond)]

/-- Monadic scalar addition reduces, when the sum is in bounds. -/
theorem add_eq_ok (x y : Std.I64)
    (h : -9223372036854775808 ≤ x.val + y.val ∧ x.val + y.val ≤ 9223372036854775807) :
    (@HAdd.hAdd.{0,0,0} Std.I64 (Std.IScalar Std.IScalarTy.I64)
      (Result (Std.IScalar Std.IScalarTy.I64))
      (@Aeneas.Std.instHAddIScalarResult Std.IScalarTy.I64) x y) =
      ok (Std.I64.ofInt (x.val + y.val) (by rw [cMin_I64, cMax_I64]; exact h)) := by
  show Aeneas.Std.IScalar.add x y = _
  unfold Aeneas.Std.IScalar.add
  exact tryMk_eq_ok (x.val + y.val) h

/-- Monadic scalar subtraction reduces, when the difference is in bounds. -/
theorem sub_eq_ok (x y : Std.I64)
    (h : -9223372036854775808 ≤ x.val - y.val ∧ x.val - y.val ≤ 9223372036854775807) :
    (@HSub.hSub.{0,0,0} Std.I64 (Std.IScalar Std.IScalarTy.I64)
      (Result (Std.IScalar Std.IScalarTy.I64))
      (@Aeneas.Std.instHSubIScalarResult Std.IScalarTy.I64) x y) =
      ok (Std.I64.ofInt (x.val - y.val) (by rw [cMin_I64, cMax_I64]; exact h)) := by
  show Aeneas.Std.IScalar.sub x y = _
  unfold Aeneas.Std.IScalar.sub
  exact tryMk_eq_ok (x.val - y.val) h

/-- `bind (ok a) g = g a`. -/
theorem bind_ok_val {α β : Type} (a : α) (g : α → Result β) :
    Aeneas.Std.bind (ok a) g = g a := by
  simp only [bind_ok]

/-- `ok a = pure a` in the Result monad. -/
theorem ok_eq_pure (a : Std.I64) : (ok a : Result Std.I64) = pure a := by
  rfl

/-- The next-row scalar value. -/
def nextRow (rows : Std.I64) (hmin : -9223372036854775808 ≤ rows.val)
    (hbr : rows.val + 1 ≤ 9223372036854775807) : Std.I64 :=
  Std.I64.ofInt (rows.val + 1) (by
    have hmin' : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 = -9223372036854775808 := rfl
    have hmax : Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 = 9223372036854775807 := rfl
    omega)

@[simp] theorem nextRow_val (rows : Std.I64) (hmin : -9223372036854775808 ≤ rows.val)
    (hbr : rows.val + 1 ≤ 9223372036854775807) :
    (nextRow rows hmin hbr).val = rows.val + 1 := by
  simp [nextRow]

/-- The loop body reduces to the `done` branch when the next row does not fit. -/
theorem body_done (rows remaining : Std.I64)
    (hmin : -9223372036854775808 ≤ rows.val)
    (hbr : rows.val + 1 ≤ 9223372036854775807)
    (h : ¬ (nextRow rows hmin hbr ≤ remaining)) :
    arrange_coins_loop.body rows remaining = ok (done rows) := by
  rw [arrange_coins_loop.body.eq_1]
  have hone : (1#i64 : Std.I64).val = 1 := by rfl
  have hadd := add_eq_ok rows (1#i64) (by
    have hmin' : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 = -9223372036854775808 := rfl
    have hmax : Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 = 9223372036854775807 := rfl
    rw [hone]
    omega)
  rw [hadd, bind_ok_val]
  have h' : ¬ ((Std.I64.ofInt (rows.val + (1#i64).val) (by
      have hmin' : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 = -9223372036854775808 := rfl
      have hmax : Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 = 9223372036854775807 := rfl
      omega) : Std.I64) ≤ remaining) := h
  exact dif_neg h'

/-- The loop body reduces to the `cont` branch when the next row fits. -/
theorem body_cont (rows remaining : Std.I64)
    (hmin : -9223372036854775808 ≤ rows.val)
    (hpos : 0 ≤ rows.val)
    (hbr : rows.val + 1 ≤ 9223372036854775807)
    (hrem : remaining.val ≤ 9223372036854775807)
    (h : nextRow rows hmin hbr ≤ remaining) :
    arrange_coins_loop.body rows remaining =
      Aeneas.Std.bind (remaining - nextRow rows hmin hbr)
        (fun r1 => ok (cont (nextRow rows hmin hbr, r1))) := by
  rw [arrange_coins_loop.body.eq_1]
  have hone : (1#i64 : Std.I64).val = 1 := by rfl
  have hadd := add_eq_ok rows (1#i64) (by
    have hmin' : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 = -9223372036854775808 := rfl
    have hmax : Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 = 9223372036854775807 := rfl
    rw [hone]
    omega)
  rw [hadd, bind_ok_val]
  -- the condition holds; reduce the subtraction
  have hnr : (Std.I64.ofInt (rows.val + (1#i64).val) (by
      have hmin' : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 = -9223372036854775808 := rfl
      have hmax : Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 = 9223372036854775807 := rfl
      omega) : Std.I64) = nextRow rows hmin hbr := by
    unfold nextRow
    congr 1
  have hval : (nextRow rows hmin hbr).val ≤ remaining.val := h
  have hsub := sub_eq_ok remaining (nextRow rows hmin hbr) (by
    have hmin' : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 = -9223372036854775808 := rfl
    have hmax : Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 = 9223372036854775807 := rfl
    rw [nextRow_val] at hval ⊢
    omega)
  rw [hnr, hsub, bind_ok_val]
  exact dif_pos h

/-- Generic one-step unfolding of `Aeneas.Std.loop`. -/
theorem loop_step {α β : Type} (F : α → Result (ControlFlow α β)) (p : α) :
    Aeneas.Std.loop F p =
      (do let r ← F p
          match r with
            | cont x => Aeneas.Std.loop F x
            | done x => ok x) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-- One-step unfolding of the loop. -/
theorem arrange_coins_loop_step (rows remaining : Std.I64) :
    arrange_coins_loop rows remaining =
      (do let r ← arrange_coins_loop.body rows remaining
          match r with
            | cont x => arrange_coins_loop x.1 x.2
            | done x => ok x : Result Std.I64) := by
  rw [arrange_coins_loop.eq_1,
    loop_step (fun x => match x with
      | (rows1, remaining1) => arrange_coins_loop.body rows1 remaining1) (rows, remaining)]
  simp only [arrange_coins_loop.eq_1, Prod.mk.eta]
  congr 1
  funext r
  rcases r with x | x <;> rfl

/-- Loop step yielding `done` when the next row does not fit. -/
theorem arrange_coins_loop_done (rows remaining : Std.I64)
    (hmin : -9223372036854775808 ≤ rows.val)
    (hbr : rows.val + 1 ≤ 9223372036854775807)
    (h : ¬ (nextRow rows hmin hbr ≤ remaining)) :
    arrange_coins_loop rows remaining = ok rows := by
  rw [arrange_coins_loop_step, body_done rows remaining hmin hbr h]
  simp only [bind_ok]

/-- Loop step yielding `cont` when the next row fits. -/
theorem arrange_coins_loop_cont (rows remaining : Std.I64)
    (hmin : -9223372036854775808 ≤ rows.val)
    (hpos : 0 ≤ rows.val)
    (hbr : rows.val + 1 ≤ 9223372036854775807)
    (hrem : remaining.val ≤ 9223372036854775807)
    (h : nextRow rows hmin hbr ≤ remaining) :
    arrange_coins_loop rows remaining =
      arrange_coins_loop (nextRow rows hmin hbr)
        (Std.I64.ofInt (remaining.val - (rows.val + 1)) (by
          have hval : (nextRow rows hmin hbr).val ≤ remaining.val := h
          rw [nextRow_val] at hval
          have hmin' := cMin_I64
          have hmax := cMax_I64
          omega)) := by
  rw [arrange_coins_loop_step, body_cont rows remaining hmin hpos hbr hrem h]
  have hsub := sub_eq_ok remaining (nextRow rows hmin hbr) (by
    have hval : (nextRow rows hmin hbr).val ≤ remaining.val := h
    rw [nextRow_val] at hval ⊢
    have hmin' := cMin_I64
    have hmax := cMax_I64
    omega)
  rw [hsub, bind_ok_val, bind_ok_val]
  have hnr_val : (nextRow rows hmin hbr).val = rows.val + 1 := nextRow_val rows hmin hbr
  have hle : (nextRow rows hmin hbr).val ≤ remaining.val := h
  have hge : (0 : Int) ≤ (nextRow rows hmin hbr).val := by rw [hnr_val]; omega
  have heq : (Std.I64.ofInt (remaining.val - (nextRow rows hmin hbr).val) (by
      have hmin' := cMin_I64
      have hmax := cMax_I64
      omega) : Std.I64) =
      Std.I64.ofInt (remaining.val - (rows.val + 1)) (by
      have hmin' := cMin_I64
      have hmax := cMax_I64
      omega) := by
    simp only [hnr_val]
  exact congrArg (fun z => arrange_coins_loop (nextRow rows hmin hbr) z) heq

/-- Characterization of the loop by strong induction on `remaining.val`. -/
theorem characterize_loop (m : ℕ) :
    ∀ rows remaining : Std.I64, -9223372036854775808 ≤ rows.val → 0 ≤ rows.val →
      rows.val + 1 ≤ 9223372036854775807 →
      0 ≤ remaining.val → remaining.val ≤ 9223372036854775807 →
      rows.val + remaining.val ≤ 9223372036854775807 →
      remaining.val.toNat = m →
      ∃ r : Std.I64, arrange_coins_loop rows remaining = ok r ∧ 0 ≤ r.val ∧
        T64 r.val ≤ T64 rows.val + remaining.val ∧
        T64 rows.val + remaining.val < T64 (r.val + 1) ∧
        ∀ r' : Int, 0 ≤ r' → T64 r' ≤ T64 rows.val + remaining.val →
          T64 rows.val + remaining.val < T64 (r' + 1) → r' = r.val := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro rows remaining hrowsmin hpos hbr hremmin hrem hsum hm
    by_cases hstep : nextRow rows hrowsmin hbr ≤ remaining
    · -- cont case: recurse
      have hval : rows.val + 1 ≤ remaining.val := by
        have h := hstep
        have hv : (nextRow rows hrowsmin hbr).val = rows.val + 1 := nextRow_val rows hrowsmin hbr
        have : (nextRow rows hrowsmin hbr).val ≤ remaining.val := h
        omega
      have hvlo : -9223372036854775808 ≤ remaining.val - (rows.val + 1) := by omega
      have hvhi : remaining.val - (rows.val + 1) ≤ 9223372036854775807 := by omega
      have hvnn : 0 ≤ remaining.val - (rows.val + 1) := by omega
      have hnr_val : (nextRow rows hrowsmin hbr).val = rows.val + 1 := nextRow_val rows hrowsmin hbr
      have hnr_T : T64 (nextRow rows hrowsmin hbr).val = T64 rows.val + (rows.val + 1) := by
        rw [hnr_val, T64_succ]
      have hnewpos : 0 ≤ (nextRow rows hrowsmin hbr).val := by rw [hnr_val]; omega
      have hnewrowsmin : -9223372036854775808 ≤ (nextRow rows hrowsmin hbr).val := by
        rw [hnr_val]; omega
      -- the sum invariant is preserved by the cont step
      have hsum' : (nextRow rows hrowsmin hbr).val +
          (remaining.val - (rows.val + 1)) ≤ 9223372036854775807 := by
        rw [hnr_val]; omega
      -- the next row fits within the bounds, using the sum invariant
      have hbr2 : (nextRow rows hrowsmin hbr).val + 1 ≤ 9223372036854775807 := by
        rw [hnr_val]; omega
      have hm_pos : 1 ≤ m := by
        have h1 : 1 ≤ remaining.val.toNat := by omega
        rw [← hm]; exact h1
      have hm' : (Std.I64.ofInt (remaining.val - (rows.val + 1))
            (show -9223372036854775808 ≤ remaining.val - (rows.val + 1) ∧
              remaining.val - (rows.val + 1) ≤ 9223372036854775807 from ⟨hvlo, hvhi⟩) :
            Std.I64).val.toNat
          = m - (rows.val.toNat + 1) := by rw [ofInt_val _ hvnn]; omega
      have hlt : m - (rows.val.toNat + 1) < m := by omega
      rw [arrange_coins_loop_cont rows remaining hrowsmin hpos hbr hrem hstep]
      obtain ⟨r, hr_eq, hr0, hr_lo, hr_hi, hr_uniq⟩ :=
        ih (m - (rows.val.toNat + 1)) hlt (nextRow rows hrowsmin hbr)
          (Std.I64.ofInt (remaining.val - (rows.val + 1))
            (show -9223372036854775808 ≤ remaining.val - (rows.val + 1) ∧
              remaining.val - (rows.val + 1) ≤ 9223372036854775807 from ⟨hvlo, hvhi⟩))
          hnewrowsmin hnewpos hbr2
          (by rw [ofInt_val _ hvnn]; exact hvnn)
          (by rw [ofInt_val _ hvnn]; exact hvhi)
          (by rw [ofInt_val _ hvnn]; exact hsum') hm'
      have hvval : (Std.I64.ofInt (remaining.val - (rows.val + 1))
            (show -9223372036854775808 ≤ remaining.val - (rows.val + 1) ∧
              remaining.val - (rows.val + 1) ≤ 9223372036854775807 from ⟨hvlo, hvhi⟩) :
            Std.I64).val
          = remaining.val - (rows.val + 1) := ofInt_val _ hvnn _
      refine ⟨r, hr_eq, hr0, ?_, ?_, ?_⟩
      · rw [hvval] at hr_lo; omega
      · rw [hvval] at hr_hi; omega
      · intro r' hr'0 hr'lo hr'hi
        apply hr_uniq r' hr'0
        · rw [hnr_T, hvval]; omega
        · rw [hnr_T, hvval]; omega
    · -- done case: terminate
      rw [arrange_coins_loop_done rows remaining hrowsmin hbr hstep]
      have hnr : ¬ (rows.val + 1 ≤ remaining.val) := by
        intro hc
        apply hstep
        show nextRow rows hrowsmin hbr ≤ remaining
        have hv : (nextRow rows hrowsmin hbr).val = rows.val + 1 := nextRow_val rows hrowsmin hbr
        have : (nextRow rows hrowsmin hbr).val ≤ remaining.val := by omega
        exact this
      refine ⟨rows, rfl, hpos, ?_, ?_, ?_⟩
      · have hmin' := cMin_I64; have hmax' := cMax_I64; omega
      · have hsucc := T64_succ rows.val
        have hmin' := cMin_I64; have hmax' := cMax_I64; omega
      · intro r' hr'0 hr'lo hr'hi
        apply T64_unique hpos hr'0 ?_ ?_ hr'lo hr'hi
        · have hmin' := cMin_I64; have hmax' := cMax_I64; omega
        · have hsucc := T64_succ rows.val
          have hmin' := cMin_I64; have hmax' := cMax_I64; omega

end Aegis.ArrangeCoins

end -- Aegis.ArrangeCoinsLoop

/-!
# Specifications of `Aegis.ArrangeCoins.arrange_coins`

LeetCode problem `arranging-coins`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.ArrangeCoins (arrange_coins)

namespace AegisSpec.ArrangeCoins

def T (k : Int) : Int := k * (k + 1) / 2

def IsTriangular (m : Int) : Prop := ∃ k : Int, 1 ≤ k ∧ m = T k

def succ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) : Std.I64 :=
  Std.I64.ofInt (n.val + 1) (by
    simp [Aeneas.Std.IScalar.cMin, Aeneas.Std.IScalar.cMax, Aeneas.Std.IScalar.rMin,
      Aeneas.Std.IScalar.rMax, Aeneas.Std.I64.rMin, Aeneas.Std.I64.rMax]
    omega)

@[simp]
theorem succ_val (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) :
    (succ n h1 h2).val = n.val + 1 := by
  rw [succ]
  simp only [Aeneas.Std.I64.ofInt, Aeneas.Std.IScalar.ofInt, Aeneas.Std.IScalar.val,
    Aeneas.Std.IScalar.ofIntCore_bv, BitVec.toInt_ofInt, Aeneas.Std.IScalarTy.numBits]
  have hv : n.bv.toInt = (n.val : Int) := Aeneas.Std.IScalar.bv_toInt_eq n
  have h3 : n.bv.toInt + 1 < 2 ^ 63 := by omega
  have h4 : -(2 ^ 63) ≤ n.bv.toInt + 1 := by omega
  exact
    Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds' 64 (n.bv.toInt + 1) (by norm_num)
      (by simpa using h4) (by simpa using h3)

/-- Let T(k) = k(k+1)/2 for integer k >= 0. The function returns a result r and r is the unique integer such that r >= 0, T(r) <= n, and n < T(r+1). Equivalently, r is the number of complete rows in the staircase built with n coins, where row i contains i coins for each complete row i.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_1 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) :
    ∃ r : Std.I64, arrange_coins n = ok r ∧ 0 ≤ r.val ∧ T r.val ≤ n.val ∧
      n.val < T (r.val + 1) ∧
      ∀ r' : Int, 0 ≤ r' → T r' ≤ n.val → n.val < T (r' + 1) → r' = r.val := by
  have hT64 : ∀ k : Int, T k = Aegis.ArrangeCoins.T64 k := fun k => rfl
  have h0val : (0#i64 : Std.I64).val = 0 := by rfl
  have hmain := Aegis.ArrangeCoins.characterize_loop (m := n.val.toNat)
    (0#i64) n
    (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by rfl)
  obtain ⟨r, hr_eq, hr0, hr_lo, hr_hi, hr_uniq⟩ := hmain
  rw [h0val, Aegis.ArrangeCoins.T64_zero, zero_add] at hr_lo hr_hi
  refine ⟨r, ?_, hr0, ?_, ?_, ?_⟩
  · show arrange_coins n = ok r
    exact hr_eq
  · rw [hT64]; exact hr_lo
  · rw [hT64]; exact hr_hi
  · intro r' hr'0 hr'lo hr'hi
    apply hr_uniq r' hr'0
    · rw [hT64] at hr'lo; rw [h0val, Aegis.ArrangeCoins.T64_zero, zero_add]; exact hr'lo
    · rw [hT64] at hr'hi; rw [h0val, Aegis.ArrangeCoins.T64_zero, zero_add]; exact hr'hi

theorem spec_1_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647), ∃ r : Std.I64, arrange_coins n = ok r ∧ 0 ≤ r.val ∧ T r.val ≤ n.val ∧
      n.val < T (r.val + 1) ∧
      ∀ r' : Int, 0 ≤ r' → T r' ≤ n.val → n.val < T (r' + 1) → r' = r.val) := by
  sorry

/-- For every such n, the function returns some result r; it does not fail, panic, or overflow.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_2 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) :
    ∃ r : Std.I64, arrange_coins n = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647), ∃ r : Std.I64, arrange_coins n = ok r) := by
  sorry

/-- Whenever the function returns a result r, we have 1 <= r.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_3 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    1 ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r), 1 ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, we have r <= n.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_4 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    r.val ≤ n.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r), r.val ≤ n.val) := by
  sorry

/-- Whenever the function returns a result r, we have r <= 65535.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_5 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    r.val ≤ 65535 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r), r.val ≤ 65535) := by
  sorry

/-- The function returns the result r = 1.
  Preconditions: n = 1. -/
theorem spec_6 (n : Std.I64) (h : n.val = 1) :
    ∃ r : Std.I64, arrange_coins n = ok r ∧ r.val = 1 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (n : Std.I64) (h : n.val = 1), ∃ r : Std.I64, arrange_coins n = ok r ∧ r.val = 1) := by
  sorry

/-- The function returns the result r = 65535.
  Preconditions: n = 2147483647. -/
theorem spec_7 (n : Std.I64) (h : n.val = 2147483647) :
    ∃ r : Std.I64, arrange_coins n = ok r ∧ r.val = 65535 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (n : Std.I64) (h : n.val = 2147483647), ∃ r : Std.I64, arrange_coins n = ok r ∧ r.val = 65535) := by
  sorry

/-- Let T(k) = k(k+1)/2. For every integer k with 2 <= k <= 65535, if n = T(k), then whenever the function returns a result r, we have r = k.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_8 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    r.val = k := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k) (r : Std.I64)
    (hr : arrange_coins n = ok r), r.val = k) := by
  sorry

/-- Let T(k) = k(k+1)/2. For every integer k with 2 <= k <= 65535, if n = T(k) - 1, then whenever the function returns a result r, we have r = k - 1.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_9 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k - 1) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    r.val = k - 1 := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k - 1) (r : Std.I64)
    (hr : arrange_coins n = ok r), r.val = k - 1) := by
  sorry

/-- Let T(k) = k(k+1)/2. For every integer k with 2 <= k <= 65535, if n = T(k) + 1, then whenever the function returns a result r, we have r = k.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_10 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k + 1) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    r.val = k := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (k : Int)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 65535) (hn : n.val = T k + 1) (r : Std.I64)
    (hr : arrange_coins n = ok r), r.val = k) := by
  sorry

/-- Let T(k) = k(k+1)/2. Whenever the function returns a result r, let m = n - T(r). Then 0 <= m <= r; m is exactly the number of coins left after r complete rows, and these m coins form the next incomplete row if m > 0, or no incomplete row exists if m = 0.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_11 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) :
    0 ≤ n.val - T r.val ∧ n.val - T r.val ≤ r.val := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r), 0 ≤ n.val - T r.val ∧ n.val - T r.val ≤ r.val) := by
  sorry

/-- Whenever arrange_coins(n1) returns r1 and arrange_coins(n2) returns r2, we have r1 <= r2.
  Preconditions: n1 and n2 are integers with 1 <= n1 <= n2 <= 2147483647. -/
theorem spec_12 (n1 n2 : Std.I64) (h1 : 1 ≤ n1.val) (h12 : n1.val ≤ n2.val)
    (h2 : n2.val ≤ 2147483647) (r1 r2 : Std.I64) (hr1 : arrange_coins n1 = ok r1)
    (hr2 : arrange_coins n2 = ok r2) :
    r1.val ≤ r2.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (n1 n2 : Std.I64) (h1 : 1 ≤ n1.val) (h12 : n1.val ≤ n2.val)
    (h2 : n2.val ≤ 2147483647) (r1 r2 : Std.I64) (hr1 : arrange_coins n1 = ok r1)
    (hr2 : arrange_coins n2 = ok r2), r1.val ≤ r2.val) := by
  sorry

/-- Whenever arrange_coins(n) returns r and arrange_coins(n+1) returns s, the difference s - r is either 0 or 1.
  Preconditions: The value of n is an integer with 1 <= n < 2147483647. -/
theorem spec_13 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) (r s : Std.I64)
    (hr : arrange_coins n = ok r) (hs : arrange_coins (succ n h1 h2) = ok s) :
    s.val - r.val = 0 ∨ s.val - r.val = 1 := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) (r s : Std.I64)
    (hr : arrange_coins n = ok r) (hs : arrange_coins (succ n h1 h2) = ok s), s.val - r.val = 0 ∨ s.val - r.val = 1) := by
  sorry

/-- Let T(k) = k(k+1)/2. Whenever arrange_coins(n) returns r and arrange_coins(n+1) returns s, we have s = r + 1 if and only if n + 1 = T(k) for some integer k >= 1; otherwise s = r.
  Preconditions: The value of n is an integer with 1 <= n < 2147483647. -/
theorem spec_14 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) (r s : Std.I64)
    (hr : arrange_coins n = ok r) (hs : arrange_coins (succ n h1 h2) = ok s) :
    (s.val = r.val + 1 ↔ IsTriangular (n.val + 1)) ∧
      (¬ IsTriangular (n.val + 1) → s.val = r.val) := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val < 2147483647) (r s : Std.I64)
    (hr : arrange_coins n = ok r) (hs : arrange_coins (succ n h1 h2) = ok s), (s.val = r.val + 1 ↔ IsTriangular (n.val + 1)) ∧
      (¬ IsTriangular (n.val + 1) → s.val = r.val)) := by
  sorry

/-- Let T(k) = k(k+1)/2. Whenever the function returns a result r, for every integer k with r < k <= 65536, we have T(k) > n.
  Preconditions: The value of n is an integer with 1 <= n <= 2147483647. -/
theorem spec_15 (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) (k : Int) (hk1 : r.val < k) (hk2 : k ≤ 65536) :
    T k > n.val := by
  sorry

theorem spec_15_neg :
    ¬ (∀ (n : Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2147483647) (r : Std.I64)
    (hr : arrange_coins n = ok r) (k : Int) (hk1 : r.val < k) (hk2 : k ≤ 65536), T k > n.val) := by
  sorry

end AegisSpec.ArrangeCoins
