import Aegis.TotalMoney.Code.Funs

/-
Proof of `spec_6` (calculate-money-in-leetcode-bank).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.TotalMoneyValue

/-!
# Value lemmas for `total_money`

These characterize the integer values of the monadic IScalar arithmetic
operations used in `total_money_loop`, and the value of the loop as a whole.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.TotalMoney

namespace Aegis.TotalMoney.Value

/-- Value of `ofIntCore` on nonnegative inputs below `2^63`. -/
theorem ofIntCore_val (x : ℤ) (h1 : (0:ℤ) ≤ x) (h2 : x < 2^(63)) :
    (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) x
      ⟨by simp; omega, by simp; omega⟩).val = x := by
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val Aeneas.Std.IScalar.bv
    BitVec.toInt
  show (if 2 * (x % 2 ^ IScalarTy.I64.numBits).toNat < 2 ^ IScalarTy.I64.numBits
    then ((x % 2 ^ IScalarTy.I64.numBits).toNat : ℤ)
    else ((x % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) - 2 ^ IScalarTy.I64.numBits) = x
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  have hxmod : x % 2 ^ IScalarTy.I64.numBits = x := by
    rw [hnum]; exact Int.emod_eq_of_lt (by positivity) (by omega)
  have hxnat : x.toNat = x := Int.toNat_of_nonneg h1
  have hproj : ((x % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) = x := by
    rw [hxmod, hxnat]
  have hlt : (x % 2 ^ IScalarTy.I64.numBits).toNat < 2 ^ 63 := by
    have hbound : ((x % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) < (2 ^ 63 : ℤ) := by
      rw [hproj]; exact h2
    exact_mod_cast hbound
  have hboundnat : 2 * (x % 2 ^ IScalarTy.I64.numBits).toNat < 2 ^ IScalarTy.I64.numBits := by
    rw [hnum]; omega
  rw [if_pos hboundnat]
  exact hproj

/-- `tryMk` yields `ok` when the value is in the I64 range. -/
theorem tryMk_ok (v : ℤ) (h1 : -2^63 ≤ v) (h2 : v < 2^63) :
    Aeneas.Std.IScalar.tryMk (ty := IScalarTy.I64) v =
      ok (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) v ⟨h1, h2⟩) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.Result.ofOption
  have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 v = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [show IScalarTy.I64.numBits = 64 from rfl]
    norm_num
    constructor <;> [exact h1; exact h2]
  simp only [hb, dif_pos]

/-- Value of the monadic addition. -/
theorem add_val (x y : Std.I64) (hx : 0 ≤ x.val) (hy : 0 ≤ y.val)
    (hxy : x.val + y.val < 2^63) :
    ∃ r : Std.I64, x + y = ok r ∧ r.val = x.val + y.val := by
  have heq : x + y = Aeneas.Std.IScalar.add x y := rfl
  rw [heq]
  unfold Aeneas.Std.IScalar.add
  rw [tryMk_ok (x.val + y.val) (by omega) hxy]
  exact ⟨_, rfl, ofIntCore_val (x.val + y.val) (by omega) hxy⟩

/-- Value of the monadic division by `7`. -/
theorem div_val (a : Std.I64) (ha : 0 ≤ a.val) (ha2 : a.val < 2^63) :
    ∃ r : Std.I64, a / 7#i64 = ok r ∧ r.val = a.val / 7 := by
  have heq : a / 7#i64 = Aeneas.Std.IScalar.div a (7#i64) := rfl
  rw [heq]
  unfold Aeneas.Std.IScalar.div
  have hy0 : (((7#i64 : Std.I64)).val : ℤ) = 7 := rfl
  simp only [hy0]
  have h7 : decide ((7:ℤ) = (-1)) = false := by decide
  rw [if_pos (by decide : ((7:ℤ) != 0) = true), if_pos (by
    rw [h7, Bool.and_false]; decide)]
  refine ⟨⟨a.bv.sdiv (7#i64).bv⟩, rfl, ?_⟩
  show (a.bv.sdiv (7#i64).bv).toInt = a.val / 7
  rw [BitVec.toInt_sdiv]
  -- goal: (a.toInt.tdiv (7#i64).bv.toInt).bmod (2^64) = a.val/7
  have h7 : ((7#i64 : Std.I64).bv).toInt = 7 := by rfl
  rw [h7]
  show (a.val.tdiv 7).bmod (2^64) = a.val / 7
  rw [Int.tdiv_eq_ediv, if_pos (Or.inl ha), add_zero]
  apply Int.bmod_eq_of_le_mul_two (y := 2^64)
  · omega
  · have hle : a.val / 7 ≤ a.val := by omega
    have h64 : (2:ℤ)^64 = 18446744073709551616 := by norm_num
    have h2 : (2:ℤ) * (a.val / 7) < 2 ^ 64 := by omega
    push_cast at h2 ⊢
    omega

/-- Value of the monadic remainder by `7`. -/
theorem mod_val (a : Std.I64) (ha : 0 ≤ a.val) :
    ∃ r : Std.I64, a % 7#i64 = ok r ∧ r.val = a.val % 7 := by
  have heq : a % 7#i64 = Aeneas.Std.IScalar.rem a (7#i64) := rfl
  rw [heq]
  unfold Aeneas.Std.IScalar.rem
  have hy0 : (((7#i64 : Std.I64)).val : ℤ) = 7 := rfl
  simp only [hy0]
  rw [if_pos (by decide : ((7:ℤ) != 0) = true)]
  refine ⟨⟨a.bv.srem (7#i64).bv⟩, rfl, ?_⟩
  show (a.bv.srem (7#i64).bv).toInt = a.val % 7
  rw [BitVec.toInt_srem]
  have h7 : ((7#i64 : Std.I64).bv).toInt = 7 := by rfl
  rw [h7]
  show (a.val.tmod 7) = a.val % 7
  rw [Int.tmod_eq_emod, if_pos (Or.inl ha)]; simp

/-- Value of the loop body when `day < n`. -/
theorem body_val (n total day : Std.I64) (h : day < n)
    (hd : 0 ≤ day.val) (hd2 : day.val + 1 < 2^63)
    (ht : 0 ≤ total.val) (ht2 : total.val + day.val / 7 + day.val % 7 + 1 < 2^63) :
    ∃ t1 d1 : Std.I64,
      Aegis.TotalMoney.total_money_loop.body n total day =
        ok (cont (t1, d1)) ∧
        t1.val = total.val + day.val / 7 + day.val % 7 + 1 ∧
        d1.val = day.val + 1 := by
  unfold Aegis.TotalMoney.total_money_loop.body
  rw [if_pos h]
  obtain ⟨r7, hr7, hr7v⟩ := div_val day hd (by omega)
  obtain ⟨rm, hrm, hrmv⟩ := mod_val day hd
  rw [hr7, hrm]
  have h1 : (1#i64 : Std.I64).val = 1 := rfl
  -- r7.val = day.val/7 ≥ 0, rm.val = day.val%7 ≥ 0
  have hr7nn : (0:ℤ) ≤ r7.val := by rw [hr7v]; omega
  have hrmnn : (0:ℤ) ≤ rm.val := by rw [hrmv]; omega
  -- i ← total + r7
  obtain ⟨i, hi, hiv⟩ := add_val total r7 ht hr7nn (by omega)
  have hiv' : i.val = total.val + day.val / 7 := by omega
  have hin : (0:ℤ) ≤ i.val := by omega
  -- i1 ← i + rm
  obtain ⟨i1, hi1, hi1v⟩ := add_val i rm hin hrmnn (by omega)
  have hi1v' : i1.val = total.val + day.val / 7 + day.val % 7 := by omega
  have hi1n : (0:ℤ) ≤ i1.val := by omega
  -- total1 ← i1 + 1
  have hb1 : i1.val + (1#i64 : Std.I64).val < 2^63 := by
    rw [h1, hi1v']; omega
  obtain ⟨t1, ht1, ht1v⟩ := add_val i1 (1#i64) hi1n (by norm_num) hb1
  -- day1 ← day + 1
  obtain ⟨d1, hd1, hd1v⟩ := add_val day (1#i64) hd (by norm_num) (by rw [h1]; omega)
  refine ⟨t1, d1, ?_, ?_, ?_⟩
  · -- reduce the do block
    simp only [Aeneas.Std.bind_ok, hi, hi1, ht1, hd1]
  · rw [ht1v, hi1v']; omega
  · rw [hd1v, h1]

/-- The per-day contribution. -/
def contrib (d : ℤ) : ℤ := d / 7 + d % 7 + 1

theorem contrib_nonneg (d : ℤ) (hd : 0 ≤ d) : 0 ≤ contrib d := by
  unfold contrib
  have h1 : 0 ≤ d / 7 := Int.ediv_nonneg hd (by norm_num)
  have h2 : 0 ≤ d % 7 := Int.emod_nonneg d (by norm_num)
  omega

/-- Value of the loop, computed as the initial total plus the sum of daily
contributions over the days `[day, n)`.  Proved by well-founded recursion on
the number of remaining days, carrying the invariant that the result value is
below `2^63`. -/
theorem loop_val_aux (n : Std.I64) (hub : n.val < 2^63) :
    ∀ (k : ℕ) (total day : Std.I64),
      (0 ≤ total.val) → (0 ≤ day.val) → (day.val ≤ n.val) →
      (n.val - day.val).toNat = k →
      (total.val + ∑ d ∈ Finset.Ico day.val.toNat n.val.toNat, contrib (d : ℤ) < 2^63) →
      ∃ r : Std.I64,
        Aegis.TotalMoney.total_money_loop n total day = ok r ∧
          r.val = total.val + ∑ d ∈ Finset.Ico day.val.toNat n.val.toNat, contrib (d : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro total day htn hdn hdnbn hk hbound
    by_cases hlt : day.val < n.val
    · -- step case
      have hd2 : day.val + 1 < 2^63 := by omega
      -- contrib(day.val) ≤ sum, since day.val.toNat is in the interval
      have hmem : day.val.toNat ∈ Finset.Ico day.val.toNat n.val.toNat := by
        rw [Finset.mem_Ico]; omega
      have hnn : ∀ d ∈ Finset.Ico day.val.toNat n.val.toNat, (0:ℤ) ≤ contrib (d : ℤ) := by
        intro d _
        -- d ranges over ℕ; need 0 ≤ (d:ℤ)
        exact contrib_nonneg (d : ℤ) (by positivity)
      have hle : contrib (day.val.toNat : ℤ) ≤
          ∑ d ∈ Finset.Ico day.val.toNat n.val.toNat, contrib (d : ℤ) :=
        Finset.single_le_sum hnn hmem
      have htnn : ((day.val.toNat : ℤ)) = day.val := Int.toNat_of_nonneg hdn
      have hcontrib_eq : contrib (day.val.toNat : ℤ) =
          day.val / 7 + day.val % 7 + 1 := by
        unfold contrib
        rw [htnn]
      have ht2 : total.val + day.val / 7 + day.val % 7 + 1 < 2^63 := by
        have := hbound
        rw [hcontrib_eq] at hle
        omega
      obtain ⟨t1, d1, hbody, ht1v, hd1v⟩ :=
        body_val n total day hlt hdn hd2 htn ht2
      -- unfold the loop one step
      have hstep : total_money_loop n total day =
          total_money_loop n t1 d1 := by
        conv_lhs =>
          rw [show total_money_loop n total day =
            Aeneas.Std.loop (fun (total1, day1) => total_money_loop.body n total1 day1)
              (total, day) from rfl]
          unfold Aeneas.Std.loop
          simp only []
          rw [hbody]
          simp only [Aeneas.Std.bind_ok]
        rfl
      -- new measure
      have hk' : (n.val - d1.val).toNat < k := by
        rw [← hk, hd1v]; omega
      have htn1 : (0:ℤ) ≤ t1.val := by rw [ht1v]; omega
      have hdn1 : (0:ℤ) ≤ d1.val := by rw [hd1v]; omega
      have hdnbn1 : d1.val ≤ n.val := by rw [hd1v]; omega
      -- the sum splits: remove bottom term day.val.toNat
      have hmlt : day.val.toNat < n.val.toNat := by omega
      have hsplit : ∑ d ∈ Finset.Ico day.val.toNat n.val.toNat, contrib (d : ℤ) =
          contrib (day.val.toNat : ℤ) +
          ∑ d ∈ Finset.Ico (day.val.toNat + 1) n.val.toNat, contrib (d : ℤ) := by
        have := Finset.sum_Ico_sub_bot (fun d => contrib (d : ℤ)) hmlt
        omega
      have hidx : (d1.val).toNat = day.val.toNat + 1 := by
        rw [hd1v]; omega
      have hbound1 : t1.val +
          ∑ d ∈ Finset.Ico d1.val.toNat n.val.toNat, contrib (d : ℤ) < 2^63 := by
        rw [hidx]
        omega
      obtain ⟨r, hr, hrval⟩ := ih (n.val - d1.val).toNat hk' t1 d1 htn1 hdn1 hdnbn1 rfl hbound1
      refine ⟨r, ?_, ?_⟩
      · rw [hstep, hr]
      · rw [hrval, hidx, hsplit, ht1v, hcontrib_eq]
        ring
    · -- base case: day.val ≥ n.val, so Ico empty
      have hge : n.val ≤ day.val := by omega
      have heq : total_money_loop n total day = ok total := by
        show Aegis.TotalMoney.total_money_loop n total day = ok total
        unfold Aegis.TotalMoney.total_money_loop Aeneas.Std.loop
        have hif : ¬ (day < n) := by
          intro hlt
          have : day.val < n.val := hlt
          omega
        simp only []
        unfold Aegis.TotalMoney.total_money_loop.body
        rw [if_neg hif]
        simp only [Aeneas.Std.bind_ok]
      have hempty : Finset.Ico day.val.toNat n.val.toNat = ∅ := by
        rw [Finset.Ico_eq_empty]; omega
      refine ⟨total, heq, ?_⟩
      rw [hempty, Finset.sum_empty, add_zero]

/-- Each contribution is at least `1` for nonnegative days. -/
theorem contrib_ge_one (d : ℤ) (hd : 0 ≤ d) : 1 ≤ contrib d := by
  unfold contrib
  have h1 : 0 ≤ d / 7 := Int.ediv_nonneg hd (by norm_num)
  have h2 : 0 ≤ d % 7 := Int.emod_nonneg d (by norm_num)
  omega

/-- Bound on the total contribution sum when the days are below `1000`. -/
theorem sum_contrib_lt (n : Std.I64) (hn : 0 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∑ d ∈ Finset.Ico (0:ℤ).toNat n.val.toNat, contrib (d : ℤ) < 2^63 := by
  have hbound : ∀ d ∈ Finset.Ico (0:ℤ).toNat n.val.toNat,
      contrib (d : ℤ) ≤ 149 := by
    intro d hd
    rw [Finset.mem_Ico] at hd
    -- d : ℕ, with (d:ℤ) < n.val ≤ 1000
    have hdlt : (d : ℤ) < 1000 := by
      have : (d : ℤ) ≤ n.val := by omega
      omega
    unfold contrib
    have h1 : (d : ℤ) / 7 ≤ 142 := by omega
    have h2 : (d : ℤ) % 7 ≤ 6 := by omega
    omega
  calc ∑ d ∈ Finset.Ico (0:ℤ).toNat n.val.toNat, contrib (d : ℤ)
      ≤ ∑ _d ∈ Finset.Ico (0:ℤ).toNat n.val.toNat, (149 : ℤ) :=
        Finset.sum_le_sum hbound
    _ = (Finset.Ico (0:ℤ).toNat n.val.toNat).card * 149 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ < 2^63 := by
        rw [Nat.card_Ico]
        have hle : n.val.toNat ≤ 1000 := by omega
        have : (n.val.toNat - 0) * 149 ≤ 1000 * 149 := by
          apply Nat.mul_le_mul_right
          omega
        have h1001 : ((n.val.toNat - 0 : ℕ) : ℤ) * 149 < 2^63 := by
          have : ((n.val.toNat - 0 : ℕ) : ℤ) ≤ 1000 := by omega
          push_cast
          nlinarith [this]
        exact_mod_cast h1001

/-- Closed-form value of `total_money n` as a sum of daily contributions. -/
theorem total_money_val (n : Std.I64) (hn : 0 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Std.I64, Aegis.TotalMoney.total_money n = ok r ∧
      r.val = ∑ d ∈ Finset.Ico (0:ℤ).toNat n.val.toNat, contrib (d : ℤ) := by
  have hzero : ((0#i64 : Std.I64)).val = 0 := rfl
  have hbound : ((0#i64 : Std.I64)).val +
      ∑ d ∈ Finset.Ico ((0#i64 : Std.I64)).val.toNat n.val.toNat, contrib (d : ℤ) < 2^63 := by
    rw [hzero, zero_add]
    exact sum_contrib_lt n hn hn2
  have := loop_val_aux n (by omega) ((n.val).toNat) 0#i64 0#i64
    (by rw [hzero]) (by rw [hzero]) (by rw [hzero]; exact hn)
    (by simp [hzero]) hbound
  obtain ⟨r, hr, rval⟩ := this
  refine ⟨r, ?_, ?_⟩
  · show Aegis.TotalMoney.total_money n = _
    unfold Aegis.TotalMoney.total_money
    exact hr
  · rw [hzero] at rval
    rw [zero_add] at rval
    exact rval

end Aegis.TotalMoney.Value

end -- Aegis.TotalMoneyValue

/-!
# Specifications of `Aegis.TotalMoney.total_money`

LeetCode problem `calculate-money-in-leetcode-bank`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.TotalMoney

def i64OfInt (x : ℤ) : Aeneas.Std.I64 := ⟨BitVec.ofInt 64 x⟩

/-- The function returns a result r and r = Σ_{d=1}^{n} ( ((d-1) / 7) + 1 + ((d-1) mod 7) ), where / is integer division (floor) and mod is the remainder, so 0 <= (d-1) mod 7 < 7.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_1 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧
      r.val = ∑ d ∈ Finset.Icc (1 : ℕ) n.val.toNat,
        (((d : ℤ) - 1) / 7 + 1 + ((d : ℤ) - 1) % 7) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧
      r.val = ∑ d ∈ Finset.Icc (1 : ℕ) n.val.toNat,
        (((d : ℤ) - 1) / 7 + 1 + ((d : ℤ) - 1) % 7)) := by
  sorry

/-- Let q = n / 7 and rem = n mod 7, where / is integer division (floor) and mod is the remainder (0 <= rem < 7). The function returns a result r and r = 7*q*(q+1)/2 + 21*q + rem*(q+1) + rem*(rem-1)/2. The divisions by 2 are exact.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_2 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧
      r.val = (let q := n.val / 7
               let rem := n.val % 7
               7 * q * (q + 1) / 2 + 21 * q + rem * (q + 1) + rem * (rem - 1) / 2) := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧
      r.val = (let q := n.val / 7
               let rem := n.val % 7
               7 * q * (q + 1) / 2 + 21 * q + rem * (q + 1) + rem * (rem - 1) / 2)) := by
  sorry

/-- The function returns a result r and r >= n.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_3 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧ n.val ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧ n.val ≤ r.val) := by
  sorry

/-- The function returns a result r and r <= 74926.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_4 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧ r.val ≤ 74926 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r ∧ r.val ≤ 74926) := by
  sorry

/-- Let r_n be the result returned by total_money(n) and r_{n-1} be the result returned by total_money(n-1). Then r_n - r_{n-1} = ((n-1) / 7) + 1 + ((n-1) mod 7), with / and mod as integer division and remainder.
  Preconditions: 2 <= n <= 1000. -/
theorem spec_5 (n : Aeneas.Std.I64) (hn1 : 2 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ rn rprev : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money n = ok rn ∧
      Aegis.TotalMoney.total_money (i64OfInt (n.val - 1)) = ok rprev ∧
      rn.val - rprev.val = (n.val - 1) / 7 + 1 + (n.val - 1) % 7 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 2 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ rn rprev : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money n = ok rn ∧
      Aegis.TotalMoney.total_money (i64OfInt (n.val - 1)) = ok rprev ∧
      rn.val - rprev.val = (n.val - 1) / 7 + 1 + (n.val - 1) % 7) := by
  sorry

/-- Let r_n = total_money(n) and r_m = total_money(m). Then r_m > r_n.
  Preconditions: 1 <= n < m <= 1000. -/
theorem spec_6 (n m : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hnm : n.val < m.val)
    (hm : m.val ≤ 1000) :
    ∃ rn rm : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money n = ok rn ∧
      Aegis.TotalMoney.total_money m = ok rm ∧
      rn.val < rm.val := by
  have hn0 : 0 ≤ n.val := by omega
  have hn2 : n.val ≤ 1000 := by omega
  have hm0 : 0 ≤ m.val := by omega
  have hm2 : m.val ≤ 1000 := hm
  obtain ⟨rn, hrn, hrnv⟩ :=
    Aegis.TotalMoney.Value.total_money_val n hn0 hn2
  obtain ⟨rm, hrm, hrmv⟩ :=
    Aegis.TotalMoney.Value.total_money_val m hm0 hm2
  refine ⟨rn, rm, hrn, hrm, ?_⟩
  -- value of m = value of n + sum over [n, m)
  have hsplit :
      (∑ d ∈ Finset.Ico (0:ℤ).toNat m.val.toNat, Aegis.TotalMoney.Value.contrib (d : ℤ)) =
      (∑ d ∈ Finset.Ico (0:ℤ).toNat n.val.toNat, Aegis.TotalMoney.Value.contrib (d : ℤ)) +
      (∑ d ∈ Finset.Ico n.val.toNat m.val.toNat, Aegis.TotalMoney.Value.contrib (d : ℤ)) := by
    exact (Finset.sum_Ico_consecutive (fun d => Aegis.TotalMoney.Value.contrib (d : ℤ))
      (by omega) (by omega)).symm
  -- the middle sum is positive
  have hpos : 0 < ∑ d ∈ Finset.Ico n.val.toNat m.val.toNat,
      Aegis.TotalMoney.Value.contrib (d : ℤ) := by
    have hcard : 0 < (Finset.Ico n.val.toNat m.val.toNat).card := by
      rw [Nat.card_Ico]; omega
    have hge : ∀ d ∈ Finset.Ico n.val.toNat m.val.toNat,
        (1:ℤ) ≤ Aegis.TotalMoney.Value.contrib (d : ℤ) := by
      intro d hd
      rw [Finset.mem_Ico] at hd
      exact Aegis.TotalMoney.Value.contrib_ge_one (d : ℤ) (by positivity)
    have hle : (Finset.Ico n.val.toNat m.val.toNat).card ≤
        ∑ d ∈ Finset.Ico n.val.toNat m.val.toNat, Aegis.TotalMoney.Value.contrib (d : ℤ) := by
      calc (Finset.Ico n.val.toNat m.val.toNat).card
          = ∑ _d ∈ Finset.Ico n.val.toNat m.val.toNat, (1:ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum hge
    have : (0:ℤ) < ((Finset.Ico n.val.toNat m.val.toNat).card : ℤ) := by exact_mod_cast hcard
    omega
  rw [hrnv, hrmv, hsplit]
  omega

theorem spec_6_neg :
    ¬ (∀ (n m : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hnm : n.val < m.val)
    (hm : m.val ≤ 1000), ∃ rn rm : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money n = ok rn ∧
      Aegis.TotalMoney.total_money m = ok rm ∧
      rn.val < rm.val) := by
  sorry

/-- Let r = total_money(7*k) and r' = total_money(7*(k-1)). Then r - r' = 7*k + 21.
  Preconditions: 2 <= k and 7*k <= 1000. -/
theorem spec_7 (k : ℤ) (hk1 : 2 ≤ k) (hk2 : 7 * k ≤ 1000) :
    ∃ r r' : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money (i64OfInt (7 * k)) = ok r ∧
      Aegis.TotalMoney.total_money (i64OfInt (7 * (k - 1))) = ok r' ∧
      r.val - r'.val = 7 * k + 21 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (k : ℤ) (hk1 : 2 ≤ k) (hk2 : 7 * k ≤ 1000), ∃ r r' : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money (i64OfInt (7 * k)) = ok r ∧
      Aegis.TotalMoney.total_money (i64OfInt (7 * (k - 1))) = ok r' ∧
      r.val - r'.val = 7 * k + 21) := by
  sorry

/-- Let r = total_money(n+7) and r' = total_money(n). Then r - r' = 7*(n/7) + 28 + (n mod 7), where / is integer division and mod is remainder.
  Preconditions: 1 <= n and n+7 <= 1000. -/
theorem spec_8 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn7 : n.val + 7 ≤ 1000) :
    ∃ r r' : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money (i64OfInt (n.val + 7)) = ok r ∧
      Aegis.TotalMoney.total_money n = ok r' ∧
      r.val - r'.val = 7 * (n.val / 7) + 28 + n.val % 7 := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn7 : n.val + 7 ≤ 1000), ∃ r r' : Aeneas.Std.I64,
      Aegis.TotalMoney.total_money (i64OfInt (n.val + 7)) = ok r ∧
      Aegis.TotalMoney.total_money n = ok r' ∧
      r.val - r'.val = 7 * (n.val / 7) + 28 + n.val % 7) := by
  sorry

/-- The function returns a result (it does not fail).
  Preconditions: 1 <= n <= 1000. -/
theorem spec_9 (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn1 : 1 ≤ n.val) (hn2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.TotalMoney.total_money n = ok r) := by
  sorry

end AegisSpec.TotalMoney
