import Aegis.TotalMoney.Code.Funs

/-
Proof of `spec_4` (calculate-money-in-leetcode-bank).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.TotalMoneyEval

open Aeneas Aeneas.Std Result Error

namespace Aegis.TotalMoney

/-- The per-day gain function on natural days. -/
def Gn (d : ℕ) : ℤ := (d : ℤ).tdiv 7 + (d : ℤ).tmod 7 + 1

theorem Gn_nonneg (d : ℕ) : 0 ≤ Gn d := by
  unfold Gn
  have h1 := Int.tdiv_nonneg (a := (d : ℤ)) (b := 7) (by positivity) (by norm_num)
  have h2 := Int.tmod_nonneg (b := 7) (a := (d : ℤ)) (by positivity)
  omega

set_option maxRecDepth 100000 in
theorem sum_range_Gn_eq_1000 : (Finset.range 1000).sum Gn = 74926 := by decide

theorem sum_range_Gn_le (m : ℕ) (hm : m ≤ 1000) :
    (Finset.range m).sum Gn ≤ 74926 := by
  rw [← sum_range_Gn_eq_1000]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono hm
  · intro i _ _; exact Gn_nonneg i

theorem div_ok (x y : Std.I64) (hy0 : y.bv.toInt ≠ 0) (hy7 : y.bv.toInt ≠ -1) :
    (x / y : Result Std.I64) = ok (IScalar.mk (ty := IScalarTy.I64) (x.bv.sdiv y.bv)) := by
  show Aeneas.Std.IScalar.div x y = ok (IScalar.mk (ty := IScalarTy.I64) (x.bv.sdiv y.bv))
  unfold Aeneas.Std.IScalar.div
  have hc : ¬(decide ((x : ℤ) = IScalar.min IScalarTy.I64) && decide ((y : ℤ) = -1)) = true := by
    simp only [Bool.and_eq_true]
    intro h
    exact hy7 (by simpa using h.2)
  rw [if_pos (show ((y : ℤ) != 0) = true from by simpa using hy0)]
  rw [if_pos hc]

theorem mod_ok (x y : Std.I64) (hy0 : y.bv.toInt ≠ 0) (hy7 : y.bv.toInt ≠ -1) :
    (x / y : Result Std.I64) = ok (IScalar.mk (ty := IScalarTy.I64) (x.bv.sdiv y.bv)) ∧
    (x % y : Result Std.I64) = ok (IScalar.mk (ty := IScalarTy.I64) (x.bv.srem y.bv)) := by
  constructor
  · show Aeneas.Std.IScalar.div x y = ok (IScalar.mk (ty := IScalarTy.I64) (x.bv.sdiv y.bv))
    unfold Aeneas.Std.IScalar.div
    have hc : ¬(decide ((x : ℤ) = IScalar.min IScalarTy.I64) && decide ((y : ℤ) = -1)) = true := by
      simp only [Bool.and_eq_true]
      intro h
      exact hy7 (by simpa using h.2)
    rw [if_pos (show ((y : ℤ) != 0) = true from by simpa using hy0)]
    rw [if_pos hc]
  · show Aeneas.Std.IScalar.rem x y = ok (IScalar.mk (ty := IScalarTy.I64) (x.bv.srem y.bv))
    unfold Aeneas.Std.IScalar.rem
    rw [if_pos (show ((y : ℤ) != 0) = true from by simpa using hy0)]

theorem add_eq_tryMk (x y : Std.I64) :
    (x + y : Result Std.I64) = IScalar.tryMk IScalarTy.I64 (x.bv.toInt + y.bv.toInt) := by
  unfold Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalar.add
  rfl

theorem add_ok (x y : Std.I64)
    (h1 : -2^(64-1) ≤ x.bv.toInt + y.bv.toInt)
    (h2 : x.bv.toInt + y.bv.toInt < 2^(64-1)) :
    (x + y : Result Std.I64) = ok (IScalar.mk (ty := IScalarTy.I64) (x.bv + y.bv)) := by
  rw [add_eq_tryMk]
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.Result.ofOption Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (x.bv.toInt + y.bv.toInt) = true := by
    simp only [Aeneas.Std.IScalar.check_bounds]
    rw [decide_eq_true_eq]
    exact ⟨h1, h2⟩
  simp only [hb]
  show ok _ = ok _
  congr 1
  apply Aeneas.Std.I64.bv_eq_imp_eq_iff.mpr
  apply BitVec.toNat_injective
  show ((x.bv.toInt + y.bv.toInt) % 2^64).toNat = (x.bv + y.bv).toNat
  rw [BitVec.toNat_add]
  have hx := BitVec.toInt_eq_toNat_cond x.bv
  have hy := BitVec.toInt_eq_toNat_cond y.bv
  rw [hx, hy]
  split <;> split <;> omega

/-- If two bitvectors have nonnegative integer values whose sum is below `2^63`,
then signed addition does not overflow. -/
theorem no_ov (x y : BitVec 64)
    (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt)
    (hxy : x.toInt + y.toInt < 9223372036854775808) :
    ¬ BitVec.saddOverflow x y = true := by
  have hlt := BitVec.toInt_lt (x := x)
  have hlt2 := BitVec.toInt_lt (x := y)
  have hle := BitVec.le_toInt (x := x)
  have hle2 := BitVec.le_toInt (x := y)
  have hb : (2:ℤ)^(64-1) = 9223372036854775808 := by norm_num
  unfold BitVec.saddOverflow
  rw [hb]
  rw [Bool.not_eq_true]
  rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
  exact ⟨by omega, by omega⟩

/-- Overflow-safe addition of two nonnegative `Std.I64` values, giving the result
value and its integer content. -/
theorem add_ok_val (x y : Std.I64)
    (hx : 0 ≤ x.bv.toInt) (hy : 0 ≤ y.bv.toInt)
    (h2 : x.bv.toInt + y.bv.toInt < 2^(64-1)) :
    ∃ z : Std.I64, (x + y : Result Std.I64) = ok z ∧ z.bv.toInt = x.bv.toInt + y.bv.toInt := by
  refine ⟨IScalar.mk (ty := IScalarTy.I64) (x.bv + y.bv), ?_, ?_⟩
  · exact add_ok x y (by omega) h2
  · exact BitVec.toInt_add_of_not_saddOverflow
      (no_ov x.bv y.bv hx hy (by omega))

theorem tml_step (n total day : Std.I64) :
    Aegis.TotalMoney.total_money_loop n total day =
      Aeneas.Std.loop
        (fun (total1, day1) => Aegis.TotalMoney.total_money_loop.body n total1 day1)
        (total, day) := by
  show Aegis.TotalMoney.total_money_loop n total day = _
  rw [Aegis.TotalMoney.total_money_loop, Aeneas.Std.loop.eq_1]

theorem tml_done (n total day : Std.I64) (h : ¬ (day.val : ℤ) < (n.val : ℤ)) :
    Aegis.TotalMoney.total_money_loop n total day = ok total := by
  have hb : ¬ (day < n) := by
    intro hlt
    exact h (by exact_mod_cast hlt)
  show Aegis.TotalMoney.total_money_loop n total day = ok total
  rw [Aegis.TotalMoney.total_money_loop, Aeneas.Std.loop.eq_1]
  dsimp only
  have hbody : Aegis.TotalMoney.total_money_loop.body n total day = ok (ControlFlow.done total) := by
    rw [Aegis.TotalMoney.total_money_loop.body, if_neg hb]
  rw [hbody, Std.pure_bind]

-- Evaluate the body when day < n, producing the next state with its value.
theorem body_eval (n total day : Std.I64)
    (h : day < n)
    (hd : 0 ≤ day.bv.toInt) (hdl : day.bv.toInt ≤ 1000)
    (htn : 0 ≤ total.bv.toInt) (htb : total.bv.toInt ≤ 74926) :
    ∃ r s : Std.I64, Aegis.TotalMoney.total_money_loop.body n total day =
      ok (ControlFlow.cont (r, s)) ∧
      r.bv.toInt = total.bv.toInt + (day.bv.toInt).tdiv 7 + (day.bv.toInt).tmod 7 + 1 ∧
      s.bv.toInt = day.bv.toInt + 1 := by
  unfold Aegis.TotalMoney.total_money_loop.body
  rw [if_pos h]
  have h7_0 : (7#i64 : Std.I64).bv.toInt ≠ 0 := by decide
  have h7_7 : (7#i64 : Std.I64).bv.toInt ≠ -1 := by decide
  have hdiv := div_ok day (7#i64) h7_0 h7_7
  obtain ⟨_, hmodr⟩ := mod_ok day (7#i64) h7_0 h7_7
  have h7int : (7#i64 : Std.I64).bv.toInt = 7 := by decide
  have h7ne : (7#i64 : Std.I64).bv ≠ (-1 : BitVec 64) := by decide
  set w1 : Std.I64 := IScalar.mk (ty := IScalarTy.I64) (day.bv.sdiv (7#i64).bv) with hw1def
  set w2 : Std.I64 := IScalar.mk (ty := IScalarTy.I64) (day.bv.srem (7#i64).bv) with hw2def
  -- the integer contents of the div/mod results
  have hw1val : (w1).bv.toInt = (day.bv.toInt).tdiv 7 := by
    show (day.bv.sdiv (7#i64).bv).toInt = (day.bv.toInt).tdiv 7
    rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inr h7ne), h7int]
  have hw2val : (w2).bv.toInt = (day.bv.toInt).tmod 7 := by
    show (day.bv.srem (7#i64).bv).toInt = (day.bv.toInt).tmod 7
    rw [BitVec.toInt_srem, h7int]
  have hw1nn : 0 ≤ w1.bv.toInt := by rw [hw1val]; exact Int.tdiv_nonneg hd (by norm_num)
  have hw1ub : w1.bv.toInt ≤ day.bv.toInt := by
    rw [hw1val]; exact Int.tdiv_le_self _ hd
  have hw2nn : 0 ≤ w2.bv.toInt := by rw [hw2val]; exact Int.tmod_nonneg _ hd
  have hw2ub : w2.bv.toInt < 7 := by
    rw [hw2val]; exact Int.tmod_lt_of_pos _ (by norm_num)
  have h1nn : 0 ≤ ((1#i64 : Std.I64).bv).toInt := by decide
  have h1val : ((1#i64 : Std.I64).bv).toInt = 1 := by decide
  have hbig : (2:ℤ)^(64-1) = 9223372036854775808 := by norm_num
  -- step 1: total + w1
  obtain ⟨v1, hv1eq, hv1int⟩ := add_ok_val total w1 htn hw1nn (by rw [hbig]; omega)
  have hv1nn : 0 ≤ v1.bv.toInt := by rw [hv1int]; omega
  have hv1ub : v1.bv.toInt ≤ 75926 := by rw [hv1int]; omega
  -- step 2: v1 + w2
  obtain ⟨v2, hv2eq, hv2int⟩ := add_ok_val v1 w2 hv1nn hw2nn (by rw [hbig]; omega)
  have hv2nn : 0 ≤ v2.bv.toInt := by rw [hv2int]; omega
  have hv2ub : v2.bv.toInt ≤ 76926 := by rw [hv2int]; omega
  -- step 3: v2 + 1
  obtain ⟨v3, hv3eq, hv3int⟩ := add_ok_val v2 (1#i64) hv2nn h1nn
    (by rw [hbig, h1val]; omega)
  -- step 4: day + 1
  obtain ⟨d1, hd1eq, hd1int⟩ := add_ok_val day (1#i64) hd h1nn
    (by rw [hbig, h1val]; omega)
  -- reduce the do-block
  rw [hdiv, hmodr]
  simp only [Std.pure_bind, hv1eq, hv2eq, hv3eq, hd1eq]
  refine ⟨v3, d1, rfl, ?_, ?_⟩
  · rw [hv3int, hv2int, hv1int, hw1val, hw2val, h1val]
  · rw [hd1int, h1val]

/-- The total value accumulated by `total_money_loop n total day` equals the
starting `total` plus the sum of per-day gains over the days `[day, n)`.

We index by natural numbers: `N = n.val.toNat`, `d = day.val.toNat`. -/
theorem tml_value (n : Std.I64) (hn : n.val ≤ 1000) (hn0 : 0 ≤ n.val) (N : ℕ)
    (hN : n.val.toNat = N) :
    ∀ (k : ℕ) (total day : Std.I64),
      N - day.val.toNat = k → day.val.toNat ≤ N →
      total.bv.toInt = (Finset.range day.val.toNat).sum Gn → 0 ≤ day.val →
      ∃ v : Std.I64, total_money_loop n total day = ok v ∧
        v.bv.toInt = (Finset.range N).sum Gn := by
  intro k
  induction k with
  | zero =>
    intro total day hgap hle htot hday0
    -- day.val.toNat = N, so the loop terminates immediately.
    have hday : day.val.toNat = N := by omega
    have hdval : day.val = n.val := by
      have h1 : day.val.toNat = n.val.toNat := by rw [hday, hN]
      omega
    have hdone : ¬ (day.val : ℤ) < (n.val : ℤ) := by
      rw [hdval]; exact lt_irrefl _
    refine ⟨total, ?_, ?_⟩
    · exact tml_done n total day hdone
    · rw [htot, hday]
  | succ k ih =>
    intro total day hgap hle htot hday0
    -- relations between .val and .bv.toInt
    have hbv : day.bv.toInt = day.val := rfl
    have hnv : n.val = n.bv.toInt := rfl
    -- day.val.toNat < N, so the loop takes one step.
    have hlt : day.val.toNat < N := by omega
    have hltI : day < n := by
      have : day.val < n.val := by omega
      exact_mod_cast this
    have hd : 0 ≤ day.bv.toInt := by rw [hbv]; exact hday0
    have hnle : N ≤ 1000 := by omega
    have hdl : day.bv.toInt ≤ 1000 := by
      rw [hbv]
      have : day.val.toNat ≤ 999 := by omega
      omega
    have htn : 0 ≤ total.bv.toInt := by
      rw [htot]; exact Finset.sum_nonneg (fun i _ => Gn_nonneg i)
    have htb : total.bv.toInt ≤ 74926 := by
      rw [htot]
      exact sum_range_Gn_le _ (by omega)
    obtain ⟨r, s, hbody, hrval, hsval⟩ := body_eval n total day hltI hd hdl htn htb
    have hsnat : s.val.toNat = day.val.toNat + 1 := by
      have hsv : s.val = day.val + 1 := by
        have : s.val = s.bv.toInt := rfl
        rw [this, hsval, hbv]
      rw [hsv]; omega
    have hsle : s.val.toNat ≤ N := by omega
    have hgap' : N - s.val.toNat = k := by omega
    -- the new total `r` equals the partial sum over range (day+1)
    have hrtot : r.bv.toInt = (Finset.range s.val.toNat).sum Gn := by
      have hbv2 : day.bv.toInt = (day.val.toNat : ℤ) := by rw [hbv]; omega
      rw [hrval, hsnat, Finset.sum_range_succ, htot, Gn, hbv2]; ring
    have hrnn : 0 ≤ r.bv.toInt := by
      rw [hrtot]; exact Finset.sum_nonneg (fun i _ => Gn_nonneg i)
    obtain ⟨v, hvloop, hvval⟩ := ih r s hgap' hsle hrtot (by omega)
    refine ⟨v, ?_, ?_⟩
    · -- one loop step reduces to the recursive call on (r, s)
      have hstep : total_money_loop n total day = total_money_loop n r s := by
        rw [total_money_loop, Aeneas.Std.loop.eq_1]
        dsimp only
        rw [hbody]
        simp only [Std.pure_bind]
        rfl
      rw [hstep]; exact hvloop
    · -- value arithmetic: v = ΣN
      exact hvval

end Aegis.TotalMoney

end -- Aegis.TotalMoneyEval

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
  have hn0 : 0 ≤ n.val := by omega
  -- unfold to the loop and apply the value lemma with total = day = 0
  have hval := Aegis.TotalMoney.tml_value n hn2 hn0 n.val.toNat rfl
    n.val.toNat (0#i64) (0#i64) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨v, hloop, hvval⟩ := hval
  -- `total_money n = total_money_loop n 0 0`
  have hres : Aegis.TotalMoney.total_money n = ok v := by
    show Aegis.TotalMoney.total_money_loop n (0#i64) (0#i64) = ok v
    exact hloop
  refine ⟨v, hres, ?_⟩
  -- v.val = v.bv.toInt = Σ_{range N} Gn ≤ 74926
  have hv : v.val = v.bv.toInt := rfl
  rw [hv, hvval]
  exact Aegis.TotalMoney.sum_range_Gn_le _ (by omega)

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
  sorry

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
