import Aegis.TotalMoney.Code.Funs

/-
Proof of `spec_3` (calculate-money-in-leetcode-bank).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.TotalMoneyCorrectness

/-!
# Correctness of `total_money`

Helper lemmas for computing `total_money_loop` and bounding its result.
-/

open Aeneas Aeneas.Std Result Aegis.TotalMoney
open Data.Coinductive

namespace Aegis.TotalMoney.Correctness

/-- Fix-point equation for the loop. -/
theorem loop_fix (n total day : Std.I64) :
    total_money_loop n total day =
      (do let r ← total_money_loop.body n total day
          match r with
            | ControlFlow.cont (p1, p2) => total_money_loop n p1 p2
            | ControlFlow.done t => ok t) := by
  show Aeneas.Std.loop
      (fun x => match x with | (total1, day1) => total_money_loop.body n total1 day1) (total, day) = _
  unfold Aeneas.Std.loop
  congr 1
  funext r
  cases r with
  | cont p => rfl
  | done t => rfl

/-- Addition on I64 succeeds when the sum is in range. -/
theorem add_ok_in_bounds (a b : Std.I64)
    (hlo : -2 ^ 62 ≤ a.val + b.val) (hhi : a.val + b.val < 2 ^ 62) :
    ∃ w : Std.I64, a + b = ok w ∧ w.val = a.val + b.val := by
  have key : (-2:ℤ) ^ (64 - 1) ≤ a.val + b.val ∧ a.val + b.val < (2:ℤ) ^ (64 - 1) := by
    rw [show (64 - 1 : ℕ) = 63 from rfl]
    constructor <;> nlinarith [hlo, hhi]
  have hb : Aeneas.Std.IScalar.check_bounds (ty := IScalarTy.I64) (a.val + b.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    simp only [show IScalarTy.I64.numBits = 64 from rfl]
    rw [decide_eq_true_eq]; exact key
  refine ⟨IScalar.ofIntCore (ty := IScalarTy.I64) (a.val + b.val) ?_, ?_, ?_⟩
  · simp only [show IScalarTy.I64.numBits = 64 from rfl, show (64 - 1 : ℕ) = 63 from rfl]; exact key
  · show Aeneas.Std.IScalar.add a b = _
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos hb]; rfl
  · exact IScalar.ofInt_val_eq _

/-- Division by 7 on nonnegative I64 yields a nonnegative result bounded by `x.val`. -/
theorem div_nonneg (x : Std.I64) (hx : 0 ≤ x.val) :
    ∃ w : Std.I64, x / 7#i64 = ok w ∧ 0 ≤ w.val ∧ w.val ≤ x.val := by
  have hw : (x.bv.sdiv (7#i64).bv).toNat < 2 ^ IScalarTy.I64.numBits := BitVec.isLt _
  refine ⟨⟨(x.bv.sdiv (7#i64).bv).toNat, hw⟩, ?_, ?_, ?_⟩
  · show Aeneas.Std.IScalar.div x (7#i64) = _
    unfold Aeneas.Std.IScalar.div
    norm_num
  · have hbv : (((⟨(x.bv.sdiv (7#i64).bv).toNat, hw⟩ : Std.I64)).bv) = x.bv.sdiv (7#i64).bv := by
      apply BitVec.toNat_inj.mp
      show ((BitVec.ofFin ⟨(x.bv.sdiv (7#i64).bv).toNat, BitVec.isLt _⟩ : BitVec 64)).toNat
          = (x.bv.sdiv (7#i64).bv).toNat
      rw [BitVec.toNat_ofFin]
    show (0:ℤ) ≤ (((⟨(x.bv.sdiv (7#i64).bv).toNat, hw⟩ : Std.I64)).bv.toInt)
    rw [hbv, BitVec.toInt_sdiv_of_ne_or_ne]
    · have h7 : ((7#i64 : Std.I64).bv.toInt) = 7 := rfl
      rw [h7]; exact Int.tdiv_nonneg hx (by norm_num)
    · right
      show ((7#i64 : Std.I64).bv : BitVec _) ≠ -1#_
      decide
  · -- w.val = (x.bv.sdiv 7).toNat ≤ x.val
    have hbv : (((⟨(x.bv.sdiv (7#i64).bv).toNat, hw⟩ : Std.I64)).bv) = x.bv.sdiv (7#i64).bv := by
      apply BitVec.toNat_inj.mp
      show ((BitVec.ofFin ⟨(x.bv.sdiv (7#i64).bv).toNat, BitVec.isLt _⟩ : BitVec 64)).toNat
          = (x.bv.sdiv (7#i64).bv).toNat
      rw [BitVec.toNat_ofFin]
    -- both sides nonneg, compare via toInt
    show (((⟨(x.bv.sdiv (7#i64).bv).toNat, hw⟩ : Std.I64)).bv.toInt) ≤ x.val
    rw [hbv]
    have hnn : (0:ℤ) ≤ (x.bv.sdiv (7#i64).bv).toInt := by
      rw [BitVec.toInt_sdiv_of_ne_or_ne]
      · have h7 : ((7#i64 : Std.I64).bv.toInt) = 7 := rfl
        rw [h7]; exact Int.tdiv_nonneg hx (by norm_num)
      · right
        show ((7#i64 : Std.I64).bv : BitVec _) ≠ -1#_
        decide
    calc (x.bv.sdiv (7#i64).bv).toInt ≤ x.bv.toInt := by
          rw [BitVec.toInt_sdiv_of_ne_or_ne]
          · have h7 : ((7#i64 : Std.I64).bv.toInt) = 7 := rfl
            rw [h7]
            exact Int.tdiv_le_self 7 hx
          · right
            show ((7#i64 : Std.I64).bv : BitVec _) ≠ -1#_
            decide
      _ = x.val := rfl

/-- Mod by 7 on nonnegative I64 yields a nonnegative result bounded by 7. -/
theorem mod_nonneg (x : Std.I64) (hx : 0 ≤ x.val) :
    ∃ w : Std.I64, x % 7#i64 = ok w ∧ 0 ≤ w.val ∧ w.val ≤ 7 := by
  have hw : (x.bv.srem (7#i64).bv).toNat < 2 ^ IScalarTy.I64.numBits := BitVec.isLt _
  refine ⟨⟨(x.bv.srem (7#i64).bv).toNat, hw⟩, ?_, ?_, ?_⟩
  · show Aeneas.Std.IScalar.rem x (7#i64) = _
    unfold Aeneas.Std.IScalar.rem
    norm_num
  · have hbv : (((⟨(x.bv.srem (7#i64).bv).toNat, hw⟩ : Std.I64)).bv) = x.bv.srem (7#i64).bv := by
      apply BitVec.toNat_inj.mp
      show ((BitVec.ofFin ⟨(x.bv.srem (7#i64).bv).toNat, BitVec.isLt _⟩ : BitVec 64)).toNat
          = (x.bv.srem (7#i64).bv).toNat
      rw [BitVec.toNat_ofFin]
    show (0:ℤ) ≤ (((⟨(x.bv.srem (7#i64).bv).toNat, hw⟩ : Std.I64)).bv.toInt)
    rw [hbv, BitVec.toInt_srem]
    have h7 : ((7#i64 : Std.I64).bv.toInt) = 7 := rfl
    rw [h7]
    exact Int.tmod_nonneg 7 hx
  · -- w.val = (x.bv.srem 7).toNat ≤ 7
    have hbv : (((⟨(x.bv.srem (7#i64).bv).toNat, hw⟩ : Std.I64)).bv) = x.bv.srem (7#i64).bv := by
      apply BitVec.toNat_inj.mp
      show ((BitVec.ofFin ⟨(x.bv.srem (7#i64).bv).toNat, BitVec.isLt _⟩ : BitVec 64)).toNat
          = (x.bv.srem (7#i64).bv).toNat
      rw [BitVec.toNat_ofFin]
    show (((⟨(x.bv.srem (7#i64).bv).toNat, hw⟩ : Std.I64)).bv.toInt) ≤ 7
    rw [hbv]
    have hnn : (0:ℤ) ≤ (x.bv.srem (7#i64).bv).toInt := by
      rw [BitVec.toInt_srem]
      have h7 : ((7#i64 : Std.I64).bv.toInt) = 7 := rfl
      rw [h7]; exact Int.tmod_nonneg 7 hx
    have hle : (x.bv.srem (7#i64).bv).toInt < 7 := by
      rw [BitVec.toInt_srem]
      have h7 : ((7#i64 : Std.I64).bv.toInt) = 7 := rfl
      rw [h7]
      exact Int.tmod_lt_of_pos x.bv.toInt (by norm_num)
    -- toNat < 7 so ≤ 7
    have hcond : 2 * (x.bv.srem (7#i64).bv).toNat < 2 ^ 64 :=
      BitVec.toInt_pos_iff.mp hnn
    have heq : (x.bv.srem (7#i64).bv).toInt = ((x.bv.srem (7#i64).bv).toNat : ℤ) :=
      BitVec.toInt_eq_toNat_of_lt hcond
    rw [heq]
    have hlt : ((x.bv.srem (7#i64).bv).toNat : ℤ) < 7 := by rw [← heq]; exact hle
    omega

/-- The loop body, when `day < n`, succeeds computing the next total and day. -/
theorem body_step (n total day : Std.I64) (h : day < n)
    (w1 w2 t1 t2 T d1 : Std.I64)
    (hd : day / 7#i64 = ok w1) (hm : day % 7#i64 = ok w2)
    (ha1 : total + w1 = ok t1) (ha2 : t1 + w2 = ok t2) (ha3 : t2 + 1#i64 = ok T)
    (hd1 : day + 1#i64 = ok d1) :
    total_money_loop.body n total day = ok (ControlFlow.cont (T, d1)) := by
  unfold Aegis.TotalMoney.total_money_loop.body
  rw [if_pos h]
  simp only [hd, hm, ha1, ha2, ha3, hd1, Std.pure_bind]

/-- Main induction: after `k` further iterations starting from `total`, `day`,
    the loop returns a value `V` with `total.val + k ≤ V.val`. -/
theorem loop_val (n : Std.I64) (hn : 0 ≤ n.val) (hn1000 : n.val ≤ 1000) :
    ∀ (k : ℕ) (total day : Std.I64), 0 ≤ total.val → 0 ≤ day.val → day.val + k = n.val →
      total.val + 1008 * (n.val - day.val) ≤ 2 ^ 31 →
      ∃ V : Std.I64, total_money_loop n total day = ok V ∧ total.val + k ≤ V.val := by
  intro k
  induction k with
  | zero =>
    intro total day ht hd hdn hbound
    have hnot : ¬ (day < n) := by
      have hval : day.val = n.val := by omega
      intro hlt
      have : day.val < n.val := hlt
      omega
    refine ⟨total, ?_, by simp⟩
    have hbody : total_money_loop.body n total day = ok (ControlFlow.done total) := by
      unfold Aegis.TotalMoney.total_money_loop.body
      rw [if_neg hnot]
    rw [loop_fix, hbody]
    simp only [Std.pure_bind]
  | succ k ih =>
    intro total day ht hd hdn hbound
    -- day < n since day.val + (k+1) = n.val
    have hlt : day < n := by
      have : day.val < n.val := by omega
      exact this
    have hday1000 : day.val ≤ 1000 := by omega
    have h1val : (1#i64).val = 1 := rfl
    have hnday : (day.val : ℤ) ≤ n.val := by exact_mod_cast (by omega : day.val ≤ n.val)
    have htotal_ub : total.val ≤ 2 ^ 31 := by nlinarith [hbound, hnday]
    -- compute the operations
    obtain ⟨w1, hdiv, hw1, hw1ub⟩ := div_nonneg day hd
    obtain ⟨w2, hmod, hw2, hw2ub⟩ := mod_nonneg day hd
    -- increment bound: w1 + w2 + 1 ≤ 1008
    have hinc : w1.val + w2.val + 1 ≤ 1008 := by omega
    have hw1_ub1000 : w1.val ≤ 1000 := by omega
    -- bounds for the adds
    have hb1lo : -2 ^ 62 ≤ total.val + w1.val := by nlinarith [ht, hw1]
    have hb1hi : total.val + w1.val < 2 ^ 62 := by nlinarith [htotal_ub, hw1_ub1000]
    obtain ⟨t1, ha1, ht1val⟩ := add_ok_in_bounds total w1 hb1lo hb1hi
    have hb2lo : -2 ^ 62 ≤ t1.val + w2.val := by nlinarith [ht1val, hw2]
    have hb2hi : t1.val + w2.val < 2 ^ 62 := by nlinarith [ht1val, hw2ub, htotal_ub, hw1_ub1000]
    obtain ⟨t2, ha2, ht2val⟩ := add_ok_in_bounds t1 w2 hb2lo hb2hi
    have hb3lo : -2 ^ 62 ≤ t2.val + (1#i64).val := by nlinarith [ht2val, h1val]
    have hb3hi : t2.val + (1#i64).val < 2 ^ 62 := by
      nlinarith [ht2val, h1val, htotal_ub, hw1_ub1000, hw2ub]
    obtain ⟨T, ha3, hTval⟩ := add_ok_in_bounds t2 (1#i64) hb3lo hb3hi
    have hd1lo : -2 ^ 62 ≤ day.val + (1#i64).val := by nlinarith [hd, h1val]
    have hd1hi : day.val + (1#i64).val < 2 ^ 62 := by nlinarith [hd, h1val, hday1000]
    obtain ⟨d1, hd1, hd1val⟩ := add_ok_in_bounds day (1#i64) hd1lo hd1hi
    -- now body reduces
    have hbody := body_step n total day hlt w1 w2 t1 t2 T d1 hdiv hmod ha1 ha2 ha3 hd1
    -- recurse
    have hday1 : 0 ≤ d1.val := by rw [hd1val]; nlinarith [hd]
    have hT1 : 0 ≤ T.val := by nlinarith [ht2val]
    have hdn' : d1.val + k = n.val := by omega
    -- strengthened bound for recursion: at (T, d1), day' = d1, remaining k steps
    have hbound' : T.val + 1008 * (n.val - d1.val) ≤ 2 ^ 31 := by
      have hd1eq : d1.val = day.val + 1 := by rw [hd1val]; simp
      -- n.val - d1.val = (n.val - day.val) - 1
      have hrem : (n.val - d1.val : ℤ) = (n.val - day.val) - 1 := by omega
      rw [hrem, hTval]
      -- T.val = t2.val + 1, t2 = t1 + w2, t1 = total + w1
      nlinarith [hbound, hinc, ht1val, ht2val, ha2]
    obtain ⟨V, hVloop, hVbound⟩ := ih T d1 hT1 hday1 hdn' hbound'
    refine ⟨V, ?_, ?_⟩
    · rw [loop_fix, hbody]; simp only [Std.pure_bind]; exact hVloop
    · -- total.val + (k+1) ≤ V.val
      have hTge : total.val + 1 ≤ T.val := by
        nlinarith [ht1val, hw2, hw1]
      omega
end Aegis.TotalMoney.Correctness

end -- Aegis.TotalMoneyCorrectness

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
  have hn0 : (0:ℤ) ≤ n.val := by omega
  have hbound : (0#i64).val + 1008 * (n.val - (0#i64).val) ≤ 2 ^ 31 := by
    have h0 : (0#i64).val = (0:ℤ) := rfl
    rw [h0]
    have hle : (1008 : ℤ) * n.val ≤ 1008 * 1000 := by nlinarith [hn2]
    have hpow : (2:ℤ) ^ 31 = 2147483648 := by norm_num
    omega
  obtain ⟨V, hV, hboundV⟩ :=
    Aegis.TotalMoney.Correctness.loop_val n hn0 hn2 n.val.toNat 0#i64 0#i64
      (by have : (0#i64).val = (0:ℤ) := rfl; omega)
      (by have : (0#i64).val = (0:ℤ) := rfl; omega)
      (by have h0 : (0#i64).val = (0:ℤ) := rfl; rw [h0]; simp; omega)
      hbound
  refine ⟨V, ?_, ?_⟩
  · exact hV
  · -- n.val ≤ V.val since 0 + n.val.toNat ≤ V.val
    have h0 : (0#i64).val = (0:ℤ) := rfl
    rw [h0] at hboundV
    have hcast : ((n.val.toNat : ℕ) : ℤ) = n.val := by omega
    rw [hcast] at hboundV
    simpa using hboundV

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
