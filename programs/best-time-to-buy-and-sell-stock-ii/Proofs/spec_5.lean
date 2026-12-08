import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_5` (best-time-to-buy-and-sell-stock-ii).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfit.Dev.MaxProfitHelpers

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.MaxProfit.MaxProfitDev

/-! ## Slice index -/

/-- Index access via `Slice.index_usize` returns the slice element when in bounds. -/
theorem index_usize_eq (prices : Slice Std.I64) (i : Usize) (h : i.val < prices.val.length) :
    Slice.index_usize prices i = ok (prices.val.get ⟨i.val, h⟩) := by
  unfold Aeneas.Std.Slice.index_usize
  have hkey : prices[i]? = some (prices.val.get ⟨i.val, h⟩) := by
    have hnat : prices[i]? = prices.val[i.val]? := rfl
    rw [hnat]
    rw [List.getElem?_eq_getElem h]
    rfl
  rw [hkey]

/-! ## IScalar bounds and arithmetic -/

/-- Value of `ofIntCore` recovers the integer when in range. -/
theorem ofIntCore_val (x : ℤ) (h : -2 ^ (64 - 1) ≤ x ∧ x < 2 ^ (64 - 1)) :
    (IScalar.ofIntCore (ty := IScalarTy.I64) x h).val = x := by
  unfold IScalar.ofIntCore IScalar.val BitVec.toInt BitVec.toNat
  simp only []
  have hn : IScalarTy.I64.numBits = 64 := by decide
  rw [hn]
  obtain ⟨h1, h2⟩ := h
  have hnn : (0:ℤ) ≤ x % 2 ^ 64 := Int.emod_nonneg x (by positivity)
  have hlt : x % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos x (by positivity)
  have htn : ((x % 2 ^ 64).toNat : ℤ) = x % 2 ^ 64 := Int.toNat_of_nonneg hnn
  rw [htn]
  omega

/-- Bounds predicate for `I64` values. -/
def I64Bounds (x : ℤ) : Prop := -2 ^ (64 - 1) ≤ x ∧ x < 2 ^ (64 - 1)

theorem check_bounds_true {x : ℤ} (h : I64Bounds x) :
    IScalar.check_bounds IScalarTy.I64 x = true := by
  unfold IScalar.check_bounds
  have : IScalarTy.I64.numBits = 64 := by decide
  rw [this, decide_eq_true_eq]
  exact h

theorem tryMk_ok {x : ℤ} (h : I64Bounds x) :
    IScalar.tryMk (ty := IScalarTy.I64) x = ok (IScalar.ofIntCore x (by exact h)) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos (check_bounds_true h)]
  rfl

theorem bounds_ib64 {x : ℤ} (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    I64Bounds x := by
  have hn : IScalarTy.I64.numBits = 64 := by decide
  rw [hn] at h
  exact h

/-- Small integers are in `I64` range. -/
theorem i64_bounds_of_small {x : ℤ} (h1 : -100000000 ≤ x) (h2 : x ≤ 100000000) :
    I64Bounds x := by
  constructor <;> · rw [show (2:ℤ) ^ (64 - 1) = 2 ^ 63 from by norm_num]; omega

/-- Integers in a wide symmetric range are in `I64` range. -/
theorem i64_bounds_wide {x : ℤ} (h1 : -(2 ^ 62) ≤ x) (h2 : x ≤ 2 ^ 62) :
    I64Bounds x := by
  have hp : (0:ℤ) < 2 ^ 62 := by positivity
  have he : (2:ℤ) ^ 63 = 2 * 2 ^ 62 := by ring
  refine ⟨?_, ?_⟩ <;> rw [show (2:ℤ) ^ (64 - 1) = 2 ^ 63 from by norm_num, he]
  · linarith
  · linarith

/-- Scalar addition succeeds with the right value, when the sum is in range. -/
theorem add_eq {a b : Std.I64} (hb : I64Bounds (a.val + b.val)) :
    a + b = ok (IScalar.ofIntCore (ty := IScalarTy.I64) (a.val + b.val) (bounds_ib64 hb)) := by
  show IScalar.add a b = _
  unfold IScalar.add
  rw [tryMk_ok hb]

/-- Scalar subtraction succeeds with the right value, when the difference is in range. -/
theorem sub_eq {a b : Std.I64} (hb : I64Bounds (a.val - b.val)) :
    a - b = ok (IScalar.ofIntCore (ty := IScalarTy.I64) (a.val - b.val) (bounds_ib64 hb)) := by
  show IScalar.sub a b = _
  unfold IScalar.sub
  rw [tryMk_ok hb]

/-! ## UScalar arithmetic -/

theorem usize_numBits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl

theorem small_lt_two_pow (k : ℕ) (hk : k < 32768) :
    k < 2 ^ (UScalarTy.Usize.numBits) := by
  rw [usize_numBits]
  have h := System.Platform.numBits_eq
  rcases h with h | h <;> rw [h] <;> omega

theorem uscalar_check_bounds_true {x : ℕ} (h : x < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.check_bounds UScalarTy.Usize x = true := by
  unfold UScalar.check_bounds
  rw [decide_eq_true_eq]; exact h

theorem uscalar_tryMk_ok {x : ℕ} (h : x < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.tryMk UScalarTy.Usize x = ok (UScalar.ofNatCore x h) := by
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dif_pos (uscalar_check_bounds_true h)]
  rfl

theorem uscalar_sub_eq {a b : Std.Usize} (hab : ¬ (a.val < b.val))
    (hb : a.val - b.val < 2 ^ UScalarTy.Usize.numBits) :
    (HSub.hSub a b : Std.Result (Std.UScalar Std.UScalarTy.Usize)) =
      ok (UScalar.ofNatCore (a.val - b.val) hb) := by
  show a.sub b = _
  unfold Std.UScalar.sub
  rw [if_neg hab]
  conv_lhs => rw [← BitVec.ofFin_eq_ofNat (w := UScalarTy.Usize.numBits) (x := a.val - b.val) (lt := hb)]
  rfl

theorem uscalar_add_eq {a b : Std.Usize} (hb : a.val + b.val < 2 ^ UScalarTy.Usize.numBits) :
    (HAdd.hAdd a b : Std.Result (Std.UScalar Std.UScalarTy.Usize)) =
      ok (UScalar.ofNatCore (a.val + b.val) hb) := by
  show a.add b = _
  unfold Std.UScalar.add
  rw [uscalar_tryMk_ok hb]

/-! ## Price tail-sum functions -/

/-- Integer value of the price at natural index `i` (default `0` out of bounds). -/
def P (prices : Slice Std.I64) (i : ℕ) : ℤ :=
  if h : i < prices.val.length then (prices.val.get ⟨i, h⟩).val else 0

/-- Tail sum of per-step gains from index `s` up to `n`. -/
def T (prices : Slice Std.I64) (n : ℕ) : ℕ → ℤ
  | s => if s < n then max (P prices s - P prices (s - 1)) 0 + T prices n (s + 1) else 0
termination_by s => n - s
decreasing_by omega

theorem T_eq (prices : Slice Std.I64) (n s : ℕ) :
    T prices n s = if s < n then max (P prices s - P prices (s - 1)) 0 + T prices n (s + 1) else 0 := by
  rw [T]

theorem T_base (prices : Slice Std.I64) (n s : ℕ) (h : ¬ s < n) : T prices n s = 0 := by
  rw [T_eq]; rw [if_neg h]

theorem T_succ (prices : Slice Std.I64) (n s : ℕ) (h : s < n) :
    T prices n s = max (P prices s - P prices (s - 1)) 0 + T prices n (s + 1) := by
  rw [T_eq]; rw [if_pos h]

/-- Telescoping of `T` under monotonicity. -/
theorem T_telescope (prices : Slice Std.I64) (n : ℕ) (hlen : n ≤ prices.val.length)
    (hmono : ∀ i, i + 1 < prices.val.length → P prices i ≤ P prices (i + 1))
    (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) :
    T prices n s = P prices (n - 1) - P prices (s - 1) := by
  have aux : ∀ (d s : ℕ), s + d = n → 1 ≤ s →
      T prices n s = P prices (n - 1) - P prices (s - 1) := by
    intro d
    induction d with
    | zero =>
      intro s hsn hs
      have hsn' : s = n := by omega
      rw [T_base prices n s (by omega), hsn']
      omega
    | succ d ih =>
      intro s hsn hs
      have hslt : s < n := by omega
      rw [T_succ prices n s hslt]
      have hmonos : P prices (s - 1) ≤ P prices s := by
        have := hmono (s - 1) (by omega)
        have hs1 : s - 1 + 1 = s := by omega
        rw [hs1] at this
        exact this
      have hmax : max (P prices s - P prices (s - 1)) 0 = P prices s - P prices (s - 1) := by
        omega
      rw [hmax]
      have hih := ih (s + 1) (by omega) (by omega)
      have hs1 : s + 1 - 1 = s := by omega
      rw [hs1] at hih
      rw [hih]
      omega
  exact aux (n - s) s (by omega) hs

end Aegis.MaxProfit.MaxProfitDev

end -- Aegis.MaxProfit.Dev.MaxProfitHelpers

section -- inlined from Aegis.MaxProfit.Dev.BodyProbe

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.MaxProfit.MaxProfitDev

theorem body_step (prices : Slice Std.I64) (n : Std.Usize) (profit : Std.I64) (i : Std.Usize)
    (hi : i.val < n.val) (hi1 : 1 ≤ i.val) (hi_ub : i.val + 1 < 32768)
    (hprofit_lb : 0 ≤ profit.val) (hprofit_ub : profit.val ≤ 1000000000)
    (hlen : n.val ≤ prices.val.length)
    (hi_lt : i.val < prices.val.length)
    (helt : ∀ (k : ℕ) (hk : k < prices.val.length),
      0 ≤ (prices.val.get ⟨k, hk⟩).val ∧ (prices.val.get ⟨k, hk⟩).val ≤ 10000) :
    ∃ (w : Std.I64) (j : Std.Usize), max_profit_loop.body prices n profit i
        = ok (ControlFlow.cont (w, j)) ∧
      j.val = i.val + 1 ∧
      w.val = profit.val
        + max ((prices.val.get ⟨i.val, hi_lt⟩).val
            - (prices.val.get ⟨i.val - 1, by omega⟩).val) 0 := by
  classical
  unfold max_profit_loop.body
  rw [if_pos (show i < n by exact hi)]
  -- reduce index_usize i
  rw [index_usize_eq prices i hi_lt]
  -- reduce i - 1#usize
  have hv1 : (1#usize : Std.Usize).val = 1 := rfl
  have hi1le : ¬ (i.val < (1#usize : Std.Usize).val) := by rw [hv1]; omega
  have hb1 : i.val - (1#usize : Std.Usize).val < 2 ^ UScalarTy.Usize.numBits := by
    rw [hv1]; exact small_lt_two_pow _ (by omega)
  have hsub : (i - 1#usize : Std.Result (Std.UScalar Std.UScalarTy.Usize)) = ok (UScalar.ofNatCore (i.val - 1) hb1) := uscalar_sub_eq hi1le hb1
  rw [hsub]
  simp only [bind_ok]
  -- reduce index_usize at i2 = ofNatCore (i.val - 1)
  have hi2_lt : (UScalar.ofNatCore (i.val - 1) hb1).val < prices.val.length := by
    show i.val - 1 < prices.val.length; omega
  rw [index_usize_eq prices (UScalar.ofNatCore (i.val - 1) hb1) hi2_lt]
  simp only [bind_ok]
  -- name the two getElem values exactly as they appear in the goal
  obtain ⟨ha0, ha1⟩ := helt i.val hi_lt
  obtain ⟨hb0, hb1'⟩ := helt (UScalar.ofNatCore (i.val - 1) hb1).val hi2_lt
  -- reduce I64 subtraction  diff = get_i - get_{i-1}
  have hdiffb : I64Bounds
      ((prices.val.get ⟨i.val, hi_lt⟩).val
        - (prices.val.get ⟨(UScalar.ofNatCore (i.val - 1) hb1).val, hi2_lt⟩).val) :=
    i64_bounds_of_small (by omega) (by omega)
  have hsub2 := sub_eq (a := (prices.val.get ⟨i.val, hi_lt⟩ : Std.I64))
    (b := (prices.val.get ⟨(UScalar.ofNatCore (i.val - 1) hb1).val, hi2_lt⟩ : Std.I64)) hdiffb
  rw [hsub2]
  simp only [bind_ok]
  -- reduce `i + 1#usize`
  have hiadd : i.val + (1#usize : Std.Usize).val < 2 ^ UScalarTy.Usize.numBits := by
    rw [hv1]; exact small_lt_two_pow _ (by omega)
  have hadd_eq : (i + 1#usize : Std.Result (Std.UScalar Std.UScalarTy.Usize))
      = ok (UScalar.ofNatCore (i.val + 1) hiadd) :=
    uscalar_add_eq (a := i) (b := (1#usize : Std.Usize)) hiadd
  -- the difference scalar and its value
  set diff : Std.I64 := IScalar.ofIntCore
      ((prices.val.get ⟨i.val, hi_lt⟩ : Std.I64).val
        - (prices.val.get ⟨(UScalar.ofNatCore (i.val - 1) hb1).val, hi2_lt⟩ : Std.I64).val)
      (bounds_ib64 hdiffb) with hdiffdef
  have hdiffval : diff.val =
      (prices.val.get ⟨i.val, hi_lt⟩ : Std.I64).val
        - (prices.val.get ⟨(UScalar.ofNatCore (i.val - 1) hb1).val, hi2_lt⟩ : Std.I64).val := by
    simp only [hdiffdef]; exact ofIntCore_val _ _
  have hDlb : -10000 ≤ diff.val := by rw [hdiffval]; omega
  have hDub : diff.val ≤ 10000 := by rw [hdiffval]; omega
  -- the comparison `diff > 0#i64` is equivalent to `0 < diff.val`
  have hzeroval : (0#i64 : Std.I64).val = 0 := rfl
  have hgt_iff : (diff > (0#i64 : Std.I64)) ↔ (0 : ℤ) < diff.val := by
    rw [gt_iff_lt, IScalar.lt_equiv, hzeroval]
  -- the value that `profit + diff` would carry, in range
  have hsumlb : -(2 ^ 62) ≤ profit.val + diff.val := by nlinarith
  have hsumub : profit.val + diff.val ≤ 2 ^ 62 := by nlinarith
  have hsumb : I64Bounds (profit.val + diff.val) := i64_bounds_wide hsumlb hsumub
  have haddprofit_eq : (profit + diff : Std.Result (Std.IScalar IScalarTy.I64))
      = ok (IScalar.ofIntCore (ty := IScalarTy.I64) (profit.val + diff.val) (bounds_ib64 hsumb)) :=
    add_eq hsumb
  have hsumval : (IScalar.ofIntCore (ty := IScalarTy.I64) (profit.val + diff.val)
      (bounds_ib64 hsumb)).val = profit.val + diff.val := ofIntCore_val _ _
  by_cases hsign : (0 : ℤ) < diff.val
  · -- positive gain: take the `then` branch
    have hcond : diff > (0#i64 : Std.I64) := hgt_iff.mpr hsign
    rw [if_pos hcond, hadd_eq, haddprofit_eq]
    simp only [bind_ok]
    refine ⟨_, _, rfl, rfl, ?_⟩
    rw [hsumval]
    have hmax : max diff.val 0 = diff.val := by omega
    have hg : (prices.val.get ⟨i.val - 1, by omega⟩ : Std.I64).val
        = (prices.val.get ⟨(UScalar.ofNatCore (i.val - 1) hb1).val, hi2_lt⟩).val := rfl
    rw [hg, ← hdiffval, hmax]
  · -- nonpositive gain: take the `else` branch
    have hcond : ¬ (diff > (0#i64 : Std.I64)) := fun h => hsign (hgt_iff.mp h)
    rw [if_neg hcond, hadd_eq]
    simp only [bind_ok]
    refine ⟨profit, UScalar.ofNatCore (i.val + 1) hiadd, rfl, rfl, ?_⟩
    have hmax : max diff.val 0 = 0 := by omega
    have hg : (prices.val.get ⟨i.val - 1, by omega⟩ : Std.I64).val
        = (prices.val.get ⟨(UScalar.ofNatCore (i.val - 1) hb1).val, hi2_lt⟩).val := rfl
    rw [hg, ← hdiffval, hmax]; ring

end Aegis.MaxProfit.MaxProfitDev

end -- Aegis.MaxProfit.Dev.BodyProbe

section -- inlined from Aegis.MaxProfit.Dev.Characterization

/-!
Characterization of `Aegis.MaxProfit.max_profit_loop` and consequences for
monotone price arrays (specification spec_5).
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.MaxProfit.MaxProfitDev

/-- One unfolding step of the outer loop. -/
theorem loop_step (prices : Slice Std.I64) (profit : Std.I64) (n : Std.Usize) (i : Std.Usize) :
    max_profit_loop prices profit n i = max_profit_loop.body prices n profit i >>= fun r =>
      match r with
      | ControlFlow.cont (p, j) => max_profit_loop prices p n j
      | ControlFlow.done p => ok p := by
  rw [max_profit_loop, Aeneas.Std.loop]
  simp only []
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- Characterization of the loop value by strong induction on the number of steps. -/
theorem loop_charm (prices : Slice Std.I64) :
    ∀ (steps : ℕ) (profit : Std.I64) (n : Std.Usize) (i : Std.Usize),
      i.val + steps = n.val →
      0 ≤ profit.val → profit.val ≤ 10000 * i.val →
      n.val ≤ prices.val.length → prices.val.length ≤ 30000 →
      (∀ (k : ℕ) (hk : k < prices.val.length),
        0 ≤ (prices.val.get ⟨k, hk⟩).val ∧ (prices.val.get ⟨k, hk⟩).val ≤ 10000) →
      1 ≤ i.val → i.val ≤ n.val →
      ∃ r : Std.I64, max_profit_loop prices profit n i = ok r ∧
        r.val = profit.val + T prices n.val i.val := by
  intro steps
  induction steps with
  | zero =>
    intro profit n i hsn hprofit hpub _ _ _ hi1 hin
    have hin : i.val = n.val := by omega
    rw [loop_step]
    have hnot : ¬ (i < n) := fun h => by
      have : i.val < n.val := h
      omega
    have hb : max_profit_loop.body prices n profit i = ok (ControlFlow.done profit) := by
      unfold max_profit_loop.body
      rw [if_neg hnot]
    rw [hb]
    refine Exists.intro profit ?_
    refine And.intro ?_ ?_
    · simp
    · have hT : T prices n.val i.val = 0 :=
        T_base prices n.val i.val (by omega)
      rw [hT]; omega
  | succ steps ih =>
    intro profit n i hsn hprofit hpub hlen hlen_hi helt hi1 hin
    have hi_lt : i.val < n.val := by omega
    have hi_lt_len : i.val < prices.val.length := lt_of_lt_of_le hi_lt hlen
    have hi_ub : i.val + 1 < 32768 := by omega
    have hpub1e9 : profit.val ≤ 1000000000 := by
      have hp_ub : profit.val ≤ 10000 * i.val := hpub
      nlinarith [hi_lt_len, hlen, hlen_hi]
    obtain ⟨w, j, hbody, hjval, hwval⟩ :=
      body_step prices n profit i hi_lt hi1 hi_ub hprofit hpub1e9 hlen hi_lt_len helt
    -- recurse on j with profit w, steps fewer
    have hj_le : j.val ≤ n.val := by rw [hjval]; omega
    have hprofitw_lb : 0 ≤ w.val := by
      rw [hwval]; positivity
    have hgain_le : max ((prices.val.get ⟨i.val, hi_lt_len⟩).val
          - (prices.val.get ⟨i.val - 1, by omega⟩).val) 0 ≤ 10000 := by
      obtain ⟨ha0, ha1⟩ := helt i.val hi_lt_len
      obtain ⟨hb0, hb1'⟩ := helt (i.val - 1) (by omega)
      refine max_le ?_ ?_
      · omega
      · norm_num
    have hn30 : n.val ≤ 30000 := le_trans hlen hlen_hi
    have hprofitw_ub : w.val ≤ 10000 * j.val := by
      rw [hwval, hjval]
      have hp_ub : profit.val ≤ 10000 * i.val := hpub
      push_cast
      nlinarith [hgain_le, hp_ub]
    have hprofitw_ub1e9 : w.val ≤ 1000000000 := by
      have : w.val ≤ 10000 * n.val := le_trans hprofitw_ub (by nlinarith [hn30])
      nlinarith [hn30]
    have hrec := ih w n j (by omega) hprofitw_lb hprofitw_ub hlen hlen_hi helt (by rw [hjval]; omega) hj_le
    obtain ⟨r, hr, hrval⟩ := hrec
    refine ⟨r, ?_, ?_⟩
    · calc max_profit_loop prices profit n i
          = max_profit_loop.body prices n profit i >>= fun r =>
              match r with
              | ControlFlow.cont (p, j) => max_profit_loop prices p n j
              | ControlFlow.done p => ok p := loop_step _ _ _ _
        _ = ok (cont (w, j)) >>= fun r =>
              match r with
              | ControlFlow.cont (p, j) => max_profit_loop prices p n j
              | ControlFlow.done p => ok p := by rw [hbody]
        _ = max_profit_loop prices w n j := by
              rw [bind_tc_ok]
        _ = ok r := hr
    · rw [hrval, hwval]
      -- T prices n.val i.val = gain_i + T prices n.val j.val, j.val = i.val+1
      have hTsucc : T prices n.val i.val
          = max (P prices i.val - P prices (i.val - 1)) 0 + T prices n.val (i.val + 1) := by
        apply T_succ
        omega
      have hj1 : T prices n.val j.val = T prices n.val (i.val + 1) := by rw [hjval]
      have hPeq : P prices i.val = (prices.val.get ⟨i.val, hi_lt_len⟩).val := by
        unfold P; rw [dif_pos hi_lt_len]
      have hPeq1 : P prices (i.val - 1) = (prices.val.get ⟨i.val - 1, by omega⟩).val := by
        unfold P; rw [dif_pos (by omega)]
      rw [hj1, hTsucc, hPeq, hPeq1]
      ring

end Aegis.MaxProfit.MaxProfitDev

end -- Aegis.MaxProfit.Dev.Characterization

/-!
# Specifications of `Aegis.MaxProfit.max_profit`

LeetCode problem `best-time-to-buy-and-sell-stock-ii`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.MaxProfit

def priceAt (prices : Slice Std.I64) (i : ℕ) : ℤ :=
  if h : i < prices.val.length then (prices.val.get ⟨i, h⟩).val else 0

def refProfit (prices : Slice Std.I64) : ℤ :=
  (List.range (prices.val.length - 1)).foldl
    (fun acc k => acc + max (priceAt prices (k + 1) - priceAt prices k) 0) 0

def adjacentOK : List (ℕ × ℕ) → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => p.2 ≤ q.1 ∧ adjacentOK (q :: rest)

def chainValid (prices : Slice Std.I64) (ps : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ ps, p.1 ≤ p.2 ∧ p.2 < prices.val.length) ∧ adjacentOK ps

def chainProfit (prices : Slice Std.I64) (ps : List (ℕ × ℕ)) : ℤ :=
  (ps.map (fun p => priceAt prices p.2 - priceAt prices p.1)).sum

/-- Whenever max_profit(prices) returns a result r, r = sum over i from 1 to len(prices)-1 of max(prices[i] - prices[i-1], 0). When len(prices)=1 this is the empty sum and equals 0.
  Preconditions: 1 <= len(prices) <= 30000 and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
theorem spec_1 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000) :
    ∀ r, Aegis.MaxProfit.max_profit prices = ok r → r.val = refProfit prices := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r → r.val = refProfit prices) := by
  sorry

/-- For every prices satisfying the preconditions, max_profit(prices) returns a result r; it does not fail, panic, or overflow.
  Preconditions: 1 <= len(prices) <= 30000 and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
theorem spec_2 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000) :
    ∃ r, Aegis.MaxProfit.max_profit prices = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000), ∃ r, Aegis.MaxProfit.max_profit prices = ok r) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, 0 <= r <= 10000 * (len(prices) - 1).
  Preconditions: 1 <= len(prices) <= 30000 and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
theorem spec_3 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000) :
    ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      0 ≤ r.val ∧ r.val ≤ 10000 * ((prices.val.length : ℤ) - 1) := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      0 ≤ r.val ∧ r.val ≤ 10000 * ((prices.val.length : ℤ) - 1)) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, r = 0 if and only if for every i with 0 <= i < len(prices)-1, prices[i+1] <= prices[i].
  Preconditions: 1 <= len(prices) <= 30000 and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
theorem spec_4 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000) :
    ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      (r.val = 0 ↔ ∀ i, i + 1 < prices.val.length → priceAt prices (i + 1) ≤ priceAt prices i) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      (r.val = 0 ↔ ∀ i, i + 1 < prices.val.length → priceAt prices (i + 1) ≤ priceAt prices i)) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, r = prices[len(prices)-1] - prices[0].
  Preconditions: 1 <= len(prices) <= 30000; for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000; and for every i with 0 <= i < len(prices)-1, prices[i] <= prices[i+1]. -/
theorem spec_5 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000)
    (hmono : ∀ i, i + 1 < prices.val.length → priceAt prices i ≤ priceAt prices (i + 1)) :
    ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      r.val = priceAt prices (prices.val.length - 1) - priceAt prices 0 := by
  intro r hr
  -- Unfold `max_profit` to the loop invocation.
  have hloop : Aegis.MaxProfit.max_profit_loop prices 0#i64 (Slice.len prices) 1#usize = ok r := hr
  -- Length facts.
  have hlenval : (Slice.len prices).val = prices.val.length := Slice.len_val prices
  have h1u : (1#usize).val = 1 := rfl
  have h0i : (0#i64).val = 0 := rfl
  have helt : ∀ (k : ℕ) (hk : k < prices.val.length),
      0 ≤ (prices.val.get ⟨k, hk⟩).val ∧ (prices.val.get ⟨k, hk⟩).val ≤ 10000 := by
    intro k hk
    have hb := hbounds k hk
    have hval : priceAt prices k = (prices.val.get ⟨k, hk⟩).val := by
      unfold priceAt; rw [dif_pos hk]
    rw [hval] at hb
    exact ⟨hb.1, hb.2⟩
  -- Apply the characterization with `steps = length - 1`.
  obtain ⟨r', hr', hr'val⟩ :=
    Aegis.MaxProfit.MaxProfitDev.loop_charm prices (prices.val.length - 1)
      (0#i64) (Slice.len prices) (1#usize)
      (by rw [hlenval, h1u]; omega)
      (by rw [h0i])
      (by rw [h0i, h1u]; norm_num)
      (by rw [hlenval])
      hlen_hi
      helt
      (by rw [h1u])
      (by rw [hlenval, h1u]; omega)
  -- The loop result is `r`.
  have heq : r' = r := by
    have h1 : (ok r' : Result Std.I64) = ok r := by rw [← hr', hloop]
    exact Result.ok.injEq.mp h1
  -- Compute the value.
  rw [← heq, hr'val]
  have hmonoP : ∀ i, i + 1 < prices.val.length →
      Aegis.MaxProfit.MaxProfitDev.P prices i ≤ Aegis.MaxProfit.MaxProfitDev.P prices (i + 1) := by
    intro i hi
    have := hmono i hi
    simpa [Aegis.MaxProfit.MaxProfitDev.P, priceAt] using this
  have hTval : Aegis.MaxProfit.MaxProfitDev.T prices (Slice.len prices).val (1#usize).val
      = Aegis.MaxProfit.MaxProfitDev.P prices ((Slice.len prices).val - 1)
        - Aegis.MaxProfit.MaxProfitDev.P prices 0 := by
    have := Aegis.MaxProfit.MaxProfitDev.T_telescope prices (Slice.len prices).val
      (by rw [hlenval]) hmonoP 1 (by norm_num) (by rw [hlenval]; omega)
    simpa using this
  have h0 : (0#i64).val = 0 := rfl
  rw [hTval, h0, hlenval, zero_add]
  rfl

theorem spec_5_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000)
    (hmono : ∀ i, i + 1 < prices.val.length → priceAt prices i ≤ priceAt prices (i + 1)), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      r.val = priceAt prices (prices.val.length - 1) - priceAt prices 0) := by
  sorry

/-- Whenever max_profit(prices) returns r and max_profit(prices2) returns r2, we have r = r2.
  Preconditions: 1 <= len(prices) <= 30000; for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. Let c be an integer and let prices2 be the array of the same length with prices2[i] = prices[i] + c for every i. Assume that for every i, 0 <= prices2[i] <= 10000, so prices2 also satisfies the problem constraints. -/
theorem spec_6 (prices prices2 : Slice Std.I64) (c : ℤ)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000)
    (hlen2 : prices2.val.length = prices.val.length)
    (hshift : ∀ i, i < prices.val.length → priceAt prices2 i = priceAt prices i + c)
    (hbounds2 : ∀ i, i < prices2.val.length → 0 ≤ priceAt prices2 i ∧ priceAt prices2 i ≤ 10000) :
    ∀ r r2, Aegis.MaxProfit.max_profit prices = ok r →
      Aegis.MaxProfit.max_profit prices2 = ok r2 → r.val = r2.val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (prices prices2 : Slice Std.I64) (c : ℤ)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000)
    (hlen2 : prices2.val.length = prices.val.length)
    (hshift : ∀ i, i < prices.val.length → priceAt prices2 i = priceAt prices i + c)
    (hbounds2 : ∀ i, i < prices2.val.length → 0 ≤ priceAt prices2 i ∧ priceAt prices2 i ≤ 10000), ∀ r r2, Aegis.MaxProfit.max_profit prices = ok r →
      Aegis.MaxProfit.max_profit prices2 = ok r2 → r.val = r2.val) := by
  sorry

/-- Whenever max_profit(prices) returns r and max_profit(prices2) returns r2, we have r2 = k * r.
  Preconditions: 1 <= len(prices) <= 30000; for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. Let k be a nonnegative integer and let prices2 be the array of the same length with prices2[i] = k * prices[i] for every i. Assume that for every i, 0 <= prices2[i] <= 10000, so prices2 also satisfies the problem constraints. -/
theorem spec_7 (prices prices2 : Slice Std.I64) (k : ℕ)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000)
    (hlen2 : prices2.val.length = prices.val.length)
    (hscale : ∀ i, i < prices.val.length → priceAt prices2 i = (k : ℤ) * priceAt prices i)
    (hbounds2 : ∀ i, i < prices2.val.length → 0 ≤ priceAt prices2 i ∧ priceAt prices2 i ≤ 10000) :
    ∀ r r2, Aegis.MaxProfit.max_profit prices = ok r →
      Aegis.MaxProfit.max_profit prices2 = ok r2 → r2.val = (k : ℤ) * r.val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (prices prices2 : Slice Std.I64) (k : ℕ)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000)
    (hlen2 : prices2.val.length = prices.val.length)
    (hscale : ∀ i, i < prices.val.length → priceAt prices2 i = (k : ℤ) * priceAt prices i)
    (hbounds2 : ∀ i, i < prices2.val.length → 0 ≤ priceAt prices2 i ∧ priceAt prices2 i ≤ 10000), ∀ r r2, Aegis.MaxProfit.max_profit prices = ok r →
      Aegis.MaxProfit.max_profit prices2 = ok r2 → r2.val = (k : ℤ) * r.val) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, for every b and s with 0 <= b <= s < len(prices), prices[s] - prices[b] <= r.
  Preconditions: 1 <= len(prices) <= 30000 and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
theorem spec_8 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000) :
    ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      ∀ b s : ℕ, b ≤ s → s < prices.val.length →
        priceAt prices s - priceAt prices b ≤ r.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      ∀ b s : ℕ, b ≤ s → s < prices.val.length →
        priceAt prices s - priceAt prices b ≤ r.val) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, there exists a finite sequence of pairs (b_j, s_j) for j = 0, ..., m-1 with m >= 0 such that for every j, 0 <= b_j <= s_j < len(prices), for every j with 0 <= j < m-1 we have s_j <= b_{j+1}, and sum over j of (prices[s_j] - prices[b_j]) = r. The empty sequence m=0 has profit 0.
  Preconditions: 1 <= len(prices) <= 30000 and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
theorem spec_9 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000) :
    ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      ∃ ps : List (ℕ × ℕ), chainValid prices ps ∧ chainProfit prices ps = r.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      ∃ ps : List (ℕ × ℕ), chainValid prices ps ∧ chainProfit prices ps = r.val) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, for every finite sequence of pairs (b_j, s_j) for j = 0, ..., m-1 with m >= 0 satisfying for every j 0 <= b_j <= s_j < len(prices) and for every j with 0 <= j < m-1 s_j <= b_{j+1}, the total profit sum over j of (prices[s_j] - prices[b_j]) is at most r.
  Preconditions: 1 <= len(prices) <= 30000 and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
theorem spec_10 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000) :
    ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      ∀ ps : List (ℕ × ℕ), chainValid prices ps → chainProfit prices ps ≤ r.val := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      ∀ ps : List (ℕ × ℕ), chainValid prices ps → chainProfit prices ps ≤ r.val) := by
  sorry

end AegisSpec.MaxProfit
