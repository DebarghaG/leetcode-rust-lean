import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_2` (best-time-to-buy-and-sell-stock-ii).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfit.LoopOk

/-!
# Helper lemmas about `Aegis.MaxProfit.max_profit_loop`

These establish that the generated loop always terminates with an `ok` result
when the indices are within bounds, which is what `spec_2` needs.
-/

open Aeneas Aeneas.Std Result ControlFlow Aegis.MaxProfit

namespace AegisMaxProfitLoop

/-- `index_usize` returns `ok` when the index is in bounds. -/
theorem index_ok (prices : Slice Std.I64) (j : Std.Usize) (h : j.val < prices.val.length) :
    Slice.index_usize prices j = ok (prices.val.get ⟨j.val, h⟩) := by
  unfold Slice.index_usize
  have hj : prices[j]? = some (prices.val.get ⟨j.val, h⟩) := by
    show prices.val[j.val]? = some (prices.val.get ⟨j.val, h⟩)
    exact getElem?_pos prices.val j.val h
  rw [hj]

/-- Terminal case: when `i.val = n.val`, the loop returns `ok profit`. -/
theorem loop_term (prices : Slice Std.I64) (profit : Std.I64) (n i : Std.Usize)
    (h : i.val = n.val) :
    max_profit_loop prices profit n i = ok profit := by
  unfold max_profit_loop loop max_profit_loop.body
  have hlt : ¬ (i < n) := by
    intro hc; have hc' : i.val < n.val := hc; omega
  simp only [hlt, ite_false]
  simp only [bind_ok]

/-- `i + 1#usize` returns `ok` with value `i.val + 1`, when no overflow. -/
theorem add_usize_ok (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ z : Std.Usize, i + 1#usize = ok z ∧ z.val = i.val + 1 := by
  refine ⟨⟨i.val + 1, h⟩, ?_, rfl⟩
  show UScalar.add i (1#usize) = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  have hcond : (decide ((i.val) + ((1#usize : Std.Usize).val) < 2 ^ UScalarTy.Usize.numBits) = true) := by
    simp only [decide_eq_true_eq]; simpa using h
  rw [dif_pos hcond]
  rfl

/-- `i - 1#usize` returns `ok` with value `i.val - 1`, when `1 ≤ i.val`. -/
theorem sub_usize_ok (i : Std.Usize) (hi : 1 ≤ i.val) :
    ∃ y : Std.Usize, i - 1#usize = ok y ∧ y.val = i.val - 1 := by
  have hmax : i.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax i
  refine ⟨⟨i.val - 1, by omega⟩, ?_, rfl⟩
  show UScalar.sub i (1#usize) = _
  unfold UScalar.sub
  have hlt : ¬ (i.val < (1#usize : Std.Usize).val) := by simp; omega
  rw [if_neg hlt]
  congr 1
  apply UScalar.val_eq_imp_iff.mpr
  show (BitVec.ofNat UScalarTy.Usize.numBits (i.val - (1#usize : Std.Usize).val)).toNat = i.val - 1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rfl

/-- Monadic subtraction of two `Std.I64` values whose signed values lie in
`[-2^62, 2^62)` returns `ok` (the result is again in `[-2^63, 2^63)`). -/
theorem sub_res_ok (a b : Std.I64)
    (ha : -2^62 ≤ (a:ℤ) ∧ (a:ℤ) < 2^62) (hb : -2^62 ≤ (b:ℤ) ∧ (b:ℤ) < 2^62) :
    ∃ c, (a - b : Result Std.I64) = ok c ∧
      ((c : Std.I64) : ℤ) = (a : ℤ) - (b : ℤ) := by
  have heq : (a - b : Result Std.I64) = IScalar.sub a b := rfl
  rw [heq]
  unfold IScalar.sub IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos]
  · refine ⟨_, rfl, ?_⟩
    exact IScalar.ofInt_val_eq _
  · unfold IScalar.check_bounds
    simp only [decide_eq_true_eq]
    have h64 : IScalarTy.I64.numBits - 1 = 63 := rfl
    rw [h64]; omega

/-- Monadic addition of two `Std.I64` values whose signed values lie in
`[-2^62, 2^62)` returns `ok`. -/
theorem add_res_ok (a b : Std.I64)
    (ha : -2^62 ≤ (a:ℤ) ∧ (a:ℤ) < 2^62) (hb : -2^62 ≤ (b:ℤ) ∧ (b:ℤ) < 2^62) :
    ∃ c, (a + b : Result Std.I64) = ok c ∧
      ((c : Std.I64) : ℤ) = (a : ℤ) + (b : ℤ) := by
  have heq : (a + b : Result Std.I64) = IScalar.add a b := rfl
  rw [heq]
  unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos]
  · refine ⟨_, rfl, ?_⟩
    exact IScalar.ofInt_val_eq _
  · unfold IScalar.check_bounds
    simp only [decide_eq_true_eq]
    have h64 : IScalarTy.I64.numBits - 1 = 63 := rfl
    rw [h64]; omega

/-- The loop always returns `ok` when started from an in-range, positive index,
with a profit that is nonnegative and bounded by `10000 * i.val`. -/
theorem loop_ok (prices : Slice Std.I64) (n : Std.Usize) (hn : n.val = prices.val.length)
    (hlen : prices.val.length ≤ 30000)
    (hpb : ∀ (j : ℕ) (hj : j < prices.val.length),
      0 ≤ ((prices.val.get ⟨j, hj⟩ : Std.I64) : ℤ) ∧
      ((prices.val.get ⟨j, hj⟩ : Std.I64) : ℤ) ≤ 10000) :
    ∀ (m : ℕ) (i : Std.Usize) (profit : Std.I64), 1 ≤ i.val → i.val + m = n.val →
      (0 : ℤ) ≤ ((profit : Std.I64) : ℤ) →
      ((profit : Std.I64) : ℤ) ≤ 10000 * (i.val : ℤ) →
      ∃ r, max_profit_loop prices profit n i = ok r := by
  intro m
  induction m with
  | zero =>
    intro i profit _ h _ _
    exact ⟨profit, loop_term prices profit n i (by omega)⟩
  | succ m IH =>
    intro i profit hi h hpos hbound
    have hlt : i.val < n.val := by omega
    have hi_n : i.val < prices.val.length := by rw [← hn]; exact hlt
    have hmaxn : n.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax n
    obtain ⟨z, hz_eq, hz_val⟩ := add_usize_ok i (by omega)
    obtain ⟨y, hy_eq, hy_val⟩ := sub_usize_ok i hi
    have hi2_n : y.val < prices.val.length := by
      have hlt2 : i.val - 1 < prices.val.length := by omega
      rw [hy_val]; exact hlt2
    -- price values at i and y, in valid range
    have hpi := hpb i.val hi_n
    have hpy := hpb y.val hi2_n
    -- reduce the body
    unfold max_profit_loop loop max_profit_loop.body
    dsimp only
    rw [index_ok prices i hi_n, hy_eq, hz_eq]
    simp only [bind_ok]
    rw [if_pos (show i < n from hlt)]
    rw [index_ok prices y hi2_n]
    simp only [bind_ok]
    -- bounds on the prices, as [-2^62, 2^62)
    have hpi' : -2^62 ≤ ((prices.val.get ⟨i.val, hi_n⟩ : Std.I64) : ℤ) ∧
        ((prices.val.get ⟨i.val, hi_n⟩ : Std.I64) : ℤ) < 2^62 :=
      ⟨by linarith [hpi.1], by linarith [hpi.2]⟩
    have hpy' : -2^62 ≤ ((prices.val.get ⟨y.val, hi2_n⟩ : Std.I64) : ℤ) ∧
        ((prices.val.get ⟨y.val, hi2_n⟩ : Std.I64) : ℤ) < 2^62 :=
      ⟨by linarith [hpy.1], by linarith [hpy.2]⟩
    -- reduce the monadic subtraction
    obtain ⟨c, hc, hc_int⟩ := sub_res_ok (prices.val.get ⟨i.val, hi_n⟩)
      (prices.val.get ⟨y.val, hi2_n⟩) hpi' hpy'
    rw [hc]
    simp only [bind_ok]
    have hc_le : ((c : Std.I64) : ℤ) ≤ 10000 := by
      rw [hc_int]; linarith [hpi.2, hpy.1]
    have hc_ge : (-2^62 : ℤ) ≤ ((c : Std.I64) : ℤ) := by
      rw [hc_int]; linarith [hpi.1, hpy.2]
    -- bounds on profit
    have hi_val_lt : (i.val : ℤ) ≤ 30000 := by
      have : i.val < prices.val.length := hi_n
      omega
    have hprofit_lt : ((profit : Std.I64) : ℤ) < 2^62 := by
      have : ((profit : Std.I64) : ℤ) ≤ 10000 * (i.val : ℤ) := hbound
      nlinarith
    -- now case on the condition
    by_cases hpos_c : (0#i64 : Std.I64) < c
    · -- diff > 0: profit1 = profit + c
      rw [if_pos hpos_c]
      obtain ⟨d, hd, hd_int⟩ := add_res_ok profit c
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      rw [hd]
      simp only [bind_ok]
      -- goal: max_profit_loop prices d n z = ok r
      have hz1n : (1 : ℕ) ≤ z.val := by rw [hz_val]; omega
      have hzval : (z.val : ℤ) = (i.val : ℤ) + 1 := by
        rw [hz_val]; exact_mod_cast (by omega)
      have hc_pos : (0 : ℤ) ≤ ((c : Std.I64) : ℤ) := by
        have h0 : (0#i64 : Std.I64) < c := hpos_c
        have h1 : ((0#i64 : Std.I64) : ℤ) < (c : ℤ) := by exact_mod_cast h0
        have : ((0#i64 : Std.I64) : ℤ) = 0 := by rfl
        rw [this] at h1; exact le_of_lt h1
      obtain ⟨r, hr⟩ := IH z d hz1n (by rw [hz_val]; omega)
        (by rw [hd_int]; linarith) (by
          rw [hd_int]; rw [hzval]; linarith)
      exact ⟨r, hr⟩
    · -- diff ≤ 0: profit1 = profit
      rw [if_neg hpos_c]
      simp only [bind_ok]
      have hz1n : (1 : ℕ) ≤ z.val := by rw [hz_val]; omega
      obtain ⟨r, hr⟩ := IH z profit hz1n (by rw [hz_val]; omega)
        (by exact_mod_cast hpos) (by
          have hzval : (z.val : ℤ) = (i.val : ℤ) + 1 := by
            rw [hz_val]; exact_mod_cast (by omega)
          have : (profit : ℤ) ≤ 10000 * (i.val : ℤ) := hbound
          rw [hzval]; nlinarith)
      exact ⟨r, hr⟩

end AegisMaxProfitLoop

end -- Aegis.MaxProfit.LoopOk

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
  -- price bounds in the form expected by `loop_ok`
  have hpb : ∀ (j : ℕ) (hj : j < prices.val.length),
      0 ≤ ((prices.val.get ⟨j, hj⟩ : Std.I64) : ℤ) ∧
      ((prices.val.get ⟨j, hj⟩ : Std.I64) : ℤ) ≤ 10000 := by
    intro j hj
    have := hbounds j hj
    unfold priceAt at this
    rw [dif_pos hj] at this
    exact this
  -- unfold `max_profit` to the loop invocation
  have hgoal : Aegis.MaxProfit.max_profit prices
      = Aegis.MaxProfit.max_profit_loop prices 0#i64 (Slice.len prices) 1#usize := rfl
  rw [hgoal]
  apply AegisMaxProfitLoop.loop_ok prices (Slice.len prices) rfl hlen_hi hpb
    (m := prices.val.length - 1) (i := 1#usize) (profit := 0#i64)
  · decide
  · have h1 : (1#usize : Std.Usize).val = 1 := rfl
    have h2 : (Slice.len prices).val = prices.val.length := rfl
    rw [h1, h2]; omega
  · decide
  · decide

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
  sorry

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
