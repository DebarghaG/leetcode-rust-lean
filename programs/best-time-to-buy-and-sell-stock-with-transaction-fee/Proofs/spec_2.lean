import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_2` (best-time-to-buy-and-sell-stock-with-transaction-fee).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.MaxProfit.max_profit`

LeetCode problem `best-time-to-buy-and-sell-stock-with-transaction-fee`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
  open Aegis.MaxProfit (max_profit)

  namespace AegisSpec.MaxProfit


  /-- The monadic increment on `Usize` scalars succeeds when the successor is
      below the word size, and the value is the successor. -/
  theorem usize_succ_result (i : Std.Usize)
      (hi : (i : Nat) + 1 < 2 ^ 32) :
      ∃ v : Std.Usize, (i + (1#usize) : Result Std.Usize) = ok v ∧ (v : Nat) = (i : Nat) + 1 := by
    have hnb : Aeneas.Std.UScalarTy.Usize.numBits = 32 ∨
        Aeneas.Std.UScalarTy.Usize.numBits = 64 := by
      have := System.Platform.numBits_eq
      simpa [show (Aeneas.Std.UScalarTy.Usize.numBits) = System.Platform.numBits from rfl] using this
    have hb1 : ((1#usize : Std.Usize) : Nat) = 1 := rfl
    have hb : Aeneas.Std.UScalar.check_bounds (Aeneas.Std.UScalarTy.Usize)
        ((i : Nat) + ((1#usize : Std.Usize) : Nat)) = true := by
      unfold Aeneas.Std.UScalar.check_bounds
      rw [decide_eq_true_eq]
      rcases hnb with h | h <;> rw [h] <;> rw [hb1] <;> omega
    refine ⟨⟨(i : Nat) + 1, ?_⟩, ?_, ?_⟩
    · rcases hnb with h | h
      · rw [h]; exact hi
      · rw [h]
        exact lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    · show Aeneas.Std.UScalar.add i (1#usize) = _
      unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
      rw [dite_eq_left hb]
      rfl
    · rfl

  /-- The monadic `+` on `I64` scalars succeeds whenever the result is in the
      `I64` range, and the value is the sum. -/
  theorem scalar_add_ok (a b : Std.I64)
      (hlo : -9223372036854775808 ≤ a.val + b.val)
      (hhi : a.val + b.val < 9223372036854775808) :
      ∃ v : Std.I64, (a + b : Result Std.I64) = ok v ∧ v.val = a.val + b.val := by
    have hb : Aeneas.Std.IScalar.check_bounds (Aeneas.Std.IScalarTy.I64) (a.val + b.val) = true := by
      unfold Aeneas.Std.IScalar.check_bounds
      rw [decide_eq_true_eq]
      have h64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
      rw [h64]; omega
    refine ⟨Aeneas.Std.IScalar.ofIntCore (a.val + b.val) ⟨by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega, by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega⟩, ?_, ?_⟩
    · show Aeneas.Std.IScalar.add a b = _
      unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
      rw [dif_pos hb]
      rfl
    · simp only [Aeneas.Std.IScalar.ofInt_val_eq]

  /-- The monadic `-` on `I64` scalars succeeds whenever the result is in the
      `I64` range. -/
  theorem scalar_sub_ok (a b : Std.I64)
      (hlo : -9223372036854775808 ≤ a.val - b.val)
      (hhi : a.val - b.val < 9223372036854775808) :
      ∃ v : Std.I64, (a - b : Result Std.I64) = ok v ∧ v.val = a.val - b.val := by
    have hb : Aeneas.Std.IScalar.check_bounds (Aeneas.Std.IScalarTy.I64) (a.val - b.val) = true := by
      unfold Aeneas.Std.IScalar.check_bounds
      rw [decide_eq_true_eq]
      have h64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
      rw [h64]; omega
    refine ⟨Aeneas.Std.IScalar.ofIntCore (a.val - b.val) ⟨by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega, by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega⟩, ?_, ?_⟩
    · show Aeneas.Std.IScalar.sub a b = _
      unfold Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
      rw [dif_pos hb]
      rfl
    · simp only [Aeneas.Std.IScalar.ofInt_val_eq]

  /-- The monadic negation on `I64` scalars succeeds whenever the negated value
      is in the `I64` range. -/
  theorem scalar_neg_ok (a : Std.I64)
      (hlo : -9223372036854775808 ≤ -a.val)
      (hhi : -a.val < 9223372036854775808) :
      ∃ v : Std.I64, (-.a : Result Std.I64) = ok v ∧ v.val = -a.val := by
    have hb : Aeneas.Std.IScalar.check_bounds (Aeneas.Std.IScalarTy.I64) (-a.val) = true := by
      unfold Aeneas.Std.IScalar.check_bounds
      rw [decide_eq_true_eq]
      have h64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
      rw [h64]; omega
    refine ⟨Aeneas.Std.IScalar.ofIntCore (-a.val) ⟨by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega, by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega⟩, ?_, ?_⟩
    · show Aeneas.Std.IScalar.neg a = _
      unfold Aeneas.Std.IScalar.neg Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
      rw [dif_pos hb]
      rfl
    · simp only [Aeneas.Std.IScalar.ofInt_val_eq]

  /-- Accessing a slice at an in-bounds `Usize` index via `index_usize` returns `ok`. -/
  theorem slice_index_usize_eq_ok {α : Type u} (v : Slice α) (i : Std.Usize)
      (h : (i : Nat) < v.val.length) :
      v.index_usize i = ok (v.val.get ⟨(i : Nat), h⟩) := by
    unfold Aeneas.Std.Slice.index_usize
    have hget : v[i]? = some (v.val.get ⟨(i : Nat), h⟩) := by
      exact getElem?_pos v.val (i : Nat) h
    rw [hget]

  structure Trade where

    buy : Nat

    sell : Nat

  def TradesOrdered : List Trade → Prop
    | [] => True
    | [_] => True
    | t₁ :: t₂ :: ts => t₁.sell < t₂.buy ∧ TradesOrdered (t₂ :: ts)

  def IsTradeSeq (n : Nat) (T : List Trade) : Prop :=
    (∀ t ∈ T, t.buy < t.sell ∧ t.sell < n) ∧ TradesOrdered T

  def priceAt (p : List Int) (i : Nat) : Int := p.getD i 0

  def netProfit (p : List Int) (fee : Int) (T : List Trade) : Int :=
    (T.map (fun t => priceAt p t.sell - priceAt p t.buy - fee)).sum

  def riseSum (p : List Int) : Int :=
    ((p.zip p.tail).map (fun q => max 0 (q.2 - q.1))).sum

  def maxPrice (p : List Int) : Int := p.max?.getD 0

  def minPrice (p : List Int) : Int := p.min?.getD 0

  /-- Let n = len(prices). A trade sequence is a finite sequence ((b_1,s_1),...,(b_k,s_k)) with k >= 0 such that for every j with 1 <= j <= k, 0 <= b_j < s_j < n, and for every j with 1 <= j < k, s_j < b_{j+1}. Its net profit is sum_{j=1}^k (prices[s_j] - prices[b_j] - fee), and the empty sequence has net profit 0. The function returns a result r and r is the maximum net profit over all such trade sequences.
    Preconditions: len(prices) >= 1 and len(prices) <= 50000; for every i with 0 <= i < len(prices), 1 <= prices[i] < 50000; 0 <= fee < 50000. -/
  theorem spec_1 (prices : Slice Std.I64) (fee : Std.I64)
      (hlen_pos : 1 ≤ prices.val.length)
      (hlen_le : prices.val.length ≤ 50000)
      (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
        1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
      (hfee_lo : 0 ≤ fee.val)
      (hfee_hi : fee.val < 50000) :
      ∃ r : Std.I64,
        max_profit prices fee = ok r ∧
        (∃ T : List Trade,
          IsTradeSeq prices.val.length T ∧
          r.val = netProfit (prices.val.map (fun x => x.val)) fee.val T) ∧
        (∀ T : List Trade,
          IsTradeSeq prices.val.length T →
          netProfit (prices.val.map (fun x => x.val)) fee.val T ≤ r.val) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (prices : Slice Std.I64) (fee : Std.I64)
        (hlen_pos : 1 ≤ prices.val.length)
        (hlen_le : prices.val.length ≤ 50000)
        (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
          1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
        (hfee_lo : 0 ≤ fee.val)
        (hfee_hi : fee.val < 50000), ∃ r : Std.I64,
          max_profit prices fee = ok r ∧
          (∃ T : List Trade,
            IsTradeSeq prices.val.length T ∧
            r.val = netProfit (prices.val.map (fun x => x.val)) fee.val T) ∧
          (∀ T : List Trade,
            IsTradeSeq prices.val.length T →
            netProfit (prices.val.map (fun x => x.val)) fee.val T ≤ r.val)) := by
    sorry

  set_option maxHeartbeats 1000000 in
  /-- The function returns a result r for every input satisfying the preconditions; it does not fail because of arithmetic overflow, out-of-bounds access, or panic.
    Preconditions: len(prices) >= 1 and len(prices) <= 50000; for every i with 0 <= i < len(prices), 1 <= prices[i] < 50000; 0 <= fee < 50000. -/
  theorem max_profit_loop_ok (prices : Slice Std.I64) (fee : Std.I64)
      (hlen_le : prices.val.length ≤ 50000)
      (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
        1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
      (hfee_lo : 0 ≤ fee.val)
      (hfee_hi : fee.val < 50000) :
    ∀ (m : Nat) (n : Std.Usize) (cash hold : Std.I64) (i : Std.Usize),
      (n : Nat) ≤ prices.val.length →
      (n : Nat) - (i : Nat) = m →
      (-(((i : Nat) : Int) * 50000) ≤ hold.val ∧ hold.val ≤ ((i : Nat) : Int) * 50000) →
      (-(((i : Nat) : Int) * 50000) ≤ cash.val ∧ cash.val ≤ ((i : Nat) : Int) * 50000) →
      ∃ r : Std.I64, Aegis.MaxProfit.max_profit_loop prices fee n cash hold i = ok r := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro n cash hold i hle hm hhold hcash
      unfold Aegis.MaxProfit.max_profit_loop Aegis.MaxProfit.max_profit_loop.body
      rw [loop.eq_1]
      dsimp only
      by_cases hn : i < n
      · -- continue case
        have hcn : (i : Nat) < (n : Nat) := hn
        have hci : (i : Nat) < prices.val.length := lt_of_lt_of_le hcn hle
        have hin64 : ((i : Nat) : Int) ≤ 50000 := by
          have : (n : Nat) ≤ 50000 := le_trans hle hlen_le
          omega
        have hlo : -9223372036854775808 ≤ ((i : Nat) : Int) * 50000 := by nlinarith
        -- price bounds
        obtain ⟨hp_lo, hp_hi⟩ := hprices i hci
        set p : Std.I64 := prices.val.get ⟨(i : Nat), hci⟩ with hp_def
        simp only [hn, if_true, slice_index_usize_eq_ok prices i hci]
        -- value bounds for intermediate computations
        have hp_lo' : (1 : Int) ≤ p.val := hp_lo
        have hp_hi' : p.val < 50000 := hp_hi
        -- reduce the monadic add/sub to ok with known values
        obtain ⟨w_i1, hw_i1_eq, hw_i1_val⟩ := scalar_add_ok hold p
          (by nlinarith [hhold.1, hhold.2]) (by nlinarith [hhold.2, hp_hi'])
        obtain ⟨w_sv, hw_sv_eq, hw_sv_val⟩ := scalar_sub_ok w_i1 fee
          (by rw [hw_i1_val]; nlinarith [hhold.1, hhold.2, hp_hi', hfee_hi])
          (by rw [hw_i1_val]; nlinarith [hhold.2, hp_hi', hfee_lo])
        obtain ⟨w_bv, hw_bv_eq, hw_bv_val⟩ := scalar_sub_ok cash p
          (by nlinarith [hcash.1, hp_hi']) (by nlinarith [hcash.2, hp_lo'])
        -- reduce all monadic binds in the inner do-block
        simp only [bind_ok, ← hp_def, hw_i1_eq, hw_sv_eq, hw_bv_eq]
        by_cases hc : w_sv > cash <;> by_cases hb : w_bv > hold <;>
          simp only [hc, hb, if_true, if_false, bind_ok]
        · -- w_sv > cash, w_bv > hold: cont (w_sv, w_bv, i+1)
          obtain ⟨i2, hi2_eq, hi2_val⟩ := usize_succ_result i (by omega)
          have hcast : (((i : Nat) + 1 : ℕ) : Int) = ((i : Nat) : Int) + 1 := by push_cast; ring
          rw [hi2_eq]
          simp only [bind_ok]
          refine ih (m - 1) (by omega) n w_sv w_bv i2 hle (by rw [hi2_val]; omega)
            ⟨by rw [hi2_val, hcast]; nlinarith [hhold.1, hhold.2, hp_hi', hfee_hi, hc],
             by rw [hi2_val, hcast]; nlinarith [hhold.2, hp_hi', hfee_lo, hc]⟩
            ⟨by rw [hi2_val, hcast]; nlinarith [hcash.1, hp_hi', hb],
             by rw [hi2_val, hcast]; nlinarith [hcash.2, hp_lo', hb]⟩
        · -- w_sv > cash, w_bv ≤ hold: cont (w_sv, hold, i+1)
          obtain ⟨i2, hi2_eq, hi2_val⟩ := usize_succ_result i (by omega)
          have hcast : (((i : Nat) + 1 : ℕ) : Int) = ((i : Nat) : Int) + 1 := by push_cast; ring
          rw [hi2_eq]
          simp only [bind_ok]
          refine ih (m - 1) (by omega) n w_sv hold i2 hle (by rw [hi2_val]; omega)
            ⟨by rw [hi2_val]; nlinarith [hhold.1, hhold.2, hp_hi', hfee_hi, hc],
             by rw [hi2_val]; nlinarith [hhold.2, hp_hi', hfee_lo, hc]⟩
            ⟨by rw [hi2_val]; nlinarith [hcash.1, hp_hi', hb],
             by rw [hi2_val]; nlinarith [hcash.2, hp_lo', hb]⟩
        · -- w_sv ≤ cash, w_bv > hold: cont (cash, w_bv, i+1)
          obtain ⟨i2, hi2_eq, hi2_val⟩ := usize_succ_result i (by omega)
          have hcast : (((i : Nat) + 1 : ℕ) : Int) = ((i : Nat) : Int) + 1 := by push_cast; ring
          rw [hi2_eq]
          simp only [bind_ok]
          refine ih (m - 1) (by omega) n cash w_bv i2 hle (by rw [hi2_val]; omega)
            ⟨by rw [hi2_val]; nlinarith [hhold.1, hhold.2, hp_hi', hfee_hi, hc],
             by rw [hi2_val]; nlinarith [hhold.2, hp_hi', hfee_lo, hc]⟩
            ⟨by rw [hi2_val]; nlinarith [hcash.1, hp_hi', hb],
             by rw [hi2_val]; nlinarith [hcash.2, hp_lo', hb]⟩
        · -- w_sv ≤ cash, w_bv ≤ hold: cont (cash, hold, i+1)
          obtain ⟨i2, hi2_eq, hi2_val⟩ := usize_succ_result i (by omega)
          have hcast : (((i : Nat) + 1 : ℕ) : Int) = ((i : Nat) : Int) + 1 := by push_cast; ring
          rw [hi2_eq]
          simp only [bind_ok]
          refine ih (m - 1) (by omega) n cash hold i2 hle (by rw [hi2_val]; omega)
            ⟨by rw [hi2_val]; nlinarith [hhold.1, hhold.2, hp_hi', hfee_hi, hc],
             by rw [hi2_val]; nlinarith [hhold.2, hp_hi', hfee_lo, hc]⟩
            ⟨by rw [hi2_val]; nlinarith [hcash.1, hp_hi', hb],
             by rw [hi2_val]; nlinarith [hcash.2, hp_lo', hb]⟩
      · -- done case
        refine ⟨cash, ?_⟩
        simp only [hn, if_false, bind_ok]

  theorem spec_2 (prices : Slice Std.I64) (fee : Std.I64)
      (hlen_pos : 1 ≤ prices.val.length)
      (hlen_le : prices.val.length ≤ 50000)
      (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
        1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
      (hfee_lo : 0 ≤ fee.val)
      (hfee_hi : fee.val < 50000) :
      ∃ r : Std.I64, max_profit prices fee = ok r := by
    -- The length is nonzero, so the `if` condition is false.
    have hcond : ¬ (prices.len = 0#usize) := by
      intro hc
      have hlval : (prices.len).val = prices.val.length := rfl
      have hzval : (0#usize : Std.Usize).val = 0 := rfl
      have hval : (prices.len).val = (0#usize : Std.Usize).val := congrArg (fun x => x.val) hc
      rw [hlval, hzval] at hval
      omega
    simp only [max_profit]
    rw [if_neg hcond]
    -- else branch: reduce the two preliminary binds
    have h0 : (0 : Nat) < prices.val.length := by omega
    have h1u : ((1#usize : Std.Usize) : Nat) = 1 := rfl
    -- reduce index_usize at 0
    have hidx : Slice.index_usize prices 0#usize
        = ok (prices.val.get ⟨0, h0⟩) := by
      exact slice_index_usize_eq_ok prices 0#usize h0
    simp only [bind_ok, hidx]
    set p0 : Std.I64 := prices.val.get ⟨0, h0⟩ with hp0_def
    -- negation bound
    obtain ⟨hp0_lo, hp0_hi⟩ := hprices 0 h0
    have hp0_lo' : (1 : Int) ≤ p0.val := hp0_lo
    have hp0_hi' : p0.val < 50000 := hp0_hi
    obtain ⟨hneg, hneg_eq, hneg_val⟩ := scalar_neg_ok p0
        (by nlinarith [hp0_lo', hp0_hi']) (by nlinarith [hp0_lo', hp0_hi'])
    simp only [bind_ok, hneg_eq]
    -- apply the loop totality lemma
    refine max_profit_loop_ok prices fee hlen_le hprices hfee_lo hfee_hi
      (prices.val.length - 1) (Slice.len prices) (0#i64) hneg 1#usize ?_ ?_ ?_ ?_
    · rfl
    · have hl : ((Slice.len prices : Std.Usize) : Nat) = prices.val.length := rfl
      omega
    · have h1c : (((1#usize : Std.Usize) : Nat) : Int) = 1 := by rw [h1u]; rfl
      rw [hneg_val, h1c]
      constructor <;> nlinarith [hp0_lo', hp0_hi']
    · have h1c : (((1#usize : Std.Usize) : Nat) : Int) = 1 := by rw [h1u]; rfl
      have hz0 : (0#i64 : Std.I64).val = 0 := rfl
      rw [h1c]
      constructor <;> nlinarith [hz0]

  theorem spec_2_neg :
      ¬ (∀ (prices : Slice Std.I64) (fee : Std.I64)
        (hlen_pos : 1 ≤ prices.val.length)
        (hlen_le : prices.val.length ≤ 50000)
        (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
          1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
        (hfee_lo : 0 ≤ fee.val)
        (hfee_hi : fee.val < 50000), ∃ r : Std.I64, max_profit prices fee = ok r) := by
    sorry

  /-- Whenever the function returns a result r, 0 <= r.
    Preconditions: len(prices) >= 1 and len(prices) <= 50000; for every i with 0 <= i < len(prices), 1 <= prices[i] < 50000; 0 <= fee < 50000. -/
  theorem spec_3 (prices : Slice Std.I64) (fee : Std.I64)
      (hlen_pos : 1 ≤ prices.val.length)
      (hlen_le : prices.val.length ≤ 50000)
      (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
        1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
      (hfee_lo : 0 ≤ fee.val)
      (hfee_hi : fee.val < 50000) :
      ∀ r : Std.I64, max_profit prices fee = ok r → 0 ≤ r.val := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (prices : Slice Std.I64) (fee : Std.I64)
        (hlen_pos : 1 ≤ prices.val.length)
        (hlen_le : prices.val.length ≤ 50000)
        (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
          1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
        (hfee_lo : 0 ≤ fee.val)
        (hfee_hi : fee.val < 50000), ∀ r : Std.I64, max_profit prices fee = ok r → 0 ≤ r.val) := by
    sorry

  /-- Whenever the function returns a result r, r <= sum_{i=0}^{len(prices)-2} max(0, prices[i+1] - prices[i]), where the empty sum is 0 when len(prices)=1 and max(0,x) is x when x>0 and 0 otherwise.
    Preconditions: len(prices) >= 1 and len(prices) <= 50000; for every i with 0 <= i < len(prices), 1 <= prices[i] < 50000; 0 <= fee < 50000. -/
  theorem spec_4 (prices : Slice Std.I64) (fee : Std.I64)
      (hlen_pos : 1 ≤ prices.val.length)
      (hlen_le : prices.val.length ≤ 50000)
      (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
        1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
      (hfee_lo : 0 ≤ fee.val)
      (hfee_hi : fee.val < 50000) :
      ∀ r : Std.I64,
        max_profit prices fee = ok r →
        r.val ≤ riseSum (prices.val.map (fun x => x.val)) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (prices : Slice Std.I64) (fee : Std.I64)
        (hlen_pos : 1 ≤ prices.val.length)
        (hlen_le : prices.val.length ≤ 50000)
        (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
          1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
        (hfee_lo : 0 ≤ fee.val)
        (hfee_hi : fee.val < 50000), ∀ r : Std.I64,
          max_profit prices fee = ok r →
          r.val ≤ riseSum (prices.val.map (fun x => x.val))) := by
    sorry

  /-- Whenever the function returns a result r, r = 0.
    Preconditions: len(prices) >= 1 and len(prices) <= 50000; for every i with 0 <= i < len(prices), 1 <= prices[i] < 50000; 0 <= fee < 50000; for every i with 0 <= i < len(prices)-1, prices[i] >= prices[i+1]. -/
  theorem spec_5 (prices : Slice Std.I64) (fee : Std.I64)
      (hlen_pos : 1 ≤ prices.val.length)
      (hlen_le : prices.val.length ≤ 50000)
      (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
        1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
      (hfee_lo : 0 ≤ fee.val)
      (hfee_hi : fee.val < 50000)
      (hmono : ∀ (i : Nat) (hi : i < prices.val.length - 1),
        (prices.val.get ⟨i + 1, by omega⟩).val ≤ (prices.val.get ⟨i, by omega⟩).val) :
      ∀ r : Std.I64, max_profit prices fee = ok r → r.val = 0 := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (prices : Slice Std.I64) (fee : Std.I64)
        (hlen_pos : 1 ≤ prices.val.length)
        (hlen_le : prices.val.length ≤ 50000)
        (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
          1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
        (hfee_lo : 0 ≤ fee.val)
        (hfee_hi : fee.val < 50000)
        (hmono : ∀ (i : Nat) (hi : i < prices.val.length - 1),
          (prices.val.get ⟨i + 1, by omega⟩).val ≤ (prices.val.get ⟨i, by omega⟩).val), ∀ r : Std.I64, max_profit prices fee = ok r → r.val = 0) := by
    sorry

  /-- The function returns a result r and r = 0.
    Preconditions: len(prices) >= 1 and len(prices) <= 50000; for every i with 0 <= i < len(prices), 1 <= prices[i] < 50000; 0 <= fee < 50000; let maxP = max_{0 <= i < len(prices)} prices[i] and minP = min_{0 <= i < len(prices)} prices[i]; fee >= maxP - minP. -/
  theorem spec_6 (prices : Slice Std.I64) (fee : Std.I64)
      (hlen_pos : 1 ≤ prices.val.length)
      (hlen_le : prices.val.length ≤ 50000)
      (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
        1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
      (hfee_lo : 0 ≤ fee.val)
      (hfee_hi : fee.val < 50000)
      (hgap : maxPrice (prices.val.map (fun x => x.val)) -
        minPrice (prices.val.map (fun x => x.val)) ≤ fee.val) :
      ∃ r : Std.I64, max_profit prices fee = ok r ∧ r.val = 0 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (prices : Slice Std.I64) (fee : Std.I64)
        (hlen_pos : 1 ≤ prices.val.length)
        (hlen_le : prices.val.length ≤ 50000)
        (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
          1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
        (hfee_lo : 0 ≤ fee.val)
        (hfee_hi : fee.val < 50000)
        (hgap : maxPrice (prices.val.map (fun x => x.val)) -
          minPrice (prices.val.map (fun x => x.val)) ≤ fee.val), ∃ r : Std.I64, max_profit prices fee = ok r ∧ r.val = 0) := by
    sorry

  /-- The function returns a result r and r = sum_{i=0}^{len(prices)-2} max(0, prices[i+1] - prices[i]), where the empty sum is 0 when len(prices)=1.
    Preconditions: len(prices) >= 1 and len(prices) <= 50000; for every i with 0 <= i < len(prices), 1 <= prices[i] < 50000; fee = 0. -/
  theorem spec_7 (prices : Slice Std.I64) (fee : Std.I64)
      (hlen_pos : 1 ≤ prices.val.length)
      (hlen_le : prices.val.length ≤ 50000)
      (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
        1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
      (hfee : fee.val = 0) :
      ∃ r : Std.I64,
        max_profit prices fee = ok r ∧
        r.val = riseSum (prices.val.map (fun x => x.val)) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (prices : Slice Std.I64) (fee : Std.I64)
        (hlen_pos : 1 ≤ prices.val.length)
        (hlen_le : prices.val.length ≤ 50000)
        (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
          1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
        (hfee : fee.val = 0), ∃ r : Std.I64,
          max_profit prices fee = ok r ∧
          r.val = riseSum (prices.val.map (fun x => x.val))) := by
    sorry

  /-- Whenever the function returns a result r, there exists a trade sequence T = ((b_1,s_1),...,(b_k,s_k)) with k >= 0, 0 <= b_j < s_j < len(prices) for all j, and s_j < b_{j+1} for all j < k, such that T has net profit r and every transaction (b_j,s_j) in T satisfies prices[s_j] - prices[b_j] - fee > 0.
    Preconditions: len(prices) >= 1 and len(prices) <= 50000; for every i with 0 <= i < len(prices), 1 <= prices[i] < 50000; 0 <= fee < 50000. -/
  theorem spec_8 (prices : Slice Std.I64) (fee : Std.I64)
      (hlen_pos : 1 ≤ prices.val.length)
      (hlen_le : prices.val.length ≤ 50000)
      (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
        1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
      (hfee_lo : 0 ≤ fee.val)
      (hfee_hi : fee.val < 50000) :
      ∀ r : Std.I64,
        max_profit prices fee = ok r →
        ∃ T : List Trade,
          IsTradeSeq prices.val.length T ∧
          r.val = netProfit (prices.val.map (fun x => x.val)) fee.val T ∧
          (∀ t ∈ T,
            0 < priceAt (prices.val.map (fun x => x.val)) t.sell -
              priceAt (prices.val.map (fun x => x.val)) t.buy - fee.val) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (prices : Slice Std.I64) (fee : Std.I64)
        (hlen_pos : 1 ≤ prices.val.length)
        (hlen_le : prices.val.length ≤ 50000)
        (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
          1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
        (hfee_lo : 0 ≤ fee.val)
        (hfee_hi : fee.val < 50000), ∀ r : Std.I64,
          max_profit prices fee = ok r →
          ∃ T : List Trade,
            IsTradeSeq prices.val.length T ∧
            r.val = netProfit (prices.val.map (fun x => x.val)) fee.val T ∧
            (∀ t ∈ T,
              0 < priceAt (prices.val.map (fun x => x.val)) t.sell -
                priceAt (prices.val.map (fun x => x.val)) t.buy - fee.val)) := by
    sorry

  /-- Whenever the function returns a result r, for every b and s with 0 <= b < s < len(prices), r >= max(0, prices[s] - prices[b] - fee).
    Preconditions: len(prices) >= 1 and len(prices) <= 50000; for every i with 0 <= i < len(prices), 1 <= prices[i] < 50000; 0 <= fee < 50000. -/
  theorem spec_9 (prices : Slice Std.I64) (fee : Std.I64)
      (hlen_pos : 1 ≤ prices.val.length)
      (hlen_le : prices.val.length ≤ 50000)
      (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
        1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
      (hfee_lo : 0 ≤ fee.val)
      (hfee_hi : fee.val < 50000) :
      ∀ r : Std.I64,
        max_profit prices fee = ok r →
        ∀ (b s : Nat) (hb : b < s) (hs : s < prices.val.length),
          max 0 ((prices.val.get ⟨s, hs⟩).val - (prices.val.get ⟨b, Nat.lt_trans hb hs⟩).val -
            fee.val) ≤ r.val := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (prices : Slice Std.I64) (fee : Std.I64)
        (hlen_pos : 1 ≤ prices.val.length)
        (hlen_le : prices.val.length ≤ 50000)
        (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
          1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
        (hfee_lo : 0 ≤ fee.val)
        (hfee_hi : fee.val < 50000), ∀ r : Std.I64,
          max_profit prices fee = ok r →
          ∀ (b s : Nat) (hb : b < s) (hs : s < prices.val.length),
            max 0 ((prices.val.get ⟨s, hs⟩).val - (prices.val.get ⟨b, Nat.lt_trans hb hs⟩).val -
              fee.val) ≤ r.val) := by
    sorry

  /-- For every pair fee1, fee2 with 0 <= fee1 <= fee2 < 50000, if max_profit(prices, fee1) returns r1 and max_profit(prices, fee2) returns r2, then r2 <= r1.
    Preconditions: len(prices) >= 1 and len(prices) <= 50000; for every i with 0 <= i < len(prices), 1 <= prices[i] < 50000; for every pair of integers fee1, fee2 with 0 <= fee1 <= fee2 < 50000. -/
  theorem spec_10 (prices : Slice Std.I64)
      (hlen_pos : 1 ≤ prices.val.length)
      (hlen_le : prices.val.length ≤ 50000)
      (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
        1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000) :
      ∀ (fee1 fee2 : Std.I64),
        0 ≤ fee1.val → fee1.val ≤ fee2.val → fee2.val < 50000 →
        ∀ (r1 r2 : Std.I64),
          max_profit prices fee1 = ok r1 →
          max_profit prices fee2 = ok r2 →
          r2.val ≤ r1.val := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen_pos : 1 ≤ prices.val.length)
        (hlen_le : prices.val.length ≤ 50000)
        (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
          1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000), ∀ (fee1 fee2 : Std.I64),
          0 ≤ fee1.val → fee1.val ≤ fee2.val → fee2.val < 50000 →
          ∀ (r1 r2 : Std.I64),
            max_profit prices fee1 = ok r1 →
            max_profit prices fee2 = ok r2 →
            r2.val ≤ r1.val) := by
    sorry

  /-- Let q be the slice of the same length as prices with q[i] = prices[i] + c for every i. If max_profit(prices, fee) returns r and max_profit(q, fee) returns r', then r = r'.
    Preconditions: len(prices) >= 1 and len(prices) <= 50000; for every i with 0 <= i < len(prices), 1 <= prices[i] < 50000; 0 <= fee < 50000; c is an integer such that for every i with 0 <= i < len(prices), 1 <= prices[i] + c < 50000. -/
  theorem spec_11 (prices : Slice Std.I64) (fee : Std.I64) (c : Int)
      (hlen_pos : 1 ≤ prices.val.length)
      (hlen_le : prices.val.length ≤ 50000)
      (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
        1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
      (hfee_lo : 0 ≤ fee.val)
      (hfee_hi : fee.val < 50000)
      (hshift : ∀ (i : Nat) (hi : i < prices.val.length),
        1 ≤ (prices.val.get ⟨i, hi⟩).val + c ∧ (prices.val.get ⟨i, hi⟩).val + c < 50000) :
      ∀ (q : Slice Std.I64) (hq : q.val.length = prices.val.length),
        (∀ (i : Nat) (hi : i < q.val.length),
          (q.val.get ⟨i, hi⟩).val = (prices.val.get ⟨i, by omega⟩).val + c) →
        ∀ (r r' : Std.I64),
          max_profit prices fee = ok r →
          max_profit q fee = ok r' →
          r.val = r'.val := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (prices : Slice Std.I64) (fee : Std.I64) (c : Int)
        (hlen_pos : 1 ≤ prices.val.length)
        (hlen_le : prices.val.length ≤ 50000)
        (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
          1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
        (hfee_lo : 0 ≤ fee.val)
        (hfee_hi : fee.val < 50000)
        (hshift : ∀ (i : Nat) (hi : i < prices.val.length),
          1 ≤ (prices.val.get ⟨i, hi⟩).val + c ∧ (prices.val.get ⟨i, hi⟩).val + c < 50000), ∀ (q : Slice Std.I64) (hq : q.val.length = prices.val.length),
          (∀ (i : Nat) (hi : i < q.val.length),
            (q.val.get ⟨i, hi⟩).val = (prices.val.get ⟨i, by omega⟩).val + c) →
          ∀ (r r' : Std.I64),
            max_profit prices fee = ok r →
            max_profit q fee = ok r' →
            r.val = r'.val) := by
    sorry

  end AegisSpec.MaxProfit
