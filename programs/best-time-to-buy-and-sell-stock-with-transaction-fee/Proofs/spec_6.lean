import Aegis.MaxProfit.Code.Funs
import Aeneas

/-
Proof of `spec_6` (best-time-to-buy-and-sell-stock-with-transaction-fee).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfit.Correctness

/-!
# Correctness helpers for `max_profit_loop`

We prove that, when no single trade can beat the transaction fee (so the
market is "flat enough"), the loop returns `0`.
-/

set_option maxHeartbeats 1600000

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.MaxProfit

/-- Every member of a nonempty integer list is at most `max?.getD 0`. -/
theorem int_le_max?_getD {l : List Int} (hl : l ≠ []) {a : Int} (ha : a ∈ l) :
    a ≤ l.max?.getD 0 := by
  have hmax : l.max? = some (l.max hl) := List.max?_eq_some_max hl
  rw [hmax]
  simp only [Option.getD_some]
  exact List.le_max_of_mem ha

/-- Every member of a nonempty integer list is bounded above by `max?.getD 0`
when the list maximum is bounded. -/
theorem int_max?_getD_le {l : List Int} (hl : l ≠ []) {b : Int}
    (hb : ∀ x ∈ l, x ≤ b) : l.max?.getD 0 ≤ b := by
  have hmax : l.max? = some (l.max hl) := List.max?_eq_some_max hl
  rw [hmax]
  simp only [Option.getD_some]
  exact (List.max_le_iff hl).mpr hb

/-- Every member of a nonempty integer list is at least `min?.getD 0`. -/
theorem int_min?_getD_le {l : List Int} (hl : l ≠ []) {a : Int} (ha : a ∈ l) :
    l.min?.getD 0 ≤ a := by
  have hmin : l.min? = some (l.min hl) := List.min?_eq_some_min hl
  rw [hmin]
  simp only [Option.getD_some]
  exact List.min_le_of_mem ha

namespace Aegis.MaxProfit

/-- In-bounds indexing of a slice. -/
theorem slice_index_usize_eq_ok {α : Type u} (p : Slice α) (i : Usize)
    (h : i < p.len) : Slice.index_usize p i = ok (p[i]) := by
  unfold Slice.index_usize
  have hlt : (↑i : Nat) < (Slice.val p).length := h
  have key : ((Slice.val p)[(↑i : Nat)]?) = some ((Slice.val p)[(↑i : Nat)]) :=
    getElem?_pos (dom := fun l j => j < l.length) (Slice.val p) (↑i) hlt
  show (match (Slice.val p)[(↑i : Nat)]? with
        | none => fail arrayOutOfBounds
        | some x => ok x) = ok ((Slice.val p)[(↑i : Nat)])
  rw [key]

/-- The unfolding equation for the loop. -/
theorem loop_eq {α : Type u} {β : Type v} (body : α → Result (ControlFlow α β))
    (x : α) :
    loop body x = (do
      let r ← body x
      match r with
        | cont y => loop body y
        | done z => ok z) := by
  conv_lhs => rw [loop]
  rfl

/-- Addition of two `Std.I64` values succeeds (no overflow) when the sum is in
range, returning the explicit sum. -/
theorem i64_add_eq_ok (a b : Std.I64)
    (h : -2^(64 - 1) ≤ a.val + b.val ∧ a.val + b.val < 2^(64 - 1)) :
    a + b = ok (IScalar.ofIntCore (a.val + b.val)
      (by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; exact h)) := by
  show Aeneas.Std.IScalar.add a b = ok (IScalar.ofIntCore (a.val + b.val) _)
  unfold Aeneas.Std.IScalar.add
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  simp only [Aeneas.Std.IScalar.check_bounds,
    show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl, decide_eq_true_eq]
  rw [dif_pos h]
  rfl

/-- Subtraction of two `Std.I64` values succeeds when the difference is in
range, returning the explicit difference. -/
theorem i64_sub_eq_ok (a b : Std.I64)
    (h : -2^(64 - 1) ≤ a.val - b.val ∧ a.val - b.val < 2^(64 - 1)) :
    a - b = ok (IScalar.ofIntCore (a.val - b.val)
      (by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; exact h)) := by
  show Aeneas.Std.IScalar.sub a b = ok (IScalar.ofIntCore (a.val - b.val) _)
  unfold Aeneas.Std.IScalar.sub
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  simp only [Aeneas.Std.IScalar.check_bounds,
    show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl, decide_eq_true_eq]
  rw [dif_pos h]
  rfl

/-- Negation of a `Std.I64` value succeeds (no overflow) when the negation is
in range, returning the explicit negation. -/
theorem i64_neg_eq_ok (a : Std.I64)
    (h : -2^(64 - 1) ≤ -a.val ∧ -a.val < 2^(64 - 1)) :
    Aeneas.Std.IScalar.neg a = ok (IScalar.ofIntCore (-a.val)
      (by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; exact h)) := by
  show Aeneas.Std.IScalar.neg a = ok (IScalar.ofIntCore (-a.val) _)
  unfold Aeneas.Std.IScalar.neg
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  simp only [Aeneas.Std.IScalar.check_bounds,
    show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl, decide_eq_true_eq]
  rw [dif_pos h]
  rfl

/-- If `i.val < 50000` then `i + 1` is a valid `Usize` with value `i.val + 1`. -/
theorem usize_numBits_big (i : Std.Usize) (hi : i.val < 50000) :
    i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
  have h32 : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  calc i.val + 1 ≤ 50000 := by omega
    _ < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32

/-- Incrementing a small `Usize` succeeds. -/
theorem usize_add_one (i : Std.Usize) (hi : i.val < 50000) :
    ∃ j : UScalar UScalarTy.Usize,
      (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok j ∧ j.val = i.val + 1 := by
  refine ⟨UScalar.ofNatCore (i.val + 1) (usize_numBits_big i hi), ?_, rfl⟩
  show (ofOption (if h : decide ((i:Nat) + (1:Nat) < 2 ^ UScalarTy.Usize.numBits) = true
      then some (UScalar.ofNatCore ((i:Nat) + (1:Nat)) _) else none) integerOverflow) = _
  rw [dif_pos (decide_eq_true_eq.mpr (usize_numBits_big i hi))]
  rfl

/-- One step of the body, when `i < n`. -/
theorem body_step (prices : Slice Std.I64) (fee : Std.I64) (n : Std.Usize)
    (cash hold : Std.I64) (i : Std.Usize) (h : i < n) (hi50 : i.val < 50000)
    (price i1 sv bv : Std.I64)
    (hi : Slice.index_usize prices i = ok price)
    (hadd : hold + price = ok i1)
    (hsub : i1 - fee = ok sv)
    (hcash : cash - price = ok bv) :
    ∃ i2 : UScalar UScalarTy.Usize, i2.val = i.val + 1 ∧
      max_profit_loop.body prices fee n cash hold i =
        ok (cont (if sv > cash then sv else cash,
                  if bv > hold then bv else hold, i2)) := by
  obtain ⟨i2, hi2, hi2v⟩ := usize_add_one i hi50
  unfold max_profit_loop.body
  rw [if_pos h, hi]
  simp only [bind_ok, hadd, hsub, hcash, hi2]
  split_ifs with hc hh <;> exact ⟨i2, hi2v, by simp only [bind_ok]⟩

/-- The main flattening lemma: when the market is flat enough (the gap between
the maximum and minimum price is at most the fee), every loop iteration keeps
the account solvent (short one unit of the asset), never sells, and eventually
terminates with `cash = 0`. -/
theorem loop_flat (prices : Slice Std.I64) (fee : Std.I64) (n : Std.Usize)
    (M m : Int)
    (hn_len : n.val ≤ 50000)
    (hn_eq : n.val = prices.val.length)
    (hMm : m ≤ M) (hMmF : M - m ≤ fee.val) (hM_le : M ≤ 50000)
    (hfee_lo : 0 ≤ fee.val) (hfee_hi : fee.val < 50000)
    (hprices_lo : ∀ (i' : Std.Usize) (hi : i'.val < prices.val.length),
      1 ≤ (prices.val.get ⟨i'.val, hi⟩).val)
    (hbound : ∀ (i' : Std.Usize) (hi : i'.val < prices.val.length),
      m ≤ (prices.val.get ⟨i'.val, hi⟩).val ∧
      (prices.val.get ⟨i'.val, hi⟩).val ≤ M)
    (i : Std.Usize) (hi : i.val < n.val) (hi50 : i.val < 50000)
    (cash hold : Std.I64)
    (hcash : cash = 0#i64)
    (hold_lo : -50000 ≤ hold.val) (hold_hi : hold.val ≤ 0)
    (hold_F : hold.val + M ≤ fee.val) :
    max_profit_loop prices fee n cash hold i = ok 0#i64 := by
  -- strong induction on the remaining number of steps
  generalize hk : n.val - i.val = k
  induction k using Nat.strong_induction_on generalizing n i cash hold with
  | _ k IH =>
    subst hk
    rw [max_profit_loop, loop_eq]
    -- price at index i
    set price : Std.I64 := prices.val.get ⟨i.val, by omega⟩ with hprice_def
    have hi_n : i.val < prices.val.length := by omega
    have hidx : Slice.index_usize prices i = ok price :=
      slice_index_usize_eq_ok prices i hi_n
    have hge : m ≤ price.val ∧ price.val ≤ M := hbound i (by omega)
    have hp_hi : price.val ≤ M := hge.2
    have hp_lo : 1 ≤ price.val := hprices_lo i (by omega)
    have hp_hi50000 : price.val ≤ 50000 := le_trans hp_hi hM_le
    have hcval : cash.val = 0 := by rw [hcash]; rfl
    -- the three arithmetic operations, all in range
    have h2 : (2:ℤ)^(64 - 1) = 9223372036854775808 := by norm_num
    have hadd : hold + price =
        ok (IScalar.ofIntCore (hold.val + price.val)
          (by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl, h2]
              constructor <;> omega)) := by
      apply i64_add_eq_ok; rw [h2]; constructor <;> omega
    set i1 : Std.I64 := IScalar.ofIntCore (hold.val + price.val)
      (by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl, h2]
          constructor <;> omega) with hi1_def
    have hi1v : i1.val = hold.val + price.val := by rw [hi1_def]; exact IScalar.ofInt_val_eq _
    have hsub : i1 - fee = ok (IScalar.ofIntCore (i1.val - fee.val)
        (by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl, h2]
            constructor <;> omega)) := by
      apply i64_sub_eq_ok; rw [h2]; constructor <;> omega
    set sv : Std.I64 := IScalar.ofIntCore (i1.val - fee.val)
      (by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl, h2]
          constructor <;> omega) with hsv_def
    have hsvv : sv.val = i1.val - fee.val := by rw [hsv_def]; exact IScalar.ofInt_val_eq _
    have hcash_op : cash - price = ok (IScalar.ofIntCore (cash.val - price.val)
        (by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl, h2]
            constructor <;> omega)) := by
      apply i64_sub_eq_ok; rw [h2]; constructor <;> omega
    set bv : Std.I64 := IScalar.ofIntCore (cash.val - price.val)
      (by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl, h2]
          constructor <;> omega) with hbv_def
    have hbvv : bv.val = cash.val - price.val := by rw [hbv_def]; exact IScalar.ofInt_val_eq _
    -- the sell condition is false: sv ≤ 0 = cash
    have hcval0 : (0#i64 : Std.I64).val = 0 := rfl
    have hc : ¬ (sv > cash) := by
      rw [hcash]
      have hsle : sv.val ≤ 0 := by
        have hsv0 : sv.val = i1.val - fee.val := hsvv
        have hi1 : i1.val = hold.val + price.val := hi1v
        have h1 : hold.val + price.val ≤ fee.val := le_trans (by omega) hold_F
        omega
      intro hgt
      have hval := (IScalar.lt_equiv (0#i64) sv).mp hgt
      rw [hcval0] at hval
      omega
    -- obtain the next-index witness and the body equation
    obtain ⟨i2, hi2v, hbody⟩ := body_step (prices := prices) (fee := fee) (n := n)
      (cash := cash) (hold := hold) (i := i) (h := hi) (hi50 := hi50)
      (price := price) (i1 := i1) (sv := sv) (bv := bv) (hi := hidx)
      (hadd := hadd) (hsub := hsub) (hcash := hcash_op)
    -- reduce the outer bind and match over the cont
    simp only []
    rw [hbody]
    simp only [bind_ok]
    -- bounds on the next cash and hold values
    have hnext_lo : -50000 ≤ (if bv > hold then bv else hold).val := by
      split_ifs with hh
      · rw [hbvv, hcval]; omega
      · exact hold_lo
    have hnext_hi : (if bv > hold then bv else hold).val ≤ 0 := by
      split_ifs with hh
      · rw [hbvv, hcval]; omega
      · exact hold_hi
    have hnext_F : (if bv > hold then bv else hold).val + M ≤ fee.val := by
      split_ifs with hh
      · have hge1 : m ≤ price.val := hge.1
        rw [hbvv, hcval]; omega
      · exact hold_F
    -- reduce the sell branch (always false)
    rw [if_neg hc]
    -- does the loop continue or terminate at the next step?
    by_cases hcont : i2.val < n.val
    · -- continue: apply IH
      have hlt : n.val - i2.val < n.val - i.val := by omega
      apply IH (n.val - i2.val) hlt n hn_len hn_eq i2 hcont
        (by omega : i2.val < 50000)
        cash (if bv > hold then bv else hold)
        hcash hnext_lo hnext_hi hnext_F rfl
    · -- terminate: next index is exactly n, loop returns done cash = ok 0
      have hidx_eq : i2.val = n.val := by omega
      have hb2 : max_profit_loop.body prices fee n cash
          (if bv > hold then bv else hold) i2 = ok (done cash) := by
        unfold max_profit_loop.body
        rw [if_neg (by omega : ¬ i2 < n)]
      rw [loop_eq, hb2, hcash]
      simp only [bind_ok]

end Aegis.MaxProfit

end -- Aegis.MaxProfit.Correctness

/-!
# Specifications of `Aegis.MaxProfit.max_profit`

LeetCode problem `best-time-to-buy-and-sell-stock-with-transaction-fee`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
  open Aegis.MaxProfit (max_profit)

  namespace AegisSpec.MaxProfit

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

  /-- The function returns a result r for every input satisfying the preconditions; it does not fail because of arithmetic overflow, out-of-bounds access, or panic.
    Preconditions: len(prices) >= 1 and len(prices) <= 50000; for every i with 0 <= i < len(prices), 1 <= prices[i] < 50000; 0 <= fee < 50000. -/
  theorem spec_2 (prices : Slice Std.I64) (fee : Std.I64)
      (hlen_pos : 1 ≤ prices.val.length)
      (hlen_le : prices.val.length ≤ 50000)
      (hprices : ∀ (i : Nat) (hi : i < prices.val.length),
        1 ≤ (prices.val.get ⟨i, hi⟩).val ∧ (prices.val.get ⟨i, hi⟩).val < 50000)
      (hfee_lo : 0 ≤ fee.val)
      (hfee_hi : fee.val < 50000) :
      ∃ r : Std.I64, max_profit prices fee = ok r := by
    sorry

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
    -- abbreviations
    set L : List Int := prices.val.map (fun x => x.val) with hL
    set M : Int := maxPrice L with hM
    set m : Int := minPrice L with hm
    -- the list is nonempty since the price array is nonempty
    have hLne : L ≠ [] := by
      rw [hL]
      simp only [ne_eq, List.map_eq_nil_iff]
      intro hnil
      rw [hnil] at hlen_pos
      simp at hlen_pos
    -- membership of a priced element in L
    have hmem : ∀ (i : Nat) (hi : i < prices.val.length),
        (prices.val.get ⟨i, hi⟩).val ∈ L := by
      intro i hi
      rw [hL]
      exact List.mem_map_of_mem (List.getElem_mem hi)
    -- bounds on every price
    have hbound : ∀ (i' : Std.Usize) (hi : i'.val < prices.val.length),
        m ≤ (prices.val.get ⟨i'.val, hi⟩).val ∧
        (prices.val.get ⟨i'.val, hi⟩).val ≤ M := by
      intro i' hi
      constructor
      · exact int_min?_getD_le hLne (hmem i'.val hi)
      · exact int_le_max?_getD hLne (hmem i'.val hi)
    -- lower bound on every price
    have hprices_lo : ∀ (i' : Std.Usize) (hi : i'.val < prices.val.length),
        1 ≤ (prices.val.get ⟨i'.val, hi⟩).val := by
      intro i' hi
      exact (hprices i'.val hi).1
    -- the length facts
    have hn_len : (Slice.len prices).val ≤ 50000 := by
      have : (Slice.len prices).val = prices.val.length := rfl
      rw [this]; exact hlen_le
    have hn_eq : (Slice.len prices).val = prices.val.length := rfl
    -- n ≠ 0
    have hn_ne : (Slice.len prices) ≠ 0#usize := by
      intro hcontra
      have : (Slice.len prices).val = 0 := by rw [hcontra]; rfl
      rw [hn_eq] at this
      omega
    refine ⟨0#i64, ?_, rfl⟩
    -- unfold max_profit
    show max_profit prices fee = ok (0#i64)
    unfold max_profit
    rw [if_neg hn_ne]
    -- now: do let i ← index_usize prices 0; let hold ← -.i; loop ... = ok 0
    -- index 0 is in bounds
    set i0 : Std.Usize := 0#usize with hi0
    have hi0_val : i0.val = 0 := rfl
    have h0 : i0.val < prices.val.length := by rw [hi0_val]; omega
    have hidx0 : Slice.index_usize prices i0 = ok (prices.val.get ⟨0, h0⟩) :=
      Aegis.MaxProfit.slice_index_usize_eq_ok prices i0 h0
    -- price at index 0, with its value bounds
    set price0 : Std.I64 := prices.val.get ⟨0, h0⟩ with hp0
    have hp_lo : 1 ≤ price0.val := (hprices 0 h0).1
    have hp_hi : price0.val < 50000 := (hprices 0 h0).2
    -- the index-0 price is at least the minimum price
    have hp_ge_min : m ≤ price0.val := int_min?_getD_le hLne (hmem 0 h0)
    -- run the bind sequence down to the loop call
    simp only [bind_ok, hidx0]
    -- the negation succeeds and yields value -(price0.val)
    have h2 : (2:ℤ)^(64 - 1) = 9223372036854775808 := by norm_num
    set hold0 : Std.I64 :=
        IScalar.ofIntCore (-price0.val)
          (by rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl, h2]
              constructor <;> omega) with hhold0
    have hhold_val : hold0.val = -price0.val := by
      rw [hhold0]; exact IScalar.ofInt_val_eq _
    have hneg : Aeneas.Std.HNeg.hNeg price0 = ok hold0 := by
      show Aeneas.Std.IScalar.neg price0 = ok hold0
      apply Aegis.MaxProfit.i64_neg_eq_ok; rw [h2]; constructor <;> omega
    -- reduce the negation bind
    rw [hneg]
    simp only [bind_ok]
    -- goal: max_profit_loop prices fee n 0#i64 hold0 1#usize = ok 0#i64
    -- case split on whether the loop runs at all
    rcases eq_or_lt_of_le hlen_pos with hlen1 | hlen2
    · -- length = 1 : the loop terminates immediately (1 < n is false)
      have hn1 : (Slice.len prices).val = 1 := by rw [hn_eq]; exact hlen1.symm
      have hbody : Aegis.MaxProfit.max_profit_loop.body prices fee (Slice.len prices)
          0#i64 hold0 1#usize = ok (ControlFlow.done (0#i64)) := by
        unfold Aegis.MaxProfit.max_profit_loop.body
        rw [if_neg (by
          rw [UScalar.lt_equiv]
          have h1 : (1#usize : Std.Usize).val = 1 := rfl
          have h2 : (Slice.len prices).val = 1 := hn1
          omega : ¬ (1#usize < Slice.len prices))]
      unfold Aegis.MaxProfit.max_profit_loop
      rw [Aegis.MaxProfit.loop_eq]
      simp only [bind_ok, hbody]
    · -- length ≥ 2 : apply the flattening lemma with i = 1
      have key := Aegis.MaxProfit.loop_flat (prices := prices) (fee := fee)
        (n := Slice.len prices)
        (M := M) (m := m) hn_len hn_eq (by
          -- m ≤ M
          have hlo := int_min?_getD_le hLne (a := price0.val) (hmem 0 h0)
          have hhi := int_le_max?_getD hLne (a := price0.val) (hmem 0 h0)
          exact le_trans hlo hhi)
        hgap (by
          -- M ≤ 50000 : every price is < 50000, so the max is ≤ 50000
          show M ≤ 50000
          rw [hM]
          apply int_max?_getD_le hLne (b := 50000)
          intro x hx
          rw [hL] at hx
          obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hx
          obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hp_mem
          have hval : (prices.val.get ⟨i, hi⟩).val = p.val := by
            rw [← hieq]; rfl
          rw [← hval]
          exact le_of_lt (hprices i hi).2)
        hfee_lo hfee_hi hprices_lo hbound
        (i := 1#usize) (by
          -- 1#usize < n
          have : (1#usize : Std.Usize).val = 1 := rfl
          omega)
        (by
          -- 1#usize.val < 50000
          have : (1#usize : Std.Usize).val = 1 := rfl
          omega)
        (cash := 0#i64) (hold := hold0)
        (by rfl)
        (by simp only [hhold_val]; omega)
        (by simp only [hhold_val]; have := hp_lo; omega)
        (by simp only [hhold_val]; have := hgap; have := hp_ge_min; omega)
      exact key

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
