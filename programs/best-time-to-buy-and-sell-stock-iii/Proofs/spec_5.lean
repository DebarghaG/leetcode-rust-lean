import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_5` (best-time-to-buy-and-sell-stock-iii).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfit.I64Ops

/-!
Helper lemmas about the Aeneas `Std.I64` monadic arithmetic used in `max_profit_loop`.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.MaxProfit

/-- The numBits of `I64` is 64. -/
theorem I64_numBits : (Std.IScalarTy.I64).numBits = 64 := rfl

/-- The bounds check for `I64` on an in-range integer succeeds. -/
theorem check_bounds_I64_true (x : ℤ) (hx : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) :
    Std.IScalar.check_bounds Std.IScalarTy.I64 x = true := by
  show decide (-2 ^ ((Std.IScalarTy.I64).numBits - 1) ≤ x ∧ x < 2 ^ ((Std.IScalarTy.I64).numBits - 1)) = true
  have : (-2 ^ ((Std.IScalarTy.I64).numBits - 1) ≤ x ∧ x < 2 ^ ((Std.IScalarTy.I64).numBits - 1))
      := by rw [I64_numBits]; exact hx
  simp only [this]
  rfl

/-- For an in-range integer, `tryMk I64 x` succeeds and the resulting value has `.val = x`. -/
theorem tryMk_I64_ok (x : ℤ) (hx : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) :
    ∃ v : Std.I64, Std.IScalar.tryMk (ty := Std.IScalarTy.I64) x = ok v ∧ v.val = x := by
  refine ⟨Std.IScalar.ofIntCore x ?_, ?_, ?_⟩
  · show -2 ^ ((Std.IScalarTy.I64).numBits - 1) ≤ x ∧ x < 2 ^ ((Std.IScalarTy.I64).numBits - 1)
    rw [I64_numBits]; exact hx
  · have hb := check_bounds_I64_true x hx
    show Result.ofOption (Std.IScalar.tryMkOpt (ty := Std.IScalarTy.I64) x) _ = _
    unfold Std.IScalar.tryMkOpt
    simp only [hb, ite_true]
    rfl
  · show (Std.IScalar.ofIntCore x _).bv.toInt = x
    unfold Std.IScalar.ofIntCore Std.IScalar.bv BitVec.toInt
    have hnum : (Std.IScalarTy.I64).numBits = 64 := rfl
    show (if 2 * (x % 2 ^ (Std.IScalarTy.I64).numBits).toNat < 2 ^ (Std.IScalarTy.I64).numBits
            then ((x % 2 ^ (Std.IScalarTy.I64).numBits).toNat : ℤ)
            else ((x % 2 ^ (Std.IScalarTy.I64).numBits).toNat : ℤ) - 2 ^ (Std.IScalarTy.I64).numBits) = x
    rw [hnum]
    obtain ⟨hl, hu⟩ := hx
    have hpos : (0:ℤ) < 2 ^ 64 := by positivity
    set m : ℤ := x % 2 ^ 64 with hm
    have hm_lo : 0 ≤ m := Int.emod_nonneg x (by positivity)
    have hm_hi : m < 2 ^ 64 := Int.emod_lt_of_pos x hpos
    have hmt : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm_lo
    rcases lt_or_ge x 0 with hx0 | hx0
    rotate_left
    · -- x ≥ 0: m = x
      have hmeq : m = x := by
        rw [hm]
        refine Int.emod_eq_of_lt hx0 ?_
        calc x < 2 ^ 63 := hu
          _ ≤ 2 ^ 64 := by norm_num
      rw [hmeq]
      rw [if_pos (by omega)]
      exact Int.toNat_of_nonneg hx0
    · -- x ≤ 0: m = x + 2^64
      have hd : x / 2 ^ 64 = -1 := by
        rw [Int.ediv_eq_iff_of_pos (by positivity)]; omega
      have hmeq : m = x + 2 ^ 64 := by
        rw [hm, Int.emod_def, hd]; ring
      have hnval : ((m.toNat : ℕ) : ℤ) - 2 ^ 64 = x := by rw [hmt, hmeq]; ring
      rw [if_neg (by omega)]
      omega

/-- A safe range for integers whose pairwise sums/differences/negations stay in `I64`. -/
def SafeRange64 (x : ℤ) : Prop := -2 ^ 60 ≤ x ∧ x ≤ 2 ^ 60

theorem SafeRange64.add {a b : ℤ} (ha : SafeRange64 a) (hb : SafeRange64 b) :
    -2 ^ 63 ≤ a + b ∧ a + b < 2 ^ 63 := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  have hpow : (2:ℤ) ^ 61 < 2 ^ 63 := by norm_num
  have hpow2 : (2:ℤ) ^ 60 + 2 ^ 60 = 2 ^ 61 := by ring
  refine ⟨by nlinarith, by nlinarith⟩

theorem SafeRange64.neg {a : ℤ} (ha : SafeRange64 a) :
    -2 ^ 63 ≤ -a ∧ -a < 2 ^ 63 := by
  obtain ⟨h1, h2⟩ := ha
  refine ⟨by nlinarith, by nlinarith⟩

theorem SafeRange64.sub {a b : ℤ} (ha : SafeRange64 a) (hb : SafeRange64 b) :
    -2 ^ 63 ≤ a - b ∧ a - b < 2 ^ 63 := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  have hpow : (2:ℤ) ^ 61 < 2 ^ 63 := by norm_num
  have hpow2 : (2:ℤ) ^ 60 + 2 ^ 60 = 2 ^ 61 := by ring
  refine ⟨by nlinarith, by nlinarith⟩

theorem add_ok (a b : Std.I64) (ha : SafeRange64 a.val) (hb : SafeRange64 b.val) :
    ∃ v : Std.I64, a + b = ok v ∧ v.val = a.val + b.val :=
  tryMk_I64_ok (a.val + b.val) (SafeRange64.add ha hb)

theorem neg_ok (a : Std.I64) (ha : SafeRange64 a.val) :
    ∃ v : Std.I64, -. a = ok v ∧ v.val = -a.val :=
  tryMk_I64_ok (-a.val) (SafeRange64.neg ha)

theorem sub_ok (a b : Std.I64) (ha : SafeRange64 a.val) (hb : SafeRange64 b.val) :
    ∃ v : Std.I64, a - b = ok v ∧ v.val = a.val - b.val :=
  tryMk_I64_ok (a.val - b.val) (SafeRange64.sub ha hb)



theorem uscalar_add_one (i : Std.Usize)
    (hi : i.val + 1 < 2 ^ (Std.UScalarTy.Usize).numBits) :
    (Std.UScalar.add i (1#usize) : Result (Std.UScalar Std.UScalarTy.Usize))
      = ok (⟨i.val + 1, hi⟩ : Std.UScalar Std.UScalarTy.Usize) := by
  unfold UScalar.add
  show UScalar.tryMk Std.UScalarTy.Usize (i.val + (1#usize).val) = _
  have h1 : ((1#usize) : Std.UScalar Std.UScalarTy.Usize).val = 1 := rfl
  rw [h1]
  unfold UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  norm_num
  have hcond : ((i.val : ℕ) + 1 < 2 ^ System.Platform.numBits) = True :=
    eq_true hi
  simp only [hcond, _root_.dite_true]
  rfl

theorem usize_succ_ok (i : Std.Usize)
    (hi : i.val + 1 < 2 ^ (Std.UScalarTy.Usize).numBits) :
    (i + 1#usize : Result (Std.UScalar Std.UScalarTy.Usize))
      = ok (⟨i.val + 1, hi⟩ : Std.UScalar Std.UScalarTy.Usize) := by
  unfold instHAddUScalarResult
  exact uscalar_add_one i hi

end AegisSpec.MaxProfit

end -- Aegis.MaxProfit.I64Ops

/-!
# Specifications of `Aegis.MaxProfit.max_profit`

LeetCode problem `best-time-to-buy-and-sell-stock-iii`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.MaxProfit

open Aegis.MaxProfit





def vals (prices : Slice I64) : List Int := prices.val.map (fun x => x.val)

def size (prices : Slice I64) : Nat := prices.val.length

def valueAt (prices : Slice I64) (i : Nat) : Int := (vals prices).getD i 0

def planProfit (prices : Slice I64) (t : List (Nat × Nat)) : Int :=
  (t.map (fun p => valueAt prices p.2 - valueAt prices p.1)).sum

def IsPlan (prices : Slice I64) : List (Nat × Nat) → Prop
  | [] => True
  | [(b, s)] => b ≤ s ∧ s < size prices
  | [(b1, s1), (b2, s2)] =>
    b1 ≤ s1 ∧ s1 < size prices ∧ b2 ≤ s2 ∧ s2 < size prices ∧ s1 ≤ b2
  | _ => False

def Profitable (prices : Slice I64) (p : Nat × Nat) : Prop :=
  p.1 < p.2 ∧ valueAt prices p.1 < valueAt prices p.2

def IsProfitablePlan (prices : Slice I64) (t : List (Nat × Nat)) : Prop :=
  IsPlan prices t ∧ ∀ p ∈ t, Profitable prices p

def riseSum (prices : Slice I64) : Int :=
  (((vals prices).zip ((vals prices).drop 1)).map (fun p => max 0 (p.2 - p.1))).sum

/-- Whenever max_profit(prices) returns a result r, r equals the maximum over all plans of the plan's total profit, where a plan is either the empty sequence of transactions (profit 0), a single transaction (b, s) with 0 <= b <= s < len(prices) and profit prices[s] - prices[b], or two transactions (b1, s1) and (b2, s2) with 0 <= b1 <= s1 < len(prices), 0 <= b2 <= s2 < len(prices), s1 <= b2, and total profit (prices[s1] - prices[b1]) + (prices[s2] - prices[b2]).
  Preconditions: 1 <= len(prices) <= 100000, and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 100000. -/
theorem spec_1 (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (r : I64) (hr : max_profit prices = ok r) :
    (∀ t, IsPlan prices t → planProfit prices t ≤ r.val) ∧
      ∃ t, IsPlan prices t ∧ planProfit prices t = r.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (r : I64) (hr : max_profit prices = ok r), (∀ t, IsPlan prices t → planProfit prices t ≤ r.val) ∧
      ∃ t, IsPlan prices t ∧ planProfit prices t = r.val) := by
  sorry

/-- max_profit(prices) returns a successful result (i.e., it does not fail, overflow, or panic) for every input satisfying the preconditions.
  Preconditions: 1 <= len(prices) <= 100000, and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 100000. -/
theorem spec_2 (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000) :
    ∃ r, max_profit prices = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000), ∃ r, max_profit prices = ok r) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, r <= sum_{i=0}^{len(prices)-2} max(0, prices[i+1] - prices[i]).
  Preconditions: 1 <= len(prices) <= 100000, and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 100000. -/
theorem spec_3 (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (r : I64) (hr : max_profit prices = ok r) :
    r.val ≤ riseSum prices := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (r : I64) (hr : max_profit prices = ok r), r.val ≤ riseSum prices) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, r = max(0, prices[1] - prices[0]).
  Preconditions: len(prices) = 2, 0 <= prices[0] <= 100000, and 0 <= prices[1] <= 100000. -/
theorem spec_4 (prices : Slice I64)
    (hlen : size prices = 2)
    (h0 : 0 ≤ valueAt prices 0 ∧ valueAt prices 0 ≤ 100000)
    (h1 : 0 ≤ valueAt prices 1 ∧ valueAt prices 1 ≤ 100000)
    (r : I64) (hr : max_profit prices = ok r) :
    r.val = max 0 (valueAt prices 1 - valueAt prices 0) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (prices : Slice I64)
    (hlen : size prices = 2)
    (h0 : 0 ≤ valueAt prices 0 ∧ valueAt prices 0 ≤ 100000)
    (h1 : 0 ≤ valueAt prices 1 ∧ valueAt prices 1 ≤ 100000)
    (r : I64) (hr : max_profit prices = ok r), r.val = max 0 (valueAt prices 1 - valueAt prices 0)) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (hdec : ∀ i, i < size prices - 1 → valueAt prices (i + 1) ≤ valueAt prices i)
    (r : I64) (hr : max_profit prices = ok r), r.val = 0) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, r = prices[len(prices)-1] - prices[0].
  Preconditions: 1 <= len(prices) <= 100000, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 100000, and for every i with 0 <= i < len(prices)-1, prices[i] <= prices[i+1]. -/
theorem spec_6 (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (hinc : ∀ i, i < size prices - 1 → valueAt prices i ≤ valueAt prices (i + 1))
    (r : I64) (hr : max_profit prices = ok r) :
    r.val = valueAt prices (size prices - 1) - valueAt prices 0 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (hinc : ∀ i, i < size prices - 1 → valueAt prices i ≤ valueAt prices (i + 1))
    (r : I64) (hr : max_profit prices = ok r), r.val = valueAt prices (size prices - 1) - valueAt prices 0) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, for every plan P (as defined in spec_1), the total profit of P is at most r.
  Preconditions: 1 <= len(prices) <= 100000, and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 100000. -/
theorem spec_7 (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (r : I64) (hr : max_profit prices = ok r) :
    ∀ t, IsPlan prices t → planProfit prices t ≤ r.val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (r : I64) (hr : max_profit prices = ok r), ∀ t, IsPlan prices t → planProfit prices t ≤ r.val) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, there exists a plan P (as defined in spec_1) whose total profit equals r.
  Preconditions: 1 <= len(prices) <= 100000, and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 100000. -/
theorem spec_8 (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (r : I64) (hr : max_profit prices = ok r) :
    ∃ t, IsPlan prices t ∧ planProfit prices t = r.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (r : I64) (hr : max_profit prices = ok r), ∃ t, IsPlan prices t ∧ planProfit prices t = r.val) := by
  sorry

/-- For every integer c such that 0 <= prices[i] + c <= 100000 for every i with 0 <= i < len(prices), let prices' be the slice defined by prices'[i] = prices[i] + c. Then max_profit(prices) and max_profit(prices') return the same result.
  Preconditions: 1 <= len(prices) <= 100000, and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 100000. -/
theorem spec_9 (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (c : Int)
    (hc : ∀ i, i < size prices → 0 ≤ valueAt prices i + c ∧ valueAt prices i + c ≤ 100000)
    (prices' : Slice I64)
    (hvals : vals prices' = (vals prices).map (fun x => x + c)) :
    max_profit prices = max_profit prices' := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (c : Int)
    (hc : ∀ i, i < size prices → 0 ≤ valueAt prices i + c ∧ valueAt prices i + c ≤ 100000)
    (prices' : Slice I64)
    (hvals : vals prices' = (vals prices).map (fun x => x + c)), max_profit prices = max_profit prices') := by
  sorry

/-- Whenever max_profit(prices) returns a result r, r equals the maximum total profit over the set of plans (as defined in spec_1) in which every transaction (b, s) satisfies b < s and prices[s] > prices[b], together with the empty plan (total profit 0).
  Preconditions: 1 <= len(prices) <= 100000, and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 100000. -/
theorem spec_10 (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (r : I64) (hr : max_profit prices = ok r) :
    (∀ t, IsProfitablePlan prices t → planProfit prices t ≤ r.val) ∧
      (∃ t, IsProfitablePlan prices t ∧ planProfit prices t = r.val) ∧
        0 ≤ r.val := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (r : I64) (hr : max_profit prices = ok r), (∀ t, IsProfitablePlan prices t → planProfit prices t ≤ r.val) ∧
      (∃ t, IsProfitablePlan prices t ∧ planProfit prices t = r.val) ∧
        0 ≤ r.val) := by
  sorry

/-- For every positive integer c such that 0 <= c * prices[i] <= 100000 for every i with 0 <= i < len(prices), let prices' be the slice defined by prices'[i] = c * prices[i]. Then max_profit(prices') = c * max_profit(prices) (whenever both return results; by spec_2 they do).
  Preconditions: 1 <= len(prices) <= 100000, and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 100000. -/
theorem spec_11 (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (c : Nat) (hc : 0 < c)
    (hcrange : ∀ i, i < size prices →
      0 ≤ (c : Int) * valueAt prices i ∧ (c : Int) * valueAt prices i ≤ 100000)
    (prices' : Slice I64)
    (hvals : vals prices' = (vals prices).map (fun x => (c : Int) * x))
    (r r' : I64) (hr : max_profit prices = ok r) (hr' : max_profit prices' = ok r') :
    r'.val = (c : Int) * r.val := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (c : Nat) (hc : 0 < c)
    (hcrange : ∀ i, i < size prices →
      0 ≤ (c : Int) * valueAt prices i ∧ (c : Int) * valueAt prices i ≤ 100000)
    (prices' : Slice I64)
    (hvals : vals prices' = (vals prices).map (fun x => (c : Int) * x))
    (r r' : I64) (hr : max_profit prices = ok r) (hr' : max_profit prices' = ok r'), r'.val = (c : Int) * r.val) := by
  sorry

/-- `valueAt` of a slice equals the integer value of the slice element at index `j`
    (in bounds). -/
theorem valueAt_eq_getElem (prices : Slice I64) (j : Nat) (hj : j < size prices) :
    valueAt prices j = ((prices.val)[j]).val := by
  have hj' : j < (prices.val.map (fun x => x.val)).length := by
    rw [List.length_map]; exact hj
  unfold valueAt vals
  rw [List.getD_eq_getElem _ _ hj', List.getElem_map]
  rfl

/-- Monotonicity of slice elements from `hdec`: for `j ≤ k` both below `size`,
    the element at `k` is ≤ element at `j`. -/
theorem elem_mono (prices : Slice I64)
    (hdec : ∀ i, i < size prices - 1 → valueAt prices (i + 1) ≤ valueAt prices i)
    (j d : Nat) (hj : j + d < size prices) :
    valueAt prices (j + d) ≤ valueAt prices j := by
  induction d with
  | zero => simp
  | succ m ih =>
    have hm : j + m < size prices := by omega
    have hdec' := hdec (j + m) (by omega)
    have step : valueAt prices (j + m + 1) ≤ valueAt prices (j + m) := hdec'
    have hih := ih hm
    have : valueAt prices (j + (m + 1)) ≤ valueAt prices (j + m) := by
      have : j + (m + 1) = j + m + 1 := by ring
      rw [this]; exact step
    exact le_trans this hih

theorem loop_step {α β : Type} (body : α → Result (Aeneas.Std.ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x
          match r with
            | Aeneas.Std.ControlFlow.cont next => Aeneas.Std.loop body next
            | Aeneas.Std.ControlFlow.done x => ok x) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-- The value retrieved by `Slice.index_usize` at index `i` equals the slice
    element at `i.val`, whose integer value is `valueAt prices i.val`. -/
theorem index_usize_eq_val (prices : Slice I64) (i : Std.Usize)
    (h : i.val < size prices) :
    ∃ v : Std.I64, Slice.index_usize prices i = ok v ∧ v.val = valueAt prices i.val := by
  have heq : Slice.index_usize prices i = ok ((prices.val)[i.val]'h) := by
    unfold Aeneas.Std.Slice.index_usize
    have key : prices[i]? = some ((prices.val)[i.val]'h) := by
      simp only [show ∀ (j : Std.Usize), prices[j]? = (prices.val)[j.val]? from fun j => rfl]
      exact List.getElem?_eq_getElem h
    rw [key]
  refine ⟨(prices.val)[i.val]'h, heq, ?_⟩
  exact (valueAt_eq_getElem prices i.val h).symm

/-- Value of the slice element at index `i` is non-increasing in `i`:
    for `i ≤ j` below `size`, element at `j` ≤ element at `i`. -/
theorem valueAt_mono (prices : Slice I64)
    (hdec : ∀ i, i < size prices - 1 → valueAt prices (i + 1) ≤ valueAt prices i)
    (i j : Nat) (hi : i < size prices) (hj : j < size prices) (hij : i ≤ j) :
    valueAt prices j ≤ valueAt prices i := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hij
  exact elem_mono prices hdec i d (by omega)

/-- USize strict comparison in terms of `.val`. -/
theorem usize_lt_iff (a b : Std.Usize) : a < b ↔ a.val < b.val := by
  exact UScalar.lt_equiv a b

theorem slice_len_eq (prices : Slice I64) :
    (Slice.len prices).val = size prices := by
  rfl

/-- `ok` distributes over a conditional. -/
theorem ok_ite {α : Type} {P : Prop} [Decidable P] {a b : α} :
    (if P then ok a else ok b) = ok (if P then a else b) := by
  split <;> rfl

/-- The main loop invariant lemma: for a non-increasing price series, the
    loop terminates with profit `0`. -/
theorem max_profit_loop_zero (prices : Slice I64)
    (hdec : ∀ i, i < size prices - 1 → valueAt prices (i + 1) ≤ valueAt prices i)
    (n : Std.Usize) (buy1 sell1 buy2 sell2 : Std.I64) (i : Std.Usize)
    (hn : n.val ≤ size prices)
    (hin : i.val ≤ n.val)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (hs1 : sell1.val = 0) (hs2 : sell2.val = 0)
    (hb1 : ∀ j, i.val ≤ j → buy1.val ≤ -valueAt prices j)
    (hb2 : ∀ j, i.val ≤ j → buy2.val ≤ -valueAt prices j)
    (hr1 : SafeRange64 buy1.val) (hr2 : SafeRange64 buy2.val) :
    max_profit_loop prices n buy1 sell1 buy2 sell2 i = ok 0#i64 := by
  induction d : (n.val - i.val) generalizing buy1 sell1 buy2 sell2 i with
  | zero =>
    -- i.val ≥ n.val, so i.val = n.val, loop terminates
    have hge : n.val ≤ i.val := by omega
    have hlt : ¬ (i < n) := by
      rw [usize_lt_iff]; omega
    unfold max_profit_loop
    rw [loop_step]
    simp only [Aegis.MaxProfit.max_profit_loop.body, if_neg hlt, bind_ok]
    congr 1
    exact IScalar.val_eq_imp sell2 0#i64 hs2
  | succ d ih =>
    have hlt' : (i < n) := by rw [usize_lt_iff]; omega
    have hib : i.val < size prices := by omega
    obtain ⟨p, hp_eq, hp_val⟩ := index_usize_eq_val prices i hib
    have hp_range : SafeRange64 p.val := by
      obtain ⟨h0, h1⟩ := hrange i.val hib
      rw [hp_val]
      constructor <;> [nlinarith; nlinarith]
    have hge : buy1.val ≤ -p.val := by
      have := hb1 i.val (le_refl i.val)
      rw [← hp_val] at this
      exact this
    have hge2 : buy2.val ≤ -p.val := by
      have := hb2 i.val (le_refl i.val)
      rw [← hp_val] at this
      exact this
    have hp_nonneg : (0 : ℤ) ≤ p.val := by
      obtain ⟨h0, _⟩ := hrange i.val hib; rw [hp_val]; exact h0
    obtain ⟨cb1, hcb1, hcb1v⟩ := neg_ok p hp_range
    -- Value of the first buy decision (max of -p and buy1), as an if-expression
    -- matching the body exactly.
    have hb11v : (if cb1 > buy1 then cb1 else buy1).val = -p.val := by
      split
      · exact hcb1v
      · rename_i h; push_neg at h
        show buy1.val = -p.val
        rw [← hcb1v]
        exact le_antisymm (by rw [hcb1v]; exact hge) h
    have hr_b11 : SafeRange64 (if cb1 > buy1 then cb1 else buy1).val := by
      rw [hb11v]; obtain ⟨hl, hu⟩ := hp_range; constructor <;> nlinarith
    -- b11 + p = ok 0
    obtain ⟨v1, hv1eq, hv1v⟩ :=
      add_ok (if cb1 > buy1 then cb1 else buy1) p hr_b11 hp_range
    have hv1_zero : v1.val = 0 := by rw [hv1v, hb11v, hp_val]; ring
    have hv1_sell1 : v1 = sell1 :=
      IScalar.val_eq_imp v1 sell1 (by rw [hv1_zero, hs1])
    -- Value of the first sell decision: max of (b11+p=0) and sell1=0 → 0.
    have hs11v : (if v1 > sell1 then v1 else sell1).val = 0 := by
      rw [if_neg (by rw [hv1_sell1]; exact lt_irrefl _)]; exact hs1
    have hr_s11 : SafeRange64 (if v1 > sell1 then v1 else sell1).val := by
      rw [hs11v]; constructor <;> norm_num
    -- s11 - p = ok (-p)
    obtain ⟨v2, hv2eq, hv2v⟩ := sub_ok (if v1 > sell1 then v1 else sell1) p hr_s11 hp_range
    have hv2_val : v2.val = -p.val := by rw [hv2v, hs11v]; simp
    -- Value of the second buy decision: max of (-p) and buy2 → -p.
    have hb21v : (if v2 > buy2 then v2 else buy2).val = -p.val := by
      split
      · exact hv2_val
      · rename_i h; push_neg at h
        show buy2.val = -p.val
        rw [← hv2_val]
        refine le_antisymm ?_ ?_
        · rw [hv2_val]; exact hge2
        · exact h
    have hr_b21 : SafeRange64 (if v2 > buy2 then v2 else buy2).val := by
      rw [hb21v]; obtain ⟨hl, hu⟩ := hp_range; constructor <;> nlinarith
    -- b21 + p = ok 0
    obtain ⟨w, hweq, hwv⟩ :=
      add_ok (if v2 > buy2 then v2 else buy2) p hr_b21 hp_range
    have hw_zero : w.val = 0 := by rw [hwv, hb21v, hp_val]; ring
    have hw_sell2 : w = sell2 :=
      IScalar.val_eq_imp w sell2 (by rw [hw_zero, hs2])
    have hs21v : (if w > sell2 then w else sell2).val = 0 := by
      rw [if_neg (by rw [hw_sell2]; exact lt_irrefl _)]; exact hs2
    -- The index increment value.
    have hidx_bound : i.val + 1 < 2 ^ (Std.UScalarTy.Usize).numBits := by
      have hn_lt : n.val < 2 ^ (Std.UScalarTy.Usize).numBits := UScalar.hmax n
      omega
    set iplus : Std.UScalar Std.UScalarTy.Usize := ⟨i.val + 1, hidx_bound⟩ with hiplus
    have hidx_eq : (i + 1#usize : Result (Std.UScalar Std.UScalarTy.Usize)) = ok iplus :=
      usize_succ_ok i hidx_bound
    have hidx_val : iplus.val = i.val + 1 := rfl
    -- Reduce the body in the goal.
    have hbody : max_profit_loop.body prices n buy1 sell1 buy2 sell2 i
        = ok (ControlFlow.cont
            (if cb1 > buy1 then cb1 else buy1, if v1 > sell1 then v1 else sell1,
              if v2 > buy2 then v2 else buy2, if w > sell2 then w else sell2, iplus)) := by
      simp only [Aegis.MaxProfit.max_profit_loop.body, if_pos hlt', hp_eq, hcb1,
        ok_ite, bind_ok, hv1eq, hv2eq, hweq, hidx_eq]
    -- Now apply the IH.
    unfold max_profit_loop
    rw [loop_step]
    dsimp only
    rw [hbody]
    simp only [bind_ok]
    show max_profit_loop prices n
      (if cb1 > buy1 then cb1 else buy1) (if v1 > sell1 then v1 else sell1)
      (if v2 > buy2 then v2 else buy2) (if w > sell2 then w else sell2) iplus = ok 0#i64
    refine ih (if cb1 > buy1 then cb1 else buy1) (if v1 > sell1 then v1 else sell1)
      (if v2 > buy2 then v2 else buy2) (if w > sell2 then w else sell2) iplus ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- iplus.val ≤ n.val
      rw [hidx_val]; omega
    · -- s11.val = 0
      exact hs11v
    · -- s21.val = 0
      exact hs21v
    · -- ∀ j, iplus.val ≤ j, b11.val ≤ -valueAt j
      intro j hj
      rw [hidx_val] at hj
      rw [hb11v]
      have hpn : (0:ℤ) ≤ valueAt prices i.val := by
        rw [← hp_val]; exact hp_nonneg
      by_cases hjs : j < size prices
      · have hmono : valueAt prices j ≤ valueAt prices i.val :=
          valueAt_mono prices hdec i.val j hib hjs (by omega)
        omega
      · have hval0 : valueAt prices j = 0 := by
          have hsz : size prices = prices.val.length := rfl
          unfold valueAt vals
          apply List.getD_eq_default
          simp only [List.length_map]
          omega
        omega
    · -- ∀ j, iplus.val ≤ j, b21.val ≤ -valueAt j
      intro j hj
      rw [hidx_val] at hj
      rw [hb21v]
      have hpn : (0:ℤ) ≤ valueAt prices i.val := by
        rw [← hp_val]; exact hp_nonneg
      by_cases hjs : j < size prices
      · have hmono : valueAt prices j ≤ valueAt prices i.val :=
          valueAt_mono prices hdec i.val j hib hjs (by omega)
        omega
      · have hval0 : valueAt prices j = 0 := by
          have hsz : size prices = prices.val.length := rfl
          unfold valueAt vals
          apply List.getD_eq_default
          simp only [List.length_map]
          omega
        omega
    · -- SafeRange64 b11.val
      exact hr_b11
    · -- SafeRange64 b21.val
      exact hr_b21
    · -- n.val - iplus.val = d + 1
      rw [hidx_val]; omega

/-- Whenever max_profit(prices) returns a result r, r = 0.
  Preconditions: 1 <= len(prices) <= 100000, for every i with 0 <= i < len(prices),
  0 <= prices[i] <= 100000, and for every i with 0 <= i < len(prices)-1,
  prices[i] >= prices[i+1]. -/
theorem spec_5 (prices : Slice I64)
    (hlen : 1 ≤ size prices) (hlen' : size prices ≤ 100000)
    (hrange : ∀ i, i < size prices → 0 ≤ valueAt prices i ∧ valueAt prices i ≤ 100000)
    (hdec : ∀ i, i < size prices - 1 → valueAt prices (i + 1) ≤ valueAt prices i)
    (r : I64) (hr : max_profit prices = ok r) :
    r.val = 0 := by
  unfold max_profit at hr
  have hn0 : (Slice.len prices) ≠ 0#usize := by
    intro h
    have : (Slice.len prices).val = 0 := by rw [h]; rfl
    rw [slice_len_eq] at this
    omega
  rw [if_neg hn0] at hr
  have hval_le : ∀ j, valueAt prices j ≤ (100000 : ℤ) := by
    intro j
    by_cases hj : j < size prices
    · exact (hrange j hj).2
    · have hval0 : valueAt prices j = 0 := by
        have hsz : size prices = prices.val.length := rfl
        unfold valueAt vals
        apply List.getD_eq_default
        simp only [List.length_map]
        omega
      rw [hval0]; norm_num
  have hbv : ((-1000000000000000000)#i64 : Std.I64).val = (-1000000000000000000 : ℤ) := rfl
  have hbuy_range : SafeRange64 ((-1000000000000000000)#i64 : Std.I64).val := by
    rw [hbv]; constructor <;> norm_num
  have hloop := max_profit_loop_zero prices hdec (Slice.len prices)
    (-1000000000000000000)#i64 0#i64 (-1000000000000000000)#i64 0#i64 0#usize
    (by rw [slice_len_eq]) (Nat.zero_le _) hrange rfl rfl
    (by
      intro j _
      have := hval_le j
      show (-1000000000000000000 : ℤ) ≤ -valueAt prices j
      omega)
    (by
      intro j _
      have := hval_le j
      show (-1000000000000000000 : ℤ) ≤ -valueAt prices j
      omega)
    hbuy_range hbuy_range
  rw [hloop] at hr
  have h0 : (0#i64 : Std.I64) = r := Result.ok_injective hr
  rw [← h0]; rfl

end AegisSpec.MaxProfit
