import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_12` (best-time-to-buy-and-sell-stock).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfit.Correctness

/-!
# Correctness helpers for `Aegis.MaxProfit.max_profit`

This module develops the loop-unfolding and body-reduction lemmas needed to
prove the specification theorems of `max_profit`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace MaxProfitDev

open Aegis.MaxProfit

/-- Characterization of `Slice.index_usize` at an in-bounds index. -/
theorem index_usize_eq (prices : Slice Std.I64) (i : Std.Usize)
    (h : i.val < prices.val.length) :
    Slice.index_usize prices i = Result.ok (prices.val[i]'h) := by
  unfold Slice.index_usize
  have e : prices.val[i]? = some (prices.val[i]'h) := List.getElem?_eq_getElem h
  cases hc : prices.val[i]? with
  | none => rw [hc] at e; exact absurd e (by simp)
  | some x =>
      rw [hc] at e
      obtain rfl := Option.some.injEq .. ▸ e
      rfl

/-- Unfolding of the `max_profit_loop` via its body. -/
theorem max_profit_loop_step (prices : Slice Std.I64) (n : Std.Usize)
    (mp b : Std.I64) (i : Std.Usize) :
    max_profit_loop prices n mp b i =
      (do let r ← max_profit_loop.body prices n mp b i
          match r with
          | ControlFlow.cont x => max_profit_loop prices n x.1 x.2.1 x.2.2
          | ControlFlow.done x => Result.ok x) := by
  unfold max_profit_loop
  rw [Aeneas.Std.loop]
  dsimp only
  congr 1
  funext r
  cases r <;> rfl

/-- The successor index produced by the body has value `i.val + 1`. -/
theorem succ_index_eq (i : Std.Usize) (h : i.val + 1 < 2 ^ (Std.UScalarTy.Usize.numBits)) :
    (i + 1#usize : Result (Std.UScalar Std.UScalarTy.Usize)) =
      Result.ok (Std.UScalar.ofNatCore (i.val + 1) h) := by
  show ofOption (Std.UScalar.tryMkOpt Std.UScalarTy.Usize (i.val + (1#usize).val)) _ = _
  unfold Std.UScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · unfold Std.UScalar.check_bounds
    have h1 : ((1#usize : Std.Usize)).val = 1 := rfl
    rw [h1]
    simpa using h

/-- The value of an IScalar subtraction, when in range. -/
theorem iscalar_sub_eq (w mp : Std.I64)
    (hlo : -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ ((w : ℤ) - (mp : ℤ)))
    (hhi : ((w : ℤ) - (mp : ℤ)) < 2 ^ (Std.IScalarTy.I64.numBits - 1)) :
    (w - mp : Result (Std.IScalar Std.IScalarTy.I64)) =
      Result.ok (Std.IScalar.ofIntCore ((w : ℤ) - (mp : ℤ)) ⟨hlo, hhi⟩) := by
  show ofOption (Std.IScalar.tryMkOpt Std.IScalarTy.I64 ((w : ℤ) - (mp : ℤ))) _ = _
  unfold Std.IScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · have e : (2:ℤ) ^ (Std.IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
      rw [show Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num
    rw [e] at hlo hhi
    unfold Std.IScalar.check_bounds
    norm_num
    exact ⟨by omega, by omega⟩

/-- Body, loop condition false. -/
theorem body_eq_done (prices : Slice Std.I64) (n : Std.Usize)
    (mp b : Std.I64) (i : Std.Usize) (hi : ¬ i < n) :
    max_profit_loop.body prices n mp b i = Result.ok (ControlFlow.done b) := by
  unfold max_profit_loop.body
  simp only [hi, if_false]

/-- Body, loop condition true and price drops below current minimum. -/
theorem body_eq_cont_drop (prices : Slice Std.I64) (n : Std.Usize)
    (mp b : Std.I64) (i : Std.Usize) (hi : i < n)
    (w : Std.I64) (hw : Slice.index_usize prices i = Result.ok w)
    (hlt : w < mp) (h : i.val + 1 < 2 ^ (Std.UScalarTy.Usize.numBits)) :
    ∃ i1 : Std.UScalar Std.UScalarTy.Usize,
      max_profit_loop.body prices n mp b i =
        Result.ok (ControlFlow.cont (Prod.mk w (Prod.mk b i1))) ∧ i1.val = i.val + 1 := by
  refine ⟨Std.UScalar.ofNatCore (i.val + 1) h, ?_, rfl⟩
  unfold max_profit_loop.body
  rw [hw]
  simp only [hi, if_true, bind_ok, hlt]
  rw [succ_index_eq i h]
  simp only [Std.pure_bind]
  rfl

/-- Body, loop condition true and price does not drop. -/
theorem body_eq_cont_hold (prices : Slice Std.I64) (n : Std.Usize)
    (mp b : Std.I64) (i : Std.Usize) (hi : i < n)
    (w : Std.I64) (hw : Slice.index_usize prices i = Result.ok w)
    (hge : ¬ w < mp) (h : i.val + 1 < 2 ^ (Std.UScalarTy.Usize.numBits))
    (hsub_lo : -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ ((w : ℤ) - (mp : ℤ)))
    (hsub_hi : ((w : ℤ) - (mp : ℤ)) < 2 ^ (Std.IScalarTy.I64.numBits - 1)) :
    ∃ (bv : Std.I64) (i1 : Std.UScalar Std.UScalarTy.Usize),
      max_profit_loop.body prices n mp b i =
        Result.ok (ControlFlow.cont (Prod.mk mp (Prod.mk bv i1))) ∧
          i1.val = i.val + 1 ∧ (b : ℤ) ≤ (bv : ℤ) ∧
            ((w : ℤ) - (mp : ℤ)) ≤ (bv : ℤ) := by
  set q : Std.I64 :=
    Std.IScalar.ofIntCore ((w : ℤ) - (mp : ℤ)) ⟨hsub_lo, hsub_hi⟩ with hq
  have hqcoe : (q : ℤ) = (w : ℤ) - (mp : ℤ) := by
    rw [hq]; exact Std.IScalar.ofInt_val_eq _
  refine ⟨(if q > b then q else b), Std.UScalar.ofNatCore (i.val + 1) h, ?_, rfl, ?_, ?_⟩
  · unfold max_profit_loop.body
    rw [hw]
    simp only [hi, if_true, bind_ok, hge, if_false]
    rw [iscalar_sub_eq w mp hsub_lo hsub_hi, Std.pure_bind]
    split
    · rw [succ_index_eq i h]
      simp only [bind_ok]
      rfl
    · rw [succ_index_eq i h]
      simp only [bind_ok]
      rfl
  · rcases lt_or_ge b q with hlt | hge2
    · simp only [gt_iff_lt, hlt, if_true]
      exact_mod_cast le_of_lt hlt
    · simp only [gt_iff_lt, not_lt.mpr hge2, if_false]
      exact le_refl _
  · rw [← hqcoe]
    rcases lt_or_ge b q with hlt | hge2
    · simp only [gt_iff_lt, hlt, if_true]
      exact le_refl _
    · simp only [gt_iff_lt, not_lt.mpr hge2, if_false]
      exact_mod_cast hge2

/-- A default `Std.I64` value used as the fallback for out-of-bounds access. -/
def defaultI64 : Std.I64 :=
  Std.IScalar.ofIntCore (0 : ℤ) ⟨by
      have e : (2:ℤ) ^ (Std.IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
        rw [show Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num
      rw [e]; norm_num, by
      have e : (2:ℤ) ^ (Std.IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
        rw [show Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num
      rw [e]; norm_num⟩

/-- Main loop correctness by strong induction on the remaining number of
iterations.  The invariant tracks the running minimum `mp` over the indices
seen so far, the best profit `b`, and all profits pairs among seen indices. -/
theorem max_profit_loop_correct (prices : Slice Std.I64) (n : Std.Usize)
    (hlen : prices.val.length = n.val)
    (hbound : ∀ (a : Nat) (ha : a < prices.val.length),
      0 ≤ (prices.val[a]'ha).val ∧ (prices.val[a]'ha).val ≤ 10000) :
    ∀ (d : Nat) (mp b : Std.I64) (i : Std.Usize),
      i.val + d = n.val →
      (∀ (a : Nat), a < i.val → (mp : ℤ) ≤ ((prices.val.getD a defaultI64).val)) →
      0 ≤ (mp : ℤ) → (mp : ℤ) ≤ 10000 →
      0 ≤ (b : ℤ) →
      (∀ (a c : Nat), a < c → c < i.val →
        (((prices.val.getD c defaultI64).val : ℤ) - ((prices.val.getD a defaultI64).val : ℤ)) ≤ (b : ℤ)) →
      ∀ res, max_profit_loop prices n mp b i = Result.ok res →
        0 ≤ (res : ℤ) ∧ (b : ℤ) ≤ (res : ℤ) ∧
          (∀ (a c : Nat), a < c → c < n.val →
            (((prices.val.getD c defaultI64).val : ℤ) - ((prices.val.getD a defaultI64).val : ℤ)) ≤ (res : ℤ)) := by
  intro d
  induction d with
  | zero =>
      intro mp b i hi hmin hmp_lo hmp_hi hbest hpair res hloop
      -- i.val = n.val, loop terminates immediately
      have hin : i.val = n.val := by omega
      have hnot : ¬ i < n := by
        intro hc
        have : i.val < n.val := hc
        omega
      rw [max_profit_loop_step, body_eq_done prices n mp b i hnot] at hloop
      have hloop' : Result.ok b = Result.ok res := by
        simpa using hloop
      have hres : b = res := Result.ok.injEq .. ▸ hloop'
      subst hres
      refine ⟨by omega, le_refl _, ?_⟩
      intro a c hac hc
      exact hpair a c hac (by omega)
  | succ d ih =>
      intro mp b i hi hmin hmp_lo hmp_hi hbest hpair res hloop
      have hin : i.val < n.val := by omega
      have hilt : i < n := hin
      have hlen_i : i.val < prices.val.length := by omega
      -- price at index i
      set w : Std.I64 := prices.val[i]'hlen_i with hw_def
      have hw : Slice.index_usize prices i = Result.ok w := index_usize_eq prices i hlen_i
      -- the successor index bound
      have hnlt : n.val < 2 ^ (Std.UScalarTy.Usize.numBits) := UScalar.hmax n
      have hsucc : i.val + 1 < 2 ^ (Std.UScalarTy.Usize.numBits) := by omega
      -- the value at index i, as a getD
      have hgetD_i : (prices.val.getD i defaultI64) = w :=
        (List.getElem_eq_getD defaultI64).symm
      have hw_lo : (0 : ℤ) ≤ (w : ℤ) := by
        exact_mod_cast (hbound i.val hlen_i).1
      have hw_hi : (w : ℤ) ≤ 10000 := by
        exact_mod_cast (hbound i.val hlen_i).2
      rcases lt_or_ge (w : ℤ) (mp : ℤ) with hlt | hge
      · -- drop case: w < mp
        obtain ⟨i1, hbody, hi1⟩ :=
          body_eq_cont_drop prices n mp b i hilt w hw hlt hsucc
        have hi1' : i1.val = i.val + 1 := hi1
        -- new minimum invariant
        have hmin' : ∀ (a : Nat), a < i1.val →
            ((w : ℤ) ≤ ((prices.val.getD a defaultI64).val)) := by
          intro a ha
          rw [hi1'] at ha
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt' | heq
          · have h1 : (mp : ℤ) ≤ ((prices.val.getD a defaultI64).val) := hmin a hlt'
            omega
          · subst heq
            rw [hgetD_i]
        have hbest' : (0 : ℤ) ≤ (b : ℤ) := hbest
        have hpair' : ∀ (a c : Nat), a < c → c < i1.val →
            (((prices.val.getD c defaultI64).val : ℤ) - ((prices.val.getD a defaultI64).val : ℤ)) ≤ (b : ℤ) := by
          intro a c hac hc
          rw [hi1'] at hc
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt' | heq
          · exact hpair a c hac hlt'
          · subst heq
            have h1 : (mp : ℤ) ≤ ((prices.val.getD a defaultI64).val) := hmin a hac
            have hwval : ((prices.val.getD i defaultI64).val : ℤ) = (w : ℤ) := by
              rw [hgetD_i]
            rw [hwval]
            omega
        -- apply IH with new state (w, b, i1), remaining d
        have hsum : i1.val + d = n.val := by omega
        have hloop' : max_profit_loop prices n w b i1 = Result.ok res := by
          rw [max_profit_loop_step, hbody] at hloop
          simpa using hloop
        exact ih w b i1 hsum hmin' hw_lo hw_hi hbest' hpair' res hloop'
      · -- hold case: ¬ w < mp, i.e. mp ≤ w
        have hge_int : (mp : ℤ) ≤ (w : ℤ) := hge
        have hge_not : ¬ (w : ℤ) < (mp : ℤ) := not_lt.mpr hge
        have hsub_lo : -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ ((w : ℤ) - (mp : ℤ)) := by
          have e : (2:ℤ) ^ (Std.IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
            rw [show Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num
          rw [e]; omega
        have hsub_hi : ((w : ℤ) - (mp : ℤ)) < 2 ^ (Std.IScalarTy.I64.numBits - 1) := by
          have e : (2:ℤ) ^ (Std.IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
            rw [show Std.IScalarTy.I64.numBits = 64 from rfl]; norm_num
          rw [e]; omega
        obtain ⟨bv, i1, hbody, hi1, hbv_le, hwmp_le⟩ :=
          body_eq_cont_hold prices n mp b i hilt w hw hge_not hsucc hsub_lo hsub_hi
        have hi1' : i1.val = i.val + 1 := hi1
        -- new minimum invariant: mp unchanged
        have hmin' : ∀ (a : Nat), a < i1.val →
            ((mp : ℤ) ≤ ((prices.val.getD a defaultI64).val)) := by
          intro a ha
          rw [hi1'] at ha
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt' | heq
          · exact hmin a hlt'
          · subst heq
            rw [hgetD_i]; exact hge_int
        have hbest' : (0 : ℤ) ≤ (bv : ℤ) := le_trans hbest hbv_le
        have hpair' : ∀ (a c : Nat), a < c → c < i1.val →
            (((prices.val.getD c defaultI64).val : ℤ) - ((prices.val.getD a defaultI64).val : ℤ)) ≤ (bv : ℤ) := by
          intro a c hac hc
          rw [hi1'] at hc
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt' | heq
          · exact le_trans (hpair a c hac hlt') hbv_le
          · subst heq
            have h1 : (mp : ℤ) ≤ ((prices.val.getD a defaultI64).val) := hmin a hac
            have hwval : ((prices.val.getD i defaultI64).val : ℤ) = (w : ℤ) := by
              rw [hgetD_i]
            rw [hwval]
            omega
        have hsum : i1.val + d = n.val := by omega
        have hloop' : max_profit_loop prices n mp bv i1 = Result.ok res := by
          rw [max_profit_loop_step, hbody] at hloop
          simpa using hloop
        have hres := ih mp bv i1 hsum hmin' hmp_lo hmp_hi hbest' hpair' res hloop'
        exact ⟨hres.1, le_trans hbv_le hres.2.1, hres.2.2⟩

end MaxProfitDev

end -- Aegis.MaxProfit.Correctness

/-!
# Specifications of `Aegis.MaxProfit.max_profit`

LeetCode problem `best-time-to-buy-and-sell-stock`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open MaxProfitDev

  namespace AegisSpec.MaxProfit

  def vals (prices : Slice Std.I64) : List Int := prices.val.map (fun x => x.val)

  def pairProfits : List Int → List Int
    | [] => []
    | a :: rest => rest.map (fun b => b - a) ++ pairProfits rest

  def bestProfit (l : List Int) : Int := (pairProfits l).foldr max 0

  def listMax : List Int → Int
    | [] => 0
    | a :: rest => rest.foldr max a

  def listMin : List Int → Int
    | [] => 0
    | a :: rest => rest.foldr min a

  def hasIncrease (l : List Int) : Prop := ∃ d ∈ pairProfits l, 0 < d

  def NonIncreasing (l : List Int) : Prop := ∀ d ∈ pairProfits l, d ≤ 0

  /-- Whenever max_profit(prices) returns a result r, r = max({0} ∪ { prices[j] - prices[i] | 0 <= i < j < len(prices) }), where max is the largest element of the finite set; in particular, if len(prices) = 1 or no pair has prices[j] > prices[i], then r = 0.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_1 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r → r.val = bestProfit (vals prices) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r → r.val = bestProfit (vals prices)) := by
    sorry

  /-- The function max_profit(prices) returns a result (an Ok value) for every input satisfying the preconditions; it does not fail, panic, go out of bounds, or overflow.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_2 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∃ r, Aegis.MaxProfit.max_profit prices = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∃ r, Aegis.MaxProfit.max_profit prices = ok r) := by
    sorry

  /-- Whenever max_profit(prices) returns a result r, 0 <= r.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_3 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r → 0 ≤ r.val := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r → 0 ≤ r.val) := by
    sorry

  /-- Whenever max_profit(prices) returns a result r, r <= max_price - min_price, where max_price = max{ prices[i] | 0 <= i < len(prices) } and min_price = min{ prices[i] | 0 <= i < len(prices) }.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_4 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
        r.val ≤ listMax (vals prices) - listMin (vals prices) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
          r.val ≤ listMax (vals prices) - listMin (vals prices)) := by
    sorry

  /-- Whenever max_profit(prices) returns a result r, for every i and j with 0 <= i < j < len(prices), prices[j] - prices[i] <= r.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_5 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
        ∀ (i j : Nat) (hij : i < j) (hj : j < prices.val.length),
          prices.val[j].val - prices.val[i].val ≤ r.val := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
          ∀ (i j : Nat) (hij : i < j) (hj : j < prices.val.length),
            prices.val[j].val - prices.val[i].val ≤ r.val) := by
    sorry

  /-- Whenever max_profit(prices) returns a result r and r > 0, there exist indices i and j with 0 <= i < j < len(prices) such that prices[j] - prices[i] = r.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_6 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r → 0 < r.val →
        ∃ (i j : Nat) (hij : i < j) (hj : j < prices.val.length),
          prices.val[j].val - prices.val[i].val = r.val := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r → 0 < r.val →
          ∃ (i j : Nat) (hij : i < j) (hj : j < prices.val.length),
            prices.val[j].val - prices.val[i].val = r.val) := by
    sorry

  /-- Whenever max_profit(prices) returns a result r, r > 0 if and only if there exist indices i and j with 0 <= i < j < len(prices) such that prices[j] > prices[i].
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_7 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
        (0 < r.val ↔ hasIncrease (vals prices)) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
          (0 < r.val ↔ hasIncrease (vals prices))) := by
    sorry

  /-- Whenever max_profit(prices) returns a result r, r = 0 if and only if for all i and j with 0 <= i < j < len(prices), prices[j] <= prices[i].
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_8 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
        (r.val = 0 ↔ NonIncreasing (vals prices)) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
          (r.val = 0 ↔ NonIncreasing (vals prices))) := by
    sorry

  /-- For every such c and q, whenever max_profit(prices) returns r and max_profit(q) returns r', we have r' = r.
    Preconditions: prices is a nonempty slice with 1 <= len(prices) <= 100000 and 0 <= prices[i] <= 10000 for all i. Let c be any integer such that 0 <= prices[i] + c <= 10000 for every i, and let q be the slice of the same length with q[i] = prices[i] + c. -/
  theorem spec_9 (prices q : Slice Std.I64) (c : Int)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000)
      (hshift_lo : ∀ (i : Nat) (hi : i < prices.val.length), 0 ≤ prices.val[i].val + c)
      (hshift_hi : ∀ (i : Nat) (hi : i < prices.val.length), prices.val[i].val + c ≤ 10000)
      (hq : vals q = (vals prices).map (fun x => x + c)) :
      ∀ r r', Aegis.MaxProfit.max_profit prices = ok r →
        Aegis.MaxProfit.max_profit q = ok r' → r'.val = r.val := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (prices q : Slice Std.I64) (c : Int)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000)
        (hshift_lo : ∀ (i : Nat) (hi : i < prices.val.length), 0 ≤ prices.val[i].val + c)
        (hshift_hi : ∀ (i : Nat) (hi : i < prices.val.length), prices.val[i].val + c ≤ 10000)
        (hq : vals q = (vals prices).map (fun x => x + c)), ∀ r r', Aegis.MaxProfit.max_profit prices = ok r →
          Aegis.MaxProfit.max_profit q = ok r' → r'.val = r.val) := by
    sorry

  /-- For every such c and q, whenever max_profit(prices) returns r and max_profit(q) returns r', we have r' = c * r.
    Preconditions: prices is a nonempty slice with 1 <= len(prices) <= 100000 and 0 <= prices[i] <= 10000 for all i. Let c be a positive integer such that 0 <= c * prices[i] <= 10000 for every i, and let q be the slice of the same length with q[i] = c * prices[i]. -/
  theorem spec_10 (prices q : Slice Std.I64) (c : Int)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000)
      (hc : 0 < c)
      (hscale_lo : ∀ (i : Nat) (hi : i < prices.val.length), 0 ≤ c * prices.val[i].val)
      (hscale_hi : ∀ (i : Nat) (hi : i < prices.val.length), c * prices.val[i].val ≤ 10000)
      (hq : vals q = (vals prices).map (fun x => c * x)) :
      ∀ r r', Aegis.MaxProfit.max_profit prices = ok r →
        Aegis.MaxProfit.max_profit q = ok r' → r'.val = c * r.val := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (prices q : Slice Std.I64) (c : Int)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000)
        (hc : 0 < c)
        (hscale_lo : ∀ (i : Nat) (hi : i < prices.val.length), 0 ≤ c * prices.val[i].val)
        (hscale_hi : ∀ (i : Nat) (hi : i < prices.val.length), c * prices.val[i].val ≤ 10000)
        (hq : vals q = (vals prices).map (fun x => c * x)), ∀ r r', Aegis.MaxProfit.max_profit prices = ok r →
          Aegis.MaxProfit.max_profit q = ok r' → r'.val = c * r.val) := by
    sorry

  /-- Whenever max_profit(prices) returns a result r, for every k with 1 <= k <= len(prices), r >= max({0} ∪ { prices[j] - prices[i] | 0 <= i < j < k }), where max is the largest element of the finite set.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_11 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
        ∀ k, 1 ≤ k → k ≤ prices.val.length → bestProfit ((vals prices).take k) ≤ r.val := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
          ∀ k, 1 ≤ k → k ≤ prices.val.length → bestProfit ((vals prices).take k) ≤ r.val) := by
    sorry

 /-- If every element of `l` is at most `b` and `0 ≤ b`, then `foldr max 0 l ≤ b`. -/
  theorem foldr_max_le : ∀ (l : List Int) (b : Int),
      (∀ d ∈ l, d ≤ b) → 0 ≤ b → l.foldr max 0 ≤ b := by
    intro l
    induction l with
    | nil => intro b _ hb; simpa using hb
    | cons a rest ih =>
        intro b hmem hb
        simp only [List.foldr_cons]
        apply max_le
        · exact hmem a List.mem_cons_self
        · exact ih b (fun d hd => hmem d (List.mem_cons_of_mem _ hd)) hb

 /-- Every element of `pairProfits l` is a difference `l[j] - l[i]` for some
    indices `i < j < length l`. -/
  theorem pairProfits_mem : ∀ (l : List Int) (d : Int),
      d ∈ pairProfits l → ∃ i j, i < j ∧ j < l.length ∧
        d = l.getD j 0 - l.getD i 0 := by
    intro l
    induction l with
    | nil => intro d hd; simp only [pairProfits, List.not_mem_nil] at hd
    | cons a rest ih =>
        intro d hd
        have hd' : d ∈ rest.map (fun b => b - a) ++ pairProfits rest := hd
        rcases List.mem_append.mp hd' with h1 | h2
        · obtain ⟨b, hbmem, hbd⟩ := List.mem_map.mp h1
          obtain ⟨m, hm, hbm⟩ := List.mem_iff_getElem.mp hbmem
          refine ⟨0, m + 1, by omega, by simp only [List.length_cons]; omega, ?_⟩
          have e0 : (a :: rest).getD 0 0 = a := by simp
          have em : (a :: rest).getD (m+1) 0 = rest.getD m 0 := by simp
          have em2 : rest.getD m 0 = b := by rw [List.getD_eq_getElem]; exact hbm
          rw [e0, em, em2]
          exact hbd.symm
        · obtain ⟨i, j, hij, hjlen, heq⟩ := ih d h2
          refine ⟨i + 1, j + 1, by omega, by simp only [List.length_cons]; omega, ?_⟩
          have ei : (a :: rest).getD (i+1) 0 = rest.getD i 0 := by simp
          have ej : (a :: rest).getD (j+1) 0 = rest.getD j 0 := by simp
          rw [ei, ej]
          exact heq

 /-- Whenever max_profit(prices) returns a result r, for every k with 0 <= k < len(prices), r >= max({0} ∪ { prices[j] - prices[i] | k <= i < j < len(prices) }), where max is the largest element of the finite set.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_12 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
        ∀ k, k < prices.val.length → bestProfit ((vals prices).drop k) ≤ r.val := by
    intro r hmax k hk
    unfold Aegis.MaxProfit.max_profit at hmax
    dsimp only at hmax
    have hn : ¬ (prices.len = 0#usize) := by
      intro hc
      have h2 : prices.val.length = 0 := by
        have := Slice.len_val prices
        rw [hc] at this
        simpa using this.symm
      omega
    rw [if_neg hn] at hmax
    have hz : (0#usize : Std.Usize).val = 0 := rfl
    have h1 : (1#usize : Std.Usize).val = 1 := rfl
    have h0 : (0#usize).val < prices.val.length := by rw [hz]; omega
    have hidx : Slice.index_usize prices 0#usize = Result.ok (prices.val[0]'h0) :=
      MaxProfitDev.index_usize_eq prices 0#usize h0
    rw [hidx] at hmax
    simp only [bind_ok] at hmax
    have hlen' : prices.val.length = (prices.len).val := (Slice.len_val prices).symm
    -- Apply the main loop correctness lemma.
    have key := MaxProfitDev.max_profit_loop_correct prices prices.len hlen' hbound
      ((prices.len).val - 1) (prices.val[0]'h0) 0#i64 1#usize ?_ ?_ ?_ ?_ ?_ ?_ r hmax
    · -- main goal: bound bestProfit of the dropped list
      set l : List Int := (vals prices).drop k with hl
      have hvlen : (vals prices).length = prices.val.length := by
        rw [vals, List.length_map]
      -- length of the dropped list
      have hlenu : l.length = prices.val.length - k := by
        rw [hl, List.length_drop, hvlen]
      -- every pair-profit is ≤ r.val
      apply foldr_max_le
      · intro d hd
        obtain ⟨i, j, hij, hjlen, heq⟩ := pairProfits_mem l d hd
        -- translate indices to the original list
        have hji : k + i < prices.val.length := by
          have : i < l.length := by omega
          rw [hlenu] at this; omega
        have hjr : k + j < prices.val.length := by
          have : j < l.length := hjlen
          rw [hlenu] at this; omega
        -- value of a dropped element at index m equals original at k+m
        have hval : ∀ m : Nat, m < l.length →
            l.getD m 0 = (prices.val.getD (k + m) MaxProfitDev.defaultI64).val := by
          intro m hm
          have hm2 : m < prices.val.length - k := by rw [hlenu] at hm; exact hm
          have h3 : m < ((vals prices).drop k).length := by rw [← hl]; exact hm
          have h2 : k + m < (vals prices).length := by
            rw [hvlen]; have := hk; have := hm2; omega
          have e1 : l.getD m 0 = ((vals prices).drop k)[m]'h3 := by
            rw [hl, List.getD_eq_getElem _ _ h3]
          have e2 : ((vals prices).drop k)[m]'h3 = (vals prices)[k + m]'h2 :=
            List.getElem_drop (xs := vals prices) (i := k) (j := m) (h := h3)
          have hpm : k + m < prices.val.length := by rw [← hvlen]; exact h2
          have e3 : (vals prices)[k + m]'h2
              = (prices.val.getD (k + m) MaxProfitDev.defaultI64).val := by
            rw [List.getD_eq_getElem _ _ hpm]; simp only [vals, List.getElem_map]
          rw [e1, e2, e3]
        rw [heq, hval i (by omega), hval j hjlen]
        -- apply the global bound
        have hglob := key.2.2 (k + i) (k + j) (by omega) hjr
        exact_mod_cast hglob
      · -- 0 ≤ r.val
        have := key.1
        exact_mod_cast this
    · -- i.val + d = n.val
      rw [h1]; omega
    · -- hmin: ∀ a < 1, mp ≤ V[a]
      intro a ha
      have ha0 : a = 0 := by rw [h1] at ha; omega
      subst ha0
      rw [List.getElem_eq_getD]
    · exact_mod_cast (hbound 0 h0).1
    · exact_mod_cast (hbound 0 h0).2
    · norm_num
    · -- hpair: vacuous
      intro a c hac hc
      rw [h1] at hc
      omega

  theorem spec_12_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
          ∀ k, k < prices.val.length → bestProfit ((vals prices).drop k) ≤ r.val) := by
    sorry

  end AegisSpec.MaxProfit
