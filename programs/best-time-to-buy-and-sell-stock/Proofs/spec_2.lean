import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_2` (best-time-to-buy-and-sell-stock).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfit.Totality

/-!
Totality lemmas for `Aegis.MaxProfit.max_profit`.

These establish that, given a slice of prices satisfying the value bounds,
`max_profit` always returns an `ok` result (it does not fail, panic, or
overflow). They are proved by composition: one iteration (`body_ok`), then the
loop by strong induction on the measure `n - i` (`loop_ok`), and finally the
top-level function.
-/

open Aeneas.Std in
/-- If the index `i` is in bounds, `Slice.index_usize` returns `ok`. -/
theorem index_in_bounds {α : Type} (v : Aeneas.Std.Slice α) (i : Aeneas.Std.Usize)
    (h : (i : ℕ) < List.length (v.val)) : v.index_usize i = Result.ok (v.val[i]) := by
  unfold Aeneas.Std.Slice.index_usize
  have hb : v[i]? = some (v.val[i]) := by
    unfold getElem? instGetElem?SliceUsizeLtNatValLengthVal
    exact?
  rw [hb]

open Aeneas.Std in
/-- `UScalar` addition stays within range and returns `ofNatCore`. -/
theorem uscalar_add_ok (a b : Aeneas.Std.Usize)
    (h : (a : ℕ) + (b : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    (a + b : Aeneas.Std.Result (Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize))
      = Aeneas.Std.Result.ok
          (Aeneas.Std.UScalar.ofNatCore ((a : ℕ) + (b : ℕ)) h) := by
  show Aeneas.Std.UScalar.add a b = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.Result.ofOption
  have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize ((a : ℕ) + (b : ℕ)) = true := by
    rw [Aeneas.Std.UScalar.check_bounds]
    simpa using h
  rw [dif_pos hb]

open Aeneas.Std in
/-- `IScalar` subtraction stays within range and returns `ofIntCore`. -/
theorem iscalar_sub_ok (a b : Aeneas.Std.I64)
    (h : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ (a : ℤ) - (b : ℤ) ∧
      (a : ℤ) - (b : ℤ) < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
    (a - b : Aeneas.Std.Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64))
      = Aeneas.Std.Result.ok
          (Aeneas.Std.IScalar.ofIntCore ((a : ℤ) - (b : ℤ)) h) := by
  show Aeneas.Std.IScalar.sub a b = _
  unfold Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.Result.ofOption
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 ((a : ℤ) - (b : ℤ)) = true := by
    rw [Aeneas.Std.IScalar.check_bounds]
    simpa using h
  rw [dif_pos hb]

open Aeneas.Std in
/-- One iteration of the loop body returns `ok` given the invariants. -/
theorem body_ok (prices : Aeneas.Std.Slice Aeneas.Std.I64) (n : Aeneas.Std.Usize)
    (min_price best : Aeneas.Std.I64) (i : Aeneas.Std.Usize)
    (hin : i < n) (hn : n ≤ prices.len)
    (hval : ∀ (j : Nat) (hj : j < prices.val.length),
      0 ≤ (prices.val[j]).val ∧ (prices.val[j]).val ≤ 10000)
    (hmp : 0 ≤ min_price.val ∧ min_price.val ≤ 10000)
    (hbest : 0 ≤ best.val ∧ best.val ≤ 10000) :
    ∃ r, Aegis.MaxProfit.max_profit_loop.body prices n min_price best i = Result.ok r := by
  have hbound : (i : ℕ) < List.length (prices.val) :=
    Nat.lt_of_succ_le (lt_of_lt_of_le hin hn : i < prices.len)
  have hlen : (prices.len : ℕ) = List.length (prices.val) := rfl
  have hlenbits : (prices.len : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
    Aeneas.Std.UScalar.hmax prices.len
  have hi1bits : (i : ℕ) + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have : (i : ℕ) < (prices.len : ℕ) := by
      have : i < prices.len := lt_of_lt_of_le hin hn
      exact this
    omega
  have hp : 0 ≤ (prices.val[i]).val ∧ (prices.val[i]).val ≤ 10000 := hval i hbound
  have hadd := uscalar_add_ok i (1#usize) (by simpa using hi1bits)
  unfold Aegis.MaxProfit.max_profit_loop.body
  rw [if_pos hin, index_in_bounds prices i hbound]
  have hsub : (prices.val[i] - min_price :
      Aeneas.Std.Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64))
      = Aeneas.Std.Result.ok
          (Aeneas.Std.IScalar.ofIntCore ((prices.val[i] : ℤ) - (min_price : ℤ))
            (by
              constructor
              · have := hp.1; have := hmp.1; have := hp.2; have := hmp.2
                have h63 : (2 : ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) = 2 ^ 63 := by
                  norm_num
                rw [h63]; omega
              · have := hp.1; have := hmp.1; have := hp.2; have := hmp.2
                have h63 : (2 : ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) = 2 ^ 63 := by
                  norm_num
                rw [h63]; omega)) :=
    iscalar_sub_ok (prices.val[i]) min_price _
  simp only [Aeneas.Std.pure_bind]
  rw [hsub]
  split_ifs with hpmin hprof <;>
    (rw [hadd]; simp only [Aeneas.Std.pure_bind]; try split_ifs with hbr <;> simp only [Aeneas.Std.pure_bind])
  all_goals exact ⟨_, rfl⟩

open Aeneas.Std in
/-- Unfold the Aeneas runtime loop fixpoint once. -/
theorem loop_unfold {α : Type} {β : Type} (body : α → Result (ControlFlow α β)) (st : α) :
    Aeneas.Std.loop body st =
      body st >>= fun r =>
        match r with
          | ControlFlow.cont x => Aeneas.Std.loop body x
          | ControlFlow.done x => Result.ok x := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

open Aeneas.Std Aegis.MaxProfit in
/-- The loop returns `ok` given the invariants, by strong induction on `n - i`. -/
theorem loop_ok (prices : Aeneas.Std.Slice Aeneas.Std.I64)
    (hval : ∀ (j : Nat) (hj : j < prices.val.length),
      0 ≤ (prices.val[j]).val ∧ (prices.val[j]).val ≤ 10000)
    (n : Aeneas.Std.Usize) (min_price best : Aeneas.Std.I64) (i : Aeneas.Std.Usize)
    (hn : n ≤ prices.len)
    (hmp : 0 ≤ min_price.val ∧ min_price.val ≤ 10000)
    (hbest : 0 ≤ best.val ∧ best.val ≤ 10000) :
    ∃ r, max_profit_loop prices n min_price best i = Result.ok r := by
  induction hm : ((n : ℕ) - (i : ℕ)) using Nat.strong_induction_on generalizing n min_price best i with
  | _ m ih =>
    by_cases hin : i < n
    · have hbound : (i : ℕ) < List.length (prices.val) :=
        Nat.lt_of_succ_le (lt_of_lt_of_le hin hn : i < prices.len)
      have hp : 0 ≤ (prices.val[i]).val ∧ (prices.val[i]).val ≤ 10000 := hval i hbound
      have hi1bits : (i : ℕ) + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
        have hlt : (i : ℕ) < (prices.len : ℕ) := lt_of_lt_of_le hin hn
        have hlenbits : (prices.len : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
          Aeneas.Std.UScalar.hmax prices.len
        omega
      have hadd := uscalar_add_ok i (1#usize) (by simpa using hi1bits)
      have hsub : (prices.val[i] - min_price :
          Aeneas.Std.Result (Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64))
          = Aeneas.Std.Result.ok
              (Aeneas.Std.IScalar.ofIntCore ((prices.val[i] : ℤ) - (min_price : ℤ))
                (by
                  constructor
                  · have := hp.1; have := hmp.1; have := hp.2; have := hmp.2
                    have h63 : (2 : ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) = 2 ^ 63 := by
                      norm_num
                    rw [h63]; omega
                  · have := hp.1; have := hmp.1; have := hp.2; have := hmp.2
                    have h63 : (2 : ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) = 2 ^ 63 := by
                      norm_num
                    rw [h63]; omega)) :=
        iscalar_sub_ok (prices.val[i]) min_price _
      have hbody_cont : ∃ (mp1 b1 : Aeneas.Std.I64) (i1 : Aeneas.Std.Usize),
          max_profit_loop.body prices n min_price best i
            = Result.ok (ControlFlow.cont (mp1, b1, i1))
          ∧ 0 ≤ mp1.val ∧ mp1.val ≤ 10000 ∧ 0 ≤ b1.val ∧ b1.val ≤ 10000
          ∧ (i1 : ℕ) = (i : ℕ) + 1 := by
        unfold max_profit_loop.body
        rw [if_pos hin, index_in_bounds prices i hbound]
        simp only [Aeneas.Std.pure_bind]
        rw [hsub]
        split_ifs with hpmin hprof <;>
          (rw [hadd]; simp only [Aeneas.Std.pure_bind]; try split_ifs with hbr <;>
            simp only [Aeneas.Std.pure_bind])
        · refine ⟨prices.val[i], best, _, rfl, hp.1, hp.2, hbest.1, hbest.2, ?_⟩
          rw [Aeneas.Std.UScalar.ofNatCore_val_eq]; rfl
        · have hge : (min_price : ℤ) ≤ (prices.val[i] : ℤ) := not_lt.mp hpmin
          refine ⟨min_price, _, _, rfl, hmp.1, hmp.2, ?_, ?_, ?_⟩
          · rw [Aeneas.Std.IScalar.ofInt_val_eq]; omega
          · rw [Aeneas.Std.IScalar.ofInt_val_eq]; omega
          · rw [Aeneas.Std.UScalar.ofNatCore_val_eq]; rfl
        · refine ⟨min_price, best, _, rfl, hmp.1, hmp.2, hbest.1, hbest.2, ?_⟩
          rw [Aeneas.Std.UScalar.ofNatCore_val_eq]; rfl
      obtain ⟨mp1, b1, i1, hbody_eq, hmp1, hmp2, hb1, hb2, hi1⟩ := hbody_cont
      have hinN : (i : ℕ) < (n : ℕ) := (UScalar.lt_equiv i n).mp hin
      have hrec := ih ((n : ℕ) - (i1 : ℕ)) (by omega) n mp1 b1 i1 hn ⟨hmp1, hmp2⟩ ⟨hb1, hb2⟩ rfl
      obtain ⟨r, hr⟩ := hrec
      refine ⟨r, ?_⟩
      unfold max_profit_loop
      rw [loop_unfold]
      simp only []
      rw [hbody_eq]
      show Aeneas.Std.bind (Result.ok (ControlFlow.cont (mp1, b1, i1))) _ = Result.ok r
      rw [Aeneas.Std.pure_bind]
      exact hr
    · have hbody : max_profit_loop.body prices n min_price best i = Result.ok (ControlFlow.done best) := by
        unfold max_profit_loop.body
        rw [if_neg hin]
      unfold max_profit_loop
      rw [loop_unfold]
      simp only []
      rw [hbody]
      refine ⟨best, ?_⟩
      show Aeneas.Std.bind (Result.ok (ControlFlow.done best)) _ = Result.ok best
      rw [Aeneas.Std.pure_bind]

open Aeneas.Std Aegis.MaxProfit in
/-- `max_profit` returns `ok` given the value bounds. -/
theorem max_profit_ok (prices : Aeneas.Std.Slice Aeneas.Std.I64)
    (hval : ∀ (j : Nat) (hj : j < prices.val.length),
      0 ≤ (prices.val[j]).val ∧ (prices.val[j]).val ≤ 10000) :
    ∃ r, max_profit prices = Result.ok r := by
  unfold max_profit
  by_cases hn0 : prices.len = 0#usize
  · refine ⟨0#i64, ?_⟩
    simp only []
    rw [if_pos hn0]
  · have h0 : (0#usize : Aeneas.Std.Usize) < prices.len := by
      have hne : ((prices.len : Aeneas.Std.Usize) : ℕ) ≠ 0 := by
        intro h
        apply hn0
        exact UScalar.val_eq_imp_iff.mpr h
      exact (UScalar.lt_equiv (0#usize) prices.len).mp (Nat.pos_of_ne_zero hne)
    have hbound : (0#usize : Aeneas.Std.Usize) < List.length (prices.val) := by
      simpa using h0
    have hidx := index_in_bounds prices 0#usize hbound
    have hb0 := hval 0 hbound
    have hlenbits : (prices.len : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
      Aeneas.Std.UScalar.hmax prices.len
    simp only []
    rw [if_neg hn0]
    rw [hidx]
    simp only [Aeneas.Std.pure_bind]
    have hval' : ∀ (j : Nat) (hj : j < prices.val.length),
        0 ≤ (prices.val[j]).val ∧ (prices.val[j]).val ≤ 10000 := hval
    obtain ⟨r, hr⟩ := loop_ok prices hval' prices.len (prices.val[0]) 0#i64 1#usize
      (le_of_eq rfl) ⟨hb0.1, hb0.2⟩ ⟨by norm_num, by norm_num⟩
    exact ⟨r, hr⟩

end -- Aegis.MaxProfit.Totality

/-!
# Specifications of `Aegis.MaxProfit.max_profit`

LeetCode problem `best-time-to-buy-and-sell-stock`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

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
    obtain ⟨r, hr⟩ := max_profit_ok prices (fun i hi => hbound i hi)
    exact ⟨r, hr⟩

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

  /-- Whenever max_profit(prices) returns a result r, for every k with 0 <= k < len(prices), r >= max({0} ∪ { prices[j] - prices[i] | k <= i < j < len(prices) }), where max is the largest element of the finite set.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_12 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
        ∀ k, k < prices.val.length → bestProfit ((vals prices).drop k) ≤ r.val := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
          ∀ k, k < prices.val.length → bestProfit ((vals prices).drop k) ≤ r.val) := by
    sorry

  end AegisSpec.MaxProfit
