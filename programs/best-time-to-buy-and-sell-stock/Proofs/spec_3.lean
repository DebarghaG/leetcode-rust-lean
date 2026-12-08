import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_3` (best-time-to-buy-and-sell-stock).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfit.ProfitProof

open Aeneas Aeneas.Std Result ControlFlow Error

namespace MaxProfitProof

theorem i64_nonneg_iff (x : Std.I64) : (0#i64 : Std.I64) ≤ x ↔ (0 : ℤ) ≤ x.val := by
  constructor <;> intro h <;> exact h

abbrev St := Std.I64 × Std.I64 × Std.Usize

open Aeneas in
theorem ret_inj (a b : Std.I64)
    (h : (ok a : Result Std.I64) = ok b) : a = b := by
  unfold Aeneas.Std.Result at h
  have key := congrArg (fun (t : Data.Coinductive.ITree RustEffect Std.I64) =>
    Data.Coinductive.CoInd.approx (F := Data.Coinductive.ITreeF RustEffect Std.I64) t 1) h
  have key2 := congrArg Data.Coinductive.PF.unpack key
  injection key2 with h1
  injection h1

theorem usize_add_exists (i : Std.Usize) (hlt : i.val + 1 < 2 ^ (UScalarTy.Usize).numBits) :
    ∃ w : Std.Usize, (i + (1:ℕ)#usize : Result Std.Usize) = ok w ∧ w.val = i.val + 1 := by
  refine ⟨UScalar.ofNatCore (i.val + 1) hlt, ?_, rfl⟩
  have : (i + (1:ℕ)#usize : Result Std.Usize) = ok (UScalar.ofNatCore (i.val + 1) hlt) := by
    simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt]
    have hbound : UScalar.check_bounds UScalarTy.Usize
        (Add.add (i : ℕ) ((UScalar.ofNat (nat_lit 1) (by decide) : Std.Usize) : ℕ)) = true := by
      simp only [UScalar.check_bounds]
      have heq : (Add.add (i : ℕ) ((UScalar.ofNat (nat_lit 1) (by decide) : Std.Usize) : ℕ)) = i.val + 1 := by
        rfl
      rw [heq]; exact decide_eq_true hlt
    rw [dif_pos hbound]
    rfl
  exact this

/-- The I64 subtraction in the Result monad produces some result `q`, when the
    true integer difference fits in `I64`. -/
theorem sub_exists (p min_price : Std.I64)
    (hrange : -2 ^ (IScalarTy.I64.numBits - 1) ≤ ((p : ℤ) - (min_price : ℤ)) ∧
      ((p : ℤ) - (min_price : ℤ)) < 2 ^ (IScalarTy.I64.numBits - 1)) :
    ∃ q : Std.I64, (p - min_price : Result Std.I64) = ok q := by
  refine ⟨IScalar.ofIntCore ((p : ℤ) - (min_price : ℤ)) hrange, ?_⟩
  show Aeneas.Std.IScalar.sub p min_price = _
  unfold Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 ((p : ℤ) - (min_price : ℤ)) = true := by
    simp only [IScalar.check_bounds]
    exact decide_eq_true hrange
  rw [dif_pos hb]
  rfl

noncomputable def bodyFn (prices : Slice Std.I64) (n : Std.Usize) :
    St → Result (ControlFlow St Std.I64) :=
  fun x => match x with
    | (min_price1, best1, i1) => Aegis.MaxProfit.max_profit_loop.body prices n min_price1 best1 i1

theorem loop_fix (prices : Slice Std.I64) (n : Std.Usize) (s : St) :
    Aeneas.Std.loop (bodyFn prices n) s =
      (do
        let r ← bodyFn prices n s
        match r with
          | cont x => Aeneas.Std.loop (bodyFn prices n) x
          | done x => ok x) := by
  conv_lhs => unfold Aeneas.Std.loop
  congr 1
  funext r
  cases r <;> rfl

/-- The body preserves non-negativity of `best` and produces well-formed states. -/
theorem body_cases (prices : Slice Std.I64) (n : Std.Usize)
    (hlen : n.val = prices.val.length)
    (min_price best : Std.I64) (i : Std.Usize) (hbest : (0#i64 : Std.I64) ≤ best)
    (hlt : i.val + 1 < 2 ^ (UScalarTy.Usize).numBits)
    (hmin0 : (0 : ℤ) ≤ min_price.val) (hminub : min_price.val ≤ (10000 : ℤ))
    (hi : i < n)
    (hbound : ∀ (j : Nat) (hj : j < prices.val.length),
      (0 : ℤ) ≤ prices.val[j].val ∧ prices.val[j].val ≤ (10000 : ℤ)) :
    (∃ (x : St), Aegis.MaxProfit.max_profit_loop.body prices n min_price best i = ok (cont x) ∧
        (0#i64 : Std.I64) ≤ x.2.1 ∧ x.2.2.val = i.val + 1 ∧
        (0 : ℤ) ≤ x.1.val ∧ x.1.val ≤ (10000 : ℤ)) ∨
    (Aegis.MaxProfit.max_profit_loop.body prices n min_price best i = ok (done best)) ∨
    (∃ (e : Error), Aegis.MaxProfit.max_profit_loop.body prices n min_price best i = Result.fail e) := by
  unfold Aegis.MaxProfit.max_profit_loop.body
  rw [if_pos hi]
  unfold Aeneas.Std.Slice.index_usize
  rcases hval : (prices.val)[i]? with _ | p
  · refine Or.inr (Or.inr ⟨Error.arrayOutOfBounds, ?_⟩)
    simp
  · have hilen : i.val < prices.val.length := by rw [← hlen]; exact hi
    have hpe : p = prices.val[i]'hilen := by
      have key := List.getElem?_eq_getElem (l := prices.val) hilen
      exact (Option.some.injEq _ _).mp ((hval.symm).trans key)
    have hp0 : (0 : ℤ) ≤ p.val := by rw [hpe]; exact (hbound i hilen).1
    have hpub : p.val ≤ (10000 : ℤ) := by rw [hpe]; exact (hbound i hilen).2
    obtain ⟨w, hw, hw2⟩ := usize_add_exists i hlt
    rw [hw]
    simp only [bind_ok]
    split
    · refine Or.inl ⟨(p, best, w), ?_, ?_, ?_, ?_, ?_⟩
      · simp only [bind_ok]; rfl
      · exact hbest
      · exact hw2
      · exact hp0
      · exact hpub
    · have hrange : -2 ^ (IScalarTy.I64.numBits - 1) ≤ ((p : ℤ) - (min_price : ℤ)) ∧
          ((p : ℤ) - (min_price : ℤ)) < 2 ^ (IScalarTy.I64.numBits - 1) := by
        constructor
        · have : ((p : ℤ) - (min_price : ℤ)) ≥ -10000 := by
            have h1 : (p : ℤ) ≥ 0 := by exact_mod_cast hp0
            have h2 : (min_price : ℤ) ≤ 10000 := by exact_mod_cast hminub
            omega
          have hbig : (10000 : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1) := by
            show (10000 : ℤ) < 2 ^ 63
            norm_num
          omega
        · have : ((p : ℤ) - (min_price : ℤ)) ≤ 10000 := by
            have h1 : (p : ℤ) ≤ 10000 := by exact_mod_cast hpub
            have h2 : (min_price : ℤ) ≥ 0 := by exact_mod_cast hmin0
            omega
          have hbig : (10000 : ℤ) < 2 ^ (IScalarTy.I64.numBits - 1) := by
            show (10000 : ℤ) < 2 ^ 63
            norm_num
          omega
      obtain ⟨q, hq⟩ := sub_exists p min_price hrange
      rw [hq]
      simp only [bind_ok]
      split
      · refine Or.inl ⟨(min_price, q, w), ?_, ?_, ?_, ?_, ?_⟩
        · simp only [bind_ok]; rfl
        · rename_i hcond
          have hbq : best < q := by simpa using hcond
          exact le_of_lt (lt_of_le_of_lt hbest hbq)
        · exact hw2
        · exact hmin0
        · exact hminub
      · exact Or.inl ⟨(min_price, best, w), by simp only [bind_ok]; rfl, hbest, hw2, hmin0, hminub⟩

/-- The loop definition equals the generic loop on `bodyFn`. -/
theorem loop_eq (prices : Slice Std.I64) (n : Std.Usize) (s : St) :
    Aegis.MaxProfit.max_profit_loop prices n s.1 s.2.1 s.2.2 =
      Aeneas.Std.loop (bodyFn prices n) s := by
  rfl

/-- Invariant: the loop result is `ok` of a non-negative value, whenever the
    starting state satisfies the invariant. -/
theorem loop_nonneg (prices : Slice Std.I64) (n : Std.Usize)
    (hlen : n.val = prices.val.length)
    (hbound : ∀ (j : Nat) (hj : j < prices.val.length),
      (0 : ℤ) ≤ prices.val[j].val ∧ prices.val[j].val ≤ (10000 : ℤ)) :
    ∀ (m : Nat) (s : St), (n.val - s.2.2.val ≤ m) →
      (0 : ℤ) ≤ s.1.val → (0 : ℤ) ≤ s.2.1.val → s.1.val ≤ (10000 : ℤ) →
      s.2.2.val ≤ n.val →
      ∀ r, Aeneas.Std.loop (bodyFn prices n) s = ok r → 0 ≤ r.val := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro s hm hmin0 hbest0 hminub hile r hloop
    obtain ⟨min_price, best, i⟩ := s
    rw [loop_fix] at hloop
    have hbest0' : (0#i64 : Std.I64) ≤ best := (i64_nonneg_iff best).mpr hbest0
    have hmin0' : (0 : ℤ) ≤ min_price.val := hmin0
    have hbody : bodyFn prices n (min_price, best, i) =
        Aegis.MaxProfit.max_profit_loop.body prices n min_price best i := rfl
    by_cases hi : i < n
    · have hin : i.val < n.val := hi
      have hlt : i.val + 1 < 2 ^ (UScalarTy.Usize).numBits := by
        have hub : n.val < 2 ^ (UScalarTy.Usize).numBits := UScalar.hmax n
        omega
      rcases body_cases prices n hlen min_price best i hbest0' hlt hmin0' hminub hi hbound with
        ⟨x, hbx, hxnn, hxidx, hx1nn, hx1ub⟩ | hbd | ⟨e, hbf⟩
      · rw [hbody, hbx] at hloop
        simp only [bind_ok] at hloop
        have hxle : x.2.2.val ≤ n.val := by rw [hxidx]; exact hi
        have hxnn' : (0 : ℤ) ≤ x.2.1.val := (i64_nonneg_iff _).mp hxnn
        have hm' : n.val - x.2.2.val < m := by
          have h1 : x.2.2.val = i.val + 1 := hxidx
          have h2 : i.val < n.val := hin
          have h3 : n.val - i.val ≤ m := hm
          have h4 : 1 ≤ n.val - i.val := by omega
          omega
        exact IH (n.val - x.2.2.val) hm' x le_rfl hx1nn hxnn' hx1ub hxle r hloop
      · rw [hbody, hbd] at hloop
        simp only [bind_ok] at hloop
        have hr : r = best := (ret_inj best r hloop).symm
        subst hr
        exact hbest0
      · rw [hbody, hbf] at hloop
        exact absurd hloop (by simp)
    · have hbd : Aegis.MaxProfit.max_profit_loop.body prices n min_price best i =
          ok (done best) := by
        unfold Aegis.MaxProfit.max_profit_loop.body
        rw [if_neg hi]
      rw [hbody, hbd] at hloop
      simp only [bind_ok] at hloop
      have hr : r = best := (ret_inj best r hloop).symm
      subst hr
      exact hbest0

/-- Indexing at 0 returns the first element, when the slice is nonempty. -/
theorem index_usize_zero (prices : Slice Std.I64) (h0 : (0:Nat) < prices.val.length) :
    Aeneas.Std.Slice.index_usize prices 0#usize = ok (prices.val[0]'h0) := by
  unfold Aeneas.Std.Slice.index_usize
  have key := getElem?_pos prices.val 0 h0
  have hidx : prices[0#usize]? = some (prices.val[0]'h0) := by
    rw [← key]; rfl
  rw [hidx]

/-- The main non-negativity property of `max_profit`: the result is always
    non-negative. -/
theorem max_profit_nonneg (prices : Slice Std.I64)
    (hlen : 1 ≤ prices.val.length)
    (hbound : ∀ (j : Nat) (hj : j < prices.val.length),
      (0 : ℤ) ≤ prices.val[j].val ∧ prices.val[j].val ≤ (10000 : ℤ)) :
    ∀ r, Aegis.MaxProfit.max_profit prices = ok r → 0 ≤ r.val := by
  intro r hr
  have h0 : (0:Nat) < prices.val.length := by omega
  by_cases hn0 : Slice.len prices = 0#usize
  · have hdef : Aegis.MaxProfit.max_profit prices = ok (0#i64) := by
      show (if Slice.len prices = 0#usize then ok 0#i64 else
          (do let min_p ← Aeneas.Std.Slice.index_usize prices 0#usize
              Aegis.MaxProfit.max_profit_loop prices (Slice.len prices) min_p 0#i64 1#usize)) = _
      rw [if_pos hn0]
    rw [hdef] at hr
    have hr0 : (0#i64 : Std.I64) = r := ret_inj (0#i64) r hr
    have hval : r.val = (0#i64 : Std.I64).val := by rw [← hr0]
    have : (0#i64 : Std.I64).val = 0 := rfl
    omega
  · have hstep : Aegis.MaxProfit.max_profit prices =
        Aegis.MaxProfit.max_profit_loop prices (Slice.len prices)
          (prices.val[0]'h0) (0#i64) (1#usize) := by
      show (if Slice.len prices = 0#usize then ok 0#i64 else
          (do let min_p ← Aeneas.Std.Slice.index_usize prices 0#usize
              Aegis.MaxProfit.max_profit_loop prices (Slice.len prices) min_p 0#i64 1#usize)) = _
      rw [if_neg hn0]
      show (Aeneas.Std.Slice.index_usize prices 0#usize >>= fun min_p =>
            Aegis.MaxProfit.max_profit_loop prices (Slice.len prices) min_p 0#i64 1#usize) = _
      rw [index_usize_zero prices h0]
      exact bind_ok _ _
    have hunfold : Aegis.MaxProfit.max_profit prices =
        Aeneas.Std.loop (bodyFn prices (Slice.len prices))
          (prices.val[0]'h0, (0#i64), (1#usize)) := by
      rw [hstep]
      exact loop_eq prices (Slice.len prices) (prices.val[0]'h0, (0#i64), (1#usize))
    have hlen_eq : (Slice.len prices).val = prices.val.length := rfl
    have hmin0 : (0 : ℤ) ≤ (prices.val[0]'h0).val := (hbound 0 h0).1
    have hminub : (prices.val[0]'h0).val ≤ (10000 : ℤ) := (hbound 0 h0).2
    have h1le : (1#usize : Std.Usize).val ≤ (Slice.len prices).val := by
      have he : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
      have : (Slice.len prices).val = prices.val.length := rfl
      omega
    have := loop_nonneg prices (Slice.len prices) hlen_eq hbound
      (Slice.len prices).val (prices.val[0]'h0, (0#i64), (1#usize))
      (by simp) hmin0 (by simp) hminub h1le r
    rw [hunfold] at hr
    exact this hr

end MaxProfitProof

end -- Aegis.MaxProfit.ProfitProof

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
    exact MaxProfitProof.max_profit_nonneg prices hlen hbound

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
