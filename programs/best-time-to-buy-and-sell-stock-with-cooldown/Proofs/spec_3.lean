import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_3` (best-time-to-buy-and-sell-stock-with-cooldown).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfit.MaxProfitLoop

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.MaxProfit

namespace Aegis.MaxProfit.Dev

/-- Loop unfolding equation. -/
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (init : α) :
    Aeneas.Std.loop body init =
      (do let r ← body init
          match r with
            | cont x => Aeneas.Std.loop body x
            | done x => ok x) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-- In-bounds index access returns the element. -/
theorem index_usize_ok (prices : Slice I64) (i : Usize) (h : (i:ℕ) < prices.val.length) :
    ∃ p, prices.index_usize i = ok p := by
  refine ⟨prices.val[(i:ℕ)], ?_⟩
  have he : prices[i]? = some prices.val[(i:ℕ)] := List.getElem?_eq_getElem h
  unfold Slice.index_usize
  rw [he]

/-- Bounds check for a 64-bit integer in range. -/
theorem check_bounds_I64 (z : Int) (h1 : -(2^63) ≤ z) (h2 : z < 2^63) :
    Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 z = true := by
  have : (-2^(64-1) ≤ z ∧ z < 2^(64-1)) := by
    constructor <;> · norm_num; omega
  simpa [Aeneas.Std.IScalar.check_bounds] using this

/-- Subtraction of in-range 64-bit integers succeeds. -/
theorem sub_ok (x y : I64) (h1 : -(2^63) ≤ x.val - y.val) (h2 : x.val - y.val < 2^63) :
    ∃ w : I64, x - y = ok w ∧ w.val = x.val - y.val := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (x.val - y.val) ?_, ?_,
    Aeneas.Std.IScalar.ofInt_val_eq _⟩
  · constructor <;> · norm_num; omega
  · show @Aeneas.Std.IScalar.sub Aeneas.Std.IScalarTy.I64 x y = _
    have hb := check_bounds_I64 (x.val - y.val) h1 h2
    unfold Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    simp only [hb]
    rfl

/-- Addition of in-range 64-bit integers succeeds. -/
theorem add_ok (x y : I64) (h1 : -(2^63) ≤ x.val + y.val) (h2 : x.val + y.val < 2^63) :
    ∃ w : I64, x + y = ok w ∧ w.val = x.val + y.val := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (x.val + y.val) ?_, ?_,
    Aeneas.Std.IScalar.ofInt_val_eq _⟩
  · constructor <;> · norm_num; omega
  · show @Aeneas.Std.IScalar.add Aeneas.Std.IScalarTy.I64 x y = _
    have hb := check_bounds_I64 (x.val + y.val) h1 h2
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    simp only [hb]
    rfl

/-- Incrementing a Usize index that fits succeeds. -/
theorem usize_add_one_ok (i : Usize) (h : (i:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ d : UScalar UScalarTy.Usize, i + 1#usize = ok d ∧ (d:ℕ) = (i:ℕ) + 1 := by
  refine ⟨Aeneas.Std.UScalar.ofNatCore (ty := Aeneas.Std.UScalarTy.Usize) ((i:ℕ) + 1) ?_, ?_, ?_⟩
  · exact h
  · show @Aeneas.Std.UScalar.add Aeneas.Std.UScalarTy.Usize i
        (Aeneas.Std.UScalar.one (ty := Aeneas.Std.UScalarTy.Usize)) = _
    show @Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize ((i:ℕ) + 1) = _
    unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize ((i:ℕ) + 1) = true := by
      have : ((i:ℕ) + 1) < 2 ^ UScalarTy.Usize.numBits := h
      simpa [Aeneas.Std.UScalar.check_bounds] using this
    simp only [hb]
    rfl
  · exact Aeneas.Std.UScalar.ofNatCore_val_eq h

/-- Body step: when `i < n` and in bounds, the body continues. -/
theorem body_step (prices : Slice I64) (n : Usize) (hold sold rest p : I64) (i : Usize)
    (hp : prices.index_usize i = ok p) (hin : (i:ℕ) < n) (h : (i:ℕ) < prices.val.length)
    (hi1 : (i:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits)
    (bHold : -(2^62) ≤ hold.val ∧ hold.val ≤ 2^62)
    (bSold : -(2^62) ≤ sold.val ∧ sold.val ≤ 2^62 + 1000)
    (bRest : 0 ≤ rest.val ∧ rest.val ≤ 2^62)
    (hp0 : 0 ≤ p.val) (hp1 : p.val ≤ 1000) :
    ∃ (a : I64) (b : I64) (c : I64) (d : UScalar UScalarTy.Usize),
      max_profit_loop.body prices n hold sold rest i = ok (cont (a, b, c, d)) ∧
        c = max rest sold ∧ a.val = max hold.val (rest.val - p.val) ∧
        b.val = hold.val + p.val ∧ (d:ℕ) = (i:ℕ) + 1 := by
  obtain ⟨bu, hbu, hbuv⟩ := sub_ok rest p (by omega) (by omega)
  obtain ⟨sl, hsl, hslv⟩ := add_ok hold p (by omega) (by omega)
  obtain ⟨iu, hiu, hiu_val⟩ := usize_add_one_ok i hi1
  have hIn : i < n := by exact_mod_cast hin
  unfold max_profit_loop.body
  rw [hp, if_pos hIn]
  simp only [bind_ok]
  rw [hbu]
  simp only [bind_ok]
  rw [hsl]
  simp only [bind_ok]
  rw [hiu]
  simp only [bind_ok]
  by_cases hc : hold.val > bu.val
  · have hc' : hold > bu := hc
    rw [if_pos hc']
    rcases le_or_gt rest.val sold.val with hs | hs
    · have hns : ¬ (rest > sold) := by show ¬ (rest.val > sold.val); omega
      rw [if_neg hns]
      simp only [bind_ok]
      exact ⟨hold, sl, sold, iu, rfl, (max_eq_right (show rest ≤ sold from hs)).symm,
        by rw [← hbuv]; exact (max_eq_left (show bu.val ≤ hold.val from le_of_lt hc)).symm,
        by rw [hslv], hiu_val⟩
    · have hs' : rest > sold := by show rest.val > sold.val; omega
      rw [if_pos hs']
      simp only [bind_ok]
      exact ⟨hold, sl, rest, iu, rfl, (max_eq_left (show sold ≤ rest from le_of_lt hs')).symm,
        by rw [← hbuv]; exact (max_eq_left (show bu.val ≤ hold.val from le_of_lt hc)).symm,
        by rw [hslv], hiu_val⟩
  · have hc' : ¬ (hold > bu) := by show ¬ (hold.val > bu.val); omega
    rw [if_neg hc']
    rcases le_or_gt rest.val sold.val with hs | hs
    · have hns : ¬ (rest > sold) := by show ¬ (rest.val > sold.val); omega
      rw [if_neg hns]
      simp only [bind_ok]
      exact ⟨bu, sl, sold, iu, rfl, (max_eq_right (show rest ≤ sold from hs)).symm,
        by rw [← hbuv]; exact (max_eq_right (show hold.val ≤ bu.val from not_lt.mp hc')).symm,
        by rw [hslv], hiu_val⟩
    · have hs' : rest > sold := by show rest.val > sold.val; omega
      rw [if_pos hs']
      simp only [bind_ok]
      exact ⟨bu, sl, rest, iu, rfl, (max_eq_left (show sold ≤ rest from le_of_lt hs')).symm,
        by rw [← hbuv]; exact (max_eq_right (show hold.val ≤ bu.val from not_lt.mp hc')).symm,
        by rw [hslv], hiu_val⟩

/-- Value of a scalar maximum. -/
theorem max_val (x y : I64) : (max x y).val = max x.val y.val := by
  rcases le_total x.val y.val with h | h
  · rw [max_eq_right (show x ≤ y from h), max_eq_right h]
  · rw [max_eq_left (show y ≤ x from h), max_eq_left h]

/-- Specification of the loop: running it from any in-range state with index `i`
where `(i:ℕ) + k = n` reaches a terminal `ok (s, r)` with `0 ≤ r`. -/
theorem loop_spec (prices : Slice I64) (n : Usize) (hnlen : (n:ℕ) = prices.val.length)
    (hlen : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ (prices.val.getD i (0#i64)).val ∧ (prices.val.getD i (0#i64)).val ≤ 1000) :
    ∀ (k : ℕ) (hold sold rest : I64) (i : Usize),
      (i:ℕ) + k = (n:ℕ) → (i:ℕ) ≤ prices.val.length →
      -(2^62) ≤ hold.val ∧ hold.val ≤ rest.val →
      -(2^62) ≤ sold.val ∧ sold.val ≤ rest.val + 1000 →
      0 ≤ rest.val ∧ rest.val ≤ 1000 * (i:ℕ) →
      ∃ s r : I64, max_profit_loop prices n hold sold rest i = ok (s, r) ∧ (0#i64) ≤ r := by
  intro k
  induction k with
  | zero =>
    intro hold sold rest i hi _hi_le _bHold _bSold _bRest
    -- here (i:ℕ) = n, so body returns done
    refine ⟨sold, rest, ?_, ?_⟩
    · have hieq : (i:ℕ) = (n:ℕ) := by simpa using hi
      have hin : ¬ (i < n) := by
        intro h
        have : (i:ℕ) < (n:ℕ) := h
        omega
      unfold max_profit_loop
      rw [loop_unfold]
      unfold max_profit_loop.body
      simp only []
      rw [if_neg hin]
      simp only [bind_ok]
    · have : (0#i64).val = (0 : ℤ) := rfl
      have h2 : (0#i64) ≤ rest := by
        show (0#i64).val ≤ rest.val
        rw [this]; exact _bRest.1
      exact h2
  | succ k ih =>
    intro hold sold rest i hcount hi_le bHold bSold bRest
    -- i < n since (i:ℕ) + (k+1) = n and k+1 ≥ 1
    have hin : (i:ℕ) < n := by omega
    have hilen : (i:ℕ) < prices.val.length := by omega
    -- price bound at index i
    obtain ⟨p, hp⟩ := index_usize_ok prices i (by omega)
    -- the value p is prices.val[(i:ℕ)]
    have hpeq : p = prices.val[(i:ℕ)] := by
      have he : prices[i]? = some prices.val[(i:ℕ)] :=
        List.getElem?_eq_getElem (by omega)
      unfold Slice.index_usize at hp
      rw [he] at hp
      simp only [Result.ok.injEq] at hp
      exact hp.symm
    have hpval : p.val = (prices.val.getD (i:ℕ) (0#i64)).val := by
      rw [hpeq, List.getD_eq_getElem _ _ (by omega)]
    have hp0 : 0 ≤ p.val := by rw [hpval]; exact (hbound _ hilen).1
    have hp1 : p.val ≤ 1000 := by rw [hpval]; exact (hbound _ hilen).2
    -- bound on i+1 < 2^numBits
    have hi1 : (i:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have := Slice.len._proof_2 prices
      rw [← hnlen] at this
      omega
    -- apply body_step (convert M' bounds to the numeric bounds body_step needs)
    have hi5000 : (i:ℕ) < 5000 := lt_of_lt_of_le hilen hlen
    have hr5000 : rest.val ≤ 1000 * 5000 := by
      have hmul : (1000 : Int) * (i:ℕ) ≤ 1000 * 5000 := by
        gcongr
        exact_mod_cast le_of_lt hi5000
      linarith [bRest.2]
    have bHold' : -(2^62) ≤ hold.val ∧ hold.val ≤ 2^62 :=
      ⟨bHold.1, by nlinarith [bHold.2, hr5000]⟩
    have bSold' : -(2^62) ≤ sold.val ∧ sold.val ≤ 2^62 + 1000 :=
      ⟨bSold.1, by nlinarith [bSold.2, hr5000]⟩
    have bRest' : 0 ≤ rest.val ∧ rest.val ≤ 2^62 :=
      ⟨bRest.1, by nlinarith [hr5000]⟩
    obtain ⟨a, b, c, d, hbody, hc, ha_eq, hb_eq, hd_eq⟩ := body_step prices n hold sold rest p i
      hp hin hilen hi1 bHold' bSold' bRest' hp0 hp1
    -- new index d satisfies (d:ℕ) = (i:ℕ)+1
    have hd_val : (d:ℕ) = (i:ℕ) + 1 := hd_eq
    -- c = max rest sold, bounds
    have hcval : c.val = max rest.val sold.val := by rw [hc, max_val]
    have hcle : rest.val ≤ c.val := by rw [hcval]; exact le_max_left _ _
    have hcsold : sold.val ≤ c.val := by rw [hcval]; exact le_max_right _ _
    have hc0 : 0 ≤ c.val := le_trans bRest.1 hcle
    have hcub : c.val ≤ rest.val + 1000 := by
      rw [hcval]
      exact max_le (by linarith) (by linarith [bSold.2])
    -- bounds on new state a = max hold buy
    have haHold : -(2^62) ≤ a.val ∧ a.val ≤ c.val := by
      have hav : a.val = max hold.val (rest.val - p.val) := ha_eq
      have hlow : -(2^62) ≤ a.val := by
        rw [hav]
        apply le_max_of_le_left
        linarith [bHold.1, hp1, bRest.1]
      have hhigh : a.val ≤ rest.val := by
        rw [hav]
        exact max_le bHold.2 (by linarith [hp0])
      exact ⟨hlow, le_trans hhigh hcle⟩
    have haSold : -(2^62) ≤ b.val ∧ b.val ≤ c.val + 1000 := by
      have hbv : b.val = hold.val + p.val := hb_eq
      have hlow : -(2^62) ≤ b.val := by rw [hbv]; linarith [bHold.1, hp0]
      have hhigh : b.val ≤ rest.val + 1000 := by rw [hbv]; linarith [bHold.2, hp1]
      exact ⟨hlow, by linarith [hhigh]⟩
    have haRest : 0 ≤ c.val ∧ c.val ≤ 1000 * (d:ℕ) := by
      refine ⟨hc0, ?_⟩
      -- c ≤ rest + 1000 ≤ 1000*i + 1000 = 1000*(i+1) = 1000*d
      have := bRest.2
      omega
    -- apply IH
    obtain ⟨s', r', hloop, hr'⟩ :=
      ih a b c d (by omega) (by omega) haHold haSold haRest
    refine ⟨s', r', ?_, hr'⟩
    -- max_profit_loop ... d = loop body ... then recurse
    have key : max_profit_loop prices n hold sold rest i =
        Aeneas.Std.loop (fun x => match x with
          | (hold1, sold1, rest1, i1) => max_profit_loop.body prices n hold1 sold1 rest1 i1)
          (hold, sold, rest, i) := rfl
    rw [key, loop_unfold]
    simp only []
    rw [hbody]
    simp only [bind_ok]
    exact hloop

end Aegis.MaxProfit.Dev

end -- Aegis.MaxProfit.MaxProfitLoop

/-!
# Specifications of `Aegis.MaxProfit.max_profit`

LeetCode problem `best-time-to-buy-and-sell-stock-with-cooldown`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.MaxProfit

open Aegis.MaxProfit

def valAt (l : List I64) (i : ℕ) : ℤ := if h : i < l.length then (l.get ⟨i, h⟩).val else 0

theorem valAt_of_lt (l : List I64) (i : ℕ) (h : i < l.length) :
    valAt l i = (l.get ⟨i, h⟩).val := by
  simp [valAt, h]

theorem valAt_of_ge (l : List I64) (i : ℕ) (h : ¬ i < l.length) : valAt l i = 0 := by
  simp [valAt, h]

def CooldownOk : List (ℕ × ℕ) → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => p.2 + 2 ≤ q.1 ∧ CooldownOk (q :: rest)

def IsSchedule (n : ℕ) (ts : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ ts, p.1 < p.2 ∧ p.2 < n) ∧ CooldownOk ts

@[simp]
theorem isSchedule_nil (n : ℕ) : IsSchedule n [] := ⟨by simp, trivial⟩

def scheduleProfit (l : List I64) (ts : List (ℕ × ℕ)) : ℤ :=
  (ts.map (fun p => valAt l p.2 - valAt l p.1)).sum

@[simp]
theorem scheduleProfit_nil (l : List I64) : scheduleProfit l [] = 0 := rfl

def IsMaxScheduleProfit (l : List I64) (r : ℤ) : Prop :=
  (∀ ts, IsSchedule l.length ts → scheduleProfit l ts ≤ r) ∧
    ∃ ts, IsSchedule l.length ts ∧ scheduleProfit l ts = r

def sumPositiveDiffs (l : List I64) : ℤ :=
  ((List.range (l.length - 1)).map (fun i => max 0 (valAt l (i + 1) - valAt l i))).sum

/-- Let n = len(prices). A trading schedule is a finite sequence of transactions (b_1, s_1), ..., (b_k, s_k) for some k >= 0 such that for every j with 1 <= j <= k we have 0 <= b_j < s_j < n, and for every j with 1 <= j < k we have s_j + 2 <= b_{j+1}. The profit of such a schedule is the sum over j = 1..k of (prices[s_j] - prices[b_j]); the empty schedule (k = 0) has profit 0. The function returns a result r, and r is equal to the maximum profit over all trading schedules on prices. (The maximum exists because there are finitely many schedules, and it is at least 0 because the empty schedule is allowed.)
  Preconditions: 1 <= len(prices) <= 5000, and 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices). -/
theorem spec_1 (prices : Slice I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000) :
    ∃ r, max_profit prices = ok r ∧ IsMaxScheduleProfit prices.val r.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (prices : Slice I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000), ∃ r, max_profit prices = ok r ∧ IsMaxScheduleProfit prices.val r.val) := by
  sorry

/-- For every prices satisfying the preconditions, the function returns a result r; it does not panic, overflow, or access an index out of bounds.
  Preconditions: 1 <= len(prices) <= 5000, and 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices). -/
theorem spec_2 (prices : Slice I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000) :
    ∃ r, max_profit prices = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (prices : Slice I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000), ∃ r, max_profit prices = ok r) := by
  sorry

/-- Whenever the function returns a result r, r >= 0.
  Preconditions: 1 <= len(prices) <= 5000, and 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices). -/
theorem spec_3 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r) :
    0 ≤ r.val := by
  -- set n := Slice.len prices
  set n := Slice.len prices with hn
  -- length facts
  have hnlen : (n : ℕ) = prices.val.length := rfl
  -- the loop's hbound in getD form
  have hbound' : ∀ i, i < prices.val.length →
      0 ≤ (prices.val.getD i (0#i64)).val ∧ (prices.val.getD i (0#i64)).val ≤ 1000 := by
    intro i hi
    have hget : (prices.val.getD i (0#i64)) = prices.val.get ⟨i, hi⟩ := by
      rw [List.getD_eq_getElem _ _ hi, List.get_eq_getElem]
    rw [hget]
    have := hbound i hi
    simpa [valAt_of_lt prices.val i hi] using this
  -- apply loop_spec with the initial state
  obtain ⟨s, rf, hloop, hrf⟩ :=
    Aegis.MaxProfit.Dev.loop_spec prices n hnlen hlen2 hbound'
      (n : ℕ) (-1000000000)#i64 (-1000000000)#i64 (0#i64) (0#usize)
      (by simp) (by simp)
      ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by simp⟩
  -- unfold max_profit
  have hn0 : ¬ (n = 0#usize) := by
    intro h
    have : (n : ℕ) = 0 := by rw [h]; rfl
    omega
  unfold max_profit at hres
  rw [if_neg hn0] at hres
  -- the bind on the loop result
  rw [hloop] at hres
  simp only [bind_ok] at hres
  -- reduce the destructuring let by defeq
  have hres2 : (if s > rf then ok s else ok rf) = ok r := hres
  rcases le_or_gt s.val rf.val with hle | hgt
  · -- rest ≥ sold, so result is ok rest = ok rf, and r = rf
    have hngt : ¬ (s > rf) := by show ¬ (s.val > rf.val); omega
    rw [if_neg hngt] at hres2
    have hrrf : r = rf := (Result.ok.injEq.mp hres2).symm
    rw [hrrf]; exact hrf
  · have hpos : s > rf := by show s.val > rf.val; omega
    rw [if_pos hpos] at hres2
    have hrs : r = s := (Result.ok.injEq.mp hres2).symm
    -- r = s, and s.val ≥ rf.val ≥ 0
    rw [hrs]
    have hfs : rf.val ≤ s.val := le_of_lt hgt
    have hrf0 : (0#i64).val ≤ rf.val := hrf
    have : (0#i64).val = (0 : ℤ) := rfl
    omega

theorem spec_3_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r), 0 ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, r <= sum_{i=0}^{len(prices)-2} max(0, prices[i+1] - prices[i]).
  Preconditions: 1 <= len(prices) <= 5000, and 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices). -/
theorem spec_4 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r) :
    r.val ≤ sumPositiveDiffs prices.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r), r.val ≤ sumPositiveDiffs prices.val) := by
  sorry

/-- Whenever the function returns a result r, there exists a finite sequence of transactions (b_1, s_1), ..., (b_k, s_k) with k >= 0 such that for every j with 1 <= j <= k, 0 <= b_j < s_j < len(prices), for every j with 1 <= j < k, s_j + 2 <= b_{j+1}, and sum_{j=1}^{k} (prices[s_j] - prices[b_j]) = r.
  Preconditions: 1 <= len(prices) <= 5000, and 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices). -/
theorem spec_5 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r) :
    ∃ ts, IsSchedule prices.val.length ts ∧ scheduleProfit prices.val ts = r.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r), ∃ ts, IsSchedule prices.val.length ts ∧ scheduleProfit prices.val ts = r.val) := by
  sorry

/-- Whenever the function returns a result r, r = prices[len(prices)-1] - prices[0].
  Preconditions: 1 <= len(prices) <= 5000, 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices), and prices[i] < prices[i+1] for every integer i with 0 <= i < len(prices)-1. -/
theorem spec_6 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hincr : ∀ i, i + 1 < prices.val.length →
      valAt prices.val i < valAt prices.val (i + 1))
    (hres : max_profit prices = ok r) :
    r.val = valAt prices.val (prices.val.length - 1) - valAt prices.val 0 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hincr : ∀ i, i + 1 < prices.val.length →
      valAt prices.val i < valAt prices.val (i + 1))
    (hres : max_profit prices = ok r), r.val = valAt prices.val (prices.val.length - 1) - valAt prices.val 0) := by
  sorry

/-- Whenever the function returns a result r, r = max(0, prices[1] - prices[0]).
  Preconditions: 1 <= len(prices) <= 5000, 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices), and len(prices) = 2. -/
theorem spec_7 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hlen : prices.val.length = 2)
    (hres : max_profit prices = ok r) :
    r.val = max 0 (valAt prices.val 1 - valAt prices.val 0) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hlen : prices.val.length = 2)
    (hres : max_profit prices = ok r), r.val = max 0 (valAt prices.val 1 - valAt prices.val 0)) := by
  sorry

/-- Whenever the function returns r on input prices and r2 on input prices2, r = r2.
  Preconditions: prices and prices2 are slices of the same length n with 1 <= n <= 5000; 0 <= prices[i] <= 1000 and 0 <= prices2[i] <= 1000 for every integer i with 0 <= i < n; and there exists an integer c such that prices2[i] = prices[i] + c for every integer i with 0 <= i < n. -/
theorem spec_8 (prices prices2 : Slice I64) (n : ℕ) (r r2 : I64)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 5000)
    (hlen : prices.val.length = n) (hlen2 : prices2.val.length = n)
    (hbound : ∀ i, i < n → 0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hbound2 : ∀ i, i < n → 0 ≤ valAt prices2.val i ∧ valAt prices2.val i ≤ 1000)
    (hshift : ∃ c : ℤ, ∀ i, i < n → valAt prices2.val i = valAt prices.val i + c)
    (hres : max_profit prices = ok r) (hres2 : max_profit prices2 = ok r2) :
    r.val = r2.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (prices prices2 : Slice I64) (n : ℕ) (r r2 : I64)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 5000)
    (hlen : prices.val.length = n) (hlen2 : prices2.val.length = n)
    (hbound : ∀ i, i < n → 0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hbound2 : ∀ i, i < n → 0 ≤ valAt prices2.val i ∧ valAt prices2.val i ≤ 1000)
    (hshift : ∃ c : ℤ, ∀ i, i < n → valAt prices2.val i = valAt prices.val i + c)
    (hres : max_profit prices = ok r) (hres2 : max_profit prices2 = ok r2), r.val = r2.val) := by
  sorry

/-- Whenever the function returns r on input prices and r2 on input prices2, r <= r2.
  Preconditions: prices and prices2 are slices of the same length n with 1 <= n <= 5000; 0 <= prices[i] <= 1000 and 0 <= prices2[i] <= 1000 for every integer i with 0 <= i < n; prices[i] <= prices2[i] for every integer i with 0 <= i < n; and the differences d_i = prices2[i] - prices[i] are nondecreasing, i.e. d_i <= d_{i+1} for every integer i with 0 <= i < n-1. -/
theorem spec_9 (prices prices2 : Slice I64) (n : ℕ) (r r2 : I64)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 5000)
    (hlen : prices.val.length = n) (hlen2 : prices2.val.length = n)
    (hbound : ∀ i, i < n → 0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hbound2 : ∀ i, i < n → 0 ≤ valAt prices2.val i ∧ valAt prices2.val i ≤ 1000)
    (hle : ∀ i, i < n → valAt prices.val i ≤ valAt prices2.val i)
    (hdiff : ∀ i, i + 1 < n →
      valAt prices2.val i - valAt prices.val i ≤
        valAt prices2.val (i + 1) - valAt prices.val (i + 1))
    (hres : max_profit prices = ok r) (hres2 : max_profit prices2 = ok r2) :
    r.val ≤ r2.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (prices prices2 : Slice I64) (n : ℕ) (r r2 : I64)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 5000)
    (hlen : prices.val.length = n) (hlen2 : prices2.val.length = n)
    (hbound : ∀ i, i < n → 0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hbound2 : ∀ i, i < n → 0 ≤ valAt prices2.val i ∧ valAt prices2.val i ≤ 1000)
    (hle : ∀ i, i < n → valAt prices.val i ≤ valAt prices2.val i)
    (hdiff : ∀ i, i + 1 < n →
      valAt prices2.val i - valAt prices.val i ≤
        valAt prices2.val (i + 1) - valAt prices.val (i + 1))
    (hres : max_profit prices = ok r) (hres2 : max_profit prices2 = ok r2), r.val ≤ r2.val) := by
  sorry

/-- Let prefix be the slice of prices consisting of its first k entries (indices 0 through k-1). Whenever the function returns r on input prices and rk on input prefix, rk <= r.
  Preconditions: 1 <= len(prices) <= 5000, 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices), and 1 <= k <= len(prices). -/
theorem spec_10 (prices pre : Slice I64) (k : ℕ) (r rk : I64)
    (hlen1 : 1 ≤ prices.val.length) (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hk1 : 1 ≤ k) (hk2 : k ≤ prices.val.length)
    (hprefix : pre.val = prices.val.take k)
    (hres : max_profit prices = ok r) (hresk : max_profit pre = ok rk) :
    rk.val ≤ r.val := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (prices pre : Slice I64) (k : ℕ) (r rk : I64)
    (hlen1 : 1 ≤ prices.val.length) (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hk1 : 1 ≤ k) (hk2 : k ≤ prices.val.length)
    (hprefix : pre.val = prices.val.take k)
    (hres : max_profit prices = ok r) (hresk : max_profit pre = ok rk), rk.val ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, for every pair of integers b and s with 0 <= b < s < len(prices) we have r >= prices[s] - prices[b].
  Preconditions: 1 <= len(prices) <= 5000, and 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices). -/
theorem spec_11 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r)
    (b s : ℕ) (hbs : b < s) (hs : s < prices.val.length) :
    r.val ≥ valAt prices.val s - valAt prices.val b := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r)
    (b s : ℕ) (hbs : b < s) (hs : s < prices.val.length), r.val ≥ valAt prices.val s - valAt prices.val b) := by
  sorry

/-- Whenever the function returns a result r, r > 0 if and only if there exists an integer i with 0 <= i < len(prices)-1 and prices[i+1] > prices[i].
  Preconditions: 1 <= len(prices) <= 5000, and 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices). -/
theorem spec_12 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r) :
    (r.val > 0 ↔ ∃ i, i + 1 < prices.val.length ∧
      valAt prices.val i < valAt prices.val (i + 1)) := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r), (r.val > 0 ↔ ∃ i, i + 1 < prices.val.length ∧
      valAt prices.val i < valAt prices.val (i + 1))) := by
  sorry

/-- Whenever the function returns a result r, r = 0.
  Preconditions: 1 <= len(prices) <= 5000, 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices), and prices[i] >= prices[i+1] for every integer i with 0 <= i < len(prices)-1. -/
theorem spec_13 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hdecr : ∀ i, i + 1 < prices.val.length →
      valAt prices.val (i + 1) ≤ valAt prices.val i)
    (hres : max_profit prices = ok r) :
    r.val = 0 := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hdecr : ∀ i, i + 1 < prices.val.length →
      valAt prices.val (i + 1) ≤ valAt prices.val i)
    (hres : max_profit prices = ok r), r.val = 0) := by
  sorry

/-- Whenever the function returns a result r, r = max(0, prices[1] - prices[0], prices[2] - prices[1], prices[2] - prices[0]).
  Preconditions: 1 <= len(prices) <= 5000, 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices), and len(prices) = 3. -/
theorem spec_14 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hlen : prices.val.length = 3)
    (hres : max_profit prices = ok r) :
    r.val = max (max (max 0 (valAt prices.val 1 - valAt prices.val 0))
      (valAt prices.val 2 - valAt prices.val 1))
      (valAt prices.val 2 - valAt prices.val 0) := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hlen : prices.val.length = 3)
    (hres : max_profit prices = ok r), r.val = max (max (max 0 (valAt prices.val 1 - valAt prices.val 0))
      (valAt prices.val 2 - valAt prices.val 1))
      (valAt prices.val 2 - valAt prices.val 0)) := by
  sorry

end AegisSpec.MaxProfit
