import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_4` (best-time-to-buy-and-sell-stock-with-cooldown).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.MaxProfit.max_profit`

LeetCode problem `best-time-to-buy-and-sell-stock-with-cooldown`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow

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
  sorry

theorem spec_3_neg :
    ¬ (∀ (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r), 0 ≤ r.val) := by
  sorry

theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do
        let r ← body x
        match r with
          | cont x => Aeneas.Std.loop body x
          | done x => ok x) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- positive day-over-day gain at index j -/
def dg (l : List I64) (j : ℕ) : ℤ := max 0 (valAt l (j + 1) - valAt l j)

/-- prefix sum of positive gains up to index i (exclusive) -/
def Dg (l : List I64) (i : ℕ) : ℤ :=
  ((List.range i).map (fun j => dg l j)).sum

theorem Dg_zero (l : List I64) : Dg l 0 = 0 := rfl

theorem Dg_succ (l : List I64) (i : ℕ) : Dg l (i + 1) = Dg l i + dg l i := by
  simp [Dg, List.range_succ]

-- sumPositiveDiffs = Dg l (length - 1)
theorem sumPositiveDiffs_eq (l : List I64) :
    sumPositiveDiffs l = Dg l (l.length - 1) := rfl

/-- the invariant at loop head with counter `i` -/
def Inv (l : List I64) (H S R : I64) (i : ℕ) : Prop :=
  R ≤ Dg l i ∧ S ≤ Dg l i ∧ H ≤ Dg l i - valAt l i

/-- value of `valAt` at an in-range index equals the entry's value -/
theorem valAt_eq_get (l : List I64) (i : ℕ) (h : i < l.length) :
    valAt l i = (l.get ⟨i, h⟩).val := valAt_of_lt l i h

/-- bind of an `ite` of `ok` -/
theorem bind_ite_ok {α β : Type} (c : Bool) (a b : α) (f : α → Result β) :
    ((if c then ok a else ok b) >>= f) = f (if c then a else b) := by
  cases c <;> simp

/-- no-overflow value of IScalar subtraction -/
theorem val_sub (a b : I64)
    (hlo : -2 ^ (64 - 1) ≤ a.val - b.val) (hhi : a.val - b.val < 2 ^ (64 - 1)) :
    ∀ bv, (a - b) = ok bv → bv.val = a.val - b.val := by
  intro bv hb
  have hN : (IScalarTy.I64.numBits : ℕ) = 64 := rfl
  have hb2 : Aeneas.Std.IScalar.tryMk IScalarTy.I64 (a.val - b.val) = ok bv := by
    rw [← Aeneas.Std.IScalar.sub]; exact hb
  rw [Aeneas.Std.IScalar.tryMk] at hb2
  simp only [Aeneas.Std.IScalar.tryMkOpt] at hb2
  rw [dif_pos] at hb2
  · have hb3 : ok (Aeneas.Std.IScalar.ofIntCore (a.val - b.val)
        (by simp only [hN]; constructor <;> linarith)) = ok bv := hb2
    rw [Result.ok.injEq] at hb3
    subst hb3
    exact Aeneas.Std.IScalar.ofInt_val_eq _
  · simp only [Aeneas.Std.IScalar.check_bounds, decide_eq_true_iff, hN]; constructor <;> linarith

/-- no-overflow value of IScalar addition -/
theorem val_add (a b : I64)
    (hlo : -2 ^ (64 - 1) ≤ a.val + b.val) (hhi : a.val + b.val < 2 ^ (64 - 1)) :
    ∀ sv, (a + b) = ok sv → sv.val = a.val + b.val := by
  intro sv hb
  have hN : (IScalarTy.I64.numBits : ℕ) = 64 := rfl
  have hb2 : Aeneas.Std.IScalar.tryMk IScalarTy.I64 (a.val + b.val) = ok sv := by
    rw [← Aeneas.Std.IScalar.add]; exact hb
  rw [Aeneas.Std.IScalar.tryMk] at hb2
  simp only [Aeneas.Std.IScalar.tryMkOpt] at hb2
  rw [dif_pos] at hb2
  · have hb3 : ok (Aeneas.Std.IScalar.ofIntCore (a.val + b.val)
        (by simp only [hN]; constructor <;> linarith)) = ok sv := hb2
    rw [Result.ok.injEq] at hb3
    subst hb3
    exact Aeneas.Std.IScalar.ofInt_val_eq _
  · simp only [Aeneas.Std.IScalar.check_bounds, decide_eq_true_iff, hN]; constructor <;> linarith

/-- comparison on I64 is on values -/
theorem val_gt_iff (a b : I64) : (a > b) ↔ a.val > b.val :=
  IScalar.lt_equiv b a

/-- UScalar increment is `ok` when in range, with known value -/
theorem usize_add_one (i : Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result (UScalar UScalarTy.Usize)) =
      ok (UScalar.ofNatCore (i.val + 1) (by omega)) := by
  show UScalar.add i (UScalar.ofNat 1) = _
  rw [Aeneas.Std.UScalar.add, Aeneas.Std.UScalar.tryMk]
  simp only [Aeneas.Std.UScalar.tryMkOpt]
  rw [dif_pos]
  · congr 1
  · simp only [Aeneas.Std.UScalar.check_bounds, decide_eq_true_iff]
    have : (UScalar.ofNat 1 : UScalar UScalarTy.Usize).val = 1 := by
      show (UScalar.ofNatCore 1 _).val = 1
      exact UScalar.ofNatCore_val_eq _
    show i.val + (UScalar.ofNat 1 : UScalar UScalarTy.Usize).val < _
    rw [this]; exact h

/-- `tryMk` of an in-range integer is `ok (ofIntCore ...)`. -/
theorem tryMk_eq_ok (x : ℤ) (hlo : -2 ^ ((IScalarTy.I64.numBits : ℕ) - 1) ≤ x)
    (hhi : x < 2 ^ ((IScalarTy.I64.numBits : ℕ) - 1)) :
    Aeneas.Std.IScalar.tryMk IScalarTy.I64 x
      = ok (Aeneas.Std.IScalar.ofIntCore x (by constructor <;> linarith)) := by
  unfold Aeneas.Std.IScalar.tryMk
  simp only [Aeneas.Std.IScalar.tryMkOpt]
  rw [dif_pos]
  · rfl
  · simp only [Aeneas.Std.IScalar.check_bounds, decide_eq_true_iff]
    have hN : (IScalarTy.I64.numBits : ℕ) = 64 := rfl
    simp only [hN] at hlo hhi ⊢; constructor <;> linarith

/-- `index_usize` returns the entry when the counter is in range. -/
theorem index_usize_eq_ok (prices : Slice I64) (i : Usize) (h : i.val < prices.val.length) :
    Slice.index_usize prices i = ok (prices.val.get ⟨i.val, h⟩) := by
  unfold Aeneas.Std.Slice.index_usize
  have hg : (prices[i]? : Option I64) = some (prices.val.get ⟨i.val, h⟩) :=
    (List.getElem_eq_iff h).mp rfl
  rw [hg]

/-- One reduction step of the loop body, in-range, no overflow. -/
theorem body_step (prices : Slice I64) (n : Usize) (H S R p : I64) (i : Usize)
    (bv sv : I64) (d : UScalar UScalarTy.Usize)
    (hi : i < n)
    (hidx : Slice.index_usize prices i = ok p)
    (hbuy : R - p = ok bv) (hsell : H + p = ok sv)
    (hd : (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok d) :
    max_profit_loop.body prices n H S R i =
      ok (cont (if H > bv then H else bv, sv, if R > S then R else S, d)) := by
  unfold max_profit_loop.body
  rw [if_pos hi, hidx]
  simp only [Std.pure_bind]
  rw [hbuy, hsell]
  simp only [Std.pure_bind]
  rw [hd]
  simp only [Std.pure_bind]
  by_cases h1 : H > bv <;> by_cases h2 : R > S <;>
    simp only [h1, h2, if_true, if_false] <;>
    simp only [Std.pure_bind] <;> rfl

/-- Bounds carried alongside the invariant. -/
def BInv (l : List I64) (H S R : I64) (k : ℕ) : Prop :=
  Inv l H S R k ∧
    (-1000000000 ≤ (H.val : ℤ)) ∧ (-1000000000 ≤ (S.val : ℤ)) ∧ (0 ≤ (R.val : ℤ)) ∧
    ((H.val : ℤ) ≤ 1000 * (k : ℤ)) ∧ ((S.val : ℤ) ≤ 1000 * (k : ℤ)) ∧ ((R.val : ℤ) ≤ 1000 * (k : ℤ))

/-- `dg` is bounded by `1000`. -/
theorem dg_le (l : List I64) (k : ℕ) (hbound : ∀ i, i < l.length →
    0 ≤ valAt l i ∧ valAt l i ≤ 1000) (hk : k < l.length) :
    dg l k ≤ 1000 := by
  unfold dg
  have h1 : valAt l k ≤ 1000 := (hbound k hk).2
  have h2 : (0 : ℤ) ≤ valAt l (k + 1) := by
    rcases lt_or_ge (k + 1) l.length with hlt | hge
    · exact (hbound (k + 1) hlt).1
    · rw [valAt_of_ge l (k + 1) (by omega)]
  have h1lo : (0 : ℤ) ≤ valAt l k := by
    rcases lt_or_ge k l.length with hlt | hge
    · exact (hbound k hlt).1
    · rw [valAt_of_ge l k (by omega)]
  have h3 : valAt l (k + 1) ≤ 1000 := by
    rcases lt_or_ge (k + 1) l.length with hlt | hge
    · exact (hbound (k + 1) hlt).2
    · rw [valAt_of_ge l (k + 1) (by omega)]; norm_num
  have h4 : valAt l (k + 1) - valAt l k ≤ 1000 := by linarith
  exact max_le (by norm_num) h4

/-- `dg` is nonnegative. -/
theorem dg_nonneg (l : List I64) (k : ℕ) : 0 ≤ dg l k := le_max_left _ _

/-- `Dg` is monotone and bounded: `Dg l k ≤ 1000 * k`. -/
theorem Dg_le (l : List I64) (k : ℕ) (hbound : ∀ i, i < l.length →
    0 ≤ valAt l i ∧ valAt l i ≤ 1000) :
    Dg l k ≤ 1000 * (k : ℤ) := by
  induction k with
  | zero => simp [Dg_zero]
  | succ m ih =>
    rw [Dg_succ]
    have : dg l m ≤ 1000 := by
      rcases lt_or_ge m l.length with hlt | hge
      · exact dg_le l m hbound hlt
      · -- dg l m with m ≥ length: valAt at m and m+1 both 0
        unfold dg
        rw [valAt_of_ge l m (by omega), valAt_of_ge l (m + 1) (by omega)]
        simp
    push_cast
    linarith

/-- The main iteration lemma: running the loop from counter value `k`
    with invariant and bounds, for `n.val = k + m` steps, yields some result
    `(Sn, Rn)` with both values bounded by `Dg l n.val`. -/
theorem loop_iter (prices : Slice I64) (n : Usize) (hnlen_eq : n = Slice.len prices)
    (hlen : n.val ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000) :
    ∀ m (k : ℕ) (i : Usize) (H S R : I64),
      i.val = k → k + m = n.val →
      BInv prices.val H S R k →
      ∃ Sn Rn : I64,
        max_profit_loop prices n H S R i = ok (Sn, Rn) ∧
        Sn.val ≤ Dg prices.val n.val ∧ Rn.val ≤ Dg prices.val n.val := by
  intro m
  induction m with
  | zero =>
    intro k i H S R hk hkn hInv
    obtain ⟨⟨hR, hS, hH⟩, _⟩ := hInv
    have hkeq : k = n.val := by omega
    have hiv : i.val = n.val := by rw [hk, hkeq]
    -- counter = n, body returns done (S,R)
    have hge : ¬ (i < n) := by
      show ¬ (i.val < n.val); omega
    have hbody : max_profit_loop.body prices n H S R i
        = ok (done (S, R)) := by
      unfold max_profit_loop.body
      rw [if_neg hge]
    have hloop : max_profit_loop prices n H S R i = ok (S, R) := by
      unfold max_profit_loop
      rw [loop_unfold]
      dsimp only
      rw [hbody]
      simp only [Std.pure_bind]
    exact ⟨S, R, hloop, by show (S.val : ℤ) ≤ Dg prices.val n.val; rw [← hkeq]; exact_mod_cast hS,
      by show (R.val : ℤ) ≤ Dg prices.val n.val; rw [← hkeq]; exact_mod_cast hR⟩
  | succ m ih =>
    intro k i H S R hk hkn hInv
    obtain ⟨⟨hR, hS, hH⟩, hHlo, hSlo, hRlo, hHup, hSup, hRup⟩ := hInv
    have hnlen : n.val = prices.val.length := by
      subst hnlen_eq; rfl
    have hklen : i.val < prices.val.length := by rw [hk]; omega
    have hklt : i.val < n.val := by rw [hk]; omega
    have hi : i < n := by
      show i.val < n.val; omega
    set p : I64 := (prices.val.get ⟨i.val, hklen⟩) with hp
    have hpval : valAt prices.val i.val = p.val := valAt_eq_get prices.val i.val hklen
    have hprange : 0 ≤ p.val ∧ p.val ≤ 1000 := by
      have := hbound i.val hklen; rw [hpval] at this; exact this
    have hidx : Slice.index_usize prices i = ok p :=
      index_usize_eq_ok prices i hklen
    have hk5000 : (k : ℤ) ≤ 5000 := by
      have : n.val ≤ 5000 := hlen
      exact_mod_cast (by omega : k ≤ 5000)
    -- value bounds as integers
    have hRint : (0 : ℤ) ≤ (R.val : ℤ) ∧ (R.val : ℤ) ≤ 1000 * (k : ℤ) :=
      ⟨by exact_mod_cast hRlo, by exact_mod_cast hRup⟩
    have hHint : (-1000000000 : ℤ) ≤ (H.val : ℤ) ∧ (H.val : ℤ) ≤ 1000 * (k : ℤ) :=
      ⟨by exact_mod_cast hHlo, by exact_mod_cast hHup⟩
    have hPint : (0 : ℤ) ≤ (p.val : ℤ) ∧ (p.val : ℤ) ≤ 1000 :=
      ⟨by exact_mod_cast hprange.1, by exact_mod_cast hprange.2⟩
    -- no-overflow for R - p
    have hlb : (2:ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
    have hbuylow : -2 ^ (64 - 1) ≤ (R.val : ℤ) - (p.val : ℤ) := by
      have : (0:ℤ) ≤ (R.val:ℤ) := hRint.1
      have : (0:ℤ) ≤ (p.val:ℤ) := hPint.1
      linarith
    have hbuyhigh : (R.val : ℤ) - (p.val : ℤ) < 2 ^ (64 - 1) := by
      have h1 : (R.val : ℤ) ≤ 5000000 := by nlinarith [hRint.2, hk5000]
      have h2 : (0:ℤ) ≤ (p.val:ℤ) := hPint.1
      have hlb : (2:ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
      linarith
    have hselllow : -2 ^ (64 - 1) ≤ (H.val : ℤ) + (p.val : ℤ) := by
      have h1 : (-1000000000:ℤ) ≤ (H.val:ℤ) := hHint.1
      have h2 : (0:ℤ) ≤ (p.val:ℤ) := hPint.1
      linarith [hlb]
    have hsellhigh : (H.val : ℤ) + (p.val : ℤ) < 2 ^ (64 - 1) := by
      have h1 : (H.val : ℤ) ≤ 5000000 := by nlinarith [hHint.2, hk5000]
      have h2 : (p.val:ℤ) ≤ 1000 := hPint.2
      have hlb : (2:ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
      linarith
    -- compute result values
    set bv : I64 := Aeneas.Std.IScalar.ofIntCore ((R.val : ℤ) - (p.val : ℤ))
      (by
        have hN : (IScalarTy.I64.numBits : ℕ) = 64 := rfl
        simp only [hN]; constructor <;> linarith)
      with hbv
    have hbval : bv.val = (R.val : ℤ) - (p.val : ℤ) :=
      Aeneas.Std.IScalar.ofInt_val_eq _
    have hbuy : R - p = ok bv := by
      show Aeneas.Std.IScalar.sub R p = ok bv
      show Aeneas.Std.IScalar.tryMk IScalarTy.I64 (R.val - p.val) = ok bv
      rw [hbv]
      have hN : (IScalarTy.I64.numBits : ℕ) = 64 := rfl
      exact tryMk_eq_ok ((R.val : ℤ) - (p.val : ℤ))
        (by rw [hN]; linarith)
        (by rw [hN]; linarith)
    set sv : I64 := Aeneas.Std.IScalar.ofIntCore ((H.val : ℤ) + (p.val : ℤ))
      (by
        have hN : (IScalarTy.I64.numBits : ℕ) = 64 := rfl
        simp only [hN]; constructor <;> linarith)
      with hsv
    have hsval : sv.val = (H.val : ℤ) + (p.val : ℤ) :=
      Aeneas.Std.IScalar.ofInt_val_eq _
    have hsell : H + p = ok sv := by
      show Aeneas.Std.IScalar.add H p = ok sv
      show Aeneas.Std.IScalar.tryMk IScalarTy.I64 (H.val + p.val) = ok sv
      rw [hsv]
      have hN : (IScalarTy.I64.numBits : ℕ) = 64 := rfl
      exact tryMk_eq_ok ((H.val : ℤ) + (p.val : ℤ))
        (by rw [hN]; linarith)
        (by rw [hN]; linarith)
    have hbit : (i.val + 1 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
      rw [hk]
      have h32 : (32 : ℕ) ≤ UScalarTy.Usize.numBits := System.Platform.le_numBits
      have : (k + 1 : ℕ) < 2 ^ 32 := by
        have hk5 : k ≤ 5000 := by exact_mod_cast hk5000
        omega
      calc (k + 1 : ℕ) < 2 ^ 32 := this
        _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32
    set d : UScalar UScalarTy.Usize := UScalar.ofNatCore (k + 1)
      (by rw [hk] at hbit; omega) with hd
    have hdval : d.val = k + 1 := UScalar.ofNatCore_val_eq _
    have hddone : i + 1#usize = ok d := by
      have h := usize_add_one i hbit
      rw [hd]
      have hk' : k = i.val := hk.symm
      subst hk'
      exact h
    -- reduce body one step
    have hbody := body_step prices n H S R p i bv sv d hi hidx hbuy hsell hddone
    -- next state values
    set H' : I64 := if H > bv then H else bv with hH'
    set S' : I64 := sv with hS'
    set R' : I64 := if R > S then R else S with hR'
    -- prove BInv for next state at counter k+1
    have hInvNext : BInv prices.val H' S' R' (k + 1) := by
      -- key arithmetic facts on values (as ℤ)
      have hDgsucc : Dg prices.val (k + 1) = Dg prices.val k + dg prices.val k := Dg_succ _ _
      have hdg : dg prices.val k = max 0 (valAt prices.val (k + 1) - valAt prices.val k) := rfl
      have hpk : valAt prices.val k = p.val := by rw [← hk]; exact hpval
      -- value of the max selectors
      have hH'val : H'.val = max H.val bv.val := by
        rw [hH']; by_cases hc : H > bv <;> simp only [hc, if_true, if_false]
        · rw [max_eq_left]
          have : bv.val < H.val := (val_gt_iff H bv).mp hc
          exact le_of_lt this
        · rw [max_eq_right]
          have : H.val ≤ bv.val := not_lt.mp (fun h => hc ((val_gt_iff H bv).mpr h))
          exact this
      have hR'val : R'.val = max R.val S.val := by
        rw [hR']; by_cases hc : R > S <;> simp only [hc, if_true, if_false]
        · rw [max_eq_left]
          have : S.val < R.val := (val_gt_iff R S).mp hc
          exact le_of_lt this
        · rw [max_eq_right]
          have : R.val ≤ S.val := not_lt.mp (fun h => hc ((val_gt_iff R S).mpr h))
          exact this
      -- bounds on valAt
      have hvk1 : (0 : ℤ) ≤ valAt prices.val (k + 1) := by
        rcases lt_or_ge (k + 1) prices.val.length with hlt | hge
        · exact (hbound (k + 1) hlt).1
        · rw [valAt_of_ge prices.val (k + 1) (by omega)]
      -- Inv parts
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- R' ≤ Dg l (k+1)
        show (R'.val : ℤ) ≤ Dg prices.val (k + 1)
        rw [hR'val, hDgsucc]
        have : (R.val : ℤ) ≤ Dg prices.val k := hR
        have : (S.val : ℤ) ≤ Dg prices.val k := hS
        have hb1 : (R.val : ℤ) ≤ Dg prices.val k + dg prices.val k := by
          have := dg_nonneg prices.val k; linarith
        have hb2 : (S.val : ℤ) ≤ Dg prices.val k + dg prices.val k := by
          have := dg_nonneg prices.val k; linarith
        exact max_le hb1 hb2
      · -- S' ≤ Dg l (k+1)
        show (S'.val : ℤ) ≤ Dg prices.val (k + 1)
        rw [hDgsucc, hsv]
        -- sv.val = H.val + p.val ; H.val ≤ Dg l k - valAt l k
        have hHle : (H.val : ℤ) ≤ Dg prices.val k - valAt prices.val k := hH
        rw [hpk] at hHle
        have : sv.val = (H.val : ℤ) + (p.val : ℤ) := hsval
        rw [this]
        have hdn := dg_nonneg prices.val k
        linarith
      · -- H' ≤ Dg l (k+1) - valAt l (k+1)
        show (H'.val : ℤ) ≤ Dg prices.val (k + 1) - valAt prices.val (k + 1)
        rw [hH'val, hDgsucc]
        -- dg l k = max 0 (va(k+1) - va k)
        rcases le_or_gt (valAt prices.val k) (valAt prices.val (k + 1)) with hcase | hcase
        · -- dg = va(k+1) - va k
          have hdgeq : dg prices.val k = valAt prices.val (k + 1) - valAt prices.val k := by
            rw [hdg, max_eq_right (by linarith)]
          rw [hdgeq]
          -- need max(H.val, bv.val) ≤ Dg k + (va(k+1)-va k) - va(k+1) = Dg k - va k
          have htarget : Dg prices.val k + (valAt prices.val (k + 1) - valAt prices.val k)
              - valAt prices.val (k + 1) = Dg prices.val k - valAt prices.val k := by ring
          rw [htarget]
          apply max_le
          · exact hH -- H.val ≤ Dg k - va k
          · -- bv.val = R.val - p.val = R.val - va k ≤ Dg k - va k since R ≤ Dg k
            show (bv.val : ℤ) ≤ Dg prices.val k - valAt prices.val k
            rw [hbval, hpk]
            have : (R.val : ℤ) ≤ Dg prices.val k := hR
            linarith
        · -- dg = 0
          have hdgeq : dg prices.val k = 0 := by
            rw [hdg, max_eq_left (by linarith)]
          rw [hdgeq]
          apply max_le
          · -- H.val ≤ Dg k + 0 - va(k+1), since H ≤ Dg k - va k and va(k+1) < va k
            have hHle : (H.val : ℤ) ≤ Dg prices.val k - valAt prices.val k := hH
            linarith
          · -- bv.val = R.val - va k ≤ Dg k - va(k+1)
            show (bv.val : ℤ) ≤ Dg prices.val k + 0 - valAt prices.val (k + 1)
            rw [hbval]
            have hRle : (R.val : ℤ) ≤ Dg prices.val k := hR
            linarith [hcase, hpval, hvk1]
      · -- -1e9 ≤ H'
        show (-1000000000 : ℤ) ≤ (H'.val : ℤ)
        rw [hH'val]
        apply le_max_of_le_left
        · exact hHlo
      · -- -1e9 ≤ S'
        show (-1000000000 : ℤ) ≤ (S'.val : ℤ)
        rw [hsv]
        have : sv.val = (H.val : ℤ) + (p.val : ℤ) := hsval
        rw [this]
        have hp0 : (0:ℤ) ≤ (p.val:ℤ) := by exact_mod_cast hprange.1
        linarith
      · -- 0 ≤ R'
        show (0 : ℤ) ≤ (R'.val : ℤ)
        rw [hR'val]
        apply le_max_of_le_left
        · exact_mod_cast hRlo
      · -- H' ≤ 1000*(k+1)
        show (H'.val : ℤ) ≤ 1000 * ((k + 1 : ℕ) : ℤ)
        rw [hH'val]
        apply max_le
        · push_cast; linarith [hHup]
        · show (bv.val : ℤ) ≤ 1000 * ((k + 1 : ℕ) : ℤ)
          rw [hbval]
          push_cast
          have hRle : (R.val : ℤ) ≤ 1000 * (k : ℤ) := hRup
          have hp0 : (0:ℤ) ≤ (p.val:ℤ) := by exact_mod_cast hprange.1
          linarith
      · -- S' ≤ 1000*(k+1)
        show (S'.val : ℤ) ≤ 1000 * ((k + 1 : ℕ) : ℤ)
        rw [hsv]
        have : sv.val = (H.val : ℤ) + (p.val : ℤ) := hsval
        rw [this]
        push_cast
        have hHle : (H.val : ℤ) ≤ 1000 * (k : ℤ) := hHup
        have hp1 : (p.val:ℤ) ≤ 1000 := by exact_mod_cast hprange.2
        linarith
      · -- R' ≤ 1000*(k+1)
        show (R'.val : ℤ) ≤ 1000 * ((k + 1 : ℕ) : ℤ)
        rw [hR'val]
        apply max_le
        · push_cast; linarith [hRup]
        · push_cast; linarith [hSup]
    -- apply IH
    have hkn' : (k + 1) + m = n.val := by omega
    obtain ⟨Sn, Rn, hloop, hSn, hRn⟩ := ih (k + 1) d H' S' R' hdval hkn' hInvNext
    refine ⟨Sn, Rn, ?_, hSn, hRn⟩
    -- loop current = body then loop next
    unfold max_profit_loop
    rw [loop_unfold]
    dsimp only
    rw [hbody]
    simp only [Std.pure_bind]
    exact hloop

/-- `Dg l length = Dg l (length-1)` since the last `dg` term is zero. -/
theorem Dg_len_eq (l : List I64) (hlen : 1 ≤ l.length)
    (hbound : ∀ i, i < l.length → 0 ≤ valAt l i ∧ valAt l i ≤ 1000) :
    Dg l l.length = Dg l (l.length - 1) := by
  conv_lhs => rw [show l.length = (l.length - 1) + 1 from by omega, Dg_succ]
  have hdg0 : dg l (l.length - 1) = 0 := by
    have heq : l.length - 1 + 1 = l.length := by omega
    unfold dg
    rw [heq, valAt_of_ge l l.length (by omega)]
    have hv0 : (0 : ℤ) ≤ valAt l (l.length - 1) :=
      (hbound (l.length - 1) (by omega)).1
    -- goal: max 0 (0 - valAt l (length-1)) = 0
    exact max_eq_left (by linarith)
  rw [hdg0]; ring

/-- Whenever the function returns a result r, r <= sum_{i=0}^{len(prices)-2} max(0, prices[i+1] - prices[i]).
  Preconditions: 1 <= len(prices) <= 5000, and 0 <= prices[i] <= 1000 for every integer i with 0 <= i < len(prices). -/
theorem spec_4 (prices : Slice I64) (r : I64) (hlen1 : 1 ≤ prices.val.length)
    (hlen2 : prices.val.length ≤ 5000)
    (hbound : ∀ i, i < prices.val.length →
      0 ≤ valAt prices.val i ∧ valAt prices.val i ≤ 1000)
    (hres : max_profit prices = ok r) :
    r.val ≤ sumPositiveDiffs prices.val := by
  set n : Usize := Slice.len prices with hn
  have hnlen : n.val = prices.val.length := rfl
  have hnne : n ≠ 0#usize := by
    intro h0
    have h0v : n.val = 0 := by rw [h0]; rfl
    rw [hnlen] at h0v
    omega
  -- the loop starts at counter value 0
  have hzero : (0#usize).val = 0 := rfl
  -- initial invariant BInv at k = 0
  have hBInv0 : BInv prices.val ((-1000000000)#i64) ((-1000000000)#i64) (0#i64) 0 := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (((0#i64).val : ℤ)) ≤ Dg prices.val 0
      rw [Dg_zero]; rfl
    · show (((-1000000000)#i64).val : ℤ) ≤ Dg prices.val 0
      rw [Dg_zero]; norm_num
    · show (((-1000000000)#i64).val : ℤ) ≤ Dg prices.val 0 - valAt prices.val 0
      rw [Dg_zero]
      have hv0 : (0 : ℤ) ≤ valAt prices.val 0 :=
        (hbound 0 (by omega)).1
      have hv1 : valAt prices.val 0 ≤ 1000 := (hbound 0 (by omega)).2
      have : ((-1000000000)#i64).val = -1000000000 := rfl
      rw [this]; linarith
    · show (-1000000000 : ℤ) ≤ (((-1000000000)#i64).val : ℤ)
      norm_num
    · show (-1000000000 : ℤ) ≤ (((-1000000000)#i64).val : ℤ)
      norm_num
    · show (0 : ℤ) ≤ (((0#i64).val : ℤ))
      norm_num
    · show (((-1000000000)#i64).val : ℤ) ≤ 1000 * (0 : ℤ)
      norm_num
    · show (((-1000000000)#i64).val : ℤ) ≤ 1000 * (0 : ℤ)
      norm_num
    · show (((0#i64).val : ℤ)) ≤ 1000 * (0 : ℤ)
      norm_num
  -- run the iteration lemma
  obtain ⟨Sn, Rn, hloop, hSn, hRn⟩ :=
    loop_iter prices n rfl hlen2 hbound n.val 0 (0#usize)
      ((-1000000000)#i64) ((-1000000000)#i64) (0#i64) hzero (by omega) hBInv0
  -- now compute max_profit
  have hmp : max_profit prices = ok (if Sn > Rn then Sn else Rn) := by
    unfold max_profit
    rw [show (Slice.len prices) = n from rfl, if_neg hnne]
    rw [hloop]
    simp only [Std.pure_bind]
    show (if Sn > Rn then ok Sn else ok Rn) = ok (if Sn > Rn then Sn else Rn)
    rcases le_or_gt Sn Rn with hc | hc
    · rw [if_neg (not_lt_of_ge hc), if_neg (not_lt_of_ge hc)]
    · rw [if_pos hc, if_pos hc]
  rw [hmp] at hres
  rw [Result.ok.injEq] at hres
  -- r = if Sn > Rn then Sn else Rn
  have hrval : r.val = max Sn.val Rn.val := by
    by_cases hc : Sn > Rn
    · rw [if_pos hc] at hres
      have hrSn : r = Sn := hres.symm
      rw [hrSn, max_eq_left (le_of_lt ((val_gt_iff Sn Rn).mp hc))]
    · rw [if_neg hc] at hres
      have hrRn : r = Rn := hres.symm
      have hle : Sn.val ≤ Rn.val := not_lt.mp (fun h => hc ((val_gt_iff Sn Rn).mpr h))
      rw [hrRn, max_eq_right hle]
  rw [hrval]
  -- sumPositiveDiffs = Dg l (length-1) = Dg l length
  rw [sumPositiveDiffs_eq, ← Dg_len_eq prices.val hlen1 hbound, ← hnlen]
  exact max_le hSn hRn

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
